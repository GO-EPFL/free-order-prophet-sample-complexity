"""Partition the public import graph and compile each Lean module once."""
import argparse
import graphlib
from pathlib import Path
import subprocess

BUILD = Path(".lake/build/lib/lean")
SOURCES = [Path("FreeOrder.lean"), *sorted(Path("FreeOrder").rglob("*.lean"))]
files = {".".join(p.with_suffix("").parts): p for p in SOURCES}


def imports(path):
    with path.open() as source:
        for line in source:
            if not line.startswith("import "):
                break
            name = line.split()[1]
            if name.startswith("FreeOrder."):
                yield name


graph = {name: set(imports(path)) for name, path in files.items()}
order = list(graphlib.TopologicalSorter(graph).static_order())


def closure(names):
    reached = set(names)
    for name in reversed(order):
        if name in reached:
            reached.update(graph[name])
    return reached


def plan():
    if closure(["FreeOrder"]) != set(files):
        raise ValueError("The public import must cover every source")
    # The table pages are shared across independent certificate subdivisions.
    pages = {m for m in graph if m.count(".") == 3 and "Grid." in m}
    leaves = {m for m in graph if m.count(".") == 3} - pages
    roots = {m for m in graph if graph[m] & leaves} - leaves
    shared = closure(roots) - roots - leaves - pages
    final = {m for m in graph if closure([m]) & roots} - roots
    theory = set(graph) - shared - leaves - pages - roots - final
    groups = {"base": shared, "theory": theory, "pages": pages, "final": final}

    # Balance the work by input bytes. Keep dependent leaves in one shard.
    for label, members, count in [("leaf", leaves, 64), ("root", roots, 8)]:
        bins = {f"{label}-{i}": set() for i in range(count)}
        weights = dict.fromkeys(bins, 0)
        linked = set().union(*(graph[m] & members for m in members))
        linked.update(m for m in members if graph[m] & members)
        units = [{m} for m in sorted(members - linked)]
        if linked:
            units.append(linked)

        def cost(unit):
            return sum(files[m].stat().st_size + 45000 for m in unit)

        for unit in sorted(units, key=cost, reverse=True):
            target = min(weights, key=weights.get)
            bins[target].update(unit)
            weights[target] += cost(unit)
        groups.update(bins)

    # Reject stale partitions before allowing any work to be published.
    available = set()
    for stage in [["base"], ["pages", "theory"],
                  [k for k in groups if k.startswith("leaf-")],
                  [k for k in groups if k.startswith("root-")], ["final"]]:
        for key in stage:
            missing = closure(groups[key]) - available - groups[key]
            if missing:
                raise ValueError(f"{key} has unavailable imports: {sorted(missing)}")
        for key in stage:
            if groups[key] & available or not groups[key]:
                raise ValueError(f"Invalid assignment for {key}")
            available.update(groups[key])
    if available != set(graph):
        raise ValueError("Incomplete module coverage")
    return groups


def output(name):
    return BUILD / files[name].with_suffix(".olean")


def build(key, members):
    for dep in closure(members) - members:
        if not output(dep).is_file():
            raise FileNotFoundError(output(dep))
    paths = []
    for name in order:
        if name not in members:
            continue
        dest = output(name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        print(f"[{len(paths)+1}/{len(members)}] {name}", flush=True)
        subprocess.run(["lean", "-j1", "-DElab.async=false",
                        "-DautoImplicit=false", "-DwarningAsError=true",
                        "-o", str(dest), str(files[name])], check=True)
        paths.append(str(dest))
    if key not in {"final", "all"}:
        subprocess.run(["tar", "--zstd", "-cf", f"{key}.tar.zst", *paths], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("group")
    args = parser.parse_args()
    groups = plan()
    if args.group == "all":
        build("all", set(files))
    elif args.group == "plan":
        print(f"{len(files)} modules in {len(groups)} groups")
    else:
        build(args.group, groups[args.group])
