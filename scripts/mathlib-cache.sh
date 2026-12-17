#!/usr/bin/env bash
# Run from the formalization directory after installing the pinned Lean toolchain.
set -euo pipefail

# The cache command also fetches the transitive imports of each listed module.
project_imports=$(find FreeOrder.lean FreeOrder scripts -name '*.lean' -type f -exec awk '
  {
    sub(/--.*/, "")
    if (match($0, /^[[:space:]]*((public|private|meta)[[:space:]]+)*import[[:space:]]+/)) {
      module = substr($0, RLENGTH + 1)
      sub(/[[:space:]].*$/, "", module)
      if (module ~ /^Mathlib(\.|$)/) print module
    }
  }
' {} +)
unique_imports=$(printf '%s\n' "$project_imports" | LC_ALL=C sort -u | sed '/^$/d')
modules=()
while IFS= read -r module; do
  if [[ -n "$module" ]]; then
    modules+=("$module")
  fi
done <<< "$unique_imports"
if (("${#modules[@]}" == 0)); then
  echo "No mathlib imports found. Run from the formalization directory." >&2
  exit 1
fi

# Keep the extracted build products and discard the compressed downloads.
cache_dir=$(mktemp -d)
trap 'rm -rf -- "$cache_dir"' EXIT
MATHLIB_CACHE_DIR="$cache_dir" lake exe cache get "${modules[@]}"
