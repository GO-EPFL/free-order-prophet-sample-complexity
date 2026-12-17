# Sharp Sample Complexity and Polynomial-Time Learning for the Free-Order Prophet Inequality

[![Lean 4.32.2](https://img.shields.io/badge/Lean-4.32.2-4F46E5?style=for-the-badge&labelColor=172554)](lean-toolchain)
[![Local Lean verification passed](https://img.shields.io/badge/local%20Lean%20verification-passed-15803D?style=for-the-badge&labelColor=172554)](docs/Verification.txt)
[![Paper PDF](https://img.shields.io/badge/paper-PDF-B91C1C?style=for-the-badge&labelColor=172554)](Sharp%20Sample%20Complexity%20and%20Polynomial-Time%20Learning%20for%20the%20Free-Order%20Prophet%20Inequality.pdf)

This repository contains the Lean formalization of [**Sharp Sample Complexity and Polynomial-Time Learning for the Free-Order Prophet Inequality**](Sharp%20Sample%20Complexity%20and%20Polynomial-Time%20Learning%20for%20the%20Free-Order%20Prophet%20Inequality.pdf) by Andrés Cristi and Jiechen Zhang.

The learner chooses the inspection order before observing any online values. To achieve competitive ratio $C_{\mathrm{FO}}-\varepsilon$ uniformly over all finite horizons, it needs $\Theta(1/\varepsilon)$ training samples per distribution. The lower bound holds even for i.i.d. values and adaptive sampling.

## Main theorem

The [combined theorem](FreeOrder/Statistics/CertificateCover.lean#L122) gives three unconditional results. The [formalization guide](docs/Formalization.md) maps the proofs to the paper.

| Result | Lean statement |
| --- | --- |
| The optimal full-information ratio equals the i.i.d. Hill–Kertz constant. | [Benchmark equality](FreeOrder/Statistics/CertificateCover.lean#L136) |
| Theorem 1.1. For sufficiently small positive $\varepsilon$, the uniform sample budget is $\Theta(1/\varepsilon)$ per distribution. | [Uniform bounds](FreeOrder/Statistics/CertificateCover.lean#L140) |
| Theorem 1.2. For sufficiently large $n$ and small $\varepsilon\ge 0$, the budget is $\Theta(\min\{n,1/\varepsilon\})$, with $\Theta(n)$ at zero error. | [Finite-horizon bounds](FreeOrder/Statistics/CertificateCover.lean#L148) |

The [two-instance lower bound](FreeOrder/Lower/LinearLower.lean#L20) fixes the two distributions before the learner is chosen. The paper gives the running-time and bit-complexity analysis.

## Build and verification

The [local verification log](docs/Verification.txt) records the checks of 1,155,809 declarations across 7,343 source modules. The three main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

[![GitHub Actions on main](https://github.com/GO-EPFL/free-order-prophet-sample-complexity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/GO-EPFL/free-order-prophet-sample-complexity/actions/workflows/lean.yml)

Install [elan](https://github.com/leanprover/elan) and Git. A clean build verifies the numerical certificates and can take many hours. The verification script compiles one module at a time in dependency order, then checks the axioms and theorem statements. The [cache script](scripts/mathlib-cache.sh) downloads the mathlib dependencies used by this project. Run the following commands from this directory.

```sh
./scripts/mathlib-cache.sh
./scripts/verify.sh
```

The [Lean workflow](.github/workflows/lean.yml) runs the numerical certificate alongside Lean. The Lean build runs independent batches in parallel and saves each completed batch for retries within the same run. The final job checks the complete public import, the main statements and their axiom dependencies. The [axiom audit](scripts/CheckAxioms.lean) requires the public import to reach every project module and permits only `propext`, `Classical.choice`, and `Quot.sound` throughout every declaration's dependencies.

The [statement test](scripts/Headline.lean) rejects any additional hypothesis in the benchmark equality or either sample bound.

[Lean 4.32.2](lean-toolchain), [mathlib at 905b958](lakefile.toml), and all [transitive revisions](lake-manifest.json) are pinned.

## Numerical certificate

The [certificate](certificate/README.txt) includes the input tables, source code, licenses, and a [complete run log](certificate/run.log). Use Python 3 and a C++20 compiler with IEEE 754 binary64 arithmetic.

```sh
cd certificate
shasum -a 256 -c SHA256SUMS
python3 verify-clock.py
cd proof
clang++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off -pthread verify.cpp -o verify
./verify
```

The final line should read `PASS small and 15 slabs; 24032087 nodes in the slabs`. The C++ program checks the numerical bounds in the paper. Lean checks its own fixed-point inequalities independently.

## Repository layout

Use `import FreeOrder` to load the formalization.

| Directory | Contents |
| --- | --- |
| [Model](FreeOrder/Model/) | Product laws, training arrays, precommitted orders, and stopping rules |
| [Statistics](FreeOrder/Statistics/) | Estimation, sample budgets, and the reduction to bounded products |
| [Lower](FreeOrder/Lower/) | Two hard i.i.d. instances and the finite-horizon lower bound |
| [Upper](FreeOrder/Upper/) | Inspection clocks, calibration, grouping, and deployment |
| [FullInfo](FreeOrder/FullInfo/) | The full-information comparison, strict margins, and checked numerical regions |
| [Certificate](FreeOrder/Certificate/) | Fixed-point arithmetic and analytic reductions for the load inequality |
| [certificate](certificate/) | Standalone C++ and Python verification of the paper's numerical estimates |

## Acknowledgments and licenses

The formal model and verification scripts adapt the [Prophet Secretary formalization](https://github.com/GO-EPFL/prophet-secretary-sample-complexity). The full-information proof incorporates [upstream proof sources](https://github.com/ipitchford/sharp-free-order-prophet) under the [MIT notice](LICENSE-CERTIFICATE). See [provenance](certificate/ORIGIN.txt) and [license terms](certificate/LICENSES.md) for the numerical material.
