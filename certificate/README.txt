The full-information comparison in the article uses a finite
computer-assisted inequality. All data needed to check it are here.

From certificate/proof/ run
    clang++ -std=c++20 -O3 -fno-fast-math -ffp-contract=off -pthread verify.cpp -o verify
    ./verify
A successful full run ends with
    PASS small and 15 slabs; 24032087 nodes in the slabs
The file run.log records a completed traversal. The analytic reduction,
domains, rounding assumptions and table format are in Appendices A-C.
Use a C++20 compiler and IEEE 754 binary64, round to nearest with gradual
underflow. No external numerical libraries or network access are needed.

From certificate/ run
    python3 verify-clock.py
for the separate rational signs in Section 5 and Appendix A. Only
the Python standard library is required. For source and license details
see ORIGIN.txt, LICENSE, LICENSES.md and LICENSE-CODE.
