"""Exact finite comparisons used in Section 5 and Appendix A, using Python 3 only."""
from fractions import Fraction as F
from math import comb, factorial


def moment(m):
    return sum(
        (-1) ** h * comb(m, h) *
        sum(F(comb(h, j) * factorial(j), (h + 1) ** (j + 1))
            for j in range(h + 1))
        for h in range(m + 1)
    )


def main():
    lo, hi, beta = F(37, 50), F(3, 4), F(2, 5)
    moments = [moment(m) for m in range(31)]
    assert moments[1] == F(1, 4)
    gain = sum(
        lo ** (m + 1) * moments[m] *
        ((1 + beta * lo) * sum(F(1, j) for j in range(1, m + 1))
         - (1 + beta) / m)
        for m in range(1, 21)
    )
    loss = (sum(hi ** m / m for m in range(1, 61))
            + hi ** 61 / (61 * (1 - hi)) - 1) / 2
    root = (sum(lo ** (m + 1) * moments[m] for m in range(31))
            + lo ** 32 / (1 - lo))
    root_hi = sum(hi ** (m + 1) * moments[m] for m in range(8))
    left, right = F(744, 1000), F(746, 1000)
    low_sum = sum(left**(m+1)*moments[m] for m in range(31)) + left**32/(1-left)
    high_sum = sum(right**(m+1)*moments[m] for m in range(13))
    if not low_sum < 1 < high_sum:
        raise ArithmeticError("Appendix A bracket failed")
    if not (gain > F(1939, 10000) and loss < F(1932, 10000) and root < 1 < root_hi):
        raise ArithmeticError("One of the rational comparisons failed")
    print("Verified gain > 1939/10000, loss < 1932/10000 and 0.744 < C < 0.746.")


if __name__ == "__main__":
    main()
