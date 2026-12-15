"""Decode the corner obligations of Doublet.Corners or Prune.Batch.

Output is an input list for certificate generation. No entry asserts that
the target enclosure is valid. Integers denote the explicit fractions in
the header. The word order and remainders match Grid.RowBounds.
"""

import argparse
import csv
from collections import Counter
import re
import sys
from pathlib import Path

D = 10**12
B = 10**11
RADIX = (D+1)*B*B
SOURCE = Path(__file__).resolve().parents[1] / "TriangleSimplicity" / "Data.lean"


def targets():
    rows = re.findall(r"⟨(\d+),(\d+),(\d+),(\d+),(\d+)⟩", SOURCE.read_text())
    if len(rows) != 331:
        raise ValueError("unexpected grid")
    kept = 0
    for row, record in enumerate(rows, 1):
        a, b, x, n, w = map(int, record)
        if 10000*a >= 14780*D:
            continue
        kept += 1
        for j in range(1, n+1):
            w, word = divmod(w, RADIX)
            right, pair = divmod(word, B*B)
            upper, lower = divmod(pair, B)
            if not (0 < a < b and 0 < x < right <= D and upper+740 <= lower):
                raise ValueError((row, j))
            yield row, j, x, x*a, upper, right, right*b, lower
            x = right
        if w:
            raise ValueError("unused fields")
    if kept != 147:
        raise ValueError("unexpected row count")


def classification(record):
    """Mirror Prune.skip on integers, using the closed region of the chart."""
    _, _, i, y, _, j, z, _ = record
    a, b = y // i, z // j
    if (a*i, b*j) != (y, z):
        raise ValueError("inexact slopes")
    if D**4 < i*i*(D*D+a*a):
        return "outside"

    def four(d, length):
        return all(
            10000*(4*(x*s)**2+(4*x*x+(d+1)*D**2)*D**2)
            <= 4*length*x*s*D**2+40000*x*D**3
            for x in (i, j) for s in (a, b)
        )

    if four(3, 17564):
        return "equilateral"
    if four(1, 10086):
        return "right"
    if 10000*z <= 3247*D**2:
        return "band"
    return "remaining"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--remaining", action="store_true",
                        help="only emit the corner coordinates for Prune.Batch")
    args = parser.parse_args()
    records = list(targets())
    if len(records) != 5154:
        raise ValueError("unexpected target count")
    out = csv.writer(sys.stdout, lineterminator="\n")
    if args.remaining:
        groups = Counter(map(classification, records))
        if groups != {"outside": 1, "equilateral": 137, "right": 99, "band": 3031, "remaining": 1886}:
            raise ValueError(groups)
        out.writerow(["row_1based", "cell_1based", "left_x_times_1e12", "left_y_times_1e24",
                      "right_x_times_1e12", "right_y_times_1e24"])
        out.writerows(row[:4] + row[5:7] for row in records if classification(row) == "remaining")
        return
    out.writerow(["row_1based", "cell_1based", "left_x_times_1e12", "left_y_times_1e24",
                  "lambda2_upper_times_1e6", "right_x_times_1e12", "right_y_times_1e24",
                  "lambda3_lower_times_1e6"])
    out.writerows(records)


if __name__ == "__main__":
    main()
