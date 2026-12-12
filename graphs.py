"""Independent finite checks and reproducible plots. Run with Python 3.10+."""

from collections import Counter
import csv
from html import escape
from itertools import combinations
from math import isqrt, log2
from pathlib import Path

OUT = Path(__file__).resolve().parent / "figures"
RED = (2, 7, 11, 31, 37, 41, 43, 47, 53, 59, 61, 67)
BLUE = (3, 5, 13, 17, 19, 23, 29, 71, 73, 79, 83, 89)
INK, SLATE, LINE = "#142f42", "#476174", "#d9e4e9"
TEAL, CRIMSON, AZURE = "#096c64", "#b7393c", "#145c9e"


def primes(limit):
    return [p for p in range(2, limit + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def witnesses(pool):
    """Shortest representation of each reachable total, by enumeration."""
    seen = {}
    for size in range(len(pool) + 1):
        for terms in combinations(pool, size):
            seen.setdefault(sum(terms), terms)
    return seen


def obstruction():
    """Branch on each prime. Use sets of actual sums, independently of Lean."""
    pool = primes(50)
    failures = Counter()

    def add(s, p):
        return s | {n + p for n in s if n + p <= 50}

    def visit(i, red, blue):
        if i == len(pool):
            missed = [n for n in range(36, 51) if n not in red or n not in blue]
            assert missed, "found a partition covering the entire test interval"
            failures[min(missed)] += 1
            return
        visit(i + 1, add(red, pool[i]), blue)
        visit(i + 1, red, add(blue, pool[i]))

    visit(0, {0}, {0})
    left = 2 ** len(pool)
    assert left == sum(failures.values()) == 32768
    rows = []
    for n in range(36, 51):
        left -= failures[n]
        rows.append((n, failures[n], left))
    assert rows[-1] == (50, 4, 0)
    return rows


def csv_file(name, header, rows):
    with (OUT / (name + ".csv")).open("w", newline="", encoding="utf-8") as file:
        writer = csv.writer(file, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


class Chart:
    def __init__(self, title, caption, height):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img">',
            f'<title>{escape(title)}</title><desc>{escape(caption)}</desc>',
            '<rect width="100%" height="100%" fill="white"/>',
            '<g font-family="Arial, Helvetica, sans-serif">',
        ]
        self.text(38, 48, title, 30, INK, 700)
        self.text(39, 82, caption, 20, SLATE)

    def text(self, x, y, label, size=17, fill=INK, bold=400, anchor="start"):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{fill}" font-weight="{bold}" text-anchor="{anchor}">{escape(str(label))}</text>')

    def line(self, x, y, X, Y, colour=LINE, w=1.5):
        self.items.append(f'<path d="M{x:.2f} {y:.2f}L{X:.2f} {Y:.2f}" stroke="{colour}" stroke-width="{w}" fill="none"/>')

    def rect(self, x, y, w, h, fill, r=0):
        self.items.append(f'<rect x="{x:.2f}" y="{y:.2f}" width="{w:.3f}" height="{h}" rx="{r}" fill="{fill}"/>')

    def save(self, name):
        (OUT / (name + ".svg")).write_text(
            "\n".join(self.items + ["</g></svg>", ""]), encoding="utf-8")


def plot_obstruction(rows):
    c = Chart("Four assignments reach 49. None reaches 50.",
              "Start with all 32,768 colourings of the 15 primes below 51. Test both colours at every step.", 510)
    c.text(38, 132, "COLOURINGS LEFT", 16, TEAL, 700)
    c.text(1080, 132, "Equal vertical steps multiply the count by 4.", 17, SLATE, 400, "end")
    y = lambda n: 422 - 16 * log2(n)
    for count in (1, 4, 16, 64, 256, 1024, 4096, 16384, 65536):
        c.line(114, y(count), 1011, y(count))
        c.text(101, y(count) + 6, f"{count:,}", 16, SLATE, 400, "end")
    prev = None
    for target, _, left in rows:
        x = 145 + (target - 36) * 64.5
        if left:
            Y = y(left)
            if prev:
                c.line(*prev, x, Y, TEAL, 3)
            c.rect(x - 5, Y - 5, 10, 10, TEAL, 5)
            c.text(x, Y - 14, f"{left:,}", 16, INK, 700, "middle")
            prev = (x, Y)
        else:
            c.rect(x - 26, 385, 52, 40, "#fbe8e5", 5)
            c.text(x, 414, "0", 25, CRIMSON, 700, "middle")
        c.text(x, 454, target, 18, CRIMSON if left == 0 else INK, 700, "middle")
    c.text(595, 491, "Last target tested, starting at 36", 19, SLATE, 400, "middle")
    c.save("obstruction")


def plot_seeds():
    c = Chart("One partition covers every total from 37 to 422",
              "These 24 primes are enough to start the proof. Larger primes extend both intervals indefinitely.", 482)
    for j, (name, pool, colour) in enumerate(
            [("Red", RED, CRIMSON), ("Blue", BLUE, AZURE)]):
        Y = 140 + 63 * j
        c.text(40, Y + 7, name, 22, colour, 700)
        for i, p in enumerate(pool):
            x = 167 + i * 73
            c.rect(x - 27, Y - 21, 54, 42, colour, 6)
            c.text(x, Y + 7, p, 21, "#ffffff", 700, "middle")
        c.text(1080, Y + 7, f"Σ {sum(pool)}", 20, colour, 700, "end")
        Y = 317 + j * 57
        c.text(40, Y + 9, name, 20, colour, 700)
        c.rect(140, Y - 13, 918, 26, "#eaf0f3")
        # Highlight the contiguous interval used in the induction only.
        end = sum(pool) - 37
        c.rect(140 + 37 * 1.8, Y - 13, (end - 37 + 1) * 1.8, 26, colour)
        c.text(530, Y + 6, f"37 to {end}   ·   {end - 36} consecutive totals", 18, "white", 700, "middle")
    c.line(40, 252, 1080, 252)
    c.text(40, 284, "INTERVAL USED FOR EACH COLOUR", 16, TEAL, 700)
    for n in (0, 37, 100, 200, 300, 400, 500):
        x = 140 + n * 1.8
        c.line(x, 396, x, 403, SLATE)
        c.text(x, 425, n, 17, SLATE, 400, "middle")
    c.text(599, 464, "Total of the chosen primes", 19, SLATE, 400, "middle")
    c.save("seeds")


def main():
    OUT.mkdir(exist_ok=True)
    assert sorted(RED + BLUE) == primes(89)
    assert sum(RED) == 459 and sum(BLUE) == 504
    a, b = witnesses(RED), witnesses(BLUE)
    assert all(n in a for n in range(37, 423))
    assert all(n in b for n in range(37, 468))
    assert 36 not in a
    rows = obstruction()
    csv_file("obstruction", ["target", "first_failure", "remaining"], rows)
    csv_file("witnesses", ["target", "red", "blue"],
             [[n, " + ".join(map(str, a[n])), " + ".join(map(str, b[n]))]
              for n in range(37, 423)])
    plot_obstruction(rows)
    plot_seeds()
    print("All 32,768 assignments failed. Both seed intervals passed.")


if __name__ == "__main__":
    main()
