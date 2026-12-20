"""Check the endpoint theorem on finite intervals without Lean or dependencies."""
# SPDX-License-Identifier: Apache-2.0
from itertools import combinations


def crossing(m, g, n):
    """Enumerate outer endpoints and test membership of their midpoint."""
    for first in range(m):
        for last in range(g, n):
            mid, odd = divmod(first + last, 2)
            if not odd and (mid < m or mid >= g):
                return first, mid, last
    return None


def free(values):
    return all(a + c != 2 * b for a, b, c in combinations(values, 3))


def pieces(values):
    return [part for size in range(len(values) + 1)
            for part in combinations(values, size) if free(part)]


def exercise(limit):
    count = safe = missed = pairs = 0
    for m in range(1, limit):
        for g in range(m, limit):
            for n in range(g + 1, limit + 1):
                count += 1
                actual = crossing(m, g, n)
                passes = 2*m <= g+1 and n+m <= 2*g+1
                if passes != (actual is None):
                    raise ValueError((m, g, n, actual))
                if passes:
                    safe += 1
                    if 2*m > g or n+m > 2*g:
                        missed += 1
                if 2*m > g+1:
                    x, y, z = 2*(m-1)-g, m-1, g
                    if not (0 <= x < y < m <= g <= z < n and x+z == 2*y):
                        raise ValueError(("left witness", m, g, n))
                if n+m > 2*g+1:
                    x, y, z = m-1, g, 2*g-(m-1)
                    if not (x < m <= g <= y < z < n and x+z == 2*y):
                        raise ValueError(("right witness", m, g, n))
                if n <= 10:
                    glues = True
                    right = pieces(range(g, n))
                    for a in pieces(range(m)):
                        for b in right:
                            pairs += 1
                            if not free(a+b):
                                glues = False
                    if glues != passes:
                        raise ValueError(("union", m, g, n))
    return count, safe, missed, pairs


def check_finite_schedules(limit):
    """Test all nonempty initial blocks and every admissible extension to limit."""
    visited = ties = 0

    def visit(initial, m, total, loss, j):
        nonlocal visited, ties
        for g in range(m, limit):
            for n in range(g+1, limit+1):
                if 2*m > g+1 or n+m > 2*g+1:
                    continue
                visited += 1
                slack = g+1+2*j - 4*total - 2*initial
                if slack != 2*loss + g+1-2*m:
                    raise ValueError(("slack", initial, m, g, n, j))
                if (slack == 0) != (loss == 0 and g+1 == 2*m):
                    raise ValueError(("equality", initial, m, g, n, j))
                if 3*total > g or j*j+1 > 2*m:
                    raise ValueError(("finite bound", initial, m, g, n, j))
                if 3*total == g:
                    ties += 1
                visit(initial, n, total+n-g, loss+2*g+1-n-m, j+1)

    for initial in range(1, limit):
        visit(initial, initial, 0, 0, 0)
    return visited, ties


def check_schedule():
    m, total = 2, 0
    for j in range(1000):
        g = 2*m-1
        if 4*total+4 != g+1+2*j or (4*total > g) != (j >= 2):
            raise ValueError(("attainment", j))
        if j*j+1 > 2*m:
            raise ValueError(("growth", j))
        for k in range(1, j//4 + 1):
            if k*(4*total) > (k+1)*g:
                raise ValueError(("rate", k, j))
        n = 3*m-1
        total += n-g
        m = n


if __name__ == "__main__":
    result = exercise(96)
    print("Triples, safe, missed, pairs of pieces:", result)
    if result != (147440, 49920, 1536, 15869):
        raise ValueError(result)
    finite = check_finite_schedules(48)
    print('Extensions and one-third ties:', finite)
    if finite != (368046, 7):
        raise ValueError(finite)
    check_schedule()
    print("Checked 1000 stages of the sharp schedule.")
