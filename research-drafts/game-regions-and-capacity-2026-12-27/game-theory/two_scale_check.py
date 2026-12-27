#!/usr/bin/env python3
"""Check rational examples of both constructions in two-scale.tex."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from itertools import product


@dataclass(frozen=True)
class Cell:
    block: int
    label: int
    left: Fraction
    right: Fraction
    targets: tuple[Fraction, ...]


def partition(targets, block_count):
    cell_width = Fraction(1, block_count**2)
    cells = defaultdict(list)
    for target in sorted(targets):
        index = min(int((target - 1) / cell_width), block_count**2 - 1)
        cells[index].append(target)

    labels = defaultdict(int)
    occupied = []
    for index, points in sorted(cells.items()):
        block = index // block_count
        left = 1 + index * cell_width
        occupied.append(Cell(block, labels[block], left, left + cell_width, tuple(points)))
        labels[block] += 1
    return occupied


def balanced_atoms(size):
    """A finite balanced law with the required correlations for power-of-two size."""
    assert size >= 2 and size & (size - 1) == 0
    return [
        tuple(flip * (-1) ** ((index & mask).bit_count() % 2) for index in range(size))
        for mask in range(1, size)
        for flip in (-1, 1)
    ]


def exact_correlations(atoms):
    width = len(atoms[0])
    assert all(sum(atom[i] for atom in atoms) == 0 for i in range(width))
    return [
        [Fraction(sum(atom[i] * atom[j] for atom in atoms), len(atoms)) for j in range(width)]
        for i in range(width)
    ]


def sign_correlations(cells, block_count, sparse):
    blocks = sorted({cell.block for cell in cells})
    block_indices = {block: i for i, block in enumerate(blocks)}
    label_count = 1 + max(cell.label for cell in cells)
    h = Fraction(1, block_count)
    assert sparse == (len(blocks) <= block_count // 8)

    if sparse:
        size = len(blocks) + len(blocks) % 2
        alpha = 2 * h
        code = [
            (1, 1, 1, 1, 1, 1, 1, 1),
            (1, 1, 1, 1, 1, 1, -1, -1),
            (1, 1, 1, 1, -1, -1, 1, 1),
            (1, 1, -1, -1, 1, 1, 1, 1),
        ]
        assert label_count == len(code)
        label_atoms = [tuple(flip * sign for sign in row) for row in zip(*code) for flip in (-1, 1)]
    else:
        size = block_count
        alpha = h
        label_atoms = list(product((-1, 1), repeat=label_count))

    block_atoms = balanced_atoms(size)
    assert all(sum(atom) == 0 for atom in block_atoms)
    block_corr = exact_correlations(block_atoms)
    assert all(
        block_corr[i][j] == (1 if i == j else Fraction(-1, size - 1))
        for i, j in product(range(size), repeat=2)
    )
    label_corr = exact_correlations(label_atoms)
    corr = [
        [
            (1 - alpha) * block_corr[block_indices[left.block]][block_indices[right.block]]
            + alpha * label_corr[left.label][right.label]
            for right in cells
        ]
        for left in cells
    ]
    for i, left in enumerate(cells):
        for j, right in enumerate(cells):
            if i == j:
                assert corr[i][j] == 1
            elif left.block == right.block:
                assert corr[i][j] <= 1 - h
            else:
                assert corr[i][j] <= 0
    return corr


def report(t, s, correlation):
    square = (t - s) ** 2
    return (t - square - 1 + correlation, -t**2 + correlation * square)


def clamp(value, left, right):
    return max(left, min(value, right))


def check_matching_reports(cells, corr, tau):
    largest_regret = Fraction(0)
    for i, cell in enumerate(cells):
        for r in cell.targets:
            target = (r, -r**2)
            assert report(r, r, corr[i][i]) == target

            # Constant row deviations maximize a concave quadratic on [1, 2].
            best_row = report(clamp(r + Fraction(1, 2), 1, 2), r, 0)[0]
            best_column = -r**2

            for j, other in enumerate(cells):
                row = clamp(r + Fraction(1, 2), other.left, other.right)
                best_row = max(best_row, report(row, r, corr[j][i])[0])
                # A column deviation maximizes a multiple of a square.
                options = (other.left, other.right, clamp(r, other.left, other.right))
                best_column = max(best_column, *(report(r, s, corr[i][j])[1] for s in options))

            regret = max(best_row - target[0], best_column - target[1])
            assert 0 <= regret <= tau
            largest_regret = max(largest_regret, regret)
    assert largest_regret > 0
    return largest_regret


def check_exact_nash(cells, corr, block_count, tau):
    row_parameters = [cell.targets[0] for cell in cells]
    column_parameters = [1 + Fraction(cell.block, block_count) for cell in cells]
    largest_error = Fraction(0)
    for i, (t, s) in enumerate(zip(row_parameters, column_parameters)):
        first, second = report(t, s, corr[i][i])
        assert report(clamp(s + Fraction(1, 2), 1, 2), s, 0)[0] <= first
        assert -t**2 <= second
        for j, (other_t, other_s) in enumerate(zip(row_parameters, column_parameters)):
            assert report(other_t, s, corr[j][i])[0] <= first
            assert report(t, other_s, corr[i][j])[1] <= second

        for r in cells[i].targets:
            error = max(abs(first - r), abs(second + r**2))
            assert error <= tau
            largest_error = max(largest_error, error)
    assert largest_error > 0
    return largest_error


def check_examples():
    block_count = 64
    tau = Fraction(10, block_count) ** 2
    for blocks, sparse in [((0, 1, 63), True), ((*range(12), 63), False)]:
        menu = {
            1 + Fraction(block * block_count + cell + fraction, block_count**2)
            for block, cell, fraction in product(
                blocks, (0, 1, 31, 63), (0, Fraction(1, 3), Fraction(2, 3))
            )
        }
        menu.add(Fraction(2))
        cells = partition(menu, block_count)
        corr = sign_correlations(cells, block_count, sparse)
        regret = check_matching_reports(cells, corr, tau)
        error = check_exact_nash(cells, corr, block_count, tau)
        print(f"{len(menu)} targets in {len(blocks)} blocks, regret {regret}, report error {error}")


def packing_size(points, spacing):
    size = 0
    previous = None
    for point in points:
        if previous is None or point - previous >= spacing:
            size += 1
            previous = point
    return size


def check_packing_examples():
    for q in (8, 20, 64):
        coarse = Fraction(1, q)
        fine = coarse**2
        whole_grid = [1 + j * fine for j in range(q**2 + 1)]
        short_menu = whole_grid[: q // 2 + 1]
        assert packing_size(whole_grid, coarse) == q + 1
        assert packing_size(whole_grid, fine) == q**2 + 1
        assert packing_size(short_menu, coarse) == 1
        assert packing_size(short_menu, fine) == q // 2 + 1


if __name__ == "__main__":
    check_examples()
    check_packing_examples()
    print("Both packing examples passed.")
