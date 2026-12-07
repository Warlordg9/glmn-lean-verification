"""Exact determinants for the all-degree gl(2|2) certificate.

The shift is diag(0, 1, a, b). Matrix units have zero-based index 4*i+j.
All polynomial products use the symmetric superalgebra signs.
"""

from collections import defaultdict
from functools import lru_cache

import sympy as sp
from sympy.polys.matrices import DomainMatrix

from centralizer_bounds import Calculation


a, b = sp.symbols("a b")
FIELD = sp.QQ.frac_field(a, b)
A, B = FIELD.gens
MU = (FIELD.zero, FIELD.one, A, B)
ALGEBRA = Calculation(2, 2, [])


def add_scaled(target, source, scalar=1):
    if not scalar:
        return
    for monomial, coefficient in source.items():
        value = target.get(monomial, FIELD.zero) + scalar * coefficient
        if value:
            target[monomial] = value
        else:
            target.pop(monomial, None)


def multiply(left, right):
    result = {}
    for first, a_coeff in left.items():
        for second, b_coeff in right.items():
            monomial, sign = ALGEBRA.multiply_monomials(first, second)
            if sign:
                add_scaled(result, {monomial: a_coeff * b_coeff}, sign)
    return result


def pair(i, j):
    unit = ALGEBRA.unit
    sign = -FIELD.one if ALGEBRA.parity[j] else FIELD.one
    return multiply({(unit(i, j),): sign}, {(unit(j, i),): FIELD.one})


def even_pair_corrections():
    """The equalities t = t - H_1 and u = u - H_2 in the fibre R_+ = 0."""
    first, second = {}, {}
    for j in (2, 3):
        add_scaled(first, pair(0, j), -(MU[0] - MU[1]) / (MU[0] - MU[j]))
    for j in (0, 1):
        add_scaled(second, pair(2, j), -(MU[3] - MU[2]) / (MU[2] - MU[j]))
    return first, second


CORRECTIONS = even_pair_corrections()


@lru_cache(maxsize=None)
def reduce_word(word):
    if any(ALGEBRA.units[k][0] == ALGEBRA.units[k][1] for k in word):
        return {}
    for orientations, correction in zip(((1, 4), (11, 14)), CORRECTIONS):
        if all(k in word for k in orientations):
            rest = list(word)
            for k in orientations:
                rest.remove(k)
            return reduce_polynomial(multiply({tuple(rest): FIELD.one}, correction))
    return {word: FIELD.one}


def reduce_polynomial(poly):
    result = {}
    for monomial, coefficient in poly.items():
        add_scaled(result, reduce_word(monomial), coefficient)
    return result


def trace_coefficient(power, degree):
    """[u^degree] str(mu+u E)^power, reduced in the fibre."""
    matrix = {(i, i, 0): {(): FIELD.one} for i in range(4)}
    for _ in range(power):
        next_matrix = defaultdict(dict)
        for (i, k, d), entry in matrix.items():
            add_scaled(next_matrix[i, k, d], entry, MU[k])
            if d < degree:
                for j in range(4):
                    if j == k:
                        continue  # The diagonal coordinates vanish in this fibre.
                    sign = -1 if ALGEBRA.parity[j] else 1
                    product = multiply(entry, {(ALGEBRA.unit(k, j),): FIELD.one})
                    add_scaled(next_matrix[i, j, d + 1], product, sign)
        matrix = {key: entry for key, entry in next_matrix.items() if entry}
    result = {}
    for i in range(4):
        add_scaled(result, matrix.get((i, i, degree), {}), -1 if ALGEBRA.parity[i] else 1)
    return reduce_polynomial(result)


# Column indices 0,1,2,3 stand for f_2, f_3, f'_3, f_4, respectively.
ROWS_6 = ((1, 1, 6, 7, 8, 12), (1, 2, 6, 8, 11, 12),
          (1, 3, 7, 8, 12, 14), (2, 3, 6, 8, 9, 12))
CERTIFICATES = (
    (0, ((),), ((),), 1),
    (2, ((0,),), ((2, 8),), -2 * (b - 1) / a),
    (3, ((1,), (2,)), ((1, 6, 8), (1, 7, 12)), -12 * (a - b)),
    (4, ((0, 0), (3,)), ((1, 6, 11, 12), (2, 3, 8, 12)),
     32 * (b - 1)**2 / (a * b)),
    (5, ((0, 1), (0, 2)), ((1, 2, 7, 8, 12), (1, 3, 6, 8, 12)),
     -48 * (a - b) * (b - 1)**2 / (a * b)),
    (6, ((0, 0, 0), (0, 3), (1, 1), (1, 2)), ROWS_6,
     -82944 * (a - b) * (b - 1)**4 * (a + b - 1) / (a**2 * b**2 * (a - 1))),
    (7, ((0, 0, 1), (0, 0, 2)), ((1, 2, 6, 7, 8, 9, 12), (1, 3, 6, 7, 8, 12, 13)),
     -768 * (a - b) * (b - 1)**3 / (a * b * (a - 1))),
    (8, ((0, 0, 0, 0), (0, 0, 3)), ((1, 2, 6, 7, 8, 11, 12, 13), (2, 3, 6, 7, 8, 9, 12, 13)),
     -12288 * (b - 1)**4 / (a**2 * b * (a - 1))),
    ("6'", ((0, 0, 0), (0, 3), (1, 1), (2, 2)), ROWS_6,
     -221184 * (a - b) * (b - 1)**4 * (a*a + a*b + b*b - 1) / (a*a*b*b*(a - 1))),
)


def main():
    generators = [trace_coefficient(p, d) for p, d in ((2, 2), (3, 3), (4, 3), (4, 4))]

    @lru_cache(maxsize=None)
    def column(indices):
        if not indices:
            return {(): FIELD.one}
        return reduce_polynomial(multiply(column(indices[:-1]), generators[indices[-1]]))

    for degree, indices, rows, expected in CERTIFICATES:
        n = len(rows)
        assert len(indices) == n
        assert all(len(row) == int(str(degree).rstrip("'")) for row in rows)
        values = [column(index).get(row, FIELD.zero) for row in rows for index in indices]
        matrix = DomainMatrix.from_list_flat(values, (n, n), FIELD)
        determinant = matrix.det()
        assert determinant == FIELD.from_sympy(sp.sympify(expected)), (degree, determinant)
        print(degree, n, sp.factor(FIELD.to_sympy(determinant)))


if __name__ == "__main__":
    main()
