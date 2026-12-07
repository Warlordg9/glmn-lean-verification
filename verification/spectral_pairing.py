"""Exact checks of the odd spectral pairing on Hessenberg sections.

The homogeneous example concentrates the spectral intersection at the origin.
The second example retains the same top forms and adds lower coefficients.
"""

import sympy as sp


lam, t = sp.symbols("lambda t")


def check_pairing(even, odd, mu_even, mu_odd):
    m, n = even.rows, odd.rows
    first = lam * sp.eye(m) - t * sp.diag(*mu_even) - even
    second = lam * sp.eye(n) - t * sp.diag(*mu_odd) - odd
    ideal = sp.groebner([first.det(), second.det()], lam, t, domain=sp.QQ)

    def reduced(polynomial):
        _, remainder = ideal.reduce(sp.expand(polynomial))
        return sp.Poly(remainder, lam, t)

    first_adjugate, second_adjugate = first.adjugate(), second.adjugate()
    v_even, u_even = first_adjugate[:, m - 1], first_adjugate[0, :]
    v_odd, u_odd = second_adjugate[:, n - 1], second_adjugate[0, :]
    pairs = [(i, j) for i in range(m) for j in range(n)]
    beta = [reduced(u_even[i] * v_odd[j]) for i, j in pairs]
    gamma = [reduced(u_odd[j] * v_even[i]) for i, j in pairs]
    exponents = sorted({term for polynomial in beta + gamma for term in polynomial.monoms()})
    assert len(exponents) == m * n
    monomials = [lam**i * t**j for i, j in exponents]

    def column(polynomial):
        return sp.Matrix([polynomial.coeff_monomial(mon) for mon in monomials])

    first_coordinates = sp.Matrix.hstack(*(column(poly) for poly in beta))
    second_coordinates = sp.Matrix.hstack(*(column(poly) for poly in gamma))
    initial_pairing = sp.diag(*(mu_odd[j] - mu_even[i] for i, j in pairs))
    pairing = first_coordinates * initial_pairing * second_coordinates.T
    assert pairing.det() != 0
    for variable in (lam, t):
        multiplication = sp.Matrix.hstack(*(column(reduced(variable * mon)) for mon in monomials))
        assert multiplication * pairing == pairing * multiplication.T


def hessenberg(size, lower):
    return sp.Matrix(size, size, lambda i, j: 1 if j == i + 1 else lower(i, j) if j <= i else 0)


def main():
    for m, n in [(3, 2), (4, 3), (5, 2)]:
        mu_even, mu_odd = list(range(m)), list(range(m, m + n))
        cases = [
            ("homogeneous", hessenberg(m, lambda i, j: 0), hessenberg(n, lambda i, j: 0)),
            ("inhomogeneous", hessenberg(m, lambda i, j: 2 * i - 3 * j + 2),
             hessenberg(n, lambda i, j: -i + 2 * j - 3)),
        ]
        for name, even, odd in cases:
            check_pairing(even, odd, mu_even, mu_odd)
            print(f"gl({m}|{n}), {name} intersection, rank {m * n}: perfect balanced pairing")


if __name__ == "__main__":
    main()
