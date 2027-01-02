"""Finite exact checks for QUADRATIC_LIMITS.tex. Standard library, Python 3.9+.

These computations test algebraic identities, not estimates or convergence.
"""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod
from random import Random


def identity(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def multiply(a, b):
    cols = list(zip(*b))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def check_channels():
    planes = list(map(set, combinations(range(4), 2)))
    unit = identity(6)
    zero = [[0]*6 for _ in range(6)]
    j = [[int(a.isdisjoint(b)) for b in planes] for a in planes]
    p = [
        [[Q(1, 6)]*6 for _ in range(6)],
        [[(unit[r][c]+j[r][c])/2 - Q(1, 6) for c in range(6)] for r in range(6)],
        [[(unit[r][c]-j[r][c])/2 for c in range(6)] for r in range(6)],
    ]
    for r, u in enumerate(p):
        for c, v in enumerate(p):
            assert multiply(u, v) == (u if r == c else zero)
        assert all(u[i][i] == Q((1, 2, 3)[r], 6) for i in range(6))
    for d, b, c in identity(3):
        m = [[(c, b, d)[len(x & y)] for y in planes] for x in planes]
        for z, u in zip((d+4*b+c, d-2*b+c, d-c), p):
            assert multiply(m, u) == [[z*x for x in row] for row in u]
    print("Square projectors, plane weights and all three response eigenvalues pass.")


def check_signed_permutations():
    """Check the seven subspaces and the dimension of the whole commutant."""
    planes = list(combinations(range(4), 2))
    basis = list(combinations_with_replacement(range(6), 2))
    diag = [basis.index((a, a)) for a in range(6)]
    axes = set(range(4))

    def pair(a, b):
        return planes.index(tuple(sorted((a, b)))), 1 if a < b else -1

    def component(a, b, c, d):
        u, s = pair(a, b)
        v, t = pair(c, d)
        return basis.index(tuple(sorted((u, v)))), s*t

    def projector(vectors):
        p = [[Q(0) for _ in basis] for _ in basis]
        for v in vectors:
            weight = sum(x*x for x in v.values())
            for a, x in v.items():
                for b, y in v.items():
                    p[a][b] += Q(x*y, weight)
        return p

    def minus(p, r):
        return [[x-y for x, y in zip(row, col)] for row, col in zip(p, r)]

    def sums_and_diffs(tuples):
        return [projector([{a: x, b: sign*y} for (a, x), (b, y) in tuples])
                for sign in (1, -1)]

    ds, da = sums_and_diffs([((diag[i], 1), (diag[5-i], 1)) for i in range(3)])
    line = projector([dict.fromkeys(diag, 1)])
    pairs = []
    for a, b in planes:
        c, d = sorted(axes - {a, b})
        pairs.append((component(a, c, b, c), component(a, d, b, d)))
    ps, pa = sums_and_diffs(pairs)
    signed = dict(component(*t) for t in ((0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2)))
    cline = projector([signed])
    whole = projector([{a: 1} for a in signed])
    blocks = [line, minus(ds, line), da, ps, pa, cline, minus(whole, cline)]
    assert [sum(p[i][i] for i in range(21)) for p in blocks] == [1, 2, 3, 6, 6, 1, 2]
    assert all(multiply(p, p) == p for p in blocks)
    assert all(sum(p[i][j] for p in blocks) == (i == j)
               for i in range(21) for j in range(21))
    entries = [[(i, j, x) for i, row in enumerate(p) for j, x in enumerate(row) if x]
               for p in blocks]
    order, chi2 = 0, 0
    for perm in permutations(range(4)):
        for signs in product((1, -1), repeat=4):
            images = []
            for u, v in basis:
                a, b, c, d = planes[u] + planes[v]
                k, s = component(perm[a], perm[b], perm[c], perm[d])
                images.append((k, s*signs[a]*signs[b]*signs[c]*signs[d]))
            for p, support in zip(blocks, entries):
                for i, j, x in support:
                    a, si = images[i]
                    b, sj = images[j]
                    assert p[a][b] == x * si * sj
            order += 1
            chi2 += sum(s for i, (k, s) in enumerate(images) if i == k)**2
    # Averaging conjugation is a projection onto the commutant.
    assert order == 384 and chi2 == 7*order
    print("All 384 signed permutations preserve seven projectors of ranks 1,2,3,6,6,1,2.")
    print("The exact trace of the projection onto the commutant is 7.")
    return blocks


def check_interpolation():
    nodes = [Q(2*i-9, 9) for i in range(10)]
    weights = []
    for x in nodes:
        # Coefficient of t^2 in the Lagrange basis polynomial for x.
        poly = [Q(1)]
        for y in nodes:
            if x == y:
                continue
            poly = [(a-y*b)/(x-y) for a, b in zip([0]+poly, poly+[0])]
        weights.append(poly[2])
    for k in range(10):
        assert sum(w*x**k for w, x in zip(weights, nodes)) == (k == 2)
    assert min(8*Q(1, 3), 3-2*Q(1, 3))/2 == Q(7, 6)
    print("The ten-node quadratic extraction passes every monomial of degree 0 through 9.")


def check_laplace():
    """Compute the coefficient in two ways, with non-diagonal Gaussian covariance."""
    rng = Random(1701)
    d = range(3)
    # Z = A Y with Y three independent standard normal coordinates.
    A = [[1, 2, 0], [0, 1, -1], [2, 0, 1]]
    cov = multiply(A, list(zip(*A)))

    def moment(*idx):
        total = 0
        for ks in product(d, repeat=len(idx)):
            powers = [ks.count(k) for k in d]
            if any(m % 2 for m in powers):
                continue
            pairings = prod(prod(range(1, m, 2)) for m in powers)
            total += pairings * prod(A[i][k] for i, k in zip(idx, ks))
        return total

    m2 = {u: moment(*u) for u in product(d, repeat=2)}
    m4 = {u: moment(*u) for u in product(d, repeat=4)}
    for _ in range(25):
        def tensor(k):
            t = {u: rng.randrange(-6, 7) for u in combinations_with_replacement(d, k)}
            return {u: t[tuple(sorted(u))] for u in product(d, repeat=k)}

        f, p, b, h = tensor(1), tensor(1), tensor(2), tensor(3)
        direct = sum((Q(b[i, j], 2)-f[i,]*p[j,])*m2[i, j] for i, j in m2)
        direct -= sum(Q(f[i,]*h[j, k, l]*m4[i, j, k, l], factorial(3))
                      for i, j, k, l in m4)
        formula = sum(Q(b[i, j]*cov[i][j], 2)-f[i,]*cov[i][j]*p[j,] for i, j in m2)
        formula -= sum(Q(f[i,]*cov[i][j]*h[j, k, l]*cov[k][l], 2)
                       for i, j, k, l in m4)
        assert direct == formula
    print("The second-order saddle formula agrees with 25 exact Gaussian moment expansions.")


def check_affine():
    # A local curl-square Hessian kills both affine links and gradients
    # on the interior. Use generic couplings between all six curl components.
    rng = Random(812)
    axes = range(4)
    planes = list(combinations(axes, 2))
    W = [[rng.randrange(-5, 6) for _ in planes] for _ in planes]
    W = [[W[i][j]+W[j][i] for j in range(6)] for i in range(6)]
    B = [[rng.randrange(-8, 9) for _ in axes] for _ in axes]

    def shift(x, j, delta=1):
        return tuple(v+delta*(i == j) for i, v in enumerate(x))

    def potential(x):
        return x[0]*x[1]**3 - 2*x[1]*x[2]*x[3]**2

    def link(x, i):
        return sum(a*b for a, b in zip(B[i], x)) + potential(shift(x, i))-potential(x)

    def curl(x, i, j):
        return link(x, i)+link(shift(x, i), j)-link(shift(x, j), i)-link(x, j)

    def flux(x, ij):
        return sum(w*curl(x, *uv) for w, uv in zip(W[planes.index(ij)], planes))

    for x in product((-2, 1), repeat=4):
        for i in axes:
            value = 0
            for j in axes:
                if i != j:
                    ij = tuple(sorted((i, j)))
                    value += (1 if i < j else -1)*(flux(x, ij)-flux(shift(x, j, -1), ij))
            assert value == 0
    print("The sample curl Hessian annihilates affine data plus a polynomial gradient.")


AXES = range(4)
PLANES = tuple(combinations(AXES, 2))
BASIS = tuple(combinations_with_replacement(range(6), 2))
DIRECTIONS = tuple(sorted(set(permutations((1, 1, 0, 0))) |
                          set(permutations((-1, 1, 0, 0))) |
                          set(permutations((-1, -1, 0, 0)))))


def check_quadrature():
    # Squared radius 2. Polynomial averages through degree four are exact.
    assert len(DIRECTIONS) == 24
    for degree in range(5):
        for indices in combinations_with_replacement(AXES, degree):
            m = Q(sum(prod(p[i] for i in indices) for p in DIRECTIONS), 24)
            counts = [indices.count(i) for i in AXES]
            if any(c % 2 for c in counts):
                expected = 0
            else:
                expected = Q(2**(degree//2) * prod(prod(range(1, c, 2)) for c in counts),
                             prod(range(4, 4+degree, 2)))
            assert m == expected
    print("The 24 directions integrate every spherical monomial through degree four.")


def delta(i, j):
    return int(i == j)


def alt(pair, i, j):
    return int((i, j) == pair) - int((j, i) == pair)


def flux_matrix(u):
    return [[sum(c * alt(pair, i, j) for pair, c in zip(PLANES, u))
             for j in AXES] for i in AXES]


def label_tensor(a, b):
    # Symmetric matrix entry 1 at (a,b) and (b,a), no extra factor on the diagonal.
    terms = set(((PLANES[a], PLANES[b]), (PLANES[b], PLANES[a])))
    return {(i, j, k, m): sum(alt(u, i, j)*alt(v, k, m) for u, v in terms)
            for i, j, k, m in product(AXES, repeat=4)}


def trace_product(a, b):
    return sum(a[i][j]*b[j][i] for i, j in product(AXES, repeat=2))


def inverse_terms(F, p):
    sigma = sum(x*x for x in p)
    ff = sum(x*x for row in F for x in row)
    fp2 = sum(sum(x*y for x, y in zip(row, p))**2 for row in F)
    sq = multiply(F, F)
    g1 = [[Q(2*F[i][j], sigma**2) for j in AXES] for i in AXES]
    g2 = [[Q(4*sq[i][j], sigma**3) + delta(i, j) *
           (Q(ff, 2*sigma**3) - Q(2*fp2, sigma**4))
           for j in AXES] for i in AXES]
    # Apply the star product with sigma*I - 2*z*F, taking the flux
    # generator as 1. Check all entries of the first two inverse equations.
    d2 = [[Q(8*p[j]*p[l], sigma**3) - Q(2*delta(j, l), sigma**2)
           for l in AXES] for j in AXES]
    second = sum(Q(F[i][j]*F[i][l], 4)*d2[j][l]
                 for i, j, l in product(AXES, repeat=3))
    first = sum(p[i]*F[i][j]*p[j] for i, j in product(AXES, repeat=2))
    assert first == 0
    for i, j in product(AXES, repeat=2):
        assert sigma*g1[i][j] - Q(2*F[i][j], sigma) == 0
        assert (sigma*g2[i][j] - 2*sum(F[i][k]*g1[k][j] for k in AXES)
                + delta(i, j)*second == 0)
    # Coefficient for each pair of second momentum derivatives of tr D
    # in the outer star product. The first derivative term traces a
    # symmetric matrix times a skew matrix, so vanishes identically.
    outer = multiply(multiply(F, d2), list(zip(*F)))
    return g1, g2, outer


def check_residue(blocks):
    powers = (0, Q(-18, 11), -1, -1, Q(-18, 11), 0, Q(-18, 11))
    target = [[sum(c*proj[i][j] for c, proj in zip(powers, blocks))
               for j in range(21)] for i in range(21)]
    data = []
    for a, b in BASIS:
        A = label_tensor(a, b)
        # D(p) = K(p,0)/2. A polarised Hessian gives the quadratic polynomial.
        D = [[[sum(A[i, j, k, m]*p[i]*p[k] for i, k in product(AXES, repeat=2))
               for m in AXES] for j in AXES] for p in DIRECTIONS]
        dd = [[sum(A[i, j, k, j]+A[k, j, i, j] for j in AXES)
               for k in AXES] for i in AXES]
        data.append((A, D, dd))

    # These 21 simple sums of coordinate vectors determine every quadratic form.
    for c, d in BASIS:
        u = [int(i in (c, d)) for i in range(6)]
        F = flux_matrix(u)
        g = [inverse_terms(F, p) for p in DIRECTIONS]
        q = [u[i]*u[j]*(1 if i == j else 2) for i, j in BASIS]
        for col, (A, D, dd) in enumerate(data):
            # Work directly with K/2 = D + z*L, before angular averaging.
            L = [[-Q(sum(A[i, j, k, m]*F[i][k]+A[j, m, i, k]*F[i][k]
                         for i, k in product(AXES, repeat=2)), 2)
                  for m in AXES] for j in AXES]
            # Coefficient of z*p_l in (D+z*L) star p = 0.
            for j, l in product(AXES, repeat=2):
                rhs = sum(F[i][m]*(A[i, j, l, m]+A[l, j, i, m])
                          for i, m in product(AXES, repeat=2))
                assert 2*L[j][l] == rhs
            tot = correction = 0
            for pol, (g1, g2, outer) in zip(D, g):
                tot += trace_product(pol, g2) + trace_product(L, g1)
                correction += trace_product(dd, outer)/8
            assert correction == 0
            # At squared radius two, the residue needs the fourth power of radius.
            actual = Q(-3, 11) * 4 * (tot+correction)/24
            expect = sum(q[i]*target[i][col] for i in range(21))
            assert actual == expect, (BASIS[col], (c, d), actual, expect)
    print("The inverse, Ward identity and angular residue pass all 21 x 21 coefficient tests.")
    print("The exact response powers in table order are 0, -18/11, -1, -1, -18/11, 0, -18/11.")


def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    r = 0
    for col in range(len(rows[0])):
        pivot = next((j for j in range(r, len(rows)) if rows[j][col]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        v = rows[r][col]
        rows[r] = [x/v for x in rows[r]]
        for i in range(r+1, len(rows)):
            w = rows[i][col]
            if w:
                rows[i] = [x-w*y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def check_products(blocks):
    def add(a, b, sign=1):
        return [[x+sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]

    def two_form(a, b):
        return [a[i]*b[j] - a[j]*b[i] for i, j in PLANES]

    def outer(v, w):
        return [[x*y for y in w] for x in v]

    def wedge(u, v):
        return [x+y for x, y in zip(u, v)]

    def coords(A):
        return [A[i][j] for i, j in BASIS]

    def project(A, l):
        out = [sum(x*y for x, y in zip(row, coords(A))) for row in blocks[l]]
        return [[out[BASIS.index(tuple(sorted((i, j))))] for j in range(6)]
                for i in range(6)]

    def contrast(a, b):
        return add(outer(a, b), outer(b, a))

    unit = identity(4)
    simple = []
    for i, j, k, l in permutations(AXES):
        for u, v in ((unit[i], unit[j]), (unit[i], wedge(unit[j], unit[k])),
                     (wedge(unit[i], unit[k]), wedge(unit[j], unit[l]))):
            s = two_form(u, v)
            S = outer(s, s)
            assert not any(coords(project(S, 5)))
            simple.append(coords(S))
    assert rank(simple) == 20

    # v=e_1+e_2. Work in units in which the kernel is pi^2 D(v).
    v = wedge(unit[1], unit[2])
    refl = add(unit, outer(v, v), -1)
    D = [[z/4 for z in two_form(refl[i], refl[j])] for i, j in PLANES]

    def kernel(A, B):
        X = multiply(multiply(A, D), B)
        return [[-4*(X[i][j]+X[j][i]) for j in range(6)] for i in range(6)]

    # kernel is -2*pi^2 T_v from the paper.
    i01, i02, i03, i12, i13, i23 = identity(6)
    d01, d02, d03, d12, d13, d23 = [outer(x, x) for x in identity(6)]
    A = add(d01, d23, -1)
    B3 = add(d02, d13, -1)
    B2 = add(add(d02, d13), add(d03, d12), -1)
    C = contrast(i01, i02)
    E = contrast(i23, i13)
    assert project(A, 2) == A and project(B3, 2) == B3 and project(B2, 1) == B2
    plus = kernel(A, B3)
    minus = kernel(A, B2)
    assert plus == add(C, E) == project(plus, 3)
    assert minus == add(C, E, -1) == project(minus, 4)
    B = contrast(i02, i23)
    assert add(project(B, 3), project(B, 4)) == B
    F = add(kernel(A, project(B, 3)), kernel(A, project(B, 4)))
    assert F == contrast(i01, i23) == add(project(F, 5), project(F, 6))
    star = add(add(F, contrast(i02, i13), -1), contrast(i03, i12))
    assert coords(project(F, 5)) == [z/3 for z in coords(star)]

    def axis_images(A):
        for perm in permutations(AXES):
            images = [two_form(unit[perm[i]], unit[perm[j]]) for i, j in PLANES]
            yield coords(multiply(multiply(list(zip(*images)), A), images))

    rows = [coords(outer(u, u)) for u in identity(6)]
    ranks = [rank(rows)]
    for label in (plus, minus, project(F, 5), project(F, 6)):
        rows.extend(axis_images(label))
        ranks.append(rank(rows))
    assert ranks == [6, 12, 18, 19, 21]
    print("Simple areas span rank 20 with zero pseudoscalar projection.")
    print("The coordinate products and signed projections give ranks 6, 12, 18, 19, 21.")


def check_energy():
    # Values of (1, Re tr U^2, Re (tr U)^2, |tr U|^2) and successive
    # Laplacians at the identity. Everything is polynomial in x=N^2.
    for x in range(12):
        L = [[0, 0, 0, 0], [0, 4-2*x, -2*x, 0],
             [0, -2, 4-2*x, 0], [2, 0, 0, -2*x]]
        f = [[1]]*4
        for expected in [0, x-1, -(x-1)*(3*x-4), (x-1)*(8*x*x-22*x+24)]:
            assert Q(f[0][0]-f[1][0]+f[2][0]-f[3][0], 4) == expected
            f = multiply(L, f)
        assert (8*x*x-22*x+24)-(3*x-4)**2 == -(x-4)*(x+2)
    print("The SU(N) contact identity passes exact polynomial interpolation in N^2.")


def check_embedding(n, complex_group=True):
    # Unnormalised orthogonal generators have integral entries in the
    # realification, so division by their squared lengths is rational.
    size = 2*n if complex_group else n

    def gen(entries, imag=False):
        y = [[0]*size for _ in range(size)]
        for i, j, x in entries:
            if imag:
                y[i+n][j], y[i][j+n] = x, -x
            else:
                y[i][j] = x
                if complex_group:
                    y[i+n][j+n] = x
        return y

    def dot(a, b):
        return Q(sum(x*y for u, v in zip(a, b) for x, y in zip(u, v)), size)

    def add(a, b, sign=1):
        return [[x+sign*y for x, y in zip(u, v)] for u, v in zip(a, b)]

    def scale(x, a):
        return [[x*y for y in u] for u in a]

    def direct_trace(a):
        return sum(a[i][i] for i in range(len(a)))

    basis = [gen([(i, j, 1), (j, i, -1)]) for i, j in combinations(range(n), 2)]
    if complex_group:
        basis += [gen([(i, j, 1), (j, i, 1)], True) for i, j in combinations(range(n), 2)]
        basis += [gen([(i, i, 1) for i in range(k)]+[(k, k, -k)], True)
                  for k in range(1, n)]
    d = len(basis)
    weights = [1/dot(X, X) for X in basis]
    assert all(dot(X, Y) == 0 for X, Y in combinations(basis, 2))
    casimir = gen([])
    for X, w in zip(basis, weights):
        casimir = add(casimir, scale(-w, multiply(X, X)))
    assert casimir == scale(d, identity(size))

    # T on the real tensor square, computed before using the closed
    # Laplacian identities. The tensor Laplacian here is 2*(T-d*I).
    T = [[Q(0) for _ in range(size**2)] for _ in range(size**2)]
    for X, w in zip(basis, weights):
        nonzero = [(i, j, x) for i, row in enumerate(X) for j, x in enumerate(row) if x]
        for i, j, a in nonzero:
            for k, l, b in nonzero:
                T[size*i+k][size*j+l] += a*b*w
    L = scale(2, add(T, scale(d, identity(size**2)), -1))
    derivatives = []
    term = T
    for _ in range(3):
        term = multiply(term, L)
        derivatives.append(direct_trace(term)/(2*size**2))
    assert derivatives[0] == d
    gamma = -4*derivatives[1]/d
    coefficient = derivatives[2]/d - gamma**2/16

    # Independent Gram calculation on ordered generator pairs. Each term
    # carries one pair weight. In Tr(S^2) there are two such factors.
    vectors = []
    for i, X in enumerate(basis):
        for j, Y in enumerate(basis):
            sym = scale(Q(1, 2), add(multiply(X, Y), multiply(Y, X)))
            if dot(sym, sym):
                vectors.append((sym, weights[i]*weights[j]))
    first = sum(w*dot(a, a) for a, w in vectors)
    second = sum(w*v*dot(a, b)**2 for a, w in vectors for b, v in vectors)
    assert coefficient == -Q(4, d)*(d*first-second)
    if complex_group:
        assert gamma == 12*n*n-16
        assert coefficient == -(n*n-4)*(n*n+2)
    else:
        assert coefficient < 0
    group = "SU" if complex_group else "SO"
    print(f"Real matrices for {group}({n}) give leading and next terms {-gamma}, {coefficient}.")


def check_mixed_trace():
    # A copies of the defining and B copies of the adjoint SU(2) modules.
    # Compute on central functions of z=cos(t), independently of tensor
    # derivatives, using Delta z^n = l*(n(n-1) z^(n-2)-n(n+2) z^n).
    for a, b in [(1, 0), (0, 1), (4, 1), (1, 1), (32, 11), (2, 1), (1, 6)]:
        scale = Q(2*a+3*b, 2*a+8*b)
        p = Q(8*b, 2*a+8*b)
        j = [Q(0)]*5
        for u, v in product(range(2), repeat=2):
            term = Q((2*a, 8*b)[u]*(2*a, 8*b)[v], 2*(2*a+3*b)**2)*scale
            j[u+v] += term
            j[u+v+2] -= term

        def laplace(poly):
            out = [Q(0)]*5
            for k, val in enumerate(poly):
                out[k] -= scale*k*(k+2)*val
                if k >= 2:
                    out[k-2] += scale*k*(k-1)*val
            return out

        first = laplace(j)
        second = laplace(first)
        third = laplace(second)
        assert sum(j) == 0 and sum(first) == 3
        gamma = -4*sum(second)/3
        d1 = sum(third)/3 - gamma**2/16
        residual = [4*x+gamma*y for x, y in zip(first, j)]
        residual[0] -= 12
        assert gamma == 16*scale*(2+5*p)
        assert d1 == 10*scale**2*p*(11-19*p)
        assert any(residual) == (b != 0)
        if (a, b) == (4, 1):
            assert d1 == Q(1815, 512)
        if (a, b) == (1, 1):
            assert d1 < 0
        if (a, b) == (32, 11):
            assert d1 == 0 and any(residual)
    print("Mixed traces give both signs and a zero second coefficient with nonzero remainder.")


def transpose(a):
    return [list(row) for row in zip(*a)]


def inverse(a):
    n = len(a)
    assert all(len(row) == n for row in a)
    rows = [list(map(Q, row)) + tail for row, tail in zip(a, identity(n))]
    for i in range(n):
        pivot = next(j for j in range(i, n) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [x/scale for x in rows[i]]
        for j in range(n):
            if j == i:
                continue
            scale = rows[j][i]
            rows[j] = [x-scale*y for x, y in zip(rows[j], rows[i])]
    assert [row[:n] for row in rows] == identity(n)
    return [row[n:] for row in rows]


def check_schur():
    """A quotient by two fine gradients, one coarse gradient, and four forest slices."""
    def mm(a, *tail):
        for b in tail:
            a = multiply(a, b)
        return a

    def lin(a, x, b, y):
        return [[x*v+y*w for v, w in zip(u, t)] for u, t in zip(a, b)]

    def trace(a):
        return sum(row[i] for i, row in enumerate(a))

    def gauge_inverse(h, d):
        p = mm(d, inverse(mm(transpose(d), d)), transpose(d))
        return inverse(lin(h, 1, mm(d, transpose(d)), 1)), lin(identity(len(h)), 1, p, -1)

    w = [[1, 0, 0, 0, 0], [2, 1, 0, 0, 0], [-1, 1, 1, 0, 0],
         [1, -2, 3, 1, 0], [4, 1, 0, 2, 1]]
    d = [row[:2] for row in w]
    e = [[2], [-1], [3]]
    wi = inverse(w)
    q = mm([[2, 0, 2, 3, -1], [-1, 0, 4, -3, 2], [3, 0, 0, 1, 2]], wi)
    assert mm(q, d) == mm(e, [[1, 0]])
    t = wi[2:]
    h = mm(transpose(t), [[3, 0, -1], [0, 5, 2], [-1, 2, 6]], t)
    k = mm(transpose(t), [[-2, 1, 0], [1, 0, 4], [0, 4, 5]], t)
    g, p = gauge_inverse(h, d)
    assert mm(h, g) == p == mm(g, h)
    assert mm(k, p) == k
    for alpha in (Q(2), Q(3, 5), Q(7, 3)):
        full = lin(h, 1, mm(transpose(q), q), alpha)
        results = []
        for omit in range(1, 5):
            b = transpose([row for i, row in enumerate(identity(5)) if i != omit])
            gamma = mm(b, inverse(mm(transpose(b), full, b)), transpose(b))
            lift = lin(mm(gamma, transpose(q)), alpha, [[0]*3]*5, 0)
            hc = lin(identity(3), alpha, mm(q, lift), -alpha)
            kc = mm(transpose(lift), k, lift)
            assert mm(hc, e) == mm(kc, e) == [[0]]*3
            assert mm(h, lift) == mm(transpose(q), hc)
            gc, pc = gauge_inverse(hc, e)
            assert mm(gc, hc) == pc
            total = lin(gamma, 1, mm(lift, gc, transpose(lift)), 1)
            assert mm(p, total, p) == mm(p, g, p)
            assert trace(mm(k, gamma)) == trace(mm(k, g))-trace(mm(kc, gc))
            results.append((hc, kc, mm(p, gamma, p)))
        assert all(result == results[0] for result in results)
    print("The projected Schur and trace identities agree on 12 rational forest tests.")


def check_rotations(blocks):
    """Restrict the reflection sign and test the continuous grading exactly."""
    groups = [(0,), (2, 3), (1, 4, 6), (5,)]
    proj = [[[sum(blocks[k][i][j] for k in keys) for j in range(21)]
             for i in range(21)] for keys in groups]
    assert [sum(row[i] for i, row in enumerate(P)) for P in proj] == [1, 9, 10, 1]
    # A sign character on complementary pairs, then the permutation action
    # on the three signed pairings. Tangential permutations generate S_3.
    for mu in AXES:
        surviving = set()
        for col, (a, b) in enumerate(BASIS):
            if all((i in PLANES[a]) != (i in PLANES[b]) for i in AXES if i != mu):
                surviving.add(col)
        assert surviving == {i for i, row in enumerate(proj[3]) if any(row)}
        target = set()
        for perm in permutations(AXES):
            if perm[mu] != mu:
                continue
            images = [PLANES.index(tuple(sorted([perm[x], perm[y]]))) for x, y in PLANES]
            target.add(tuple(BASIS.index(tuple(sorted((images[a], images[b]))))
                             for i, (a, b) in enumerate(BASIS) if i in surviving))
        assert len(target) == 6

    for i, j in PLANES:
        m = identity(4)
        m[i][i] = m[j][j] = Q(3, 5)
        m[i][j], m[j][i] = Q(-4, 5), Q(4, 5)
        r = [[m[a][c]*m[b][d]-m[a][d]*m[b][c] for c, d in PLANES] for a, b in PLANES]
        assert multiply(transpose(r), r) == identity(6)
        R = [[r[a][c]*r[b][d]+(c != d)*r[a][d]*r[b][c] for c, d in BASIS]
             for a, b in BASIS]
        for P in proj:
            assert multiply(P, R) == multiply(R, P)
        assert multiply(R, proj[3]) == proj[3]
    print("The reflection sign and graded action pass four axis and six plane tests.")


def check_powers():
    """Extract the t^2 coefficient in E[(|X+t e_1|^2/2)^m]."""
    # Variance 1/2 per independent real colour. Keep ordinary polynomial
    # coefficients through t^2, multiplying the squares one axis at a time
    # by the multinomial rule so no radial recurrence is used.
    max_power = 7

    def moment(k):
        return Q(prod(range(1, k, 2)), 2**(k//2)) if k % 2 == 0 else Q()

    second = [Q((2*m)*(2*m-1), 2)*moment(2*m-2) if m else Q()
              for m in range(max_power+1)]
    for d in range(1, 16):
        if d > 1:
            second = [
                sum(comb(m, k)*moment(2*(m-k))*second[k] for k in range(m+1))
                for m in range(max_power+1)
            ]
        for m in range(1, max_power+1):
            expected = Q(m, 4**(m-1))*prod(d+2*j for j in range(1, m))
            assert second[m]/2**m == expected/2
    print("All 105 plaquette power coefficients agree with independent Gaussian moments.")


def check_normalisation_and_layout(blocks):
    """Verify the linear variance correction and the dilation identity."""
    # The entries through degree one in t represent a field and its derivative.
    # We check cancellation for a positive scalar with arbitrary derivative.
    k, mixed = Q(9), Q(-7, 2)
    for s0 in (Q(1), Q(5, 7), Q(100)):
        for s1 in (Q(-8), Q(0), Q(3, 2)):
            var0 = k*s0**2
            var1 = 2*k*s0*s1+2*mixed*s0**2
            root0 = 3*s0
            root1 = var1/(2*root0)
            assert root0**2 == var0
            assert s0/root0 == Q(1, 3)
            assert (s1*root0-s0*root1)/var0 == -mixed/(3*k)

    diag = [BASIS.index((i, i)) for i in range(6)]
    for plane in diag:
        parts = [[row[plane] for row in blocks[i]] for i in range(3)]
        assert [sum(x*x for x in p) for p in parts] == [Q(1, 6), Q(1, 3), Q(1, 2)]
        assert all(sum(p[i] for p in parts) == (i == plane) for i in range(21))
    for n in range(1, 10):
        for d in range(0, 20):
            for p in range(d, d+5*n):
                a, t = divmod(p-d, n)
                q, r = n*a, n-1-t
                assert 0 <= r < n and p-q >= d and q % n == 0
                assert d+n-1-p == r-q
    print("The first variance correction and all tested layout residues agree exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the assertions are active.")
    check_channels()
    projections = check_signed_permutations()
    check_interpolation()
    check_laplace()
    check_affine()
    check_quadrature()
    check_residue(projections)
    check_products(projections)
    check_energy()
    check_embedding(2)
    check_embedding(3)
    check_embedding(3, complex_group=False)
    check_mixed_trace()
    check_schur()
    check_rotations(projections)
    check_powers()
    check_normalisation_and_layout(projections)
