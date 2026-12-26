"""Finite checks for the magnetic comparison, spectrum and Wilson words. Run with Python and NumPy."""

import itertools
import math
from fractions import Fraction

import numpy as np


# Correct the plaquette at the double seam.
for n in [2,3,4,5]:
    for p in [2,3,4,5,6]:
        c=np.arange(n)
        x,y=np.meshgrid(c,c,indexing='ij')
        for m in range(p):
            F=-2*np.pi*m/(p*n*n)
            u=np.exp(-1j*n*F*y*(x==n-1))
            v=np.exp(1j*F*x)
            plaq=u*np.roll(v,-1,0)*np.conj(np.roll(u,-1,1)*v)
            assert np.allclose(plaq,np.exp(1j*F)*np.exp(2j*np.pi*m/p*((x==n-1)&(y==n-1))))
print('80 uniform-curvature seam examples passed')

# Fourier transform of a ground subgroup in (B10).
count=0
for dims in [(2,),(3,),(4,),(5,),(6,),(2,2)]:
    G=list(itertools.product(*map(range,dims))); n=len(G)
    ex=np.exp(2j*np.pi*((np.array(G)/dims)@np.array(G).T))
    for i in range(1,1<<n,2):
        H=[t for t in G if i&(1<<G.index(t))]
        if not all(tuple((x-y)%d for x,y,d in zip(a,b,dims)) in H for a in H for b in H):continue
        h=np.array([x in H for x in G],float)
        hz=np.abs(ex@h)>0.5
        p=np.einsum('ia,jb,kc,a,b,c->ijk',ex,ex,ex.conj(),h,h,np.ones(n))/(n**3)
        ref=np.zeros_like(p)
        ref[:,:,0]=np.outer(hz,hz)*(len(H)/n)**2
        assert np.allclose(p,ref) and np.isclose(p.sum(),1)
        count+=1
print('B10 Fourier normalization,',count,'subgroups passed')

# Signs and normalisation in the cyclic product (B6).
rng=np.random.default_rng(432)
for j in range(100):
    q=rng.integers(2,7); a=rng.random((q,4,4)); p=rng.integers(2,10)
    C=np.einsum('ijk,i->jk',a,np.exp(2j*np.pi*np.arange(q)/q))
    Z=np.zeros((q,4,4));Z[0]=np.eye(4)
    for _ in range(p):
        for op in [a,np.transpose(a[np.arange(q)*-1],(0,2,1))]:
            Z=np.array([sum(Z[i]@op[(k-i)%q] for i in range(q)) for k in range(q)])
    L=np.sum(np.exp(2j*np.pi*np.arange(q)/q)*np.trace(Z,axis1=1,axis2=2))
    assert abs(L-np.trace(np.linalg.matrix_power(C@C.conj().T,int(p))))<1e-12*max(1,np.trace(Z,axis1=1,axis2=2).sum())
print('B6 cyclic Fourier signs, 100 tests passed')

# Local corrections and exact boundary changes on six time intervals.
rng=np.random.default_rng(172)
shape=(12,6,6,6)
ij=list(itertools.combinations(range(4),2))
def d(x,i):return np.roll(x,-1,i)-x
def curl(A):return np.array([d(A[j],i)-d(A[i],j) for i,j in ij])
def close(z,p):
    for i,j,k in itertools.combinations(range(4),3):
        assert not np.any((d(z[ij.index((i,j))],k)-d(z[ij.index((i,k))],j)+d(z[ij.index((j,k))],i))%p)
def per(z,p):
    a=[]
    for b,(i,j) in enumerate(ij):
        q=z[b].sum(axis=(i,j))%p
        assert q.max()==q.min()
        a.append(q.max())
    return np.array(a)
for p in [2,3,4,5,6]:
    for _ in range(25):
        z=rng.integers(p,size=6)
        B=np.zeros((6,*shape),dtype=int)
        for b,(i,j) in enumerate(ij):
            sl=[slice(None)]*4;sl[i]=sl[j]=-1
            B[b][tuple(sl)]=z[b]
        def f():return rng.integers(p,size=(4,*shape))
        a=f(); c=rng.integers(p,size=B.shape)*(rng.random(B.shape)<.001)
        raw=B+curl(a)+c
        gl=np.zeros_like(B)
        end=f()
        rb=np.zeros(3,dtype=int)
        for i in range(6):
            alpha=f()
            for u in (2*i,(2*i+2)%12):alpha[1:,u]=end[1:,u]
            corr=c+curl(alpha)
            zz=(raw-corr)%p
            gl[:,2*i:2*i+2]=zz[:,2*i:2*i+2]
            for j in range(3):
                sl=[slice(2*i,2*i+2),0,0,0];sl[j+1]=slice(None)
                part=zz[j][tuple(sl)]
                # Temporal reversal of the oriented ribbon, then the adjoint's conjugation
                rb[j]+=part.sum() if not i%2 else -(-part[::-1]).sum()
        close(gl,p)
        assert np.array_equal(per(gl,p),z)
        assert np.array_equal(rb%p,z[:3])
print('B5-6: 125 glued cochain tests, six time intervals, 5 coefficient groups passed')


def check_winding_inequality():
    """Test Schatten powers in W1/W2 with unequal matrix dimensions."""
    rng = np.random.default_rng(935)
    power = np.linalg.matrix_power
    for trial in range(100):
        x = rng.normal(size=(5, 5)) + 1j * rng.normal(size=(5, 5))
        y = rng.normal(size=(7, 7)) + 1j * rng.normal(size=(7, 7))
        T = x.conj().T @ x / np.linalg.norm(x, 2)**2
        D = y.conj().T @ y / np.linalg.norm(y, 2)**2
        M = rng.normal(size=(7, 5)) + 1j * rng.normal(size=(7, 5))
        if trial % 2:
            M = np.linalg.qr(M)[0]
        s, h, p, k = 1, 2, 2, 3 + trial % 3
        N = 2 * k * (s + h)
        Z = np.trace(power(T, N)).real
        A = power(D, s) @ M @ power(T, h)
        H = np.trace(power(A.conj().T @ A, k)).real / Z
        F = np.trace(M.conj().T @ power(D, 2*p) @ M @ power(T, N-2*p)).real / Z
        P = np.trace(power(D, N)).real / Z
        assert 0 <= F <= H**(1/k) * P**(2*(p-s)/N) + 1e-10
        u, v = .8, .6
        lhs = (F / (u**(4*p)*v**2)) / (H / (u**(4*s)*v**2)**k)**(1/k)
        assert np.isclose(lhs, F / H**(1/k) / u**(4*(p-s)))
    print("W1/W2: 100 matrix and normalisation checks passed")


check_winding_inequality()


def check_buffered_inequality():
    """Check the second inequality of W3 for unequal end operators."""
    rng = np.random.default_rng(20261224)
    power = np.linalg.matrix_power
    for step in (5, 7, 9, 11):
        N, s, h, p = 2 * step**2, 1, step - 3, 2
        k = N // (2 * (s + h + 2))
        assert 2*k*(s+h+2) == N and N > 2*p+4+2*h
        for _ in range(25):
            def random_matrix():
                return rng.normal(size=(5, 5)) + 1j*rng.normal(size=(5, 5))

            x, y = random_matrix(), random_matrix()
            T = x.conj().T @ x / np.linalg.norm(x, 2)**2
            D = y.conj().T @ y / np.linalg.norm(y, 2)**2
            M1, M2 = random_matrix(), random_matrix()
            Z = np.trace(power(T, N)).real
            C = np.trace(power(D, N)).real / Z
            H = []
            for M in (M1, M2):
                A = power(D, s) @ M @ power(T, h)
                H.append(np.trace(power(A.conj().T @ A, k)).real / Z)
            observed = np.trace(M2.conj().T @ power(D, 2*p) @ M1 @ power(T, N-2*p-4)) / Z
            bound = (H[0]*H[1])**(1/(2*k)) * C**(2*(p-s)/N)
            assert abs(observed) <= bound*(1+1e-10)
    print("W3: 100 checks with different end operators passed")


check_buffered_inequality()


def check_charged_ribbons():
    """Check both transition signs and the passage from a ribbon to its edges."""
    rng = np.random.default_rng(19043)
    for modulus in (2, 3, 4, 5, 6):
        for _ in range(20):
            def one_form():
                return rng.integers(modulus, size=(4, *shape))

            xi, alpha = one_form(), one_form()
            bulk = rng.integers(modulus, size=(6, *shape))
            cy = bulk + curl(xi)
            cx = cy + curl(alpha)
            z = bulk  # Untwisted lifts in the section z = c_bulk.
            surface = (cy-z)[0, :, :, 0, 0]
            middle = (cx-z)[0, :, :, 0, 0]
            # The ribbon may cross the periodic seam in either direction.
            x, y = rng.integers(shape[:2])
            xs = (x+np.arange(8)) % shape[0]
            for length in (4, 6):
                ys = (y+np.arange(length)) % shape[1]

                def boundary(form, left, width):
                    legs = (left+np.arange(width)) % shape[0]
                    right = (left+width) % shape[0]
                    return (form[1, right, ys, 0, 0].sum() - form[1, left, ys, 0, 0].sum()
                            + form[0, legs, y, 0, 0].sum()
                            - form[0, legs, (y+length) % shape[1], 0, 0].sum())

                target = surface[np.ix_(xs, ys)].sum()
                assert (target-boundary(xi, x, 8)) % modulus == 0
                switched = (surface[np.ix_(xs[[0, -1]], ys)].sum()
                            + middle[np.ix_(xs[1:-1], ys)].sum()
                            - boundary(alpha, xs[1], 6))
                assert (target-switched) % modulus == 0
    print("T1/T4: 200 rectangular and winding ribbon comparisons passed")


def check_charged_powers():
    """Check the combined exponent and the common perimeter cancellation exactly."""
    from fractions import Fraction
    for L in (7, 9, 11, 31):
        for j in (2, 3, 4):
            N = 2*L**j
            k = N // (2*L)
            a = Fraction(2, N)
            assert 4*k*Fraction(1, k) + 2*(2*N*k)*Fraction(1, N*k) == 8
            assert 2*k*Fraction(1, k) == 2
            assert (a*a) * (N**2//4) == 1
            cuts = [(L+4)//2, (L+4)//2+N//2]
            for cut in cuts:
                assert 4 < cut % (2*L) < 2*L
    print("T2/T12: 12 exact exponent and cut checks passed")


def check_charged_reflection():
    """Compare the shifted half sums to the zero-flux squares in T3."""
    rng = np.random.default_rng(518)
    count = 0
    for kernel in ((2,), (3,), (4,), (2, 2)):
        shape = (5,) + kernel*3
        axes = tuple(range(1, len(shape)))
        left, right = (rng.normal(size=shape)+1j*rng.normal(size=shape)
                       for _ in range(2))
        for shift in np.ndindex(*shape[1:]):
            value = np.vdot(np.roll(right, shift, axis=axes), left)
            assert abs(value)**2 <= np.vdot(left, left).real*np.vdot(right, right).real
            count += 1
    # A symmetric kernel with positive entries and both signs of eigenvalues.
    T = np.array([[.2, .8], [.8, .2]])
    eig, U = np.linalg.eigh(T)
    assert eig[0] < 0 < eig[1]
    modulus = (U * abs(eig)) @ U.T
    for k in range(1, 21):
        assert np.allclose(np.linalg.matrix_power(T, 2*k),
                           np.linalg.matrix_power(modulus, 2*k))
    print(f"T2/T3: 20 even powers and {count} shifted half sums passed")


check_charged_ribbons()
check_charged_powers()
check_charged_reflection()


def check_charged_selections():
    """Compare the full disjoint-slot expansion with a sum over shared records."""
    rng = np.random.default_rng(3411)

    def product(terms):
        # Each entry is a slot mask and its coefficient. Repeated slots vanish.
        poly = {0: 1}
        for mask, coeff in terms:
            out = poly.copy()
            for old, value in poly.items():
                if old & mask == 0:
                    out[old | mask] = out.get(old | mask, 0) + value*coeff
            poly = out
        return poly

    for _ in range(60):
        # Three cycles with four slots each. Coefficients are exact integers.
        cycles = [15 << (4*i) for i in range(3)]
        slot = [1 << i for i in range(12)]
        bare = [(s, int(rng.integers(1, 4))) for s in slot]
        phases = rng.choice([-1, 1], size=12)
        delta = [(s, u*(int(p)-1)) for (s, u), p in zip(bare, phases)]
        dressed = [(s, u*int(p)) for (s, u), p in zip(bare, phases)]
        assert product(bare + delta) == product(dressed)
        local = [product(dressed[4*i:4*i+4] + [(3 << (4*i), -3)]) for i in range(3)]
        shared = []
        for _ in range(7):
            a, b = rng.choice(3, 2, replace=False)
            pair = slot[4*a+rng.integers(4)] | slot[4*b+rng.integers(4)]
            shared.append((pair, int(rng.integers(-2, 3))))
        full = product(dressed + [(3 << (4*i), -3) for i in range(3)] + shared)
        factors = (1, 2, -1)
        direct = 0
        for subset in itertools.product((0, 1), repeat=3):
            mask, weight = 0, 1
            for i, selected in enumerate(subset):
                if selected:
                    mask |= cycles[i]
                    weight *= -factors[i]
            direct += weight*full.get(mask, 0)
        grouped = 0
        for mask, coeff in product(shared).items():
            for i, cycle in enumerate(cycles):
                covered = mask & cycle
                coeff *= int(covered == 0) - factors[i]*local[i][cycle ^ covered]
            grouped += coeff
        assert direct == grouped
    print("R1/R6: 60 exact checks of slot replacement and signed selections passed")


check_charged_selections()


# Synthetic transfer and flux data test the finite identities in Sections 2,
# 6, 10 and 11. They do not test the analytic cutoff estimates.
THETA = 19 / (81 + 10 * math.sqrt(62))


def check_exchange():
    """Sum temporal characters before keeping the trivial block."""
    # Non-symmetric half kernels on (Z/3)^3, including non-real characters.
    kernels = {
        (0, 0, 0): np.array([[4, 2], [0, 1]]),
        (2, 0, 1): np.array([[1, 3], [3, 0]]),
        (0, 2, 2): np.array([[2, 0], [4, 2]]),
        (1, 2, 0): np.array([[0, 1], [1, 3]]),
    }
    blocks = []
    for chi in itertools.product(range(3), repeat=3):
        a = sum(np.exp(2j * np.pi * (np.dot(chi, u) % 3) / 3) * k
                for u, k in kernels.items())
        blocks.append(a.conj().T @ a)
    assert np.linalg.eigvalsh(blocks).max() <= np.linalg.eigvalsh(blocks[0]).max() + 1e-10
    for j in (1, 2):
        direct = 0
        for labels in itertools.product(kernels, repeat=2*j):
            if any(sum((-1)**i * x for i, x in enumerate(col)) % 3 for col in zip(*labels)):
                continue
            a = np.eye(2, dtype=int)
            for i, u in enumerate(labels):
                a = a @ (kernels[u] if i % 2 else kernels[u].T)
            direct += np.trace(a)
        total = sum(np.trace(np.linalg.matrix_power(b, j)) for b in blocks)
        np.testing.assert_allclose(total, 27 * direct, rtol=1e-13)

    def ratio(weights):
        return Fraction(sum(weights)**2, sum(x*x for x in weights))

    # Prefixes of all ordered tuples realise every retained subset.
    checked = 0
    for tail in itertools.product(range(13), repeat=4):
        a = ratio((12,) + tail)
        if a >= 2:
            continue
        checked += 1
        for i in range(len(tail) + 1):
            assert ratio((12,) + tail[:i]) <= a
        s = Fraction(sum(tail), 12)
        assert s < 1 and (1+s)**2 / (1+s*s) <= a
    assert checked > 100
    # The implication can fail above two, even retaining a largest weight.
    w = [100] + [1]*300
    assert ratio(w) > ratio(w + [100])
    assert math.isclose((1+THETA)**2 / (1+THETA**2), 100/81, rel_tol=1e-14)
    print('Temporal character gluing, compression and sharp sector constant passed')


def check_flux_marginal():
    """Test slice positivity without assuming a positive full transform."""
    def axis_bound(z):
        q = len(z)
        for axis in range(3):
            a = np.moveaxis(z, axis, 0)
            mass = a.sum(axis=(1, 2))
            if np.any(a.max(axis=(1, 2)) > a[:, 0, 0]):
                return False
            if np.any(q*q * (a[0, 0, 0] - a[:, 0, 0]) < mass[0] - mass):
                return False
        return True

    # Exhaust all arrays on (Z/2)^3 with entries 0, 1, 2.
    data = np.array(list(itertools.product(range(3), repeat=8))[1:]).reshape(-1, 2, 2, 2)
    for pair in itertools.combinations((1, 2, 3), 2):
        data = data[(np.fft.fftn(data, axes=pair).real >= 0).all(axis=(1, 2, 3))]
    assert (np.fft.fftn(data, axes=(1, 2, 3)).real < 0).any()
    ties = 0
    for z in data:
        assert axis_bound(z)
        if z.flat[0] in z.flat[1:]:
            ties += 1
            assert any(np.diff(np.moveaxis(z, i, 0).sum(axis=(1, 2))).item() == 0
                       for i in range(3))
    assert ties
    # Entrywise positivity alone is insufficient. The q^2 factor can be attained.
    assert not axis_bound((np.indices((2, 2, 2)).sum(axis=0) <= 1).astype(int))
    for q in (2, 3, 4, 5):
        z = 2 + sum(i * (v == 0) for i, v in enumerate(np.indices((q, q, q)), 1))
        assert axis_bound(z)
        for i in range(3):
            a = np.moveaxis(z, i, 0)
            assert a[0].sum() - a[1].sum() == q*q * (a[0, 0, 0] - a[1, 0, 0])

    # Gamma = Z/2 x Z/2. Two signs separate, one sign misses a subgroup.
    cells = list(itertools.product(range(4), repeat=3))
    for a, b in itertools.product(range(1, 5), repeat=2):
        z = {m: 1 + math.prod(1 + a*((v & 1) == 0) + b*((v & 2) == 0) for v in m)
             for m in cells}
        total = sum(z.values())
        c = {k: Fraction(sum(w * (-1 if x[0] & k else 1) for x, w in z.items()), total)
             for k in (1, 2)}
        delta = min(sum(2*c[k] for k in c if h & k) for h in (1, 2, 3)) / 64
        assert delta > 0
        for m in cells[1:]:
            assert z[0, 0, 0] - z[m] >= delta * total
            assert z[m] * (1+delta) <= z[0, 0, 0] * (1-delta)
    hidden = [m for m in cells if all(x % 2 == 0 for x in m)]
    assert (2, 0, 0) in hidden and all((-1)**m[0] == 1 for m in hidden)
    for q, c in itertools.product((2, 3, 4, 5, 23), (0.75, 1e-5, 1e-85)):
        delta = c / q**2
        n = math.ceil(math.log(delta) / math.log(THETA))
        assert THETA**n <= delta < THETA**(n-1)
        assert -math.log1p(-delta) / n > 0
        # Use rational arithmetic so 1-delta is distinguished from 1.
        d0, b0 = Fraction(delta), Fraction(THETA)
        assert (1+b0**n) * (1-d0) / (1+d0) <= 1-d0
    print('Flux marginals, separating characters and charged period passed')


def check_cover_moments():
    """Recover repeated levels from powers of L, then test both gap endpoints."""
    def moment(weights, n):
        return sum(x**n for x in weights)

    L, J = 3, 4
    for g, d in ((1, 2), (2, 1), (3, 3)):
        x = [Fraction(1)] * g + [Fraction(1, 2)] * d + [Fraction(1, 5)]
        f = [moment(x, L**j) for j in range(J+1)]
        ratios = [f[j]**L / f[j+1] for j in range(J)]
        # Exponentiate the telescope, clearing all roots.
        assert f[0]**(L**J) == f[J] * math.prod(
            v**(L**(J-1-j)) for j, v in enumerate(ratios))
        scaled = (ratios[-1] - g**(L-1)) * 2**(L**(J-1))
        assert abs(scaled - L*g**(L-2)*d) < Fraction(1, 10**5)
        for k, v in enumerate(x):
            r = L**J
            assert v**r <= f[-1] - moment(x[:k], r) <= v**(r-1) * f[0]

    def ratio_squared(weights, r):
        return Fraction(moment(weights, r)**3, moment(weights, 3*r))

    for weights in ((1, 1), (8, 8, 1), (8, 8, 2, 1)):
        for r in (3, 5):
            v2 = ratio_squared(weights, r)
            assert v2 >= 4 and (v2 == 4) == (len(weights) == 2)
    # A simple vacuum can also give V > 2.
    assert ratio_squared((10, 9, 9), 3) > 4

    def interval(p, r, eta=0, xi=0):
        v = math.sqrt(ratio_squared(p, r))
        z_lo = float(moment(p, 3*r))**(1/(3*r)) * math.exp(-xi)
        v_lo, v_hi = v * math.exp(-eta), v * math.exp(eta)
        lo, hi = 0., math.inf
        if v_hi < 2:
            y = (v_hi-1)*(v_hi+1)
            h = 2*y / (3+y+math.sqrt((3-y)*(3+3*y)))
            lo = -math.log(h)/r
        if v_lo > 1:
            hi = math.log((1/z_lo-1)/math.expm1(2*math.log(v_lo)/3))/(r-1)
        return lo, hi

    checked = 0
    for tail in itertools.combinations_with_replacement(range(1, 11), 3):
        weights = (10,) + tail[::-1]
        p = [Fraction(v, sum(weights)) for v in weights]
        for r in (3, 5, 7):
            v2 = ratio_squared(p, r)
            if v2 >= 4:
                continue
            checked += 1
            s = moment(p, r)/p[0]**r - 1
            assert (1+s)**3/(1+s**3) <= v2
            lo, hi = interval(p, r)
            true = math.log(10/weights[1])
            assert lo - 1e-9 <= true <= hi + 1e-9
            old_lo = -math.log(math.sqrt(v2)-1)/r
            cap = max(2, 1 / float(p[0]))
            old_hi = math.log(1.5*math.sqrt(cap)*(cap-1)/(math.sqrt(v2)-1))/(r-1)
            assert old_lo <= lo + 1e-9 and hi <= old_hi + 1e-9
            outer_lo, outer_hi = interval(p, r, 1e-5, 1e-4)
            assert outer_lo <= lo and hi <= outer_hi
    assert checked > 200
    for x in (Fraction(1, 100), Fraction(1, 3), Fraction(9, 10), Fraction(99, 100)):
        lo, hi = interval((1/(1+x), x/(1+x)), 3)
        assert math.isclose(lo, -math.log(x), abs_tol=1e-9) and lo <= hi + 1e-9
    p = [Fraction(v, 7) for v in (4, 2, 1)]
    np.testing.assert_allclose(interval(p, 3), [0.6531289938998239, 0.8393838021153841])
    assert interval(p, 3, 1, 1) == (0., math.inf)
    print('Sparse covers, degeneracies and', checked, 'two-period gap intervals passed')


def check_word_blocks():
    """Recover each closed block trace with a twofold excited energy."""
    x = np.array([Fraction(1), Fraction(1, 2), Fraction(1, 2)])
    a = np.array([[-1, 2, 1], [0, -1, 3], [-4, 1, 5]])
    b = np.array([[3, 3, 1], [-1, 4, 1], [-2, 1, -5]])

    def split(t1, t2, y1, y2):
        # y(t) = c0 + c1*2^(-t)
        c1 = (y1-y2)/(x[1]**t1 - x[1]**t2)
        return y1 - c1*x[1]**t1, c1

    recovered = []
    for gap in (1, 2):
        s, t = 9-2-gap, 27-2-gap
        # Close the two words at beta = 9 and 27 before varying the interior gap.
        word = a @ np.diag(x**gap) @ b
        recovered.append(split(s, t, word.diagonal() @ (x**s), word.diagonal() @ (x**t)))
    blocks = [np.diag([1, 0, 0]), np.diag([0, 1, 1])]
    for i, p in enumerate(blocks):
        actual = split(1, 2, recovered[0][i], recovered[1][i])
        assert actual == tuple(np.trace(p @ a @ q @ b) for q in blocks)

    # A common unitary preserves even complex mixed traces. A change on an
    # invisible block leaves the vacuum data unchanged but changes a trace.
    u = np.array([[1, 0, 0], [0, .6, .8j], [0, .8j, .6]])
    for labels in itertools.product(blocks, repeat=3):
        for signs in itertools.product((False, True), repeat=3):
            def closed(operators):
                y = np.eye(3)
                for proj, op, adj in zip(labels, operators, signs):
                    y = y @ proj @ (op.conj().T if adj else op)
                return np.trace(y)
            ops = [a, b, a]
            assert abs(closed(ops) - closed([u @ op @ u.conj().T for op in ops])) < 1e-11
    p, q = blocks
    assert np.trace(p @ (p+q)) == np.trace(p @ (p+2*q))
    assert np.trace(q @ (p+q)) != np.trace(q @ (p+2*q))
    print('Closing and interior energies, common block rotations and hidden blocks passed')


def check_word_visibility():
    """First energy log 2 has multiplicity two. The last word misses it."""
    x = np.array([Fraction(1), Fraction(1, 2), Fraction(1, 2), Fraction(1, 4)])
    words = np.array([
        [[1, 2, 0, 1], [2, 1, -1, 0], [0, 1, 3, 0], [1, 0, -1, 1]],
        [[-1, 2, 0, 0], [1, 0, 2, 1], [2, 0, 1, 1], [-2, -3, 0, 2]],
        [[2, 1, 0, 0], [0, 1, 0, 0], [0, 2, 1, 0], [3, -1, 0, 1]],
    ], dtype=object)
    widths = [1, 2, 3]

    def connected(r, beta):
        f = sum(x**beta)
        mu = [a.diagonal() @ (x**(beta-w)) / f for a, w in zip(words, widths)]
        c = np.empty((3, 3), dtype=object)
        for i, j in itertools.product(range(3), repeat=2):
            t = beta-r-widths[i]-widths[j]
            assert t > 0
            val = np.trace(words[i].T @ np.diag(x**r) @ words[j] @ np.diag(x**t))
            c[i, j] = val/f - mu[i]*mu[j]
        return c

    r = 27
    # Retain rational arithmetic even when the return signal is tiny.
    d3 = sum(x**r)**3 / sum(x**(3*r))
    c = connected(r, 3*r)
    first = words[:, 1:3, 0]
    assert np.linalg.eigvalsh(c.astype(float)).min() >= 0
    assert np.max(abs(3*c/(d3-1) - (first @ first.T)*Fraction(1, 2))) < Fraction(1, 10000)
    assert abs(connected(r, r*r)[2, 2]*4**r - 9) < Fraction(1, 10**10)

    # Complex half-period centring without self-adjointness.
    h = np.diag([1., 1/3, 1/4])
    a = np.array([[2j, 0, 1], [3, -2, 0], [-1j, 2, 1]])
    f = np.vdot(h, h)
    mean = np.vdot(h, a)/f
    v = np.vdot(a, a).real/f - abs(mean)**2
    np.testing.assert_allclose(np.linalg.norm(a - mean*h)**2, f*v)
    assert np.linalg.norm(a[1:, 0])**2 <= f*v
    print('Thermal visibility, missed first level and half-period centring passed')


check_exchange()
check_flux_marginal()
check_cover_moments()
check_word_blocks()
check_word_visibility()
