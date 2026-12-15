"""Finite checks for the marginalization argument. Python 3 and NumPy."""
from fractions import Fraction
from itertools import combinations
import numpy as np


def check_counterexample():
    off = Fraction(3, 4)
    partial = Fraction(2, 5)
    assert 1 - off**2 > 0
    assert 2 * partial - off**2 == Fraction(19, 80)
    assert (partial - off**2)/2 == Fraction(-13, 160)
    print("Counterexample, full determinant 19/80 and partial minimum -13/160")


def check_geometry():
    for k in range(200, 20101):
        n = k // 200
        assert 7*n < 8*n < 16*n < (k // 2)/4
        assert 2*(k // 2) <= k
        assert 2*k-16*n > k
    print("Integer collar inequalities checked for 19,901 lengths")


def check_localization():
    """Four-dimensional lifted coordinates on a skew quotient."""
    rng = np.random.default_rng(945)
    centers = np.array([[0, 0, 0, 0], [0, 0, 470, 0], [0, 0, 0, 470]])
    # Third and fourth periods are 1100, first two span a tilted square.
    points = np.vstack([c+rng.integers(-19, 20, size=(49,4)) for c in centers])
    points = np.vstack([centers, points, [1100, 550, 0, -1]])
    def dist(diff):
        axes = np.abs((diff[...,2:]+550)%1100-550).max(axis=-1)
        # All first two differences have norm below 1.1 period lengths.
        xy = np.minimum.reduce([
            np.abs(diff[...,:2] + np.array([2*i-j,i+2*j])*550).max(axis=-1)
            for i in range(-2,3) for j in range(-2,3)])
        return np.maximum(xy,axes)
    d = dist(points[:,None,:] - points[None,:,:])
    assert d[0,-1] == 1
    assert np.min(d[:3,:3][np.triu_indices(3,1)]) > 2*200+2
    W = rng.normal(size=d.shape)*np.exp(-d/220)
    H = (W+W.T)/2
    H += np.diag(1+np.abs(H).sum(axis=1))
    J2 = (np.abs(H)*(1+d*d)).sum(axis=1).max()
    Q = lambda z: z @ H @ z / 2
    worst = 0.
    for B in range(8):
        S = [p for p in range(3) if B & (1 << p)]
        t = np.clip((d[:, S] - 8)/8, 0., 1.)
        near = np.where(t<1, np.cos(t*np.pi/2), 0.)
        far = np.sin(np.min(t, axis=1, initial=1.)*np.pi/2)
        weights = np.column_stack([far,near])
        assert np.max(np.abs((weights**2).sum(axis=1)-1)) < 2e-15
        delta = ((weights[:,None,:]-weights[None,:,:])**2).sum(axis=-1)
        assert (delta <= np.minimum(4,3*(np.pi/16)**2*d**2)+1e-14).all()
        for _ in range(10):
            z = rng.normal(size=len(points))
            err = sum(Q(row*z) for row in weights.T)-Q(z)
            rhs = -(z @ (H*delta) @ z)/4
            assert abs(err) <= (3*np.pi**2/1024)*J2*(z@z)
            worst = max(worst,abs(err-rhs)/(1+Q(z)))
    assert worst < 2e-14
    print(f"80 skew-quotient localization checks, maximum scaled residual {worst:.3e}")


def run():
    check_counterexample()
    check_geometry()
    check_localization()
    rng = np.random.default_rng(20261213)
    # Periodic translation invariant covariance followed by nonconstant
    # scaling. Replace the masked precision by the identity on the mask
    # and keep the original principal restriction elsewhere.
    n, K = 1600, 200
    N = K // 200
    cells = np.arange(n)
    centers = [20, 530, 1070]
    dist = lambda j: np.minimum((cells-j) % n, (j-cells) % n)
    base = 0.1 * np.exp(-dist(0)/40)
    base[0] += 1
    eig = np.fft.rfft(base).real
    assert eig.min() > 0
    scale = rng.uniform(0.75, 1.35, n)
    mask = np.array([3, 329, 521, 525, 830, 1070, 1104, 1298])
    m = min(1., scale.min()**2 / eig.max(), eig.min() / scale.max()**2)
    I = np.eye(n)[:, mask]
    def columns(S):
        return base[(cells[:,None]-S[None,:]) % n] / scale[:,None] / scale[S][None,:]
    U = columns(mask)
    def cov(S):
        V = columns(S)
        return V - U @ np.linalg.solve(U[mask], V[mask]) + I @ I[S].T
    def precision(v):
        w = v.copy()
        w[mask] = 0
        out = scale*np.fft.irfft(np.fft.rfft(scale*w)/eig, n=n)
        out[mask] = v[mask]
        return out
    def quad(v):
        return v @ precision(v)
    def check(error, tol=5.e-11):
        assert error <= tol, (error, tol)
        return error
    worst_stat = worst_energy = max_interaction = 0.
    count = 0
    for order in range(4):
        for chosen in combinations(centers, order):
            count += 1
            if not chosen:
                v = rng.normal(size=n)
                assert quad(v) >= m*(v@v)
                continue
            sets = [np.flatnonzero(dist(c)<=8*N) for c in chosen]
            S = np.concatenate(sets)
            F = np.ones(n, dtype=bool)
            F[S] = False
            C = cov(S)
            Cov = C[S]
            D = np.linalg.inv(Cov)
            V = np.zeros_like(Cov)
            sep = np.zeros_like(D)
            i = 0
            for A in sets:
                a = slice(i,i+len(A))
                V[a,a] = cov(A)[A]
                sep[a,a] = np.linalg.inv(V[a,a])
                i += len(A)
            check(np.max(np.abs(Cov - Cov.T)))
            assert np.linalg.eigvalsh(Cov).min() >= m
            assert np.linalg.eigvalsh(V).min() >= m
            interaction = np.linalg.norm(D-sep, 2)
            max_interaction = max(max_interaction, interaction)
            assert interaction <= np.linalg.norm(Cov-V, np.inf)/m**2 + 1.e-12
            for _ in range(10):
                boundary = rng.uniform(-0.02,0.02,len(S))
                boundary[np.isin(S,chosen)] = rng.uniform(-1,1,len(chosen))
                extension = C @ (D @ boundary)
                check(np.max(np.abs(extension[S] - boundary)))
                worst_stat = max(worst_stat,check(np.max(np.abs(precision(extension)[F]))))
                trunc = extension.copy()
                trunc[np.minimum.reduce([dist(c) for c in chosen]) > 16*N] = 0
                marginal = boundary @ D @ boundary
                for trial in [trunc, extension + F*rng.normal(size=n)*100.]:
                    error = abs(quad(trial) - marginal - quad(trial-extension))/(1+abs(quad(trial)))
                    worst_energy = max(worst_energy,check(error))
    print("Selections incl. empty", count, "  Conditional extensions", 10*(count-1))
    print(f"Maximum exterior stationarity error {worst_stat:.3e}")
    print(f"Maximum scaled energy identity error {worst_energy:.3e}")
    print(f"Largest norm of joint minus separate precision {max_interaction:.3e}")
    print("Finite checks passed. No test of the nonlinear gauge estimates.")


if __name__ == "__main__":
    run()
