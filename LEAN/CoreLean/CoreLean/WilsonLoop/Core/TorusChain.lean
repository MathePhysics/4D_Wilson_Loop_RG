module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import CoreLean.WilsonLoop.Core.MinimalSequence

@[expose] public section

/-!
# The torus chain `𝔗_∞` and the tori which admit a step

[WL] (Section 4.1, before `eq:beta-definition`) takes the coefficients of the `β`-function in
infinite volume, as limits along the chain `𝔗_∞` of the tori of the periods `2L^m u`, `m ≥ 0`, each
of which covers the ones before.  In the units of the step `n` the torus `𝕋_m` has the side
`ℓ^{(n)}_m = 2L^{m+K-n}`, and it *admits the step `n`* if `ℓ^{(n)}_m ≥ 64 M`; then it admits every
earlier step.

## Main definitions

* `CoreLean.WilsonLoop.Scales.torusChain L hL h3 n e m`: the scales of the torus `𝕋_m` of the
  chain for the step `n + 1`, in which `T^{(n+1)}` is the top lattice.
* `CoreLean.WilsonLoop.Scales.AdmitsStep S M j`: the torus admits the step `j` for the block size
  `M`.

## Main statements

* `CoreLean.WilsonLoop.Scales.AdmitsStep.of_le`, `AdmitsStep.mono_blockSize`,
  `AdmitsStep.torusChain_mono`: a torus which admits a step admits the earlier steps, the step for
  a smaller block size, and the step on the larger tori of the chain.
* `CoreLean.WilsonLoop.Scales.eventually_admitsStep_torusChain`: the tori of the chain eventually
  admit the step.
* `CoreLean.WilsonLoop.Scales.cellNum_torusChain`,
  `CoreLean.WilsonLoop.Scales.cellNum_succ_torusChain_le_cellNum`: the sides of `𝕋_m` in the
  units of the levels `i ≤ n + 1`, at least the side `2L^{e+m+1}` in the units of the step;
  `CoreLean.WilsonLoop.Scales.cellNum_torusChain_add_sub`: `𝕋_m` of the step `n + 1` is `𝕋_{m+n-j}`
  of the step `j + 1`.

## Implementation notes

Only the scales `≤ n + 1` enter the objects of the step `n + 1`, so the scales of `𝕋_m` are taken
with `k = n + 1` steps and `m_𝕋 = e + m + 1`: `T^{(n+1)}` has `2L^{e+m+1}` points per side.  This
is the chain of [WL] shifted in `m` (and taken independently of the number `K` of steps), which
does not change limits along it; the shift makes `e ≤ m_𝕋` and `1 ≤ m_𝕋` hold for every `m`.

## References

* [WL] Section 4.1 (`sec:flow-coefficients`), `eq:beta-definition`.
-/

open Filter

namespace CoreLean.WilsonLoop

namespace Scales

/-! ### The torus chain -/

/-- **The torus `𝕋_m` of the chain `𝔗_∞` for the step `n + 1`** ([WL] Section 4.1): the scales
with the blocking factor `L`, `k = n + 1` steps and `m_𝕋 = e + m + 1`, so that the lattice
`T^{(n+1)}` of the step has `2L^{e+m+1}` points per side (`cellNum_succ_torusChain`).  The index is
shifted by `e + 1` against [WL]'s, which makes `e ≤ m_𝕋` hold for the block size `M = L^e`. -/
def torusChain (L : ℕ) (hL : Odd L) (h3 : 3 ≤ L) (n e m : ℕ) : Scales where
  L := L
  odd_L := hL
  three_le_L := h3
  k := n + 1
  mT := e + m + 1
  one_le_mT := by omega

variable {L : ℕ} {hL : Odd L} {h3 : 3 ≤ L} {n e m : ℕ}

@[simp]
theorem torusChain_L : (torusChain L hL h3 n e m).L = L := rfl

@[simp]
theorem torusChain_k : (torusChain L hL h3 n e m).k = n + 1 := rfl

@[simp]
theorem torusChain_mT : (torusChain L hL h3 n e m).mT = e + m + 1 := rfl

/-- The block exponent `e` is at most `m_𝕋` on every torus of the chain. -/
theorem le_mT_torusChain : e ≤ (torusChain L hL h3 n e m).mT := by
  simp only [torusChain_mT]
  omega

/-- `T^{(n+1)}` has `2L^{e+m+1}` points per side on `𝕋_m`. -/
@[simp]
theorem cellNum_succ_torusChain :
    (torusChain L hL h3 n e m).cellNum (n + 1) = 2 * L ^ (e + m + 1) := by
  simp [cellNum]

/-- `T^{(i)}`, `i ≤ n + 1`, has `2L^{e+m+1+(n+1-i)}` points per side on `𝕋_m`. -/
theorem cellNum_torusChain {i : ℕ} (hi : i ≤ n + 1) :
    (torusChain L hL h3 n e m).cellNum i = 2 * L ^ (e + m + 1 + (n + 1 - i)) := by
  simp only [cellNum, torusChain_k, torusChain_mT]
  congr 2
  omega

/-- On `𝕋_m` every lattice `T^{(i)}`, `i ≤ n + 1`, has at least the `2L^{e+m+1}` points per side
of `T^{(n+1)}`. -/
theorem cellNum_succ_torusChain_le_cellNum {i : ℕ} (hi : i ≤ n + 1) :
    2 * L ^ (e + m + 1) ≤ (torusChain L hL h3 n e m).cellNum i := by
  rw [cellNum_torusChain hi]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))

/-- **The torus `𝕋_m` of the step `n + 1` is the torus `𝕋_{m+n-j}` of the step `j + 1`**, `j ≤ n`:
the lattices `T^{(i)}` have the same numbers of points per side on the two, since `m_𝕋 + k` is the
same. -/
theorem cellNum_torusChain_add_sub {j : ℕ} (hj : j ≤ n) (i : ℕ) :
    (torusChain L hL h3 j e (m + (n - j))).cellNum i = (torusChain L hL h3 n e m).cellNum i := by
  simp only [cellNum, torusChain_k, torusChain_mT]
  congr 2
  omega

/-! ### The tori which admit a step -/

/-- **The torus admits the step `j`** for the block size `M` ([WL] Section 4.1): its side in the
units of `a_j`, the number of points per side of `T^{(j)}`, is at least `64 M`. -/
def AdmitsStep (S : Scales) (M j : ℕ) : Prop :=
  64 * M ≤ S.cellNum j

/-- A torus which admits a step admits every earlier step ([WL] Section 4.1). -/
theorem AdmitsStep.of_le {S : Scales} {M j i : ℕ} (h : S.AdmitsStep M j) (hij : i ≤ j) :
    S.AdmitsStep M i :=
  h.trans <| Nat.mul_le_mul_left 2 <| Nat.pow_le_pow_right S.L_pos (by omega)

/-- A torus which admits a step for a block size admits it for every smaller block size. -/
theorem AdmitsStep.mono_blockSize {S : Scales} {M M' j : ℕ} (h : S.AdmitsStep M j) (hM : M' ≤ M) :
    S.AdmitsStep M' j :=
  (Nat.mul_le_mul_left 64 hM).trans h

/-- A torus of the chain which admits a step admits it on every larger torus of the chain: the
number of points per side of `T^{(j)}` grows with `m`. -/
theorem AdmitsStep.torusChain_mono {M j m' : ℕ} (h : (torusChain L hL h3 n e m).AdmitsStep M j)
    (hm : m ≤ m') : (torusChain L hL h3 n e m').AdmitsStep M j :=
  h.trans <| Nat.mul_le_mul_left 2 <| Nat.pow_le_pow_right (L_pos _) <| by
    simp only [torusChain_k, torusChain_mT]
    omega

/-- On a torus which admits the step `j` for the block size `M = L^e`,
`32 L^e ≤ L^{m_𝕋 + k - j}`, the side of the torus in the units of `a_j` halved. -/
theorem AdmitsStep.thirtyTwo_mul_le {S : Scales} {e j : ℕ} (h : S.AdmitsStep (S.L ^ e) j) :
    32 * S.L ^ e ≤ S.L ^ (S.mT + S.k - j) := by
  unfold AdmitsStep cellNum at h
  omega

/-- **The tori of the chain eventually admit the step `n + 1`**, for the block size `L^e`. -/
theorem eventually_admitsStep_torusChain :
    ∀ᶠ m in atTop, (torusChain L hL h3 n e m).AdmitsStep (L ^ e) (n + 1) := by
  refine eventually_atTop.2 ⟨5, fun m hm ↦ ?_⟩
  have h32 : 32 ≤ L ^ (m + 1) :=
    le_trans (by norm_num) ((Nat.pow_le_pow_left h3 5).trans (Nat.pow_le_pow_right (by omega)
      (by omega)))
  rw [AdmitsStep, cellNum_succ_torusChain]
  calc 64 * L ^ e = 2 * (L ^ e * 32) := by ring
    _ ≤ 2 * (L ^ e * L ^ (m + 1)) := by gcongr
    _ = 2 * L ^ (e + m + 1) := by ring

end Scales

end CoreLean.WilsonLoop
