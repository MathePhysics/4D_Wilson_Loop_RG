module

import CoreLean.ParamFieldV
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.RetainedUnitLinearisingStep
import CoreLean.SmallPlaquettes
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
public import CoreLean.WilsonLoop.Core.TwoRunShiftBounds
import CoreLean.WilsonLoop.Core.CutSource
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.ParameterFieldDecay
import CoreLean.WilsonLoop.Core.ParameterRemainderRows
import CoreLean.WilsonLoop.Core.ParameterResidualSolution
import CoreLean.WilsonLoop.Core.StationaryTest
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
import CoreLean.WilsonLoop.Lattice.PathIncrement

/-!
# The remainder of the moved average at a supported field

Supplement `lem:moved-average`(iii) for a field supported in `Z(σ)`, and the quadratic bound of the
shift `e_T(A')` of Supplement `lem:two-run-linearising`.  The curvature of `U^B` is bounded in `Y`
only.  The remainder `r₁(X)` at a bond reads `X` and `U^B` on the box of the bond, so for a field
`X` on the bonds of `Z(σ)` it vanishes away from `Z(σ)`, and near `Z(σ)` the boxes lie in `Y`.

## Main statements

* `WilsonLoop.retainedTripleResponseNorm_le_of_isFull`: on a sequence with one layer, the norm
  `‖·‖_{1,β}` from the suprema of a form and of its first differences.
* `TwoRunStep.exists_firstRemainder_le_of_dist`: `lem:moved-average`(iii) near `Z^B(σ)`.
* `TwoRunStep.exists_normA_firstRemainder_le_rpow`,
  `TwoRunStep.exists_normA_firstRemainder_le_of_supported`: the norm `‖r₁(X)‖_{1,β}` for a field
  supported in `Z(σ)`, with the factor `(a₀/a_n)^{1-β}` and with the factor `ε_n`.
* `TwoRunStep.unshift_mem_of_mem`: `T^B` preserves the forms supported in `Z(σ)`.
* `MultiscaleAverages.firstRemainder_apply_congr`: the remainder at a bond reads the field on the
  box of the bond.
* `SeqDom.IsFull.dist_le_of_mem_rowBox`, `SeqDom.IsFull.dist_le_of_mem_layerAverageSupport`: the
  box of a row lies near the row.
* `TwoRunStep.exists_norm_Qseq_quadA_row_le_sum`: the kernel of the average `Q^A` at one row.
* `TwoRunStep.exists_Qseq_quadA_row`: the average `Q^A` at one row reads the form near it.
* `TwoRunStep.exists_layerNorm_rowsOf_Qseq_le`: the average `Q^A` to the layer in the suprema.
* `TwoRunStep.IsParameter.normB_unshift_le`, `TwoRunStep.IsParameter.landauValueNorm_unshift_le`:
  `‖T^B(A')‖ ≤ 2 ‖A'‖` for small `A'`, in the norm `‖·‖^B_{1,β₀}` and in the supremum norm.
* `TwoRunStep.exists_normA_shiftError_le_sq`: `‖e_T(A')‖_{1,β} ≤ C ε_n (‖A'‖^B_{1,β₀})²`.

## Implementation notes

* The constants are chosen after the numbers `ν` and before the step.
* The configuration `Ũ` need not be unitary off `Y`.  A Hölder quotient of the differences of
  `r₁(X)` is formed along a shortest path of length at most `a_n`, and if it does not vanish, one
  end of the path is near `Z(σ)`, so that the path runs where `Ũ` is unitary.

## References

* Supplement `lem:moved-average`, `lem:two-run-linearising`, `eq:shifted-argument`,
  `def:two-run-step`, `lem:two-run-parameter-operators`.
* Core `prop:relative-average-order`(ii), `def:operator-triple`, `eq:average-kernels`.
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal PairConcrete
  LatticePaths Transports RelativeAverage RegularAverages
open WalkFamilies (rowsOf)
open BlockFormDirichlet.LayerBump (qseq_rowIndex rowIndex_mem initialFine initialFine_inLat
  rowBox rowBox_dist Xc_subset_rowBox center Qat_congr_config_active)

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### Sequences with one layer -/

/-- On a full sequence of the order `n` every point of the torus has at least the scale `n`. -/
theorem Lattices.SeqDom.IsFull.le_scale {S : SeqDom} {n : ℕ} (h : S.IsFull n)
    (z : Tor (ellT S.L S.mT)) : n ≤ S.toContSeq.D.scale z := by
  by_contra! hlt
  refine (S.toContSeq.D.mem_scale z).2 ?_
  rw [S.D_Ω, h.Ω_eq_univ_of_le hlt]
  exact Set.mem_univ z

/-- On a full sequence of the order `n` the enlargement of `Z` contains the points within `4a_{n+1}`
of `Z`. -/
theorem Lattices.SeqDom.IsFull.mem_enlargement_of_dist {S : SeqDom} {n : ℕ} (h : S.IsFull n)
    {Z : Set (Tor (ellT S.L S.mT))} {p q : Tor (ellT S.L S.mT)} (hp : p ∈ Z)
    (hq : dist q p ≤ 4 * sp S.L S.k (n + 1)) : q ∈ retainedTripleSetEnlargement Z :=
  ⟨p, hp, hq.trans (mul_le_mul_of_nonneg_left (S.sp_mono (Nat.succ_le_succ (h.le_scale p)))
    (by norm_num))⟩

/-- **The norm `‖·‖_{1,β}` from suprema, on a sequence with one layer** (Supplement
`lem:moved-average`(iii), the end of the proof): if `a_n‖A‖_∞ ≤ M` and `a_n²‖∇_V A‖_∞ ≤ M`, and the
transports of `V` along the shortest paths of length at most `a_n` do not increase the values of
`∇_V A`, then `‖A‖_{1,β} ≤ 4 (a_n/a₀)^β M`, two sites being at least `a₀` apart. -/
theorem WilsonLoop.retainedTripleResponseNorm_le_of_isFull [NeZero N] {S : SeqDom} {n : ℕ}
    (h : S.IsFull n) {V : Config N (SequenceAverages.N0 S)} {β M : ℝ} (hβ : 0 ≤ β)
    {A : Form1 N (SequenceAverages.N0 S)} (h₀ : ∀ μ x, sp S.L S.k n * ‖A μ x‖ ≤ M)
    (h₁ : ∀ i x, sp S.L S.k n ^ 2 * ‖gradU (aC S) V A i x‖ ≤ M)
    (hV : ∀ i x x' γ, IsShortest x x' γ → Blocks.d1 x x' ≤ S.L ^ n →
      ‖Ad (V.hol γ) (gradU (aC S) V A i x')‖ ≤ ‖gradU (aC S) V A i x'‖) :
    retainedTripleResponseNorm V (fun _ ↦ 1) β A ≤ 4 * ((S.L : ℝ) ^ n) ^ β * M := by
  have hs : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  have hM : 0 ≤ M := (mul_nonneg hs.le (norm_nonneg _)).trans (h₀ 0 0)
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hLβ : 1 ≤ ((S.L : ℝ) ^ n) ^ β := Real.one_le_rpow hL hβ
  have hval (i x) : ‖gradU (aC S) V A i x‖ ≤ M / sp S.L S.k n ^ 2 :=
    (le_div_iff₀' (pow_pos hs 2)).2 (h₁ i x)
  have hfield : landauFieldNorm V (fun _ ↦ 1) A ≤ M :=
    landauFieldNorm_le_of_mul_le (fun x ↦ (by
      rw [WalkFamilies.vectorBlockSpacing_eq_sp, h.sc_eq])) h₀ fun ν μ x ↦ h₁ (ν, μ) x
  have hgrad : retainedDivergenceOperatorGradientNorm V (fun _ ↦ 1) β A ≤
      M + 2 * ((S.L : ℝ) ^ n) ^ β * M := by
    refine retained_local_holder_norm_le V _ (fun _ ↦ zero_le_one) β (-2) _
      (fun _ ↦ M / sp S.L S.k n ^ 2) (fun _ ↦ 2 * ((S.L : ℝ) ^ n) ^ β * (M / sp S.L S.k n ^ 2)) _
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (fun _ i x _ ↦ hval i x) ?_ fun y ↦ ?_
    · intro y i x x' γ _ _ hne hd hγ
      rw [h.sc_eq] at hd
      have hd₁ : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast d1_pos hne
      have hw : 1 ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ β * ((S.L : ℝ) ^ n) ^ β := by
        rw [aB, h.sc_eq, ← Real.mul_rpow (by positivity) (by positivity),
          div_mul_cancel₀ _ (by positivity)]
        exact Real.one_le_rpow hd₁ hβ
      refine (norm_sub_le _ _).trans ((add_le_add ((hV i x x' γ hγ hd).trans (hval i x'))
        (hval i x)).trans ?_)
      have h₂ : 0 ≤ 2 * (M / sp S.L S.k n ^ 2) := by positivity
      linarith [mul_le_mul_of_nonneg_right hw h₂]
    · have e : a0 S * aB S y = sp S.L S.k n := by
        rw [aB, h.sc_eq, sp, mul_comm]
      rw [e, neg_neg, Real.rpow_two]
      refine le_of_eq ?_
      field_simp
  calc retainedTripleResponseNorm V (fun _ ↦ 1) β A
      ≤ M + (M + 2 * ((S.L : ℝ) ^ n) ^ β * M) := add_le_add hfield hgrad
    _ ≤ 4 * ((S.L : ℝ) ^ n) ^ β * M := by linarith [mul_le_mul_of_nonneg_right hLβ hM]

/-! ### The support of the remainder -/

/-- **The remainder reads the field on the box of its bond** (Core `prop:relative-average`(i)). -/
theorem MultiscaleAverages.firstRemainder_apply_congr {h m k : ℕ}
    (U : Config N (nn h m (k + 1) 0)) (a : ℂ) {X X' : Form1 N (nn h m (k + 1) 0)} {μ : Fin 4}
    {y : Site (nn h m (k + 1) 1)}
    (hX : ∀ ρ z, BoxBond (up h m (k + 1) 0 y) h μ ρ z → X ρ z = X' ρ z) :
    firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0)) =
      firstRemainder U a X' μ (y.cast (nn_succ_succ h m k 0)) := by
  rw [firstRemainder_apply, firstRemainder_apply,
    Crem_congr (B := a • X') (four_mul_add_two_le_nn h m (k + 1) 0 k.succ_pos) (fun _ _ _ ↦ rfl)
      fun ρ z hz ↦ by rw [Pi.smul_apply, Pi.smul_apply, hX ρ z hz]; rfl]

/-- **The remainder reads the field on the box of its bond** (Core `prop:relative-average`(i)): if
`X` vanishes there, so does `r₁(X)`. -/
theorem MultiscaleAverages.firstRemainder_apply_eq_zero {h m k : ℕ}
    (U : Config N (nn h m (k + 1) 0)) (a : ℂ) {X : Form1 N (nn h m (k + 1) 0)} {μ : Fin 4}
    {y : Site (nn h m (k + 1) 1)}
    (hX : ∀ ρ z, BoxBond (up h m (k + 1) 0 y) h μ ρ z → X ρ z = 0) :
    firstRemainder U a X μ (y.cast (nn_succ_succ h m k 0)) = 0 := by
  rw [firstRemainder_apply_congr U a (X' := 0) hX, firstRemainder_zero]
  rfl

namespace WilsonLoop

/-- `γ_u ≤ 1 - β`, since `γ_u ≤ β₀ - β < 1 - β` (Supplement `lem:two-run-linearising`, the end of
the proof). -/
theorem TwoRunNumbers.γu_le_one_sub_β (ν : TwoRunNumbers) : ν.γu ≤ 1 - ν.β := by
  have hd : 0 < ν.β₀ - ν.β := sub_pos.2 ν.β_lt_β₀
  have h₀ := ν.β₀_pos
  have hβ := ν.β_pos
  have e₁ : ν.β₀ / (2 * (1 + ν.β₀)) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have e₂ : (ν.β₀ - ν.β) / (4 + ν.β₀) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  calc ν.γu = (ν.β₀ - ν.β) * (ν.β₀ / (2 * (1 + ν.β₀)) * ((ν.β₀ - ν.β) / (4 + ν.β₀))) := by
        unfold TwoRunNumbers.γu; ring
    _ ≤ ν.β₀ - ν.β := mul_le_of_le_one_right hd.le
        ((mul_le_of_le_one_right (by positivity) e₂).trans e₁)
    _ ≤ 1 - ν.β := (sub_lt_sub_right ν.β₀_lt_one ν.β).le

namespace TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-! ### The remainder near `Z^B(σ)` -/

section Near

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- **The margin of `Y` in the unit `a_n`** (Supplement `def:two-run-step`): the sites of run B
within `8a_n` of `Z^B(σ)` lie in `Y`. -/
theorem IsParameter.fine_mem_of_dist_zB (hs : T.IsParameter Yc σ s)
    {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : dist (T.shift.fine.ef z) p ≤ 8 * T.spacing) : T.shift.fine.ef z ∈ T.Y := by
  refine hs.mem_of_mem_enlargement (T.isFullB.mem_enlargement_of_dist hp (hz.trans ?_))
  have e : sp T.shift.fine.L T.shift.fine.k (T.n + 1 + 1) = T.A.L * T.spacing := by
    rw [show sp T.shift.fine.L T.shift.fine.k (T.n + 1 + 1) = _ from T.A.sp_shift (T.n + 1),
      spacing, sp, sp, pow_succ]
    ring
  have hL : (12 : ℝ) ≤ T.A.L := by exact_mod_cast T.twelve_le_L
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hL T.spacing_pos.le, T.spacing_pos]

/-- **A box near `Z^B(σ)` lies in `Y`** (Supplement `def:two-run-step`, `lem:moved-average`(iii)).
A box of radius `jL` fine steps about `y` lies in `Y` if its radius `j a₀` and the distance
from `y` to a point of `Z^B(σ)` together are at most `8a_n`. -/
theorem IsParameter.fine_mem_of_dinf_up_le (hs : T.IsParameter Yc σ s)
    {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    {j : ℕ} {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    {z : Site (SequenceAverages.N0 T.shift.fine)}
    (hz : Blocks.dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ j * (2 * hS T.A + 1))
    (hd : j * a0 T.A + dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤
      8 * T.spacing) : T.shift.fine.ef z ∈ T.Y :=
  hs.fine_mem_of_dist_zB hp ((dist_triangle _ _ _).trans
    ((add_le_add_left (T.shift.dist_fine_ef_le_of_dinf_up_le hz) _).trans hd))

/-- **The boxes of a bond and its translate near `Z^B(σ)`** (Supplement `def:two-run-step`,
`lem:moved-average`(iii)). If a bond of run A begins within `4a_n` of `Z^B(σ)`, the fine sites
in its box and in the box of its translate by `a₀` in any direction lie in `Y`. -/
theorem IsParameter.boxR_union_cPlus_subset_of_dist_zB (hs : T.IsParameter Yc σ s)
    {p : Tor (ellT T.A.L T.A.mT)} (hp : p ∈ T.zB Yc σ)
    {y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)}
    (hd : dist (T.A.ef (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))) p ≤ 4 * T.spacing)
    (μ μ' : Fin 4) :
    Set.union
      (boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ))
      (boxR (cPlus (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) μ' (hS T.A)) (loD (hS T.A))
        (hiD (hS T.A) μ μ)) ⊆ T.shift.fine.ef ⁻¹' T.Y :=
  fun _ hz ↦ hs.fine_mem_of_dinf_up_le hp (mem_siteBox.1 (mem_siteBox_of_mem_boxR_union_cPlus hz))
    (by norm_num; linarith only [hd, T.a0_le_spacing, T.spacing_pos])

/-- **The remainder of a field supported in `Z(σ)` is supported near `Z(σ)`** (Supplement
`lem:moved-average`(iii)): if `r₁(X)` does not vanish at a bond which begins at `x`, then `x` is
within `2a₀` of `Z(σ)`. -/
theorem exists_dist_le_of_firstRemainder_ne_zero {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hX : X ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ)) (a : ℂ) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U a X μ x ≠ 0) :
    ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * a0 T.A := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  by_contra! hfar
  refine hx (firstRemainder_apply_eq_zero _ _ fun ρ z hz ↦
    ((mem_retainedTripleFineSpace_iff _).1 hX).2 ρ z fun h ↦ ?_)
  exact (hfar _ h.1).not_ge (T.shift.dist_le_of_boxBond hz)

/-- The first differences of the remainder of a field supported in `Z(σ)` vanish at the sites which
are not within `3a₀` of `Z(σ)`. -/
theorem exists_dist_le_of_gradU_firstRemainder_ne_zero
    {X : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hX : X ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ)) (a b : ℂ)
    (V : Config N (SequenceAverages.N0 T.A)) {i : Fin 4 × Fin 4}
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : gradU b V (firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U a X) i x ≠
      0) : ∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 3 * a0 T.A := by
  have ha := a0_pos T.A
  by_cases h₀ : firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U a X i.2 x = 0
  · obtain ⟨p, hp, hd⟩ := exists_dist_le_of_firstRemainder_ne_zero hX a (μ := i.2)
      (x := x + unit _ i.1) fun h₁ ↦ hx (by simp [gradU, Dfw, h₀, h₁, Ad])
    refine ⟨p, hp, (dist_triangle_left _ _ (T.A.ef (x + unit _ i.1))).trans ?_⟩
    linarith [WalkFamilies.dist_ef_add_unit (S := T.A) x i.1]
  · obtain ⟨p, hp, hd⟩ := exists_dist_le_of_firstRemainder_ne_zero hX a h₀
    exact ⟨p, hp, by linarith⟩

end Near

variable (hG ν) in
/-- **The remainder of the moved average near `Z^B(σ)`** (Supplement `lem:moved-average`(iii), the
bounds at one bond): for `α ≤ c` and `‖X‖^B_{1,β₀} ≤ c`, at the sites of run A within `4a_n` of
`Z^B(σ)`, `a_n‖r₁(X)‖` and `a_n²‖∇_Ũ r₁(X)‖` are at most `C (a₀/a_n) (‖X‖^B_{1,β₀})²`. The curvature
of `U^B` is used in `Y` only, and nothing is assumed on the support of `X`. -/
theorem exists_firstRemainder_le_of_dist (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : Form1 N (SequenceAverages.N0 T.shift.fine), T.normB X ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) → ∀ μ μ' : Fin 4,
        T.spacing * ‖firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X μ x‖ ≤ C * (a0 T.A / T.spacing) * T.normB X ^ 2 ∧
        T.spacing ^ 2 * ‖gradU (aC T.A) T.quadA.U (firstRemainder (h := hS T.A) (m := T.A.mT)
            (k := T.A.k) T.quadB.U (a0 T.shift.fine) X) (μ', μ) x‖ ≤
          C * (a0 T.A / T.spacing) * T.normB X ^ 2 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_grad_firstRemainder_le G hGc (max 1 ((ν.L - 1) / 2))
    (le_max_left _ _)
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs X hX x ⟨p, hp, hd⟩ μ μ' ↦ ?_⟩
  have h12 := T.twelve_le_L
  have hL : T.A.L = 2 * hS T.A + 1 := L_eq T.A
  rw [show max 1 ((ν.L - 1) / 2) = hS T.A by rw [← T.L_eq]; omega, ← hL] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hLa : (T.A.L : ℝ) * a0 T.shift.fine = a0 T.A := T.shift.a0_eq_mul_a0_fine.symm
  have hL₁ : (1 : ℝ) ≤ T.A.L := by exact_mod_cast T.A.Lpos
  have hq : a0 T.shift.fine / T.spacing ≤ 1 := (div_le_one ht).2 T.a0_fine_le_spacing
  have hq₀ : 0 < a0 T.shift.fine / T.spacing := div_pos ha ht
  have hρ : 0 ≤ T.normB X := T.normB_nonneg X
  have hbox := hs.boxR_union_cPlus_subset_of_dist_zB hp hd μ μ'
  obtain ⟨-, h₁, h₂⟩ := H (m := T.A.mT) (k := T.A.k) (by have := T.A.one_le_mT; omega) T.quadB.U
    T.gauge (a0 T.shift.fine) T.spacing (T.normB X) (T.α * (a0 T.shift.fine / T.spacing) ^ 2) ha
    (hLa.trans_le T.a0_le_spacing) hρ ((mul_le_of_le_one_left hρ hq).trans hX)
    (by
      rw [mul_div_assoc, sq]
      exact mul_le_mul hT (mul_le_mul_of_nonneg_right (hq.trans hL₁) hq₀.le) (by positivity) hc.le)
    X μ μ' y (T.curvature.mono hbox le_rfl)
    (fun i z _ _ ↦ (le_add_of_nonneg_right (by positivity)).trans (T.sample_le_normB X i 0 z z))
    (fun i z _ ↦ (le_add_of_nonneg_left (by positivity)).trans (T.sample_le_normB X i μ' z z))
  have hfac : C * (T.A.L : ℝ)⁻¹ ^ 2 * (T.A.L * a0 T.shift.fine / T.spacing) * T.normB X ^ 2 ≤
      C * (a0 T.A / T.spacing) * T.normB X ^ 2 := by
    have := a0_pos T.A
    rw [hLa]
    gcongr
    exact mul_le_of_le_one_right hC (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hL₁))
  refine ⟨h₁.trans hfac, (le_of_eq ?_).trans (h₂.trans hfac)⟩
  rw [aC, ← hLa, Complex.ofReal_mul, Complex.ofReal_natCast]
  rfl

/-! ### The norm of the remainder -/

variable (hG ν) in
/-- **The norm `‖r₁(X)‖_{1,β}` of the remainder at a supported field** (Supplement
`lem:moved-average`(iii), the last bound): for `α ≤ c` and a form `X` on the bonds of `Z(σ)` with
values in `𝔤ᶜ` and `‖X‖^B_{1,β₀} ≤ c`, `‖r₁(X)‖_{1,β} ≤ C (a₀/a_n)^{1-β} (‖X‖^B_{1,β₀})²`. -/
theorem exists_normA_firstRemainder_le_rpow (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ), T.normB X.val ≤ c →
        T.normA (firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X.val) ≤
          C * (a0 T.A / T.spacing) ^ (1 - ν.β) * T.normB X.val ^ 2 := by
  obtain ⟨c₁, hc₁, C, hC, H₁⟩ := exists_firstRemainder_le_of_dist hG ν hGc
  obtain ⟨c₂, hc₂, C₂, -, H₂⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, 4 * C, by positivity, fun T hT Yc σ s hs X hX ↦ ?_⟩
  have ha := a0_pos T.A
  have ht := T.spacing_pos
  have han := T.a0_le_spacing
  have hq : 0 < a0 T.A / T.spacing := div_pos ha ht
  have key := H₁ T (hT.trans (min_le_left _ _)) Yc σ s hs X.val (hX.trans (min_le_left _ _))
  have hM : 0 ≤ C * (a0 T.A / T.spacing) * T.normB X.val ^ 2 := by positivity
  have hpow : a0 T.A * (T.A.L : ℝ) ^ T.n = T.spacing := by rw [spacing, sp, mul_comm]
  have h := retainedTripleResponseNorm_le_of_isFull T.isFullA (V := T.quadA.U) ν.β_pos.le
    (A := firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
      (a0 T.shift.fine) X.val) (M := C * (a0 T.A / T.spacing) * T.normB X.val ^ 2) ?_ ?_ ?_
  · refine h.trans_eq ?_
    have e : ((T.A.L : ℝ) ^ T.n) ^ ν.β = ((a0 T.A / T.spacing) ^ ν.β)⁻¹ := by
      rw [← Real.inv_rpow hq.le, inv_div, ← hpow, mul_div_cancel_left₀ _ ha.ne']
    rw [e, Real.rpow_sub hq, Real.rpow_one]
    ring
  · intro μ x
    by_cases hx : firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
        (a0 T.shift.fine) X.val μ x = 0
    · rwa [hx, norm_zero, mul_zero]
    · obtain ⟨p, hp, hd⟩ := exists_dist_le_of_firstRemainder_ne_zero X.2 _ hx
      exact (key x ⟨p, hp, by linarith⟩ μ 0).1
  · intro i x
    by_cases hx : gradU (aC T.A) T.quadA.U (firstRemainder (h := hS T.A) (m := T.A.mT)
        (k := T.A.k) T.quadB.U (a0 T.shift.fine) X.val) i x = 0
    · rwa [hx, norm_zero, mul_zero]
    · obtain ⟨p, hp, hd⟩ := exists_dist_le_of_gradU_firstRemainder_ne_zero X.2 _ _ _ hx
      exact (key x ⟨p, hp, by linarith⟩ i.2 i.1).2
  · intro i x x' γ hγ hlen
    by_cases hx : gradU (aC T.A) T.quadA.U (firstRemainder (h := hS T.A) (m := T.A.mT)
        (k := T.A.k) T.quadB.U (a0 T.shift.fine) X.val) i x' = 0
    · simp [hx, Ad]
    -- The path runs within `a_n` of its end, hence where `Ũ` has values in `G`.
    obtain ⟨p, hp, hd⟩ := exists_dist_le_of_gradU_firstRemainder_ne_zero X.2 _ _ _ hx
    have hmem (w) (hw : Blocks.d1 w x' ≤ Blocks.d1 x x') (κ : Fin 4) :
        T.quadA.U κ w ∈ G.carrier := by
      refine (H₂ T (hT.trans (min_le_right _ _)) w fun z hz ↦ hs.fine_mem_of_dist_zB hp ?_).1 κ
      have h₁ : dist (T.A.ef w) (T.A.ef x') ≤ T.spacing := by
        rw [WalkFamilies.dist_ef_eq, ← hpow, mul_comm]
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        exact_mod_cast (Blocks.dinf_le_d1 w x').trans (hw.trans hlen)
      linarith [dist_triangle4 (T.shift.fine.ef z) (T.A.ef w) (T.A.ef x') p]
    refine (G.opNorm_Ad (hol_mem_of_forall_bond fun b hb ↦ ?_) _).le
    obtain ⟨h₁, h₂⟩ := between_of_shortest hγ b hb
    obtain ⟨z, κ, _ | _⟩ := b
    · exact hmem _ (Nat.le.intro ((Nat.add_comm _ _).trans h₂)) κ
    · exact hmem _ (Nat.le.intro ((Nat.add_comm _ _).trans h₁)) κ

variable (hG ν) in
/-- **The norm `‖r₁(X)‖_{1,β}` with the gain `ε_n`** (Supplement `lem:moved-average`(iii), with
`(a₀/a_n)^{1-β} ≤ ε_n` from the end of the proof of `lem:two-run-linearising`): for `α ≤ c` and a
form `X` on the bonds of `Z(σ)` with values in `𝔤ᶜ` and `‖X‖^B_{1,β₀} ≤ c`,
`‖r₁(X)‖_{1,β} ≤ C ε_n (‖X‖^B_{1,β₀})²`. -/
theorem exists_normA_firstRemainder_le_of_supported (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ X : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ), T.normB X.val ≤ c →
        T.normA (firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U
            (a0 T.shift.fine) X.val) ≤ C * T.ε * T.normB X.val ^ 2 := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_normA_firstRemainder_le_rpow hG ν hGc
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs X hX ↦ (H T hT Yc σ s hs X hX).trans ?_⟩
  have h : (a0 T.A / T.spacing) ^ (1 - ν.β) ≤ T.ε :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos (a0_pos T.A) T.spacing_pos)
      ((div_le_one T.spacing_pos).2 T.a0_le_spacing) ν.γu_le_one_sub_β
  gcongr

/-- **`T^B` preserves the forms supported in `Z(σ)`** (Supplement `lem:two-run-linearising`; Core
`def:operator-triple`): the lift `H^B(s)` takes its values there.  So the bounds of `r₁` at a
supported field apply to `firstRemainderB`. -/
theorem unshift_mem_of_mem (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
    (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ)
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)}
    (hA' : A' ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ)) :
    T.famB.unshift Yc σ s T.quadB A' ∈
      retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ) :=
  sub_mem hA' (Subtype.prop _)

/-! ### The average to the layer -/

/-- On a sequence with one layer, the sites of the box of a row lie within twice the spacing of the
layer of the beginning of the row (Core `prop:relative-average-order`(ii)). -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.dist_le_of_mem_rowBox {S : SeqDom} {p : ℕ}
    (h : S.IsFull p) (b : LBond S) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ rowBox S b) :
    dist (S.ef x) b.1.2.1 ≤ 2 * sp S.L S.k p := by
  have hd := rowBox_dist S b hx
  rwa [center, ite_eq_left (by
    rw [h.scale_eq, h.Ω_eq_univ_of_le le_rfl]; exact Set.mem_univ _),
    show b.ac = sp S.L S.k p from congrArg (sp S.L S.k) (h.scale_eq b)] at hd

/-- On a sequence with one layer, the bonds in the support box of a row begin within twice the
spacing of the layer of the beginning of the row (Core `prop:relative-average-order`(ii)). -/
theorem _root_.CoreLean.Lattices.SeqDom.IsFull.dist_le_of_mem_layerAverageSupport {S : SeqDom}
    {p : ℕ} (h : S.IsFull p) (b : LBond S) {e : Site (SequenceAverages.N0 S) × Fin 4}
    (he : e ∈ layerAverageSupport S b) :
    dist (S.ef e.1) b.1.2.1 ≤ 2 * sp S.L S.k p :=
  h.dist_le_of_mem_rowBox b (Xc_subset_rowBox S b (Finset.mem_filter.1 he).2.1)

variable (hG ν) in
/-- **The kernel of the average `Q^A` at a row of `Z(σ)`** (Core `prop:relative-average-order`(ii),
`eq:average-kernels`, as used in Supplement `lem:two-run-linearising`): for `α ≤ c` the average of a
form `Y` of run A at a row `b` of `Z(σ)` reads `Y` at the bonds of the support box of `b`, with a
kernel at most `3 L^{-4n}`.  If `Y` has values in `𝔤` there, so has `Q^A Y(b)`. -/
theorem exists_norm_Qseq_quadA_row_le_sum (hGc : IsClosed G.mats) :
    ∃ c > 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (Y : Form1 N (SequenceAverages.N0 T.A)) (b : LBond T.A), b.1.2.1 ∈ T.zA Yc σ →
        ‖Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b‖ ≤ 3 * (((T.A.L : ℝ) ^ b.1.1) ^ 4)⁻¹ *
          ∑ e ∈ layerAverageSupport T.A b, ‖Y e.2 e.1‖ ∧
        ((∀ e ∈ layerAverageSupport T.A b, Y e.2 e.1 ∈ G.lie) →
          Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b ∈ G.lie) := by
  classical
  obtain ⟨c, hc, C, hC, H⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  obtain ⟨δ, hδ, HQ⟩ := SequenceOperators.exists_Qseq_mem_lie_and_norm_le_of_rowBox hGc hG
    (L := max 3 ν.L) (le_max_left _ _)
  refine ⟨min c (δ / (C + 1)), by positivity, fun T hT Yc σ s hs Y b hb ↦ ?_⟩
  have ht := T.spacing_pos
  have ha := a0_pos T.A
  have hbn : b.1.1 = T.n := T.isFullA.scale_eq b
  have hdist (x) (hx : x ∈ rowBox T.A b) : dist (T.A.ef x) b.1.2.1 ≤ 2 * T.spacing :=
    T.isFullA.dist_le_of_mem_rowBox b hx
  -- The values and the plaquettes of `Ũ` at the sites of the box of the bond `b`.
  have hbox (x) (hx : x ∈ rowBox T.A b) :=
    H T (hT.trans (min_le_left _ _)) x fun z hz ↦ hs.fine_mem_of_dist_zB (T.zA_subset_zB hs hb) (by
      linarith [hdist x hx, dist_triangle (T.shift.fine.ef z) (T.A.ef x) b.1.2.1,
        T.a0_le_spacing])
  -- Replace `Ũ` by `1` at the bonds where it does not lie in `G`.
  let U' := RetainedUnit.gExt G T.quadA.U
  have hU' : LatticeKappa.IsGField G U' := RetainedUnit.gExt_isG G _
  have he (x) (hx : x ∈ rowBox T.A b) (κ) :
      T.quadA.U κ x = U' κ x := (RetainedUnit.gExt_eq ((hbox x hx).1 κ)).symm
  have hplaq : BlockHolonomies.PlaqBoundHS U' (rowBox T.A b)
      (δ * (a0 T.A / sp T.A.L T.A.k (b.1.1 - 1)) ^ 2) := by
    intro κ κ' x hx
    rw [← SmallPlaquettes.plaq_congr _ _ κ κ' x (he x hx.1 κ) (he _ hx.2.1 κ')
      (he _ hx.2.2.1 κ) (he x hx.1 κ')]
    refine ((hbox x hx.1).2 κ κ').trans (mul_le_mul ?_ ?_ (by positivity) hδ.le)
    · have h := (le_div_iff₀ (by positivity : 0 < C + 1)).1 (hT.trans (min_le_right _ _))
      linarith [T.α_nonneg]
    · have h₁ := Lattices.sp_pos (k := T.A.k) T.A.Lpos (b.1.1 - 1)
      have h₂ : sp T.A.L T.A.k (b.1.1 - 1) ≤ T.spacing := T.A.sp_mono (by omega)
      gcongr
  -- Cut `Y` off outside the support box of `b`.
  let Y' : Form1 N (SequenceAverages.N0 T.A) := fun μ x ↦
    if (x, μ) ∈ layerAverageSupport T.A b then Y μ x else 0
  have hQ := HQ T.A (by rw [T.L_eq]; have := T.L_eq; have := T.twelve_le_L; omega) U' hU' b
    (hbn ▸ T.one_le_n) hplaq Y'
  have hval (e) (he : e ∈ layerAverageSupport T.A b) : Y' e.2 e.1 = Y e.2 e.1 := ite_eq_left he
  have hcongr : Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b =
      Qseq T.A (fun _ ↦ True) lg U' Y' b := by
    have hX {e} (he' : e ∈ layerAverageSupport T.A b) : e.1 ∈ rowBox T.A b :=
      Xc_subset_rowBox T.A b (Finset.mem_filter.1 he').2.1
    have hn := fun l (hl : l < T.A.k) ↦ RetainedInteriorAveragesStep.level_size T.A hl
    rw [qseq_rowIndex, qseq_rowIndex]
    exact (Qat_congr_config_active T.A hn Y (rowIndex_mem T.A b) fun e he' ↦
      he _ (hX he') _).trans (SFBounds.Qat_congrB_active T.A hn U' Y Y' (rowIndex_mem T.A b)
        fun e he' ↦ (hval e he').symm)
  rw [hcongr]
  refine ⟨hQ.2.trans_eq (congrArg _ (Finset.sum_congr rfl fun e he' ↦ by rw [hval e he'])),
    fun hY ↦ hQ.1 fun μ x ↦ ?_⟩
  by_cases hx : (x, μ) ∈ layerAverageSupport T.A b
  · simpa only [Y', ite_eq_left hx] using hY _ hx
  · simpa only [Y', ite_eq_right hx] using G.zero_mem_lie

variable (hG ν) in
/-- **The average `Q^A` at a row of `Z(σ)`** (Core `prop:relative-average-order`(ii),
`eq:average-kernels`, as used in Supplement `lem:two-run-linearising`): for `α ≤ c` the average of a
form `Y` of run A at a row `b` of `Z(σ)` reads `Y` at the bonds which begin within `2a_n` of the
beginning of `b`.  If `a_n‖Y‖ ≤ r` there, then `a_n‖Q^A Y(b)‖ ≤ C r`, and if `Y` has values in `𝔤`
there, so has `Q^A Y(b)`. -/
theorem exists_Qseq_quadA_row (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (Y : Form1 N (SequenceAverages.N0 T.A)) (b : LBond T.A), b.1.2.1 ∈ T.zA Yc σ →
        (∀ r, 0 ≤ r → (∀ μ x, dist (T.A.ef x) b.1.2.1 ≤ 2 * T.spacing →
            T.spacing * ‖Y μ x‖ ≤ r) →
          T.spacing * ‖Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b‖ ≤ C * r) ∧
        ((∀ μ x, dist (T.A.ef x) b.1.2.1 ≤ 2 * T.spacing → Y μ x ∈ G.lie) →
          Qseq T.A (fun _ ↦ True) lg T.quadA.U Y b ∈ G.lie) := by
  obtain ⟨c, hc, H⟩ := exists_norm_Qseq_quadA_row_le_sum hG ν hGc
  refine ⟨c, hc, 24, by norm_num, fun T hT Yc σ s hs Y b hb ↦ ?_⟩
  obtain ⟨hQ, hlie⟩ := H T hT Yc σ s hs Y b hb
  refine ⟨fun r hr hY ↦ ?_, fun hY ↦ hlie fun e he ↦
    hY _ _ (T.isFullA.dist_le_of_mem_layerAverageSupport b he)⟩
  have ht := T.spacing_pos
  have hLn : (0 : ℝ) < ((T.A.L : ℝ) ^ b.1.1) ^ 4 := by have := T.A.Lpos; positivity
  have hsum : T.spacing * ∑ e ∈ layerAverageSupport T.A b, ‖Y e.2 e.1‖ ≤
      8 * ((T.A.L : ℝ) ^ b.1.1) ^ 4 * r := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul (layerAverageSupport T.A b)
      (fun e ↦ T.spacing * ‖Y e.2 e.1‖) r fun e he ↦
        hY e.2 e.1 (T.isFullA.dist_le_of_mem_layerAverageSupport b he)).trans ?_
    have hcard : (layerAverageSupport T.A b).card ≤ 8 * (T.A.L ^ b.1.1) ^ 4 :=
      SFBounds.card_Bq T.A b.2.1 (initialFine_inLat T.A b) b.1.2.2
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hr
  refine (mul_le_mul_of_nonneg_left hQ ht.le).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  generalize ((T.A.L : ℝ) ^ b.1.1) ^ 4 = K at hLn ⊢
  field_simp
  ring

variable (hG ν) in
/-- **The average `Q^A` to the layer in the suprema** (Core `prop:relative-average-order`(ii),
`eq:average-kernels`, as used in Supplement `lem:two-run-linearising`): for `α ≤ c` and every form
`Y` of run A, `‖Q^A Y‖_{∞,(-1)} ≤ C ‖Y‖_{∞,(-1)}` on the rows of `Z(σ)`.  The source has the
constant `2`. -/
theorem exists_layerNorm_rowsOf_Qseq_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ Y : Form1 N (SequenceAverages.N0 T.A),
        retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
            (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U Y)) ≤
          C * landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) Y := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_Qseq_quadA_row hG ν hGc
  refine ⟨c, hc, C, hC, fun T hT Yc σ s hs Y ↦ ?_⟩
  have hval (μ x) : T.spacing * ‖Y μ x‖ ≤ landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) Y := by
    have h := landauValue_sample_le (S := T.A) (fun _ ↦ 1) (-1) Y μ x
    simpa [landauSiteWeight, T.vectorBlockSpacing_A] using h
  have hY₀ := (mul_nonneg T.spacing_pos.le (norm_nonneg _)).trans (hval 0 0)
  refine ParameterFamilies.layerNorm_rowsOf_le _ (by positivity) fun b hb ↦ ?_
  rw [show b.ac = T.spacing from congrArg (sp T.A.L T.A.k) (T.isFullA.scale_eq b)]
  exact (H T hT Yc σ s hs Y b hb).1 _ hY₀ fun μ x _ ↦ hval μ x

/-! ### The quadratic bound of the shift -/

/-- **The lift of `𝖣^B(A')`** is at most `|B_s| ‖𝖣^B(A')‖_{∞,(-1)}` in the norm `‖·‖^B_{1,β₀}`, by
(T1) of run B (Core `def:operator-triple`). -/
theorem IsParameter.normB_lift_linearise_le {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    (A' : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    T.normB ((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB A')).val ≤
      |ν.Bs| * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
        (T.famB.linearise Yc σ s T.quadB A') :=
  ((T.tripleB Yc σ s hs ν.β₀ (Or.inr rfl)).bounds.lift _
    (retainedLinearisingWeight_one _ ν.θ_pos.le) _
    (T.famB.linearise_mem_lieC Yc σ s T.quadB A')).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _)
        (retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _))

/-- **`T^B` at most doubles the norm of a small form** (Supplement `lem:two-run-linearising`, the
last bound): if `‖𝖣^B(A')‖_{∞,(-1)} ≤ K (‖A'‖^B_{1,β₀})²` and `|B_s| K ‖A'‖^B_{1,β₀} ≤ 1`, then
`‖T^B(A')‖^B_{1,β₀} ≤ 2 ‖A'‖^B_{1,β₀}`, by (T1) of run B at the exponent `β₀`. -/
theorem IsParameter.normB_unshift_le {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {K : ℝ}
    (hlin : retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
      (T.famB.linearise Yc σ s T.quadB A') ≤ K * T.normB A' ^ 2)
    (hle : |ν.Bs| * K * T.normB A' ≤ 1) :
    T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' := by
  have hadd := retainedTripleResponseNorm_add_le (S := T.shift.fine) T.quadB.U (fun _ ↦ 1)
    (fun _ ↦ one_pos) ν.β₀ A' (-((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB A')).val)
  rw [retainedTripleResponseNorm_neg, ← sub_eq_add_neg] at hadd
  have h₁ := (hs.normB_lift_linearise_le A').trans
    (mul_le_mul_of_nonneg_left hlin (abs_nonneg _))
  have h₃ := mul_le_mul_of_nonneg_right hle (T.normB_nonneg A')
  refine hadd.trans ((add_le_add le_rfl h₁).trans ?_)
  change T.normB A' + _ ≤ _
  linarith

/-- **`T^B` at most doubles the supremum norm of a small form** (Supplement
`lem:two-run-linearising`): if `‖𝖣^B(A')‖_{∞,(-1)} ≤ K ‖A'‖²_{∞,(-1)}` and
`|B_s| K ‖A'‖_{∞,(-1)} ≤ 1`, then `‖T^B(A')‖_{∞,(-1)} ≤ 2 ‖A'‖_{∞,(-1)}`. -/
theorem IsParameter.landauValueNorm_unshift_le {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {K : ℝ}
    (hlin : retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
      (T.famB.linearise Yc σ s T.quadB A') ≤
        K * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ^ 2)
    (hle : |ν.Bs| * K * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' ≤ 1) :
    landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) (T.famB.unshift Yc σ s T.quadB A') ≤
      2 * landauValueNorm (S := T.shift.fine) (fun _ ↦ 1) (-1) A' := by
  have h₁ := (T.landauValueNorm_le_normB _).trans ((hs.normB_lift_linearise_le A').trans
    (mul_le_mul_of_nonneg_left hlin (abs_nonneg _)))
  have h₃ := mul_le_mul_of_nonneg_right hle (landauValueNorm_nonneg (S := T.shift.fine)
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-1) A')
  refine (WalkFamilies.landauValueNorm_sub_le _ _).trans ((add_le_add le_rfl h₁).trans ?_)
  linarith

variable (hG ν) in
/-- **The quadratic bound of the shift** (Supplement `lem:two-run-linearising`, the last bound):
let the operators of the two runs be within `D ε_n` and `‖𝖣^B(A')‖_{∞,(-1)} ≤ K (‖A'‖^B_{1,β₀})²`.
For `α ≤ c` and a form `A'` on the bonds of `Z(σ)` with values in `𝔤ᶜ` and `‖A'‖^B_{1,β₀} ≤ c`,
`‖e_T(A')‖_{1,β} ≤ C ε_n (‖A'‖^B_{1,β₀})²`, where `c` and `C` depend on `D`, `K` and the numbers of
the step only.

The closeness of the operators is assumed here; `exists_hasCloseOperators` gives it (Supplement
`lem:two-run-parameter-operators`).  The bound of `𝖣^B(A')` is assumed here (expected from Core
`prop:linearising-pair`).  The values of `Q^A r₁(T^B(A'))` in `𝔤ᶜ` are assumed here (expected from
`lem:moved-average`(ii) and the linearising equation of run B). -/
theorem exists_normA_shiftError_le_sq (hGc : IsClosed G.mats) {D K : ℝ} (hD : 0 ≤ D)
    (hK : 0 ≤ K) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ), T.normB A' ≤ c →
        retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1)
            (T.famB.linearise Yc σ s T.quadB A') ≤ K * T.normB A' ^ 2 →
        (∀ b, rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U
          (T.firstRemainderB Yc σ s A')) b ∈ G.lieC) →
        T.normA (T.shiftError Yc σ s A') ≤ C * T.ε * T.normB A' ^ 2 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normA_firstRemainder_le_of_supported hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_layerNorm_rowsOf_Qseq_le hG ν hGc
  refine ⟨min (min c₁ c₂) (min (c₁ / 2) (1 / (|ν.Bs| * K + 1))), by positivity,
    D * K + (1 + |ν.Bs| * C₂) * (4 * C₁), by positivity, ?_⟩
  intro T hT Yc σ s hs hclose A' hA' hle hlin hQ
  obtain ⟨⟨hT₁, hT₂⟩, -⟩ : (_ ∧ _) ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨-, hle₁, hle₂⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hr : 0 ≤ T.normB A' := T.normB_nonneg A'
  have hε := T.ε_pos.le
  -- `‖T^B(A')‖^B_{1,β₀} ≤ 2 ‖A'‖^B_{1,β₀}`, by (T1) of run B at the exponent `β₀`.
  have hB : T.normB (T.famB.unshift Yc σ s T.quadB A') ≤ 2 * T.normB A' := by
    refine hs.normB_unshift_le hlin ?_
    have := (le_div_iff₀ (by positivity : 0 < |ν.Bs| * K + 1)).1 hle₂
    linarith
  have hB₀ : 0 ≤ T.normB (T.famB.unshift Yc σ s T.quadB A') :=
    T.normB_nonneg _
  have hr₁ : T.normA (T.firstRemainderB Yc σ s A') ≤ 4 * C₁ * T.ε * T.normB A' ^ 2 := by
    refine (H₁ T hT₁ Yc σ s hs ⟨_, T.unshift_mem_of_mem Yc σ s hA'⟩ (hB.trans ?_)).trans ?_
    · linarith
    · calc C₁ * T.ε * T.normB (T.famB.unshift Yc σ s T.quadB A') ^ 2
          ≤ C₁ * T.ε * (2 * T.normB A') ^ 2 := by gcongr
        _ = _ := by ring
  have hQ₁ : retainedTripleSetLayerNorm (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
      (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U (T.firstRemainderB Yc σ s A'))) ≤
        C₂ * (4 * C₁ * T.ε * T.normB A' ^ 2) := by
    refine (H₂ T hT₂ Yc σ s hs _).trans (mul_le_mul_of_nonneg_left (le_trans ?_ hr₁) hC₂)
    exact (le_max_left _ _).trans
      (retainedTripleResponseNorm_field_le (S := T.A) _ _ (fun _ ↦ one_pos) _ _)
  have hQ₀ := retainedTripleSetLayerNorm_nonneg (S := T.A) (T.zA Yc σ) (fun _ ↦ 1)
    (fun _ ↦ zero_le_one)
    (rowsOf (T.zA Yc σ) (Qseq T.A (fun _ ↦ True) lg T.quadA.U (T.firstRemainderB Yc σ s A')))
  calc T.normA (T.shiftError Yc σ s A')
      ≤ D * T.ε * (K * T.normB A' ^ 2) + (4 * C₁ * T.ε * T.normB A' ^ 2 +
          |ν.Bs| * (C₂ * (4 * C₁ * T.ε * T.normB A' ^ 2))) := by
        refine (hclose.normA_shiftError_le hs A' hQ).trans (add_le_add ?_ (add_le_add hr₁ ?_))
        · exact mul_le_mul_of_nonneg_left hlin (by positivity)
        · exact mul_le_mul (le_abs_self _) hQ₁ hQ₀ (abs_nonneg _)
    _ = _ := by ring

end TwoRunStep

end WilsonLoop

end CoreLean
