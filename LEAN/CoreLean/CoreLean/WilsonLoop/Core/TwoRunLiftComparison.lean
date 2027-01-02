module

public import CoreLean.WilsonLoop.Core.TwoRunWalkSetting
import CoreLean.WilsonLoop.Core.LiftDuality
import CoreLean.WilsonLoop.Core.LiftNearSite
import CoreLean.WilsonLoop.Core.RegularAverageField

/-!
# The transposed lift of two runs against the averages

Three maps take forms of run B to forms of run A: the transposed lift `𝓛ᵀ` (`formMap`), the average
`Q₁` of `1`-forms (`fieldMap`) and the block average `Q'₁` of `0`-forms (`scalarMap`), applied to
one component of a `1`-form.

## Main statements

* `WilsonLoop.exists_norm_formMap_sub_averages_le`: at a site, `𝓛ᵀw` differs from both averages by
  at most the oscillation of `w` near this site, plus the curvature times the supremum.
* `WilsonLoop.exists_sum_scalarMap_sub_formMap_le`: the pairing of `Q'₁s_μ - (𝓛ᵀs)_μ` with a site
  function `v` is at most `sup |s|` times the sum of the first differences of `v`, plus the
  curvature times the sum of `|v|`.
* `WilsonLoop.exists_norm_firstQ2_lie_sub_le`: the average of a commutator against the commutator of
  the averages.
* `Lattices.SeqDom.IsLocalShift.scalarMap_apply_cast` and the four lemmas after it: the maps between
  the runs at a site of run A are the maps of one step.

## Implementation notes

The statements are those of one step (`Core/LiftNearSite`, `Core/LiftDuality`), with the distances
measured on the torus, where a site of run A is the centre of a block of run B.  The condition
`7 ≤ L` makes the balls of radius `6a₀` embed in the torus.

## References

Supplement `lem:two-run-one-cube`(i), `eq:split-mismatch`, `lem:two-run-vertex`,
`eq:two-form-average`, `def:two-run-step`(ii).
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open LatticePaths LatticeKappa Blocks BlockHolonomies RegularAverages RelativeAverage BlockPaths
  WilsonLoop SequenceOperators ConcretePairing
  Lattices SeqDom SequenceAverages MultiscaleAverages

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace MultiscaleAverages

/-! ### The maps of the first step at a site -/

/-- The size of a forward difference at the spacing `a`, without the factor `a⁻¹` (Core
`eq:forward-difference`). -/
theorem mul_norm_Dfw {n : ℕ} {a : ℝ} (ha : 0 < a) (U : Config N n) (κ : Fin 4) (l : Form0 N n)
    (z : Site n) :
    a * ‖Dfw (a : ℂ) U κ l z‖ = ‖Ad (U κ z) (l (z + unit n κ)) - l z‖ := by
  rw [Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    mul_inv_cancel_left₀ ha.ne']

section FirstStep

variable {h m k : ℕ} (U : Config N (nn h m (k + 1) 0))

/-- `Q'₁` at a site of run A is the block average of one step (Supplement
`def:two-local-sequences`(iv)). -/
theorem firstQp_apply_cast (l : Form0 N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)) :
    firstQp U l (y.cast (nn_succ_succ h m k 0)) = QpStep h m (k + 1) 0 U l y := by
  rw [firstQp_apply]
  exact Form0.castₗ_apply_cast _ _ _

/-- `Q^{(2)}₁` at a plaquette of run A is the average of `2`-forms of one step (Supplement
`lem:curl-average`). -/
theorem firstQ2_apply_cast (K : Form2 N (nn h m (k + 1) 0)) (μ ν : Fin 4)
    (y : Site (nn h m (k + 1) 1)) :
    firstQ2 U K μ ν (y.cast (nn_succ_succ h m k 0)) = Q2step h m (k + 1) 0 U K μ ν y := by
  rw [firstQ2_apply, Form2.cast_apply_cast]

/-- `Ũ = M(U)` at a bond of run A is the average of `U` at the centres (Supplement
`def:two-run-step`(ii)). -/
theorem firstAverage_apply_cast (κ : Fin 4) (y : Site (nn h m (k + 1) 1)) :
    firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U κ (y.cast (nn_succ_succ h m k 0)) =
      avgM U (up h m (k + 1) 0 y) κ h := by
  rw [firstAverage, Config.cast_apply_cast, Mcfg_LogM]

end FirstStep

end MultiscaleAverages

/-! ### The maps between the two runs at a site -/

namespace Lattices.SeqDom.IsLocalShift

section Values

variable {A : SeqDom} (sh : A.IsLocalShift) (U : Config N (SequenceAverages.N0 sh.fine))
  (y : Site (nn (hS A) A.mT (A.k + 1) 1))

local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- `Q'₁` at a site of run A is the block average of one step (Supplement
`def:two-local-sequences`(iv)). -/
theorem scalarMap_apply_cast (l : Form0 N (SequenceAverages.N0 sh.fine)) :
    sh.scalarMap U l (y.cast toA) = QpStep (hS A) A.mT (A.k + 1) 0 U l y :=
  firstQp_apply_cast (h := hS A) (m := A.mT) (k := A.k) U l y

/-- `Q₁` at a bond of run A is the linear average of one step (Supplement
`def:two-local-sequences`(iv)). -/
theorem fieldMap_apply_cast (X : Form1 N (SequenceAverages.N0 sh.fine)) (μ : Fin 4) :
    sh.fieldMap U X μ (y.cast toA) = Qstep (hS A) A.mT (A.k + 1) 0 U X μ y :=
  sh.firstQ_apply_cast U X μ y

/-- `𝓛ᵀ` at a bond of run A is the transposed torus lift of one step (Supplement
`lem:form-lift`(iv)). -/
theorem formMap_apply_cast (p : Form1 N (SequenceAverages.N0 sh.fine)) (μ : Fin 4) :
    sh.formMap U p μ (y.cast toA) =
      straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) U (Nat.succ_pos _) ⊤ p μ y :=
  firstFormLiftT_apply_cast (h := hS A) (m := A.mT) (k := A.k) U p μ y

/-- `Q^{(2)}₁` at a plaquette of run A is the average of `2`-forms of one step (Supplement
`lem:curl-average`). -/
theorem sourceMap_fst_apply_cast (s : Form2 N (SequenceAverages.N0 sh.fine) ×
    Form0 N (SequenceAverages.N0 sh.fine) × Form1 N (SequenceAverages.N0 sh.fine)) (μ ν : Fin 4) :
    (sh.sourceMap U s).1 μ ν (y.cast toA) = Q2step (hS A) A.mT (A.k + 1) 0 U s.1 μ ν y :=
  firstQ2_apply_cast (h := hS A) (m := A.mT) (k := A.k) U s.1 μ ν y

/-- `Ũ` at a bond of run A is the average of `U^B` at the centres (Supplement
`def:two-run-step`(ii)). -/
theorem averageMap_apply_cast (κ : Fin 4) :
    sh.averageMap U κ (y.cast toA) = avgM U (up (hS A) A.mT (A.k + 1) 0 y) κ (hS A) :=
  firstAverage_apply_cast (h := hS A) (m := A.mT) (k := A.k) U κ y

/-- The sites within `6L` steps of run B from a site of run A are within `6a₀` of it. -/
theorem dist_le_six_mul_a0 {z : Site (SequenceAverages.N0 sh.fine)}
    {y : Site (nn (hS A) A.mT (A.k + 1) 1)}
    (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 6 * (2 * hS A + 1)) :
    dist (sh.fine.ef z) (A.ef (y.cast toA)) ≤ 6 * a0 A := by
  simpa using sh.mul_dist_fine_ef_le_of_mul_dinf_up_le (m := 1) (j := 6) (by simpa using hz)

end Values

end Lattices.SeqDom.IsLocalShift

/-! ### The comparison -/

namespace WilsonLoop

open Lattices.SeqDom.IsLocalShift

/-- The boxes of radius `6L` embed in the finest lattice of run B, for `L ≥ 7`. -/
theorem two_mul_six_mul_lt {A : SeqDom} (hL : 7 ≤ A.L) :
    2 * (6 * (2 * hS A + 1)) + 1 < nn (hS A) A.mT (A.k + 1) 0 := by
  rw [← L_eq A, nn, ← L_eq A]
  have h₁ : A.L ^ 2 ≤ A.L ^ (A.mT + (A.k + 1 - 0)) :=
    Nat.pow_le_pow_right (by omega) (by have := A.one_le_mT; omega)
  nlinarith

variable [NeZero N] (G : GaugeGroup N) (L : ℕ)

/-- **The transposed lift against the averages, pointwise** (Supplement
`lem:two-run-one-cube`(i) and `eq:split-mismatch`: `(𝓛ᵀ - Q₁)w`): if the plaquettes of `U` within
`6a₀` of a site `y` of run A are at most `ω`, and there `‖w‖ ≤ M` and the covariant differences of
`w` along the bonds are at most `o`, then `𝓛ᵀw` differs from `Q₁w` and, in each direction, from
`Q'₁w_μ` by at most `C(o + ωM)` at `y`. -/
theorem exists_norm_formMap_sub_averages_le (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ (A : SeqDom) (sh : A.IsLocalShift)
      (U : Config N (SequenceAverages.N0 sh.fine)) (y : Site (SequenceAverages.N0 A)) (ω M o : ℝ)
      (w : Form1 N (SequenceAverages.N0 sh.fine)), A.L = L → 0 ≤ ω → ω ≤ c →
      LatticeKappa.IsGField G U →
      BlockHolonomies.PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A} ω →
      (∀ z, dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A → ∀ μ, ‖w μ z‖ ≤ M ∧
        ∀ κ, ‖Ad (U κ z) (w μ (z + unit _ κ)) - w μ z‖ ≤ o) → ∀ μ,
      ‖sh.formMap U w μ y - sh.fieldMap U w μ y‖ ≤ C * (o + ω * M) ∧
      ‖sh.formMap U w μ y - sh.scalarMap U (w μ) y‖ ≤ C * (o + ω * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_averages_sub_centre_le G ((L - 1) / 2)
  refine ⟨c, hc, 2 * C, by positivity, ?_⟩
  rintro A sh U y ω M o w rfl hω hωc hU hP hw μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  have hbox {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (6 * (2 * hS A + 1))) :=
    sh.dist_le_six_mul_a0 (mem_siteBox.1 hz)
  obtain ⟨h₁, h₂, h₃⟩ := H (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _)
    (two_mul_six_mul_lt hL) hω hωc hU (hP.mono (fun z hz ↦ hbox hz) le_rfl) (w := w)
    (fun μ z hz ↦ (hw z (hbox hz) μ).1) (fun μ κ z hz ↦ (hw z (hbox hz) μ).2 κ) μ
  rw [formMap_apply_cast, scalarMap_apply_cast, fieldMap_apply_cast]
  have both {X Y Z : Mat} (hX : ‖X - Z‖ ≤ C * (o + ω * M)) (hY : ‖Y - Z‖ ≤ C * (o + ω * M)) :
      ‖X - Y‖ ≤ 2 * C * (o + ω * M) := by
    rw [norm_sub_rev] at hY
    linarith [norm_sub_le_norm_sub_add_norm_sub X Z Y]
  exact ⟨both h₁ h₂, both h₁ h₃⟩

/-- **The site average against the transposed lift, by duality** (Supplement, the proof of
`lem:two-run-vertex`, "Comparison by duality"): for a site function `v` of run A which vanishes
outside `X`, and a form `s` bounded by `M` within `6a₀` of `X`, where the plaquettes of `U` are at
most `ω`, the pairing of `Q'₁s_μ - (𝓛ᵀs)_μ` with `v` is at most `C M` times the sum of `a₀|D_Ũ v|`
and `ω |v|`.  No difference of `s` enters.  The common weight `a₀⁴` of the two sides is left out. -/
theorem exists_sum_scalarMap_sub_formMap_le (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ (A : SeqDom) (sh : A.IsLocalShift)
      (U : Config N (SequenceAverages.N0 sh.fine)) (X : Set (Site (SequenceAverages.N0 A)))
      (ω M : ℝ) (s : Form1 N (SequenceAverages.N0 sh.fine)) (v : Form0 N (SequenceAverages.N0 A)),
      A.L = L → 0 ≤ ω → ω ≤ c → LatticeKappa.IsGField G U →
      BlockHolonomies.PlaqBoundHS U
        {z | ∃ x ∈ X, dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A} ω →
      (∀ μ z, (∃ x ∈ X, dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A) → ‖s μ z‖ ≤ M) →
      (∀ x ∉ X, v x = 0) → ∀ μ,
      ‖∑ y, ntr ((sh.scalarMap U (s μ) y - sh.formMap U s μ y) * v y)‖ ≤
        C * M * ∑ y, (∑ κ, a0 A * ‖Dfw (PairConcrete.aC A) (sh.averageMap U) κ v y‖ +
          ω * ‖v y‖) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_sum_QpStep_sub_straightLiftT_le G ((L - 1) / 2)
  refine ⟨c, hc, C, hC, ?_⟩
  rintro A sh U X ω M s v rfl hω hωc hU hP hs hv μ
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  let e := Site.castEquiv (nn_succ_succ (hS A) A.mT A.k 0)
  have he (y) : e y = y.cast (nn_succ_succ (hS A) A.mT A.k 0) := rfl
  have hX {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : ∃ x ∈ e ⁻¹' X, dinf z (up (hS A) A.mT (A.k + 1) 0 x) ≤ 6 * (2 * hS A + 1)) :
      ∃ x ∈ X, dist (sh.fine.ef z) (A.ef x) ≤ 6 * a0 A :=
    hz.elim fun x hx ↦ ⟨e x, hx.1, sh.dist_le_six_mul_a0 hx.2⟩
  have key := H (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _)
    (two_mul_six_mul_lt hL) hω hωc hU (hP.mono (fun z hz ↦ hX hz) le_rfl) (s := s)
    (v := v ∘ e) (fun μ z hz ↦ hs μ z (hX hz)) (fun x hx ↦ hv _ hx) μ
  have hD (κ : Fin 4) (y) : a0 A * ‖Dfw (PairConcrete.aC A) (sh.averageMap U) κ v (e y)‖ =
      ‖Ad (avgM U (up (hS A) A.mT (A.k + 1) 0 y) κ (hS A)) ((v ∘ e) (y + unit _ κ)) -
        (v ∘ e) y‖ := by
    refine (mul_norm_Dfw (a0_pos A) (sh.averageMap U) κ v (e y)).trans ?_
    rw [he, averageMap_apply_cast, ← Site.cast_add_unit]
    rfl
  have hl : ∑ y, ntr ((QpStep (hS A) A.mT (A.k + 1) 0 U (s μ) y - straightLiftT (h := hS A)
        (m := A.mT) (k := A.k + 1) (j := 0) U (Nat.succ_pos _) ⊤ s μ y) * (v ∘ e) y) =
      ∑ y, ntr ((sh.scalarMap U (s μ) y - sh.formMap U s μ y) * v y) :=
    Fintype.sum_equiv e _ _ fun y ↦ by
      rw [he, scalarMap_apply_cast, formMap_apply_cast]
      rfl
  have hr : ∑ y, (∑ κ, ‖Ad (avgM U (up (hS A) A.mT (A.k + 1) 0 y) κ (hS A))
        ((v ∘ e) (y + unit _ κ)) - (v ∘ e) y‖ + ω * ‖(v ∘ e) y‖) =
      ∑ y, (∑ κ, a0 A * ‖Dfw (PairConcrete.aC A) (sh.averageMap U) κ v y‖ + ω * ‖v y‖) :=
    Fintype.sum_equiv e _ _ fun y ↦
      congrArg (· + ω * ‖v (e y)‖) (sum_congr rfl fun κ _ ↦ (hD κ y).symm)
  exact (congrArg norm hl).symm.trans_le (key.trans_eq (congrArg (C * M * ·) hr))

/-- **The average of a commutator** (Supplement, the proof of `lem:two-run-vertex`, the entry
`i[K, λ]`): the mean of the products against the product of the means.  If the plaquettes of `U`
within `6a₀` of a site `y` of run A are at most `ω`, and there `‖K‖ ≤ B`, `‖λ‖ ≤ M` and
`‖D_U λ‖ ≤ M₁`, the two differ by at most `C B (a₀M₁ + ωM)` at `y`. -/
theorem exists_norm_firstQ2_lie_sub_le (hL : 7 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ (A : SeqDom) (sh : A.IsLocalShift)
      (U : Config N (SequenceAverages.N0 sh.fine)) (y : Site (SequenceAverages.N0 A)) (ω B M M₁ : ℝ)
      (K : Form2 N (SequenceAverages.N0 sh.fine)) (l : Form0 N (SequenceAverages.N0 sh.fine)),
      A.L = L → 0 ≤ ω → ω ≤ c → LatticeKappa.IsGField G U →
      BlockHolonomies.PlaqBoundHS U {z | dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A} ω →
      (∀ z, dist (sh.fine.ef z) (A.ef y) ≤ 6 * a0 A → (∀ μ μ', ‖K μ μ' z‖ ≤ B) ∧ ‖l z‖ ≤ M ∧
        ∀ κ, ‖Dfw (PairConcrete.aC sh.fine) U κ l z‖ ≤ M₁) → ∀ μ μ',
      ‖(sh.sourceMap U (fun i j x ↦ ⁅K i j x, l x⁆, 0, 0)).1 μ μ' y -
          ⁅(sh.sourceMap U (K, 0, 0)).1 μ μ' y, sh.scalarMap U l y⁆‖ ≤
        C * B * (a0 A * M₁ + ω * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_Q2step_lie_sub_le G ((L - 1) / 2)
  refine ⟨c, hc, C, hC, ?_⟩
  rintro A sh U y ω B M M₁ K l rfl hω hωc hU hP hK μ μ'
  rw [show (A.L - 1) / 2 = hS A from rfl] at H
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS A) A.mT A.k 0) y
  have hbox {z : Site (SequenceAverages.N0 sh.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (6 * (2 * hS A + 1))) :=
    hK z (sh.dist_le_six_mul_a0 (mem_siteBox.1 hz))
  have h₀ := hbox (self_mem_siteBox _ _)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h₀.1 0 0)
  have hM₁ : 0 ≤ M₁ := (norm_nonneg _).trans (h₀.2.2 0)
  have ha := a0_pos sh.fine
  have hle : a0 sh.fine ≤ a0 A := by
    rw [sh.a0_eq_mul_a0_fine]
    exact le_mul_of_one_le_left ha.le (by exact_mod_cast A.Lpos)
  rw [sourceMap_fst_apply_cast, sourceMap_fst_apply_cast, scalarMap_apply_cast]
  refine (H (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos _) (two_mul_six_mul_lt hL)
    hω hωc hU (hP.mono (fun z hz ↦ sh.dist_le_six_mul_a0 (mem_siteBox.1 hz)) le_rfl)
    (fun z hz ↦ (hbox hz).1 μ μ') (fun z hz ↦ (hbox hz).2.1) (o := a0 sh.fine * M₁)
    fun κ z hz ↦ (mul_norm_Dfw ha U κ l z).symm.trans_le
      (mul_le_mul_of_nonneg_left ((hbox hz).2.2 κ) ha.le)).trans (by gcongr)

end WilsonLoop

end CoreLean
