module

public import CoreLean.WilsonLoop.Core.BaseNeighbourhoodSites
public import CoreLean.WilsonLoop.Core.BoundaryDefined
public import CoreLean.WilsonLoop.Core.ReferenceField
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# A reference field in the setting of the operators

Core, `lem:reference-setting`: for the localised sequence `D'` with the Dirichlet
domain `Y` (`Y'` in the text), the set `X` (`Y'^∼`) is a neighbourhood as in `lem:base-setting`, and
a reference field with the constant `t` has the bounds `eq:base-setting` there with `α = t`. The form
of a base with the constant `τ`, cut off at `Y`, has the bounds `eq:base-setting-complex` with `3τ`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.retainedBaseNeighbourhood`: the condition on `X`.
* `CoreLean.WilsonLoop.IsReferenceField.retainedBaseFieldBounds`: the bounds of the gauge field.
* `CoreLean.WilsonLoop.IsBaseRep.retainedBaseComplexBounds`: the bounds of the form of a base, cut
  off at `Y`.

## References

* Core, `lem:reference-setting`, `lem:base-setting`, `eq:base-setting`, `eq:base-setting-complex`,
  `eq:base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}

/-- **The neighbourhood of `lem:base-setting`** (Core, `lem:reference-setting`(i)): `X` contains the
sites within `(20 + 5R₁)M₁a_j` of every site of the layer `j` of the localised sequence near `Y`, if
it contains the sites within `M_c a_i` of the sites of `Y ∩ Ω_i` (`hX`, the condition (G2)) and
`(20 + 5R₁)M₁ + 5 ≤ M_c`, where `M₁ = L^{e₁}` and `M_c = L^{e'}`. A site near `Y` which is not in `Y`
lies in the layer `0`, since `Y` is a support. -/
theorem LocalisedSetting.retainedBaseNeighbourhood {e₁ R₁ : ℕ} (he₁ : e₁ ≤ e')
    (hY : 𝔖.D'.Ω 1 ⊆ 𝔖.Y)
    (hX : ∀ i, ∀ x ∈ 𝔖.Y, x ∈ 𝔖.D.Ω i → ∀ y, dinf y x ≤ S.L ^ e' * S.L ^ i → y ∈ 𝔖.X)
    (hM : (20 + 5 * R₁) * S.L ^ e₁ + 5 ≤ S.L ^ e') :
    WalkLocal.RetainedBaseNeighbourhood (𝔖.D'.reblock e₁ he₁).toSeqDom e₁ R₁ (S.toTorus 𝔖.Y)
      (Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size))) := by
  refine (𝔖.D'.reblock e₁ he₁).retainedBaseNeighbourhood_of_dinf (ΩD := 𝔖.Y) (Z := 𝔖.X)
    fun j hj y hy hy' ⟨v, hv, hvy⟩ x hx ↦ ?_
  rw [DomainSeq.reblock_Ω] at hy
  by_cases hyY : y ∈ 𝔖.Y
  · refine hX j y hyY (𝔖.Ω_subset j hy) x (hx.trans ?_)
    exact Nat.mul_le_mul_right (S.L ^ j) (by omega)
  · have hj₀ : j = 0 := by
      by_contra h
      exact hyY (hY (𝔖.D'.Ω_anti (Nat.one_le_iff_ne_zero.2 h) hy))
    subst hj₀
    refine hX 0 v hv (by rw [𝔖.D.Ω_zero]; exact mem_univ v) x ?_
    have h₁ : dinf x v ≤ dinf x y + dinf y v := dinf_triangle x y v
    have h₂ : dinf y v = dinf v y := dinf_comm y v
    rw [pow_zero, mul_one] at hx ⊢
    omega

/-- **The bounds `eq:base-setting` of a reference field** (Core, `lem:reference-setting`(i)): the
domains of the localised sequence lie in those of the given one, so that the first property of a
reference field gives the bounds on `X` for the localised sequence with `α = t`. -/
theorem IsReferenceField.retainedBaseFieldBounds {hG : G.LieInput} {t : ℝ} (ht : 0 ≤ t)
    {U : SupportField G 𝔖.X} (hU : IsReferenceField 𝔖 hG t U) {e₁ : ℕ} (he₁ : e₁ ≤ e') :
    WalkLocal.RetainedBaseFieldBounds hG
      (Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size)))
      ((U.extend 1).toConfig.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) t := by
  rw [retainedBaseFieldBounds_iff_restrict_mem_regularFields (D := 𝔖.D'.reblock e₁ he₁)
    (W := 𝔖.X) (hG := hG) ht (U.extend 1), SupportField.restrict_extend]
  exact mem_regularFields_of_Ω_subset (D := 𝔖.D) (D' := 𝔖.D'.reblock e₁ he₁)
    (fun i ↦ 𝔖.Ω_subset i) hU.mem_regularFields

/-- **The form of a base, cut off at `Y`, in units of `a₀`**: `a₀𝐒` on the bonds with both ends in `Y`
and `0` on the others. The operators with the Dirichlet domain `Y` read the form on these bonds. -/
def LocalisedSetting.cutForm (𝔖 : LocalisedSetting he R he' R') (A : Form1 N S.size) :
    Form1 N S.size :=
  fun μ x ↦ if x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y then (S.spacing 0 : ℂ) • A μ x else 0

/-- **The bounds `eq:base-setting-complex` of the form of a base** (Core, `lem:reference-setting`(ii),
`lem:collar-kernels`), for the form cut off at `Y`: at a site of `Ω'₁`, whose neighbours lie in `Y`,
the first condition of `eq:base` gives them with `τ`, since `b(x) ≤ a(x)`; at the other sites the
layer is `0`, the values are at most `τ`, and the difference is at most the sum of two values. -/
theorem IsBaseRep.retainedBaseComplexBounds {hG : G.LieInput} {βd τ : ℝ} (hτ : 0 ≤ τ)
    (hY : 𝔖.D'.HasCollar 𝔖.Y) {U : SupportField G 𝔖.X} {A : Form1 N S.size} {W : Config N S.size}
    (hW : IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W) {e₁ : ℕ} (he₁ : e₁ ≤ e') :
    WalkLocal.RetainedBaseComplexBounds (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) G
      (Site.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 '' (𝔖.X : Set (Site S.size)))
      ((U.extend 1).toConfig.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (3 * τ) := by
  have hs : 0 < S.spacing 0 := S.spacing_pos 0
  have hL : 1 ≤ S.L := S.L_pos
  have hns : ‖(S.spacing 0 : ℂ)‖ = S.spacing 0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hUG : ∀ (μ : Fin 4) (x : Site S.size) (Z : Matrix (Fin N) (Fin N) ℂ),
      ‖Ad ((U.extend 1).toConfig μ x) Z‖ = ‖Z‖ :=
    fun μ x Z ↦ GaugeGroup.opNorm_Ad (G := G) (U.extend 1 μ x).2 Z
  -- the two parts of the first condition of a base
  have hA : ∀ x ∈ 𝔖.Y, ∀ b : ℝ, 0 ≤ b → b ≤ 𝔖.D.spacingAt x → ∀ (μ : Fin 4) (q : Fin 4 × Fin 4),
      b * ‖A μ x‖ + b ^ 2 * ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A q x‖ ≤ τ := by
    intro x hx b hb hba μ q
    refine le_trans ?_ (hW.unitNorm_le x hx)
    have ha : 0 ≤ 𝔖.D.spacingAt x := (𝔖.D.spacingAt_pos x).le
    unfold unitNorm
    have h₁ : ‖A μ x‖ ≤ ‖fun μ ↦ A μ x‖ := norm_le_pi_norm (fun μ ↦ A μ x) μ
    have h₂ : ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A q x‖ ≤
        ‖fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A i x‖ :=
      norm_le_pi_norm (fun i ↦ gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A i x) q
    gcongr
  have hval : ∀ (μ : Fin 4) (x : Site S.size), ‖𝔖.cutForm A μ x‖ ≤ τ := by
    intro μ x
    unfold LocalisedSetting.cutForm
    split_ifs with h
    · have h₁ := hA x h.1 (S.spacing 0) hs.le (S.spacing_monotone (Nat.zero_le _)) μ (0, 0)
      rw [norm_smul, hns]
      exact le_trans (le_add_of_nonneg_right (by positivity)) h₁
    · rwa [norm_zero]
  refine ⟨fun μ ↦ (Site.forall_cast (𝔖.D'.reblock e₁ he₁).size_eq_N0).2 fun x hx hx' ↦ ?_,
    (Site.forall_cast (𝔖.D'.reblock e₁ he₁).size_eq_N0).2 fun x _ _ ↦ ?_⟩
  · rw [Form1.cast_apply_cast]
    unfold LocalisedSetting.cutForm
    split_ifs with h
    · exact (G.lieCSubmodule hG).smul_mem _
        (hW.form_mem (μ, x) (mem_bondsIn.2 ⟨𝔖.Y_subset_X h.1, 𝔖.Y_subset_X h.2⟩))
    · exact (G.lieCSubmodule hG).zero_mem
  · intro a μ ν ξ
    have ha : a = (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x := by
      change (S.L : ℝ) ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.toDomSeq.sc
        (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) = _
      rw [DomainSeq.sc_toSeqDom_cast]
      rfl
    rw [← Site.cast_add_unit, Form1.cast_apply_cast, Form1.cast_apply_cast, Form1.cast_apply_cast,
      Config.cast_apply_cast]
    by_cases hx : x ∈ 𝔖.D'.Ω 1
    · have hY₀ : x ∈ 𝔖.Y := hY x x hx (by rw [dinf_self]; exact Nat.zero_le _)
      have hY₁ : ∀ κ : Fin 4, x + unit S.size κ ∈ 𝔖.Y := fun κ ↦
        hY _ x hx ((dinf_add_unit x κ).trans (by omega))
      have hY₂ : ∀ κ l : Fin 4, x + unit S.size κ + unit S.size l ∈ 𝔖.Y := fun κ l ↦
        hY _ x hx ((dinf_triangle _ (x + unit S.size κ) x).trans (by
          have h₁ := dinf_add_unit (x + unit S.size κ) l
          have h₂ := dinf_add_unit x κ
          omega))
      have hab : a * S.spacing 0 = 𝔖.D'.spacingAt x := by
        rw [ha, DomainSeq.spacingAt, Scales.spacing, Scales.spacing, ← zpow_natCast,
          ← zpow_add₀ (by exact_mod_cast S.L_pos.ne' : (S.L : ℝ) ≠ 0)]
        congr 1
        push_cast
        ring
      have h₁ := hA x hY₀ (a * S.spacing 0) (hab ▸ (𝔖.D'.spacingAt_pos x).le)
        (hab ▸ DomainSeq.spacingAt_le_of_Ω_subset 𝔖.Ω_subset x) μ (ν, ξ)
      have hg : Ad ((U.extend 1).toConfig ν x) (𝔖.cutForm A ξ (x + unit S.size ν)) -
          𝔖.cutForm A ξ x = ((S.spacing 0 : ℂ) * (S.spacing 0 : ℂ)) •
            gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A (ν, ξ) x := by
        have hs' : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        simp only [LocalisedSetting.cutForm, hY₀, hY₁, hY₂, and_self, ite_true, gradU, Dfw]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hs', mul_one, smul_sub, Ad_smul]
      have hv : 𝔖.cutForm A μ x = (S.spacing 0 : ℂ) • A μ x := by
        simp only [LocalisedSetting.cutForm, hY₀, hY₁, and_self, ite_true]
      rw [hg, hv, norm_smul, norm_smul, norm_mul, hns]
      calc a * (S.spacing 0 * ‖A μ x‖) + a ^ 2 * (S.spacing 0 * S.spacing 0 *
              ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A (ν, ξ) x‖)
          = a * S.spacing 0 * ‖A μ x‖ + (a * S.spacing 0) ^ 2 *
              ‖gradU (S.spacing 0 : ℂ) (U.extend 1).toConfig A (ν, ξ) x‖ := by ring
        _ ≤ τ := h₁
        _ ≤ 3 * τ := by linarith only [hτ]
    · have ha₁ : a = 1 := by
        rw [ha, Nat.le_zero.1 (DomainSeq.sc_le_of_notMem (D := 𝔖.D') (i := 0) hx), pow_zero]
      have h₁ : ‖Ad ((U.extend 1).toConfig ν x) (𝔖.cutForm A ξ (x + unit S.size ν)) -
          𝔖.cutForm A ξ x‖ ≤ τ + τ :=
        (norm_sub_le _ _).trans (add_le_add ((hUG ν x _).trans_le (hval ξ _)) (hval ξ x))
      rw [ha₁, one_mul, one_pow, one_mul]
      linarith only [h₁, hval μ x]

end CoreLean.WilsonLoop
