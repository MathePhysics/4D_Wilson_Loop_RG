module

public import CoreLean.LAIIF28
public import CoreLean.LAStepGridRep
public import CoreLean.RefCoefBound
public import CoreLean.LAIIFC12
public import CoreLean.LAIIFC2

@[expose] public section

/-! # The clause of the grid maps at the step

BALABAN_CORE.tex, `prop:localised-action`(ii), `eq:localised-action-grid`: `𝐕'(τ(Y); τ_*q, τ_*A) = 𝐕(Y; q, A)` for the
potentials of the pairs of two settings of the step.
* `StepGrid.bond_pre` : a bond of `T'^{(n)}` in `τ(Y)` is the image of a bond of `T^{(n)}` in `Y`.
* `StepGrid.field_corr` : the transport of the restriction of `A` to the bonds of `Y` is a function of the second setting,
  and agrees with every `A'' = τ_*A` on the bonds of `τ(Y)`.
* `pair_grid`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- The two maps of the sites of `T^{(n)}` to the fine sites are equal. -/
lemma ups_eq_upN (S : SeqDom) {n : ℕ} (y : Site (nn (hS S) S.mT S.k n)) :
    SFCov.ups (hS S) S.mT S.k n y = upN (hS S) S.mT S.k n y := by
  rw [RetainedUnit.ups_eq_upTo, ← upN_eq_upTo]

namespace StepGrid

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Y Z : Set 𝒢.Tr} {Y' Z' : Set 𝒢'.Tr}
  (D : StepGrid 𝒢 𝒢' O O' Z Z')

include D

/-- **A site of `T'^{(n)}` in `τ(Y)` is the image of a site of `T^{(n)}` in `Y`.** -/
theorem site_pre (hYZ : Y ⊆ Z) (hYY : MapsOnto 𝒢 𝒢' D.τ Y Y') {z' : Site (nn (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n)}
    (h1 : levelPoint 𝒢'.S n z' ∈ Y') :
    ∃ z : Site (nn (hS D.W.T) D.W.T.mT D.W.T.k D.W.n), upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ fineSet 𝒢.S Y ∧
      D.W.τn z = z' := by
  have e1 : upN (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n z' ∈ fineSet 𝒢'.S Y' := by
    show 𝒢'.S.ef (upN (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n z') ∈ Y'
    exact Set.mem_of_eq_of_mem (levelPoint_eq_ef 𝒢'.S hj'.le z').symm h1
  obtain ⟨x, hx, hxe⟩ : ∃ x ∈ fineSet 𝒢.S Y, D.τ.map x = upN (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n z' := by
    rw [← hYY] at e1; exact e1
  have hxX : x ∈ D.W.X := D.sub_X (hYZ hx)
  have hv : D.W.τ.isId = false → ∀ μ, ((D.W.S.L ^ (0 + D.W.n) : ℕ) : ℤ) ∣ D.W.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (show 0 + n ≤ 𝒢.S.mM + n by omega))).trans (D.vdvd h μ)
  have hL' : Blocks.InLat D.W.T'.L (0 + D.W.n) (D.W.τ.map x) := by
    rw [zero_add]
    exact (congrArg (Blocks.InLat 𝒢'.S.L n) hxe).mpr (by
      rw [upN_eq_upTo, ← RetainedUnit.ups_eq_upTo]; exact RetainedUnit.inLat_ups 𝒢'.S hj'.le z')
  have hL : Blocks.InLat 𝒢.S.L n x := by
    have h := (D.W.inLat_map_iff (a := 0) (b := D.W.n) (by have := D.W.n_le_kT; omega) (by have := D.W.n_le_kT'; omega)
      hv hxX).2 hL'
    rw [zero_add] at h
    exact h
  have hz := upN_crd 𝒢.S n hj.le x hL
  refine ⟨crd 𝒢.S n (𝒢.S.ef x), Set.mem_of_eq_of_mem hz hx, ?_⟩
  apply RetainedUnit.ups_injective' (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n hj'.le
  exact (ups_eq_upN 𝒢'.S _).trans (((D.W.upN_τn (Set.mem_of_eq_of_mem hz hxX)).trans
    ((congrArg D.τ.map hz).trans hxe)).trans (ups_eq_upN 𝒢'.S z').symm)

/-- **A bond of `T'^{(n)}` in `τ(Y)` is the image of a bond of `T^{(n)}` in `Y`.** -/
theorem bond_pre (hYZ : Y ⊆ Z) (hYY : MapsOnto 𝒢 𝒢' D.τ Y Y') {μ : Fin 4}
    {z' : Site (nn (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n)} (h1 : levelPoint 𝒢'.S n z' ∈ Y')
    (h2 : levelPoint 𝒢'.S n (z' + unit _ (D.τ.σ μ)) ∈ Y') :
    ∃ z : Site (nn (hS D.W.T) D.W.T.mT D.W.T.k D.W.n), upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ fineSet 𝒢.S Y ∧
      upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n (z + unit _ μ) ∈ fineSet 𝒢.S Y ∧ D.W.τn z = z' := by
  obtain ⟨z, hz, hze⟩ := D.site_pre hYZ hYY h1
  obtain ⟨z₂, hz₂, hze₂⟩ := D.site_pre hYZ hYY h2
  refine ⟨z, hz, ?_, hze⟩
  -- the sites within `L^n` of `Ŷ` lie in `X̂`
  have hzX := D.sub_X (hYZ hz)
  have hu : z + unit _ μ = ofs z (Pi.single μ 1) := by
    rw [ofs_eq_add_sum, Finset.sum_eq_single μ (fun σ _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
  have hs1 : ∀ σ, |(Pi.single μ 1 : Fin 4 → ℤ) σ| ≤ 1 := fun σ => by
    by_cases h : σ = μ
    · subst h; rw [Pi.single_eq_same]; exact le_of_eq abs_one
    · rw [Pi.single_eq_of_ne h]; exact zero_le_one
  have hh : (2 * hS 𝒢.S + 1) ^ n = 𝒢.S.L ^ n := by rw [← SequenceAverages.L_eq 𝒢.S]
  have hs2 : ∀ σ, |(((2 * hS 𝒢.S + 1) ^ n : ℕ) : ℤ) * (Pi.single μ 1 : Fin 4 → ℤ) σ| ≤ ((𝒢.S.L ^ n : ℕ) : ℤ) := fun σ => by
    rw [hh, abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_of_le_one_right (Int.natCast_nonneg _) (hs1 σ)
  have hM5 := D.M5
  have hP : 5 * 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (𝒢.S.mM + n) := by rw [pow_add]; exact Nat.mul_le_mul_right _ hM5
  have hPn : 1 ≤ 𝒢.S.L ^ n := Nat.one_le_pow _ _ 𝒢.S.Lpos
  have hP1 : 𝒢.S.L ^ (𝒢.S.mM + n) ≤ 𝒢.S.L ^ (𝒢.S.mM + n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ _)
  have hN := N0_large 𝒢.wide hj
  have hN' := N0_large 𝒢'.wide hj'
  rw [L_same 𝒢 𝒢', mM_same 𝒢 𝒢'] at hN'
  have hzu : upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n (ofs z (Pi.single μ 1)) ∈ D.W.X := by
    refine ⟨_, hYZ hz, ?_⟩
    rw [upN_ofs _ _ _ _ D.W.n_le_kT]
    refine (dinf_ofs_self_le _ hs2).trans ?_
    change 𝒢.S.L ^ n ≤ 12 * 𝒢.S.L ^ (𝒢.S.mM + n) - 1
    omega
  have hsm : ∀ S₀ : ℕ, 20 * 𝒢.S.L ^ (𝒢.S.mM + n + 1) < S₀ → ∀ σ,
      2 * |(((2 * hS 𝒢.S + 1) ^ n : ℕ) : ℤ) * (Pi.single μ 1 : Fin 4 → ℤ) σ| < (S₀ : ℤ) := fun S₀ h σ => by
    have h1 := hs2 σ
    have h2 : (2 : ℤ) * ((𝒢.S.L ^ n : ℕ) : ℤ) < (S₀ : ℤ) := by exact_mod_cast (by omega : 2 * 𝒢.S.L ^ n < S₀)
    linarith only [h1, h2]
  have hτ := D.W.τn_ofs (Pi.single μ 1) hzX hzu (hsm _ hN) (hsm _ hN')
  have hu' : z' + unit _ (D.τ.σ μ) = ofs z' (Pi.single (D.τ.σ μ) 1) := by
    rw [ofs_eq_add_sum, Finset.sum_eq_single (D.τ.σ μ) (fun σ _ h => by rw [Pi.single_eq_of_ne h, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul]
  have e : D.W.τn (ofs z (Pi.single μ 1)) = D.W.τn z₂ :=
    hτ.trans ((congrArg₂ ofs hze (GridMaps.single_comp_symm D.τ.σ μ 1)).trans (hu'.symm.trans hze₂.symm))
  have e2 := D.W.τn_inj hzu (D.sub_X (hYZ hz₂)) e
  rw [hu, e2]
  exact hz₂

/-- **The transport of `A` on the bonds of `Y`** (see the module documentation). -/
theorem field_corr (hYZ : Y ⊆ Z) (hYY : MapsOnto 𝒢 𝒢' D.τ Y Y') {g εf : ℝ} (hg : 0 ≤ g) {A : 𝒢.Fld} {A'' : 𝒢'.Fld}
    (hA : 𝒢.IsField g εf A) (hA'' : 𝒢'.IsField g εf A'')
    (hAA : ∀ μ y y', levelPoint 𝒢.S n y ∈ Y → levelPoint 𝒢.S n (y + unit _ μ) ∈ Y →
      D.τ.map (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y) = SFCov.ups (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n y' → A'' (D.τ.σ μ) y' = A μ y) :
    ∃ A₁ : 𝒢.Fld, 𝒢.IsField g εf A₁ ∧ 𝒢.AgreeOn Y A A₁ ∧ 𝒢'.IsField g εf (D.W.transportNL A₁) ∧
      𝒢'.AgreeOn Y' (D.W.transportNL A₁) A'' := by
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : 𝒢.Fld, ∀ μ y,
      A₁ μ y = if levelPoint 𝒢.S n y ∈ Y ∧ levelPoint 𝒢.S n (y + unit _ μ) ∈ Y then A μ y else 0 := ⟨_, fun _ _ => rfl⟩
  have hle : ‖A₁‖ ≤ ‖A‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg A)).2 fun y => ?_
    rw [hA₁]
    split_ifs
    · exact (norm_le_pi_norm (A μ) y).trans (norm_le_pi_norm A μ)
    · rw [norm_zero]; exact norm_nonneg A
  have hin : ∀ y : Site (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n), levelPoint 𝒢.S n y ∈ Y ↔
      upN (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n y ∈ fineSet 𝒢.S Y := fun y => by rw [levelPoint_eq_ef 𝒢.S hj.le y]; rfl
  have hmap : ∀ z, upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ D.W.X →
      D.τ.map (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n z) = SFCov.ups (hS 𝒢'.S) 𝒢'.S.mT 𝒢'.S.k n (D.W.τn z) := fun z hz =>
    ((congrArg D.τ.map (ups_eq_upN 𝒢.S z)).trans (D.W.upN_τn hz).symm).trans (ups_eq_upN 𝒢'.S (D.W.τn z)).symm
  -- the value at the image of a site
  have hval : ∀ μ z, upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ D.W.X → A₁ μ z = 0 ∨ A₁ μ z = A'' (D.τ.σ μ) (D.W.τn z) :=
    fun μ z hz => by
      by_cases h : levelPoint 𝒢.S n z ∈ Y ∧ levelPoint 𝒢.S n (z + unit _ μ) ∈ Y
      · right
        exact ((hA₁ μ z).trans (ite_eq_left h)).trans (hAA μ z (D.W.τn z) h.1 h.2 (hmap z hz)).symm
      · exact Or.inl ((hA₁ μ z).trans (ite_eq_right h))
  have hA₁l : ∀ μ y, A₁ μ y ∈ G.lieC := fun μ y => by
    rw [hA₁]
    split_ifs
    · exact hA.lieC μ y
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG
  refine ⟨A₁, ⟨fun μ y h => ?_, hA₁l, (mul_le_mul_of_nonneg_left hle hg).trans_lt hA.small⟩,
    fun μ y h1 h2 => ((hA₁ μ y).trans (ite_eq_left ⟨h1, h2⟩)).symm, ⟨fun μ z' h => ?_, transportNL_mem_lieC (G := D.W) hG (A := A₁) hA₁l,
      (mul_le_mul_of_nonneg_left ((norm_transportNL_le (G := D.W) A₁).trans hle) hg).trans_lt hA.small⟩, fun μ z' h1 h2 => ?_⟩
  · rw [hA₁, hA.supp μ y h, ite_self]
  · change D.W.transportN A₁ μ z' = 0
    by_cases hex : ∃ z, upN (hS D.W.T) D.W.T.mT D.W.T.k D.W.n z ∈ D.W.X ∧ D.W.τn z = z'
    · obtain ⟨z, hz, rfl⟩ := hex
      obtain ⟨μ, rfl⟩ := D.τ.σ.surjective μ
      change D.W.transportN A₁ (D.W.τ.σ μ) _ = 0
      rw [D.W.transportN_τn A₁ hz μ]
      rcases hval μ z hz with h0 | h0
      · exact h0
      · exact h0.trans (hA''.supp _ _ h)
    · unfold transportN
      exact dite_eq_right hex
  · obtain ⟨μ, rfl⟩ := D.τ.σ.surjective μ
    obtain ⟨z, hz, hzu, rfl⟩ := D.bond_pre hYZ hYY h1 h2
    have hzX := D.sub_X (hYZ hz)
    refine (D.W.transportN_τn A₁ hzX μ).trans (((hA₁ μ z).trans (ite_eq_left ⟨(hin z).2 hz, (hin _).2 hzu⟩)).trans
      (hAA μ z (D.W.τn z) ((hin z).2 hz) ((hin _).2 hzu) (hmap z hzX)).symm)

end StepGrid

end RetainedUnit
end CoreLean
