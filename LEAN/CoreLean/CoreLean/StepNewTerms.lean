/-
The new regular terms of a step (BALABAN_CORE.tex, `thm:small-field-step`, `eq:step-family`):
`𝐄^{(n+1)}(Z, q, z) = N_Z^{-1}(𝖤(Z; q) + 𝖤^d(Z; q) + 𝖹(Z; q))`, `N_Z` the number of the points of `T^{(n+1)}` in `Z`.

* `FluctStep.Et`: `𝖤(Z; ·)` on the pairs on `Z` for a set `Z` of the torus, `0` if `Z` is not a union of cubes in `Λ`;
* `FluctStep.stepSum`, `FluctStep.newE`: the sum of the three terms, and the family;
* `new_terms`: the properties (i)–(iii) of `def:regular-terms` on the domains in `Λ`, with the constant
  `E₀ = max{1, 3C_det, 66d(M+1)⁴e^{15κ}}`, and the independence of the second entry at the bonds which are not interior.
-/
module

public import CoreLean.InteriorLocal
public import CoreLean.WilsonLoop.Core.HolomorphicOnPairs
public import CoreLean.StepActSpaceLog
public import CoreLean.StepActDet

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages

/-- The restriction of a pair on `X` to `X` is the pair. -/
theorem restrictPairTo_self {N : ℕ} [NeZero N] {S : SeqDom} (X : Set (Tor (ellT S.L S.mT))) (q : PairOn (N := N) S X) :
    restrictPairTo S X X q = q :=
  Prod.ext (funext fun b => dite_eq_left b.2) (funext fun b => dite_eq_left b.2)

end RetainedSmallField

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep

variable {N : ℕ} [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **The term `𝖤(Z; ·)`** on the pairs on the bonds of `Z`. -/
def Et (Z : Set 𝒢.Tr) (q : PairOn (N := N) 𝒢.S Z) : ℂ :=
  if h : scaleCubesIn 𝒢.S 𝒢.step.lt_k Z ⊆ X.ΛF then
    X.Ep 𝒱 h (restrictPairTo 𝒢.S Z (X.gs (scaleCubesIn 𝒢.S 𝒢.step.lt_k Z)) q) else 0

/-- On a union of cubes in `Λ` it is the function of `thm:fluctuation-integral`. -/
lemma Et_gs {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) : X.Et 𝒱 (X.gs W) = X.Ep 𝒱 hW := by
  funext q
  have key : ∀ (W' : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (_ : W' = W) (h : W' ⊆ X.ΛF),
      X.Ep 𝒱 h (restrictPairTo 𝒢.S (X.gs W) (X.gs W') q) = X.Ep 𝒱 hW q := by
    rintro W' rfl h
    rw [restrictPairTo_self]
  have e : scaleCubesIn 𝒢.S 𝒢.step.lt_k (X.gs W) = W := cubesIn_gset 𝒢.step.lt_k W
  rw [Et, dite_eq_left (e.subset.trans hW)]
  exact key _ e _

/-- **The sum of the three terms** of `eq:step-family`. -/
def stepSum (Br : ℝ) (hBr : 1 ≤ Br) (Z : Set 𝒢.Tr) (q : PairOn (N := N) 𝒢.S Z) : ℂ :=
  X.Et 𝒱 Z q + X.Ed Br hBr Z q + X.Zd Br hBr Z q

/-- **The family `𝐄^{(n+1)}`** (`eq:step-family`). -/
def newE (Br : ℝ) (hBr : 1 ≤ Br) : TermFamily (N := N) 𝒢.S := fun Z q _ =>
  (((𝒢.S.TL (n + 1) ∩ Z).ncard : ℝ) : ℂ)⁻¹ * X.stepSum 𝒱 Br hBr Z q

/-- **The constant `E₀` of the family.** -/
def E₀new (Br : ℝ) (hBr : 1 ≤ Br) : ℝ := max 1 (max (3 * (X.det Br hBr).Cdet hG)
  (66 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4 * Real.exp (15 * κ)))

/-- **The size of the three terms** is at most `E₀e^{-κd}`. -/
lemma three_le {Br : ℝ} {hBr : 1 ≤ Br} {d : ℝ} (hd : 0 ≤ d) {e e' z : ℂ}
    (h₁ : ‖e‖ ≤ PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) * Real.exp (-(κ * d)))
    (h₂ : ‖e'‖ ≤ (X.det Br hBr).Cdet hG * Real.exp (-(23 / 20 * κ * d)))
    (h₃ : ‖z‖ ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4) (h₄ : 15 < d → z = 0) :
    ‖e + e' + z‖ ≤ X.E₀new Br hBr * Real.exp (-κ * d) := by
  have hκ0 : 1 ≤ κ := (by unfold kappaL; norm_num : (1 : ℝ) ≤ kappaL).trans X.hκ
  have hκd : 0 ≤ κ * d := mul_nonneg (zero_le_one.trans hκ0) hd
  have hx := Real.exp_pos (-(κ * d))
  obtain ⟨m₁, m₂⟩ := max_le_iff.1 (le_refl (X.E₀new Br hBr))
  obtain ⟨m₂, m₃⟩ := max_le_iff.1 m₂
  -- the polymer logarithm
  have k₁ : PolymerGrid.C7 * (X.C₁₁ * 𝔫.εf) ≤ 1 / 3 := by
    have hC7 : 0 ≤ PolymerGrid.C7 := div_nonneg (Real.exp_pos _).le PolymerGrid.c7_pos.le
    refine (mul_le_mul_of_nonneg_left X.thr₁ hC7).trans ?_
    have e : PolymerGrid.C7 * (PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ))) =
        Real.exp (3 * PolymerGrid.kappa2 + -3 * (11 / 10 * κ)) := by
      rw [Real.exp_add, ← mul_assoc]
      exact congrArg (· * _) (div_mul_cancel₀ _ PolymerGrid.c7_pos.ne')
    have h := (kappa_le X.hκ).2
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith only [this]
    rw [e]
    refine (Real.exp_le_exp.2 (by linarith only [h, hκ0] : _ ≤ -(2 : ℝ))).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have b₁ : ‖e‖ ≤ X.E₀new Br hBr / 3 * Real.exp (-(κ * d)) :=
    h₁.trans (mul_le_mul_of_nonneg_right (k₁.trans (div_le_div_of_nonneg_right m₁ (by norm_num))) hx.le)
  -- the determinant
  have b₂ : ‖e'‖ ≤ X.E₀new Br hBr / 3 * Real.exp (-(κ * d)) := by
    refine h₂.trans (mul_le_mul (by linarith only [m₂]) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (div_nonneg (zero_le_one.trans m₁) (by norm_num)))
    have e : 23 / 20 * κ * d = 23 / 20 * (κ * d) := mul_assoc _ _ _
    rw [e]; linarith only [hκd]
  -- the Jacobian
  have b₃ : ‖z‖ ≤ X.E₀new Br hBr / 3 * Real.exp (-(κ * d)) := by
    by_cases h15 : 15 < d
    · rw [h₄ h15, norm_zero]
      exact mul_nonneg (div_nonneg (zero_le_one.trans m₁) (by norm_num)) hx.le
    · have h0 : (0 : ℝ) ≤ 22 * (Module.finrank ℝ (JacReal.VR hG) : ℝ) * ((𝒢.S.L ^ 𝒢.S.mM : ℕ) + 1 : ℝ) ^ 4 := by positivity
      have h1 : 1 ≤ Real.exp (15 * κ) * Real.exp (-(κ * d)) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have := mul_le_mul_of_nonneg_left (not_lt.1 h15) (zero_le_one.trans hκ0)
        linarith only [this]
      refine h₃.trans ((le_mul_of_one_le_right h0 h1).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [m₃]) hx.le
  rw [neg_mul]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith only [b₁, b₂, b₃]

end FluctStep

/-- **`thm:small-field-step`(i) without the covariances**, on the domains in `Λ` (see the module documentation). -/
theorem new_terms {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      (∀ j, (𝒞.T j).IsFull) → 𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z : Set 𝒢.Tr, IsLocDomain 𝒢.S (n + 1) Z → Z ⊆ 𝒢.Λ → ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z,
      HolomorphicOnPairs 𝒢.S G (fun q => X.newE 𝒱 Br hBr Z q z) (pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁) ∧
      (∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, ∀ w : Site (SequenceAverages.N0 𝒢.S) →
        (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, w x ∈ G.carrier) →
        X.newE 𝒱 Br hBr Z (gaugePair 𝒢.S w q) z = X.newE 𝒱 Br hBr Z q z) ∧
      (∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁,
        ‖X.newE 𝒱 Br hBr Z q z‖ ≤ X.E₀new Br hBr * Real.exp (-κ * linearSize 𝒢.S (n + 1) Z)) ∧
      ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, ∀ q' ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁,
        q.1 = q'.1 → (∀ b : XBonds 𝒢.S Z, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) b.val.1 b.val.2 → q.2 b = q'.2 b) →
        X.newE 𝒱 Br hBr Z q z = X.newE 𝒱 Br hBr Z q' z := by
  obtain ⟨c₀, hc₀, r, hr, H₂⟩ := det_terms hG hGc hconn hN R₀ hR₀
  obtain ⟨γ₀, hγ₀, H₁⟩ := fluctuation_space hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₀, hc₀, min γ₀ (Real.log (1 + r) / 3), lt_min hγ₀ (div_pos (Real.log_pos (by linarith only [hr.pos])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hful hc hγ hϱ hM Br hBr hQ a₀ a₁ hR Z hZ hZΛ z hz
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  -- the domain as a union of cubes in `Λ`
  obtain ⟨W, hW, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  obtain ⟨⟨dh, zh⟩, dinv, -, dbd, dzero⟩ := H₂ X hc (hγ.trans (min_le_right _ _)) hBr hR _ hZΛ hZ ⟨z, hz.2⟩
  obtain ⟨eh, einv, -, -, ebd⟩ := H₁ X 𝒱 hful (hγ.trans (min_le_left _ _)) hϱ hM hW hBr hQ hR _ rfl _ _ _ (Or.inr ⟨rfl, rfl, rfl⟩)
  rw [← X.Et_gs 𝒱 hW] at eh einv ebd
  have hN1 : (1 : ℝ) ≤ ((𝒢.S.TL (n + 1) ∩ X.gs W).ncard : ℝ) := by
    exact_mod_cast (ncard_pos ((𝒢.S.finite_TL hj).inter_of_left _)).2 ⟨z, hz⟩
  have hholo : HolomorphicOnPairs 𝒢.S G (fun q => X.newE 𝒱 Br hBr (X.gs W) q z)
      (pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁) := ((eh.add dh).add zh).const_mul _
  have hbd : ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁,
      ‖X.newE 𝒱 Br hBr (X.gs W) q z‖ ≤ X.E₀new Br hBr * Real.exp (-κ * linearSize 𝒢.S (n + 1) (X.gs W)) := fun q hq => by
    have e : linearSize 𝒢.S (n + 1) (X.gs W) = (scaleGrid 𝒢.S (n + 1)).d W ∅ := linearSize_gset hj W
    refine le_trans ?_ (X.three_le (linearSize_nonneg' 𝒢.S (n + 1) (X.gs W)) (by rw [e]; exact ebd q) (dbd q hq).1 (dbd q hq).2
      (dzero q))
    refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hN1)]
    exact inv_le_one_of_one_le₀ hN1
  refine ⟨hholo, fun q hq w hw => ?_, hbd, fun q hq q' hq' h₁ h => ?_⟩
  · unfold FluctStep.newE FluctStep.stepSum
    rw [einv q w hw, (dinv q hq w hw).1, (dinv q hq w hw).2]
  · exact interior_local_of_holo hholo (space_sub_manifold X.lieC) hbd hq hq' h₁ h

end WalkFamilies

end CoreLean
