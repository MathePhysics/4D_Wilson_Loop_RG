module

public import CoreLean.StepBeta
public import CoreLean.StepNumbers
public import CoreLean.StepPermCov
public import CoreLean.StepSumCov
public import CoreLean.StepContH
public import CoreLean.StepRate
public import CoreLean.StepActFluct

@[expose] public section

/-! # `thm:small-field-step`, the regular terms of a step

BALABAN_CORE.tex, `thm:small-field-step`. For `κ ≥ 2^{15}`, small `γ`, and `B_r ≥ 1` let `ᾱ₁`, `ᾱ₀`, `E₀` be the numbers of
`StepNumbers`. For every large power `M` of `L` and every small `ε^f` the family `𝐄^{(n+1)}` of `eq:step-family` (`FluctStep.newE`),
formed in the torus setting with the trivial data, has the following properties (`StepTheorem`):
* (i) the properties (i)–(vii) of `def:regular-terms` with the constants `(ᾱ₀, ᾱ₁, E₀, κ)` (`StepTerms`);
* (ii) the terms in a region, `eq:step-family-region`;
* (iii) the identity on the torus, `eq:step-torus-identity`;
* (iv) the reality of the sums and of the coefficient;
* (v) the continuity in the couplings;
* (vi) the higher rate, `eq:step-family-rate`. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge
  RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss ConjAlgebra ActStep
  Contracted Contracted.Grid RetainedVariational JacReal

variable {N : ℕ} [NeZero N]

section Statement

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **The conclusions of `thm:small-field-step`** for the family `𝐄^{(n+1)}` of the step `X` on the torus. -/
structure StepTheorem (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) : Prop where
  /-- (i) -/
  terms : StepTerms 𝒢.Q (n + 1) α₀ α₁ E₀ κ (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br)
  /-- (ii): a second setting with the same numbers, a grid map `τ` of `Z` onto `Z' ⊂ Λ'`, and corresponding old terms. The last
  statement is the one on a second torus setting, whose family is `X'.newE`. -/
  region : ∀ {𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}
    (X' : FluctStep 𝔫 𝒢' 𝒞'), 𝒢'.Q.Br = 𝒢.Q.Br → 𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) →
    (∀ b b', X'.cut.χ b' = X.cut.χ b) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)), τ.σ = 1 → ∀ (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
    Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z → ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁,
    ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' →
      q' ∈ pairSpace₂ (𝒢'.Q.withBr 𝒢.Q.Br 𝒢.Q.one_le_Br) (n + 1) Z' α₀ α₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z =
        X'.stepSum 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' ∧
      ∀ z z', X'.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' z' = X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z
  /-- (iii): the torus setting with other data, `U_{n+1} = D'.U` -/
  identity : ∀ (D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF) (h' : B₃ * D'.ε₁ ≤ cloc)
    (X' : FluctStep 𝔫 (𝒢.withD D' h') (𝒞.withD D' h')), X'.cut = X.cut →
    ∃ hq : ∀ c : Bd 𝒢.S (n + 1), ∀ B ∈ G.lie, qc X'.avg (X'.bot c) c.1 (hS 𝒢.S) B ∈ G.lie, ∀ σ₀ : ℝ, 0 < σ₀ →
      Complex.exp (∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1)),
          regularSumAt hG (n + 1) (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) D'.U z) =
        (((𝔫.F.γr / (2 * Real.pi)) ^ (((Module.finrank ℝ (VR hG) * X'.nBonds : ℕ) : ℝ) / 2) *
            (σ₀ * ((𝒢.S.L : ℝ) ^ (3 * Module.finrank ℝ (VR hG)))⁻¹) ^ Fintype.card (Bd 𝒢.S (n + 1)) : ℝ) : ℂ) *
          ((∏ c : Bd 𝒢.S (n + 1),
            (σ₀ * |LinearMap.det (restrR hG (JacF.Lq X'.avg (X'.bot c) c.1 (hS 𝒢.S)) (JacF.Lq_mem_lie (hq c)))|)⁻¹ : ℝ) : ℂ) *
          (X'.gauss : ℂ) * X'.integral 𝒱
  /-- (iv) -/
  real : (∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG 𝒢.S 𝒢.Q.P.aV0 j (hjn.trans 𝒢.step.lt_k.le) (𝒞.T j).E) →
    RealSums hG 𝒢.S 𝒢.Q.P.aV0 (n + 1) 𝒢.step.lt_k (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) ∧
    ∀ (c : ZoneChart 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k)
      (P : LBond (zoneT 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k) → LBond (zoneT 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k) → ℂ),
      (∀ B₁ B₂ : LBond (zoneT 𝒢.S 𝒢.Q univ (n + 1) 𝒢.step.lt_k) → G.lieCSubmodule hG,
        polForm 𝒢.S c (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br) B₁ B₂ =
          ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Matrix (Fin N) (Fin N) ℂ) * (B₂ b' : Matrix (Fin N) (Fin N) ℂ))) →
      (∀ b b', P b b' = P b' b) → (Cover.polBeta 𝒢.S 𝒢.Q 𝒢.step.lt_k P).im = 0
  /-- (v) -/
  cont : ∀ {Pm : Type} [MetricSpace Pm] (𝒞h : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) (Xh : ∀ h, FluctStep 𝔫 𝒢 (𝒞h h)),
    Couplings.Cont 𝒢 𝒞h → (∀ h, (Xh h).cut = X.cut) →
    (∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (X.cut.χ b) t) →
    ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      ∀ z, Continuous fun h => (Xh h).newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z
  /-- (vi) -/
  rate : X.Sharp → 2 ^ 11 * X.epsS ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
    ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z, ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁, ‖X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z‖ ≤
      Real.exp (9 / 4 * κ) * E₀ * Real.exp (-(23 / 20 * κ * linearSize 𝒢.S (n + 1) Z))

end Statement

/-- **The terms of a second setting** (`thm:small-field-step`(ii)): `new_terms_region` for a grid map of a domain `Z` onto a domain
`Z' ⊂ Λ'` with corresponding old terms. -/
theorem step_region {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞')
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      𝒢'.Q.Br = 𝒢.Q.Br → 𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → (∀ b b', X'.cut.χ b' = X.cut.χ b) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → Z ⊆ 𝒢.Λ →
      ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)), τ.σ = 1 → ∀ (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
      Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z →
      ∀ q ∈ pairSpace₂ (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁, ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' →
        q' ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z' a₀ a₁ ∧
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.newE 𝒱 Br hBr Z q z = X'.stepSum 𝒱 Br hBr Z' q' ∧
        ∀ z z', X'.newE 𝒱 Br hBr Z' q' z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 hc hγ hϱ hM hQ' hg hβ hχ Br hBr hBrQ a₀ a₁ hR Z hZ hZn hZΛ
    τ hσ Z' hZ' hZΛ' hon hT q hq q' hqq
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hj' : n + 1 ≤ 𝒢'.S.k := 𝒢'.step.lt_k
  obtain ⟨W, hW, hWc, rfl⟩ : ∃ W : Finset (scaleGrid 𝒢.S (n + 1)).Idx, W ⊆ X.ΛF ∧ (scaleGrid 𝒢.S (n + 1)).Conn W ∧ Z = X.gs W := by
    have e : gset 𝒢.S (n + 1) (scaleCubesIn 𝒢.S hj Z) = Z := gset_cubesIn hj hZ.isCubeUnion
    refine ⟨_, (gset_subset_iff hj).1 ?_, conn_cubesIn hj hZ hZn, e.symm⟩
    rw [e, X.gset_ΛF]
    exact hZΛ
  let m : StepMap X X' 𝒱 W :=
    { sub := hW
      τ := τ
      sub' := fun x hx => hZΛ' (hon.subset ⟨x, hx, rfl⟩)
      Br_eq := hQ'
      g_eq := hg
      cut := fun μ y y' _ _ _ _ => hχ _ _
      pots := potsCorr_of_terms X 𝒱 hW τ hg hβ hQ' hT }
  -- the image is `Z'`
  have himg : X'.gs (m.im W) = Z' := by
    have hU := isCubeUnion_gset (S := 𝒢'.S) hj' (m.im W)
    have hmn : 𝒢'.S.mM + (n + 1) ≤ 𝒢'.S.mT + 𝒢'.S.k := by have := 𝒢'.S.mM_le; omega
    have h1 : RetainedSmallField.fineSet 𝒢'.S (X'.gs (m.im W)) = RetainedSmallField.fineSet 𝒢'.S Z' := m.D.image_gfine.symm.trans hon
    exact (cubeUnion_sub hmn hU hZ'.isCubeUnion h1.subset).antisymm (cubeUnion_sub hmn hZ'.isCubeUnion hU h1.ge)
  have key : ∀ Z₁ : Set 𝒢'.Tr, Z₁ = X'.gs (m.im W) → ∀ q₁ : PairOn (N := N) 𝒢'.S Z₁, PairCorr 𝒢 𝒢' τ q q₁ →
      q₁ ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z₁ a₀ a₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) q z = X'.stepSum 𝒱 Br hBr Z₁ q₁ ∧
      ∀ z z', X'.newE 𝒱 Br hBr Z₁ q₁ z' = X.newE 𝒱 Br hBr (X.gs W) q z := by
    rintro _ rfl q₁ hq₁
    exact H X X' 𝒱 hc hγ hϱ hM m hWc hBr hBrQ hR q hq q₁ hq₁ (Or.inl hσ) (Or.inl hσ)
  exact key Z' himg.symm q' hqq

/-- **The conclusions of `thm:small-field-step` at the block size `M = L^{m_M}`**, as `small_field_step` states them
after `∀ m_M ≥ m₀`, for the numbers chosen before the block size: for the radii `ᾱ₁ = ½ min {γ^f(M), a₆, b}`,
`ᾱ₀ = ᾱ₁ / (5 max {1, C₁₈} M B_r)`, the bound `E₀` and `c_loc = c_s min {ᾱ₀, γ, c_Γ} / M²` there are numbers `C₁₀` and
`ε^f_0` such that for every `ε^f ≤ ε^f_0` and all `k`, `n` there are numbers `𝔫` of a step and potentials `𝒱` with which
every setting is a step (`FluctStep`) for the thresholds of the theorem, and the conclusions of the theorem hold on the
torus (`StepTheorem`). The number `b` is the quotient `b / C₁₈` of the core. -/
def SmallFieldStepAt {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (ρ : RefNumbers) (ν : SettingNumbers) (F : ActNums) (rM cA CA a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs : ℝ) (q : ℕ)
    (κ γ Br : ℝ) (mM : ℕ) : Prop :=
  ∀ α₀ α₁ E₀ cloc : ℝ,
    α₁ = stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b →
    α₀ = stepα₀ α₁ C₁₈ ((R₀.L : ℝ) ^ mM) Br → E₀ = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ →
    cloc = cs * min α₀ (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
  ∃ C₁₀ εf₀ : ℝ, 0 < C₁₀ ∧ 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → ∀ k n : ℕ,
  ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀), 𝔫.γ = γ ∧ 𝔫.εf = εf ∧
    𝔫.F = F ∧ 𝔫.rM = rM ∧ 𝔫.cA = cA ∧ 𝔫.C₁₀ = C₁₀ ∧ 𝔫.q = q ∧
    (∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞), X.SpaceRadii Br α₀ α₁ ∧ ∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = E₀) ∧
    (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
      IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) 𝔫.εf,
      c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
      Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ εf →
      ∃ X : FluctStep 𝔫 𝒢 𝒞, X.cut = cut) ∧
    ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
      (X : FluctStep 𝔫 𝒢 𝒞), 𝒢.IsTorus → 𝒢.Q.Br = Br → 𝒢.D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) →
      StepTheorem X 𝒱

/-- **`thm:small-field-step` with the three conditions on the block size** (BALABAN_CORE.tex, the proof of the theorem,
"The numbers": the number `M''(κ, B_r)`): `small_field_step` for settings of `thm:fluctuation-integral` with a threshold
function `Θ` of the block size with a property `Φ` (`FluctStepsExist`), in which the threshold `m₀` of the block size is
replaced by its conditions: (a) `Θ κ γ ≤ M` (the condition `M ≥ M'(κ)`); (b) `M ≥ M_*(2¹⁰ κ)` and
`C₂₀ e^{-δ₆ M / 2} ≤ ᾱ₀` (`step_numbers`); and `m_M ≥ m₃` (`m₃ = m_c + R_c`, a condition of the Lean proof), for numbers
`C₂₀`, `δ₆`, `m₃` chosen with the other numbers before `R_W`. The bound `γ₀` of the numbers `γ` is at most `1`. -/
theorem small_field_step_of_fluctStepsExist (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (βd : ℝ) (hβb : βd ≤ P₀.βb) (cJ : ℝ) (hcJ : 0 < cJ)
    {Φ : (ℝ → ℝ → ℝ) → Prop} (hFS : ∀ c : ℝ, 0 < c → FluctStepsExist G hG R₀ P₀ ρ βd c Φ) :
    ∃ (F : ActNums) (rM cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF C₂₀ δ₆ : ℝ) (RW₀ m₃ : ℕ),
      0 < rM ∧ 0 < F.cGam' ∧ F.cGam ≤ cJ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εBF ∧
      0 < C₂₀ ∧ 0 < δ₆ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
    ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ (q : ℕ) (Θ : ℝ → ℝ → ℝ), Φ Θ ∧
    ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ Br : ℝ, 1 ≤ Br → ∀ mM : ℕ, Θ κ γ ≤ (R₀.L : ℝ) ^ mM → (ν.block.Mstar (2 ^ 10 * κ) : ℝ) ≤ (R₀.L : ℝ) ^ mM →
      C₂₀ * Real.exp (-(δ₆ / 2) * (R₀.L : ℝ) ^ mM) ≤ stepα₀ (stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ
        (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b) C₁₈ ((R₀.L : ℝ) ^ mM) Br → m₃ ≤ mM →
      SmallFieldStepAt hG R₀ P₀ ρ ν F rM cA CA a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs q κ γ Br mM := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have h28 : 28 ≤ R₀.L := by omega
  have hL2 : 1 < R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast hL2
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans hL1
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨rl, hrl⟩ := GaugeGroup.exists_isLogRadius G
  have hrl0 : 0 < Real.log (1 + rl) / 3 := div_pos (Real.log_pos (by linarith only [hrl.pos])) (by norm_num)
  -- the parts of the theorem, with their conditions on `c_Γ` and `γ`
  obtain ⟨c₁, hc₁, g₁, hg₁, H₁⟩ := new_terms hG hGc hconn hN R₀ h28 P₀ hP₀
  obtain ⟨c₂, hc₂, g₂, hg₂, H₂⟩ := step_region hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₃, hc₃, g₃, hg₃, H₃⟩ := torus_identity hG hGc hconn hN R₀ h28 P₀ hP₀
  obtain ⟨c₄, g₄, hc₄, hg₄, H₄⟩ := new_sum_covariant G hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₅, hc₅, g₅, hg₅, H₅⟩ := new_grid_covariant hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₈, hc₈, g₈, hg₈, H₈⟩ := new_perm_covariant hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₆, hc₆, g₆, hg₆, H₆⟩ := newE_withD hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₇, hc₇, g₇, hg₇, H₇⟩ := new_terms_rate hG hGc hconn hN R₀ h28 P₀
  obtain ⟨a₆β, ha₆β, Hβ⟩ := beta_real G hG hGc hconn hsimple R₀ P₀ hP₀
  obtain ⟨c', hc', j₀, j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ cJ ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ ∧ c ≤ c₄ ∧ c ≤ c₅ ∧
      c ≤ c₆ ∧ c ≤ c₇ ∧ c ≤ c₈ := by
    refine ⟨min cJ (min c₁ (min c₂ (min c₃ (min c₄ (min c₅ (min c₆ (min c₇ c₈))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨gJ, hgJ, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₉, i₈⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ g₁ ∧ c ≤ g₂ ∧ c ≤ g₃ ∧ c ≤ g₄ ∧ c ≤ g₅ ∧ c ≤ g₆ ∧ c ≤ g₇ ∧ c ≤ g₈ ∧
      c ≤ Real.log (1 + rl) / 3 := by
    refine ⟨min g₁ (min g₂ (min g₃ (min g₄ (min g₅ (min g₆ (min g₇ (min g₈ (Real.log (1 + rl) / 3)))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨F, mF, cA, CA, Cr, rM, a₆', C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, RW₀, hact, hFc, hFJ, ha₆', hC₂₀, hδ₆, hC₁₈, hbnp,
    hB₃, haV1, hεBF, hData, hrM, hrMG, H⟩ := hFS c' hc'
  obtain ⟨mc, Rc, a₆c, c₀, ac, ha₆c, hc₀, hac, H₄⟩ := H₄ hB₃ hData hrM hrMG
  have hB₃0 : 0 < B₃ := zero_lt_one.trans_le hB₃
  have ha₆ : 0 < min a₆' (min a₆c a₆β) := lt_min ha₆' (lt_min ha₆c ha₆β)
  have hb : 0 < bnp / C₁₈ := div_pos hbnp hC₁₈
  have hCA : 0 ≤ CA := (by norm_num : (0 : ℝ) ≤ 2).trans hact.2.2.1
  refine ⟨F, rM, cA, CA, min a₆' (min a₆c a₆β), bnp / C₁₈, C₁₈, aV0, aV1, B₃, εBF, C₂₀, δ₆, RW₀, mc + Rc, hrM, hFc,
    hFJ.trans j₀, hact.1, hCA, ha₆, hb, hC₁₈, haV1, hB₃, hεBF, hC₂₀, hδ₆, hData, fun RW hRW => ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, hγ₀1, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, min γ₀ gJ, hδ₁, hcrl, hcΓ, hcs, lt_min hγ₀ hgJ, (min_le_left _ _).trans hγ₀1,
    fun ν n1 n2 n3 n4 hδM hϱ => ?_⟩
  obtain ⟨q, Θ, hΘ, H⟩ := H ν n1 n2 n3 n4 hδM hϱ
  refine ⟨q, Θ, hΘ, fun κ hκ γ hγ hγ0 hγl Br hBr mM hΘM hMs hm₁ hmM₃ α₀ α₁ E₀ cloc e₁ e₀ eE ecl => ?_⟩
  have H := H κ hκ γ hγ (hγ0.trans (min_le_left _ _)) hγl
  have hγJ : γ ≤ gJ := hγ0.trans (min_le_right _ _)
  have hm1 : 0 < min γ cΓ := lt_min hγ hcΓ
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1.le
  have hM0 : (0 : ℝ) < (R₀.L : ℝ) ^ mM := zero_lt_one.trans_le hM1
  have hBr0 : 0 < Br := zero_lt_one.trans_le hBr
  have hM2 : max (Θ κ γ) (ν.block.Mstar (2 ^ 10 * κ)) ≤ (R₀.L : ℝ) ^ mM := max_le hΘM hMs
  -- the radii
  have hgF : 0 < gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)) := by
    unfold gamF
    have h1 : 0 < min ((R₀.L : ℝ) * F.cGam') γ := lt_min (mul_pos hL0 hFc) hγ
    positivity
  have hα₁ : 0 < α₁ := by rw [e₁]; exact mul_pos (by norm_num) (lt_min hgF (lt_min ha₆ hb))
  have hα₁6 : 2 * α₁ ≤ min (min a₆' (min a₆c a₆β)) (bnp / C₁₈) := by
    have h := min_le_right (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)))
      (min (min a₆' (min a₆c a₆β)) (bnp / C₁₈))
    have h' : 2 * α₁ = min (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)))
      (min (min a₆' (min a₆c a₆β)) (bnp / C₁₈)) := by rw [e₁, stepα₁]; ring
    linarith only [h, h']
  have hD1 : 1 ≤ 5 * max 1 C₁₈ * (R₀.L : ℝ) ^ mM * Br := by
    have h1 : 1 ≤ 5 * max 1 C₁₈ := by linarith only [le_max_left (1 : ℝ) C₁₈]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hM1) hBr
  have hα₀ : 0 < α₀ := by rw [e₀]; exact div_pos hα₁ (zero_lt_one.trans_le hD1)
  have hα₀₁ : α₀ ≤ α₁ := by rw [e₀]; exact div_le_self hα₁.le hD1
  have hα₁a : α₁ ≤ min a₆' (min a₆c a₆β) := by
    linarith only [hα₁6, min_le_left (min a₆' (min a₆c a₆β)) (bnp / C₁₈), hα₁]
  have hα₁b : C₁₈ * α₁ ≤ bnp := by
    have h : α₁ ≤ bnp / C₁₈ := by linarith only [hα₁6, min_le_right (min a₆' (min a₆c a₆β)) (bnp / C₁₈), hα₁]
    exact (le_div_iff₀' hC₁₈).1 h
  have hα₁c : α₁ ≤ a₆c := hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁β : α₁ ≤ a₆β := hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmin : min α₀ α₁ = α₀ := min_eq_left hα₀₁
  have hE₀ : 1 ≤ E₀ := by rw [eE]; exact le_max_left _ _
  -- the steps
  obtain ⟨C₁₀, hC₁₀, H⟩ := H α₀ hα₀ (hα₀₁.trans (hα₁a.trans (min_le_left _ _)))
  have hMloc : ν.block.Mloc C₂₀ δ₆ κ α₀ ≤ R₀.L ^ mM := by
    have h := hm₁
    rw [← e₁, ← e₀] at h
    have h2 : ν.block.LocCondition C₂₀ δ₆ κ α₀ ((ν.block.L : ℝ) ^ mM) := by
      rw [n2]; exact ⟨(le_max_right _ _).trans hM2, h⟩
    rw [← n2]
    exact ν.block.Mloc_le h2
  obtain ⟨hmesh, H⟩ := H mM ((le_max_left _ _).trans hM2) hMloc
  obtain ⟨εf₁, hεf₁, H⟩ := H cloc ecl
  have hcl0 : 0 < cloc := by
    have h1 : 0 < min α₀ (min γ cΓ) := lt_min hα₀ hm1
    rw [ecl]; positivity
  -- the size of the data
  have hP1 := P₀.one_le_C_d
  have hP2 := P₀.C_d'_pos
  have hP3 := P₀.aV1'_pos
  have hr1 : 0 < c₀ * (P₀.C_d * (P₀.aV1' / P₀.C_d')) := by positivity
  obtain ⟨r, hr, r1, r2, r3⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ c₀ * min α₀ α₁ ∧ r ≤ ac ∧ r ≤ c₀ * (P₀.C_d * (P₀.aV1' / P₀.C_d')) :=
    ⟨min (c₀ * α₀) (min ac (c₀ * (P₀.C_d * (P₀.aV1' / P₀.C_d')))), by positivity, by rw [hmin]; exact min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨εc, hεc, H₄⟩ := H₄ r hr
  refine ⟨C₁₀, min εf₁ εc, hC₁₀, lt_min hεf₁ hεc, fun εf hεf hεf' k n => ?_⟩
  obtain ⟨𝔫, ⟨q1, -, q3, q4, -, q6, q7, q8, q9, q10, q11, q12⟩, ⟨𝒱⟩, hEx⟩ :=
    H εf hεf (hεf'.trans (min_le_left _ _)) α₀ α₁ E₀ hα₀ hα₁ hmin hα₁b hE₀ k n
  -- the conditions of the parts
  have hcF : 𝔫.F.cGam ≤ c' := by rw [q1]; exact hFJ
  have hγF : 𝔫.γ ≤ gJ := by rw [q7]; exact hγJ
  have hrad : ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞), X.SpaceRadii Br α₀ α₁ := fun X =>
    spaceRadii X (by omega) hBr hα₁ (by rw [q4, q1, q7, q12]; exact e₁) (by rw [q10]; exact e₀)
  have hhalf : α₀ / 2 ≤ α₀ := by linarith only [hα₀]
  have hEnew : ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞) {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = E₀ := fun X _ hB => by rw [X.E₀new_eq hB, q1, eE]
  refine ⟨𝔫, 𝒱, q7, q8, q1, q6, q3, q9, q11, fun X => ⟨hrad X, fun hB => hEnew X hB⟩, hEx, ?_⟩
  intro 𝒢 𝒞 X hT hQB hε₁ ⟨χ₀, hχ₀⟩
  subst hQB
  have hΛ : ∀ Z : Set 𝒢.Tr, Z ⊆ 𝒢.Λ := fun Z => by rw [hT.Λ]; exact subset_univ _
  have hNum : CovNumbers P₀ ν B₃ mM mc Rc a₆c c₀ ac α₀ α₁ r 𝒢.D.ε₁ :=
    { layer := hϱ
      mesh := hmesh
      βd := by rw [n1]; exact hβb
      hm := (Nat.le_add_right _ _).trans hmM₃
      hR := (Nat.lt_pow_self hL2).le.trans (Nat.pow_le_pow_right R₀.Lpos (by omega))
      α₀_pos := hα₀
      α₁_pos := hα₁
      α₀_le := hα₀₁.trans hα₁c
      α₁_le := hα₁c
      r_nonneg := hr.le
      r_le := r1
      r_le_a := r2
      r_le_eps := r3
      ε₁_le := by rw [hε₁, mul_zero]; exact hac.le }
  -- the steps with other data
  have hEx' : ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF) (h : B₃ * D.ε₁ ≤ cloc),
      ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞.withD D h), X'.cut = X.cut := fun D h => by
    have t₁ := X.thr₁
    have t₂ := X.thr₂
    rw [𝒢.L_eq, 𝒢.mM_eq, q3, q8, q9, q11] at t₁ t₂
    exact hEx (𝒢.withD D h) (𝒞.withD D h) X.inner X.bs_eq X.cut t₁ t₂
  have hterm := fun (Z : Set 𝒢.Tr) (hZ : IsLocDomain 𝒢.S (n + 1) Z) =>
    H₁ X 𝒱 (hcF.trans j₁) (hγF.trans i₁) hϱ hmesh 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ (hΛ Z)
  obtain ⟨hcov, hreal⟩ := H₄ X 𝒱 q6 (hcF.trans j₄) (hγF.trans i₄) (q8.trans_le (hεf'.trans (min_le_right _ _))) hcl0 hT hNum hEx'
    hχ₀ 𝒢.Q.one_le_Br le_rfl (hrad X) hhalf (hα₀₁.trans hα₁c) hα₁c 𝒢.step.lt_k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb'⟩ := id 𝒢.numbers.P_eq
  exact
    { terms :=
        { holo := fun Z hZ z hz => (hterm Z hZ z hz).1
          gauge_inv := fun Z hZ z hz => (hterm Z hZ z hz).2.1
          bound := fun Z hZ z hz w hw => ((hterm Z hZ z hz).2.2.1 w hw).trans_eq (by rw [hEnew X])
          sum_covariant := fun _ => by
            obtain ⟨ε, hε, h⟩ := hcov
            exact ⟨ε, hε, fun s B hB hBn U hU _ _ => h s B hB hBn U hU⟩
          grid_covariant := fun t ht Z hZ hs z hz w hw _ =>
            (H₅ X 𝒱 (hcF.trans j₅) (hγF.trans i₅) hϱ hmesh hT.Λ (fun b b' => (hχ₀ b).trans (hχ₀ b').symm) (hrad X) 𝒢.Q.one_le_Br
              le_rfl (hrad X) t ht Z hZ ⟨z, hz.2⟩ hs w hw).2 _ _
          perm_covariant := fun P hP Z hZ z hz w hw h₁ h₂ _ =>
            (H₈ X 𝒱 (hcF.trans j₈) (hγF.trans i₉) hϱ hmesh hT.Λ (fun b b' => (hχ₀ b).trans (hχ₀ b').symm) (hrad X) 𝒢.Q.one_le_Br
              le_rfl (hrad X) P hP Z hZ ⟨z, hz.2⟩ w hw ⟨h₁, h₂⟩).2 _ _
          interior_local := fun Z hZ z hz => (hterm Z hZ z hz).2.2.2 }
      region := fun X' hB hg hβ hχ Z hZ hZn τ hσ Z' hZ' hZΛ' hon hTC w hw w' hww =>
        H₂ X X' 𝒱 (hcF.trans j₂) (hγF.trans i₂) hϱ hmesh hB hg hβ hχ 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ hZn (hΛ Z) τ hσ Z' hZ' hZΛ'
          hon hTC w hw w' hww
      identity := fun D' h' X' hX' => by
        have hχ' : ∀ b, X'.cut.χ b = χ₀ := fun b => by rw [hX']; exact hχ₀ b
        obtain ⟨hq, h⟩ := H₃ X' 𝒱 (hcF.trans j₃) (hγF.trans i₃) hϱ hmesh hT.Λ 𝒢.Q.one_le_Br le_rfl (hrad X') hhalf
        refine ⟨hq, fun σ₀ hσ => (congrArg Complex.exp ?_).trans (h σ₀ hσ)⟩
        refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
        have hrep := (𝒱.clauses (𝒢.withD D' h')).2.2.2.2.2 (n + 1) (by omega) le_rfl Z hZ.1 ((hΛ Z).trans X.inner.sub) 𝒢.Q.Br
          𝒢.Q.one_le_Br α₀ α₁ hhalf hα₁
        exact (H₆ X 𝒱 X' (hcF.trans j₆) (hγF.trans i₆) hϱ hmesh hχ₀ hχ' 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ.1 ⟨z, hZ.2⟩ (hΛ Z) _
          ⟨_, _, hrep⟩ z).symm
      real := fun hR => by
        have hR' := hreal hR
        refine ⟨hR', fun c P hP hs => ?_⟩
        exact (Hβ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ)
          (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hmesh) (by rw [hβb', 𝒢.numbers.βd_eq, n1]; exact hβb) (Nat.succ_pos n)
          𝒢.step.lt_k c hα₀ hα₁ (hα₀₁.trans hα₁β) hα₁β _ (fun Z hZ z hz => (hterm Z hZ z hz).1)
          (fun Z hZ z hz => (hterm Z hZ z hz).2.1) hR' P hP hs).2
      cont := fun 𝒞h Xh hcont hcut hχ Z hZ w hw hw₁ hw₂ z =>
        FluctStep.newE_continuous Xh 𝒱 hcont hcut hχ 𝒢.Q.one_le_Br le_rfl (fun h => hrad (Xh h)) hrl (hγF.trans i₈) hZ (hΛ Z) hw hw₁
          hw₂ z
      rate := fun hS hε Z hZ z hz w hw =>
        (H₇ X 𝒱 (hcF.trans j₇) (hγF.trans i₇) hS hE₀ hε 𝒢.Q.one_le_Br (hrad X) Z hZ (hΛ Z) z hz w hw).trans_eq (by rw [hEnew X]) }

/-- **`thm:small-field-step`, the regular terms of a step** (see the module documentation). The numbers `ρ` of the
reference coefficients (`IsRefCoefficient`) are any numbers for which `prop:polarisation` holds; they exist by
`Cover.polarisation_covering`. The number `c_J` bounds `c_Γ`, so that further statements on the same step which hold for
small `c_Γ` can be used. The other numbers are chosen in the order of the core: those which depend on `L`, `G`, and
`β_d` (and on `ρ` and `c_J`); the numbers `R_W`, `M_w`, and `ν` of the walks; `κ ≥ 2^{15}` and `γ`; `B_r`; the power
`M = L^{m_M}` of `L`, which is large; the numbers `ᾱ₁`, `ᾱ₀`, `E₀`, `c_loc`; and `ε^f`. The functions `𝒱` are the
potentials of `prop:localised-action`. The numbers `𝔫` of a step are the ones chosen (its radius
`r_M` depends on `L` and `G` only, like `c_A`), its radii `ᾱ₀`, `ᾱ₁` satisfy
`eq:fluctuation-space-radii` (`SpaceRadii`), and the bound of its family is `E₀`. Every setting with a region in the
interior of `𝒪`, with any cut-offs, and with the two conditions on `ε^f` is a step (`FluctStep`), and for a step on the
torus with data with `ε₁ = 0` and cut-offs `χ₀(g‖A(b)‖)` the conclusions of the theorem hold (`StepTheorem`). -/
theorem small_field_step (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (cJ : ℝ) (hcJ : 0 < cJ) :
    ∃ (F : ActNums) (rM cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ),
      0 < rM ∧ 0 < F.cGam' ∧ F.cGam ≤ cJ ∧ 0 < cA ∧ 0 ≤ CA ∧ 0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εBF ∧
      StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
    ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ q : ℕ, ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ Br : ℝ, 1 ≤ Br → ∃ m₀ : ℕ, ∀ mM : ℕ, m₀ ≤ mM →
    ∀ α₀ α₁ E₀ cloc : ℝ,
      α₁ = stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b →
      α₀ = stepα₀ α₁ C₁₈ ((R₀.L : ℝ) ^ mM) Br → E₀ = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ →
      cloc = cs * min α₀ (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    ∃ C₁₀ εf₀ : ℝ, 0 < C₁₀ ∧ 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ → ∀ k n : ℕ,
    ∃ (𝔫 : FluctNums) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀), 𝔫.γ = γ ∧ 𝔫.εf = εf ∧
      𝔫.F = F ∧ 𝔫.rM = rM ∧ 𝔫.cA = cA ∧ 𝔫.C₁₀ = C₁₀ ∧ 𝔫.q = q ∧
      (∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
        (X : FluctStep 𝔫 𝒢 𝒞), X.SpaceRadii Br α₀ α₁ ∧ ∀ {B : ℝ} (hB : 1 ≤ B), X.E₀new B hB = E₀) ∧
      (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) 𝔫.εf,
        c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
        Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ εf →
        ∃ X : FluctStep 𝔫 𝒢 𝒞, X.cut = cut) ∧
      ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (X : FluctStep 𝔫 𝒢 𝒞), 𝒢.IsTorus → 𝒢.Q.Br = Br → 𝒢.D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) →
        StepTheorem X 𝒱 := by
  obtain ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, C₂₀, δ₆, RW₀, m₃, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁,
    hC₂₀, hδ₆, h₁₂, H⟩ := small_field_step_of_fluctStepsExist G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG ρ βd hβb cJ
    hcJ fun c hc => fluctStepsExist G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG ρ hρ₆ hρC hρδ hρt hρs
      hPol βd hβ0 hβb c hc
  refine ⟨F, rM, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂,
    fun RW hRW => ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, d₁, d₂, d₃, d₄, d₅, -, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, γ₀, d₁, d₂, d₃, d₄, d₅, fun ν n₁ n₂ n₃ n₄ hδM hϱ => ?_⟩
  obtain ⟨q, Θ, -, H⟩ := H ν n₁ n₂ n₃ n₄ hδM hϱ
  refine ⟨q, fun κ hκ γ hγ hγ₀ hγl Br hBr => ?_⟩
  -- the block size: the three conditions hold for every large `m_M`
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast (show 1 < R₀.L by omega)
  obtain ⟨m₁, hm₁⟩ := step_numbers (L := R₀.L) (by omega) (C₁₈ := C₁₈) h₅ h₂ hγ (mul_pos d₄ (lt_min hγ d₃)) h₆ h₇ hBr
    hC₂₀ hδ₆
  obtain ⟨m₂, hm₂⟩ := pow_unbounded_of_one_lt (max (Θ κ γ) (ν.block.Mstar (2 ^ 10 * κ))) hL1
  refine ⟨max (max m₁ m₂) m₃, fun mM hmM => ?_⟩
  have hM : max (Θ κ γ) (ν.block.Mstar (2 ^ 10 * κ)) ≤ (R₀.L : ℝ) ^ mM :=
    hm₂.le.trans (pow_le_pow_right₀ hL1.le ((le_max_right _ _).trans ((le_max_left _ _).trans hmM)))
  exact H κ hκ γ hγ hγ₀ hγl Br hBr mM ((le_max_left _ _).trans hM) ((le_max_right _ _).trans hM)
    (hm₁ mM ((le_max_left _ _).trans ((le_max_left _ _).trans hmM))) ((le_max_right _ _).trans hmM)

end WalkFamilies
end CoreLean

end

end
