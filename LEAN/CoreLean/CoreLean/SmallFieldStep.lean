module

public import CoreLean.StepBeta
public import CoreLean.StepNumbers
public import CoreLean.StepSymCov
public import CoreLean.StepGain
public import CoreLean.StepGainRegion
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
* (vi) the higher rate, `eq:step-family-rate`.

Three forms: `small_field_step_linear` with a lower bound of `M` which is at most `C(1 + κ + log B_r + log γ⁻¹)`, `small_field_step` for all large `M`, and
`small_field_step_gammaKappa` at `γ = γ_κ` with the bound `C(1 + κ + log B_r)` of the core. -/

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
  terms : StepTerms 𝒢.Q (n + 1) α₀ α₁ (X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br) κ (X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br)
  /-- (ii): a second setting with the same numbers, a grid map `τ` of `Z` onto `Z' ⊂ Λ'`, and corresponding old terms. The last
  statement is the one on a second torus setting, whose family is `X'.newE`. -/
  region : ∀ {𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}
    (X' : FluctStep 𝔫 𝒢' 𝒞'), (∀ j, (𝒞'.T j).IsFull) → 𝒢'.Q.Br = 𝒢.Q.Br → 𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) →
    (∀ b b', X'.cut.χ b' = X.cut.χ b) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)), τ.σ = 1 → ∀ (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
    Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z → ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁,
    ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' →
      q' ∈ pairSpace₂ (𝒢'.Q.withBr 𝒢.Q.Br 𝒢.Q.one_le_Br) (n + 1) Z' α₀ α₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z =
        X'.stepSum 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' ∧
      ∀ z z', X'.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' z' = X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z
  /-- (iii): the torus setting with other data, `U_{n+1} = D'.U` -/
  identity : ∀ (D' : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h' : B₃ * D'.ε₁ ≤ cloc)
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
    (∀ h j, ((𝒞h h).T j).IsFull) → Couplings.Cont 𝒢 𝒞h → (∀ h, (Xh h).cut = X.cut) →
    (∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (X.cut.χ b) t) →
    ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁, (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      ∀ z, Continuous fun h => (Xh h).newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z
  /-- (vi) -/
  rate : X.Sharp → 2 ^ 11 * X.epsS ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
    ∀ z ∈ 𝒢.S.TL (n + 1) ∩ Z, ∀ q ∈ pairSpace₂ 𝒢.Q (n + 1) Z α₀ α₁, ‖X.newE 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z‖ ≤
      Real.exp (9 / 4 * κ) * X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br * Real.exp (-(23 / 20 * κ * linearSize 𝒢.S (n + 1) Z))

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
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U →
      ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' → ArgsCarried 𝒞' τ Z' q U →
        q' ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z' a₀ a₁ ∧
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), X.newE 𝒱 Br hBr Z q z = X'.stepSum 𝒱 Br hBr Z' q' ∧
        ∀ z z', X'.newE 𝒱 Br hBr Z' q' z' = X.newE 𝒱 Br hBr Z q z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := new_terms_region hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' 𝒱 hc hγ hϱ hM hQ' hg hβ hχ Br hBr hBrQ a₀ a₁ hR Z hZ hZn hZΛ
    τ hσ Z' hZ' hZΛ' hon hT q U A' hrep ha q' hqq hca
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
  have key : ∀ Z₁ : Set 𝒢'.Tr, Z₁ = X'.gs (m.im W) → ∀ q₁ : PairOn (N := N) 𝒢'.S Z₁, PairCorr 𝒢 𝒢' τ q q₁ → ArgsCarried 𝒞' τ Z₁ q U →
      q₁ ∈ pairSpace₂ (𝒢'.Q.withBr Br hBr) (n + 1) Z₁ a₀ a₁ ∧
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) q z = X'.stepSum 𝒱 Br hBr Z₁ q₁ ∧
      ∀ z z', X'.newE 𝒱 Br hBr Z₁ q₁ z' = X.newE 𝒱 Br hBr (X.gs W) q z := by
    rintro _ rfl q₁ hq₁ hca₁
    exact H X X' 𝒱 hc hγ hϱ hM m hWc hBr hBrQ hR q U A' hrep ha q₁ hq₁ hca₁ (Or.inl hσ) (Or.inl hσ)
  exact key Z' himg.symm q' hqq hca

/-- **The conclusion of `thm:small-field-step` for every block size `M = L^{m_M}` with `m_M ≥ m₀`**, at given `κ`, `γ`, and `B_r`. -/
def SmallFieldFrom {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (F : ActNums) (mF : ℕ) (cA CA rM : ℝ) (ρ : RefNumbers)
    (a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs : ℝ) (ν : SettingNumbers) (q : ℕ) (κ γ Br : ℝ) (m₀ : ℕ) : Prop :=
    ∀ mM : ℕ, m₀ ≤ mM →
    ∀ α₀ α₁ E₀ cloc : ℝ,
      α₁ = stepα₁ (gamF CA R₀.L ((R₀.L : ℝ) ^ mM) F.cGam' γ (cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ))) a₆ b →
      α₀ = stepα₀ α₁ C₁₈ ((R₀.L : ℝ) ^ mM) Br → stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ ≤ E₀ →
      cloc = cs * min α₀ (min γ cΓ) / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ) →
    ∃ (𝔫 : FluctNums) (εf₀ : ℝ), 0 < εf₀ ∧ (𝔫.F = F ∧ 𝔫.mw = mF ∧ 𝔫.cA = cA ∧ 𝔫.CA = CA ∧ 𝔫.rM = rM ∧ 𝔫.γ = γ ∧ 𝔫.C₁₈ = C₁₈ ∧ 𝔫.q = q ∧
        𝔫.csp = cs * min γ cΓ / ((R₀.L : ℝ) ^ mM) ^ (2 : ℕ)) ∧ 0 < 𝔫.C₁₀ ∧ 0 < 𝔫.cly ∧ 0 < 𝔫.F.cGam' ∧ StepOpsExist hG R₀ 𝔫 mM cloc ∧
      ActConst 𝔫.F N (Module.finrank ℝ (HS hG)) 𝔫.cA 𝔫.CA 𝔫.Cr ∧ ∀ k n : ℕ,
    ∃ (𝒱₀ : LAFamily 𝔫 εf₀ hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (_ : LAFamily 𝔫 εf₀ hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1),
    ∀ (εf : ℝ) (h0 : 0 < εf) (h1 : εf ≤ εf₀),
      (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
        BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) εf,
        c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
        Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ q) ≤ εf →
        ∃ X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞, X.cut = cut) ∧
      ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
        (X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞), (∀ j, (𝒞.T j).IsFull) → 𝒢.IsTorus → 𝒢.Q.Br = Br → 𝒢.D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) →
        X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ ∧ StepTheorem X (𝒱₀.pots h0 h1) ∧ GainRegion X (𝒱₀.pots h0 h1) ∧ GainCont 𝒢 (𝒱₀.pots h0 h1) ∧
          (𝒢.D.U = (fun _ _ => 1) → (∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (X.cut.χ b) t) → GainTheorem X (𝒱₀.pots h0 h1) ∧ SelfReps 𝒢 α₀ α₁)

/-- **`thm:small-field-step`, the regular terms of a step** (see the module documentation). The reference numbers `ρ` may be chosen whenever they satisfy
`Cover.PolarisationProperty` and the stated bounds. The other numbers are chosen in the order of the core: those which depend on `L`, `G`, `ρ`, and `β_d`; the numbers `R_W`, `M_w`, and `ν` of the walks; `κ ≥ 2^{15}` and `γ`; `B_r`;
the power `M = L^{m_M}` of `L`, which is large; the numbers `ᾱ₁`, `ᾱ₀`, `E₀`, `c_loc`; and `ε^f`. The functions `𝒱₀` are the
potentials of `prop:localised-action`, one system for all the thresholds up to a fixed number; those with the constant `1` serve the second family of
`thm:step-density`. The numbers `𝔫` do not depend on the scale of the step. Every setting with a region in the interior of `𝒪`, with any cut-offs, and with the two
conditions on `ε^f` is a step (`FluctStep`), and for a step on the torus with data with `ε₁ = 0` and cut-offs `χ₀(g‖A(b)‖)` the
conclusions of the theorem hold (`StepTheorem`). The constant of the new terms is the number `E₀` of the core (`stepE₀`); the old terms may have any larger
constant, which is used for the sum of the two families of `thm:collected-step`; for the background `1` the conclusions on the increment by a second family
hold as well (`GainTheorem`, `SelfReps`), and those on its terms in a region and on its continuity for every background (`GainRegion`, `GainCont`). The number
`r_M` is chosen first; then the bound `c_J` of `c_Γ` (`ActNums.IsGood`), an upper bound `ā` for `a^v_0, a^v_1`, and a lower bound `C` for `B₃` (`OrbitBound`) are given; and the block size `m_F` of the walks
of the activities is chosen after the constants of the minimiser, above any given number. **The block size is at
most linear**: the conclusions hold for every power `M ≥ L^{m₀}` of `L`, where `L^{m₀} ≤ C(1 + κ + log B_r + log γ⁻¹)` with a number `C` which is chosen
before `κ`, `γ`, and `B_r`. -/
theorem small_field_step_linear (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) :
    ∃ rM : ℝ, 0 < rM ∧ (∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) ∧ ∀ cJ' : ℝ, 0 < cJ' → ∀ ā : ℝ, 0 < ā → ∀ C : ℝ,
    ∃ (F : ActNums) (cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ), F.IsGood R₀.L βd cJ' ∧
      0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εBF ∧ OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
      StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF ∧
    ∀ mlow : ℕ, ∃ mF : ℕ, mlow ≤ mF ∧ ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ (q : ℕ) (CM : ℝ), 0 < CM ∧
    ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ Br : ℝ, 1 ≤ Br → ∃ m₀ : ℕ,
      (R₀.L : ℝ) ^ m₀ ≤ CM * (1 + κ + Real.log Br + Real.log γ⁻¹) ∧ SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ γ Br m₀ := by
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
  obtain ⟨a₆r, ha₆r, Hβ⟩ := beta_real G hG hGc hconn hsimple R₀ P₀ hP₀
  obtain ⟨a₆m, ha₆m, c₉, hc₉, g₉, hg₉, H₉⟩ := sums_of_isFull G hG hGc hconn hN R₀ h28 P₀ hP₀
  obtain ⟨c₁₁, g₁₁, hc₁₁, hg₁₁, H₁₀⟩ := gain_theorem G hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₁₂, hc₁₂, g₁₂, hg₁₂, H₁₁⟩ := gain_region hG hGc hconn hN R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨c₁₀, hc₁₀, k₁, k₂⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁₁ ∧ c ≤ c₁₂ := ⟨_, lt_min hc₁₁ hc₁₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨g₁₀, hg₁₀, l₁, l₂⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ g₁₁ ∧ c ≤ g₁₂ := ⟨_, lt_min hg₁₁ hg₁₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨a₆β, ha₆β, hβr, hβm⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ a₆r ∧ a ≤ a₆m := ⟨_, lt_min ha₆r ha₆m, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨cJ, hcJ, j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈, j₉, j₁₀⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₁ ∧ c ≤ c₂ ∧ c ≤ c₃ ∧ c ≤ c₄ ∧ c ≤ c₅ ∧ c ≤ c₆ ∧ c ≤ c₇ ∧ c ≤ c₈ ∧ c ≤ c₉ ∧ c ≤ c₁₀ := by
    refine ⟨min c₁ (min c₂ (min c₃ (min c₄ (min c₅ (min c₆ (min c₇ (min c₈ (min c₉ c₁₀)))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨gJ, hgJ, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₉, i₁₀, i₁₁, i₈⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ g₁ ∧ c ≤ g₂ ∧ c ≤ g₃ ∧ c ≤ g₄ ∧ c ≤ g₅ ∧ c ≤ g₆ ∧ c ≤ g₇ ∧ c ≤ g₈ ∧ c ≤ g₉ ∧ c ≤ g₁₀ ∧
      c ≤ Real.log (1 + rl) / 3 := by
    refine ⟨min g₁ (min g₂ (min g₃ (min g₄ (min g₅ (min g₆ (min g₇ (min g₈ (min g₉ (min g₁₀ (Real.log (1 + rl) / 3)))))))))), by positivity, ?_⟩
    simp only [min_le_iff, le_refl, true_or, or_true, and_self]
  obtain ⟨rM, hrM, hrMG, H⟩ := exists_fluctStep G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG
    ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb
  refine ⟨rM, hrM, hrMG, fun cJ' hcJ' ā hā C => ?_⟩
  obtain ⟨F, cA, CA, Cr, a₆', C₂₀, δ₆, C₁₈, bnp, aV0, aV1, B₃, εBF, RW₀, hact, hFc, hFJ, hFG, ha₆', hC₂₀, hδ₆, hC₁₈, hbnp, hB₃,
    haV1, hεBF, hbd, hData, hFE, H⟩ := H (min cJ' cJ) (lt_min hcJ' hcJ) ā hā C
  obtain ⟨jJ, hFJ⟩ := le_min_iff.1 hFJ
  obtain ⟨mc₁, Rc₁, a₆c₁, c₀₁, ac₁, ha₆c₁, hc₀₁, hac₁, H₄⟩ := H₄ hB₃ hData hrM hrMG
  obtain ⟨mc₂, Rc₂, a₆c₂, c₀₂, ac₂, ha₆c₂, hc₀₂, hac₂, H₁₀⟩ := H₁₀ hB₃ hData hrM hrMG
  -- the common numbers of the two parts on the sums
  obtain ⟨mc, hmc₁, hmc₂⟩ : ∃ m, mc₁ ≤ m ∧ mc₂ ≤ m := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Rc, hRc₁, hRc₂⟩ : ∃ m, Rc₁ ≤ m ∧ Rc₂ ≤ m := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨a₆c, ha₆c, h6₁, h6₂⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ a₆c₁ ∧ a ≤ a₆c₂ := ⟨_, lt_min ha₆c₁ ha₆c₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c₀, hc₀, h0₁, h0₂⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ c₀₁ ∧ a ≤ c₀₂ := ⟨_, lt_min hc₀₁ hc₀₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨ac, hac, ha₁, ha₂⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ ac₁ ∧ a ≤ ac₂ := ⟨_, lt_min hac₁ hac₂, min_le_left _ _, min_le_right _ _⟩
  have hB₃0 : 0 < B₃ := zero_lt_one.trans_le hB₃
  have ha₆ : 0 < min a₆' (min a₆c a₆β) := lt_min ha₆' (lt_min ha₆c ha₆β)
  have hb : 0 < bnp / C₁₈ := div_pos hbnp hC₁₈
  refine ⟨F, cA, CA, min a₆' (min a₆c a₆β), bnp / C₁₈, C₁₈, aV0, aV1, B₃, εBF, RW₀, { hFG with cGam_le_bound := jJ }, ha₆, hb, hC₁₈, haV1, hB₃, hεBF, hbd, hData, hFE, fun mlow => ?_⟩
  obtain ⟨mF, hmF, H⟩ := H mlow
  refine ⟨mF, hmF, fun RW hRW => ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, min (min γ₀ gJ) 1, hδ₁, hcrl, hcΓ, hcs, lt_min (lt_min hγ₀ hgJ) one_pos, fun ν n1 n2 n3 n4 hδM hϱ => ?_⟩
  obtain ⟨q, Cf, hCf, H⟩ := H ν n1 n2 n3 n4 hδM hϱ
  have hCA : 0 ≤ CA := (by norm_num : (0 : ℝ) ≤ 2).trans hact.2.2.1
  -- the three lower bounds of the block size, and one number for them
  obtain ⟨Cn, hCn, Hn⟩ := step_numbers_linear (L := R₀.L) (by omega) hCA hFc hcs hcΓ ha₆ hb hC₂₀ hδ₆ C₁₈
  obtain ⟨Cb, hCb, Hb⟩ := ν.block.exists_Mstar_linear
  obtain ⟨CT, hCT, t₁, t₂, t₃, t₄⟩ : ∃ C : ℝ, 1 ≤ C ∧ Cf ≤ C ∧ Cn ≤ C ∧ 2 ^ 10 * Cb ≤ C ∧ (R₀.L : ℝ) ^ (mc + Rc) ≤ C :=
    ⟨max 1 (max Cf (max Cn (max (2 ^ 10 * Cb) ((R₀.L : ℝ) ^ (mc + Rc))))), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨q, R₀.L * CT, by positivity, fun κ hκ γ hγ hγ' hγl Br hBr => ?_⟩
  have hγ0 : γ ≤ min γ₀ gJ := hγ'.trans (min_le_left _ _)
  replace H := H κ hκ γ hγ (hγ0.trans (min_le_left _ _)) hγl
  have hγJ : γ ≤ gJ := hγ0.trans (min_le_right _ _)
  have hm1 : 0 < min γ cΓ := lt_min hγ hcΓ
  have hκ0 : 0 ≤ κ := le_trans (by unfold kappaL; positivity) hκ
  have hlB : 0 ≤ Real.log Br := Real.log_nonneg hBr
  have hlγ : 0 ≤ Real.log γ⁻¹ := Real.log_nonneg ((one_le_inv₀ hγ).2 (hγ'.trans (min_le_right _ _)))
  -- the block size
  have hCT0 : 0 ≤ CT := zero_le_one.trans hCT
  have hsum : 1 ≤ 1 + κ + Real.log Br + Real.log γ⁻¹ := by linarith only [hκ0, hlB, hlγ]
  obtain ⟨m₀, hm₀, hm₀'⟩ := exists_pow_between hL2 (one_le_mul_of_one_le_of_one_le hCT hsum)
  refine ⟨m₀, by rw [mul_assoc]; exact hm₀', fun mM hmM α₀ α₁ E₀ cloc e₁ e₀ eE ecl => ?_⟩
  have hMT : CT * (1 + κ + Real.log Br + Real.log γ⁻¹) ≤ (R₀.L : ℝ) ^ mM := hm₀.trans (pow_le_pow_right₀ hL1.le hmM)
  have hMf : Cf * (1 + κ) ≤ (R₀.L : ℝ) ^ mM :=
    (mul_le_mul t₁ (by linarith only [hlB, hlγ]) (by linarith only [hκ0]) hCT0).trans hMT
  have hMn : Cn * (1 + (Real.log Br + max 0 (Real.log γ⁻¹))) ≤ (R₀.L : ℝ) ^ mM := by
    rw [max_eq_right hlγ]
    exact (mul_le_mul t₂ (by linarith only [hκ0]) (by linarith only [hlB, hlγ]) hCT0).trans hMT
  have hMb : (ν.block.Mstar (2 ^ 10 * κ) : ℝ) ≤ (R₀.L : ℝ) ^ mM := by
    have h := Hb (2 ^ 10 * κ) (by positivity) mM
    rw [n2] at h
    refine h (le_trans ?_ ((mul_le_mul t₃ (by linarith only [hlB, hlγ] : 1 + κ ≤ _) (by linarith only [hκ0]) hCT0).trans hMT))
    linarith only [hCb]
  have hmM₃ : mc + Rc ≤ mM :=
    (pow_le_pow_iff_right₀ hL1).1 ((t₄.trans (le_mul_of_one_le_right hCT0 hsum)).trans hMT)
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1.le
  have hM0 : (0 : ℝ) < (R₀.L : ℝ) ^ mM := zero_lt_one.trans_le hM1
  have hBr0 : 0 < Br := zero_lt_one.trans_le hBr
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
  have hα₁a : α₁ ≤ min a₆' (min a₆c a₆β) := by linarith only [hα₁6, min_le_left (min a₆' (min a₆c a₆β)) (bnp / C₁₈), hα₁]
  have hα₁b : C₁₈ * α₁ ≤ bnp := by
    have h : α₁ ≤ bnp / C₁₈ := by linarith only [hα₁6, min_le_right (min a₆' (min a₆c a₆β)) (bnp / C₁₈), hα₁]
    exact (le_div_iff₀' hC₁₈).1 h
  have hα₁c : α₁ ≤ a₆c := hα₁a.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₁β : α₁ ≤ a₆β := hα₁a.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmin : min α₀ α₁ = α₀ := min_eq_left hα₀₁
  have hE₀ : 1 ≤ E₀ := (le_max_left _ _).trans eE
  -- the steps
  obtain ⟨C₁₀, hC₁₀, H⟩ := H α₀ hα₀ (hα₀₁.trans (hα₁a.trans (min_le_left _ _)))
  have hMloc : ν.block.Mloc C₂₀ δ₆ κ α₀ ≤ R₀.L ^ mM := by
    have h := Hn γ hγ Br hBr _ hMn
    rw [← e₁, ← e₀] at h
    have h2 : ν.block.LocCondition C₂₀ δ₆ κ α₀ ((ν.block.L : ℝ) ^ mM) := by
      rw [n2]; exact ⟨hMb, h⟩
    rw [← n2]
    exact ν.block.Mloc_le h2
  obtain ⟨hmesh, H⟩ := H mM hMf hMloc
  obtain ⟨εf₁, 𝔫₀, hεf₁, q0, hOps, H⟩ := H cloc ecl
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
  obtain ⟨εc₁, hεc₁, H₄⟩ := H₄ r hr
  obtain ⟨εc₂, hεc₂, H₁₀⟩ := H₁₀ r hr
  obtain ⟨εc, hεc, he₁, he₂⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ εc₁ ∧ a ≤ εc₂ := ⟨_, lt_min hεc₁ hεc₂, min_le_left _ _, min_le_right _ _⟩
  have q0' := q0
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, qy, q9, q10, q11, q12⟩ := q0'
  refine ⟨𝔫₀, min εf₁ εc, lt_min hεf₁ hεc, ⟨q1, q2, q3, q4, q6, q7, q10, q11, q12⟩, q9 ▸ hC₁₀, qy, q1.symm ▸ hFc, hOps, by rw [q1, q3, q4, q5]; exact hact, fun k n => ?_⟩
  obtain ⟨⟨𝒱₁⟩, -⟩ := H α₀ α₁ 1 hα₀ hα₁ hmin hα₁b le_rfl k n
  obtain ⟨⟨𝒱₀⟩, hEx⟩ := H α₀ α₁ E₀ hα₀ hα₁ hmin hα₁b hE₀ k n
  refine ⟨𝒱₀.mono (min_le_left _ _), 𝒱₁.mono (min_le_left _ _), fun εf hεf hεf' => ?_⟩
  have hEx := hEx εf hεf (hεf'.trans (min_le_left _ _))
  have q8 : (𝔫₀.withThreshold εf).εf = εf := rfl
  change 𝔫₀.F = _ at q1
  generalize (𝒱₀.mono (min_le_left εf₁ εc)).pots hεf hεf' = 𝒱
  refine ⟨by rw [q9]; exact hEx, ?_⟩
  -- the same statement with the threshold of the numbers
  replace hEx : ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
      BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) (𝔫₀.withThreshold εf).εf,
      c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q * (𝔫₀.withThreshold εf).εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
      Real.exp (-((𝔫₀.withThreshold εf).εf / 𝒞.g) ^ (2 : ℕ) / c11n cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) C₁₀ q) ≤ (𝔫₀.withThreshold εf).εf →
      ∃ X : FluctStep (𝔫₀.withThreshold εf) 𝒢 𝒞, X.cut = cut := hEx
  replace q1 : (𝔫₀.withThreshold εf).F = F := q1
  replace q4 : (𝔫₀.withThreshold εf).CA = CA := q4
  replace q6 : (𝔫₀.withThreshold εf).rM = rM := q6
  replace q7 : (𝔫₀.withThreshold εf).γ = γ := q7
  replace q10 : (𝔫₀.withThreshold εf).C₁₈ = C₁₈ := q10
  replace q12 : (𝔫₀.withThreshold εf).csp = _ := q12
  replace q3 : (𝔫₀.withThreshold εf).cA = cA := q3
  have q9' : (𝔫₀.withThreshold εf).C₁₀ = C₁₀ := q9
  have q11' : (𝔫₀.withThreshold εf).q = q := q11
  obtain ⟨𝔫, h𝔫⟩ : ∃ x, x = 𝔫₀.withThreshold εf := ⟨_, rfl⟩
  rw [← h𝔫] at q1 q3 q4 q6 q7 q8 q9' q10 q11' q12
  revert 𝒱 hEx
  rw [← h𝔫]
  intro 𝒱 hEx
  -- the conditions of the parts
  have hcF : 𝔫.F.cGam ≤ cJ := by rw [q1]; exact hFJ
  have hγF : 𝔫.γ ≤ gJ := by rw [q7]; exact hγJ
  have hrad : ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞), X.SpaceRadii Br α₀ α₁ := fun X =>
    spaceRadii X (by omega) hBr hα₁ (by rw [q4, q1, q7, q12]; exact e₁) (by rw [q10]; exact e₀)
  have hhalf : α₀ / 2 ≤ α₀ := by linarith only [hα₀]
  have hEnew : ∀ {𝒢 : StepGeometry hG R₀ P₀ ν κ α₀ aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      (X : FluctStep 𝔫 𝒢 𝒞) (hB : 1 ≤ Br), X.E₀new Br hB = stepE₀ F (Module.finrank ℝ (VR hG)) R₀.L mM κ :=
    fun X hB => by rw [X.E₀new_eq hB, q1]
  intro 𝒢 𝒞 X hful hT hQB hε₁ ⟨χ₀, hχ₀⟩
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
  -- the steps with other data, and with other old terms
  have hExC : ∀ 𝒞' : StepCouplings ρ 𝒢 α₀ α₁ E₀, 𝒞'.g = 𝒞.g → ∀ (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (h : B₃ * D.ε₁ ≤ cloc),
      BgArgs 𝒢.OD 𝒞'.T D.U → ∃ X' : FluctStep 𝔫 (𝒢.withD D h) (𝒞'.withD D h), X'.cut = X.cut := fun 𝒞' hg D h hargs => by
    have t₁ := X.thr₁
    have t₂ := X.thr₂
    rw [𝒢.L_eq, 𝒢.mM_eq, q3, q9', q11'] at t₁ t₂
    rw [← hg] at t₂
    exact hEx (𝒢.withD D h) (𝒞'.withD D h) hargs X.inner X.bs_eq X.cut t₁ t₂
  have hEx' := hExC 𝒞 rfl
  have hterm := fun (Z : Set 𝒢.Tr) (hZ : IsLocDomain 𝒢.S (n + 1) Z) =>
    H₁ X 𝒱 hful (hcF.trans j₁) (hγF.trans i₁) hϱ hmesh 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ (hΛ Z)
  obtain ⟨ε₁, hε₁', hg₁', hg₂'⟩ := H₉ X 𝒱 hful (hcF.trans j₉) (hγF.trans i₁₀) hϱ hmesh (by rw [n1]; exact hβb) hT.Λ 𝒢.Q.one_le_Br le_rfl
    (hrad X) (hα₀₁.trans (hα₁β.trans hβm)) (hα₁β.trans hβm) 𝒢.step.lt_k
  obtain ⟨hcov, hreal⟩ := H₄ X 𝒱 q6 (hcF.trans j₄) (hγF.trans i₄) ((q8.trans_le (hεf'.trans (min_le_right _ _))).trans he₁) hcl0 hT (hNum.mono hmc₁ hRc₁ h6₁ h0₁ ha₁) hEx'
    hχ₀ 𝒢.Q.one_le_Br le_rfl (hrad X) hhalf ((hα₀₁.trans hα₁c).trans h6₁) (hα₁c.trans h6₁) 𝒢.step.lt_k
    hε₁' (fun W _ => bgArgs_of_isFull _ hful W) hg₁' hg₂'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hϱ', hβb'⟩ := id 𝒢.numbers.P_eq
  refine ⟨hEnew X _, ?_, fun X₁ X' X₁' hB hg hβ hχ hg₁ hβ₁ hχ₁ Z hZ hZn τ Z' hZ' hZΛ' hon hTc hTc₁ q U A' hrep hA hA₁ hqr q' hqq hca hca₁ =>
      H₁₁ X X₁ X' X₁' 𝒱 (hcF.trans (j₁₀.trans k₂)) (hγF.trans (i₁₁.trans l₂)) hϱ hmesh hB hg hβ hχ hg₁ hβ₁ hχ₁ 𝒢.Q.one_le_Br le_rfl (hrad X) (hrad X₁) Z hZ hZn
        (hΛ Z) τ Z' hZ' hZΛ' hon hTc hTc₁ q U A' hrep hA hA₁ hqr q' hqq hca hca₁,
    fun Xh Xh₁ hcont hcont₁ _ hcut hcut₁ hχ Z hZ q U A' hrep hA hA₁ hq₁ hq₂ z =>
      gain_continuous Xh Xh₁ 𝒱 hcont hcont₁ hcut hcut₁ hχ 𝒢.Q.one_le_Br le_rfl (fun h => hrad (Xh h)) (fun h => hrad (Xh₁ h)) hrl (hγF.trans i₈) hZ (hΛ Z) hrep
        hA hA₁ hq₁ hq₂ z,
    fun hDU hχc => H₁₀ q6 (hcF.trans (j₁₀.trans k₁)) (hγF.trans (i₁₁.trans l₁)) ((q8.trans_le (hεf'.trans (min_le_right _ _))).trans he₂) hcl0 hT
    (hNum.mono hmc₂ hRc₂ h6₂ h0₂ ha₂) X 𝒱 hful hDU hExC hχ₀ (hχ₀ ⟨0, 0⟩ ▸ hχc ⟨0, 0⟩) (hrad X) hhalf
    (hcov.imp fun _ h => ⟨h.1, fun rr _ ⟨B, hB, hBn, hW⟩ => h.2 rr B hB hBn _ hW⟩)⟩
  exact
    { terms :=
        { holo := fun Z hZ z hz => (hterm Z hZ z hz).1
          gauge_inv := fun Z hZ z hz => (hterm Z hZ z hz).2.1
          bound := fun Z hZ z hz w hw => (hterm Z hZ z hz).2.2.1 w hw
          sum_covariant := fun _ => by
            obtain ⟨ε, hε, h⟩ := hcov
            exact ⟨ε, hε, fun s B hB hBn U hU _ _ => h s B hB hBn U hU⟩
          grid_covariant := fun t ht Z hZ hs z hz w ⟨U, A', hrep⟩ _ =>
            (H₅ X 𝒱 (hcF.trans j₅) (hγF.trans i₅) hϱ hmesh hT.Λ (fun b b' => (hχ₀ b).trans (hχ₀ b').symm) (hrad X) 𝒢.Q.one_le_Br
              le_rfl (hrad X) t ht Z hZ ⟨z, hz.2⟩ hs (fun j _ _ => (hful j).arg _ _) w U A' hrep (pairArgs_of_isFull _ hful _ _ _)
              fun j _ _ _ _ _ => (hful j).arg _ _).2 _ _
          perm_covariant := fun P hP Z hZ z hz w ⟨U, A', hrep⟩ h₁ h₂ _ =>
            (H₈ X 𝒱 (hcF.trans j₈) (hγF.trans i₉) hϱ hmesh hT.Λ (fun b b' => (hχ₀ b).trans (hχ₀ b').symm) (hrad X) 𝒢.Q.one_le_Br
              le_rfl (hrad X) P hP Z hZ ⟨z, hz.2⟩ (fun j _ _ => (hful j).arg _ _) w U A' hrep (pairArgs_of_isFull _ hful _ _ _)
              (fun j _ _ _ _ _ => (hful j).arg _ _) ⟨h₁, h₂⟩).2 _ _
          interior_local := fun Z hZ z hz => (hterm Z hZ z hz).2.2.2 }
      region := fun X' hful' hB hg hβ hχ Z hZ hZn τ hσ Z' hZ' hZΛ' hon hTC w ⟨U, A', hrep⟩ w' hww =>
        H₂ X X' 𝒱 (hcF.trans j₂) (hγF.trans i₂) hϱ hmesh hB hg hβ hχ 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ hZn (hΛ Z) τ hσ Z' hZ' hZΛ'
          hon hTC w U A' hrep (pairArgs_of_isFull _ hful _ _ _) w' hww fun _ _ _ _ => pairArgs_of_isFull _ hful' _ _ _
      identity := fun D' h' X' hX' => by
        have hχ' : ∀ b, X'.cut.χ b = χ₀ := fun b => by rw [hX']; exact hχ₀ b
        obtain ⟨hq, h⟩ := H₃ X' 𝒱 (hcF.trans j₃) (hγF.trans i₃) hϱ hmesh hT.Λ 𝒢.Q.one_le_Br le_rfl (hrad X') hhalf
        refine ⟨hq, fun σ₀ hσ => (congrArg Complex.exp ?_).trans (h σ₀ hσ)⟩
        refine finsum_congr fun z => finsum_congr fun hz => finsum_congr fun Z => finsum_congr fun hZ => ?_
        have hrep := (𝒱.clauses (𝒢.withD D' h')).2.2.2.2.2.1 (n + 1) (by omega) le_rfl Z hZ.1 ((hΛ Z).trans X.inner.sub) 𝒢.Q.Br
          𝒢.Q.one_le_Br α₀ α₁ hhalf hα₁
        exact (H₆ X 𝒱 X' (hcF.trans j₆) (hγF.trans i₆) hϱ hmesh hχ₀ hχ' 𝒢.Q.one_le_Br le_rfl (hrad X) Z hZ.1 ⟨z, hZ.2⟩ (hΛ Z) _ _ _
          hrep (pairArgs_of_isFull _ hful _ _ _) z).symm
      real := fun hR => by
        have hR' := hreal hR
        refine ⟨hR', fun c P hP hs => ?_⟩
        exact (Hβ 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq (by rw [hϱ', 𝒢.numbers.layer_eq]; exact hϱ)
          (by rw [𝒢.L_eq, 𝒢.numbers.mc_eq, 𝒢.mM_eq]; exact hmesh) (by rw [hβb', 𝒢.numbers.βd_eq, n1]; exact hβb) (Nat.succ_pos n)
          𝒢.step.lt_k c hα₀ hα₁ (hα₀₁.trans (hα₁β.trans hβr)) (hα₁β.trans hβr) _ (fun Z hZ z hz => (hterm Z hZ z hz).1)
          (fun Z hZ z hz => (hterm Z hZ z hz).2.1) hR' P hP hs).2
      cont := fun 𝒞h Xh hfulh hcont hcut hχ Z hZ w ⟨U, A', hrep⟩ hw₁ hw₂ z =>
        FluctStep.newE_continuous Xh 𝒱 hcont hcut hχ 𝒢.Q.one_le_Br le_rfl (fun h => hrad (Xh h)) hrl (hγF.trans i₈) hZ (hΛ Z) hrep
          (fun h => pairArgs_of_isFull _ (hfulh h) _ _ _) hw₁ hw₂ z
      rate := fun hS hε Z hZ z hz w hw =>
        (H₇ X 𝒱 (hcF.trans j₇) (hγF.trans i₇) hS hE₀ hε 𝒢.Q.one_le_Br (hrad X) Z hZ (hΛ Z) z hz w hw) }

/-- **`thm:small-field-step` for all large powers `M` of `L`**: `small_field_step_linear` without the bound of the block size. -/
theorem small_field_step (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) :
    ∃ rM : ℝ, 0 < rM ∧ (∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) ∧ ∀ cJ' : ℝ, 0 < cJ' → ∀ ā : ℝ, 0 < ā → ∀ C : ℝ,
    ∃ (F : ActNums) (cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ), F.IsGood R₀.L βd cJ' ∧
      0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εBF ∧ OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
      StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF ∧
    ∀ mlow : ℕ, ∃ mF : ℕ, mlow ≤ mF ∧ ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ q : ℕ,
    ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ Br : ℝ, 1 ≤ Br → ∃ m₀ : ℕ, SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ γ Br m₀ := by
  obtain ⟨rM, hrM, hrG, H⟩ := small_field_step_linear G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG
    ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb
  refine ⟨rM, hrM, hrG, fun cJ' hcJ ā hā C => ?_⟩
  obtain ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, H⟩ := H cJ' hcJ ā hā C
  refine ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun mlow => ?_⟩
  obtain ⟨mF, hmF, H⟩ := H mlow
  refine ⟨mF, hmF, fun RW hRW => ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, k1, k2, k3, k4, k5, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, γ₀, k1, k2, k3, k4, k5, fun ν n1 n2 n3 n4 n5 n6 => ?_⟩
  obtain ⟨q, CM, hCM, H⟩ := H ν n1 n2 n3 n4 n5 n6
  exact ⟨q, fun κ hκ γ hγ hγ0 hγl Br hBr => (H κ hκ γ hγ hγ0 hγl Br hBr).imp fun _ h => h.2⟩

/-- **`thm:small-field-step` at `γ = γ_κ`, with the bound of the core**: the block size `M''(κ, B_r)` is at most `C(1 + κ + log B_r)`, with `C` independent
of `κ` and `B_r`. The number `γ_κ` is `gammaKappa γ₀ c_rl κ`: the minimum of `c_rle^{-2^{17}κ}` and of a number `γ₀` which, like `C`, is chosen before `κ` and `B_r`. -/
theorem small_field_step_gammaKappa (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : SimpleLie hG) (R₀ : SeqDom)
    (h49 : 49 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀)
    (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀)
    (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct)
    (βd : ℝ) (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) :
    ∃ rM : ℝ, 0 < rM ∧ (∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) ∧ ∀ cJ' : ℝ, 0 < cJ' → ∀ ā : ℝ, 0 < ā → ∀ C : ℝ,
    ∃ (F : ActNums) (cA CA : ℝ) (a₆ b C₁₈ aV0 aV1 B₃ εBF : ℝ) (RW₀ : ℕ), F.IsGood R₀.L βd cJ' ∧
      0 < a₆ ∧ 0 < b ∧ 0 < C₁₈ ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εBF ∧ OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εBF ∧
      StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF ∧
    ∀ mlow : ℕ, ∃ mF : ℕ, mlow ≤ mF ∧ ∀ RW : ℕ, RW₀ ≤ RW → ∃ mw₀ : ℕ, ∀ mw : ℕ, mw₀ ≤ mw →
    ∃ δ₁ crl cΓ cs γ₀ : ℝ, 0 < δ₁ ∧ 0 < crl ∧ 0 < cΓ ∧ 0 < cs ∧ 0 < γ₀ ∧
    ∀ ν : SettingNumbers, ν.βd = βd → ν.block.L = R₀.L → ν.RW = RW → ν.mw = mw → ν.block.rates.δM ≤ δ₁ →
      P₀.ϱ ≤ ν.layer.ϱb →
    ∃ (q : ℕ) (CM : ℝ), 0 < CM ∧ ∀ κ : ℝ, kappaL ≤ κ → 0 < gammaKappa γ₀ crl κ ∧ ∀ Br : ℝ, 1 ≤ Br → ∃ m₀ : ℕ,
      (R₀.L : ℝ) ^ m₀ ≤ CM * (1 + κ + Real.log Br) ∧ SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ (gammaKappa γ₀ crl κ) Br m₀ := by
  obtain ⟨rM, hrM, hrG, H⟩ := small_field_step_linear G hG hGc hconn hsimple R₀ h49 P₀ hP₀ hh hPG
    ρ hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβb
  refine ⟨rM, hrM, hrG, fun cJ' hcJ ā hā C => ?_⟩
  obtain ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, H⟩ := H cJ' hcJ ā hā C
  refine ⟨F, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, fun mlow => ?_⟩
  obtain ⟨mF, hmF, H⟩ := H mlow
  refine ⟨mF, hmF, fun RW hRW => ?_⟩
  obtain ⟨mw₀, H⟩ := H RW hRW
  refine ⟨mw₀, fun mw hmw => ?_⟩
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, k1, k2, k3, k4, k5, H⟩ := H mw hmw
  refine ⟨δ₁, crl, cΓ, cs, γ₀, k1, k2, k3, k4, k5, fun ν n1 n2 n3 n4 n5 n6 => ?_⟩
  obtain ⟨q, CM, hCM, H⟩ := H ν n1 n2 n3 n4 n5 n6
  obtain ⟨Cγ, hCγ, Hγ⟩ := exists_log_gammaKappa_le (γ₀ := γ₀) k2
  refine ⟨q, CM * (1 + Cγ), by positivity, fun κ hκ => ?_⟩
  have hκ0 : 0 ≤ κ := le_trans (by unfold kappaL; positivity) hκ
  have hγ : 0 < gammaKappa γ₀ crl κ := lt_min k5 (mul_pos k2 (Real.exp_pos _))
  refine ⟨hγ, fun Br hBr => ?_⟩
  obtain ⟨m₀, hm, h⟩ := H κ hκ _ hγ (min_le_left _ _) (min_le_right _ _) Br hBr
  refine ⟨m₀, hm.trans ?_, h⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCM.le
  have e1 := Hγ κ hκ0
  have e2 : 0 ≤ Cγ * Real.log Br := mul_nonneg hCγ.le (Real.log_nonneg hBr)
  linarith only [e1, e2]

end WalkFamilies
end CoreLean

end

end
