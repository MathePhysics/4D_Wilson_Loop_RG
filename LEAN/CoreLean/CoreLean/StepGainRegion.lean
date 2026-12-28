module

public import CoreLean.StepGain

/-!
# The increment of the new terms: a region, and the continuity in a parameter

Core (`BALABAN_CORE.tex`), `thm:collected-step`(ii), (iv), for the family `𝐄_g^{(n+1)}`, the difference `gain` of the new terms for two couplings.

* `gain_region`: **the terms in a region**: the sum of the increment over the points of a domain is the difference of the step sums of a second setting with
  and without the second family, at the corresponding pair.
* `Couplings.Cont.line`: the couplings with the sums of two continuous families are continuous.
* `gain_continuous`: **the increment is continuous in a parameter** at the real pairs.
* `GainRegion`, `GainCont`: the two conclusions, as they are part of `small_field_step`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The terms in a region** (`thm:collected-step`(ii)): let `X`, `X₁` be steps of one setting without and with the second family and `X'`, `X₁'` steps of a
second setting, whose old terms correspond under a grid map `τ` of a domain `Z` onto a domain `Z' ⊂ Λ'`. Then the sum of `𝐄_g(Z, q, z)` over the points `z` of
`Z` is the difference of the step sums of the second setting with and without the second family, at the pair `q' = τ_*q`. -/
theorem gain_region (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 𝒞₁ : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' 𝒞₁' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X₁ : FluctStep 𝔫 𝒢 𝒞₁)
      (X' : FluctStep 𝔫 𝒢' 𝒞') (X₁' : FluctStep 𝔫 𝒢' 𝒞₁') (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → 𝒢'.Q.Br = 𝒢.Q.Br →
      𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → (∀ b b', X'.cut.χ b' = X.cut.χ b) →
      𝒞₁'.g = 𝒞₁.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞₁'.β j = 𝒞₁.β j) → (∀ b b', X₁'.cut.χ b' = X₁.cut.χ b) →
      ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → X₁.SpaceRadii Br a₀ a₁ →
      ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty → Z ⊆ 𝒢.Λ →
      ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)) (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
      Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z → TermsCorr 𝒢 𝒢' 𝒞₁ 𝒞₁' τ Z →
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U → PairArgs 𝒢.OD 𝒞₁.T Z q U →
      τ.σ = 1 ∨ 𝒢.PairReal q → ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' → ArgsCarried 𝒞' τ Z' q U → ArgsCarried 𝒞₁' τ Z' q U →
        ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), gain X X₁ 𝒱 Br hBr Z q z = X₁'.stepSum 𝒱 Br hBr Z' q' - X'.stepSum 𝒱 Br hBr Z' q' := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := region_corr hG hGc hconn hN R₀ hR₀ P₀ hP₀ hh hPG
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞₁ 𝒞' 𝒞₁' X X₁ X' X₁' 𝒱 hc hγ hϱ hM hQ hg hβ hχ hg₁ hβ₁ hχ₁ Br hBr hBrQ a₀ a₁ hR hR₁ Z hZ hZn
    hZΛ τ Z' hZ' hZΛ' hon hT hT₁ q U A' hrep ha ha₁ hqr q' hqq hca hca₁
  have h0 := (H X X' 𝒱 hc hγ hϱ hM hQ hg hβ hχ hBr hBrQ hR Z hZ hZn hZΛ τ Z' hZ' hZΛ' hon hT q U A' hrep ha hqr q' hqq hca).2.1
  have h1 := (H X₁ X₁' 𝒱 hc hγ hϱ hM hQ hg₁ hβ₁ hχ₁ hBr hBrQ hR₁ Z hZ hZn hZΛ τ Z' hZ' hZΛ' hon hT₁ q U A' hrep ha₁ hqr q' hqq hca₁).2.1
  rw [← h0, ← h1]
  exact finsum_mem_sub_distrib (f := fun z => X₁.newE 𝒱 Br hBr Z q z) (g := fun z => X.newE 𝒱 Br hBr Z q z)
    ((𝒢.S.finite_TL 𝒢.step.lt_k).subset inter_subset_left)

section Continuity

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ : ℝ} {Pm : Type} [MetricSpace Pm]

/-- **The couplings with the sums of two families which are continuous in a parameter are continuous.** -/
theorem Couplings.Cont.line {E₀ Ec E₁ : ℝ} {𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞c : Pm → StepCouplings ρ 𝒢 α₀ α₁ Ec} (hE₀ : 0 < E₀) (hEc : 0 ≤ Ec)
    (hd : ∀ h j, ((𝒞c h).T j).dom = ((𝒞 h).T j).dom) (href : ∀ h, LineRef (𝒞 h) (𝒞c h) (hd h)) (a : ℝ) (hE : E₀ + |a| * Ec ≤ E₁)
    (h : Couplings.Cont 𝒢 𝒞) (hc : Couplings.Cont 𝒢 𝒞c) :
    Couplings.Cont 𝒢 fun s => (𝒞 s).line (𝒞c s) hE₀ hEc (hd s) (href s) a hE :=
  ⟨h.1, fun j h1 h2 => (h.2.1 j h1 h2).add (continuous_const.mul (hc.2.1 j h1 h2)),
    fun j h1 h2 X hX z hz q hq hqU hqJ => (h.2.2.1 j h1 h2 X hX z hz q hq hqU hqJ).add
      (continuous_const.mul (hc.2.2.1 j h1 h2 X hX z hz q (fun s => by rw [hd s j]; exact hq s) hqU hqJ)), h.2.2.2⟩

variable {E₀ : ℝ} {𝔫 : FluctNums} {𝒞 𝒞₁ : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- **The increment is continuous in a parameter** (`thm:collected-step`(iv)) at the real pairs which are representatives and arguments of both classes. -/
theorem gain_continuous (X : ∀ h, FluctStep 𝔫 𝒢 (𝒞 h)) (X₁ : ∀ h, FluctStep 𝔫 𝒢 (𝒞₁ h))
    (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (hcont : Couplings.Cont 𝒢 𝒞) (hcont₁ : Couplings.Cont 𝒢 𝒞₁)
    {c : StepCut (Bd 𝒢.S n) 𝔫.εf} (hcut : ∀ h, (X h).cut = c) (hcut₁ : ∀ h, (X₁ h).cut = c)
    (hχ : ∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (c.χ b) t)
    {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hR : ∀ h, (X h).SpaceRadii Br a₀ a₁) (hR₁ : ∀ h, (X₁ h).SpaceRadii Br a₀ a₁)
    {r : ℝ} (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3)
    {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z) (hZΛ : Z ⊆ 𝒢.Λ) {q : PairOn (N := N) 𝒢.S Z}
    {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Matrix (Fin N) (Fin N) ℂ}
    (hq : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) Z a₀ a₁ a₀ q U A') (ha : ∀ h, PairArgs 𝒢.OD (𝒞 h).T Z q U)
    (ha₁ : ∀ h, PairArgs 𝒢.OD (𝒞₁ h).T Z q U) (hq₁ : ∀ b, q.1 b ∈ G.carrier) (hq₂ : ∀ b, q.2 b ∈ G.lie) (z : 𝒢.Tr) :
    Continuous fun h => gain (X h) (X₁ h) 𝒱 Br hBr Z q z :=
  (FluctStep.newE_continuous X₁ 𝒱 hcont₁ hcut₁ hχ hBr hQ hR₁ hr hγ hZ hZΛ hq ha₁ hq₁ hq₂ z).sub
    (FluctStep.newE_continuous X 𝒱 hcont hcut hχ hBr hQ hR hr hγ hZ hZΛ hq ha hq₁ hq₂ z)

end Continuity

/-- **The conclusion of `thm:collected-step`(ii) for `𝐄_g`** (`gain_region`), for the step `X` without the second family and every step `X₁` of the same setting
with it, on the space with the radii `α₀`, `α₁`. -/
def GainRegion {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
    {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
    (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) : Prop :=
  ∀ {𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞₁ : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' 𝒞₁' : StepCouplings ρ 𝒢' α₀ α₁ E₀}
    (X₁ : FluctStep 𝔫 𝒢 𝒞₁) (X' : FluctStep 𝔫 𝒢' 𝒞') (X₁' : FluctStep 𝔫 𝒢' 𝒞₁'), 𝒢'.Q.Br = 𝒢.Q.Br →
    𝒞'.g = 𝒞.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) → (∀ b b', X'.cut.χ b' = X.cut.χ b) →
    𝒞₁'.g = 𝒞₁.g → (∀ j, 1 ≤ j → j ≤ n → 𝒞₁'.β j = 𝒞₁.β j) → (∀ b b', X₁'.cut.χ b' = X₁.cut.χ b) →
    ∀ Z, IsLocDomain 𝒢.S (n + 1) Z → Z.Nonempty →
    ∀ (τ : GridMaps.GridMap 𝒢.S 𝒢'.S n (RetainedSmallField.fineSet 𝒢.S Z)) (Z' : Set 𝒢'.Tr), IsLocDomain 𝒢'.S (n + 1) Z' →
    Z' ⊆ 𝒢'.Λ → MapsOnto 𝒢 𝒢' τ Z Z' → TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Z → TermsCorr 𝒢 𝒢' 𝒞₁ 𝒞₁' τ Z →
    ∀ q U A', PairSpaceRep 𝒢.Q (n + 1) Z α₀ α₁ α₀ q U A' → PairArgs 𝒢.OD 𝒞.T Z q U → PairArgs 𝒢.OD 𝒞₁.T Z q U →
    τ.σ = 1 ∨ 𝒢.PairReal q → ∀ q' : PairOn (N := N) 𝒢'.S Z', PairCorr 𝒢 𝒢' τ q q' → ArgsCarried 𝒞' τ Z' q U → ArgsCarried 𝒞₁' τ Z' q U →
      ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ Z), gain X X₁ 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z =
        X₁'.stepSum 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q' - X'.stepSum 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z' q'

/-- **The conclusion of `thm:collected-step`(iv) for `𝐄_g`** (`gain_continuous`), for the steps of one setting with the same cut-offs. -/
def GainCont {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
    {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) : Prop :=
  ∀ {Pm : Type} [MetricSpace Pm] {𝒞 𝒞₁ : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : ∀ h, FluctStep 𝔫 𝒢 (𝒞 h)) (X₁ : ∀ h, FluctStep 𝔫 𝒢 (𝒞₁ h)),
    Couplings.Cont 𝒢 𝒞 → Couplings.Cont 𝒢 𝒞₁ → ∀ {c : StepCut (Bd 𝒢.S n) 𝔫.εf}, (∀ h, (X h).cut = c) → (∀ h, (X₁ h).cut = c) →
    (∀ b, ∀ᵐ t ∂(volume : Measure ℝ), 0 < t → ContinuousAt (c.χ b) t) → ∀ Z, IsLocDomain 𝒢.S (n + 1) Z →
    ∀ q U A', PairSpaceRep 𝒢.Q (n + 1) Z α₀ α₁ α₀ q U A' → (∀ h, PairArgs 𝒢.OD (𝒞 h).T Z q U) → (∀ h, PairArgs 𝒢.OD (𝒞₁ h).T Z q U) →
    (∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) → ∀ z, Continuous fun h => gain (X h) (X₁ h) 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z

end WalkFamilies
end CoreLean

end
