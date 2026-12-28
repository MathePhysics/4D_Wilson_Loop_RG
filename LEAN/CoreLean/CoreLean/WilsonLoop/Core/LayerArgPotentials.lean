module

public import CoreLean.WilsonLoop.Core.ArgLayerPair
public import CoreLean.WilsonLoop.Core.OuterPotentials
public import CoreLean.OldFamilyFull

@[expose] public section

/-!
# The regular terms of a step as potentials of the arguments

Core, `prop:inner-pairs`, `cor:second-family-pairs`. Let `a(x)` be a field on the bonds of `𝖻^*_n` which is a function of the arguments, the part of the outer field in a
domain `Y`. The localised action of `prop:localised-action`(vi) at the pair of the arguments and at the field `B + a(x)`, and the potentials of the second family, are
potentials of the arguments (`IsArgPotential`). As a function of the inner field `B` the localised action has the form and the bounds of `def:fluctuation-data`(ii) with
the constant `ε°_V` of `lem:outer-potentials`.

* `layerArgPot`, `secondArgPot`: the two functions.
* `isArgPotential_secondArgPot`, `exists_isArgPotential_layerArgPot`: they are potentials of the arguments.
* `isPot_layerArgPot`: the form and the bounds of the localised action, with separate numbers for the form and for the remainder.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational Contracted Contracted.Grid WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **The localised action at the arguments**: the function of (vi) at the pair of the arguments on `Y^∼` and at the field `B + a(x)`. -/
def layerArgPot (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (Y : Set 𝒢.Tr)
    (a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld) (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (B : 𝒢.Fld) : ℂ :=
  (𝒱.Vl 𝒢 𝒞 Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (x.layerPair (tilde 𝒢.S 𝒢.side Y)))).V (B + a x)

/-- **The potentials of the second family at the arguments.** -/
def secondArgPot (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE : 0 < E₀) (Y : Set 𝒢.Tr)
    (a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld) (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (B : 𝒢.Fld) : ℂ :=
  secondPairPot 𝒱 𝒞 hE Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (x.layerPair (tilde 𝒢.S 𝒢.side Y))) (B + a x)

variable {Y₀ D : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {An : Finset (Site (SequenceAverages.N0 𝒢.S))}
  {f : ScaleForms N (SequenceAverages.N0 𝒢.S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {t n' γ₀ t₁ : ℝ} {R : Set (Bd 𝒢.S n)}

variable (𝒢) in
/-- **The restrictions of the arguments to the domains of the old terms in `Y` are arguments of the classes of the old terms** (hypothesis (d′) of
`cor:second-family-pairs`). -/
def ReadsClass (T : ∀ i : ℕ, OldFamily 𝒢.Q i α₀ α₁ E₀ κ) (Y : Set 𝒢.Tr) (𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)) : Prop :=
  ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → PairArgs 𝒢.OD T Y (x.layerPair (tilde 𝒢.S 𝒢.side Y))
    (restrictSupport 𝒢.S (RetainedSmallField.fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) x.U)

theorem ReadsClass.mono {T : ∀ i : ℕ, OldFamily 𝒢.Q i α₀ α₁ E₀ κ} {Y : Set 𝒢.Tr} {𝒟 𝒟' : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} (h : ReadsClass 𝒢 T Y 𝒟')
    (hs : 𝒟 ⊆ 𝒟') : ReadsClass 𝒢 T Y 𝒟 := fun x hx => h x (hs hx)

/-- `cor:second-family-pairs` at the arguments of a step. -/
theorem isArgPotential_secondArgPot {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (hE : 0 < E₀)
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀)
    (hs : t + n' + γ₀ ≤ 𝔫.cly) {Y : Set 𝒢.Tr} (hT : ReadsClass 𝒢 𝒞.T Y 𝒟) (hY : 𝒢.YMeets Y) {a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    (h : IsLayerArg (𝒢 := 𝒢) Y t n' γ₀ 𝒞.g 𝔫.εf Y₀ D Rb An f 𝒟 a R t₁) :
    IsArgPotential hG Y₀ D Rb An f 𝒟 R t₁ (secondArgPot 𝒱 𝒞 hE Y a)
      (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y)) := by
  obtain ⟨h1, h2, -⟩ := second_family_pairs 𝒱 hbs 𝒞 hE ht hn hγ hs hY
  refine isArgPotential_layer (𝒜 := PairArgs 𝒢.OD 𝒞.T Y) (Vq := secondPairPot 𝒱 𝒞 hE Y) hle hM hY.1.isCubeUnion ht.le (fun q' U A' K ψ p hr ha A hA => ?_)
    (fun m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 a0 a6 => h2 m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 a0 a6) h hT
  have h3 := h1 q' U A' K ψ p hr ha A hA
  exact ⟨h3.1, fun w hw hw' => h3.2.2 w hw (Or.inr hw')⟩

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}

/-- `prop:localised-action`(vi) at the arguments of a step: the holomorphy, the continuity, and the invariance, with some bound. -/
theorem exists_isArgPotential_layerArgPot (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM)
    (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC : 0 ≤ 𝔫.C₁₀) (hεf : 0 ≤ 𝔫.εf) {Y : Set 𝒢.Tr} (hT : ReadsClass 𝒢 𝒞.T Y 𝒟) (hY : 𝒢.YMeets Y)
    {a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld} (h : IsLayerArg (𝒢 := 𝒢) Y t n' γ₀ 𝒞.g 𝔫.εf Y₀ D Rb An f 𝒟 a R t₁) :
    ∃ b, IsArgPotential hG Y₀ D Rb An f 𝒟 R t₁ (layerArgPot 𝒱 𝒞 Y a) b := by
  obtain ⟨h1, h2⟩ := (𝒱.clauses 𝒢).2.2.2.1 hbs 𝒞 t n' γ₀ ht hn hγ hs Y hY
  refine ⟨_, isArgPotential_layer (𝒜 := PairArgs 𝒢.OD 𝒞.T Y) (Vq := fun r A => (𝒱.Vl 𝒢 𝒞 Y r).V A) (b := 1 / 2 * ∑ _b : Bd 𝒢.S n, ∑ _b' : Bd 𝒢.S n, 𝔫.C₁₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q *
      Real.exp (-2 * κ * (linearSize 𝒢.S n Y + 𝒢.card Y)) * (𝔫.εf / 𝒞.g) * (𝔫.εf / 𝒞.g) +
      𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y)) hle hM hY.1.isCubeUnion ht.le (fun q' U A' K ψ p hr ha A hA => ?_)
    (fun m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 a0 a6 => h2 m O hO U q' A' K ψ p A a1 a2 a3 a4 a5 a0 a6) h hT⟩
  have h3 := h1 q' U A' K ψ p hr ha A hA
  refine ⟨?_, fun w hw hw' => h3.2.2 w hw (Or.inr hw')⟩
  have hA' : ∀ c : Bd 𝒢.S n, ‖A c.1 c.2‖ ≤ 𝔫.εf / 𝒞.g := fun c =>
    ((norm_le_pi_norm (A c.1) c.2).trans (norm_le_pi_norm A c.1)).trans ((le_div_iff₀' 𝒞.g_pos).2 hA.small.le)
  have he : 0 ≤ 𝔫.εf / 𝒞.g := div_nonneg hεf 𝒞.g_pos.le
  rw [h3.1.eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ h3.1.rest)
  rw [Potential.quad, norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c' _ => ?_))) (by norm_num)
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (hA' c') (norm_nonneg _) (by positivity))).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul (h3.1.form c c') (hA' c) (norm_nonneg _) (by positivity)) he

omit [NeZero N] in
/-- **Potentials which are zero except for the domains with a property `Q`** have the form of `def:fluctuation-data`(ii) if those of the domains with `Q` have it. -/
theorem isPot_of_cut {S : SeqDom} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {κ E₀ ε t : ℝ}
    (hE : 0 ≤ E₀) (hε : 0 ≤ ε) {Q : Finset (scaleGrid S n).Idx → Prop} {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (h : ∀ Y, Meets Λ Y → Q Y → (∀ l ∈ 𝓛, Measurable ((SmallFd G (S₀ S n Sb Y) t).indicator (V Y l))) ∧
      (∀ A ∈ SmallFd G (S₀ S n Sb Y) t, AnalyticOnNhd ℂ (fun l => V Y l A) 𝓛) ∧
        ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∃ (Qf : Bd S n → Bd S n → Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ →L[ℂ] ℂ) (V'' : ℂ),
          V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧ (∀ b b', ‖Qf b b'‖ ≤ ε * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
            ‖V''‖ ≤ E₀ * ε * Real.exp (-(4 / 5) * κ * dn Y)) :
    IsPot G Λ Sb 𝓛 κ E₀ ε t (fun Y l A => if Q Y then V Y l A else 0) := by
  refine ⟨fun Y hY l hl => ?_, fun Y hY A hA => ?_, fun Y hY l hl A hA => ?_⟩
  · by_cases hQ : Q Y
    · rw [show (fun A => if Q Y then V Y l A else 0) = V Y l from funext fun A => ite_eq_left hQ]
      exact (h Y hY hQ).1 l hl
    · rw [show (fun A => if Q Y then V Y l A else 0) = fun _ => 0 from funext fun A => ite_eq_right hQ, Set.indicator_zero]
      exact measurable_const
  · by_cases hQ : Q Y
    · exact (show (fun l => if Q Y then V Y l A else 0) = fun l => V Y l A from funext fun l => ite_eq_left hQ) ▸ (h Y hY hQ).2.1 A hA
    · exact (show (fun l => if Q Y then V Y l A else 0) = fun _ => 0 from funext fun l => ite_eq_right hQ) ▸ analyticOnNhd_const
  · by_cases hQ : Q Y
    · obtain ⟨Qf, V'', k1, k2, k3⟩ := (h Y hY hQ).2.2 l hl A hA
      exact ⟨Qf, V'', (ite_eq_left hQ).trans k1, k2, k3⟩
    · refine ⟨fun _ _ => 0, 0, (ite_eq_right hQ).trans ?_, fun b b' => ?_, ?_⟩
      · simp only [zero_apply, Finset.sum_const_zero, mul_zero, add_zero]
      · rw [norm_zero]
        exact mul_nonneg hε (Real.exp_nonneg _)
      · rw [norm_zero]
        exact mul_nonneg (mul_nonneg hE hε) (Real.exp_nonneg _)

/-- **The localised action at the arguments has the form and the bounds of `def:fluctuation-data`(ii)** as a function of the inner field (Core, `prop:inner-pairs`), with
the constant `ε°_V`. It is formed for the domains with a property `Q` only, those on which the arguments have the bounds of a step, and set to zero for the others. The field `a_Y(x)` vanishes off the bonds of `𝖻^*_n` in `Y`, and its values are at most `t^out`. -/
theorem isPot_layerArgPot (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM)
    (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE : 1 ≤ E₀) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf)
    {Λ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hΛ : gset 𝒢.S (n + 1) Λ ⊆ 𝒢.Λ) {Sb : Set (Bd 𝒢.S n)} (hSb : Sb ⊆ 𝒢.bs) {tout : ℝ} (ht₁ : 0 < t₁) (htout : 0 < tout)
    {a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
    (h : ∀ Y, Meets Λ Y → Q Y → IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D Rb An f 𝒟 (a Y) (S₀ 𝒢.S n Sb Y) t₁)
    (hT : ∀ Y, Meets Λ Y → Q Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) 𝒟)
    (ha0 : ∀ Y, ∀ x ∈ 𝒟, ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → a Y x μ y = 0) (hat : ∀ Y, ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ μ y, ‖a Y x μ y‖ ≤ tout)
    {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} {O : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)} (hO : IsOpen O) (h₀ : x₀.IsBase G) (hz : ∀ z ∈ O, x₀.ofCoords z ∈ 𝒟)
    {E₁ ε : ℝ} (hE₁ : 0 ≤ E₁) (hε : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ ε) (hEε : E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout ≤ E₁ * ε) :
    IsPot G Λ Sb O κ E₁ ε t₁
      (fun Y z B => if Q Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) (x₀.ofCoords z) B else 0) := by
  have hn' := 𝒢.step.lt_k.le
  have hYm : ∀ Y, Meets Λ Y → 𝒢.YMeets (gset 𝒢.S n Y) := fun Y hY => ⟨isLocDomain_gset hn' hY.1, hY.2.mono (Set.inter_subset_inter_right _ hΛ)⟩
  have hA := fun Y (hY : Meets Λ Y) (hQ : Q Y) => exists_isArgPotential_layerArgPot (𝒱 := 𝒱) hbs hle hM ht hn hγ hs hC.le hεf.le (hT Y hY hQ) (hYm Y hY) (h Y hY hQ)
  have hc : 0 ≤ ε := le_trans (by positivity) hε
  refine isPot_of_cut hE₁ hc fun Y hY hQ => ⟨fun z hz' => ?_, fun B hB => ?_, fun z hz' B hB => ?_⟩
  · obtain ⟨b, hb⟩ := hA Y hY hQ
    have : OpensMeasurableSpace (Fd N 𝒢.S n) := opensMeasurable_fd
    rw [← piecewise_eq_indicator]
    exact (hb.cont _ (hz z hz') (h₀.ofCoords z) (RepArgs.lieForms_ofCoords z)).measurable_piecewise continuousOn_const (measurableSet_smallFd hG _ _)
  · obtain ⟨b, hb⟩ := hA Y hY hQ
    exact hb.holo x₀ O hO h₀ hz B hB
  · have k1 := hz z hz'
    have k2 : (x₀.ofCoords z).IsBase G := h₀.ofCoords z
    have k3 : (x₀.ofCoords z).LieForms G := RepArgs.lieForms_ofCoords z
    have hr := IsStepArg.layerRep hle ht.le k2 k3 ((h Y hY hQ).arg _ k1 k2 k3)
    have hb := (((𝒱.clauses 𝒢).2.2.2.1 hbs 𝒞 t n' γ₀ ht hn hγ hs _ (hYm Y hY)).1 _ _ _ _ _ _ hr (hT Y hY hQ _ k1 k2 k3) _ ((h Y hY hQ).fld _ k1 k2 k3 B hB)).1
    obtain ⟨Qf, V'', e, hQf, hV⟩ :=
      hb.outer_form hM6 hκ hE hC hεf ht₁ htout (fun μ y => (hB.2.2 μ y).le) (hat Y _ k1 k2 k3) (fun μ y h' => hB.2.1 μ y fun h'' => h' ⟨hSb h''.1, h''.2⟩) (ha0 Y _ k1)
    exact ⟨Qf, V'', e, fun b b' => (hQf b b').trans (mul_le_mul_of_nonneg_right hε (Real.exp_nonneg _)), hV.trans (mul_le_mul_of_nonneg_right hEε (Real.exp_nonneg _))⟩

end CoreLean.WilsonLoop

end
