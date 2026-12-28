module

public import CoreLean.WilsonLoop.Core.StepPotentialArgs
public import CoreLean.WilsonLoop.Core.FieldAtBackground

@[expose] public section

/-!
# The potentials of a step at the arguments of a new boundary term

Core, the proof of `prop:inner-pairs`. The potentials `V°(Y')` which occur in a term `P(X)` are those with `coarseSet Y' ⊆ X`; as functions of the arguments they are the sums `stepArgPot` for
these domains, and zero for the others (`cutStepPot`). The three uses in `P(X)` are the inner integral, its invariance, and the outer potentials.

* `StepParts`: the properties of the four parts of the potential for the domains with a property `Q`.
* `StepParts.isPot`, `StepParts.potInvariant`, `StepParts.isArgPotential_zero`: the three uses.
* `cutStepPot_congr`: the independence of a parameter.
* `cutStepPot_ofBackground`: the values at the arguments of a background are the potentials of the exponent of the step.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

section Def

variable (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
  (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  (Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (Q : Finset (scaleGrid 𝒢.S n).Idx → Prop)
  (a : ScaleForms N (SequenceAverages.N0 𝒢.S) → Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld)
  (T : Finset (FinerIdx hj.le)) (f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ)
  (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (w : Site (SequenceAverages.N0 𝒢.S) → ℝ) (Tb : Finset ι)
  (τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le)

/-- **The potentials of a step in a term `P(X)`** as functions of the arguments and of the inner field: `stepArgPot` for the domains with the property `Q`, and zero for the others. -/
def cutStepPot (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P) (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (Y : Finset (scaleGrid 𝒢.S n).Idx) (B : 𝒢.Fld) : ℂ :=
  if Q Y then stepArgPot 𝒱 𝒞 O Λ₀ (a Fl) T f hT w Tb (τ Fl p) x Y B else 0

omit [CompactSpace G.carrier] in
theorem cutStepPot_congr {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {p p' : P} (h : τ Fl p = τ Fl p') :
    cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p = cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p' := by
  unfold cutStepPot
  rw [h]

variable (𝔫) in
/-- **The four parts of the potentials of a step have the properties which `P(X)` uses**, for the domains with the property `Q`: the outer field is a field of the localised action below
its threshold; the potentials of the old `𝐑`-terms, of the weight, and of the old boundary and relic terms are potentials of the arguments, with bounds whose sum is at most
`ε₂e^{-4κd/5}`. -/
structure StepParts (Sb : Set (Bd 𝒢.S n)) (Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S)))
    (An : Finset (Site (SequenceAverages.N0 𝒢.S))) (𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)) (t n' γ₀ t₁ tout ε₂ : ℝ) : Prop where
  layer : ∀ Fl p Y, Meets Λ₀ Y → Q Y → IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D₀ Rb An Fl (𝒟 Fl p) (a Fl Y) (S₀ 𝒢.S n Sb Y) t₁
  /-- the restrictions of the arguments to the domains of the old terms are arguments of the classes -/
  reads : ∀ Fl p Y, Meets Λ₀ Y → Q Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) (𝒟 Fl p)
  zero : ∀ Fl p Y, ∀ x ∈ 𝒟 Fl p, ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → a Fl Y x μ y = 0
  le : ∀ Fl p Y, ∀ x ∈ 𝒟 Fl p, x.IsBase G → x.LieForms G → ∀ μ y, ‖a Fl Y x μ y‖ ≤ tout
  rest : ∀ Fl p Y, Cubes.IsConn Y → Q Y → ∃ b₃ b₄ b₅ : ℝ,
    IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Fl Y x) T
        (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
        (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃ ∧
    IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Fl Y x) w Y) b₄ ∧
    IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Fl Y x) Tb (τ Fl p x) Y) b₅ ∧
    b₃ + b₄ + b₅ ≤ ε₂ * Real.exp (-(4 / 5) * κ * dn Y)

end Def

namespace StepParts

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
  {a : ScaleForms N (SequenceAverages.N0 𝒢.S) → Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι}
  {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
  {Sb : Set (Bd 𝒢.S n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))}
  {An : Finset (Site (SequenceAverages.N0 𝒢.S))} {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {t n' γ₀ t₁ tout ε₂ : ℝ}

/-- **The potentials of a step in the inner integral** (`def:fluctuation-data`(ii)), for the domains which meet a set `Λ` of cubes in `Λ₀`. -/
theorem isPot (h : StepParts 𝔫 𝒞 O Λ₀ Q a T f hT w Tb τ Sb Y₀ D₀ Rb An 𝒟 t n' γ₀ t₁ tout ε₂) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified)
    (hM : 1 ≤ 𝒢.S.mM) (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly)
    (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) {Λ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ : Λ ⊆ Λ₀) (hSb : Sb ⊆ 𝒢.bs)
    (ht₁ : 0 < t₁) (htout : 0 < tout) (hε₂ : 0 ≤ ε₂) (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P)
    {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} (h₀ : x₀.IsBase G) {𝒪 : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)} (hO : IsOpen 𝒪) (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ 𝒟 Fl p)
    {E₁ ε : ℝ} (hE₁' : 1 ≤ E₁) (hε : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ ε) (hEε : E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout ≤ E₁ * ε) :
    IsPot G Λ Sb 𝒪 κ E₁ (ε + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂) / E₁) t₁
      (fun Y z B => cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p (x₀.ofCoords z) Y B) := by
  have hm : ∀ {Y}, Meets Λ Y → Meets Λ₀ Y := fun hY => ⟨hY.1, hY.2.mono (Set.inter_subset_inter_right _ ((gset_subset_iff 𝒢.step.lt_k).2 hΛ))⟩
  have hr : ∀ Y, ∃ b₃ b₄ b₅ : ℝ, Meets Λ Y → Q Y → _ := fun Y => by
    by_cases hY : Meets Λ Y ∧ Q Y
    · obtain ⟨b₃, b₄, b₅, h1⟩ := h.rest Fl p Y hY.1.1 hY.2
      exact ⟨b₃, b₄, b₅, fun _ _ => h1⟩
    · exact ⟨0, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ hY⟩
  choose b₃ b₄ b₅ hb using hr
  have hc : 0 ≤ 𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q := by positivity
  exact isPot_stepArgPot hbs hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb ht₁ htout (fun Y hY hQ => h.layer Fl p Y (hm hY) hQ) (fun Y hY hQ => h.reads Fl p Y (hm hY) hQ) (h.zero Fl p) (h.le Fl p) (add_nonneg hc hε₂)
    (fun Y hY hQ => (hb Y hY hQ).1) (fun Y hY hQ => (hb Y hY hQ).2.1) (fun Y hY hQ => (hb Y hY hQ).2.2.1)
    (fun Y hY hQ => (hb Y hY hQ).2.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (Real.exp_nonneg _))) h₀ hO hz hE₁' hε hEε

/-- **The potentials of a step are invariant** (`PotInvariant`), for the domains with `coarseSet Y' ⊆ X`. -/
theorem potInvariant (h : StepParts 𝔫 𝒞 O Λ₀ Q a T f hT w Tb τ Sb Y₀ D₀ Rb An 𝒟 t n' γ₀ t₁ tout ε₂) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified)
    (hM : 1 ≤ 𝒢.S.mM) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC₁₀ : 0 ≤ 𝔫.C₁₀) (hεf : 0 ≤ 𝔫.εf) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ)
    {X : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hQ : ∀ Y, coarseSet 𝒢.S hj Y ⊆ X → Q Y) {tI : ℝ} (htI : t₁ = 5 / 3 * tI) :
    PotInvariant G hj hmw' hC Y₀ D₀ Rb An Sb X tI (cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ) 𝒟 := by
  subst htI
  refine potInvariant_of_argPotential (hG := hG) fun Fl p Y hY hYX => ?_
  obtain ⟨b₃, b₄, b₅, h3, h4, h5, -⟩ := h.rest Fl p Y hY (hQ Y hYX)
  obtain ⟨b, hb⟩ := exists_isArgPotential_stepArgPot (𝒱 := 𝒱) (T := T) (hT := hT) (Λ₀ := Λ₀) hbs hle hM ht hn hγ hs hC₁₀ hεf hΛ₀ (fun hm => h.reads Fl p Y hm (hQ Y hYX)) (fun hm => h.layer Fl p Y hm (hQ Y hYX)) h3 h4 h5
  exact ⟨b, Eq.mpr (congrArg (fun V => IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) (S₀ 𝒢.S n Sb Y) (5 / 3 * tI) V b) (funext fun x => funext fun B => ite_eq_left (hQ Y hYX))) hb⟩

/-- **The potentials of a step at the outer field** (`eq:outer-potentials`), with their bound. -/
theorem isArgPotential_zero (h : StepParts 𝔫 𝒞 O Λ₀ Q a T f hT w Tb τ Sb Y₀ D₀ Rb An 𝒟 t n' γ₀ t₁ tout ε₂) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified)
    (hM : 1 ≤ 𝒢.S.mM) (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly)
    (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (ht₁ : 0 < t₁) (htout : 0 < tout) (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : Cubes.IsConn Y) (hQ : Q Y) :
    IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) ∅ t₁ (fun x => cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb τ Fl p x Y)
      ((E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * dn Y)) := by
  obtain ⟨b₃, b₄, b₅, h3, h4, h5, h6⟩ := h.rest Fl p Y hY hQ
  have hc : 0 ≤ 𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q := by positivity
  have hb := isArgPotential_stepArgPot_zero (𝒱 := 𝒱) (T := T) (hT := hT) (Λ₀ := Λ₀) hbs hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf hΛ₀ ht₁ htout
    (fun hm => h.reads Fl p Y hm hQ) (fun hm => h.layer Fl p Y hm hQ) (h.zero Fl p Y) (h.le Fl p Y) h3 h4 h5
    (h6.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (Real.exp_nonneg _)))
  exact Eq.mpr (congrArg (fun V => IsArgPotential hG Y₀ D₀ Rb An Fl (𝒟 Fl p) ∅ t₁ V _) (funext fun x => funext fun B => ite_eq_left hQ)) hb

end StepParts

/-- **The potentials of a step at the arguments of a background** are the potentials of the exponent of the step at this background, at the field `B + A^out`: `a_Y` is there the part of the
outer field `A^out` on the bonds of `Y`, and `B` is an inner field on the bonds of `Y` (Core, the proof of `prop:inner-pairs`). `D` is the background of the step; the potentials are formed
with a fixed one. -/
theorem cutStepPot_ofBackground {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W} {hD : B₃ * D.ε₁ ≤ cloc} {γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
    (O' : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q D.U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇') {Λ₀ Λ' : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop} {a : ScaleForms N (SequenceAverages.N0 𝒢.S) → Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι} {τ : ι → BoundaryTerm N 𝒢.S n hj.le}
    {Φ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} (hr : ∀ Fl p x i, FormReads (τ i).dom (Φ Fl p x i))
    {h : Fin j → Form1 N (SequenceAverages.N0 𝒢.S)} {Y : Finset (scaleGrid 𝒢.S n).Idx} {Aout B : 𝒢.Fld} {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {p : P}
    (hΦ : ∀ i, ∃ z : ℂ, ∀ H, Φ Fl p (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) i H = (τ i).Φ H - z)
    (h3L : 3 * 𝒢.S.L ≤ 𝒢.S.L ^ mw) (hR8 : 8 ≤ 𝒢.S.R) (hlev : ∀ l, 4 * hS 𝒢.S + 4 ≤ nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k l)
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hargs : BgArgs 𝒢.OD 𝒞.T D.U) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hQ : Q Y)
    (ha : a Fl Y (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) = WalkFamilies.cut (S₀ 𝒢.S n 𝒢.bs Y) Aout) {tin tout : ℝ}
    (hεf : 0 < 𝔫.εf) (hin : 𝒞.g * tin ≤ 𝔫.εf) (hout : 𝒞.g * tout ≤ 𝔫.εf)
    (hAout : Aout ∈ SmallFd G (bStarO 𝒢.S n \ innerBonds 𝒢 Λ') tout) (hB : B ∈ SmallFd G (S₀ 𝒢.S n (innerBonds 𝒢 Λ') Y) tin) :
    cutStepPot 𝒱 𝒞 O Λ₀ Q a T f hT w Tb (fun Fl p x i => (τ i).withΦ (Φ Fl p x i) (hr Fl p x i)) Fl p (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) Y B =
      (if Meets Λ₀ Y then bgPotential 𝒱 (𝒢.withBg D hD) (𝒞.withBg D hD) Y (B + Aout) else 0) +
        (finerPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g (B + Aout) D.U T f hT Y +
          weightedPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g (B + Aout) w Y +
          boundaryPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g (B + Aout) Tb τ Y) := by
  obtain ⟨h1, h2⟩ := isRealField_add_cut (𝔫 := 𝔫) hbs hεf hin hout hAout hB
  exact (ite_eq_left hQ).trans (stepArgPot_ofBackground D hD 𝒱 O' hT (hr Fl p) hΦ h3L hR8 hlev hbs hargs hΛ₀ (ha ▸ h1) h2 (ha ▸ agreeOn_add_cut hbs hAout B))

end CoreLean.WilsonLoop

end
