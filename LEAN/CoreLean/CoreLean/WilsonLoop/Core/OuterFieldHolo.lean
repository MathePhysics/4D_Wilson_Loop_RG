module

public import CoreLean.WilsonLoop.Core.FreeOuterField
public import CoreLean.WilsonLoop.Core.InnerAtBackground
public import CoreLean.WilsonLoop.Core.StepInnerSystem
public import CoreLean.WilsonLoop.Core.StepInnerMember
public import CoreLean.WilsonLoop.Core.StepPotentialParts

@[expose] public section

/-!
# The terms of a step are holomorphic in the outer field

Core (`BALABAN_CORE.tex`), the last clause of `thm:step-density`(iii), with the remark after `prop:inner-pairs`: the boundary terms which contain the outer field `A^out` of the step are holomorphic in it on
the set of the fields `A^out = A₀^out + ζ` of `prop:inner-pairs`. The terms are those of the inner integral, the potentials of the domains outside the inner region, and the terms of the tail and of the
weights; the determinant and the Jacobian do not contain the field.

* `StepParts.innerE_freeOuter_holo`: **the terms of the inner integral** are holomorphic in the outer field, jointly with the pair and the other arguments, with the bound of `prop:inner-pairs`(ii).
* `StepParts.outerPot_freeOuter_holo`: the potentials of the outer domains.
* `innerSysE_eq_freeOuter`, `cutStepPot_withOuter`: at `A^out = σ(r, h)` these are the terms of the step.
* `IsSplitPotential.holo_outer`: the terms of the tail and of the weights.

## Implementation Notes

The statement is on the terms and not on the family of the boundary terms: that a term is the value of some function which is holomorphic in a further argument says nothing. The outer field is the
argument `h_{n+1}` of the terms (`RepArgs.freeOuterFd`), which the potentials of the earlier steps do not read (hypothesis `hτ` of `cutStepPot_withOuter`).
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies WalkFamilies.ActStep GridMaps

section Coordinates

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {S : SeqDom} {n : ℕ} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {Bw Rc : Set (Bd S n)} {i : Fin j}

/-- Different bonds of the scale `n` have different records. -/
theorem fineRec_injective (hn : n ≤ S.k) : Function.Injective (fineRec (S := S) hmw hC) := fun b b' h => by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (RetainedUnit.ups_injective' (hS S) S.mT S.k n hn h2)

variable (hmw hC Bw i) in
/-- **The coordinates with the outer field `a`** on the bonds of `Bw` in the place of the boundary field `h_{i+1}`. -/
def RepCoords.withOuter (z : RepCoords hG (SequenceAverages.N0 S) j) (a : Fd N S n) (ha : ∀ μ y, a μ y ∈ G.lieC) : RepCoords hG (SequenceAverages.N0 S) j :=
  (z.1, z.2.1, z.2.2.1, Function.update z.2.2.2 i fun μ y => if h : ∃ b, b ∈ Bw ∧ fineRec hmw hC b = (μ, y) then ⟨a h.choose.1 h.choose.2, ha _ _⟩ else 0)

omit [NeZero N] in
/-- The outer field of these coordinates is `a`. -/
theorem freeOuterFd_withOuter (hn : n ≤ S.k) {x₀ : RepArgs N (SequenceAverages.N0 S) j} {z : RepCoords hG (SequenceAverages.N0 S) j} {a : Fd N S n} {ha : ∀ μ y, a μ y ∈ G.lieC}
    (h0 : ∀ b, b ∉ Bw → a b.1 b.2 = 0) : (x₀.ofCoords (RepCoords.withOuter hmw hC Bw i z a ha)).freeOuterFd hmw hC Bw Rc i = WalkFamilies.cut Rc a := by
  funext μ y
  by_cases h1 : (μ, y) ∈ Rc
  · refine Eq.trans ?_ (ite_eq_left h1).symm
    by_cases h2 : (μ, y) ∈ Bw
    · refine (ite_eq_left ⟨h1, h2⟩).trans ?_
      have hex : ∃ b, b ∈ Bw ∧ fineRec hmw hC b = ((fineRec hmw hC (μ, y)).1, (fineRec hmw hC (μ, y)).2) := ⟨(μ, y), h2, rfl⟩
      change ((Function.update z.2.2.2 i _ i (fineRec hmw hC (μ, y)).1 (fineRec hmw hC (μ, y)).2 : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [Function.update_self]
      refine (congrArg Subtype.val (dite_eq_left hex)).trans ?_
      have h3 : hex.choose = (μ, y) := fineRec_injective hn hex.choose_spec.2
      change a hex.choose.1 hex.choose.2 = a μ y
      rw [h3]
    · exact (ite_eq_right fun h => h2 h.2).trans (h0 _ h2).symm
  · exact (ite_eq_right fun h => h1 h.1).trans (ite_eq_right h1).symm

end Coordinates

section Split

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {T : SeqDom} {D₁ D₂ : Set (Site (SequenceAverages.N0 T))} {𝒟 : Set (SplitArgs N T)} {V : SplitArgs N T → ℂ} {b : ℝ}

omit [NeZero N] in
/-- **The terms of the tail and of the weights are holomorphic in the outer field**: the field `φ = φ₀ + ζ` and the difference `δ = δ₀ + ζ` of the outer field and the outer variable move with `ζ`. -/
theorem IsSplitPotential.holo_outer (h : IsSplitPotential G D₁ D₂ 𝒟 V b) (y : SplitArgs N T) (hG : G.LieInput) {O : Set (LBond T → G.lieCSubmodule hG)}
    (hO : IsOpen O) (hm : ∀ ζ ∈ O, { y with φ := fun c => y.φ c + ζ c, δ := fun c => y.δ c + ζ c } ∈ 𝒟) :
    AnalyticOnNhd ℂ (fun ζ : LBond T → G.lieCSubmodule hG => V { y with φ := fun c => y.φ c + ζ c, δ := fun c => y.δ c + ζ c }) O := by
  have h1 : ∀ (φ₀ : LBond T → Matrix (Fin N) (Fin N) ℂ) (ζ₀ : LBond T → G.lieCSubmodule hG), AnalyticAt ℂ (fun ζ : LBond T → G.lieCSubmodule hG => fun c => φ₀ c + ζ c) ζ₀ := fun φ₀ ζ₀ => by
    have h2 : AnalyticAt ℂ (fun ζ : LBond T → G.lieCSubmodule hG => ζ) ζ₀ := analyticAt_id
    exact AnalyticAt.pi fun c => analyticAt_const.fun_add (((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 h2 c))
  exact h.holo hO (fun ζ : LBond T → G.lieCSubmodule hG => { y with φ := fun c => y.φ c + ζ c, δ := fun c => y.δ c + ζ c })
    ⟨fun _ _ => rfl, fun _ _ => analyticAt_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => analyticAt_const, fun ζ _ => h1 y.φ ζ, fun ζ _ => h1 y.δ ζ⟩ hm

end Split

section Step

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι}
  {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
  {Sb Bw : Set (Bd 𝒢.S n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))}
  {An : Finset (Site (SequenceAverages.N0 𝒢.S))} {Yt Ys : Set 𝒢.Tr} {i : Fin j}
  {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {βd t n' γ₀ Tm tI ε₂ : ℝ}

set_option quotPrecheck false in
set_option hygiene false in
local notation "aF" => fun (_ : ScaleForms N (SequenceAverages.N0 𝒢.S)) (Y : Finset (scaleGrid 𝒢.S n).Idx) (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) => x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i
set_option quotPrecheck false in
set_option hygiene false in
local notation "DF" => fun Fl p => freeArgs hG 𝒢.S hmw' hC Yt Ys βd t n' γ₀ Tm Bw i (𝒟 Fl p)

omit [CompactSpace G.carrier] in
/-- The potential of a step reads the boundary fields through the outer field and the potentials of the earlier steps only. -/
theorem stepArgPot_congr_h (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (h' : Fin j → Form1 N (SequenceAverages.N0 𝒢.S)) {a a' : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    {τ₁ τ₂ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le} (Y : Finset (scaleGrid 𝒢.S n).Idx) (B : 𝒢.Fld) (ha : a' Y { x with h := h' } = a Y x)
    (hτ : τ₂ { x with h := h' } = τ₁ x) : stepArgPot 𝒱 𝒞 O Λ₀ a' T f hT w Tb τ₂ { x with h := h' } Y B = stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ₁ x Y B := by
  unfold stepArgPot layerArgPot
  rw [ha, hτ]
  rfl

variable (𝒱 𝒞 O Λ₀ Q T f hT w Tb τ Bw i) in
omit [CompactSpace G.carrier] in
/-- **The potentials at the coordinates with the outer field `σ(r, h)` are those of the step**, if the potentials `τ` of the earlier steps do not read the argument which carries the field. -/
theorem cutStepPot_withOuter {g ϑ : ℝ} {Sc Tc : Set (Bd 𝒢.S n)} (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P) {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j}
    {z : RepCoords hG (SequenceAverages.N0 𝒢.S) j} (ha : ∀ μ y, (x₀.ofCoords z).outerFd hG hmw' hC g ϑ Sc Tc Bw i Fl μ y ∈ G.lieC)
    (hτ : τ Fl p (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)) = τ Fl p (x₀.ofCoords z)) (Y : Finset (scaleGrid 𝒢.S n).Idx) (B : 𝒢.Fld) :
    cutStepPot 𝒱 𝒞 O Λ₀ Q aF T f hT w Tb τ Fl p (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)) Y B =
      cutStepPot 𝒱 𝒞 O Λ₀ Q (fun Fl Y x => x.cutOuterFd hG hmw' hC g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) T f hT w Tb τ Fl p (x₀.ofCoords z) Y B := by
  have e : (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)).freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i =
      (x₀.ofCoords z).cutOuterFd hG hmw' hC g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl := freeOuterFd_withOuter hj.le fun b hb => ite_eq_right hb
  unfold cutStepPot
  by_cases hY : Q Y
  · rw [ite_eq_left hY, ite_eq_left hY]
    exact stepArgPot_congr_h (x₀.ofCoords z) (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)).h Y B e hτ
  · rw [ite_eq_right hY, ite_eq_right hY]

variable (hP : StepParts 𝔫 𝒞 O Λ₀ Q aF T f hT w Tb τ Sb Y₀ D₀ Rb An DF t n' γ₀ (5 / 3 * tI) Tm ε₂)
  (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM) (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀)
  (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly) (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (htI : 0 < tI) (hTm : 0 < Tm)

include hP hbs hle hM hM6 hκ hE₀ ht hn hγ hs hC₁₀ hεf hΛ₀ htI hTm

/-- **The potentials of the outer domains are holomorphic in the outer field**, jointly with the other arguments, with the bound of the outer potentials. -/
theorem StepParts.outerPot_freeOuter_holo (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P) {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : Cubes.IsConn Y) (hQ : Q Y)
    {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} (h₀ : x₀.IsBase G) {𝒪 : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)} (hO : IsOpen 𝒪)
    (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ freeArgs hG 𝒢.S hmw' hC Yt Ys βd t n' γ₀ Tm Bw i (𝒟 Fl p)) :
    AnalyticOnNhd ℂ (fun z => cutStepPot 𝒱 𝒞 O Λ₀ Q aF T f hT w Tb τ Fl p (x₀.ofCoords z) Y 0) 𝒪 ∧
      ∀ z ∈ 𝒪, ‖cutStepPot 𝒱 𝒞 O Λ₀ Q aF T f hT w Tb τ Fl p (x₀.ofCoords z) Y 0‖ ≤
        (E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (5 / 3 * tI) Tm + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂)) * Real.exp (-(4 / 5) * κ * dn Y) := by
  have ht₁ : 0 < 5 / 3 * tI := by positivity
  have h := hP.isArgPotential_zero (𝒱 := 𝒱) hbs hle hM hM6 hκ hE₀ ht hn hγ hs hC₁₀ hεf hΛ₀ ht₁ hTm Fl p hY hQ
  have h0 : (0 : 𝒢.Fld) ∈ SmallFd G (∅ : Set (Bd 𝒢.S n)) (5 / 3 * tI) :=
    ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun μ y => by change ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < _; rwa [norm_zero]⟩
  exact ⟨h.holo x₀ 𝒪 hO h₀ hz 0 h0, fun z hz' => h.norm_le _ (hz z hz') (h₀.ofCoords z) (RepArgs.lieForms_ofCoords z) 0 h0⟩

variable {F₀ : ActNums} {γA CD : ℝ} {ΩA : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))} [Fact (𝒢.S.IsWide ΩA)] (A : ActStep hG rM F₀ hj hmw' hC ΩA γA CD)

/-- **The terms of the inner integral are holomorphic in the outer field** (Core, `thm:step-density`(iii), last clause), jointly with the pair and the other arguments. On an open set `𝒪` of the arguments
the quadruples are admissible, and the outer field is `A₀^out + ζ` with the bounds of `prop:inner-pairs`: `A₀^out` is at most `t₁` near the inner bonds in `X` and `t₂` everywhere, `ζ` at most `r₁` and `r₂`
with `eq:inner-pairs-move`, and the part of the mean in `i𝔤` is at most `η`. -/
theorem StepParts.innerE_freeOuter_holo {Λ X : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hΛ : Λ ⊆ Λ₀) (hSb : Sb ⊆ 𝒢.bs) (hε₂ : 0 ≤ ε₂) (Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)) (p : P)
    {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} (h₀ : x₀.IsBase G) {𝒪 : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)} (hO : IsOpen 𝒪)
    (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ freeArgs hG 𝒢.S hmw' hC Yt Ys βd t n' γ₀ Tm Bw i (𝒟 Fl p))
    -- the quadruples
    {rr CA R T₂ η : ℝ} (hCA : 1 ≤ CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ)) (hCR : CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ) ≤ R) (hR : 1 ≤ R)
    (hadm : ∀ z ∈ 𝒪, ∀ s : ℂ, ‖s‖ ≤ R → WalkFamilies.Admissible A.hD F₀.RW (F₀.dom G γA (T := walkSeq 𝒢.S n mw hmw' hC) n (hM := A.hM) (hR := A.hR)) (A.nearX Sb rr X)
      (WalkFamilies.pt hG x₀.U (mixW hG s ((x₀.ofCoords z).quadCoord hG))))
    -- the outer field
    (hγr : 0 ≤ F₀.γr) (hT₂ : Tm ≤ T₂) {f₀ ζ : RepCoords hG (SequenceAverages.N0 𝒢.S) j → LBond (walkSeq 𝒢.S n mw hmw' hC) → Matrix (Fin N) (Fin N) ℂ} {t₁ t₂ r₁ r₂ Dw : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hsum : ∀ z ∈ 𝒪, A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i) = f₀ z + ζ z)
    (hnear : ∀ z ∈ 𝒪, ∀ b ∈ bdsIn Sb X, ∀ c : LBond (walkSeq 𝒢.S n mw hmw' hC), key 𝒢.S n b = c.1 → ∀ c' ∈ ulpS 𝒢.S mw hmw' hC (bStarO 𝒢.S n \ Sb),
      (walkSeq 𝒢.S n mw hmw' hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < Dw → ‖f₀ z c'‖ ≤ t₁ ∧ ‖ζ z c'‖ ≤ r₁)
    (hall : ∀ z ∈ 𝒪, ∀ c' ∈ ulpS 𝒢.S mw hmw' hC (bStarO 𝒢.S n \ Sb), ‖f₀ z c'‖ ≤ t₂ ∧ ‖ζ z c'‖ ≤ r₂)
    (hf₀ : F₀.meanBd (walkSeq 𝒢.S n mw hmw' hC) CD * (t₁ + Real.exp (-(F₀.δI / 8 * Dw)) * t₂) ≤ 1 / 4 * tI)
    (hmove : F₀.meanBd (walkSeq 𝒢.S n mw hmw' hC) CD * (r₁ + Real.exp (-(F₀.δI / 8 * Dw)) * r₂) ≤ 1 / 12 * tI)
    (him : ∀ z ∈ 𝒪, ∀ b ∈ A.actIn Sb rr X, ∀ c : LBond (walkSeq 𝒢.S n mw hmw' hC), key 𝒢.S n b = c.1 →
      ‖A.localMean Sb rr (WalkFamilies.pt hG x₀.U ((x₀.ofCoords z).quadCoord hG)) (A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) c -
        (A.localMean Sb rr (WalkFamilies.pt hG x₀.U ((x₀.ofCoords z).quadCoord hG)) (A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) c)ᴴ‖ ≤ 2 * η)
    -- the constants of the potentials and of the integral
    {E₁ ε E₃ ε₃ εV' cA Cr : ℝ} (hE₁ : 1 ≤ E₁) (hε : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ ε) (hEε : E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (5 / 3 * tI) Tm ≤ E₁ * ε)
    (hE₃ : 1 ≤ E₃) (hε₃ : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ ε₃) (hEε₃ : E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) (5 / 3 * tI) Tm ≤ E₃ * ε₃)
    (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F₀.δI * (𝒢.S.L : ℝ) ^ 𝒢.S.mM)
    (hs₁ : ε₃ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂) / E₃ + F₀.tailEps (walkSeq 𝒢.S n mw hmw' hC) CD ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) κ rr tI T₂ ≤ εV')
    (hs₂ : (E₃ + 32 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (8 : ℕ) * tI ^ 2) *
      (ε₃ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂) / E₃ + F₀.tailEps (walkSeq 𝒢.S n mw hmw' hC) CD ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) κ rr tI T₂) ≤ E₁ * εV')
    (hc : ActConst F₀ N (Module.finrank ℝ (HS hG)) cA CA Cr) (hη : 0 ≤ η) (hcond : ActCond F₀ 𝒢.S cA CA κ εV' (4 / 3 * tI)) (hθ : thM F₀ N Cr ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) η ≤ 1)
    (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hεH : 2 ^ 11 * epsHm cA E₁ εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) tI (thM F₀ N Cr ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) η) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ))) :
    ∃ hV : IsPot G Λ Sb 𝒪 κ E₁ (ε + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂) / E₁ + F₀.tailEps (walkSeq 𝒢.S n mw hmw' hC) CD ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) κ rr tI T₂) (5 / 3 * tI)
        (A.innerV Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i))
          fun Y z B => cutStepPot 𝒱 𝒞 O Λ₀ Q aF T f hT w Tb τ Fl p (x₀.ofCoords z) Y B),
      A.IsInnerSystem Sb rr X 𝒪 CA tI T₂ η x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) ∧
      AnalyticOnNhd ℂ (fun z => A.innerE Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) htI hV z X) 𝒪 ∧
      ∀ z ∈ 𝒪, ‖A.innerE Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) htI hV z X‖ ≤
        2 ^ 11 * PolymerGrid.C7 * epsHm cA E₁ εV' κ 𝒢.S.L ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) tI (thM F₀ N Cr ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) η) * Real.exp (-(23 / 20 * κ * (scaleGrid 𝒢.S (n + 1)).d X ∅)) := by
  have ht53 : 0 < 5 / 3 * tI := by positivity
  have hSb' : Sb ⊆ bStarO 𝒢.S n := hSb.trans hbs.subset
  have hT0 : 0 ≤ T₂ := hTm.le.trans hT₂
  have hsub : ∀ b ∈ A.actIn Sb rr X, ∀ c : LBond (walkSeq 𝒢.S n mw hmw' hC), key 𝒢.S n b = c.1 → nearSet rr F₀.RW (WalkFamilies.cm c) ⊆ A.nearX Sb rr X :=
    fun b hbX c hc y hy => Or.inr ⟨b, hbX, c, hc, hy⟩
  have hadm₁ : ∀ z ∈ 𝒪, ∀ b ∈ A.actIn Sb rr X, ∀ c : LBond (walkSeq 𝒢.S n mw hmw' hC), key 𝒢.S n b = c.1 →
      WalkFamilies.Admissible A.hD F₀.RW (F₀.dom G γA (T := walkSeq 𝒢.S n mw hmw' hC) n (hM := A.hM) (hR := A.hR)) (nearSet rr F₀.RW (WalkFamilies.cm c))
        (WalkFamilies.pt hG x₀.U ((x₀.ofCoords z).quadCoord hG)) := fun z hz' b hbX c hc => by
    have k := (hadm z hz' 1 (by rwa [norm_one])).mono (hsub b hbX c hc)
    exact Eq.mp (congrArg (fun v => WalkFamilies.Admissible A.hD F₀.RW (F₀.dom G γA (T := walkSeq 𝒢.S n mw hmw' hC) n (hM := A.hM) (hR := A.hR)) (nearSet rr F₀.RW (WalkFamilies.cm c))
      (WalkFamilies.pt hG x₀.U v)) (mixW_one (hG := hG) ((x₀.ofCoords z).quadCoord hG))) k
  have hlif : ∀ z ∈ 𝒪, ∀ c, A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i) c ∈ G.lieC ∧ ‖A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i) c‖ ≤ T₂ := fun z hz' c => by
    rcases lif_cases (N := N) A c with ⟨b, -, h0⟩ | h0
    · rw [h0]
      refine ⟨?_, (RepArgs.norm_freeOuterFd_le hTm.le (hz z hz') b.1 b.2).trans hT₂⟩
      unfold RepArgs.freeOuterFd
      split_ifs
      · exact (hz z hz').2.2.1 _ _ _
      · exact (G.lieCSubmodule hG).zero_mem
    · rw [h0, norm_zero]
      exact ⟨(G.lieCSubmodule hG).zero_mem, hT0⟩
  have hin : A.IsInnerSystem Sb rr X 𝒪 CA tI T₂ η x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) :=
    ⟨hO, h₀.U_mem, fun z _ => RepArgs.analyticAt_quadCoord z, fun z _ => analyticAt_lif A fun b => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (RepArgs.analyticAt_freeOuterFd z) b.1) b.2,
      fun z hz' c => (hlif z hz' c).1, fun z hz' c => (hlif z hz' c).2, fun z hz' s hs' => (hadm z hz' s (hs'.trans hCR)).mono subset_union_left, hadm₁, fun z hz' b hbX c hc => by
        rw [hsum z hz']
        exact A.norm_localMean_third hγr hSb' (hadm₁ z hz' b hbX c hc) ht₁ ht₂ hr₁ hr₂ (hnear z hz' b hbX.1 c hc) (hall z hz') hf₀ hmove, him⟩
  have h1 := hP.isPot (𝒱 := 𝒱) hbs hle hM hM6 hκ hE₀ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb ht53 hTm hε₂ Fl p h₀ hO hz hE₁ hε hEε
  have h3 := hP.isPot (𝒱 := 𝒱) hbs hle hM hM6 hκ hE₀ ht hn hγ hs hC₁₀ hεf hΛ₀ hΛ hSb ht53 hTm hε₂ Fl p h₀ hO hz hE₃ hε₃ hEε₃
  have hV := hin.isPot hγr hSb' hCA h1 (zero_le_one.trans hκ) hκM hE₁ htI.le hT0
  have hV₃ := hin.isPot hγr hSb' hCA h3 (zero_le_one.trans hκ) hκM hE₃ htI.le hT0
  have he₃ : 0 ≤ ε₃ + (𝔫.C₁₀ * E₀ * 𝔫.εf * ((R₀.L : ℝ) ^ mM) ^ 𝔫.q + ε₂) / E₃ + F₀.tailEps (walkSeq 𝒢.S n mw hmw' hC) CD ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) κ rr tI T₂ := by
    have k1 : 0 ≤ ε₃ := le_trans (by positivity) hε₃
    have k2 := A.tailEps_nonneg (κ := κ) (r := rr) hγr hSb' (pow_nonneg (Nat.cast_nonneg 𝒢.S.L) 𝒢.S.mM) htI.le hT0
    positivity
  exact ⟨hV, hin, hin.innerE_holo hγr hSb' hc htI hη hV hcond (fun μ k1 k2 => FluctData.shiftBd_of_isPot hG _ hV₃ hj.le hM6 hκ he₃ hs₁ hs₂ k1 k2) hθ hκ₂ hεH⟩

end Step

section Value

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι}
  {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
  {Sb Bw : Set (Bd 𝒢.S n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))}
  {An : Finset (Site (SequenceAverages.N0 𝒢.S))} {Yt Ys : Set 𝒢.Tr} {i : Fin j}
  {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {βd t n' γ₀ Tm tI ε₂ : ℝ}

variable {F₀ : ActNums} {γA CD : ℝ} {ΩA : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))} [Fact (𝒢.S.IsWide ΩA)] {A : ActStep hG rM F₀ hj hmw' hC ΩA γA CD}

omit [CompactSpace G.carrier] in
/-- **The term of the inner integral of a step is the value of the term with a free outer field at `A^out = σ(r, h)`.** -/
theorem innerSysE_eq_freeOuter {g ϑ : ℝ} {Sc Tc : Set (Bd 𝒢.S n)} {Λ X : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {rr CA T₂ T₂' η η' E₁ ε εV' : ℝ} {𝒟' : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)}
    (hle : G.carrier ≤ G.complexified) (hRX : 32 * 𝒢.S.L ≤ F₀.RX + 9) (hγr : 0 ≤ F₀.γr) (hSb : Sb ⊆ bStarO 𝒢.S n) (hCA : 1 ≤ CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ)) (htI : 0 < tI)
    {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {p : P} {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} {𝒪 𝒪' : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)}
    -- the system of the step
    (h : InnerSys A Sb g ϑ Sc Tc Bw i X rr CA tI T₂ η κ E₁ ε εV' Λ
      (cutStepPot 𝒱 𝒞 O Λ₀ Q (fun Fl Y x => x.cutOuterFd hG hmw' hC g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) T f hT w Tb τ) 𝒟' htI Fl p x₀ 𝒪) (hb : x₀.IsBase G)
    {z : RepCoords hG (SequenceAverages.N0 𝒢.S) j} (hz : z ∈ 𝒪) (ha : ∀ μ y, (x₀.ofCoords z).outerFd hG hmw' hC g ϑ Sc Tc Bw i Fl μ y ∈ G.lieC)
    (hτ : τ Fl p (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)) = τ Fl p (x₀.ofCoords z))
    -- the system with a free outer field
    (h' : A.IsInnerSystem Sb rr X 𝒪' CA tI T₂' η' x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)))
    (hV : IsPot G Λ Sb 𝒪' κ E₁ ε (5 / 3 * tI)
      (A.innerV Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i))
        fun Y z B => cutStepPot 𝒱 𝒞 O Λ₀ Q (fun _ Y x => x.freeOuterFd hmw' hC Bw (S₀ 𝒢.S n 𝒢.bs Y) i) T f hT w Tb τ Fl p (x₀.ofCoords z) Y B))
    (hz' : RepCoords.withOuter hmw' hC Bw i z _ ha ∈ 𝒪') :
    innerSysE htI Fl p x₀ 𝒪 h z = A.innerE Sb rr X x₀.U (fun z => (x₀.ofCoords z).quadCoord hG) (fun z => A.lif ((x₀.ofCoords z).freeOuterFd hmw' hC Bw Set.univ i)) htI hV
      (RepCoords.withOuter hmw' hC Bw i z _ ha) X := by
  have e : (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)).freeOuterFd hmw' hC Bw Set.univ i = (x₀.ofCoords z).outerFd hG hmw' hC g ϑ Sc Tc Bw i Fl :=
    (freeOuterFd_withOuter hj.le fun b hb => ite_eq_right hb).trans (funext fun μ => funext fun y => ite_eq_left (Set.mem_univ _))
  have hq : ∀ (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (h' : Fin j → Form1 N (SequenceAverages.N0 𝒢.S)),
      RepArgs.quad (T := walkSeq 𝒢.S n mw hmw' hC) { x with h := h' } = RepArgs.quad (T := walkSeq 𝒢.S n mw hmw' hC) x := fun _ _ => rfl
  have hq' : RepArgs.quad (T := walkSeq 𝒢.S n mw hmw' hC) (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)) = RepArgs.quad (T := walkSeq 𝒢.S n mw hmw' hC) (x₀.ofCoords z) :=
    hq (x₀.ofCoords z) (x₀.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)).h
  have hp := (RepArgs.pt_quadCoord (T := walkSeq 𝒢.S n mw hmw' hC) hG hle (hb.ofCoords (RepCoords.withOuter hmw' hC Bw i z _ ha)) (RepArgs.lieForms_ofCoords _)).trans hq'
  exact innerSysE_eq_innerE hle hRX hγr hSb hCA htI h hb hz h' subset_rfl hV hz' hp (fun c _ => congrFun (congrArg A.lif e) c)
    fun Y _ _ B _ => cutStepPot_withOuter 𝒱 𝒞 O Λ₀ Q T f hT w Tb τ Bw i Fl p ha hτ Y B

end Value

end CoreLean.WilsonLoop

end
