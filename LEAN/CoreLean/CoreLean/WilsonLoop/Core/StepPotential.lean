module

public import CoreLean.WilsonLoop.Core.ObjsIndependence
public import CoreLean.WilsonLoop.Core.OldPotentialsAtBackground
public import CoreLean.WilsonLoop.Core.PotentialsAtBackground
public import CoreLean.WilsonLoop.Core.InnerExponent

@[expose] public section

/-!
# The potential of a step as one function of the arguments

Core, `prop:boundary-potentials-pairs` and the proof of `lem:step-term`: the potentials of the exponent of a step are those of the localised action for the sum of the two families of regular terms,
of the old `𝐑`-terms, of the weight, and of the old boundary and relic terms. `stepArgPot` is their sum as a function of the arguments, formed with the setting of one
reference background and the objects of the step there; it is a potential of the arguments (`isArgPotential_stepArgPot`), and `stepArgPot_ofBackground` gives its value at the arguments of every background: it is the potential of the
exponent of the step at this background.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

section Boundary

variable {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]

/-- **The potentials of boundary terms do not change if constants are added to their functions.** -/
theorem boundaryPot_withΦ_sub (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le) {Φ : ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ i, FormReads (τ i).dom (Φ i)) (hΦ : ∀ i, ∃ z : ℂ, ∀ H, Φ i H = (τ i).Φ H - z) (Y : Finset (scaleGrid S n).Idx) :
    boundaryPot O q g A T (fun i => (τ i).withΦ (Φ i) (hr i)) Y = boundaryPot O q g A T τ Y := by
  have h1 : ∀ (i : ι) (ζ : Site (SequenceAverages.N0 S) → ℝ), cauchyConstituent (Φ i) ζ = cauchyConstituent (τ i).Φ ζ := fun i ζ => by
    obtain ⟨z, hz⟩ := hΦ i
    rw [funext hz]
    exact funext fun H => cauchyConstituent_sub_const _ _ _ _
  have h2 : ∀ (i : ι) (c : Fin 4 → Fin (StepCubes.stepQ S n)),
      (((τ i).withΦ (Φ i) (hr i)).reachTerm).constituent (mem_stepSupp hj.le) c = ((τ i).reachTerm).constituent (mem_stepSupp hj.le) c := fun i c => by
    have h3 := h1 i (StepCubes.stepZeta S n c)
    unfold ReachTerm.constituent BoundaryTerm.reachTerm BoundaryTerm.withΦ
    congr 1
  unfold boundaryPot reachCauchyPot
  exact congrArg (fun v => reachPot O q g A (T.sigma fun i => stepActive S n (τ i).nat) v Y) (funext fun c => h2 c.1 c.2)

end Boundary

section Step

variable {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ γ' Bv' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}

/-- **The potential of a step as a function of the arguments** `x` and of the inner field `B`: the sum of the potentials of the localised action, the old
`𝐑`-terms, the weight, and the old boundary and relic terms, at the field `B + a_Y(x)`. -/
def stepArgPot (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld)
    (T : Finset (FinerIdx hj.le)) (f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (w : Site (SequenceAverages.N0 𝒢.S) → ℝ) {ι : Type*} (Tb : Finset ι)
    (τ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le) (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (Y : Finset (scaleGrid 𝒢.S n).Idx)
    (B : 𝒢.Fld) : ℂ :=
  (if Meets Λ₀ Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B else 0) +
    (layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) T
        (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
        (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y +
      weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) w Y +
      boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) Tb (τ x) Y)

/-- **The potential of a step is a potential of the arguments** if its four parts are; the localised action is needed for the domains which meet
`Λ₀` only. -/
theorem isArgPotential_stepArgPot {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {ι : Type*} {Tb : Finset ι}
    {τ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le} {Y : Finset (scaleGrid 𝒢.S n).Idx}
    {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {An : Finset (Site (SequenceAverages.N0 𝒢.S))}
    {fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {Rs : Set (Bd 𝒢.S n)} {t b₁ b₃ b₄ b₅ : ℝ} (hb₁ : 0 ≤ b₁)
    (h₁ : Meets Λ₀ Y → IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t (layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y)) b₁)
    (h₃ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) T
      (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃)
    (h₄ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t
      (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) w Y) b₄)
    (h₅ : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t
      (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) Tb (τ x) Y) b₅) :
    IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t (fun x B => stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ x Y B) (b₁ + (b₃ + b₄ + b₅)) := by
  have h0 : IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 Rs t (fun x B => if Meets Λ₀ Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B else 0) b₁ := by
    by_cases hm : Meets Λ₀ Y
    · rw [show (fun x B => if Meets Λ₀ Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B else 0) = fun x B => layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B from
        funext fun x => funext fun B => ite_eq_left hm]
      exact h₁ hm
    · rw [show (fun x B => if Meets Λ₀ Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B else 0) = fun _ _ => 0 from funext fun x => funext fun B => ite_eq_right hm]
      exact (IsArgPotential.zero hG Y₀ D₀ Rb An fl 𝒟 Rs t).mono subset_rfl hb₁
  exact h0.add ((h₃.add h₄).add h₅)

variable (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD : B₃ * D.ε₁ ≤ cloc)

/-- **The potential of a step at the arguments of a background** is the potential of the exponent of the step at this background, at every real field `A` which agrees on
`Y` with the field of the arguments. The function `stepArgPot` is formed with a fixed reference background; `D` is the background of the step. -/
theorem stepArgPot_ofBackground (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    (O' : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q D.U γ' Bv' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇') {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld} {T : Finset (FinerIdx hj.le)}
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {ι : Type*} {Tb : Finset ι} {τ : ι → BoundaryTerm N 𝒢.S n hj.le}
    {Φ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → Form1 N (SequenceAverages.N0 𝒢.S) → ℂ} (hr : ∀ x i, FormReads (τ i).dom (Φ x i))
    {h : Fin j → Form1 N (SequenceAverages.N0 𝒢.S)} {Y : Finset (scaleGrid 𝒢.S n).Idx} {A B : 𝒢.Fld}
    (hΦ : ∀ i, ∃ z : ℂ, ∀ H, Φ (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) i H = (τ i).Φ H - z)
    (h3L : 3 * 𝒢.S.L ≤ 𝒢.S.L ^ mw) (hR8 : 8 ≤ 𝒢.S.R) (hlev : ∀ l, 4 * hS 𝒢.S + 4 ≤ nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k l)
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hargs : BgArgs 𝒢.OD 𝒞.T D.U) (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ)
    (h1 : 𝒢.IsRealField 𝒞.g 𝔫.εf (B + a Y (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h))) (h2 : 𝒢.IsRealField 𝒞.g 𝔫.εf A)
    (hag : 𝒢.AgreeOn (gset 𝒢.S n Y) (B + a Y (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h)) A) :
    stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb (fun x i => (τ i).withΦ (Φ x i) (hr x i)) (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) Y B =
      (if Meets Λ₀ Y then bgPotential 𝒱 (𝒢.withBg D hD) (𝒞.withBg D hD) Y A else 0) +
        (finerPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g A D.U T f hT Y +
          weightedPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g A w Y +
          boundaryPot O' (Quad.move D.U (bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) D.U)) 𝒞.g A Tb τ Y) := by
  have hn := 𝒢.step.lt_k.le
  have e1 := (layerPot_ofBackground (O := O) (g := 𝒞.g) (U := D.U) (h := h) h3L hR8 hlev hag hT).trans
    (layerPot_congr_objs O' O _ 𝒞.g A Y T _ _)
  have e2 := (weightedPot_ofBackground (O := O) (g := 𝒞.g) (U := D.U) (h := h) h3L hR8 hlev hag w).trans (weightedPot_congr_objs O' O _ 𝒞.g A Y w)
  have e3 := ((boundaryPot_ofBackground (O := O) (g := 𝒞.g) (U := D.U) (h := h) h3L hR8 hlev hag Tb
    (fun i => (τ i).withΦ (Φ (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) i) (hr _ i))).trans
      (boundaryPot_withΦ_sub O _ 𝒞.g A Tb τ (hr _) hΦ Y)).trans (boundaryPot_congr_objs O' O _ 𝒞.g A Y Tb τ)
  have e0 : (if Meets Λ₀ Y then layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) (RepArgs.ofBackground hG (PairConcrete.aC 𝒢.S) D.U h) B else 0) =
      if Meets Λ₀ Y then bgPotential 𝒱 (𝒢.withBg D hD) (𝒞.withBg D hD) Y A else 0 := by
    by_cases hm : Meets Λ₀ Y
    · have hY : 𝒢.YMeets (gset 𝒢.S n Y) := yMeets_gset hn hΛ₀ hm
      rw [ite_eq_left hm, ite_eq_left hm]
      exact (layerArgPot_withBg D hD _ (a Y) _ B 𝒱 𝒞).symm.trans
        (layerArgPot_ofBackground (𝒢 := 𝒢.withBg D hD) (a := a Y) 𝒱 (𝒞 := 𝒞.withBg D hD) hbs hargs hY (isRealField_withBg D hD h1) (isRealField_withBg D hD h2) hag)
    · rw [ite_eq_right hm, ite_eq_right hm]
  unfold stepArgPot
  refine (congrArg₂ (· + ·) e0 (congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) e3)).trans ?_
  rw [finerPot_eq_layerPot]

end Step

end CoreLean.WilsonLoop

end
