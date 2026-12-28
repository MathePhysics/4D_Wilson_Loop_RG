module

public import CoreLean.WilsonLoop.Core.BoundaryPotentials
public import CoreLean.WilsonLoop.Core.WeightedPotentials
public import CoreLean.WilsonLoop.Core.LayerArgPotentials
public import CoreLean.WilsonLoop.Core.StepPolymers

@[expose] public section

/-!
# The potentials of a step do not depend on the background of the step

Core, `def:other-terms`: the boundary terms are functions of the pair. The potentials of a step are formed with the objects `StepObjs` of the step at a background, and
with the potentials of `prop:localised-action` in the setting with this background. Of the objects they read the walks and the sets of bonds of the coordinates only, and
these are the same for all backgrounds.

* `rangedField_congr_objs`: the field of the walks, for the objects at two backgrounds.
* `layerPot_congr_objs`, `weightedPot_congr_objs`, `boundaryPot_congr_objs`: the potentials of the old terms and of the weight.
* `isRealField_withBg`: the real functions.
* `layerArgPot_withBg`, `secondArgPot_withBg`: the potentials of the localised action.
* `detPolymer_withBg`: the terms of the determinant.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

section Objs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q Q' : PairSetting hG S}
  {U U' : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ γ' B' κp' c₁₂' C₁₉' αb' C₁₇' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]

/-- **The field of the walks is the same for the objects at two backgrounds.** -/
theorem rangedField_congr_objs (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (O' : StepObjs hG rM F hj hmw' hC ΩD Q' U' γ' B' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇') : rangedField O' = rangedField O := by
  have hc : O'.σ.cset = O.σ.cset := Finset.ext fun c => (O'.σ_c c).trans (O.σ_c c).symm
  have hb : O'.σ.bset = O.σ.bset := Finset.ext fun b => (O'.σ_b b).trans (O.σ_b b).symm
  have key : ∀ {cs cs' : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)} {bs bs' : Finset (Fin 4 × FineL (hS S) S.mT S.k n)}, cs' = cs → bs' = bs → ∀ q g A X Z p,
      rangedFieldOf (hmw' := hmw') (hC := hC) hG rM F a₃ a₅ O.heM O.hD cs' bs' q g A X Z p = rangedFieldOf hG rM F a₃ a₅ O.heM O.hD cs bs q g A X Z p := by
    rintro _ _ _ _ rfl rfl q g A X Z p
    rfl
  funext q g A X Z p
  unfold rangedField
  exact key hc hb q g A X Z p

variable (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  (O' : StepObjs hG rM F hj hmw' hC ΩD Q' U' γ' B' κp' c₁₂' C₁₉' a₃ a₅ αb' C₁₇') (q : Quad (WalkFamilies.walkSeq S n mw hmw' hC) N) (g : ℝ)
  (A : Form1 N (nn (hS S) S.mT S.k n)) (Y : Finset (scaleGrid S n).Idx)

/-- **The potentials of constituents** at the objects of two backgrounds. -/
theorem constituentPot_congr_objs {ι : Type*} (T : Finset ι) (c : ι → StepConstituent N S n) : constituentPot O' q g A T c Y = constituentPot O q g A T c Y := by
  unfold constituentPot StepConstituent.fn
  rw [rangedField_congr_objs O O']

/-- **The potentials of the old `𝐑`-terms** at the objects of two backgrounds. -/
theorem layerPot_congr_objs (T : Finset (FinerIdx hj.le)) (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) : layerPot O' q g A T Φ hT Y = layerPot O q g A T Φ hT Y :=
  constituentPot_congr_objs O O' q g A Y _ _

/-- **The potentials of the weight** at the objects of two backgrounds. -/
theorem weightedPot_congr_objs (w : Site (SequenceAverages.N0 S) → ℝ) : weightedPot O' q g A w Y = weightedPot O q g A w Y :=
  layerPot_congr_objs O O' q g A Y _ _ _

/-- **The potentials of the old boundary and relic terms** at the objects of two backgrounds. -/
theorem boundaryPot_congr_objs {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le) : boundaryPot O' q g A T τ Y = boundaryPot O q g A T τ Y := by
  unfold boundaryPot reachCauchyPot reachPot ReachConstituent.fn
  rw [rangedField_congr_objs O O']

end Objs

section Background

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  (D : StepData hG 𝒢.S aV0 aV1 B₃ εBF 𝒢.W) (hD : B₃ * D.ε₁ ≤ cloc) (Y : Set 𝒢.Tr) (a : RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld)
  (x : RepArgs N (SequenceAverages.N0 𝒢.S) j) (B : 𝒢.Fld)

/-- The real functions of the setting are the same for all backgrounds. -/
theorem isRealField_withBg {g εf : ℝ} {A : 𝒢.Fld} (h : 𝒢.IsRealField g εf A) : (𝒢.withBg D hD).IsRealField g εf A :=
  ⟨{ supp := h.1.supp, lieC := h.1.lieC, small := h.1.small }, h.2⟩

/-- **The potentials of the localised action as functions of the arguments do not depend on the background of the setting.** -/
theorem layerArgPot_withBg (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) :
    layerArgPot (𝒢 := 𝒢.withBg D hD) 𝒱 (𝒞.withBg D hD) Y a x B = layerArgPot 𝒱 𝒞 Y a x B :=
  (𝒱.clauses 𝒢).2.2.2.2.2.2.2.2 D hD 𝒞 Y _ _

/-- **The potentials of the second family do not depend on the background of the setting.** -/
theorem secondArgPot_withBg (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ 1) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE : 0 < E₀) :
    secondArgPot (𝒢 := 𝒢.withBg D hD) 𝒱 (𝒞.withBg D hD) hE Y a x B = secondArgPot 𝒱 𝒞 hE Y a x B := by
  have h := (𝒱.clauses 𝒢).2.2.2.2.2.2.2.2 D hD
  unfold secondArgPot secondPairPot
  exact congrArg₂ (fun u v : ℂ => ((E₀ / 2 : ℝ) : ℂ) * (u - v)) (h (unitCouplings 𝒞 hE) Y _ _) (h (negUnitCouplings 𝒞 hE) Y _ _)

/-- **The terms `𝖤^d(W)` of a step** are the values of one function, formed with the walks of a reference background, at the quadruple of the background of the step. -/
theorem detPolymer_withBg {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 (𝒢.withBg D hD) (𝒞.withBg D hD)) {Br : ℝ} (hBr : 1 ≤ Br)
    (W : Finset (scaleGrid 𝒢.S (n + 1)).Idx) :
    X'.detPolymer hBr W =
      WalkFamilies.Ed hG (X.pset Br hBr).hmn (X.det Br hBr).ω (X.det Br hBr).K (X.det Br hBr).Sset ((X.pset Br hBr).cen (X.gs W)) X'.qBg := rfl

end Background

end CoreLean.WilsonLoop

end
