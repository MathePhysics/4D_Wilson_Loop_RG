module

public import CoreLean.WilsonLoop.Core.StepRegionMap
public import CoreLean.LABgCons

@[expose] public section

/-!
# The localised action of a step on an inner region

Core, `prop:localised-action`, in the proof of `thm:step-density` (`BALABAN_CORE.tex`): the potentials of the localised action at the background are the same for a step and for the step on an
inner region, on the domains well inside the region.

* `LAFamily.Vb_transport`: the potentials at the background under a grid map which carries one background to the other.
* `LAFamily.Vb_onRegion`: the potentials of the step on the region at a field on the bonds of the region are those of the whole step. The proposition gives both as values of the potential of
  the pairs at the background, and the transport under the identity of the lattice compares them.
* `LAFamily.Vb_congr`: the potential of the whole step reads the field on the bonds of the domain only.
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq
open WalkFamilies.ActStep GridMaps

section General

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm a₀v a₁v B₃ εBF cloc ε₀ : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
  {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} (𝒱 : LAFamily 𝔫 ε₀ hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc k n mM ρ α₀ α₁ E₀) {εf : ℝ} (hε : 0 < εf) (hε' : εf ≤ ε₀)
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀}

include hε hε' in
/-- **The potentials of the localised action at the background are transported under a grid map which carries one background to the other**: both are values of the potential of the pairs
(`prop:localised-action`(ii), the transport and the value at the background). -/
theorem _root_.CoreLean.WalkFamilies.LAFamily.Vb_transport (hg : 𝒞'.g = 𝒞.g) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) (hQ : 𝒢'.Q.Br = 𝒢.Q.Br)
    {Br : ℝ} (hBr : 1 ≤ Br) (hBQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hrad : LocRadii R₀.L ((R₀.L : ℝ) ^ mM) Br α₀ α₁ 𝔫.csp 𝔫.C₁₈ a₀ a₁)
    {Z Y : Set 𝒢.Tr} {Z' Y' : Set 𝒢'.Tr} (hZ : 𝒢.ZCond Z) (hZ' : 𝒢'.ZCond Z') (hY : 𝒢.YIn Y Z) (hY' : 𝒢'.YIn Y' Z')
    (τ : GridMap 𝒢.S 𝒢'.S n (fineSet 𝒢.S Z)) (hτ : τ.σ = 1) (hZZ : MapsOnto 𝒢 𝒢' τ Z Z') (hYY : MapsOnto 𝒢 𝒢' τ Y Y') (hT : TermsCorr 𝒢 𝒢' 𝒞 𝒞' τ Y) (hq : PairCorr 𝒢 𝒢' τ (𝒢.bg Z) (𝒢'.bg Z'))
    {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {K : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (hrep : 𝒢.StepRep Br hBr Z a₀ a₁ (𝒢.bg Z) U 0 K ψ p) (ha : PairArgs 𝒢.OD 𝒞.T Y (𝒢.bg Z) U)
    {U' : SupportedConfig 𝒢'.S (fineSet 𝒢'.S Z') N} {K' : Form2 N (SequenceAverages.N0 𝒢'.S)} {ψ' : Form0 N (SequenceAverages.N0 𝒢'.S)} {p' : Form1 N (SequenceAverages.N0 𝒢'.S)}
    (hrep' : 𝒢'.StepRep Br hBr Z' a₀ a₁ (𝒢'.bg Z') U' 0 K' ψ' p') (ha' : PairArgs 𝒢'.OD 𝒞'.T Y' (𝒢'.bg Z') U') (hU : ∀ U'', RealCorr 𝒢 𝒢' τ U U'' → U'' = U')
    {A : 𝒢.Fld} {A' : 𝒢'.Fld} (hA : 𝒢.IsRealField 𝒞.g εf A) (hA' : 𝒢'.IsRealField 𝒞'.g εf A') (hAA : FieldCorr 𝒢 𝒢' τ Y A A') : (𝒱.Vb 𝒢' 𝒞' Y').V A' = (𝒱.Vb 𝒢 𝒞 Y).V A := by
  have c := (𝒱.clauses εf hε hε' 𝒢).2.2.1 𝒞 Br hBr hBQ a₀ a₁ hrad Z hZ Y hY
  have c' := (𝒱.clauses εf hε hε' 𝒢').2.2.1 𝒞' Br hBr (hBQ.trans_eq hQ.symm) a₀ a₁ hrad Z' hZ' Y' hY'
  have e1 := (c.1 _ U 0 K ψ p hrep ha A hA.1).2.2.2 𝒢' 𝒞' hg hβ hQ τ Z' Y' (Or.inl hτ) hZ' hY' hZZ hYY hT (𝒢'.bg Z') hq (fun U'' h => (hU U'' h).symm ▸ ha') A' hA'.1 hAA
  have r1 : restrictPairTo 𝒢.S Z Y (𝒢.bg Z) = 𝒢.bg Y := restrictPairTo_currentPair hG (Set.subset_union_left.trans hY.2) _
  have r2 : restrictPairTo 𝒢'.S Z' Y' (𝒢'.bg Z') = 𝒢'.bg Y' := restrictPairTo_currentPair hG (Set.subset_union_left.trans hY'.2) _
  exact (c'.2.2 U' K' ψ' p' hrep' ha' A' hA').symm.trans ((congrArg (fun q => (𝒱.Vp 𝒢' 𝒞' Y' q).V A') r2).symm.trans (e1.trans ((congrArg (fun q => (𝒱.Vp 𝒢 𝒞 Y q).V A) r1).trans (c.2.2 U K ψ p hrep ha A hA))))

include hε hε' in
/-- **The potentials of the localised action read the field on the bonds of the domain.** -/
theorem _root_.CoreLean.WalkFamilies.LAFamily.Vb_congr (ha : BgArgs 𝒢.OD 𝒞.T 𝒢.D.U) {Y : Set 𝒢.Tr} (hY : 𝒢.YMeets Y) {A A' : 𝒢.Fld} (hA : 𝒢.IsRealField 𝒞.g εf A) (hA' : 𝒢.IsRealField 𝒞.g εf A')
    (h : 𝒢.AgreeOn Y A A') : (𝒱.Vb 𝒢 𝒞 Y).V A = (𝒱.Vb 𝒢 𝒞 Y).V A' :=
  (((𝒱.clauses εf hε hε' 𝒢).1 𝒞 ha).2.2 Y hY A hA).2 A' hA' h |>.1

end General

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L}
  {C : CubeSystem} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R} {r : ℝ} {hr : G.IsLogRadius r}
  {eM₁ R₂ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {W : D.Support eM₁ heM₁ R₂} {ν : SettingNumbers}
  {κ mm a₀v a₁v B₃ εBF cloc ε₁ : ℝ} {V : Data G C.toScales} {n : ℕ} {ΩD : Set (Tor (ellT C.L C.mT))}
  {hst : W.IsStepSupport hr hG a₀v a₁v B₃ εBF cloc V ε₁ n ν.mc ν.mw ν.RW ΩD} {hL : C.L = R₀.L} {Q : PairSetting hG D.toSeqDom} {hQ : Q.HasNumbers P₀ ν κ}
  {OD : OldTermData D.toSeqDom n} {hNt : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ mm} OD.Nt} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {ε₀ : ℝ} {Λ : Set (Tor (ellT C.L C.mT))}
  {hin : IsInner D.toSeqDom n Λ} {𝒞 : StepCouplings ρ ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) α₀ α₁ E₀} {𝒞' : StepCouplings ρ (hst.toStepGeometry hL Q hQ OD hNt) α₀ α₁ E₀}
  (𝒱 : LAFamily 𝔫 ε₀ hG R₀ P₀ ν κ mm a₀v a₁v B₃ εBF cloc C.k n C.eM ρ α₀ α₁ E₀) {εf : ℝ} (hε : 0 < εf) (hε' : εf ≤ ε₀)

include hε hε' in
/-- **The potentials of the localised action on an inner region** are those of the whole step, at the domains well inside the region and at the fields on its bonds. -/
theorem _root_.CoreLean.WalkFamilies.LAFamily.Vb_onRegion (hg : 𝒞'.g = 𝒞.g) (hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒞'.β j = 𝒞.β j) {E : (j : ℕ) → (hj : j ≤ C.k) → RegularFamily N (C.pi j hj) (C.cells j hj)}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (𝒞.T j).E = regularTermFamily D E j) (hT' : ∀ j, 1 ≤ j → j ≤ n → (𝒞'.T j).E = regularTermFamily D E j)
    {Br : ℝ} (hBr : 1 ≤ Br) (hBQ : Br ≤ Q.Br) {a₀ a₁ : ℝ} (hrad : LocRadii R₀.L ((R₀.L : ℝ) ^ C.eM) Br α₀ α₁ 𝔫.csp 𝔫.C₁₈ a₀ a₁)
    {Z Y : Set (Tor (ellT C.L C.mT))} (hZ : ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).ZCond Z) (hZ' : (hst.toStepGeometry hL Q hQ OD hNt).ZCond Z)
    (hY : ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).YIn Y Z)
    {U : SupportedConfig D.toSeqDom (fineSet D.toSeqDom Z) N} {K : Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)} {p : Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (hrep : ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).StepRep Br hBr Z a₀ a₁ (((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).bg Z) U 0 K ψ p)
    (ha : PairArgs OD 𝒞.T Y (((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).bg Z) U) (ha' : PairArgs OD 𝒞'.T Y ((hst.toStepGeometry hL Q hQ OD hNt).bg Z) U)
    {A : Fd N D.toSeqDom n} (hA : ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin).IsRealField 𝒞.g εf A) (hA' : (hst.toStepGeometry hL Q hQ OD hNt).IsRealField 𝒞'.g εf A) :
    (𝒱.Vb (hst.toStepGeometry hL Q hQ OD hNt) 𝒞' Y).V A = (𝒱.Vb ((hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) 𝒞 Y).V A := by
  exact 𝒱.Vb_transport hε hε' (𝒢 := (hst.toStepGeometry hL Q hQ OD hNt).onRegion Λ hin) (𝒢' := hst.toStepGeometry hL Q hQ OD hNt) hg hβ rfl hBr hBQ hrad hZ hZ' hY hY (idGridMap D D n _) rfl
    (Set.image_id' _) (Set.image_id' _) (termsCorr_idGridMap hT hT' _ _) (fun _ _ _ _ => ⟨rfl, rfl⟩) hrep ha ⟨hrep.rep, hrep.boxes, hrep.div, hrep.skew⟩ ha'
    (fun U'' hU => funext fun b => hU b.val.1 b.val.2 b.property b.property) hA hA'
    fun μ y y' _ _ hyy => congrArg (A μ) (RetainedUnit.ups_injective' _ _ _ n (hst.toStepGeometry hL Q hQ OD hNt).step.lt_k.le hyy).symm

end WilsonLoop

end CoreLean

end
