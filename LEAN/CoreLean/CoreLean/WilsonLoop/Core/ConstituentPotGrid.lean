module

public import CoreLean.StepActGridSet
public import CoreLean.WilsonLoop.Core.RangedFieldGrid
public import CoreLean.WilsonLoop.Core.RangedTransport
public import CoreLean.WilsonLoop.Core.ConstituentPotTransform

@[expose] public section

/-!
# The potentials of the constituents under a grid map

Core (`BALABAN_CORE.tex`), the step on the grid maps of the proof of `prop:r-potentials-pairs`: the grid map carries the cubes of `π_n`
and their adjacency, and the fields with parameters which vanish outside `Y` (`StepGrid.rangedField_carried`); so the functions of
corresponding constituents agree, and with them the potentials (`rangedPotential_transport`).

* `StepGrid.cubeMap`: the index map of the cubes of `π_n`; `StepGrid.gctr_cubeφ`: the centres of the images.
* `StepGrid.constituentPot_transport`: the potentials of `Y` and of its image.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages LatticePaths WalkLocal
  BlockFormDirichlet PairConcrete RemainderLocal ParamExp WalkFamilies WalkBridge RetainedSmallField RetainedUnit GridMaps GridMaps.WGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums}
  {mw : ℕ} {hmw : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {hj : n < 𝒢.S.k}
  {hmw' : mw ≤ (oldSeq 𝒢'.S n).mM} {hC' : RetainedBaseCells (oldSeq 𝒢'.S n) mw} {hj' : n < 𝒢'.S.k}
  {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).L (WalkFamilies.walkSeq 𝒢.S n mw hmw hC).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw hC ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {ΩD' : Set (Tor (ellT (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').L (WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC').mT))} [Fact (𝒢'.S.IsWide ΩD')] {O' : StepObjs hG rM F hj' hmw' hC' ΩD' 𝒢'.Q 𝒢'.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {Z : Set 𝒢.Tr} {Z' : Set 𝒢'.Tr}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw hC
set_option hygiene false in
local notation "TT'" => WalkFamilies.walkSeq 𝒢'.S n mw hmw' hC'
/-- **The index map of the cubes of `π_n`** with centres near `Z`. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.cubeMap (D : StepGrid 𝒢 𝒢' O O' Z Z') :
    CubeMap (cubeφ D.τ n) (cubeS 𝒢.S (nearZ 𝒢.S n Z) n) := by
  have h := cubeIso D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj 𝒢.wide 𝒢'.wide (Nat.le_succ n)
  exact ⟨h.injOn, fun a ha b hb => h.adj_iff ha hb⟩

/-- The centre of the image of a cube is the image of its centre. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.gctr_cubeφ (D : StepGrid 𝒢 𝒢' O O' Z Z') {c : (scaleGrid 𝒢.S n).Idx}
    (hc : c ∈ cubeS 𝒢.S (nearZ 𝒢.S n Z) n) : gctr 𝒢'.S n (cubeφ D.τ n c) = D.W.cellMap (gctr 𝒢.S n c) := by
  have h1 := ref_cubeφ D.τ D.W.hk (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢') hj (Nat.le_succ n) hc
  have h2 := ef_refSite 𝒢'.S n (cubeφ D.τ n c)
  have h3 : refSite (N := SequenceAverages.N0 𝒢'.S) 𝒢'.S.L 𝒢'.S.mM n (cubeφ D.τ n c) =
      refSite (N := SequenceAverages.N0 𝒢'.S) 𝒢.S.L 𝒢.S.mM n (cubeφ D.τ n c) :=
    congrArg₂ (fun l m => refSite (N := SequenceAverages.N0 𝒢'.S) l m n (cubeφ D.τ n c)) (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢')
  rw [← crd_gctr 𝒢.S n c] at h1
  exact h2.symm.trans (congrArg 𝒢'.S.ef (h3.trans h1))

/-- **The potentials of the constituents under a grid map** (see the module documentation). The constituents `c_i` with centres in `Y`
correspond to the constituents `c'_{e(i)}` with centres in the image of `Y`; their centres and their sets are carried; the functions
agree at the fields with parameters in `Y` and the fields which are carried from them. -/
theorem _root_.CoreLean.RetainedUnit.StepGrid.constituentPot_transport (D : StepGrid 𝒢 𝒢' O O' Z Z') {cΓ : ℝ} (hW : D.WalksCorr cΓ)
    (hZ : 𝒢.ZCond Z) (h27 : 27 ≤ 𝒢.S.R) (h27' : 27 ≤ 𝒢'.S.R) (hγ : 0 ≤ γ) (hcc : F.ccube ≤ 1 / 256) (hκ : 0 < κp) (hC₁₉ : 0 ≤ C₁₉)
    (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (hmn' : 𝒢'.S.mM + n ≤ (TT').mT + (TT').k)
    {Y : Finset (scaleGrid 𝒢.S n).Idx} (hY : Y ⊆ cubeS 𝒢.S (nearZ 𝒢.S n Z) n) (hR : YRegion D.W (wcells 𝒢.S n mw hmw hC Y))
    {U₁ : Config N (SequenceAverages.N0 (TT))}
    {v₁ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))}
    {U' : Config N (SequenceAverages.N0 (TT'))}
    {v' : Form1 N (SequenceAverages.N0 (TT')) × Form2 N (SequenceAverages.N0 (TT')) × Form0 N (SequenceAverages.N0 (TT')) ×
      Form1 N (SequenceAverages.N0 (TT'))} {g : ℝ} {A : Form1 N (nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n)}
    (hΦ : D.W.QuadCorr (gset 𝒢.S n Y) (Quad.move U₁ v₁) (Quad.move U' v'))
    (hadmΓ : WalkFamilies.Admissible O.hD F.RW
      (QGamXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX cΓ F.RW n cΓ γ F.β)
      ((TT).ef ⁻¹' gset 𝒢.S n Y) (Quad.move U₁ v₁))
    {ι ι' : Type*} {T : Finset ι} {T' : Finset ι'} {c : ι → StepConstituent N 𝒢.S n} {c' : ι' → StepConstituent N 𝒢'.S n} (e : ι → ι')
    (hT : ∀ i ∈ T, (c i).X ⊆ Y → e i ∈ T') (hinj : ∀ i ∈ T, (c i).X ⊆ Y → ∀ j ∈ T, (c j).X ⊆ Y → e i = e j → i = j)
    (hsurj : ∀ i' ∈ T', (c' i').X ⊆ Y.image (cubeφ D.τ n) → ∃ i ∈ T, (c i).X ⊆ Y ∧ e i = i')
    (hX : ∀ i ∈ T, (c i).X ⊆ Y → (c' (e i)).X = (c i).X.image (cubeφ D.τ n))
    (hYn : ∀ i ∈ T, (c i).X ⊆ Y → (c i).Yn ⊆ cubeS 𝒢.S (nearZ 𝒢.S n Z) n ∧ (c' (e i)).Yn = (c i).Yn.image (cubeφ D.τ n))
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ v₁ g A (c i).X (Y \ (c i).X))
    (hd' : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O' U' v' g (D.W.transportNL A) (c' (e i)).X (Y.image (cubeφ D.τ n) \ (c' (e i)).X))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid 𝒢.S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c i).K (rangedField (S := 𝒢.S) O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p))
    (hK' : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid 𝒢'.S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (c' (e i)).K (rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (c' (e i)).X
        (Y.image (cubeφ D.τ n) \ (c' (e i)).X) p))
    (hKK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid 𝒢.S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ∀ p' : (scaleGrid 𝒢'.S n).Idx → ℂ, (∀ Δ, ‖p' Δ‖ < Real.exp κp) →
      D.W.Carried (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw hC (wcells 𝒢.S n mw hmw hC (c i).X))
          (wcells 𝒢.S n mw hmw hC (Y \ (c i).X) : Set (Tor (ellT (TT).L (TT).mT))))
        (rangedField (S := 𝒢.S) O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)
        (rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (c' (e i)).X (Y.image (cubeφ D.τ n) \ (c' (e i)).X) p') →
      (c' (e i)).K (rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (c' (e i)).X (Y.image (cubeφ D.τ n) \ (c' (e i)).X) p') = (c i).K (rangedField (S := 𝒢.S) O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) :
    constituentPot (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) T' c' (Y.image (cubeφ D.τ n)) =
      constituentPot (S := 𝒢.S) O (Quad.move U₁ v₁) g A T c Y := by
  have hC := D.cubeMap
  unfold constituentPot
  refine rangedPotential_transport (g := stepGrid 𝒢.S hj.le) (g' := stepGrid 𝒢'.S hj'.le) (E := ℂ) hC (Real.one_lt_exp_iff.2 hκ) hY e hT hinj hsurj
    (fun q _ => iff_of_true (Finset.mem_univ _) (Finset.mem_univ _)) hX hYn (fun i hi hiY q hq => ?_) (fun _ _ _ _ _ => rfl)
    (fun i hi hiY => (c i).analyticAt_fn (hd i hi hiY) (hK i hi hiY))
    (fun i hi hiY => (c' (e i)).analyticAt_fn (hd' i hi hiY) (hK' i hi hiY)) fun i hi hiY s s' hs hs' _ _ hss => ?_
  · refine (Finset.mem_compl (s := (c' (e i)).X)).trans (Iff.trans ?_ (Finset.mem_compl (s := (c i).X)).symm)
    rw [hX i hi hiY]
    exact not_congr (hC.mem_image (hiY.trans hY) hq)
  · have hXY : (c i).X ∪ (Y \ (c i).X) = Y := Finset.union_sdiff_of_subset hiY
    have hsd : Y.image (cubeφ D.τ n) \ (c' (e i)).X = (Y \ (c i).X).image (cubeφ D.τ n) := by
      rw [hX i hi hiY]
      exact (Finset.image_sdiff_of_injOn (hC.inj.mono (Finset.coe_subset.2 hY)) hiY).symm
    have hpp : ∀ q ∈ Y \ (c i).X, extPar s' (cubeφ D.τ n q) = extPar s q := fun q hq => by
      obtain ⟨hqY, hqX⟩ := Finset.mem_sdiff.1 hq
      have h1 : q ∈ (c i).Xᶜ := Finset.mem_compl.2 hqX
      have h2 : cubeφ D.τ n q ∈ (c' (e i)).Xᶜ := Finset.mem_compl.2 fun h =>
        hqX ((hC.mem_image (hiY.trans hY) (hY hqY)).1 (hX i hi hiY ▸ h))
      have e1 : extPar s q = s ⟨q, h1⟩ := dite_eq_left h1
      have e2 : extPar s' (cubeφ D.τ n q) = s' ⟨_, h2⟩ := dite_eq_left h2
      exact e2.trans ((hss ⟨q, h1⟩ ⟨_, h2⟩ hqY rfl).trans e1.symm)
    have hp := norm_extPar_lt (n := n) (Real.exp_pos κp) hs
    have hcar := D.rangedField_carried hW hZ h27 h27' hγ hcc hκ hC₁₉ hmn hmn' (X := (c i).X) (W := Y \ (c i).X) (by rw [hXY]; exact hR)
      (cubeφ D.τ n) (fun q hq => D.gctr_cubeφ (hY (hXY ▸ hq))) (hd i hi hiY) (hd' i hi hiY).lie (hd' i hi hiY).skew
      (by rw [hXY]; exact hΦ) (by rw [hXY]; exact hadmΓ) (p := extPar s) (p' := extPar s') (fun q _ => hp q) hpp
    have e3 : rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) (c' (e i)).X (Y.image (cubeφ D.τ n) \ (c' (e i)).X)
        (extPar s') = rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) ((c i).X.image (cubeφ D.τ n))
          ((Y \ (c i).X).image (cubeφ D.τ n)) (extPar s') :=
      congrArg₂ (fun X₀ W₀ => rangedField (S := 𝒢'.S) O' (Quad.move U' v') g (D.W.transportNL A) X₀ W₀ (extPar s')) (hX i hi hiY) hsd
    exact hKK i hi hiY _ hp _ (norm_extPar_lt (n := n) (Real.exp_pos κp) hs') ((congrArg (D.W.Carried _ _) e3).mpr hcar)

end CoreLean.WilsonLoop

end
