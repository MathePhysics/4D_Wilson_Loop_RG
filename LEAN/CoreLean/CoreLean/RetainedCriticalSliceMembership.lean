module

public import CoreLean.RetainedCriticalSliceStationary
public import CoreLean.RetainedDivergenceFixedReal
public import CoreLean.RetainedCriticalSlicePotentialReal

@[expose] public section

/-! The physical first fixed-point center belongs to the real Landau slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- On the whole torus, the real fluctuation space has the two
uncompressed zero constraints used to define the affine slice. -/
theorem retainedCritical_fluctuation_iff (hG : G.LieInput) (U : Cfg)
    (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (A : Forms) :
    A ∈ retainedRealFluctuations hG Ω U ↔
      (∀ i x, A i x ∈ G.lie) ∧ Q[U] A = 0 ∧ retainedFunctionalGauge hG Ω U A = 0 := by
  let P := piF1 hG (S.ef ⁻¹' Ω)
  let R := RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
  have he (hA : P A = A) :
      R (retainedFluctuationDs hG Ω U A) = retainedFunctionalGauge hG Ω U A := by
    unfold retainedFluctuationDs retainedFunctionalGauge
    simp only [LinearMap.comp_apply,hA,P]
    exact retainedFluctuation_RsD_piF0 hG Ω U (Ds1L (aC S) U A)
  constructor
  · intro hA
    have hPA : P A = A := hA.1.1.1
    have hReal : ∀ i x, A i x ∈ G.lie := hA.1.1.2
    have hQ : retainedFluctuationQ hG Ω U A = 0 := hA.1.2
    have hR : R (retainedFluctuationDs hG Ω U A) = 0 := hA.2
    refine ⟨hReal,?_,(he hPA).symm.trans hR⟩
    exact retainedFluctuation_rawQ_zero hG Ω U A hRM (fun _ _ _ _ => Set.mem_univ _)
      hPA (fun c _ => GaugeGroup.lie_subset_lieC (hQreal A hReal c)) hQ
  rintro ⟨hReal,hQ,hR⟩
  have hPA : P A = A := retained_critical_torus_piF1 hG A (fun i x => GaugeGroup.lie_subset_lieC (hReal i x))
  have hQ' : retainedFluctuationQ hG Ω U A = 0 := by
    unfold retainedFluctuationQ
    simp only [LinearMap.comp_apply,← show P = piF1 hG (S.ef ⁻¹' Ω) from rfl,hPA,hQ,map_zero]
  exact ⟨⟨⟨hPA,hReal⟩,hQ'⟩,(he hPA).trans hR⟩

/-- The real first fixed point and the real boundary lift give exactly
the average, gauge condition and radius of the physical affine slice. -/
theorem retainedCritical_slice_centre_mem (hG : G.LieInput) (hGc : IsClosed G.mats) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (ha₄ : 0 ≤ a₄) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (b : Rows) (hb : ∀ c, b c ∈ G.lie)
    (hb₄ : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄) :
    let J := current (aC S) hG U
    let B := retainedCriticalLiftOne hG U b
    let C := retainedFluctuationCovariance hG Ω U J
    let f (A : Lie[hG]) := retainedPotentialPi hG Ω U J d.D A.val
    (∀ i x, J i x ∈ G.lie) →
    (∀ i x, B i x ∈ G.lie) →
    retainedLinearisingAverage Ω U B = b →
    retainedFunctionalGauge hG Ω U B = 0 →
    (∀ A ∈ retainedRealForms hG Ω, C A ∈ retainedRealFluctuations hG Ω U) →
    (∀ A : Lie[hG], (∀ i x, A.val i x ∈ G.lie) →
      v[A.val] < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B →
      ∀ i x, retainedPotentialGradient hG f A i x ∈ G.lie) →
    retainedCriticalSliceCentre d b ∈ retainedCriticalSlice hG U a₄ b := by
  intro J B C f hJ hB hQB hRB hC hN
  let n := landauFieldNorm U (fun _ => 1)
  let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
  let B' : Lie[hG] := ⟨B,fun i x => GaugeGroup.lie_subset_lieC (hB i x)⟩
  have hPP : retainedLieProjection hG B = B' := retainedLieProjection_self hG B'
  have hBn : n B'.val ≤ a₄ := ((d.lift_bound b (fun c => GaugeGroup.lie_subset_lieC (hb c))).2).trans hb₄
  let Φ := retainedDivergenceFixedMapOne hG Ω U J d.D B'
  have hFix := (d.fixed B' hBn).2
  have hΦ (A : Lie[hG]) (hA : n A.val ≤ a₄) (hAr : ∀ i x, A.val i x ∈ G.lie) :
      Φ A ∈ retainedRealFluctuations hG Ω U := by
    have hABr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : (A + B').val i x ∈ G.lie :=
      hG.add_mem _ (hAr i x) _ (hB i x)
    have hBn' : v[(A + B').val] < a₃ := by
      have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) A.val B'.val
      exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [hA,hBn,d.argument_small]))
    let p := J + retainedPotentialGradient hG f (A + B')
    have hPr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : p i x ∈ G.lie :=
      hG.add_mem _ (hJ i x) _ (hN _ hABr hBn' i x)
    have hp : p ∈ retainedRealForms hG Ω :=
      ⟨retained_critical_torus_piF1 hG p (fun i x => GaugeGroup.lie_subset_lieC (hPr i x)),hPr⟩
    have hEq : Φ A = -C p := by
      change -C J - C (retainedPotentialGradient hG f (A+B')) = -C p
      rw [show p = _ from rfl,map_add]
      abel
    rw [hEq]
    exact (retainedRealFluctuations hG Ω U).neg_mem (hC p hp)
  let A : Lie[hG] := ⟨d.F₁ B',hFix.2.2.1⟩
  have hA : n A.val ≤ a₄ := hFix.2.2.2.1
  have hReal : ∀ i x, A.val i x ∈ G.lie := retainedDivergence_fixed_real hG hGc U ha₄ Φ A.val hFix
    (fun Z hZ hZr => ((retainedCritical_fluctuation_iff hG U hRM hQreal (Φ Z)).1 (hΦ Z hZ hZr)).1)
  have hAf : Φ A = A.val := by
    have h := hFix.2.2.2.2.2
    rw [retainedLieProjection_self hG A] at h
    exact h
  have hZA : A.val ∈ retainedRealFluctuations hG Ω U := hAf ▸ hΦ A hA hReal
  obtain ⟨_,hQA,hRA⟩ := (retainedCritical_fluctuation_iff hG U hRM hQreal A.val).1 hZA
  have hQ₀ : retainedLinearisingAverage Ω U A.val = 0 := by
    funext c
    exact congrFun hQA c.val
  change d.F₁ (retainedLieProjection hG B) + B ∈ retainedCriticalSlice hG U a₄ b
  rw [hPP]
  change (∀ i x, (A.val+B) i x ∈ G.lie) ∧ retainedLinearisingAverage Ω U (A.val+B) = b ∧
    retainedFunctionalGauge hG Ω U (A.val+B) = 0 ∧ n (A.val+B-B) ≤ a₄
  refine ⟨fun i x => hG.add_mem _ (hReal i x) _ (hB i x),?_,?_,?_⟩
  · rw [map_add,hQ₀,hQB,zero_add]
  · rw [map_add,hRA,hRB,zero_add]
  · rwa [add_sub_cancel_right]

end

end CoreLean.WalkLocal
