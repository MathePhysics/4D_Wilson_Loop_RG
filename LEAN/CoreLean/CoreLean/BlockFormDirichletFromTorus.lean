import CoreLean.BlockFormDirichletScalarUnits
import CoreLean.BlockFormBumpAssembly
import CoreLean.WalkVFacAssembly

/-! Transferring the real block form from the torus to the exact Dirichlet margin. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom SequenceAverages SequenceOperators SequenceSymmetry SFBounds
  CompressedInverse PairConcrete SmallFieldBlocks SequenceIndex ConcretePairing CriticalSequence
  BlockHolonomies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 2200000 in
-- The energy calculation uses the complex bilinear pairing of the compressed operator.
/-- Strict positivity on the retained real forms implies invertibility
on the retained complex forms. -/
theorem vector_dirichlet_unit_of_real_positivity (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (hK : UnitG' S hG d) (hM : UnitMD S hG d) :
    let P := piF1 hG d.ΩD
    let Δ := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
    (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
      0 < (pairForm1 (aC S) (Δ f) f).re) → IsUnit (ckern P Δ) := by
  classical
  let P := piF1 hG d.ΩD
  let Δ := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  change (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (B (Δ f) f).re) →
    IsUnit (ckern P Δ)
  intro hPos
  have hP := piF1_idem hG d.ΩD
  have hi : Function.Injective (ckern P Δ) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    let v := P x
    have hv : P v = v := hP x
    rw [ckern_apply] at hx
    change P (Δ v) + (x - v) = 0 at hx
    have h0 := congrArg P hx
    rw [map_add, map_sub, hP, show P x = v from rfl, hv, sub_self, add_zero, map_zero] at h0
    have hxv : x = v := by rwa [h0, zero_add, sub_eq_zero] at hx
    obtain ⟨u, w, hu, hw, huR, hwR, he⟩ := fixed_real_decomposition S hG d v hv
    let z := u - Complex.I • w
    have hz : P z = z := by dsimp only [z]; rw [map_sub, map_smul, hu, hw]
    have hPair : B (Δ v) z = 0 := by
      have hh := piF1_symm hG d.ΩD (aC S) (Δ v) z
      change B (P (Δ v)) z = B (Δ v) (P z) at hh
      rw [h0, hz, map_zero, LinearMap.zero_apply] at hh
      exact hh.symm
    have hCross : B (Δ u) w = B (Δ w) u :=
      (DAD_symm S hG d hK hM u w hu hw).trans (pairForm1_symm _ _ _)
    have hSplit : B (Δ v) z = B (Δ u) u + B (Δ w) w := by
      rw [he]
      dsimp only [z]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      rw [hCross]
      linear_combination -(B (Δ w) w) * Complex.I_mul_I
    rw [hSplit] at hPair
    have hr := congrArg Complex.re hPair
    rw [Complex.add_re, Complex.zero_re] at hr
    have hnon (f) (hf : P f = f) (hfR : ∀ i z, f i z ∈ G.lie) :
        0 ≤ (B (Δ f) f).re := by
      by_cases hf0 : f = 0
      · simp [hf0, B]
      · exact (hPos f hf hfR hf0).le
    have hu0 : u = 0 := by
      by_contra hn
      have h := hPos u hu huR hn
      linarith only [hr, h, hnon w hw hwR]
    have hw0 : w = 0 := by
      by_contra hn
      have h := hPos w hw hwR hn
      linarith only [hr, h, hnon u hu huR]
    rw [hxv, he, hu0, hw0, smul_zero, add_zero]
  exact (Module.End.isUnit_iff _).mpr ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

set_option maxHeartbeats 4100000 in
-- The weighted lower bound is assembled after transferring the positive operator.
/-- The real torus positivity gives the block-form bound on any domain
with the two-spacing margin, with the same energy constant. -/
theorem block_form_dirichlet_of_torus_positivity_at_threshold (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hMargin : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) :
    let dT : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
    let ΔT := DeltaAD S hG dT.inN dT.log dT.U dT.aa dT.ΩD (aC_ne S)
    UnitG' S hG dT →
    (∀ f, piF1 hG Set.univ f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
      0 < (pairForm1 (aC S) (ΔT f) f).re) →
    ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ LayerBump.blockFormPlaquetteThreshold S hG hGc →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (a0 S / sp S.L S.k j) ^ 2)) →
      ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
        let d : Data S N := { dT with ΩD := S.ef ⁻¹' ΩD }
        let v := extendLayerData S μ
        let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
        (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
          (pairLB S N v (Qseq S d.inN d.log U
            (GsD S hG d.inN d.log U 1 d.ΩD (aC_ne S) (QseqStar S d.inN d.log U v)))).re := by
  dsimp only
  intro hKT hPosT
  let D := S.ef ⁻¹' ΩD
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
  let dT : Data S N := { d with ΩD := Set.univ }
  have hKD : UnitG' S hG d :=
    scalar_dirichlet_unit_of_torus S hG U D hU.gauge hW hKT
  have hMD : UnitMD S hG d :=
    block_dirichlet_unit_of_scalar S hG U D hU.gauge hW hWc hKD
  have hMT : UnitMD S hG dT :=
    block_dirichlet_unit_of_scalar S hG U Set.univ hU.gauge hW hWc hKT
  have hΔ :
      DeltaAD S hG d.inN d.log U 1 D (aC_ne S) =
        DeltaAD S hG d.inN d.log U 1 Set.univ (aC_ne S) :=
    deltaAD_eq_torus_at_margin S hG U ΩD hMargin hWc hKD hMD hKT hMT
  have hPos (f : Form1 N (SequenceAverages.N0 S)) (hf : piF1 hG D f = f)
      (hfR : ∀ i z, f i z ∈ G.lie) (hf0 : f ≠ 0) :
      0 < (pairForm1 (aC S) (DeltaAD S hG d.inN d.log U 1 D (aC_ne S) f) f).re := by
    have hp := WalkLocal.piF1_univ_piF1 hG D f
    rw [hf] at hp
    rw [hΔ]
    exact hPosT f hp hfR hf0
  have hKG := vector_dirichlet_unit_of_real_positivity S hG d hKD hMD hPos
  have hnon (f : Form1 N (SequenceAverages.N0 S)) (hf : piF1 hG D f = f)
      (hfR : ∀ i z, f i z ∈ G.lie) :
      0 ≤ (pairForm1 (aC S) f (DeltaAD S hG d.inN d.log U 1 D (aC_ne S) f)).re := by
    rw [pairForm1_symm]
    by_cases hf0 : f = 0
    · simp [hf0]
    · exact (hPos f hf hfR hf0).le
  intro εp hε hδ hP μ hμ
  exact LayerBump.block_form_dirichlet_from_real_operators_at_threshold S hG d hGc rfl rfl rfl hMargin
    hRM hn hU le_rfl hKD hMD hKG hnon hW hε hδ hP μ hμ

/-- The torus positivity reduction with an existential plaquette threshold. -/
theorem block_form_dirichlet_of_torus_positivity (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hWc : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (ΩD : Set (Tor (ellT S.L S.mT)))
    (hMargin : ∀ z ∈ S.Ω 1, ∀ x, dist x z ≤ 2 * sp S.L S.k 1 → x ∈ ΩD) :
    let dT : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
    let ΔT := DeltaAD S hG dT.inN dT.log dT.U dT.aa dT.ΩD (aC_ne S)
    UnitG' S hG dT →
    (∀ f, piF1 hG Set.univ f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
      0 < (pairForm1 (aC S) (ΔT f) f).re) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ {εp : ℝ}, 0 ≤ εp → εp ≤ δ →
      (∀ j ≤ S.k, PlaqBoundHS U ((S.toDomSeq).Ω j)
        (εp * (a0 S / sp S.L S.k j) ^ 2)) →
      ∀ μ : retainedLayerBonds S ΩD → Mat, (∀ c, μ c ∈ G.lie) →
        let d : Data S N := { dT with ΩD := S.ef ⁻¹' ΩD }
        let v := extendLayerData S μ
        let C := (2 : ℝ) ^ 10 * 1280 ^ 2 * (1 + 4 * Real.sqrt N * 3 * 1280) ^ 2
        (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (μ c)) / (4 * C) ≤
          (pairLB S N v (Qseq S d.inN d.log U
            (GsD S hG d.inN d.log U 1 d.ΩD (aC_ne S) (QseqStar S d.inN d.log U v)))).re := by
  dsimp only
  intro hKT hPosT
  exact ⟨LayerBump.blockFormPlaquetteThreshold S hG hGc,
    LayerBump.blockFormPlaquetteThreshold_pos S hG hGc,
    fun {εp} => block_form_dirichlet_of_torus_positivity_at_threshold S hG hGc U hU hW hWc
      hRM hn ΩD hMargin hKT hPosT (εp := εp)⟩

end CoreLean.BlockFormDirichlet
