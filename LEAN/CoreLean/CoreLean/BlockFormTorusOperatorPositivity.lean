import CoreLean.BlockFormBumpAssembly
import CoreLean.BlockFormTorusWalkPositivity
import CoreLean.WalkVectorFirstApproxPositivity

/-! From local vector positivity and the remainder bound to positivity of the torus operator. -/

namespace CoreLean.BlockFormDirichlet

open Lattices SeqDom WalkBridge WalkLocal SFBounds SequenceAverages SequenceOperators ConcretePairing
  CompressedInverse PairConcrete SmallFieldBlocks SequenceIndex CriticalSequence SequenceSymmetry
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxRecDepth 4700 in
set_option maxHeartbeats 4400000 in
-- The physical torus operator uses the actual local first remainder identity.
/-- Positive local inverses and the physical remainder contraction
give strict positivity of the real vector operator on the torus. -/
theorem torus_vector_operator_positive_of_walk (S : SeqDom) {G : GaugeGroup N}
    (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) (hM₂ : 2 ≤ S.mM)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (hD : GridDirichlet S hM hR Set.univ)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMq : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ f : Form1 N (SequenceAverages.N0 S), (∀ i z, f i z ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U f c ∈ G.lie)
    (hKq : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    (hLocal : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let D := scalarCubeDir (S := S) hM hR hme heM hD q
      let K := vectorCubeGreen hM hR hme heM hD hG U q
      ∀ f : Form1 N (SequenceAverages.N0 S), piF1 hG D f = f → (∀ i x, f i x ∈ G.lie) →
        (∀ i x, K f i x ∈ G.lie) ∧ (f ≠ 0 → 0 < (pairForm1 (aC T) (K f) f).re)) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
    let P := piF1 hG d.ΩD
    let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
    let H := fun q => HL (N := N) (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U
    let A := Asop S hG U
    let R := P * WalkIdentities.RG A (A - Δ)
      (vectorCubeProjectionPart hM hR hme heM hD hG U) H F * P
    UnitG' S hG d → UnitMD S hG d → IsUnit (ckern P Δ) →
      (∀ f, √(∑ z, a0 S ^ 4 * ∑ i, hs2 (R f i z)) ≤
        (1 / 2) * √(∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z))) →
      ∀ f, (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (pairForm1 (aC S) (Δ f) f).re := by
  classical
  let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, Set.univ⟩
  let P := piF1 hG d.ΩD
  let Δ := DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S)
  let H := fun q => HL (N := N) (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U
  let A := Asop S hG U
  let L := WalkIdentities.RG A (A - Δ)
    (vectorCubeProjectionPart hM hR hme heM hD hG U) H F
  let R := P * L * P
  let K₀ := WalkIdentities.G0 H F
  let K := cinv P Δ
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  let Forms := Form1 N (SequenceAverages.N0 S)
  change UnitG' S hG d → UnitMD S hG d → IsUnit (ckern P Δ) →
    (∀ f, √(∑ z, a0 S ^ 4 * ∑ i, hs2 (R f i z)) ≤
      (1 / 2) * √(∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z))) →
    ∀ f : Forms, (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (B (Δ f) f).re
  intro hKD hMD hKG hRhalf
  have hP := piF1_idem hG d.ΩD
  have hFix (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) : P f = f :=
    piF1_lie S hG (fun i z => GaugeGroup.lie_subset_lieC (hf i z))
  have hPair := LayerBump.retained_vector_energy_real S hG d rfl rfl hU hKD hMD hW hQ
  have hKreal (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) : ∀ i z, K f i z ∈ G.lie :=
    GsD_mem_lie_of_pair_real S hG d hKG hPair f (hFix f hf) hf
  have hΔR (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) : ∀ i z, P (Δ f) i z ∈ G.lie := by
    apply lie_of_pair_real S hG
    · intro i z
      change (bondsOf Set.univ i).indicator (fun x => piProj hG (Δ f i x)) z ∈ G.lieC
      rw [Set.indicator_of_mem (show z ∈ bondsOf Set.univ i from ⟨trivial, trivial⟩)]
      exact proj_mem hG _
    · intro g hg
      have he := piF1_symm hG d.ΩD (aC S) (Δ f) g
      change B (P (Δ f)) g = B (Δ f) (P g) at he
      rw [he, hFix g hg, pairForm1_symm]
      exact hPair g f (hFix g hg) (hFix f hf) hg hf
  have hApprox (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) :
      (∀ i z, K₀ f i z ∈ G.lie) ∧ (f ≠ 0 → 0 < (B (K₀ f) f).re) :=
    vector_torus_first_approx_positive S hGc hG hM hR hme heM hD U hLocal f hf
  have hFirst := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM₂ hRM hn hRMq hKq
  have hRem (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) :
      P (Δ (K₀ f)) = f - R f := by
    have he := LinearMap.congr_fun hFirst f
    change P (Δ (K₀ f)) = P f - P (L f) at he
    change P (Δ (K₀ f)) = f - P (L (P f))
    rw [hFix f hf]
    rwa [hFix f hf] at he
  have hRreal (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) :
      ∀ i z, R f i z ∈ G.lie := by
    have he : R f = f - P (Δ (K₀ f)) := by rw [hRem f hf, sub_sub_cancel]
    rw [he]
    exact fun i z => hG.add_mem _ (hf i z) _ (G.neg_mem_lie (hΔR (K₀ f) (hApprox f hf).1 i z))
  have hK_eq (f : Forms) (hf : ∀ i z, f i z ∈ G.lie) : K (P (Δ f)) = f := by
    change cinv P Δ (P (Δ f)) = f
    rw [cinv_P hP]
    have he := cinv_T_P hP hKG f
    rwa [hFix f hf] at he
  have hGpos := torus_vector_walk_green_positive S hG K K₀ R hKreal hRreal
    (fun f hf => (hApprox f hf).1) (fun f g _ _ => GsD_symm S hG d hKD hMD hKG f g)
    (fun f hf => by rw [← hRem f hf]; exact hK_eq _ (hApprox f hf).1)
    (fun f hf hf0 => by rw [pairForm1_symm]; exact (hApprox f hf).2 hf0)
    (fun f _ => hRhalf f)
  intro f hf hf0
  let g := P (Δ f)
  have hg := hΔR f hf
  have hgf : K g = f := hK_eq f hf
  have hg0 : g ≠ 0 := by
    intro h
    rw [h, map_zero] at hgf
    exact hf0 hgf.symm
  have h := hGpos g hg hg0
  change 0 < (B (P (Δ f)) (K g)).re at h
  rw [hgf, piF1_symm, hFix f hf] at h
  exact h

end CoreLean.BlockFormDirichlet
