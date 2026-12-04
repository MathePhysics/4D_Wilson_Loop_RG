import CoreLean.WalkVectorFirstApproxPositivity
import CoreLean.WalkClippedVectorPositivity
import CoreLean.BlockFormBumpAssembly
import CoreLean.BlockFormTorusWalkPositivity

/-! Positivity of the vector walk inverse on retained Dirichlet bonds. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SequenceAverages SequenceOperators PairConcrete
  ConcretePairing CriticalSequence SequenceSymmetry CompressedInverse SFBounds SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx

set_option maxHeartbeats 1600000 in
-- The local compressed output is fixed by the enclosing compression.
private theorem retained_vector_first_approx_left_corner (U : Config N (SequenceAverages.N0 S)) :
    let P : Op := piF1 hG (S.ef ⁻¹' ΩD)
    let H := fun q => HL (hWDir S hM hR hD q)
    let K₀ := WalkIdentities.G0 H (vectorCubeGreen hM hR hme heM hD hG U)
    P * K₀ = K₀ := by
  classical
  intro P H K₀
  let K := vectorCubeGreen hM hR hme heM hD hG U
  have hH (q : Cube) : P * H q = H q * P := LinearMap.ext (piF1_hmul hG _ _)
  have hK (q : Cube) : P * K q = K q := by
    let C := scalarCubeDir hM hR hme heM hD q
    let Q : Op := piF1 hG C
    have hPQ : P * Q = Q := (piF1_nested hG (scalarCubeDir_subset hM hR hme heM hD q)).1
    have hQK : Q * K q = K q := LinearMap.ext (P_cinv (piF1_idem hG C))
    calc
      P * K q = P * (Q * K q) := congrArg (P * ·) hQK.symm
      _ = K q := by rw [← mul_assoc, hPQ, hQK]
  change P * (∑ q : Cube, H q * K q * H q) = ∑ q : Cube, H q * K q * H q
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [← mul_assoc, ← mul_assoc, hH, mul_assoc (H q), hK]

omit [NeZero N] in
private theorem piF1_preserves_lie (D : Set Fine) (f : Forms)
    (hf : ∀ i x, f i x ∈ G.lie) : ∀ i x, piF1 hG D f i x ∈ G.lie := by
  intro i x
  change (bondsOf D i).indicator (fun z => piProj hG (f i z)) x ∈ G.lie
  by_cases hx : x ∈ bondsOf D i
  · rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hf i x))]
    exact hf i x
  · rw [Set.indicator_of_notMem hx]
    exact G.zero_mem_lie

omit [NeZero N] in
private theorem real_pair_self_nonneg (f : Forms) (hf : ∀ i x, f i x ∈ G.lie) :
    0 ≤ (pairForm1 (aC S) f f).re := by
  rw [BlockFormDirichlet.real_torus_pair_diagonal S f hf]
  exact Finset.sum_nonneg fun x _ =>
    mul_nonneg (pow_nonneg (a0_pos S).le _) (Finset.sum_nonneg fun i _ => hs2_nonneg _)

private theorem real_pair_self_positive (f : Forms) (hf : ∀ i x, f i x ∈ G.lie) (hf0 : f ≠ 0) :
    0 < (pairForm1 (aC S) f f).re := by
  classical
  obtain ⟨i, x, hx⟩ : ∃ i x, f i x ≠ 0 := by
    by_contra! h
    exact hf0 (funext fun i => funext fun x => h i x)
  have hsq : 0 < hs2 (f i x) := by
    by_contra! hn
    have hz := le_antisymm hn (hs2_nonneg (f i x))
    exact hx (eq_zero_of_hs (by rw [CoreLean.hs, hz, Real.sqrt_zero]))
  have hinner : 0 < ∑ j, hs2 (f j x) :=
    hsq.trans_le (Finset.single_le_sum (fun j _ => hs2_nonneg (f j x)) (Finset.mem_univ i))
  rw [BlockFormDirichlet.real_torus_pair_diagonal S f hf]
  refine (mul_pos (pow_pos (a0_pos S) 4) hinner).trans_le
    (Finset.single_le_sum (f := fun z : Fine => a0 S ^ 4 * ∑ j : Fin 4, hs2 (f j z))
      (fun z _ => ?_) (Finset.mem_univ x))
  exact mul_nonneg (pow_nonneg (a0_pos S).le _) (Finset.sum_nonneg fun j _ => hs2_nonneg _)

set_option maxHeartbeats 3400000 in
-- Extend by the identity on the orthogonal complement and use the existing real spectral argument.
/-- A real remainder contraction transfers positivity of the retained
first approximation to the retained inverse. -/
private theorem retained_vector_green_positive_of_corner (D : Set Fine) (K K₀ R : Op) :
    let P := piF1 hG D
    let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
    (∀ f, K (P f) = K f) →
    P * K₀ = K₀ →
    (∀ f, R (P f) = R f) →
    (∀ f, P (R f) = R f) →
    (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → ∀ i z, K f i z ∈ G.lie) →
    (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → ∀ i z, R f i z ∈ G.lie) →
    (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → ∀ i z, K₀ f i z ∈ G.lie) →
    (∀ f g, B (K f) g = B f (K g)) →
    (∀ f, P f = f → K (f - R f) = K₀ f) →
    (∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (B (K₀ f) f).re) →
    (∀ f, √(∑ z, a0 S ^ 4 * ∑ i, hs2 (R f i z)) ≤
      (1 / 2) * √(∑ z, a0 S ^ 4 * ∑ i, hs2 (f i z))) →
    ∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 → 0 < (B (K f) f).re := by
  classical
  intro P B hKP hPK₀ hRP hPR hKr hRr hK₀r hSym hFirst hPos hHalf f hfP hfR hf0
  let E : Op := 1 - P
  let T := K + E
  let T₀ := K₀ * P + E
  have hP (u : Forms) : P (P u) = P u := piF1_idem hG D u
  have hEr (u : Forms) (hu : ∀ i z, u i z ∈ G.lie) : ∀ i z, E u i z ∈ G.lie := by
    intro i z
    change u i z - P u i z ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hu i z) _ (G.neg_mem_lie (piF1_preserves_lie hG D u hu i z))
  have hEp (u : Forms) : P (E u) = 0 := by
    change P (u - P u) = 0
    rw [map_sub, hP, sub_self]
  have hSymP (u v : Forms) : B (P u) v = B u (P v) := CriticalSequence.piF1_symm hG D _ u v
  have hSymE (u v : Forms) : B (E u) v = B u (E v) := by
    change B (u - P u) v = B u (v - P v)
    rw [map_sub, LinearMap.sub_apply, map_sub, hSymP]
  have hTr (u : Forms) (hu : ∀ i z, u i z ∈ G.lie) : ∀ i z, T u i z ∈ G.lie := by
    intro i z
    change K u i z + E u i z ∈ G.lie
    rw [← hKP u]
    exact hG.add_mem _ (hKr (P u) (hP u) (piF1_preserves_lie hG D u hu) i z) _ (hEr u hu i z)
  have hRreal (u : Forms) (hu : ∀ i z, u i z ∈ G.lie) : ∀ i z, R u i z ∈ G.lie := by
    rw [← hRP u]
    exact hRr (P u) (hP u) (piF1_preserves_lie hG D u hu)
  have hT₀r (u : Forms) (hu : ∀ i z, u i z ∈ G.lie) : ∀ i z, T₀ u i z ∈ G.lie := by
    intro i z
    change K₀ (P u) i z + E u i z ∈ G.lie
    exact hG.add_mem _ (hK₀r (P u) (hP u) (piF1_preserves_lie hG D u hu) i z) _ (hEr u hu i z)
  have hSymT (u v : Forms) : B (T u) v = B u (T v) := by
    change B (K u + E u) v = B u (K v + E v)
    rw [map_add, LinearMap.add_apply, map_add, hSym, hSymE]
  have hFirstT (u : Forms) : T (u - R u) = T₀ u := by
    change K (u - R u) + E (u - R u) = K₀ (P u) + E u
    have hk : K (u - R u) = K₀ (P u) := by
      rw [← hFirst (P u) (hP u), map_sub, map_sub, hKP, hRP]
    have he : E (R u) = 0 := by change R u - P (R u) = 0; rw [hPR, sub_self]
    rw [hk, map_sub, he, sub_zero]
  have hT₀pos (u : Forms) (hu : ∀ i z, u i z ∈ G.lie) (hu0 : u ≠ 0) : 0 < (B u (T₀ u)).re := by
    have hs : u = P u + E u := by change u = P u + (u - P u); abel
    have hEp' : B u (E u) = B (E u) (E u) := by
      calc
        _ = B (P u + E u) (E u) := congrArg (fun z => B z (E u)) hs
        _ = _ := by rw [map_add, LinearMap.add_apply, hSymP, hEp, map_zero, zero_add]
    have hPpos : B u (K₀ (P u)) = B (K₀ (P u)) (P u) := by
      have hKfix : P (K₀ (P u)) = K₀ (P u) := LinearMap.congr_fun hPK₀ (P u)
      have hh := hSymP u (K₀ (P u))
      rw [hKfix] at hh
      exact hh.symm.trans (pairForm1_symm _ _ _)
    change 0 < (B u (K₀ (P u) + E u)).re
    rw [map_add, Complex.add_re, hPpos, hEp']
    by_cases h0 : P u = 0
    · have he : E u ≠ 0 := fun hz => hu0 (hs.trans (by rw [h0, hz, add_zero]))
      simp only [h0, map_zero, Complex.zero_re, zero_add]
      exact real_pair_self_positive (E u) (hEr u hu) he
    · exact add_pos_of_pos_of_nonneg
        (hPos (P u) (hP u) (piF1_preserves_lie hG D u hu) h0)
        (real_pair_self_nonneg (E u) (hEr u hu))
  have h := BlockFormDirichlet.torus_vector_walk_green_positive S hG T T₀ R hTr hRreal hT₀r
    (fun u v _ _ => hSymT u v) (fun u _ => hFirstT u) hT₀pos (fun u _ => hHalf u) f hfR hf0
  have he : E f = 0 := by change f - P f = 0; rw [hfP, sub_self]
  change 0 < (B f (K f + E f)).re at h
  rw [he, add_zero] at h
  exact lt_of_lt_of_eq h (congrArg Complex.re (pairForm1_symm (aC S) f (K f)))

set_option maxRecDepth 4500 in
set_option maxHeartbeats 4600000 in
-- The first-remainder identity acts on the same retained forms as the real energy pairing.
/-- The retained real vector inverse and its operator are strictly
positive under the local positivity and remainder bounds of the walk. -/
theorem retained_vector_positive_of_walk (hGc : IsClosed G.mats)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (hM₂ : 2 ≤ S.mM) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRMq : ∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (hKq : ∀ q, (toDomainsDirichlet S hM hR hD).InD q →
      IsUnit (ckern (piF1 hG (scalarCubeDir hM hR hme heM hD q))
        (vectorCubeOp hM hR hme heM hD hG U q)))
    (hLocal : RetainedVectorLocalPositive hG hM hR hme heM hD U)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hQ : ∀ f : Forms, (∀ i z, f i z ∈ G.lie) →
      ∀ c, Qseq S (fun _ => True) (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix _ _ ℂ))
        U f c ∈ G.lie) :
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Matrix _ _ ℂ), U, 0, 1, S.ef ⁻¹' ΩD⟩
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
      ∀ f, P f = f → (∀ i z, f i z ∈ G.lie) → f ≠ 0 →
        0 < (pairForm1 (aC S) (cinv P Δ f) f).re ∧ 0 < (pairForm1 (aC S) (Δ f) f).re := by
  classical
  intro d P Δ H F A R hKD hMD hKG hRhalf f hfP hfR hf0
  let K := cinv P Δ
  let K₀ := WalkIdentities.G0 H F
  let L := WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H F
  let B := pairForm1 (N := N) (n := SequenceAverages.N0 S) (aC S)
  have hP (g : Forms) : P (P g) = P g := piF1_idem hG d.ΩD g
  have hEnergy := BlockFormDirichlet.LayerBump.retained_vector_energy_real
    S hG d rfl rfl hU hKD hMD hW hQ
  have hKreal (g : Forms) (hgP : P g = g) (hgR : ∀ i z, g i z ∈ G.lie) :
      ∀ i z, K g i z ∈ G.lie :=
    BlockFormDirichlet.GsD_mem_lie_of_pair_real S hG d hKG hEnergy g hgP hgR
  have hΔR (g : Forms) (hgP : P g = g) (hgR : ∀ i z, g i z ∈ G.lie) :
      ∀ i z, P (Δ g) i z ∈ G.lie := by
    apply lie_of_pair_real S hG
    · intro i z
      change (bondsOf d.ΩD i).indicator (fun w => piProj hG (Δ g i w)) z ∈ G.lieC
      by_cases hz : z ∈ bondsOf d.ΩD i
      · rw [Set.indicator_of_mem hz]
        exact proj_mem hG _
      · rw [Set.indicator_of_notMem hz]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    · intro v hv
      have ht : B (P (Δ g)) v = B (P v) (Δ g) :=
        (piF1_symm hG d.ΩD (aC S) (Δ g) v).trans (pairForm1_symm (aC S) (Δ g) (P v))
      change (B (P (Δ g)) v).im = 0
      rw [ht]
      exact hEnergy (P v) g (hP v) hgP (piF1_preserves_lie hG d.ΩD v hv) hgR
  have hApprox (g : Forms) (hgP : P g = g) (hgR : ∀ i z, g i z ∈ G.lie) :
      (∀ i z, K₀ g i z ∈ G.lie) ∧ (g ≠ 0 → 0 < (B (K₀ g) g).re) :=
    retained_vector_first_approx_positive hG hM hR hme heM hD hGc U hLocal g hgP hgR
  have hCorner : P * K₀ = K₀ := retained_vector_first_approx_left_corner hG hM hR hme heM hD U
  have hFirst := first_remainder_vec_dirichlet hM hR hme heM hD hG U hM₂ hRM hn hRMq hKq
  have hRem (g : Forms) (hgP : P g = g) : P (Δ (K₀ g)) = g - R g := by
    have he := LinearMap.congr_fun hFirst g
    change P (Δ (K₀ g)) = P g - P (L g) at he
    change P (Δ (K₀ g)) = g - P (L (P g))
    rw [hgP]
    rwa [hgP] at he
  have hRreal (g : Forms) (hgP : P g = g) (hgR : ∀ i z, g i z ∈ G.lie) :
      ∀ i z, R g i z ∈ G.lie := by
    have he : R g = g - P (Δ (K₀ g)) := by rw [hRem g hgP, sub_sub_cancel]
    rw [he]
    have hfK : P (K₀ g) = K₀ g := LinearMap.congr_fun hCorner g
    exact fun i z => hG.add_mem _ (hgR i z) _
      (G.neg_mem_lie (hΔR (K₀ g) hfK (hApprox g hgP hgR).1 i z))
  have hK_eq (g : Forms) (hgP : P g = g) : K (P (Δ g)) = g := by
    change cinv P Δ (P (Δ g)) = g
    rw [cinv_P (hP : ∀ u, P (P u) = P u)]
    have he := cinv_T_P (P := P) (T := Δ) hP hKG g
    rwa [hgP] at he
  have hKP (g : Forms) : K (P g) = K g := cinv_P hP g
  have hRP (g : Forms) : R (P g) = R g := by
    change P (L (P (P g))) = P (L (P g))
    rw [hP]
  have hPR (g : Forms) : P (R g) = R g := hP (L (P g))
  have hPos (g : Forms) (hgP : P g = g) (hgR : ∀ i z, g i z ∈ G.lie) (hg0 : g ≠ 0) :
      0 < (B (K g) g).re :=
    retained_vector_green_positive_of_corner hG d.ΩD K K₀ R hKP hCorner hRP hPR hKreal hRreal
      (fun u hu huR => (hApprox u hu huR).1) (GsD_symm S hG d hKD hMD hKG)
      (fun u hu => by rw [← hRem u hu]; exact hK_eq _ (LinearMap.congr_fun hCorner u))
      (fun u hu huR => (hApprox u hu huR).2) hRhalf g hgP hgR hg0
  refine ⟨hPos f hfP hfR hf0, ?_⟩
  let g := P (Δ f)
  have hgf : K g = f := hK_eq f hfP
  have hg0 : g ≠ 0 := fun he => hf0 (hgf.symm.trans (by rw [he, map_zero]))
  have hp := hPos g (hP _) (hΔR f hfP hfR) hg0
  change 0 < (B (K g) (P (Δ f))).re at hp
  rw [hgf] at hp
  have hpair : B f (P (Δ f)) = B (Δ f) f := by
    rw [← piF1_symm hG d.ΩD (aC S) f (Δ f), hfP]
    exact pairForm1_symm _ _ _
  rwa [hpair] at hp

end CoreLean.WalkLocal
