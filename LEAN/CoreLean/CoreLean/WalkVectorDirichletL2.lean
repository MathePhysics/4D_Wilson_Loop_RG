module

public import CoreLean.WalkVectorDirichletAdjoint

@[expose] public section

/-! The Hilbert–Schmidt contraction of the compressed vector remainder. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators CompressedInverse ConcretePairing PairConcrete SequenceSymmetry BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms
-- The left projection is already included in each factor bound.
/-- The compressed remainder and its transpose have exponential
single-block bounds. The same estimates give the half contraction in
the physical Hilbert–Schmidt norm. -/
theorem vector_dirichlet_remainder_bounds
    (U : Config N (SequenceAverages.N0 S)) (hU : ∀ i x, U i x ∈ G.complexified) (hM3 : 3 ≤ S.mM)
    {b c δ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ * S.dF y.1 z.1)) ≤ c)
    (hsize : (N : ℝ) ^ 3 * (48 * (Real.sqrt N * b) * c) ^ 2 ≤ 1 / 4) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let V := vectorDirichletFactor hM hR hme heM hD hG U
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let A := Asop S hG U
    let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
    let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
    let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
      (vectorCubeGreen hM hR hme heM hD hG U)) * P
    let Rt : Op := ∑ q, P * Vt q * P
    let d : Data S N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, D⟩
    UnitG' S hG d → UnitMD S hG d →
    (∀ q (hq : (toDomainsDirichlet S hM hR hD).InD q),
      let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      let C := scalarCubeDir (S := S) hM hR hme heM hD q
      let dT : Data T N := ⟨fun _ => True, fun W => LogM (W : Mat), U, 0, 1, C⟩
      UnitG' T hG dT ∧ UnitMD T hG dT ∧
        IsUnit (ckern (piF1 hG C) (vectorCubeOp hM hR hme heM hD hG U q))) →
    (∀ q (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(P * V q) J i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ q (p : Bp S) (J : Forms) (m : ℝ), P J = J → (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖(P * Vt q) J i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, let B := 48 * (Real.sqrt N * b) * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m
      ‖R J i x‖ ≤ B ∧ ‖Rt J i x‖ ≤ B) ∧
    ∀ f : Forms,
      √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (R f i x)) ≤
        (1 / 2) * √(∑ x, SequenceAverages.a0 S ^ 4 * ∑ i, hs2 (f i x)) := by
  classical
  dsimp only
  intro hG' hBlock hCube hV hVt
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let V := vectorDirichletFactor hM hR hme heM hD hG U
  let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
  let A := Asop S hG U
  let Δ := DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D (aC_ne S)
  let H : (WalkBridge.toScales S hM hR).Idx → Op := fun q => HL (hWDir S hM hR hD q)
  let R := (P * WalkIdentities.RG A (A - Δ) (vectorCubeProjectionPart hM hR hme heM hD hG U) H
    (vectorCubeGreen hM hR hme heM hD hG U)) * P
  let L (q : (WalkBridge.toScales S hM hR).Idx) := P * V q * P
  let Lt (q : (WalkBridge.toScales S hM hR).Idx) := P * Vt q * P
  let a := SequenceAverages.a0 S
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let d (y z : Bp S) : ℝ := S.dF y.1 z.1
  let b' := Real.sqrt N * b
  have hb' : 0 ≤ b' := mul_nonneg (Real.sqrt_nonneg _) hb
  have hAdj := vector_dirichlet_factor_families_adjoint hG hM hR hme heM hD U hU hG' hBlock hCube
  have hSumR : ∑ q, L q = R := by
    dsimp only [L, R, WalkIdentities.RG]
    rw [Finset.mul_sum, Finset.sum_mul]
    rfl
  have hpair (g u : Forms) :
      ∑ x, ∑ i, ntr ((∑ q, L q) g i x * u i x) =
        ∑ x, ∑ i, ntr (g i x * (∑ q, Lt q) u i x) := by
    have he (g u : Forms) : pairForm1 (aC S) g u = (aC S) ^ 4 * ∑ x, ∑ i, ntr (g i x * u i x) := by
      simp only [pairForm1_apply', wpair_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hv : WalkIdentities.IsAdj (pairForm1 (aC S)) (∑ q, L q) (∑ q, Lt q) :=
      WalkIdentities.IsAdj.sum Finset.univ hAdj
    have hp := hv g u
    rw [he, he] at hp
    exact mul_left_cancel₀ (pow_ne_zero _ (aC_ne S)) hp
  have hPN (J : Forms) (m : ℝ) (hj : ∀ i x, ‖J i x‖ ≤ m) (i : Fin 4) (x : Fine) :
      ‖P J i x‖ ≤ Real.sqrt N * m := by
    change ‖(bondsOf D i).indicator (fun z => piProj hG (J i z)) x‖ ≤ _
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx]
      exact (WalkGSeries.norm_piProj_le hG _).trans
        (mul_le_mul_of_nonneg_left (hj i x) (Real.sqrt_nonneg _))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) ((norm_nonneg _).trans (hj i x))
  have hPS (J : Forms) (p : Bp S) (hj : ∀ i x, bl x ≠ p → J i x = 0)
      (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ p.1) : P J i x = 0 := by
    change (bondsOf D i).indicator (fun z => piProj hG (J i z)) x = 0
    by_cases hz : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, hj i x (fun e => hx (congrArg Subtype.val e))]
      simpa using proj_smul hG (0 : ℂ) (0 : Mat)
    · exact Set.indicator_of_notMem hz _
  have hL (q : (WalkBridge.toScales S hM hR).Idx) (p : Bp S)
      (J : Forms) (m : ℝ) (hj : ∀ i x, ‖J i x‖ ≤ m)
      (hs : ∀ i x, bl x ≠ p → J i x = 0) :
      (p ∉ ptsB hM hR q → L q J = 0) ∧
        ∀ i x, ‖L q J i x‖ ≤ b' * Real.exp (-(δ * d (bl x) p)) * m := by
    constructor
    · intro hp
      have hsrc (i x) (hx : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ≠ p) :
          P J i x = 0 := hPS J p hs i x (fun e => hx (Subtype.ext e))
      change P (V q (P J)) = 0
      rw [vector_dirichlet_factor_vanish hM hR hme heM hD hG U q hp (P J) hsrc, map_zero]
    · intro i x
      have h := hV q p (P J) (Real.sqrt N * m) (hPN J m hj) (hPS J p hs) i x
      exact h.trans_eq (by dsimp only [b', d, bl]; ring)
  have hLout (q : (WalkBridge.toScales S hM hR).Idx) (J : Forms) (i : Fin 4)
      (x : Fine) (hx : bl x ∉ ptsB hM hR q) : Lt q J i x = 0 := by
    change (bondsOf D i).indicator (fun z => piProj hG (Vt q (P J) i z)) x = 0
    by_cases hz : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, vector_dirichlet_transpose_vanish hM hR hme heM hD hG U q (P J) i x hx]
      simpa using proj_smul hG (0 : ℂ) (0 : Mat)
    · exact Set.indicator_of_notMem hz _
  have hLt (q : (WalkBridge.toScales S hM hR).Idx) (p : Bp S)
      (J : Forms) (m : ℝ) (hj : ∀ i x, ‖J i x‖ ≤ m)
      (hs : ∀ i x, bl x ≠ p → J i x = 0) (i : Fin 4) (x : Fine) :
      ‖Lt q J i x‖ ≤ b' * Real.exp (-(δ * d (bl x) p)) * m := by
    have h := hVt q p (P J) (Real.sqrt N * m) (piF1_idem hG D J) (hPN J m hj) (hPS J p hs) i x
    exact h.trans_eq (by dsimp only [b', d, bl]; ring)
  refine ⟨?_, ?_⟩
  · intro p J m hj hs i x
    have hs' (j : Fin 4) (z : Fine) (hz : bl z ≠ p) : J j z = 0 :=
      hs j z (fun e => hz (Subtype.ext e))
    have hForward := WalkGSeries.sum_blocks L (ptsB hM hR) bl d hb'
      (card_ptsB_le hM hR hM3) hL p J m hj hs' i x
    have hTranspose := WalkGSeries.sum_blocks_on_output Lt (ptsB hM hR) bl d hb'
      (card_ptsB_le hM hR hM3) hLout hLt p J m hj hs' i x
    rw [hSumR] at hForward
    exact ⟨hForward, hTranspose⟩
  intro f
  have h₂ := WalkGSeries.remainder_L2_of_transpose_output (a ^ 4) (by positivity)
    L Lt hpair (ptsB hM hR) bl d hb' hc (card_ptsB_le hM hR hM3) hsum hL hLout hLt f
  rw [hSumR] at h₂
  let normSq := ∑ x, a ^ 4 * ∑ i, hs2 (f i x)
  have hn : 0 ≤ normSq := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hs2_nonneg _)
  have hle : ∑ x, a ^ 4 * ∑ i, hs2 (R f i x) ≤ (1 / 4) * normSq := by
    refine h₂.trans ?_
    have he : (N : ℝ) ^ 3 * (48 * b' * c) * (48 * b' * c) ≤ 1 / 4 :=
      (show (N : ℝ) ^ 3 * (48 * b' * c) * (48 * b' * c) = (N : ℝ) ^ 3 * (48 * b' * c) ^ 2 by ring).le.trans hsize
    exact mul_le_mul_of_nonneg_right he hn
  change √(∑ x, a ^ 4 * ∑ i, hs2 (R f i x)) ≤ (1 / 2) * √normSq
  refine (Real.sqrt_le_sqrt hle).trans_eq ?_
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end WalkLocal
end CoreLean
