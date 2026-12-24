module

public import CoreLean.RetainedWalkUnitsMixed

@[expose] public section

/-! Local profiles for the principal signed source of a mixed walk factor. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SmallFieldBlocks SequenceAverages Transports SFBounds SequenceOperators PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "J" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxHeartbeats 4200000 in
-- Use the enlarged source for the mixed derivative and its individual blocks for the value.
/-- The value and first differences of the principal signed-source
response near an ambient output block. -/
theorem retained_walk_unit_mixed_principal_near {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {q : (toScales S hM hR).Idx} (hq : (toDomains S hM hR).InD q)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hGeo : RetainedWalkCubeLocalGeometry hM hR hme heM hq ΩD)
    {U V W : Cfg} {δ Ch β ε B₀ Bβ Bε₀ Bεβ : ℝ}
    (hδ : 0 ≤ δ) (hB₀ : 0 ≤ B₀) (hBε₀ : 0 ≤ Bε₀)
    (y p : Bp S) (hy : y.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hp : p.1 ∈ tcube S q.1 (cubeC hM hR (q := q)) 0)
    (hNear : RetainedWalkCubeNeighbourhood q.1 (cubeC hM hR (q := q)) δ Ch y p)
    (f : J) {H : ℝ} (hH : 0 ≤ H) (hfLie : ∀ z, f z ∈ G.lieC)
    (hfSupp : ∀ z ∉ walkCubeEnlargedBlock p, f z = 0)
    (hfHolder : holderNorm S.L (S.toDomSeq.sc p.1) V ε (fun (_ : Unit) => f) ≤ H)
    (d : Bool) (i : Fin 4) :
    let T := cubeT hM hR hq hme heM
    let Ω := cubeSmallFieldDomain hM hR hme heM (r := 0) hq ΩD
    let D := T.ef ⁻¹' Ω
    (∀ z, z ∉ D → f z = 0) →
    (∀ κ z, z ∈ nearD T D → U κ z = W κ z) →
    CubeSmallFieldOperatorAgreement (S := T) hG D U W →
    ScalarPhysicalPropagatorClaims (S := T) hG Ω V W δ β ε B₀ Bβ Bε₀ Bεβ →
    let K : Module.End ℂ J := Gp T hG (fun _ => True) logM U 1 D
    let v := K (signedDiff (T := S) d (aC S) U i f)
    let a := a0 S * aB S y
    let E := Real.exp (34 * S.L * δ) * Real.exp (-(δ * dB S y p))
    let Nc := 3 * (8 * (S.L : ℝ) + 2)^4
    ∀ z : Fine, Blocks.dinf z y.1 ≤ 4 * S.L ^ S.toDomSeq.sc y.1 →
      ‖v z‖ ≤ Nc * B₀ * ((S.L : ℝ) * a) * E * ‖f‖ ∧
      ∀ b κ, ‖signedDiff (T := S) b (aC S) U κ v z‖ ≤ Bε₀ * E * (H + ‖f‖) := by
  classical
  intro T Ω D hfDom hUW hOps hBounds K v a E Nc z hz
  let c := cubeC hM hR (q := q)
  let K' : Module.End ℂ J := Gp T hG (fun _ => True) logM W 1 D
  let P : Module.End ℂ J := physicalScalarDifference T W d i
  let L : Module.End ℂ J := K' * P
  have hInput : signedDiff (T := S) d (aC S) U i f = physicalScalarDifference T W d i f :=
    (signedDiff_frame_eq (T := T) d (aC T) i hUW f hfDom).trans
      (physicalScalarDifference_apply (S := T) W d i f).symm
  have hv : v = L f := by
    change K (signedDiff (T := S) d (aC S) U i f) = _
    rw [hInput]
    exact congrArg (fun P : Module.End ℂ J => P (physicalScalarDifference T W d i f)) hOps.scalar
  let zB : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  have hzBlock : z ∈ block[zB] := mem_blk_bc S z
  have hzNear : zB ∈ walkCubeNearBlocks y := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, z, hzBlock, hz⟩
  have hzSelf := mem_blk_bc S zB.1
  rw [bc_of_detB S zB.2] at hzSelf
  obtain ⟨zT, hzT, hzScale, hzBlk⟩ := retained_walk_unit_local_block hGeo zB
    (tcube_mono S q.1 c (by decide : 1 ≤ 3) (((hNear.1 y hy).2.2 zB hzNear).2 hzSelf))
  have hzMem : z ∈ Blk T.toDomSeq (T.toDomSeq.sc zT.1) zT.1 := hzBlk ▸ hzBlock
  have hSpan : a0 T * aB T zT ≤ S.L * a := by
    rw [hzScale]
    exact (mul_le_mul_of_nonneg_left ((hNear.1 y hy).2.2 zB hzNear).1 (a0_pos S).le).trans_eq (by
      unfold a
      change a0 S * (S.L * aB S y) = _
      ring)
  have haT : 0 ≤ a0 T * aB T zT := mul_nonneg (a0_pos T).le (aB_pos T zT).le
  have ha : 0 ≤ a := mul_nonneg (a0_pos S).le (aB_pos S y).le
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hDecay (r : Bp S) (hr : r ∈ walkCubeNearBlocks p) (rT : Bp T) (hrT : rT.1 = r.1) :
      Real.exp (-(δ * dB T zT rT)) ≤ E := by
    have hDist : dB S zB r ≤ dB T zT rT := by
      change S.dF zB.1 r.1 ≤ T.dF zT.1 rT.1
      rw [hzT, hrT]
      exact hGeo.distance _ _
    exact (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hDist hδ))).trans
      (hNear.2.1 z hz r hr).1
  have hZero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  constructor
  · rw [hv]
    let blocks := walkCubeNearBlocks p
    let vBlock (w : Bp S) : J := Set.indicator (↑block[w] : Set Fine) f
    have hSplit : ∑ w ∈ blocks, vBlock w = f := retained_walk_unit_source_blocks p f
      (fun z hz => hfSupp z (not_lt_of_ge hz.le))
    have hCard : (blocks.card : ℝ) ≤ Nc := by
      dsimp only [blocks, Nc]
      exact_mod_cast (hNear.1 p hp).2.1
    let B := B₀ * (S.L * a) * E * ‖f‖
    have hTerm (w : Bp S) (hw : w ∈ blocks) : ‖L (vBlock w) z‖ ≤ B := by
      have hwSelf := mem_blk_bc S w.1
      rw [bc_of_detB S w.2] at hwSelf
      obtain ⟨wT, hwT, _, hwBlk⟩ := retained_walk_unit_local_block hGeo w
        (tcube_mono S q.1 c (by decide : 1 ≤ 3) (((hNear.1 p hp).2.2 w hw).2 hwSelf))
      have hwLie (x : Fine) : vBlock w x ∈ G.lieC := by
        simp only [vBlock, Set.indicator_apply]
        split
        · exact hfLie x
        · exact hZero
      have hwSupp (x : Fine) (hx : x ∉ Blk T.toDomSeq (T.toDomSeq.sc wT.1) wT.1) : vBlock w x = 0 := by
        rw [hwBlk] at hx
        exact Set.indicator_of_notMem hx _
      have hwVal (x : Fine) : ‖vBlock w x‖ ≤ ‖f‖ := by
        simp only [vBlock, Set.indicator_apply]
        split
        · exact norm_le_pi_norm f x
        · simp
      have hw := retained_walk_unit_signed_source hG hBounds zT wT z hzMem (vBlock w)
        (norm_nonneg f) hwLie hwSupp hwVal d i
      have hwEq : L (vBlock w) z = K' (signedDiff (T := T) d (aC T) W i (vBlock w)) z := by
        change K' (physicalScalarDifference T W d i (vBlock w)) z = _
        exact congrArg (fun f : J => K' f z) (physicalScalarDifference_apply (S := T) W d i (vBlock w))
      rw [hwEq]
      refine hw.trans ?_
      calc
        _ ≤ (B₀ * E) * ((S.L * a) * ‖f‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hDecay w ‹w ∈ blocks› wT hwT) hB₀)
            (mul_le_mul_of_nonneg_right hSpan (norm_nonneg _)) (mul_nonneg haT (norm_nonneg _))
            (mul_nonneg hB₀ hE)
        _ = _ := by dsimp only [B]; ring
    calc
      _ = ‖∑ w ∈ blocks, L (vBlock w) z‖ := by rw [← Finset.sum_apply, ← map_sum, hSplit]
      _ ≤ ∑ w ∈ blocks, ‖L (vBlock w) z‖ := norm_sum_le _ _
      _ ≤ ∑ _w ∈ blocks, B := Finset.sum_le_sum hTerm
      _ = (blocks.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Nc * B := mul_le_mul_of_nonneg_right hCard (by dsimp only [B]; positivity)
      _ = _ := by dsimp only [B]; ring
  · intro b κ
    obtain ⟨pT, hpT, hpScale, _⟩ := retained_walk_unit_local_block hGeo p
      (tcube_mono S q.1 c (by decide : 0 ≤ 3) hp)
    have hpSc : T.toDomSeq.sc pT.1 = S.toDomSeq.sc p.1 := hpT ▸ hGeo.scale p.1
      (tcube_mono S q.1 c (by decide : 0 ≤ 3) hp)
    have hfSupp' (x : Fine) (hx : aB T pT ≤ (Blocks.dinf x pT.1 : ℝ)) : f x = 0 := by
      rw [hpT, hpScale] at hx
      apply hfSupp
      show ¬Blocks.dinf x p.1 < S.L ^ S.toDomSeq.sc p.1
      unfold aB at hx
      exact not_lt_of_ge (by exact_mod_cast hx)
    have hH' : holderNorm T.L (T.toDomSeq.sc pT.1) V ε (fun (_ : Unit) => f) ≤ H := by
      rw [hpSc]
      exact hfHolder
    have hvSupp (x : Fine) (hx : x ∉ D) : v x = 0 := by
      let xT : Site (SequenceAverages.N0 T) := x
      have hvFix : piF0 hG D v = v :=
        (Gp_supp T hG U 1 D (fun _ => True) logM (signedDiff (T := S) d (aC S) U i f)).1
      let P : Site (SequenceAverages.N0 T) → Mat := fun t => piProj hG (v t)
      have hvx : D.indicator P xT = v x := congrFun hvFix xT
      exact hvx.symm.trans (Set.indicator_of_notMem hx P)
    have hFrame : signedDiff (T := S) b (aC S) U κ v =
        signedDiff (T := T) b (aC T) W κ (K' (signedDiff (T := T) d (aC T) W i f)) := by
      rw [show signedDiff (T := S) b (aC S) U κ v =
        signedDiff (T := T) b (aC T) W κ v from
          signedDiff_frame_eq (T := T) b (aC T) κ hUW v hvSupp, hv]
      change signedDiff (T := T) b (aC T) W κ (K' (physicalScalarDifference T W d i f)) = _
      exact congrArg (fun g : J => signedDiff (T := T) b (aC T) W κ (K' g))
        (physicalScalarDifference_apply (S := T) W d i f)
    rw [hFrame]
    refine (retained_walk_unit_mixed_signed_pointwise hG hBounds zT pT z hzMem f
      (norm_nonneg f) hH hfLie hfSupp' (norm_le_pi_norm f) hH' b d κ i).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hDecay p (retained_walk_unit_near_self p) pT hpT) hBε₀) (add_nonneg hH (norm_nonneg _))

end

end CoreLean.WalkLocal
