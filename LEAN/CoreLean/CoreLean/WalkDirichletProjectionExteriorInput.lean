import CoreLean.WalkDirichletProjectionLocalOutside

/-! Reading the clipped projection on the inner stencil for sources
on original blocks outside the cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 2500000 in
-- Sum over all local blocks met by the original exterior source.
/-- The converse direction of the exterior clipped-kernel estimate.
The inner output block has the same spacing in the two sequences.
The exterior source can meet several local blocks, which are summed
with the local exponential summability bound. -/
theorem clipped_order_minus_two_exterior_source_bound
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yi : Finset (Bp S)) (hYi : Yi ⊆ projectionNearF hM hR q) (A : Op)
    {b ρ c : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) :
    let T := cubeT hM hR hq hme heM
    let O := outF hM hR (q := q)
    let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
    BB (aB T) (dB T) (show Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) from A)
      (nrmB T) (nrmB T) Finset.univ Finset.univ b (-2) ρ →
    BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A (hmul (blkI S O) f)))
      (nrmB S) (nrmB S) Yi O (b * Real.exp (2 * ρ) * c * Real.exp (-(ρ / 4 * gap))) (-2) (ρ / 4) := by
  classical
  dsimp only
  intro hsum hA
  let T := cubeT hM hR hq hme heM
  let O := outF hM hR (q := q)
  let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
  let B := b * Real.exp (2 * ρ) * c * Real.exp (-(ρ / 4 * gap))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine BB_src_pieces A hB Yi O ?_
  intro f p hp m hm hf hbound y hy
  have h₀ := projectionNearF_distance hM hR hq hML y (hYi hy)
  have hn0 := inF_near hM hR hq y h₀.1
  have hnear : dist (S.ef y.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    linarith only [hn0, sM_pos (S := S) q.1]
  let yT : Bp T := ⟨y.1, (detB_near_iff hM hR hq hme heM hnear).mpr y.2⟩
  have ha : aB T yT = aB S y := by
    change (S.L : ℝ) ^ T.toDomSeq.sc y.1 = (S.L : ℝ) ^ S.toDomSeq.sc y.1
    rw [sc_near_eq hM hR hq hme heM hnear]
  have hpos : 0 ≤ B * (aB S y) ^ (-2 : ℤ) * Real.exp (-(ρ / 4 * dB S y p)) * m := by
    have h := (zpow_pos (aB_pos S y) (-2 : ℤ)).le
    positivity
  refine nrmB_le_of hpos fun x hx => ?_
  have hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT.1) yT.1 := by
    have hn : blkI S (inF hM hR (q := q)) x ≠ 0 := by
      rw [blkI_of_mem _ hx, if_pos h₀.1]
      norm_num
    have hxnear := blkI_ne_near hM hR hq (inF_near hM hR hq) hn
    have hbc := (bc_local_eq hM hR hq hme heM hxnear).trans (bc_of_mem_blk S.toDomSeq y.2 hx)
    have he := mem_blk_bc T x
    rwa [hbc] at he
  let FT : Site (SequenceAverages.N0 T) → Mat := f
  let AT : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) := A
  let E := Real.exp (2 * ρ) * Real.exp (-(ρ / 4 * gap)) * Real.exp (-(ρ / 4 * dB S y p))
  have hg : gap ≤ dB S y p := h₀.2 p.1 ((Finset.mem_filter.mp hp).2)
  have hterm (z : Bp T) : Real.exp (-(ρ * dB T yT z)) * nrmB T FT z ≤
      E * m * Real.exp (-(ρ / 2 * dB T yT z)) := by
    by_cases hmeet : ∃ t ∈ Blk T.toDomSeq (T.toDomSeq.sc z.1) z.1, t ∈ block(p.1)
    swap
    · have hzero : nrmB T FT z = 0 := by
        refine le_antisymm (nrmB_le_of le_rfl fun t ht => ?_) (nrmB_nonneg _ _)
        have hz := hf t (fun h => hmeet ⟨t, ht, h⟩)
        rw [show FT t = f t from rfl, hz, norm_zero]
      rw [hzero, mul_zero]
      dsimp only [E]
      positivity
    obtain ⟨t, ht, htp⟩ := hmeet
    have hdist : dB S y p ≤ dB T yT z + 4 := by
      have h₁ : S.dF y.1 z.1 ≤ dB T yT z := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
      have h₂ := dF_bc_le T t
      rw [bc_of_mem_blk T.toDomSeq z.2 ht, T.dF_comm t z.1] at h₂
      have h₃ := dF_bc_le S t
      rw [bc_of_mem_blk S.toDomSeq p.2 htp] at h₃
      have h₄ := (dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) z.1 t).trans h₂
      have h₅ := S.dF_triangle y.1 z.1 p.1
      have h₆ := S.dF_triangle z.1 t p.1
      change S.dF y.1 p.1 ≤ dB T yT z + 4
      linarith only [h₁, h₃, h₄, h₅, h₆]
    have hex : Real.exp (-(ρ * dB T yT z)) ≤ E * Real.exp (-(ρ / 2 * dB T yT z)) := by
      dsimp only [E]
      simp only [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hdist (show 0 ≤ ρ / 2 by positivity),
        mul_le_mul_of_nonneg_left hg (show 0 ≤ ρ / 4 by positivity)]
    have hnorm : nrmB T FT z ≤ m := nrmB_le_of hm (fun t _ => hbound t)
    exact (mul_le_mul hex hnorm (nrmB_nonneg _ _) (by dsimp only [E]; positivity)).trans_eq (by ring)
  have key := ((hA FT yT).2 (Finset.mem_univ yT))
  rw [ha] at key
  refine (norm_le_nrmB (AT FT) yT hxT).trans (key.trans ?_)
  have hb' : 0 ≤ b * (aB S y) ^ (-2 : ℤ) := mul_nonneg hb (zpow_pos (aB_pos S y) _).le
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hterm z) hb').trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum yT) (by dsimp only [E]; positivity)) hb').trans_eq ?_
  dsimp only [B, E]
  ring

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

set_option maxHeartbeats 3200000 in
-- Join the inner comparison with separation in each exterior direction.
/-- Bilateral mixed-derivative comparison of the projections between
an inner stencil and all original blocks. The exterior terms use the
distance gap and have the same inverse walk-size factor as the inner
comparison. -/
theorem block_dirichlet_projection_difference_bilateral
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yi : Finset (Bp S)) (hYi : Yi ⊆ projectionNearF hM hR q)
    (κ ν : Fin 4) {b bG bL ρ c : ℝ}
    (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hρ : 0 < ρ) (hc : 0 ≤ c)
    (hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let W : Op := DbwL S U ν
    let A : Op := DfwL S U κ * (P - Pl) * W
    let I := inF hM hR (q := q)
    let M := (S.L : ℝ) ^ S.mM
    let K := b + (16 * (S.L : ℝ) ^ 3 / ρ) *
      (bG + bL * ((S.L : ℝ) ^ 4 * Real.exp (3 * ρ) + Real.exp (2 * ρ) * c))
    (∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 2 * dB T y z)) ≤ c) →
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (A (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) I Yi (b / M) (-2) (ρ / 4) →
    BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A (hmul (blkI S I) f)))
      (nrmB S) (nrmB S) Yi I (b / M) (-2) (ρ / 4) →
    BB (aB S) (dB S) (DfwL S U κ * P * W : Op)
      (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) ρ →
    BB (aB T) (dB T) (show Module.End ℂ (Site (SequenceAverages.N0 T) → Mat) from DfwL S U κ * Pl * W)
      (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) ρ →
    BB (aB S) (dB S) (fun f => A (hmul (blkI S Yi) f)) (nrmB S) (nrmB S)
      Finset.univ Yi (K / M) (-2) (ρ / 4) ∧
    BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A f)) (nrmB S) (nrmB S)
      Yi Finset.univ (K / M) (-2) (ρ / 4) := by
  classical
  dsimp only
  intro hsum hI hIt hG₀ hL₀
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let W : Op := DbwL S U ν
  let G : Op := DfwL S U κ * P * W
  let L : Op := DfwL S U κ * Pl * W
  let A : Op := DfwL S U κ * (P - Pl) * W
  let I := inF hM hR (q := q)
  let O := outF hM hR (q := q)
  let M := (S.L : ℝ) ^ S.mM
  let gap := M / (4 * (S.L : ℝ) ^ 3)
  let k := 16 * (S.L : ℝ) ^ 3 / ρ
  let eG := Real.exp (-(ρ / 2 * gap))
  let eL := Real.exp (-(ρ / 4 * gap))
  let CL := (S.L : ℝ) ^ 4 * Real.exp (3 * ρ)
  let CT := Real.exp (2 * ρ) * c
  let K := b + k * (bG + bL * (CL + CT))
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hM₀ : 0 < M := pow_pos hL _
  have hbM : 0 ≤ b / M := div_nonneg hb hM₀.le
  have hEL : eL ≤ k / M := by
    have hz : 0 < ρ / 4 * gap := by dsimp only [gap]; positivity
    dsimp only [eL]
    rw [Real.exp_neg]
    refine (inv_anti₀ hz ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))).trans_eq ?_
    dsimp only [k, gap]
    field_simp [hL.ne', hρ.ne', hM₀.ne']
    <;> ring
  have hEG : eG ≤ k / M := by
    refine (Real.exp_le_exp.mpr ?_).trans hEL
    dsimp only [gap]
    nlinarith only [mul_nonneg hρ.le (show 0 ≤ M / (4 * (S.L : ℝ) ^ 3) by positivity)]
  have hcoef (C : ℝ) (hC : 0 ≤ C) (hle : C ≤ CL + CT) :
      b / M + bG * eG + bL * C * eL ≤ K / M := by
    calc
      _ ≤ b / M + bG * (k / M) + (bL * (CL + CT)) * (k / M) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hEG hbG))
          (mul_le_mul (mul_le_mul_of_nonneg_left hle hbL) hEL (Real.exp_nonneg _) (by positivity))
      _ = _ := by dsimp only [K]; ring
  have hn (f : Form) (y : Bp S) := nrmB_nonneg f y
  constructor
  · have hforward := block_dirichlet_projection_difference_all_outputs hM hR hme heM hD hG
      U q hq hML Yi hYi κ ν hbM hbG hbL hρ.le hεS hεT hI hG₀ hL₀
    have hforward' : BB (aB S) (dB S) (fun f => A (hmul (blkI S Yi) f)) (nrmB S) (nrmB S)
        Finset.univ Yi (b / M + bG * eG + bL * CL * eL) (-2) (ρ / 4) := by
      refine BB_mono hn (aB_pos S) (le_of_eq ?_) hforward
      dsimp only [eG, eL, gap, CL, M]
      ring
    exact BB_mono hn (aB_pos S) (hcoef CL (by dsimp only [CL]; positivity)
      (le_add_of_nonneg_right (by dsimp only [CT]; positivity))) hforward'
  · have hfar (y : Bp S) (hy : y ∈ Yi) (p : Bp S) (hp : p ∈ O) : gap ≤ dB S y p :=
      (projectionNearF_distance hM hR hqt hML y (hYi hy)).2 p.1 (Finset.mem_filter.mp hp).2
    have hG' := BB_gain hn hρ.le (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le)
      hfar (BB_blk_out (BB_blk_in hbG hG₀))
    have hGo := BB_rate_mono (dB_nonneg S) hn
      (fun y _ => mul_nonneg (mul_nonneg hbG (Real.exp_nonneg _)) (zpow_pos (aB_pos S y) _).le)
      (by linarith only [hρ] : ρ / 4 ≤ ρ / 2) hG'
    have hLo := clipped_order_minus_two_exterior_source_bound hM hR hme heM hqt hML Yi hYi
      L hbL hρ.le hc hsum hL₀
    have hsplit : A = G - L := by simp only [A, G, L, mul_sub, sub_mul]
    have hO : BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (A (hmul (blkI S O) f)))
        (nrmB S) (nrmB S) Yi O (bG * eG + bL * CT * eL) (-2) (ρ / 4) := by
      have hLo' : BB (aB S) (dB S) (fun f => hmul (blkI S Yi) (L (hmul (blkI S O) f)))
          (nrmB S) (nrmB S) Yi O (bL * CT * eL) (-2) (ρ / 4) := by
        refine BB_mono hn (aB_pos S) (le_of_eq ?_) hLo
        dsimp only [CT, eL]
        ring
      refine BB_congr (fun f => ?_) (BB_add (fun f g y => nrmB_add_le f g y) hn hGo (BB_neg_nrmB hLo'))
      change hmul (blkI S Yi) (G (hmul (blkI S O) f)) + -hmul (blkI S Yi) (L (hmul (blkI S O) f)) =
        hmul (blkI S Yi) (A (hmul (blkI S O) f))
      rw [hsplit, LinearMap.sub_apply, hmul_sub', sub_eq_add_neg]
    intro f y
    refine ⟨fun hy => by rw [nrmB_blkI, if_neg hy], fun hy => ?_⟩
    rw [nrmB_blkI, if_pos hy]
    have hf : f = hmul (blkI S I) f + hmul (blkI S O) f := by
      funext x
      let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
      by_cases hp : inC hM hR (q := q) p.1 = 0
      · have hpi : p ∉ I := by simp [I, inF, hp]
        have hpo : p ∈ O := by simp [O, outF, hp]
        simp [hmul, blkI, ← show p = ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ from rfl, hpi, hpo]
      · have hpi : p ∈ I := by simp [I, inF, hp]
        have hpo : p ∉ O := by simp [O, outF, hp]
        simp [hmul, blkI, ← show p = ⟨bc S.toDomSeq x, bc_mem_detB S x⟩ from rfl, hpi, hpo]
    have ha : A f = A (hmul (blkI S I) f) + A (hmul (blkI S O) f) :=
      (congrArg A hf).trans (map_add A _ _)
    have hi := (hIt f y).2 hy
    have ho := (hO f y).2 hy
    rw [nrmB_blkI, if_pos hy] at hi ho
    let weight (p : Bp S) := Real.exp (-(ρ / 4 * dB S y p)) * nrmB S f p
    have hsumI : ∑ p ∈ I, weight p ≤ ∑ p : Bp S, weight p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I)
        (fun p _ _ => mul_nonneg (Real.exp_nonneg _) (hn f p))
    have hsumO : ∑ p ∈ O, weight p ≤ ∑ p : Bp S, weight p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ O)
        (fun p _ _ => mul_nonneg (Real.exp_nonneg _) (hn f p))
    have hay := (zpow_pos (aB_pos S y) (-2 : ℤ)).le
    have hCT₀ : 0 ≤ CT := by dsimp only [CT]; positivity
    have hOut : 0 ≤ bG * eG + bL * CT * eL := by dsimp only [eG, eL]; positivity
    rw [ha]
    refine (nrmB_add_le _ _ _).trans ((add_le_add hi ho).trans ?_)
    change b / M * aB S y ^ (-2 : ℤ) * (∑ p ∈ I, weight p) +
      (bG * eG + bL * CT * eL) * aB S y ^ (-2 : ℤ) * (∑ p ∈ O, weight p) ≤ _
    refine (add_le_add (mul_le_mul_of_nonneg_left hsumI (mul_nonneg hbM hay))
      (mul_le_mul_of_nonneg_left hsumO (mul_nonneg hOut hay))).trans ?_
    rw [← add_mul, ← add_mul]
    rw [← add_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcoef CT hCT₀ (le_add_of_nonneg_left (by dsimp only [CL]; positivity))) hay)
      (Finset.sum_nonneg fun p _ => mul_nonneg (Real.exp_nonneg _) (hn f p))

end WalkLocal
end CoreLean
