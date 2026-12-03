import CoreLean.WalkDirichletProjectionFar
import CoreLean.WalkProjIII
import CoreLean.WalkProjIIIHelp
import CoreLean.WalkProjIIIT5

/-! Reading a clipped projection at blocks outside the inner cube. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

private theorem inverse_square_spacing_ratio (T : SeqDom) (y z : Bp T) :
    aB T z ^ (-2 : ℤ) ≤ (T.L : ℝ) ^ 2 * aB T y ^ (-2 : ℤ) *
      Real.exp (2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) * dB T y z) := by
  have h := aB_dn T y z
  have h₀ := inv_nonneg.mpr (aB_pos T z).le
  have hx := pow_le_pow_left₀ h₀ h 2
  have hz (u : Bp T) : aB T u ^ (-2 : ℤ) = (aB T u)⁻¹ ^ 2 := by
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, inv_pow]
  rw [hz, hz]
  refine hx.trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
  congr 2
  push_cast
  ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form

open scoped Classical in
set_option maxHeartbeats 4800000 in
-- The two scale comparisons use the common source centre to transfer the inverse square.
/-- An order-minus-two clipped kernel, restricted to stencil inputs
and outside-cube outputs, has an exponentially small bound in the
blocks of the given sequence. -/
theorem clipped_order_minus_two_outside_bound
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (WalkBridge.toDomains S hM hR).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yi : Finset (Bp S)) (hYi : Yi ⊆ projectionNearF hM hR q)
    (A : Op) {b ρ : ℝ} (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεT : let T := cubeT hM hR hq hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hA : let T := cubeT hM hR hq hme heM
      BB (aB T) (dB T) A (nrmB T) (nrmB T) Finset.univ Finset.univ b (-2) ρ) :
    let O := outF hM hR (q := q)
    let D := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
    let B := b * (S.L : ℝ) ^ 4 * Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * D))
    BB (aB S) (dB S) (fun f => hmul (blkI S O) (A (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) O Yi B (-2) (ρ / 4) := by
  classical
  dsimp only
  let T := cubeT hM hR hq hme heM
  let O := outF hM hR (q := q)
  let D := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
  let B := b * (S.L : ℝ) ^ 4 * Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * D))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine BB_src_pieces A hB O Yi ?_
  intro f y₀ hy₀ m hm hsupp hf y hy
  have h₀ := projectionNearF_distance hM hR hq hML y₀ (hYi hy₀)
  have hynear := inF_near hM hR hq y₀ h₀.1
  have hy₀' : dist (S.ef y₀.1) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    linarith [sM_pos (S := S) q.1]
  let v₀ : Bp T := ⟨y₀.1, (detB_near_iff hM hR hq hme heM hy₀').mpr y₀.2⟩
  have hbc (z : Fine) (hz : z ∈ Blk S.toDomSeq (S.toDomSeq.sc y₀.1) y₀.1) : bc T.toDomSeq z = y₀.1 := by
    have hn : blkI S (inF hM hR (q := q)) z ≠ 0 := by
      rw [blkI_of_mem _ hz, ite_eq_left h₀.1]
      norm_num
    exact (bc_local_eq hM hR hq hme heM (blkI_ne_near hM hR hq (inF_near hM hR hq) hn)).trans
      (bc_of_mem_blk S.toDomSeq y₀.2 hz)
  have hz₀ (v : Bp T) (hv : v ≠ v₀) : nrmB T f v = 0 := by
    refine le_antisymm (nrmB_le_of le_rfl fun z hz => ?_) (nrmB_nonneg (S := T) f v)
    have he : f z = 0 := hsupp z fun h =>
      hv (Subtype.ext ((bc_of_mem_blk T.toDomSeq v.2 hz).symm.trans (hbc z h)))
    rw [he, norm_zero]
  have hg : D ≤ dB S y y₀ :=
    (h₀.2 y.1 (Finset.mem_filter.mp hy).2).trans_eq (S.dF_comm _ _)
  have hα : aB T v₀ = aB S y₀ := by
    have hsc := sc_near_eq hM hR hq hme heM hy₀'
    change (T.L : ℝ) ^ T.toDomSeq.sc y₀.1 = (S.L : ℝ) ^ S.toDomSeq.sc y₀.1
    rw [hsc] <;> rfl
  have hmT : nrmB T f v₀ ≤ m := nrmB_le_of hm (fun z _ => hf z)
  refine nrmB_le_of
    (mul_nonneg (mul_nonneg (mul_nonneg hB (zpow_pos (aB_pos S y) _).le) (Real.exp_pos _).le) hm)
    fun x hx => ?_
  let v : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
  let ds := dB S y y₀
  let dt := dB T v v₀
  let εS := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let εT := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  have hys : bc S.toDomSeq x = y.1 := bc_of_mem_blk S.toDomSeq y.2 hx
  have hdist : ds ≤ dt + 4 := by
    have h1 := dF_bc_le S x
    rw [hys, S.dF_comm x y.1] at h1
    have h2 : S.dF x (bc T.toDomSeq x) ≤ 2 := dF_bcT_le hM hR hq hme heM x
    have h3 : S.dF v.1 v₀.1 ≤ T.dF v.1 v₀.1 :=
      dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
    change S.dF y.1 y₀.1 ≤ T.dF (bc T.toDomSeq x) y₀.1 + 4
    dsimp only [v, v₀] at h3
    calc
      _ ≤ S.dF y.1 (bc T.toDomSeq x) + S.dF (bc T.toDomSeq x) y₀.1 :=
        S.dF_triangle y.1 (bc T.toDomSeq x) y₀.1
      _ ≤ (S.dF y.1 x + S.dF x (bc T.toDomSeq x)) + T.dF (bc T.toDomSeq x) y₀.1 :=
        add_le_add (S.dF_triangle y.1 x (bc T.toDomSeq x)) h3
      _ ≤ _ := by linarith only [h1, h2]
  have hrT := inverse_square_spacing_ratio T v₀ v
  have hsym : dB T v₀ v = dt := T.dF_comm _ _
  have hL : T.L = S.L := rfl
  rw [hα, hsym, hL] at hrT
  have hrS := inverse_square_spacing_ratio S y y₀
  have hscale : aB T v ^ (-2 : ℤ) ≤ (S.L : ℝ) ^ 4 * aB S y ^ (-2 : ℤ) *
      (Real.exp (2 * εS * ds) * Real.exp (2 * εT * dt)) := by
    refine hrT.trans ?_
    change (S.L : ℝ) ^ 2 * aB S y₀ ^ (-2 : ℤ) * Real.exp (2 * εT * dt) ≤ _
    calc
      _ ≤ (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * aB S y ^ (-2 : ℤ) * Real.exp (2 * εS * ds)) *
          Real.exp (2 * εT * dt) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrS (by positivity)) (Real.exp_pos _).le
      _ = _ := by ring
  have hexp : Real.exp (2 * εS * ds) * Real.exp (2 * εT * dt) * Real.exp (-(ρ * dt)) ≤
      Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * D)) * Real.exp (-(ρ / 4 * ds)) := by
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hS := mul_le_mul_of_nonneg_right hεS (dB_nonneg S y y₀)
    have hT := mul_le_mul_of_nonneg_right hεT (dB_nonneg T v v₀)
    have hdist' := mul_le_mul_of_nonneg_left hdist (by positivity : 0 ≤ 3 * ρ / 4)
    have hg' := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ ρ / 4)
    change 2 * εS * ds ≤ ρ / 4 * ds at hS
    change 2 * εT * dt ≤ ρ / 4 * dt at hT
    change ρ / 4 * D ≤ ρ / 4 * ds at hg'
    linarith only [hS, hT, hdist', hg']
  have hv := (hA f v).2 (Finset.mem_univ _)
  rw [Finset.sum_eq_single_of_mem v₀ (Finset.mem_univ _) (fun u _ hu => by rw [hz₀ u hu, mul_zero])] at hv
  refine (norm_le_nrmB (S := T) _ v (mem_blk_bc T x)).trans (hv.trans ?_)
  change b * aB T v ^ (-2 : ℤ) * (Real.exp (-(ρ * dt)) * nrmB T f v₀) ≤
    B * aB S y ^ (-2 : ℤ) * Real.exp (-(ρ / 4 * ds)) * m
  have hzT := (zpow_pos (aB_pos T v) (-2 : ℤ)).le
  have hzy := (zpow_pos (aB_pos S y) (-2 : ℤ)).le
  have hnf := nrmB_nonneg (S := T) f v₀
  calc
    _ ≤ b * ((S.L : ℝ) ^ 4 * aB S y ^ (-2 : ℤ) * (Real.exp (2 * εS * ds) * Real.exp (2 * εT * dt))) *
        (Real.exp (-(ρ * dt)) * m) := by
      gcongr
    _ = (b * (S.L : ℝ) ^ 4 * aB S y ^ (-2 : ℤ) * m) *
        (Real.exp (2 * εS * ds) * Real.exp (2 * εT * dt) * Real.exp (-(ρ * dt))) := by ring
    _ ≤ (b * (S.L : ℝ) ^ 4 * aB S y ^ (-2 : ℤ) * m) *
          (Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * D)) * Real.exp (-(ρ / 4 * ds))) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by dsimp only [B]; ring

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

open scoped Classical in
set_option maxHeartbeats 3600000 in
-- The outside norm is the sum of the small, separated global and local terms.
/-- Extend a mixed-derivative projection difference on the inner output
blocks to all output blocks for inputs in the cutoff stencil. -/
theorem block_dirichlet_projection_difference_all_outputs
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (Yi : Finset (Bp S)) (hYi : Yi ⊆ projectionNearF hM hR q)
    (κ ν : Fin 4) {b bG bL ρ : ℝ} (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hρ : 0 ≤ ρ)
    (hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 4) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Op := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let W : Op := DbwL S U ν
    let G : Op := DfwL S U κ * P * W
    let L : Op := DfwL S U κ * Pl * W
    let A : Op := DfwL S U κ * (P - Pl) * W
    let I := inF hM hR (q := q)
    let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
    BB (aB S) (dB S) (fun f => hmul (blkI S I) (A (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) I Yi b (-2) (ρ / 4) →
    BB (aB S) (dB S) G (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) ρ →
    BB (aB T) (dB T) L (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) ρ →
    BB (aB S) (dB S) (fun f => A (hmul (blkI S Yi) f)) (nrmB S) (nrmB S) Finset.univ Yi
      (b + bG * Real.exp (-(ρ / 2 * gap)) +
        bL * (S.L : ℝ) ^ 4 * Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * gap))) (-2) (ρ / 4) := by
  classical
  dsimp only
  intro hI hG₀ hL₀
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
  let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
  let bG' := bG * Real.exp (-(ρ / 2 * gap))
  let bL' := bL * (S.L : ℝ) ^ 4 * Real.exp (3 * ρ) * Real.exp (-(ρ / 4 * gap))
  have hbG' : 0 ≤ bG' := by dsimp only [bG']; positivity
  have hbL' : 0 ≤ bL' := by dsimp only [bL']; positivity
  have hn (f : Form) (y : Bp S) := nrmB_nonneg f y
  have hfar (z : Bp S) (hz : z ∈ O) (y : Bp S) (hy : y ∈ Yi) : gap ≤ dB S z y :=
    ((projectionNearF_distance hM hR hqt hML y (hYi hy)).2 z.1
      (Finset.mem_filter.mp hz).2).trans_eq (S.dF_comm _ _)
  have hG' := BB_gain hn hρ (fun y _ => mul_nonneg hbG (zpow_pos (aB_pos S y) _).le)
    hfar (BB_blk_out (BB_blk_in hbG hG₀))
  have hGo := BB_rate_mono (dB_nonneg S) hn
    (fun y _ => mul_nonneg hbG' (zpow_pos (aB_pos S y) _).le)
    (by linarith : ρ / 4 ≤ ρ / 2) hG'
  have hLo := clipped_order_minus_two_outside_bound hM hR hme heM hqt hML Yi hYi L hbL hρ hεS hεT hL₀
  have hsplit : A = G - L := by simp only [A, G, L, mul_sub, sub_mul]
  have hO : BB (aB S) (dB S) (fun f => hmul (blkI S O) (A (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) O Yi (bG' + bL') (-2) (ρ / 4) := by
    refine BB_congr (fun f => ?_) (BB_add (fun f g y => nrmB_add_le f g y) hn hGo (BB_neg_nrmB hLo))
    change hmul (blkI S O) (G (hmul (blkI S Yi) f)) + -hmul (blkI S O) (L (hmul (blkI S Yi) f)) =
      hmul (blkI S O) (A (hmul (blkI S Yi) f))
    rw [hsplit, LinearMap.sub_apply, hmul_sub', sub_eq_add_neg]
  change BB (aB S) (dB S) (fun f => A (hmul (blkI S Yi) f)) (nrmB S) (nrmB S) Finset.univ Yi
    (b + bG' + bL') (-2) (ρ / 4)
  have hI' := BB_mono hn (aB_pos S) (show b ≤ b + bG' + bL' by linarith) hI
  have hO' := BB_mono hn (aB_pos S) (show bG' + bL' ≤ b + bG' + bL' by linarith) hO
  intro f y
  refine ⟨fun hy => (hy (Finset.mem_univ _)).elim, fun _ => ?_⟩
  by_cases hy : y ∈ I
  · have h := (hI' f y).2 hy
    rwa [nrmB_blkI, ite_eq_left hy] at h
  · have ho : y ∈ O := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hh
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
    have h := (hO' f y).2 ho
    rwa [nrmB_blkI, ite_eq_left ho] at h

end WalkLocal
end CoreLean
