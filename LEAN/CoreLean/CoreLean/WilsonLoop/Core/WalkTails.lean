module

public import CoreLean.GD1
public import CoreLean.ParamGen
public import CoreLean.WalkZone

@[expose] public section

/-!
# The tail of an expansion into walks

The parts (ii) and (iii) of `lem:localised-mean` (Core, `BALABAN_CORE.tex`), for a general family of walk terms. The terms of a family
whose walks stay within the weighted distance `r` of their first cube give an operator which is read on a neighbourhood; the terms of
the other walks are small, because such a walk is long.

* `dF_enl_le`: the weighted diameter of the cubes `□̃^{r}` of the walks is at most `D_c = 8(r + 1)LM_w`.
* `RWalk.Within`: the walk stays within the weighted distance `r` of its first cube, the condition of the set `I_r`.
* `RWalk.sub_dist_of_not_within`: `d_ω(y, y') ≥ r - 2D_c` for the other walks.
* `RWalk.Within.dF_le`: a walk of `I_r` lies within the distance `r + 2D_c` of the points of its first cube.
* `IsWalkFamily.tail_le`: the block norms of the sum over the walks which are not in `I_r` are at most
  `N_𝒟B e^{-δ(r-2D_c)/2}c₁(½, δ)` times the supremum of the block norms of the input.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity Blocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-! ### The diameter of the cubes of a walk -/

/-- The points within `tM_wa_j` of the centre of a walk cube lie in `Ω_{j-1}` if `R ≥ (t + 1)L`. -/
theorem walkCube_near_prev {t : ℕ} (hRL : (t + 1) * S.L ≤ S.R) {j : ℕ} {c : Tor (ellT S.L S.mT)} (hW : IsWalkCube S j c) (hj1 : 1 ≤ j)
    {y : Tor (ellT S.L S.mT)} (hy : dist y c ≤ t * sM S j) : y ∈ S.Ω (j - 1) := by
  by_contra hyn
  obtain ⟨G, -, hGc, hGΩ, -⟩ := hW.cellb
  rcases Nat.eq_zero_or_pos (j - 1) with h0 | h0
  · rw [h0, S.Ω_zero] at hyn; exact hyn trivial
  have hGG : G ∈ cell (sM S j) G := mem_cell.2 (by rw [sub_self, norm_zero]; exact (div_pos (sM_pos j) two_pos).le)
  have hGj : G ∈ S.Ω (j - 1 + 1) := by rw [Nat.sub_add_cancel hj1]; exact hGΩ hGG
  have hs := S.sep (j - 1) h0 (by have := hW.hj; omega) ⟨y, hyn⟩ ⟨G, hGj⟩
  have hd := setDist_le (A := (S.Ω (j - 1))ᶜ) (B := S.Ω (j - 1 + 1)) hyn hGj
  have hdG : dist G c ≤ sM S j := Metric.mem_closedBall.1 (hGc hGG)
  have hyG : dist y G ≤ (t + 1) * sM S j := by linarith only [dist_triangle_right y G c, hy, hdG]
  have hsc : sM S j = S.L * sM S (j - 1) := by
    conv_lhs => rw [show j = j - 1 + 1 by omega]
    exact sM_succ (j - 1)
  have hR' : ((t : ℝ) + 1) * S.L ≤ S.R := by exact_mod_cast hRL
  have e : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (j - 1) = S.R * sM S (j - 1) := by
    simp only [sM]; push_cast; ring
  rw [e] at hs
  have h1 := mul_le_mul_of_nonneg_right hR' (sM_pos (S := S) (j - 1)).le
  rw [hsc, ← mul_assoc] at hyG
  linarith only [hs, hd, hyG, h1]

include hD in
/-- **The weighted diameter of `□̃^r`**: at most `8(r + 1)L^{m_M+1}` if `R ≥ (3(r + 1) + 1)L`. -/
theorem dF_enl_le {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {r : ℕ} (hRL : (3 * (r + 1) + 1) * S.L ≤ S.R)
    {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q r) (hy' : y' ∈ enl q r) :
    S.dF y y' ≤ 8 * (r + 1) * (S.L : ℝ) ^ (S.mM + 1) := by
  have he := eta_pos (k := S.k) S.Lpos
  have hs := sM_pos (S := S) q.1
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hy
  have hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ ((r : ℝ) + 1) * sM S q.1 := hy'
  have hyy : (dinf y y' : ℝ) * eta S.L S.k ≤ 2 * (((r : ℝ) + 1) * sM S q.1) := by
    rw [← dist_ef_le_dinf]
    linarith only [dist_triangle_right (S.ef y) (S.ef y') (cubeC hM hR (q := q)), hyc, hy'c]
  -- the segment lies in `Ω_{j-1}`
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y') ∈ (S.toContSeq).D.Ω ((q.1 : ℕ) - 1) := by
    intro t ht
    rw [D_Ω]
    rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0, Nat.zero_sub, S.Ω_zero]; trivial
    · refine walkCube_near_prev hRL (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 ?_
      have h1 := S.dist_seg_le y y' ht
      have h2 := dist_triangle (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (S.ef y)
        (cubeC hM hR (q := q))
      show dist (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (cubeC hM hR (q := q)) ≤ ((3 * (r + 1) : ℕ) : ℝ) * sM S q.1
      push_cast
      linarith only [h1, h2, hyc, hyy]
  have h := wdist_seg_le (S.toContSeq).D (S.lift y) (S.dlift y y') ((q.1 : ℕ) - 1) hmem
  rw [projT_lift, projT_lift_dlift, sum_abs_dlift, D_a] at h
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos ((q.1 : ℕ) - 1)
  have hdF : S.dF y y' ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (d1 y y' * eta S.L S.k) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hd1 : (d1 y y' : ℝ) ≤ 4 * dinf y y' := by exact_mod_cast d1_le_four_dinf S y y'
  -- `M_wa_j ≤ L^{m_M+1}a_{j-1}`
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsMj : sM S q.1 ≤ (S.L : ℝ) ^ (S.mM + 1) * sp S.L S.k ((q.1 : ℕ) - 1) := by
    have hsp : sM S q.1 = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k q.1 := rfl
    have hpow : sp S.L S.k q.1 ≤ S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
      rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
      · rw [h0, Nat.zero_sub]; exact le_mul_of_one_le_left (Lattices.sp_pos (k := S.k) S.Lpos 0).le hL1
      · have e : sp S.L S.k q.1 = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
          calc sp S.L S.k q.1 = sp S.L S.k ((q.1 : ℕ) - 1 + 1) := by rw [Nat.sub_add_cancel h1]
            _ = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by simp only [sp, pow_succ]; ring
        exact e.le
    rw [hsp, pow_succ]
    push_cast
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have h3 := mul_le_mul_of_nonneg_left hsMj (show (0 : ℝ) ≤ 8 * ((r : ℝ) + 1) by positivity)
  have h4 := mul_le_mul_of_nonneg_right hd1 he.le
  refine hdF.trans ?_
  rw [inv_mul_le_iff₀ hspj]
  linarith only [h3, h4, hyy]

/-! ### The walks which stay near their first cube -/

variable {hD} {RW : ℕ}

/-- **The condition of the set `I_r`**: every point of `X(ω)` lies within the weighted distance `r` of the first cube of the walk. -/
def RWalk.Within (r : ℝ) (ω : RWalk hD RW) : Prop := ∀ x ∈ ω.X, ∃ z ∈ enl ω.first.1 0, S.dF z x ≤ r

/-- The number `D_c`, a bound of the weighted diameters of the cubes `□̃^{r+9}` with `r ≤ R_W`. -/
def diamC (S : SeqDom) (RW : ℕ) : ℝ := 8 * (RW + 10) * (S.L : ℝ) ^ (S.mM + 1)

theorem diamC_nonneg (S : SeqDom) (RW : ℕ) : 0 ≤ diamC S RW := by unfold diamC; positivity

theorem dF_cube_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (ω : RWalk hD RW) {cb : Cube S hM hR × ℕ} (hcb : cb ∈ ω.cubes)
    {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ enl cb.1 (cb.2 + 9)) (hy' : y' ∈ enl cb.1 (cb.2 + 9)) : S.dF y y' ≤ diamC S RW := by
  have h1 := (ω.mem cb hcb).2
  have hm : ∀ {z}, z ∈ enl cb.1 (cb.2 + 9) → z ∈ enl cb.1 (RW + 9) := fun hz => tcube_mono S cb.1.1 _ (by omega) hz
  have h2 := dF_enl_le hD (ω.mem cb hcb).1 (r := RW + 9) (le_trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) hsep)
    (hm hy) (hm hy')
  refine h2.trans_eq ?_
  unfold diamC; push_cast; ring

/-- **The other walks are long**: `d_ω(y, y') ≥ r - 2D_c` for all `y` and `y'`. -/
theorem RWalk.sub_dist_of_not_within (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ} {ω : RWalk hD RW} (h : ¬ ω.Within r)
    (y y' : Site (SequenceAverages.N0 S)) : r - 2 * diamC S RW ≤ ω.dist y y' := by
  unfold RWalk.Within at h
  push Not at h
  obtain ⟨x, hx, hxr⟩ := h
  obtain ⟨cb, hcb, hxcb⟩ := mem_iUnion₂.1 hx
  obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hcb
  obtain ⟨z₀, hz₀⟩ := exists_mem_enl hD (ω.mem _ ω.first_mem).1 0
  have h0 : 0 < ω.cubes.length := List.length_pos_of_ne_nil ω.ne
  have hfirst : ω.first = ω.cubes[0] := List.head_eq_getElem ω.ne
  rw [ω.dist_eq]
  refine le_csInf (ω.costs_nonempty y y') ?_
  rintro d ⟨z, hz, rfl⟩
  have h1 := dF_cube_le hsep ω ω.first_mem (y := z₀) (y' := z 0) (tcube_mono S ω.first.1.1 _ (Nat.zero_le _) hz₀)
    (by rw [hfirst]; exact hz 0 h0)
  have h2 := dF_cube_le hsep ω hcb (hz l hl) hxcb
  have h3 := dF_chain (S := S) z l
  have h4 : ∑ i ∈ Finset.range l, S.dF (z i) (z (i + 1)) ≤ ∑ i ∈ Finset.range (ω.cubes.length - 1), S.dF (z i) (z (i + 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => S.dF_nonneg _ _
  have h5 := hxr z₀ hz₀
  have h6 := S.dF_triangle z₀ (z 0) x
  have h7 := S.dF_triangle (z 0) (z l) x
  unfold pathCost
  linarith only [h1, h2, h3, h4, h5, h6, h7, S.dF_nonneg y (z 0), S.dF_nonneg (z (ω.cubes.length - 1)) y']

/-- **A walk of `I_r` lies near the points of its first cube**: within the distance `r + D_c`. -/
theorem RWalk.Within.dF_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ} {ω : RWalk hD RW} (h : ω.Within r)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ enl ω.first.1 (ω.first.2 + 4)) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ ω.X) :
    S.dF y x ≤ r + diamC S RW := by
  obtain ⟨z, hz, hzx⟩ := h x hx
  have h1 := dF_cube_le hsep ω ω.first_mem (y := y) (y' := z) (tcube_mono S ω.first.1.1 _ (by omega) hy)
    (tcube_mono S ω.first.1.1 _ (Nat.zero_le _) hz)
  linarith only [h1, hzx, S.dF_triangle y z x]

/-! ### The tail of a family -/

variable {N : ℕ} {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B : ℝ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}

/-- The numbers of the tail: one for the walks which are not in `I_r`, and zero for the others. -/
def tailCf (r : ℝ) (ω : I → RWalk hD RW) (ι : I) : ℂ := if (ω ι).Within r then 0 else 1

theorem norm_tailCf_le (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ) (r : ℝ) (ι : I) (y y' : Site (SequenceAverages.N0 S)) :
    ‖tailCf r ω ι‖ ≤ Real.exp (16 * (-(δ / 32 * (r - 2 * diamC S RW)))) * Real.exp (δ / 2 * (ω ι).dist y y') := by
  rw [← Real.exp_add]
  unfold tailCf
  split_ifs with h
  · rw [norm_zero]; exact (Real.exp_pos _).le
  · rw [norm_one, Real.one_le_exp_iff]
    have h1 := mul_le_mul_of_nonneg_left (RWalk.sub_dist_of_not_within hsep h y y') (show 0 ≤ δ / 2 by linarith only [hδ])
    linarith only [h1]

/-- **The tail of a family** with the exponent `0` (`lem:localised-mean`(ii)): the sum over the walks which are not in `I_r` converges, and its
block norms are at most `N_𝒟B e^{-δ(r-2D_c)/2}c₁(½, δ)` times a bound of the block norms of the input. -/
theorem IsWalkFamily.tail_le [FiniteDimensional ℂ E₂] (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B 0 δ ω b K) (hκ₁ : κ₁.IsBlockNorm)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hr1 : (S.toContSeq).r1 (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (r : ℝ) (f : E₁)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ y, κ₁.blk Φ.U f y ≤ a) :
    (Summable fun ι => tailCf r ω ι • K ι Φ f) ∧ ∀ y : Bp S,
      κ₂.blk Φ.U (∑' ι, tailCf r ω ι • K ι Φ f) y ≤
        countND RW * B * (S.toContSeq).c1 (1 / 2) δ * Real.exp (-(δ / 2 * (r - 2 * diamC S RW))) * a := by
  obtain ⟨h1, -, -, h2⟩ := cparam_block_bound_on hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ (norm_tailCf_le hsep hδ r)
    (fun ι _ => hΦ.mono (Set.subset_univ _)) (X := Set.univ) (fun _ _ => Set.subset_univ _) (fun _ _ => Set.subset_univ _)
  refine ⟨h1 f, fun y => ?_⟩
  have h3 := h2 f y (Set.mem_univ _)
  have hB := majorant_nonneg hK
  have h4 : ∑ y' : Bp S, Real.exp (-(δ / 2 * S.dF y.1 y'.1)) ≤ (S.toContSeq).c1 (1 / 2) δ := by
    refine le_trans (le_of_eq ?_) (S.summation_fine (α := 1 / 2) (by norm_num) hδ hr1 y.2)
    exact (Finset.sum_congr rfl fun y' _ => by rw [one_div, inv_mul_eq_div]).trans
      (Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq) fun x => Real.exp (-(1 / 2 * δ * S.dF y.1 x)))
  have h5 : Real.exp (16 * (-(δ / 32 * (r - 2 * diamC S RW)))) = Real.exp (-(δ / 2 * (r - 2 * diamC S RW))) := by congr 1; ring
  rw [h5, zpow_zero, mul_one] at h3
  have hc0 : 0 ≤ Real.exp (-(δ / 2 * (r - 2 * diamC S RW))) * countND RW * B :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold countND; positivity)) hB
  refine h3.trans (le_trans (mul_le_mul_of_nonneg_left ?_ hc0) (le_of_eq (show
    Real.exp (-(δ / 2 * (r - 2 * diamC S RW))) * countND RW * B * ((S.toContSeq).c1 (1 / 2) δ * a) = _ by ring)))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ) (fun _ _ => Finset.mem_univ _) fun y' _ _ =>
    mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)) ?_
  refine (Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (hf y') (Real.exp_pos _).le).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h4 ha

/-! ### The sum over the walks of `I_r` at a point -/

/-- The indices of `I_r` whose first enlarged cube contains `y`; the others do not contribute to the value at `y`. -/
def NearIdx (r : ℝ) (ω : I → RWalk hD RW) (y : Site (SequenceAverages.N0 S)) : Type _ :=
  {ι : I // (ω ι).Within r ∧ y ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)}

/-- **The set `X_r(b)`** of the points within the weighted distance `r + D_c` of a site. -/
def nearSet (r : ℝ) (RW : ℕ) (y : Site (SequenceAverages.N0 S)) : Set (Site (SequenceAverages.N0 S)) := {x | S.dF y x ≤ r + diamC S RW}

/-- The sum over the walks of `I_r` which contribute at `y`. -/
def nearSum (r : ℝ) (ω : I → RWalk hD RW) (K : I → Quad S N → E₁ →L[ℂ] E₂) (y : Site (SequenceAverages.N0 S)) (Φ : Quad S N) (f : E₁) : E₂ :=
  ∑' ι : NearIdx r ω y, K ι.1 Φ f

theorem NearIdx.X_sub (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ} {y : Site (SequenceAverages.N0 S)} (ι : NearIdx r ω y) :
    (ω ι.1).X ⊆ nearSet r RW y := fun _ hx => ι.2.1.dF_le hsep ι.2.2 hx

/-- The set of a walk lies in the zone of the walks. -/
theorem RWalk.X_sub_walkZone (ω₀ : RWalk hD RW) : ω₀.X ⊆ walkZone hD RW := fun _ hx => by
  obtain ⟨q, hq, hx⟩ := Set.mem_iUnion₂.1 hx
  exact enl_subset_walkZone (ω₀.mem q hq).1 (ω₀.mem q hq).2 hx

/-- A quadruple which is admissible on the part of `Y` in the zone of the walks is admissible on `Y`. -/
theorem admissible_of_inter_walkZone {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (h : Admissible hD RW 𝔔 (Y ∩ walkZone hD RW) Φ) : Admissible hD RW 𝔔 Y Φ := fun q r hq hr hY =>
  h q r hq hr (subset_inter hY (enl_subset_walkZone hq hr))

/-- **The locality**: the sum depends on the quadruple and on the input on the part of `X_r` in the zone of the walks only. -/
theorem nearSum_congr (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B 0 δ ω b K) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {r : ℝ}
    {y : Site (SequenceAverages.N0 S)} {Φ Φ' : Quad S N} (hΦ : Admissible hD RW 𝔔 (nearSet r RW y) Φ) (hE : Φ.EqOn Φ' (nearSet r RW y ∩ walkZone hD RW))
    {f f' : E₁} (hf : ∀ X ⊆ nearSet r RW y ∩ walkZone hD RW, κ₁.rest X f = κ₁.rest X f') : nearSum r ω K y Φ f = nearSum r ω K y Φ' f' :=
  tsum_congr fun ι => by
    have hX := ι.X_sub hsep
    have hXz := subset_inter hX (ω ι.1).X_sub_walkZone
    have h1 := hK.reads_last ι.1 Φ (hΦ.mono hX)
    rw [← hK.local_quad ι.1 Φ Φ' (hE.mono hXz), h1 f, h1 f', hf _ ((enl4_sub_X (ω ι.1) (ω ι.1).last_mem).trans hXz)]

theorem norm_one_le_exp (hδ : 0 < δ) (ω₀ : RWalk hD RW) (y y' : Site (SequenceAverages.N0 S)) :
    ‖(1 : ℂ)‖ ≤ Real.exp (16 * 0) * Real.exp (δ / 2 * ω₀.dist y y') := by
  rw [norm_one, mul_zero, Real.exp_zero, one_mul, Real.one_le_exp_iff]
  exact mul_nonneg (by linarith only [hδ]) (ω₀.dist_nonneg y y')

/-- The convergence of the sum at a quadruple which is admissible on `X_r`. -/
theorem nearSum_summable [NeZero N] [FiniteDimensional ℂ E₂] (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B 0 δ ω b K) (hκ₁ : κ₁.IsBlockNorm)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    {r : ℝ} {y : Site (SequenceAverages.N0 S)} {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (nearSet r RW y) Φ) (f : E₁) :
    Summable fun ι : NearIdx r ω y => K ι.1 Φ f :=
  ((cparam_block_bound_on hsep (hK.subtypeP fun ι => (ω ι).Within r ∧ y ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)) hκ₁ hκ₂ hκ₁s hκ₂s hδ
    (cf := fun _ => 1) (fun ι x x' => norm_one_le_exp hδ (ω ι.1) x x')
    (fun ι _ => hΦ.mono (NearIdx.X_sub (r := r) (y := y) hsep ι)) (X := Set.univ) (fun _ _ => Set.subset_univ _)
    fun _ _ => Set.subset_univ _).1 f).congr fun ι => one_smul ℂ _

/-- **The covariance** of the sum under the complex gauge transformations which map an admissible quadruple to an admissible one. -/
theorem nearSum_gauge [NeZero N] [FiniteDimensional ℂ E₂] (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B 0 δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ) {r : ℝ}
    {y : Site (SequenceAverages.N0 S)} {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (nearSet r RW y) Φ)
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 (nearSet r RW y) (Φ.gauge u)) (f : E₁) :
    nearSum r ω K y (Φ.gauge u) (κ₁.act u f) = κ₂.act u (nearSum r ω K y Φ f) := by
  have h := cparam_covariant hsep (hK.subtypeP fun ι => (ω ι).Within r ∧ y ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)) hκ₁ hκ₂ hκ₁s hκ₂s hδ
    (cf := fun _ => 1) (fun ι x x' => norm_one_le_exp hδ (ω ι.1) x x') (Y := nearSet r RW y)
    (fun ι _ => NearIdx.X_sub (r := r) (y := y) hsep ι) hΦ u hu hΦu f
  simp only [one_smul] at h
  exact h

/-- **The holomorphy** of the sum in the entries of the quadruple. The set of the walks is infinite; the series converges uniformly by
(W3). -/
theorem nearSum_analyticAt [NeZero N] [FiniteDimensional ℂ E₂] (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B 0 δ ω b K) (hκ₁ : κ₁.IsBlockNorm)
    (hκ₂ : κ₂.IsBlockNorm) (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hδ : 0 < δ)
    (hloc : IsLocalDomains G 𝔔) {r : ℝ} {y : Site (SequenceAverages.N0 S)} (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (f : E₁) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible hD RW 𝔔 (nearSet r RW y) (Quad.move U v)) :
    AnalyticAt ℂ (fun w => nearSum r ω K y (Quad.move U (v + φ w)) f) 0 := by
  have h := cparam_holo (κp := 1) (fun _ : RWalk hD RW => (∅ : Finset (Tor (ellT S.L S.mT))))
    (hK.subtypeP fun ι => (ω ι).Within r ∧ y ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)) hκ₁ hκ₂ hκ₁s hκ₂s hδ hloc
    (fun s _ ι x x' => by
      have h1 : cellParam (fun _ : RWalk hD RW => (∅ : Finset (Tor (ellT S.L S.mT)))) s (ω ι.1) = 1 := Finset.prod_empty
      rw [h1]
      refine (norm_one_le_exp hδ (ω ι.1) x x').trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) (Real.exp_pos _).le))
    ∅ (Y := nearSet r RW y) (fun ι _ => NearIdx.X_sub (r := r) (y := y) hsep ι) U (fun _ => 0) v f (0 : W →L[ℂ] _) φ
    (fun c => absurd c.2 (Finset.notMem_empty _)) hv hadm
  refine h.congr (Filter.Eventually.of_forall fun w => tsum_congr fun ι => ?_)
  show (∏ c ∈ (∅ : Finset (Tor (ellT S.L S.mT))), _) • _ = _
  rw [Finset.prod_empty, one_smul]

/-! ### The values of the data -/

section Data

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {b : I → ℝ} {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}

/-- **The value of an expansion at a bond** is the sum over the walks of `I_r` at the first end of the bond and the value of the tail. -/
theorem data_value_eq [NeZero N] (hRM : S.L ≤ S.R * S.L ^ S.mM) (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 B 0 δ ω b K)
    {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 Set.univ Φ) {f a : LBond S → Mat} (ha : HasSum (fun ι => K ι Φ f) a) (r : ℝ)
    (ht : Summable fun ι => tailCf r ω ι • K ι Φ f) (c : LBond S) :
    a c = nearSum r ω K (cm c) Φ f c + (∑' ι, tailCf r ω ι • K ι Φ f) c := by
  have h1 := (Pi.hasSum.1 (ha.sub ht.hasSum)) c
  have h2 : HasSum (fun ι : NearIdx r ω (cm c) => K ι.1 Φ f c) (a c - (∑' ι, tailCf r ω ι • K ι Φ f) c) := by
    refine ((Function.Injective.hasSum_iff (f := fun ι => K ι Φ f c - tailCf r ω ι • K ι Φ f c)
      (Subtype.val_injective (p := fun ι => (ω ι).Within r ∧ cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4))) fun ι hι => ?_).2 h1).congr_fun
      fun ι => ?_
    · by_cases h : (ω ι).Within r
      · have h3 : cm c ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4) := fun h' => hι ⟨⟨ι, h, h'⟩, rfl⟩
        have h4 := hK.vanishes_first ι Φ (hΦ.mono (Set.subset_univ _)) f (layerInitialCenter c)
          (by rw [layerInitialCenter_val S hRM c]; exact h3)
        have h5 : K ι Φ f c = 0 := norm_le_zero_iff.1 ((le_csSup (dataKind_blk_bdd S (K ι Φ f) _) ⟨c, rfl, rfl⟩).trans h4.le)
        rw [h5, smul_zero, sub_zero]
      · rw [show tailCf r ω ι = 1 from ite_eq_right h, one_smul, sub_self]
    · show K ι.1 Φ f c = K ι.1 Φ f c - tailCf r ω ι.1 • K ι.1 Φ f c
      rw [show tailCf r ω ι.1 = 0 from ite_eq_left ι.2.1, zero_smul, sub_zero]
  have h6 : Summable fun ι : NearIdx r ω (cm c) => K ι.1 Φ f :=
    ((ha.summable.sub ht).comp_injective (Subtype.val_injective (p := fun ι => (ω ι).Within r ∧
      cm c ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)))).congr fun ι => by
        show K ι.1 Φ f - tailCf r ω ι.1 • K ι.1 Φ f = K ι.1 Φ f
        rw [show tailCf r ω ι.1 = 0 from ite_eq_left ι.2.1, zero_smul, sub_zero]
  have h7 : nearSum r ω K (cm c) Φ f c = a c - (∑' ι, tailCf r ω ι • K ι Φ f) c := (Pi.hasSum.1 h6.hasSum c).unique h2
  rw [h7, sub_add_cancel]

end Data

end WalkFamilies
end CoreLean

end
