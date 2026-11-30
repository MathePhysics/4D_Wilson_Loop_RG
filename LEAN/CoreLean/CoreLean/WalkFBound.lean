/-
The factor bounds of the walks of `G'` on the blocks of the given sequence (BALABAN_CORE.tex, `lem:walk-factor`(iii) and
the counts of the proof of `thm:walks`), on the fine model: the blocks which carry a factor of a cube `□` lie near `□`,
where the scales of the local sequence are those of the given one and the sites lie in the Dirichlet domain of
`G'_□`.

* `sc_le_of_near`: near the centre of `□` the scales are at most `j + 1`;
* `dinf_blk_mates`: two sites of one block are at the `ℓ^∞`-distance `< L^{j(x)}`;
* `ptsQ`: the points of `𝐁` whose blocks meet the sites within the distance `1` of the support of `h_□`;
* `near_of_ptsQ`: the sites of such a block lie within `Ma_j` of the centre.
-/
import CoreLean.WalkFactor

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q)

include hq in
/-- **Near the centre of `□` the scales are at most `j + 1`.** -/
lemma sc_le_of_near {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1) :
    (S.toDomSeq).sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra h
  push_neg at h
  exact near_not_mem_succ2 hR (isWalkCube_of_InD hM hR hq) hx
    (S.Ω_anti (show (q.1 : ℕ) + 2 ≤ (S.toDomSeq).sc x by omega) (S.ef_mem_sc x))

/-- Two sites of one block are at the `ℓ^∞`-distance `< L^{j(x)}`. -/
lemma dinf_blk_mates {x x2 : Site (SequenceAverages.N0 S)} (hb : bc S.toDomSeq x = bc S.toDomSeq x2) :
    (Blocks.dinf x x2 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc x2 := by
  have h1 := dinf_le_half S (mem_blk_bc S x)
  have h2 := dinf_le_half S (mem_blk_bc S x2)
  rw [hb] at h1
  have hh : (2 * Blocks.half S.L ((S.toDomSeq).sc (bc S.toDomSeq x2)) + 1 : ℝ) = (S.L : ℝ) ^ (S.toDomSeq).sc x2 := by
    rw [sc_bc]; exact_mod_cast Blocks.two_half_add_one S.L_odd _
  have ht := Blocks.dinf_triangle x (bc S.toDomSeq x2) x2
  rw [Blocks.dinf_comm (bc S.toDomSeq x2) x2] at ht
  have : (Blocks.dinf x x2 : ℝ) ≤ Blocks.dinf x (bc S.toDomSeq x2) + Blocks.dinf x2 (bc S.toDomSeq x2) := by
    exact_mod_cast ht
  have e1 : (Blocks.dinf x (bc S.toDomSeq x2) : ℝ) ≤ Blocks.half S.L ((S.toDomSeq).sc (bc S.toDomSeq x2)) := by
    exact_mod_cast h1
  have e2 : (Blocks.dinf x2 (bc S.toDomSeq x2) : ℝ) ≤ Blocks.half S.L ((S.toDomSeq).sc (bc S.toDomSeq x2)) := by
    exact_mod_cast h2
  linarith

open Classical in
/-- **The points of `𝐁` which carry a factor of the cube `q`**: their blocks meet the sites within the distance `1`
of the support of `h_□`. -/
def ptsQ : Finset (Site (SequenceAverages.N0 S)) :=
  (detB S.toDomSeq).filter fun y => ∃ x, bc S.toDomSeq x = y ∧ ∃ x', Blocks.dinf x' x ≤ 1 ∧ hW S hM hR q x' ≠ 0

include hq in
/-- **The sites of a block of `ptsQ` lie within `Ma_j` of the centre** (`M ≥ L³`). -/
lemma near_of_ptsQ (hM3 : 3 ≤ S.mM) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    {x : Site (SequenceAverages.N0 S)} (hx : bc S.toDomSeq x = y) :
    dist (S.ef x) (cubeC hM hR (q := q)) ≤ sM S q.1 := by
  classical
  obtain ⟨-, x2, hx2, x', hx'x2, hh⟩ := Finset.mem_filter.1 hy
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsM : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    simp only [sM, sp]; push_cast; ring
  have hLM12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have hLM9 : 9 * (S.L : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have h3 : (S.L : ℝ) ^ 3 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ (by linarith) hM3
    have h9 : (3 : ℝ) * 3 ≤ S.L * S.L := mul_le_mul hL hL (by norm_num) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h9 (by linarith : (0 : ℝ) ≤ S.L)]
  have hj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by linarith)
  -- `x'` is near the centre, `x2` within `a₀` of it
  have h1 := dist_lt_of_hW_ne hM hR (q := q) hh
  have hd2 : ‖S.ef x2 - S.ef x'‖ ≤ eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S), Blocks.dinf_comm]
    have : (Blocks.dinf x' x2 : ℝ) ≤ 1 := by exact_mod_cast hx'x2
    nlinarith
  have h2 : dist (S.ef x2) (cubeC hM hR (q := q)) ≤ eta S.L S.k + 2 / 3 * sM S q.1 :=
    LocalSpec.dist_le_of_close hd2 h1.le
  have hsMpos := sM_pos (S := S) q.1
  have heta12 : eta S.L S.k * 12 ≤ sM S q.1 := by
    rw [hsM]
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by nlinarith
    nlinarith
  have hsc := sc_le_of_near hM hR hq (x := x2) (by linarith)
  -- the block of `x2` has the side `L^{j(x2)} ≤ L^{j+1}`
  have hb : bc S.toDomSeq x = bc S.toDomSeq x2 := by rw [hx, hx2]
  have hdb := dinf_blk_mates hb
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc x2 ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    calc (S.L : ℝ) ^ (S.toDomSeq).sc x2 ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hsc
      _ = _ := by ring
  have hd3 : ‖S.ef x - S.ef x2‖ ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k := by
    rw [norm_emb_sub S.Lpos (SequenceAverages.N0_eq S)]
    exact mul_le_mul_of_nonneg_right (hdb.le.trans hpow) heta.le
  have h3 := LocalSpec.dist_le_of_close hd3 h2
  have hLj9 : (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k * 9 ≤ sM S q.1 := by
    rw [hsM]
    have := mul_le_mul_of_nonneg_right hLM9 (by positivity : (0 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) * eta S.L S.k)
    nlinarith
  linarith

/-! ### The factor bound on the blocks of the given sequence -/

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube `□` itself (`r = 0`). -/
abbrev cubeT : SeqDom := (cubeLoc hM hR hme heM (r := 0) hq).toSeqDom

/-- Its Dirichlet domain. -/
abbrev cubeD : Set (Site (SequenceAverages.N0 S)) := cubeDir (S := S) hM hR hme heM (r := 0) hq

/-- The sum of the bounds over the blocks of the local sequence by the sum over `ptsQ`. -/
lemma sum_conv (A P : Finset (Site (SequenceAverages.N0 S))) (K : ℝ) (hK : 0 ≤ K) (eT eS ν : Site (SequenceAverages.N0 S) → ℝ)
    (hν : ∀ z, 0 ≤ ν z) (heS : ∀ z, 0 ≤ eS z) (he : ∀ z ∈ P, eT z ≤ eS z) :
    ∑ z ∈ A, K * (eT z * (if z ∈ P then ν z else 0)) ≤ ∑ z ∈ P, K * (eS z * ν z) := by
  classical
  have e1 : ∑ z ∈ A, K * (eT z * (if z ∈ P then ν z else 0)) = ∑ z ∈ A.filter (· ∈ P), K * (eT z * ν z) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  rw [e1]
  calc ∑ z ∈ A.filter (· ∈ P), K * (eT z * ν z) ≤ ∑ z ∈ A.filter (· ∈ P), K * (eS z * ν z) :=
        Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (he z (Finset.mem_filter.1 hz).2) (hν z)) hK
    _ ≤ ∑ z ∈ P, K * (eS z * ν z) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => (Finset.mem_filter.1 hz).2)
          fun z _ _ => mul_nonneg hK (mul_nonneg (heS z) (hν z))

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-factor`(iii) on the blocks of the given sequence**: at a site `x` of a block of `ptsQ`, the factor
`K'(h_□)G'_□h_□μ` of the given sequence at `𝐔` is bounded by a sum over the points `z` of `ptsQ` of
`K e^{-(7/8)δd(y, z)}ν_z`, `ν_z` a bound of `μ` on the block of `z`, given the data of `cube_fine_ops` for `r = 0`. -/
theorem factor_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hDl : piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) =
      piD (N := N) (n := SequenceAverages.N0 (cubeT hM hR hq hme heM)) (cubeD (S := S) hM hR hq hme heM) *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)))
    (hDg : DeltaS (cubeT hM hR hq hme heM).toDomSeq
          ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)
          (Wf (cubeT hM hR hq hme heM) ((cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u)) *
        SFCov.AdL0 (cubeT hM hR hq hme heM) u =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        DeltaS (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))))
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → ‖μ x'‖ ≤ ν z) :
    ‖commE S.toDomSeq U (Wf S U) (hW S hM hR q) x
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
          (hmul (hW S hM hR q) μ))‖ ≤
      ∑ z ∈ ptsQ hM hR (q := q), Kfac (cubeT hM hR hq hme heM) N δ α₁
          ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k)
          ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2)
          ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
            ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k)) ((S.toDomSeq).sc y) *
        (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set h := hW S hM hR q
  have hWc := isWalkCube_of_InD hM hR hq
  have hnear := near_of_ptsQ hM hR hq hM3 hy hx
  have hsM := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  -- the scales agree at `x`, and `x` lies in the Dirichlet domain
  have hsc : (D.toSeqDom).toDomSeq.sc x = S.toDomSeq.sc x :=
    sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x
      (hnear.trans (by push_cast; linarith)) n
  have hxD : x ∈ cubeD (S := S) hM hR hq hme heM := by
    show dist (S.ef x) (cubeC hM hR (q := q)) ≤ D.ρ 0
    have : D.ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
        ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
    rw [this]
    have : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
    push_cast at this ⊢
    linarith
  -- the factor in the frame of the local sequence
  refine (factor_U D (cubeD (S := S) hM hR hq hme heM) U
    (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B)) u hu hGp hDl hDg h hsc hxD μ).trans_le ?_
  -- `y` as a point of the local sequence
  have hbcT : bc (D.toSeqDom).toDomSeq x = y := by
    have : bc (D.toSeqDom).toDomSeq x = bc S.toDomSeq x := by unfold bc; rw [hsc]; rfl
    exact this.trans hx
  have hyT : y ∈ detB (D.toSeqDom).toDomSeq := hbcT ▸ Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have hxT : x ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y) y := by
    have := mem_blk_bc D.toSeqDom x
    rwa [hbcT] at this
  have hscy : (D.toSeqDom).toDomSeq.sc y = S.toDomSeq.sc y := by
    have h1 : (D.toSeqDom).toDomSeq.sc y = (D.toSeqDom).toDomSeq.sc x := by
      have := sc_bc (D.toSeqDom).toDomSeq x
      rwa [hbcT] at this
    have h2 : S.toDomSeq.sc y = S.toDomSeq.sc x := by rw [← hx, sc_bc]
    exact h1.trans (hsc.trans h2.symm)
  have hs0 := (WalkBridge.toScales S hM hR).s_pos q.1
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hm1p : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k := by positivity
  have hm3p : 0 ≤ (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
      ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by positivity
  -- the bounds of `h_□` at `x` and in its block
  have hm3 : ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y) y, |h x - h x'| ≤
      (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 *
        ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k) := by
    intro x' hx'
    refine (hW_lip S hM hR hC10 hC1 q x x').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    refine mul_le_mul_of_nonneg_right ?_ heta.le
    have d1 := dinf_le_half D.toSeqDom hxT
    have d2 := dinf_le_half D.toSeqDom hx'
    have ht := Blocks.dinf_triangle x y x'
    rw [Blocks.dinf_comm y x'] at ht
    have hh : (2 * Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) + 1 : ℝ) = (S.L : ℝ) ^ (S.toDomSeq).sc y := by
      rw [← hscy]; exact_mod_cast Blocks.two_half_add_one S.L_odd _
    have e1 : (Blocks.dinf x x' : ℝ) ≤ Blocks.dinf x y + Blocks.dinf x' y := by exact_mod_cast ht
    have e2 : (Blocks.dinf x y : ℝ) ≤ Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) := by exact_mod_cast d1
    have e3 : (Blocks.dinf x' y : ℝ) ≤ Blocks.half S.L ((D.toSeqDom).toDomSeq.sc y) := by exact_mod_cast d2
    linarith
  -- the bounds of the argument on the blocks of the local sequence
  set lam := SFCov.AdL0 D.toSeqDom (fun x => (u x)⁻¹) (hmul h μ) with hlam
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hΛ : ∀ z, 0 ≤ Λ z := fun z => by simp only [hΛdef]; split_ifs; exacts [hν0 z, le_rfl]
  have hbd : ∀ z : Site (SequenceAverages.N0 S), z ∈ detB (D.toSeqDom).toDomSeq →
      ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc z) z, hs (lam x') ≤ Λ z := by
    intro z hz x' hx'
    by_cases h0 : h x' = 0
    · have : lam x' = 0 := by
        simp only [hlam, SFCov.AdL0_apply, hmul, h0, Complex.ofReal_zero, zero_smul]
        simp [Ad]
      rw [this]
      simpa [hs, hs2, ntr] using hΛ z
    · have hnx' := dist_lt_of_hW_ne hM hR (q := q) h0
      have hsc' : (D.toSeqDom).toDomSeq.sc x' = S.toDomSeq.sc x' :=
        sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x'
          (hnx'.le.trans (by push_cast; linarith)) n
      have hbz : bc (D.toSeqDom).toDomSeq x' = z := bc_of_mem_blk _ hz hx'
      have hbS : bc S.toDomSeq x' = z := by
        have : bc (D.toSeqDom).toDomSeq x' = bc S.toDomSeq x' := by unfold bc; rw [hsc']; rfl
        exact this.symm.trans hbz
      have hzP : z ∈ ptsQ hM hR (q := q) := by
        unfold ptsQ
        simp only [Finset.mem_filter]
        exact ⟨hbS ▸ Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩,
          x', hbS, x', by rw [dinf_self'' S x']; omega, h0⟩
      have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      have hmem := hW_mem S hM hR q x'
      calc hs (lam x') = hs (((h x' : ℝ) : ℂ) • μ x') := by
            simp only [hlam, SFCov.AdL0_apply, hmul]
            have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (((h x' : ℝ) : ℂ) • μ x'))
            rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
            exact e.symm
        _ = |h x'| * hs (μ x') := by rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 1 * hs (μ x') := mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg hmem.1]; exact hmem.2) (hs_nonneg _)
        _ = hs (μ x') := one_mul _
        _ ≤ ‖μ x'‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
        _ ≤ ν z := hν z hzP x' hbS
  have hF := factor_frame H h hm1p hm3p hyT hxT (fun μ' => hW_first hM hR hC10 hC1 q x μ')
    (fun μ' => hW_second hM hR hC10 hC1 hC20 hC2 q x μ') hm3 lam Λ hΛ hbd
  refine hF.trans ?_
  rw [hscy]
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hCv := hcn.1
  have hCg := hcn.2
  have hδ := H.hδ0
  have hK : 0 ≤ Kfac T N δ α₁ ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k)
      ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2)
      ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * ((S.L : ℝ) ^ (S.toDomSeq).sc y * eta S.L S.k))
      ((S.toDomSeq).sc y) := by
    unfold Kfac
    positivity
  refine sum_conv _ _ _ hK _ _ ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z


/-- **The factor vanishes where `h` vanishes** at the site, its neighbours, and its block. -/
lemma commE_vanish {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN)
    (h : Site n → ℝ) (x : Site n) (v : Site n → Mat) (h0 : h x = 0)
    (hpm : ∀ μ, h (x + unit n μ) = 0 ∧ h (x - unit n μ) = 0)
    (hblk : ∀ o ∈ DiscretePoincare.box 4 (S.L ^ S.sc (bc S x)), h (phi S (S.sc (bc S x)) (bc S x) o) = 0) :
    commE S U W h x v = 0 := by
  simp only [commE]
  rw [DeltaS_comm, Lap_comm, Ncon_comm]
  have e1 : ∑ μ, ((((h (x + unit n μ) - h x : ℝ)) : ℂ) • Dfw 1 U μ v x +
      (((h (x - unit n μ) - h x : ℝ)) : ℂ) • Dbw 1 U μ v x +
      (((h (x + unit n μ) + h (x - unit n μ) - 2 * h x : ℝ)) : ℂ) • v x) = 0 :=
    Finset.sum_eq_zero fun μ _ => by simp [h0, (hpm μ).1, (hpm μ).2]
  have e2 : ∑ o ∈ DiscretePoincare.box 4 (S.L ^ S.sc (bc S x)),
      (((h x - h (phi S (S.sc (bc S x)) (bc S x) o) : ℝ)) : ℂ) •
        Ad (W (bc S x) (phi S (S.sc (bc S x)) (bc S x) o)) (v (phi S (S.sc (bc S x)) (bc S x) o)) = 0 :=
    Finset.sum_eq_zero fun o ho => by simp [h0, hblk o ho]
  rw [e1, e2]
  simp [Ad]

set_option maxHeartbeats 1600000 in
/-- **The uniform constant of the factors**: for `j(y) ≤ j + 1`, `Kfac ≤ C_w/L^{m_M}`. -/
lemma Kfac_le (T : SeqDom) (N : ℕ) (δ α₁ : ℝ) (hT : T.L = S.L) (hδ : 0 ≤ δ)
    (hCv : 0 ≤ Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) (hCg : 0 ≤ Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC20 : 0 ≤ C2) {jy : ℕ} (hjy : jy ≤ (q.1 : ℕ) + 1) :
    Kfac T N δ α₁ ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k)
        ((1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2)
        ((776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * ((S.L : ℝ) ^ jy * eta S.L S.k)) jy ≤
      (8 * (776 * max C1 3 * S.L + 3) * S.L * Real.sqrt N * (2 * T.L * Real.exp (7 / 8 * δ * (T.L + 4)) *
          Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁) +
        4 * (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 4 * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) +
        16 * (776 * max C1 3 * S.L + 3) * S.L * N * Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) /
      (S.L : ℝ) ^ S.mM := by
  have hs : (WalkBridge.toScales S hM hR).s q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
    show sM S q.1 = _
    simp only [sM, sp]; push_cast; ring
  have heta := eta_pos (k := S.k) S.Lpos
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hLp : (0 : ℝ) < S.L := by linarith
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hpow : (S.L : ℝ) ^ jy ≤ (S.L : ℝ) * (S.L : ℝ) ^ (q.1 : ℕ) := by
    calc (S.L : ℝ) ^ jy ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) := pow_le_pow_right₀ (by linarith) hjy
      _ = _ := by ring
  have hM1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by linarith)
  unfold Kfac
  rw [hs]
  rw [hT] at hCv hCg ⊢
  set K1 := 776 * max C1 3 * S.L + 3
  set K2 := 1000 * C2 + 6000000 * max C1 3 ^ 2
  set Kg := 2 * (S.L : ℝ) * Real.exp (7 / 8 * δ * (S.L + 4)) * Cg T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4) α₁
  set cv := Cv T δ (Csc T N) (4 * N * (S.L : ℝ) ^ 4)
  set P := (S.L : ℝ) ^ S.mM
  set Q := (S.L : ℝ) ^ (q.1 : ℕ)
  set E := eta S.L S.k
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  have hKg : 0 ≤ Kg := by positivity
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  have hLjy : 0 < (S.L : ℝ) ^ jy := by positivity
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hsN : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hcv' : 0 ≤ cv := hCv
  set X := (S.L : ℝ) ^ jy with hXd
  have hX2 : (S.L : ℝ) ^ (2 * jy) = X ^ 2 := by rw [hXd, ← pow_mul, mul_comm]
  have hXQ : X / (P * Q) ≤ S.L / P := by
    rw [div_le_div_iff₀ (by positivity) hP]
    nlinarith [mul_le_mul_of_nonneg_left hpow hP.le]
  have hXQ2 : X ^ 2 / (P * Q) ^ 2 ≤ (S.L : ℝ) ^ 2 / P := by
    have h1 : X / (P * Q) ≤ S.L / P := hXQ
    have h0 : 0 ≤ X / (P * Q) := by positivity
    have h2 : (X / (P * Q)) ^ 2 ≤ ((S.L : ℝ) / P) ^ 2 := pow_le_pow_left₀ h0 h1 2
    have h3 : ((S.L : ℝ) / P) ^ 2 ≤ (S.L : ℝ) ^ 2 / P := by
      rw [div_pow, div_le_div_iff₀ (by positivity) hP]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (S.L : ℝ)) hP.le) (sub_nonneg.2 hM1)]
    calc X ^ 2 / (P * Q) ^ 2 = (X / (P * Q)) ^ 2 := by rw [div_pow]
      _ ≤ _ := h2.trans h3
  rw [hX2]
  have t1 : 4 * (2 * (K1 / (P * Q * E) * E) * (Real.sqrt N * (Kg * X))) = (8 * K1 * Real.sqrt N * Kg) * (X / (P * Q)) := by
    field_simp
    ring
  have t2 : 4 * (K2 * (S.L : ℝ) ^ 2 * E ^ 2 / (P * Q * E) ^ 2 * (Real.sqrt N * (cv * X ^ 2))) =
      (4 * K2 * (S.L : ℝ) ^ 2 * Real.sqrt N * cv) * (X ^ 2 / (P * Q) ^ 2) := by
    field_simp
  have t3 : (X ^ 2)⁻¹ * (K1 / (P * Q * E) * (X * E) * (Real.sqrt N * (2 * Real.sqrt N * (2 * Real.sqrt N * (cv * X ^ 2))))) =
      (4 * K1 * N * Real.sqrt N * cv) * (X / (P * Q)) := by
    have hin : Real.sqrt N * (2 * Real.sqrt N * (2 * Real.sqrt N * (cv * X ^ 2))) =
        4 * N * Real.sqrt N * (cv * X ^ 2) := by
      have e : Real.sqrt N * (2 * Real.sqrt N * (2 * Real.sqrt N * (cv * X ^ 2))) =
          4 * (Real.sqrt N * Real.sqrt N) * Real.sqrt N * (cv * X ^ 2) := by ring
      rw [e, hsq]
    rw [hin]
    field_simp
  have b1 : (8 * K1 * Real.sqrt N * Kg) * (X / (P * Q)) ≤ (8 * K1 * Real.sqrt N * Kg) * (S.L / P) :=
    mul_le_mul_of_nonneg_left hXQ (by positivity)
  have b2 : (4 * K2 * (S.L : ℝ) ^ 2 * Real.sqrt N * cv) * (X ^ 2 / (P * Q) ^ 2) ≤
      (4 * K2 * (S.L : ℝ) ^ 2 * Real.sqrt N * cv) * ((S.L : ℝ) ^ 2 / P) :=
    mul_le_mul_of_nonneg_left hXQ2 (by positivity)
  have b3 : (4 * K1 * N * Real.sqrt N * cv) * (X / (P * Q)) ≤ (4 * K1 * N * Real.sqrt N * cv) * (S.L / P) :=
    mul_le_mul_of_nonneg_left hXQ (by positivity)
  have e : 4 * (2 * (K1 / (P * Q * E) * E) * (Real.sqrt N * (Kg * X)) +
        K2 * (S.L : ℝ) ^ 2 * E ^ 2 / (P * Q * E) ^ 2 * (Real.sqrt N * (cv * X ^ 2))) +
      (X ^ 2)⁻¹ * (K1 / (P * Q * E) * (X * E) * (Real.sqrt N * (2 * Real.sqrt N * (2 * Real.sqrt N * (cv * X ^ 2))))) =
      4 * (2 * (K1 / (P * Q * E) * E) * (Real.sqrt N * (Kg * X))) +
        4 * (K2 * (S.L : ℝ) ^ 2 * E ^ 2 / (P * Q * E) ^ 2 * (Real.sqrt N * (cv * X ^ 2))) +
      (X ^ 2)⁻¹ * (K1 / (P * Q * E) * (X * E) * (Real.sqrt N * (2 * Real.sqrt N * (2 * Real.sqrt N * (cv * X ^ 2))))) := by
    ring
  rw [e, t1, t2, t3]
  have hfin : (8 * K1 * Real.sqrt N * Kg) * (S.L / P) + (4 * K2 * (S.L : ℝ) ^ 2 * Real.sqrt N * cv) * ((S.L : ℝ) ^ 2 / P) +
      (4 * K1 * N * Real.sqrt N * cv) * (S.L / P) ≤
      (8 * K1 * S.L * Real.sqrt N * Kg + 4 * K2 * S.L ^ 4 * Real.sqrt N * cv + 16 * K1 * S.L * N * Real.sqrt N * cv) / P := by
    have e2 : (8 * K1 * Real.sqrt N * Kg) * (S.L / P) + (4 * K2 * (S.L : ℝ) ^ 2 * Real.sqrt N * cv) * ((S.L : ℝ) ^ 2 / P) +
        (4 * K1 * N * Real.sqrt N * cv) * (S.L / P) =
        (8 * K1 * S.L * Real.sqrt N * Kg + 4 * K2 * S.L ^ 4 * Real.sqrt N * cv + 4 * K1 * S.L * N * Real.sqrt N * cv) / P := by
      field_simp
    rw [e2]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have : 0 ≤ K1 * S.L * N * Real.sqrt N * cv := by positivity
    linarith
  exact (add_le_add (add_le_add b1 b2) b3).trans hfin

end WalkLocal
end CoreLean

end
