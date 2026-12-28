module

public import CoreLean.SupW2
public import CoreLean.TW12

@[expose] public section

/-! # `lem:vertex-walks`, term (c): blocks near `y` and the differences of `h_□²λ`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (e) (l. 10195–10199): "the differences of `h²_□` are at
most `2C_h(M_wa_j)^{-1}`, … so that the first differences of `h²_□λ` exceed `h²_□` times those of `λ` by at most
`a_j^{-1}` times the suprema of `λ` over the neighbouring sites". Here:
* `near_aB`, `near_dF`: for a site `z` with `|z - y|_∞ ≤ KL^{j(y)}`, the block of `z` has the spacing at most `L²a_y` and
  the weighted distance at most `4L(K + L²)` from `y` (as `tilde_aB`, `tilde_dF`, with `K` in place of `1`);
* `dfw_hsq_le`: `‖D_{𝐔,μ}(h_□²λ)(x)‖ ≤ (1 + 2C_{pu}L⁴/M_w)N_{y'}(λ)` for the block `Δ(y')` of `x`
  (`D(h²λ) = h²(x + e)Dλ + a₀^{-1}(h²(x + e) - h²(x))λ`, `|h(x + e) - h(x)| ≤ C_{pu}L³d(x, x + e)/M_w` by `hW_lip_sites`,
  `d(x, x + e) ≤ L^{1-j(x)}` by `dF_le_near`, `‖λ(x)‖ ≤ a₀a_{y'}N_{y'}(λ)`).
* `near_aB`, `near_dF`, `dfw_hsq_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma pow_ratio_le (j : ℕ) : (S.L : ℝ) ^ j / (S.L : ℝ) ^ (j - 1) ≤ S.L := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rcases Nat.eq_zero_or_pos j with h | h
  · rw [h]; simp; exact S.Lpos
  · rw [div_le_iff₀ (by positivity), ← pow_succ']
    have : j - 1 + 1 = j := Nat.sub_add_cancel h
    rw [this]

/-- **The spacing of the block of a site near `y`**: `a_{y'} ≤ L²a_y` for `|z - y|_∞ ≤ KL^{j(y)}`. -/
lemma near_aB (K : ℕ) (hRM : 4 * (K + 1 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y : Bp S} {z : Fine}
    (hz : Blocks.dinf z y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1) :
    aB S (bcB S z) ≤ (S.L : ℝ) ^ 2 * aB S y := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hRM0 : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) < 4 * (K + 1 : ℝ) * S.L := by positivity
    linarith
  have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
  have h1 := (pow_sc_le_dF S y.1 z).1
  have hpow : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
  have hzd' : (Blocks.dinf y.1 z : ℝ) ≤ K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    rw [Blocks.dinf_comm]; exact_mod_cast hz
  have hzd : (Blocks.dinf y.1 z : ℝ) < (K + 1) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by nlinarith
  have hdF := S.dF_le_near (c := K + 1) (by nlinarith) y.1 z hzd
  have hd1 : (Blocks.d1 y.1 z : ℝ) ≤ 4 * (K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) := by
    have h5 : (Blocks.d1 y.1 z : ℝ) ≤ 4 * (Blocks.dinf y.1 z : ℝ) := by exact_mod_cast d1_le_four_dinf' y.1 z
    linarith
  have hdF4 : S.dF y.1 z ≤ 4 * (K + 1) * S.L := by
    refine hdF.trans ?_
    calc (Blocks.d1 y.1 z : ℝ) / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)
        ≤ 4 * (K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) := by gcongr
      _ = 4 * K * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)) := by ring
      _ ≤ 4 * K * S.L := by gcongr; exact pow_ratio_le _
      _ ≤ 4 * (K + 1) * S.L := by nlinarith
  have hexp : Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z) ≤ S.L := by
    have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
    have hle : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z ≤ Real.log S.L := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hRM0]
      exact mul_le_mul_of_nonneg_left (hdF4.trans hRM) hlog
    calc Real.exp _ ≤ Real.exp (Real.log S.L) := Real.exp_le_exp.2 hle
      _ = S.L := Real.exp_log (by linarith)
  unfold aB
  rw [hsc]
  calc (S.L : ℝ) ^ (S.toDomSeq).sc z
      ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 *
          Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 z) := h1
    _ ≤ S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 * S.L := by gcongr
    _ = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by ring

/-- **The weighted distance from `y` to the block of a site near `y`**: at most `4L(K + 1 + L²)`. -/
lemma near_dF (K : ℕ) (hRM : 4 * (K + 1 + (S.L : ℝ) ^ 2) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y : Bp S} {z : Fine}
    (hz : Blocks.dinf z y.1 ≤ K * S.L ^ S.toDomSeq.sc y.1) :
    S.dF y.1 (bcB S z).1 ≤ 4 * S.L * (K + 1 + (S.L : ℝ) ^ 2) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hRM' : 4 * (K + 1 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have haB := near_aB K hRM' hz
  have hsc : S.toDomSeq.sc (bcB S z).1 = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) (SFBounds.mem_blk_bc S z)).symm
  have hzb : Blocks.dinf z (bcB S z).1 ≤ S.L ^ S.toDomSeq.sc z := by
    refine (dinf_bc_le z).trans ?_
    unfold Blocks.half
    omega
  have hpow : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
  have hd : (Blocks.dinf y.1 (bcB S z).1 : ℝ) < (K + 1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
    have ht := Blocks.dinf_triangle y.1 z (bcB S z).1
    have h1 : (Blocks.dinf y.1 (bcB S z).1 : ℝ) ≤ Blocks.dinf y.1 z + Blocks.dinf z (bcB S z).1 := by
      exact_mod_cast ht
    have h2 : (Blocks.dinf y.1 z : ℝ) ≤ K * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
      rw [Blocks.dinf_comm]; exact_mod_cast hz
    have h3 : (Blocks.dinf z (bcB S z).1 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc z := by exact_mod_cast hzb
    have h4 : (S.L : ℝ) ^ S.toDomSeq.sc z ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
      have := haB; unfold aB at this; rwa [hsc] at this
    nlinarith
  have hdF := S.dF_le_near (c := K + 1 + (S.L : ℝ) ^ 2) (by nlinarith) y.1 (bcB S z).1 hd
  have hd1 : (Blocks.d1 y.1 (bcB S z).1 : ℝ) ≤
      4 * ((K + 1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) := by
    have h5 : (Blocks.d1 y.1 (bcB S z).1 : ℝ) ≤ 4 * (Blocks.dinf y.1 (bcB S z).1 : ℝ) := by
      exact_mod_cast d1_le_four_dinf' y.1 (bcB S z).1
    linarith
  refine hdF.trans ?_
  calc (Blocks.d1 y.1 (bcB S z).1 : ℝ) / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)
      ≤ 4 * ((K + 1 + (S.L : ℝ) ^ 2) * (S.L : ℝ) ^ (S.toDomSeq).sc y.1) /
          (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1) := by gcongr
    _ = 4 * (K + 1 + (S.L : ℝ) ^ 2) *
          ((S.L : ℝ) ^ (S.toDomSeq).sc y.1 / (S.L : ℝ) ^ ((S.toDomSeq).sc y.1 - 1)) := by ring
    _ ≤ 4 * (K + 1 + (S.L : ℝ) ^ 2) * S.L := by gcongr; exact pow_ratio_le _
    _ = 4 * S.L * (K + 1 + (S.L : ℝ) ^ 2) := by ring

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

/-- **The forward differences of `h_□²λ`**: `‖D_{𝐔,μ}(h_□²λ)(x)‖ ≤ (1 + 2C_{pu}L⁴/M_w)N_{y'}(λ)` for the block of `x`. -/
lemma dfw_hsq_le (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (q : Cube S hM hR)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (u : Fine → Mat) (μ : Fin 4) (x : Fine) :
    ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u)) x‖ ≤
      (1 + 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM) *
        retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) := by
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hCpu : (0 : ℝ) ≤ Cpu S.L := by linarith [three_le_Cpu S.L]
  set h := hWDir S hM hR hD q with hh
  set Nn := retainedBlockNorm U β (.field 1) (fun _ => u) (bcB S x) with hNn
  have hN0 : 0 ≤ Nn := field_nonneg U β _ _
  have hxb := mem_blockOf_bcB (S := S) x
  have hfield := blk_field_le U β (fun _ : Fin 1 => u) (bcB S x) hxb
  have hspz : 0 < SequenceAverages.a0 S * aB S (bcB S x) := mul_pos ha0 (aB_pos S _)
  -- the value and the difference of `u` at `x`
  have hval : ‖u x‖ ≤ SequenceAverages.a0 S * aB S (bcB S x) * Nn := by
    have h3 : (SequenceAverages.a0 S * aB S (bcB S x))⁻¹ * ‖fun _ : Fin 1 => u x‖ ≤ Nn :=
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) hfield
    rw [inv_mul_le_iff₀ hspz] at h3
    exact (norm_le_pi_norm (fun _ : Fin 1 => u x) 0).trans h3
  have hdu : ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x‖ ≤ Nn := by
    have h3 : ‖fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 ((fun _ : Fin 1 => u) j.1) x‖ ≤ Nn :=
      le_trans (le_add_of_nonneg_left (by positivity)) hfield
    exact (norm_le_pi_norm (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 u x) (0, μ)).trans h3
  -- the difference of `h` along the bond
  have hdist : S.dF x (x + unit _ μ) ≤ S.L / (S.L : ℝ) ^ (S.toDomSeq).sc x := by
    have h1 : Blocks.dinf x (x + unit _ μ) ≤ 1 := by rw [Blocks.dinf_comm]; exact dinf_add_unit x μ
    have hone : (Blocks.dinf x (x + unit _ μ) : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc x := by
      have h2 : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc x := one_le_pow₀ hL1
      have : (Blocks.dinf x (x + unit _ μ) : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    have hd := S.dF_le_near (c := 2) (by linarith) x (x + unit _ μ) hone
    have hd1 : (Blocks.d1 x (x + unit _ μ) : ℝ) ≤ 1 := by exact_mod_cast d1_add_unit_le x μ
    have hp : (0 : ℝ) < (S.L : ℝ) ^ ((S.toDomSeq).sc x - 1) := by positivity
    have hp' : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc x := by positivity
    refine hd.trans ?_
    calc (Blocks.d1 x (x + unit _ μ) : ℝ) / (S.L : ℝ) ^ ((S.toDomSeq).sc x - 1)
        ≤ 1 / (S.L : ℝ) ^ ((S.toDomSeq).sc x - 1) := by gcongr
      _ = ((S.L : ℝ) ^ (S.toDomSeq).sc x / (S.L : ℝ) ^ ((S.toDomSeq).sc x - 1)) / (S.L : ℝ) ^ (S.toDomSeq).sc x := by
          field_simp
      _ ≤ S.L / (S.L : ℝ) ^ (S.toDomSeq).sc x := by gcongr; exact pow_ratio_le _
  have hlip := hW_lip_sites hD q (x + unit _ μ) x
  rw [S.dF_comm] at hlip
  have hsc : S.toDomSeq.sc (bcB S x).1 = S.toDomSeq.sc x :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S x) (SFBounds.mem_blk_bc S x)).symm
  have haBx : aB S (bcB S x) = (S.L : ℝ) ^ (S.toDomSeq).sc x := by unfold aB; rw [hsc]
  have hdh : |h (x + unit _ μ) - h x| ≤ Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * aB S (bcB S x)) := by
    refine hlip.trans ?_
    rw [haBx]
    have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
    have hp' : (0 : ℝ) < (S.L : ℝ) ^ (S.toDomSeq).sc x := by positivity
    calc Cpu S.L * (S.L : ℝ) ^ 2 * S.L * S.dF x (x + unit _ μ) / (S.L : ℝ) ^ S.mM
        ≤ Cpu S.L * (S.L : ℝ) ^ 2 * S.L * (S.L / (S.L : ℝ) ^ (S.toDomSeq).sc x) / (S.L : ℝ) ^ S.mM := by
          gcongr
      _ = Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (S.toDomSeq).sc x) := by
          field_simp
  have hh1 : |h (x + unit _ μ)| ≤ 1 := hWDir_abs_le hD (x + unit _ μ)
  have hh0 : |h x| ≤ 1 := hWDir_abs_le hD x
  have hdh2 : |h (x + unit _ μ) ^ 2 - h x ^ 2| ≤
      2 * (Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * aB S (bcB S x))) := by
    have e : h (x + unit _ μ) ^ 2 - h x ^ 2 = (h (x + unit _ μ) - h x) * (h (x + unit _ μ) + h x) := by ring
    rw [e, abs_mul]
    have : |h (x + unit _ μ) + h x| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    calc |h (x + unit _ μ) - h x| * |h (x + unit _ μ) + h x| ≤
        (Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * aB S (bcB S x))) * 2 :=
          mul_le_mul hdh this (abs_nonneg _) (by have := aB_pos S (bcB S x); positivity)
      _ = _ := by ring
  -- the decomposition of the difference
  have hdec : Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ
      (hCDir (N := N) S hM hR hD q (hCDir (N := N) S hM hR hD q u)) x =
      (((h (x + unit _ μ) ^ 2 : ℝ)) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x +
        (((SequenceAverages.a0 S)⁻¹ * (h (x + unit _ μ) ^ 2 - h x ^ 2) : ℝ) : ℂ) • u x := by
    simp only [Dfw]
    change ((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹ • (Ad (U μ x) (((h (x + unit _ μ) : ℝ) : ℂ) •
        (((h (x + unit _ μ) : ℝ) : ℂ) • u (x + unit _ μ))) - ((h x : ℝ) : ℂ) • (((h x : ℝ) : ℂ) • u x)) = _
    rw [Ad_smul, Ad_smul]
    push_cast
    module
  rw [hdec]
  have ha0' : ‖(((SequenceAverages.a0 S)⁻¹ * (h (x + unit _ μ) ^ 2 - h x ^ 2) : ℝ) : ℂ)‖ ≤
      (SequenceAverages.a0 S)⁻¹ * (2 * (Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * aB S (bcB S x)))) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ha0]
    exact mul_le_mul_of_nonneg_left hdh2 (inv_nonneg.2 ha0.le)
  have hsq1 : ‖(((h (x + unit _ μ) ^ 2 : ℝ)) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg (h (x + unit _ μ)), sq_abs (h (x + unit _ μ))]
  have hM0 : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have haBx0 := aB_pos S (bcB S x)
  calc ‖(((h (x + unit _ μ) ^ 2 : ℝ)) : ℂ) • Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U μ u x +
        (((SequenceAverages.a0 S)⁻¹ * (h (x + unit _ μ) ^ 2 - h x ^ 2) : ℝ) : ℂ) • u x‖
      ≤ 1 * Nn + (SequenceAverages.a0 S)⁻¹ * (2 * (Cpu S.L * (S.L : ℝ) ^ 4 / ((S.L : ℝ) ^ S.mM * aB S (bcB S x)))) *
          (SequenceAverages.a0 S * aB S (bcB S x) * Nn) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul]; exact mul_le_mul hsq1 hdu (norm_nonneg _) zero_le_one
        · rw [norm_smul]; exact mul_le_mul ha0' hval (norm_nonneg _) (by positivity)
    _ = (1 + 2 * Cpu S.L * (S.L : ℝ) ^ 4 / (S.L : ℝ) ^ S.mM) * Nn := by
        field_simp

end WalkFamilies
end CoreLean

end
