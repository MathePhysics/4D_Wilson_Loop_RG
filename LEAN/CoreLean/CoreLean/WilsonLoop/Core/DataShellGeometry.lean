module

public import CoreLean.LocalSeq
public import CoreLean.WilsonLoop.Core.LayerDistance
public import CoreLean.WilsonLoop.Core.DataOperatorKernels
import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The extra shell in the distance of run A

## Main definitions and statements

* `dataIndex` extends the scale by `-1` outside the local Dirichlet domain.
* `dd_ge_extra` adds the crossing of shell zero to Core `lem:distance`(ii).
* `sum_finer_le` counts the fine sites over each determining point, moving both
  endpoints when the centre belongs to the extra shell.
* `dataShell` and `data_defect_sum_le` instantiate the crossing and summation estimates.

## Implementation notes

The scale of the underlying sequence on the whole torus is zero outside the
Dirichlet domain. Its weighted distance therefore charges the outer collar at
the rate `1 / a₀`. The inner domain is separated from the exterior by this collar.

## References

* Supplement `def:two-local-sequences`, `lem:shell-composition`, `prop:data-operators`.
* Core `def:walk-cubes`, `lem:distance`, `lem:summation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices Real Set WilsonLoop

namespace Lattices.SeqDom

variable (S : SeqDom) (Ω : Set (Tor (ellT S.L S.mT)))

open Classical in
/-- Shell number in run A's convention in Supplement `def:two-local-sequences`. -/
def dataIndex (x : Tor (ellT S.L S.mT)) : ℤ :=
  if x ∈ Ω then S.toContSeq.D.scale x else -1

variable (hsep : ∀ w ∉ Ω, ∀ y ∈ S.Ω 1, S.toContSeq.RM * sp S.L S.k 0 < dist y w)
  {y w : Tor (ellT S.L S.mT)}

@[simp] theorem dataIndex_of_mem (hy : y ∈ Ω) :
    S.dataIndex Ω y = S.toContSeq.D.scale y := by simp [dataIndex, hy]

@[simp] theorem dataIndex_of_notMem (hy : y ∉ Ω) :
    S.dataIndex Ω y = -1 := by simp [dataIndex, hy]

include hsep

/-- Supplement `prop:data-operators`(iii), second term. The final ball about the
exterior point is in layer zero and costs a further full width. -/
theorem dd_ge_extra (y : Tor (ellT S.L S.mT)) (hw : w ∉ Ω) :
    S.toContSeq.RM * S.toContSeq.D.scale y ≤ S.toContSeq.dd y w := by
  let C := S.toContSeq
  have ha := sp_pos (k := S.k) S.Lpos 0
  have hR : 0 < C.RM := S.RMS_pos
  have hl (x : Tor (ellT S.L S.mT)) (hx : dist x w ≤ C.RM * sp S.L S.k 0) :
      C.D.scale x = 0 := by
    refine C.D.scale_eq (Nat.zero_le _) (by simp [C.D.Ω_zero]) ?_
    rw [show C.D.Ω 1 = S.Ω 1 from S.D_Ω 1]
    exact fun h ↦ (hsep w hw x h).not_ge hx
  by_cases hy : C.D.scale y = 0
  · change C.RM * (C.D.scale y : ℝ) ≤ _
    rw [hy, Nat.cast_zero, mul_zero]
    exact C.dd_nonneg _ _
  have hd : C.RM * sp S.L S.k 0 ≤ dist y w :=
    (lt_of_not_ge fun h ↦ hy (hl y h)).le
  have H := wdist_ge_add_div_of_lipschitzWith C.D (φ := fun x ↦ dist x w)
    (LipschitzWith.dist_left w) (n := 0) (r₀ := 0) (z := w)
    (c := C.RM * ((C.D.scale y : ℝ) - 1)) (by positivity) hd (by simp)
    (fun x hx ↦ (hl x hx.le).le) fun x hx _ ↦ by
      have h := wdist_ge_layers C.D (R := C.RM) (M := 1) C.sep
        (C.D.mem_scale y).1 (C.D.mem_scale y).2 (C.D.mem_scale x).1 (C.D.mem_scale x).2
      rw [hl x hx.le, Nat.cast_zero, sub_zero, abs_of_nonneg (Nat.cast_nonneg _), mul_one] at h
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le)).trans h
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).mp H)
  rw [sub_zero, show C.D.a 0 = sp S.L S.k 0 from S.D_a 0,
    mul_div_cancel_right₀ _ ha.ne']
  unfold C
  ring

/-- Shell crossing in Supplement `lem:shell-composition`, including shell `-1`. -/
theorem isShellDist_dataIndex :
    IsShellDist S.toContSeq.dd (S.dataIndex Ω) S.toContSeq.RM := by
  let C := S.toContSeq
  refine ⟨C.dd_nonneg, C.dd_triangle, ?_⟩
  intro x y
  have hR : 0 < C.RM := S.RMS_pos
  have he (z : Tor (ellT S.L S.mT)) : |(C.D.scale z : ℝ) - -1| - 1 =
      (C.D.scale z : ℝ) := by
    rw [sub_neg_eq_add, abs_of_nonneg (by positivity), add_sub_cancel_right]
  unfold dataIndex
  split_ifs with hx hy hy
  · have H := wdist_ge_layers C.D (R := C.RM) (M := 1) C.sep
      (C.D.mem_scale x).1 (C.D.mem_scale x).2 (C.D.mem_scale y).1 (C.D.mem_scale y).2
    rw [mul_one] at H
    push_cast
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hR.le).trans
      ((ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).mp H)
  · push_cast
    rw [he]
    exact S.dd_ge_extra Ω hsep x hy
  · push_cast
    rw [abs_sub_comm, he, Summation.ContSeq.dd, wdist_comm]
    exact S.dd_ge_extra Ω hsep y hx
  · simp only [sub_self, abs_zero, zero_sub, mul_neg, mul_one]
    exact (neg_nonpos.mpr hR.le).trans (C.dd_nonneg x y)

/-- The intermediate sum in Supplement `prop:data-operators`(iii). Both the centre
and the variable may be in the extra shell. The slack in Core `lem:summation`
absorbs the second move. -/
theorem sum_finer_le {δ c : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hRM : S.toContSeq.r1 (1 / 3) δ ≤ S.toContSeq.RM)
    (hc : S.toContSeq.c1 (1 / 3) δ ≤ c)
    {b : Finset (Tor (ellT S.L S.mT))}
    (hb : ∀ x ∈ b, x ∈ S.toContSeq.BF ∨ x ∈ T S.L (S.k + 1) S.mT 0 ∧ x ∉ Ω)
    (hw : w ∈ b) :
    ∑ u ∈ b, exp (-(δ / 3 * S.toContSeq.dd w u)) ≤ 2 * (S.L : ℝ) ^ 4 * c := by
  classical
  let C := S.toContSeq
  have ha := sp_pos (k := S.k) S.Lpos 0
  have hR : 1 ≤ C.RM := by
    change 1 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos S.one_le_R (pow_pos S.Lpos _)).ne'
  have hsp : sp S.L (S.k + 1) 1 = sp S.L S.k 0 := by
    have := S.Lpos
    simp only [sp, eta, pow_succ, pow_zero, one_mul]
    field_simp
  have hlat {x} (hx : x ∈ C.BF) : x ∈ T S.L (S.k + 1) S.mT 1 := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hx
    have hx' := C.inLat_zero (C.mem_GamF.mp hi).1
    rw [T, hsp, S.sp_eq_aa]
    exact hx'
  have hproj (x) (hx : x ∈ b) : ∃ z ∈ C.BF, x ∈ Bn S.L (S.k + 1) S.mT 1 1 z := by
    rcases hb x hx with h | ⟨h, ho⟩
    · refine ⟨x, h, ?_, T_subset 0 (hlat h)⟩
      rw [Δ, hsp, mem_cell, sub_self, norm_zero]
      positivity
    obtain ⟨z, ⟨hz, hxz⟩, -⟩ := Bn_partition S.L_odd (j := 1) (n := 1)
      le_rfl (Nat.succ_pos S.k) h
    refine ⟨z, Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _),
      C.mem_GamF.mpr ?_⟩, hxz⟩
    rw [show C.Gam 0 = S.Γ 0 from S.toContSeq_Gam 0]
    rw [T, hsp] at hz
    refine ⟨⟨by simp [S.Ω_zero], hz⟩, fun hh ↦ ?_⟩
    have hd := hxz.1
    rw [Δ, hsp] at hd
    have hd' : dist z x ≤ sp S.L S.k 0 / 2 := by rw [dist_comm]; exact hd
    linarith only [hd', hsep x ho z hh, ha, le_mul_of_one_le_left ha.le hR]
  choose! φ hφ hcell using hproj
  have hn (z) (hz : z ∈ C.BF) : (b.filter fun x ↦ φ x = z).card ≤ S.L ^ 4 := by
    have eq := Bn_ncard S.L_odd (n := 1) le_rfl (Nat.succ_pos S.k) (hlat hz)
    rw [mul_one] at eq
    rw [← ncard_coe_finset, ← eq]
    apply ncard_le_ncard _ (finite_of_ncard_pos (by rw [eq]; exact pow_pos S.Lpos _))
    intro x hx
    obtain ⟨hxb, rfl⟩ := Finset.mem_filter.mp hx
    exact hcell x hxb
  have hd (x) (hx : x ∈ b) : C.dd x (φ x) ≤ 2 := by
    have h := (hcell x hx).1
    rw [Δ, hsp, S.sp_eq_aa] at h
    refine (C.dd_le _ _).trans ?_
    rw [inv_mul_le_iff₀ (C.a_pos _)]
    exact (Summation.ContSeq.dist1_le_four_dist _ _).trans (by
      have : dist x (φ x) ≤ C.a 0 / 2 := h
      linarith)
  have hr (x) (hx : x ∈ b) : C.dd (φ w) (φ x) ≤ C.dd w x + 4 := by
    have hw' : C.dd (φ w) w ≤ 2 := by rw [Summation.ContSeq.dd, wdist_comm]; exact hd w hw
    linarith [C.dd_triangle (φ w) w (φ x), C.dd_triangle w x (φ x), hd x hx]
  refine (Finset.sum_exp_neg_le_of_card_fiber_le (μ := δ / 3) (by positivity)
    hφ hn hr).trans ?_
  have hsum := C.summation_half_c1 (by norm_num : (0 : ℝ) < 1 / 3) hδ hRM (hφ w hw)
  rw [show 1 / 3 * δ = δ / 3 by ring] at hsum
  have hexp : exp (δ / 3 * 4) ≤ 4 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, ← le_log_iff_exp_le (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [log_two_gt_d9]
  push_cast
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
    (hsum.trans (by gcongr : C.c1 (1 / 3) δ / 2 ≤ c / 2))
    (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le) (by positivity)).trans_eq ?_
  ring

/-- Squared shell spacings in Supplement `prop:data-operators`, including
`ℓ₋₁² = (a₀/L)²` on the exterior. -/
def dataScaleSq (z : Tor (ellT S.L S.mT)) : ℝ :=
  ((S.L : ℝ) ^ (S.dataIndex Ω z : ℝ) * sp S.L S.k 0) ^ 2

/-- Supplement `def:two-local-sequences` in the shell geometry of `prop:data-operators`. -/
theorem dataShell :
    DataShell S.toContSeq.dd (S.dataIndex Ω) (S.dataScaleSq Ω) S.toContSeq.RM S.L := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha := sp_pos (k := S.k) S.Lpos 0
  refine { toIsShellDist := S.isShellDist_dataIndex Ω hsep
           symm := fun x y ↦ congrArg ENNReal.toReal (wdist_comm _ x y)
           one_le := by exact_mod_cast (show 1 ≤ S.L from S.Lpos)
           pos := fun x ↦ by unfold dataScaleSq; positivity
           ratio := ?_ }
  intro x y
  unfold dataScaleSq
  rw [← div_pow, mul_div_mul_right _ _ ha.ne', ← Real.rpow_sub hL, mul_comm (2 : ℝ),
    Real.rpow_mul hL.le, Real.rpow_two]

/-- Supplement `eq:data-defect-core` for the two sums over the actual shell
geometry. Only the kernel bounds remain to be supplied by the operators. -/
theorem data_defect_sum_le {δ β B N F c₁ c₃ c₉ : ℝ}
    {a b e : Finset (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)}
    {G E H Δ K C A : Tor (ellT S.L S.mT) → Tor (ellT S.L S.mT) → ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hB : 0 ≤ B) (hF : 0 ≤ F) (hN : 1 ≤ N)
    (hRM : S.toContSeq.r1 (1 / 3) (δ / 81) ≤ S.toContSeq.RM)
    (hw : 2 ^ 10 * log S.L ≤ δ * S.toContSeq.RM)
    (ha : ∀ x ∈ a, x ∈ S.toContSeq.BF ∧ x ∈ Ω)
    (he : ∀ x ∈ e, x ∈ T S.L (S.k + 1) S.mT 0 ∧ x ∉ Ω)
    (hb : b = a ∪ e) (hy : y ∈ a) (hz : z ∈ a)
    (hc₁ : S.toContSeq.c1 (1 / 3) δ ≤ c₁)
    (hc₃ : S.toContSeq.c1 (1 / 3) (δ / 3) ≤ c₃)
    (hc₉ : S.toContSeq.c1 (1 / 3) (δ / 9) ≤ c₉)
    (bounds : DataShell.KernelBounds S.toContSeq.dd (S.dataIndex Ω) (S.dataScaleSq Ω)
      S.L δ β B N F a b e y z G E H Δ K C A) :
    (∑ x ∈ a, ∑ u ∈ a, C y x * Δ x u * A u z) + ∑ w ∈ e, ∑ u ∈ a, C y w * K w u * A u z ≤
      ((S.L : ℝ) ^ (3 * β + 6) * c₉ ^ 2 * B ^ 2 * (8 * N * (S.L : ℝ) ^ 6 * c₃ * B * F) +
        4 * (S.L : ℝ) ^ 10 * c₁ * c₃ ^ 2 * B ^ 4) / S.dataScaleSq Ω y ^ 2 *
        (S.L : ℝ) ^ (-β * min (S.dataIndex Ω y : ℝ) (S.dataIndex Ω z : ℝ)) *
        exp (-(δ / 27 * S.toContSeq.dd y z)) := by
  have shell := S.dataShell Ω hsep
  have width : (β + 6) * log S.L ≤ δ / 27 * S.toContSeq.RM := by
    have hl := log_nonneg shell.one_le
    linarith [mul_le_mul_of_nonneg_right hβ' hl]
  have rate (t : ℝ) (ht : δ / 81 ≤ t) :
      S.toContSeq.r1 (1 / 3) t ≤ S.toContSeq.RM :=
    (S.toContSeq.r1_anti_of_mul_le (by positivity : 0 < 1 / 3 * (δ / 81))
      (mul_le_mul_of_nonneg_left ht (by norm_num))).trans hRM
  have shared (x) (hx : x ∈ a) : 0 ≤ S.dataIndex Ω x := by
    rw [S.dataIndex_of_mem Ω (ha x hx).2]
    positivity
  have hb' : ∀ x ∈ b, x ∈ S.toContSeq.BF ∨ x ∈ T S.L (S.k + 1) S.mT 0 ∧ x ∉ Ω := by
    rw [hb]
    exact fun x hx ↦ (Finset.mem_union.mp hx).imp (fun h ↦ (ha x h).1) (he x)
  have hab : a ⊆ b := hb ▸ Finset.subset_union_left
  have heb : e ⊆ b := hb ▸ Finset.subset_union_right
  have h₃ (x) (hx : x ∈ a) :
      ∑ u ∈ b, exp (-(δ / 9 * S.toContSeq.dd x u)) ≤ 2 * (S.L : ℝ) ^ 4 * c₃ := by
    rw [show δ / 9 = δ / 3 / 3 by ring]
    exact S.sum_finer_le Ω hsep (by positivity) (by linarith) (rate _ (by linarith))
      hc₃ hb' (hab hx)
  have coarse {t c : ℝ} (ht : δ / 81 ≤ t) (hc : S.toContSeq.c1 (1 / 3) t ≤ c)
      (x) (hx : x ∈ a) :
      ∑ u ∈ a, exp (-(1 / 3 * t * S.toContSeq.dd x u)) ≤ c := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu ↦ (ha u hu).1)
      (fun _ _ _ ↦ (exp_pos _).le)).trans
      ((S.toContSeq.summation (by norm_num) (by linarith) (rate t ht) (ha x hx).1).trans hc)
  refine shell.data_defect_sum_le hδ hβ hB hF hN width
    (fun x hx ↦ S.dataIndex_of_notMem Ω (he x hx).2) shared (shared y hy) bounds
    ((zero_le_one.trans (S.toContSeq.one_le_c1 (by norm_num) hδ)).trans hc₁)
    (fun x hx ↦ S.sum_finer_le Ω hsep hδ hδ' (rate _ (by linarith)) hc₁ hb' (heb hx))
    h₃ ((Finset.sum_le_sum_of_subset_of_nonneg heb (fun _ _ _ ↦ (exp_pos _).le)).trans
      (h₃ y hy)) ?_ ?_ ?_
  · rw [show δ / 9 = 1 / 3 * (δ / 3) by ring]
    simpa only [shell.symm z] using coarse (by linarith) hc₃ z hz
  · rw [show δ / 27 = 1 / 3 * (δ / 9) by ring]
    exact coarse (by linarith) hc₉ y hy
  · rw [show δ / 27 = 1 / 3 * (δ / 9) by ring]
    simpa only [shell.symm z] using coarse (by linarith) hc₉ z hz

end Lattices.SeqDom

namespace WilsonLoop

open WalkLocal

/-- The separation at index zero in Supplement `def:two-local-sequences` holds
even for the union of whole grid cells inside the target ball. -/
theorem data_separation {S : SeqDom} (D : LocalSpec S) (hj : 0 < D.j)
    {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : cellUnion (D.sl 0) (D.tgt 0) ⊆ Ω)
    (w) (hw : w ∉ Ω) (y) (hy : y ∈ D.toSeqDom.Ω 1) :
    D.toSeqDom.toContSeq.RM * sp S.L S.k 0 < dist y w := by
  obtain ⟨u, hu, hu'⟩ := exists_out_of_not_mem_cellUnion (D.sl_pos 0) (fun h ↦ hw (hΩ h))
  rw [D.tgt_lt hj, Metric.mem_closedBall, not_le] at hu'
  have hy' : dist y D.c ≤ D.ρ 1 := by
    have h := D.Ωl_subset_tgt (n := 1) one_ne_zero hy
    by_cases h1 : 1 = D.j
    · rw [h1, D.tgt_eq] at h
      rw [h1]
      exact h.1
    rw [D.tgt_lt (by omega)] at h
    exact h
  have hm : D.ρ 1 + ((D.R' + 2 : ℕ) : ℝ) * D.sl 0 ≤ D.ρ 0 := D.hρ 0 hj
  have huw : dist u w ≤ D.sl 0 := by rwa [dist_eq_norm]
  change ((D.R' * S.L ^ D.m' : ℕ) : ℝ) * _ < _
  rw [Nat.cast_mul, mul_assoc]
  change (D.R' : ℝ) * D.sl 0 < _
  rw [Nat.cast_add, Nat.cast_ofNat] at hm
  linarith [dist_triangle u w D.c, dist_triangle w y D.c, dist_comm y w, D.sl_pos 0]

end WilsonLoop

/-- Supplement `def:two-local-sequences`. See `WilsonLoop.data_separation`. -/
@[deprecated (since := "2026-12-31")]
alias WalkLocal.LocalSpec.data_separation := WilsonLoop.data_separation

end CoreLean
