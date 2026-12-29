module

public import CoreLean.SFIMSBounds
public import CoreLean.WilsonLoop.Core.SequenceSiteDistance

/-!
# The weighted distance out of a set and through the layers below it

The weighted distance of a sequence of domains (Core, `def:distance`) is at least the distance in
the unit `a_n` of the last scale `n` of the sequence, and at least `RM` for every layer which a path
has to cross (`lem:distance`(ii), upstream's `wdist_ge_layers`). This file adds the two bounds: a
path from a site of a set `A` of a small scale to a site outside `A`, where the sites next to `A`
lie in the last domain `Ω_n`, crosses the layers before it leaves `A`, and in these layers its
length is measured in the units `a_i ≤ a_n / L`, so that the crossing costs `(1 - L⁻¹) RM` for every
layer in addition to the distance in the unit `a_n`. The Core uses the sum in the proof of
`lem:old-region-configuration` ("`d'(y, S) ≥ LMR_{h+1} - 2 + 27 M_c max {h - j - 2, 0}` by Lemma
`lem:distance`(ii)").

`wdist_ge_ball_add_layers` (`Core/LayerDistance.lean`) is the other combined bound: there the path
starts in the layer `n`, at the centre of a ball in `Ω_n`, so that the two parts of its length lie
one after the other and nothing is lost.  Here the path starts in the lower layers and the two
parts overlap, which costs the factor `1 - L⁻¹` of the layers.

## Main statements

* `CoreLean.wlen_ge_dist1_add_layers`: the bound for one path, for the data of `def:distance`.
* `CoreLean.WilsonLoop.Scales.exists_mem_Δ_of_path`: a path of the torus which leaves a set of fine
  sites meets the cell of a site next to the set.
* `CoreLean.WilsonLoop.DomainSeq.dinf_div_pow_add_le_siteDist`: the bound for the weighted distance
  of two fine sites.

## References

* Core, `def:distance`, `lem:distance`(ii), `lem:old-region-configuration`.
-/

@[expose] public section

open MeasureTheory Set

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

/-- **The distance and the cost of the layers add up** (Core, `lem:distance`(ii), and the proof of
`lem:old-region-configuration`): let the scales of a sequence be at most `n`, and let
`a_i ≤ (1 - θ) a_n` for `i < n`.  A path from a point outside `Ω_{j+1}` which meets `Ω_n` has a
weighted length of at least `|z - z'|₁ / a_n + θ RM (n - j - 1)`.

Before the path meets `Ω_n` the weight is `a_i⁻¹` with `i < n`, hence at least
`a_n⁻¹ + θ a_i⁻¹`, and this part of the path crosses the layers `j < i < n`
(`wlen_ge_layers`). -/
theorem wlen_ge_dist1_add_layers {p : ℝ} (D : DomainData p) {R M : ℝ} (hRM : 0 ≤ R * M)
    (hsep : ∀ i, 1 ≤ i → i < D.k → ∀ x ∉ D.Ω i, ∀ y ∈ D.Ω (i + 1), R * M * D.a i ≤ dist x y)
    {θ : ℝ} (hθ : 0 ≤ θ) {j n : ℕ} (hjn : j < n) (hnk : n ≤ D.k) (hn : D.Ω (n + 1) = ∅)
    (ha : ∀ i < n, D.a i ≤ (1 - θ) * D.a n) {z z' : Tor p} (hz : z ∉ D.Ω (j + 1))
    (P : TPath p z z') {s : ℝ} (hs : s ∈ Icc 0 P.T) (hsn : projT p (P.γ s) ∈ D.Ω n) :
    ENNReal.ofReal ((D.a n)⁻¹ * dist1 z z' + θ * (R * M * ((n : ℝ) - j - 1))) ≤
      wlen D P.γ 0 P.T := by
  have han := D.a_pos' n
  have hjn' : (0 : ℝ) ≤ (n : ℝ) - j - 1 := by
    have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
    linarith
  -- the first time `t` at which the path is in `Ω_n`
  have hgc : Continuous fun t ↦ projT p (P.γ t) := continuous_projT.comp P.lip.continuous
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right ((D.Ω_closed n).preimage hgc)).exists_isLeast
    ⟨s, hs, hsn⟩
  have hbefore : ∀ u ∈ Ico 0 t, projT p (P.γ u) ∉ D.Ω n := fun u hu h ↦
    absurd (hmin ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩) (not_le.2 hu.2)
  -- the two parts of the length
  set F : ℝ → ℝ≥0∞ := fun u ↦ ∑ ν, ‖deriv (fun s ↦ P.γ s ν) u‖ₑ with hF
  have hFm : Measurable F := Finset.measurable_sum _ fun ν _ ↦ (measurable_deriv _).eNorm
  have h₁ : ENNReal.ofReal (dist1 z z') ≤ ∫⁻ u in Icc 0 P.T, F u := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans (ofReal_sum_abs_sub_le P.lip P.T_nonneg)
    have h := dist1_projT_le (p := p) (P.γ 0) (P.γ P.T)
    rw [P.start, P.stop] at h
    refine h.trans_eq (Finset.sum_congr rfl fun ν _ ↦ abs_sub_comm _ _)
  have h₂ : ENNReal.ofReal (R * M * ((n : ℝ) - j - 1)) ≤ ∫⁻ u in Ico 0 t, wIntegrand D P.γ u := by
    rw [restrict_Ico_eq_restrict_Icc]
    exact wlen_ge_layers D hsep hjn hnk hz ht.2 (P.restr t ht.1.1)
  calc ENNReal.ofReal ((D.a n)⁻¹ * dist1 z z' + θ * (R * M * ((n : ℝ) - j - 1)))
      = ENNReal.ofReal (D.a n)⁻¹ * ENNReal.ofReal (dist1 z z') +
          ENNReal.ofReal θ * ENNReal.ofReal (R * M * ((n : ℝ) - j - 1)) := by
        rw [ENNReal.ofReal_add (mul_nonneg (inv_nonneg.2 han.le) (dist1_nonneg _ _))
          (mul_nonneg hθ (mul_nonneg hRM hjn')), ENNReal.ofReal_mul (inv_nonneg.2 han.le),
          ENNReal.ofReal_mul hθ]
    _ ≤ ENNReal.ofReal (D.a n)⁻¹ * (∫⁻ u in Icc 0 P.T, F u) +
          ENNReal.ofReal θ * ∫⁻ u in Ico 0 t, wIntegrand D P.γ u := by gcongr
    _ = ∫⁻ u in Icc 0 P.T, (ENNReal.ofReal (D.a n)⁻¹ * F u +
          (Ico 0 t).indicator (fun u ↦ ENNReal.ofReal θ * wIntegrand D P.γ u) u) := by
        rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm,
          lintegral_indicator measurableSet_Ico,
          Measure.restrict_restrict_of_subset
            (Ico_subset_Icc_self.trans (Icc_subset_Icc_right ht.1.2)),
          lintegral_const_mul _ (measurable_wIntegrand D P.lip.continuous)]
    _ ≤ wlen D P.γ 0 P.T := lintegral_mono fun u ↦ ?_
  -- the weights
  by_cases hu : u ∈ Ico 0 t
  · rw [indicator_of_mem hu]
    set z₀ := projT p (P.γ u)
    have hin : D.scale z₀ < n := by
      by_contra h
      exact hbefore u hu (D.Ω_anti (not_lt.1 h) (D.mem_scale z₀).1)
    have hai := D.a_pos' (D.scale z₀)
    have hw : (D.a n)⁻¹ + θ * D.weight z₀ ≤ D.weight z₀ := by
      have h := ha _ hin
      rw [DomainData.weight, ← sub_nonneg]
      have : (D.a (D.scale z₀))⁻¹ - ((D.a n)⁻¹ + θ * (D.a (D.scale z₀))⁻¹) =
          ((1 - θ) * D.a n - D.a (D.scale z₀)) * ((D.a (D.scale z₀))⁻¹ * (D.a n)⁻¹) := by
        field_simp
        ring
      rw [this]
      exact mul_nonneg (sub_nonneg.2 h) (by positivity)
    have hw₀ : 0 ≤ D.weight z₀ := inv_nonneg.2 hai.le
    calc ENNReal.ofReal (D.a n)⁻¹ * F u + ENNReal.ofReal θ * wIntegrand D P.γ u
        = ENNReal.ofReal ((D.a n)⁻¹ + θ * D.weight z₀) * F u := by
          rw [ENNReal.ofReal_add (inv_nonneg.2 han.le) (mul_nonneg hθ hw₀), ENNReal.ofReal_mul hθ,
            add_mul, mul_assoc]
          rfl
      _ ≤ ENNReal.ofReal (D.weight z₀) * F u := by gcongr
  · rw [indicator_of_notMem hu, add_zero]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (D.inv_a_le_weight hn _)) le_rfl

namespace WilsonLoop

open Lattices

/-- **A path of the torus which leaves a set `A` of fine sites meets the cell of a site next to
`A`**: at the first time at which it is in the closed union of the cells of the other sites. -/
theorem Scales.exists_mem_Δ_of_path {S : Scales} {A : Finset (Site S.size)} {x y : Site S.size}
    (hx : x ∈ A) (hy : y ∉ A) (P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y)) :
    ∃ t ∈ Icc 0 P.T, ∃ u ∈ A, ∃ v ∉ A, Blocks.dinf u v ≤ 1 ∧
      projT (ellT S.L S.mT) (P.γ t) ∈ Δ S.L S.k S.mT 0 (S.emb v) := by
  have hcl : ∀ B : Finset (Site S.size), IsClosed (S.toTorus B) := fun B ↦
    isClosed_biUnion_finset fun _ _ ↦ Metric.isClosed_closedBall
  have hgc : Continuous fun t ↦ projT (ellT S.L S.mT) (P.γ t) :=
    continuous_projT.comp P.lip.continuous
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right ((hcl Aᶜ).preimage hgc)).exists_isLeast
    ⟨P.T, ⟨P.T_nonneg, le_rfl⟩, by
      rw [mem_preimage, P.stop]
      exact Scales.emb_mem_toTorus.2 (Finset.mem_compl.2 hy)⟩
  have ht₀ : t ≠ 0 := fun h ↦ by
    have h' : projT (ellT S.L S.mT) (P.γ t) ∈ S.toTorus Aᶜ := ht.2
    rw [h, P.start] at h'
    exact Finset.mem_compl.1 (Scales.emb_mem_toTorus.1 h') hx
  -- up to the time `t` the path is in the cells of `A`
  have hA : projT (ellT S.L S.mT) (P.γ t) ∈ S.toTorus A := by
    have hsub : Ico 0 t ⊆ (fun t ↦ projT (ellT S.L S.mT) (P.γ t)) ⁻¹' S.toTorus A :=
      fun u hu ↦ by
      have h : projT (ellT S.L S.mT) (P.γ u) ∉ S.toTorus Aᶜ := fun h ↦
        absurd (hmin ⟨⟨hu.1, hu.2.le.trans ht.1.2⟩, h⟩) (not_le.2 hu.2)
      have h' := Scales.compl_toTorus_subset _ h
      rwa [compl_compl] at h'
    have h := closure_minimal hsub ((hcl A).preimage hgc)
    rw [closure_Ico ht₀.symm] at h
    exact h ⟨ht.1.1, le_rfl⟩
  obtain ⟨u, hu, hut⟩ := Scales.mem_toTorus.1 hA
  obtain ⟨v, hv, hvt⟩ := Scales.mem_toTorus.1 ht.2
  refine ⟨t, ht.1, u, hu, v, Finset.mem_compl.1 hv, Scales.dinf_le_of_dist_le hvt ?_, hvt⟩
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hut
  rw [dist_comm, dist_eq_norm, Nat.cast_one, one_mul]
  linarith

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The weighted distance across the layers** (Core, `lem:distance`(ii), and the proof of
`lem:old-region-configuration`): let the domains of the sequence above `n` be empty, and let `A` be
a set of sites such that every site outside `A` next to it lies in `Ω_n`.  Then for a site `x ∈ A`
outside `Ω_{j+1}` and a site `y ∉ A`,
`|x - y|_∞ / L^n + (1 - L⁻¹) RM (n - j - 1) ≤ d(x, y)`. -/
theorem dinf_div_pow_add_le_siteDist {A : Finset (Site S.size)} {j n : ℕ} (hnk : n ≤ S.k)
    (hn : D.Ω (n + 1) = ∅) (hA : ∀ u ∈ A, ∀ v ∉ A, Blocks.dinf u v ≤ 1 → v ∈ D.Ω n)
    {x y : Site S.size} (hx : x ∈ A) (hy : y ∉ A) (hxj : x ∉ D.Ω (j + 1)) :
    (Blocks.dinf x y : ℝ) / (S.L : ℝ) ^ n +
        (1 - (S.L : ℝ)⁻¹) * (((R * S.L ^ e : ℕ) : ℝ) * ((n - j - 1 : ℕ) : ℝ)) ≤
      D.siteDist x y := by
  obtain h₀ | h₀ := Nat.eq_zero_or_pos (n - j - 1)
  · rw [h₀, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    exact D.dinf_div_pow_le_siteDist hn x y
  have hjn : j < n := by omega
  have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans hL
  have he₀ : 0 < eta S.L S.k := eta_pos S.L_pos
  have hsp : ∀ i, sp S.L S.k i = (S.L : ℝ) ^ i * eta S.L S.k := fun _ ↦ rfl
  set T := D.toSeqDom.toContSeq
  have hTa : ∀ i, T.D.a i = sp S.L S.k i := fun i ↦ D.toSeqDom.D_a i
  have hTΩ : ∀ i, T.D.Ω i = S.toTorus (D.Ω i) := fun i ↦ D.toSeqDom.D_Ω i
  have hpath : ∀ P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y),
      ENNReal.ofReal ((T.D.a n)⁻¹ * dist1 (S.emb x) (S.emb y) +
        (1 - (S.L : ℝ)⁻¹) * (T.RM * 1 * ((n : ℝ) - j - 1))) ≤ wlen T.D P.γ 0 P.T := fun P ↦ by
    obtain ⟨t, ht, u, hu, v, hv, huv, hvt⟩ := Scales.exists_mem_Δ_of_path hx hy P
    refine wlen_ge_dist1_add_layers T.D (R := T.RM) (M := 1)
      (by rw [mul_one]; exact Nat.cast_nonneg _) T.sep
      (sub_nonneg.2 (inv_le_one_of_one_le₀ hL.le)) hjn hnk ?_ (fun i hi ↦ ?_) ?_ P ht ?_
    · rw [hTΩ, hn]
      exact Scales.toTorus_empty
    · rw [hTa, hTa, hsp, hsp, sub_sub_cancel, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ he₀.le
      rw [le_inv_mul_iff₀ hL₀, ← pow_succ']
      exact pow_le_pow_right₀ hL.le hi
    · rw [hTΩ]
      exact mt Scales.emb_mem_toTorus.1 hxj
    · rw [hTΩ]
      exact Scales.mem_toTorus.2 ⟨v, hA u hu v hv huv, hvt⟩
  have hdist : (T.D.a n)⁻¹ * dist1 (S.emb x) (S.emb y) +
      (1 - (S.L : ℝ)⁻¹) * (T.RM * 1 * ((n : ℝ) - j - 1)) ≤ D.siteDist x y := by
    have hd : D.siteDist x y = (wdist T.D (S.emb x) (S.emb y)).toReal := by
      rw [siteDist, SeqDom.dF, ef_cast_eq_emb, ef_cast_eq_emb]
    rw [hd]
    exact (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 (le_iInf hpath)
  refine le_trans (add_le_add ?_ ?_) hdist
  · have h : Blocks.dinf x y * eta S.L S.k ≤ dist1 (S.emb x) (S.emb y) :=
      (Scales.norm_emb_sub x y).symm.le.trans (D.toSeqDom.norm_le_dist1 _ _)
    calc (Blocks.dinf x y : ℝ) / (S.L : ℝ) ^ n
        = (T.D.a n)⁻¹ * (Blocks.dinf x y * eta S.L S.k) := by
          rw [hTa, hsp]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h (inv_nonneg.2 (T.D.a_pos' n).le)
  · refine le_of_eq ?_
    rw [mul_one, show n - j - 1 = n - (j + 1) by omega, Nat.cast_sub (by omega), Nat.cast_succ]
    change _ * (((R * S.L ^ e : ℕ) : ℝ) * _) = _ * (((R * S.L ^ e : ℕ) : ℝ) * _)
    ring

end DomainSeq

end WilsonLoop

end CoreLean

end
