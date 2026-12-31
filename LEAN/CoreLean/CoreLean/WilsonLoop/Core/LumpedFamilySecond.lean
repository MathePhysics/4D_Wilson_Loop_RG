module

public import CoreLean.WilsonLoop.Core.LumpedFamilyRelic
public import CoreLean.WilsonLoop.Core.LumpedOscillationSecond

/-!
# Base points in the comparison layers

Core (`BALABAN_CORE.tex`), `prop:lower-scale-chain` and
`lem:lumped-oscillation`(6). For the second family and the terms
of the coupling the fourth power of the ratio of the spacings pays
for the base points at each scale. The remaining powers of the
couplings are summable.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label CubeGrid Metric

namespace LumpedOscillation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- Apply the base point sum at order `l` to the part of `W_h^{∼3}`
at that order. The hypotheses on the individual points are the
fourth power estimates in `prop:lower-scale-chain`. -/
theorem sum_second_old_layer (hX : ℓ.IsSmallOld P X)
    {s : StepNumbers} {D : ThresholdData} (hs : s.IsAdmissible D C) (hγ : D.γ ≤ 1)
    {κ₀ B : ℝ} (hκ₀ : 8 < κ₀) (hB : 0 ≤ B)
    {l : ℕ} (hl : l ≤ P.oldOrder n) (hlk : l ≤ C.k)
    (T : ∀ j : Fin l, Finset (C.cells (j + 1) (j.2.trans_le hlk)).Idx)
    (v : ∀ j : Fin l, (C.cells (j + 1) (j.2.trans_le hlk)).Idx → ℂ)
    (hT : ∀ j, T j ⊆ (C.cells (j + 1) (j.2.trans_le hlk)).pointsIn (ℓ.oldNbhd X (P.oldOrder n) 3))
    (hv : ∀ j, ∀ z ∈ T j, ‖v j z‖ ≤ B * s.ĝ (j + 1) ^ (κ₀ - 6) /
      ((C.L : ℝ) ^ (l - (j + 1))) ^ 4) :
    ‖∑ j, ∑ z ∈ T j, v j z‖ ≤
      (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 * (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) *
        C.M ^ 4 * B * scaleSum D.cg (κ₀ - 6) := by
  have hu : (C.pi l hlk).IsUnion (ℓ.oldNbhd X (P.oldOrder n) 3) :=
    (isUnion_oldNbhd hX.oldOrder_lt 3).of_dvd
      ((C.pi_side_dvd_pi_of_le (hl.trans (Nat.le_succ _))
        (hX.oldOrder_lt.trans_le ℓ.ord_le)).trans (C.pi_side_dvd_r _))
  have hcg := D.cg_pos
  have hsum : 0 ≤ scaleSum D.cg (κ₀ - 6) := tsum_nonneg fun _ ↦ by positivity
  refine (sum_second_scales_le hs hγ hκ₀ hB hlk
    ((C.pi l hlk).inner (ℓ.oldNbhd X (P.oldOrder n) 3)) T v
    (fun j ↦ by rw [hu.unionSites_inner]; exact hT j) hv).trans ?_
  gcongr
  exact_mod_cast card_old_blocks_le hX hl

/-- The change summed over all layers and scales, for the base point
readings on the discs. The change at a base point can be taken after
summing the domains of that point, as in `norm_sum_secondFamily_complex_le`.
The class bound applies to each of the two values. -/
theorem forSmall_second_layers (D : ThresholdData) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {κ₀ B ε : ℝ} (hκ₀ : 8 < κ₀) (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      let h := P.oldOrder n
      let Z := fun l : Fin (h + 1) ↦ bodyDiscRadius (logInv (s.ĝ n)) D.r C.L h l
      ∀ (T : ∀ (l : Fin (h + 1)) (j : Fin l.val),
          Finset (C.cells (j + 1) (j.2.trans_le (ℓ.fin_oldOrder_le_k P l))).Idx)
        (v : ∀ (l : Fin (h + 1)) (j : Fin l.val),
          (C.cells (j + 1) (j.2.trans_le (ℓ.fin_oldOrder_le_k P l))).Idx → ℂ → ℂ),
      (∀ l j, T l j ⊆ (C.cells (j + 1) (j.2.trans_le (ℓ.fin_oldOrder_le_k P l))).pointsIn
        (ℓ.oldNbhd X h 3)) →
      (∀ l j, ∀ z ∈ T l j, AnalyticOnNhd ℂ (v l j z) (ball 0 (Z l)) ∧
        ∀ u ∈ ball (0 : ℂ) (Z l), ‖v l j z u‖ ≤ B * s.ĝ (j + 1) ^ (κ₀ - 6) /
          ((C.L : ℝ) ^ (l.val - (j + 1))) ^ 4) →
      let V := fun l u ↦ ∑ j, ∑ z ∈ T l j, v l j z u
      ‖(∑ l, V l 1) - ∑ l, V l 0‖ ≤ ε := by
  have hcg := D.cg_pos
  have hsc : 0 ≤ scaleSum D.cg (κ₀ - 6) := tsum_nonneg fun _ ↦ by positivity
  let K := 2 * 100 ^ 4 * (M : ℝ) ^ 4 * B * scaleSum D.cg (κ₀ - 6)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_old_layers D hL hK hε
  obtain ⟨γ₂,h₂,_,H'⟩ := exists_gamma_of_eventually (Filter.eventually_gt_atTop (1 : ℝ))
  refine ⟨min γ₁ γ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL hm n ℓ P X hX N₀ hd h Z T v hT hv V
  have hlog := H' γ hγ (hsmall.trans (min_le_right _ _))
  have hγ' := ((hsmall.trans (min_le_left _ _)).trans h₁'.le)
  let W := fun l : Fin (h + 1) ↦ (100 * (C.L * C.R (h + 1)) : ℝ) ^ 4 *
    (C.L : ℝ) ^ (4 * (h - l.val)) * C.M ^ 4 * B * scaleSum D.cg (κ₀ - 6)
  have hv' (l : Fin (h + 1)) (u : ℂ) (hu : u ∈ ball 0 (Z l)) : ‖V l u‖ ≤ W l :=
    sum_second_old_layer hX hs hγ' hκ₀ hB (Nat.le_of_lt_succ l.2)
      (ℓ.fin_oldOrder_le_k P l) (T l) (fun j z ↦ v l j z u)
      (hT l) fun j z hz ↦ (hv l j z hz).2 u hu
  have hsum := H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL n ℓ.ord_le N₀ P.depth hd
    univ Fin.val V (fun l ↦ 2 * W l)
  rw [← hCL] at hsum
  refine hsum (fun l _ ↦ Nat.le_of_lt_succ l.2) ?_ ?_ ?_
  · intro l hl
    have he : (univ.filter fun i : Fin (h + 1) ↦ i.val = l) =
        {⟨l,Nat.lt_succ_of_le hl⟩} := by ext i; simp [Fin.ext_iff]
    have hL₁ : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    have hprod : (1 : ℝ) ≤ C.L * (C.R (h + 1) : ℝ) :=
      one_le_mul_of_one_le_of_one_le hL₁ (Nat.one_le_cast.2 (pow_pos C.L_pos _))
    rw [he,sum_singleton]
    calc
      _ = K * (C.L * C.R (h + 1) : ℝ) ^ 4 * (C.L : ℝ) ^ (4 * (h - l)) := by
        unfold W K
        rw [hm]
        ring
      _ ≤ _ := by
        change _ ≤ K * (C.L * C.R (h + 1) : ℝ) ^ 5 * (C.L : ℝ) ^ (5 * (h - l + 1))
        gcongr <;> omega
  · intro l _
    exact Finset.analyticOnNhd_fun_sum _ fun j _ ↦ Finset.analyticOnNhd_fun_sum _
      fun z hz ↦ (hv l j z hz).1
  · intro l _ u hu
    have hx : 0 < logInv (s.ĝ n) := one_pos.trans (hlog.trans_le (hs.logInv_ge ℓ.ord_le))
    have hL' := C.L_pos
    have h0 : (0 : ℂ) ∈ ball 0 (Z l) := mem_ball_self (by unfold Z bodyDiscRadius; positivity)
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add (hv' l u hu) (hv' l 0 h0))

end LumpedOscillation

end CoreLean.WilsonLoop

end
