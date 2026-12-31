module

public import CoreLean.WilsonLoop.Core.LumpedFamilyGeometry
public import CoreLean.WilsonLoop.Core.LumpedOscillationPair
public import CoreLean.WilsonLoop.Core.LumpedOscillationSum
public import CoreLean.WilsonLoop.Core.LastTestsConditions

/-!
# Large domains attached to the old region

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`(6). A lower domain
pays for its depth by its linear size. Above the old order there are at
most as many scales as steps of the operation. We use the volume bound
with side `500` of `IsSmallOld.card_componentNbhd_le`, absorbing the fixed
factor in the constant of `forSmall_far_change`.
-/

@[expose] public section

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Label CoreTerm Cubes CubeGrid

namespace LumpedOscillation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The count of possible cubes of scale `j` in the body. -/
theorem card_body_inner (hX : ℓ.IsSmallOld P X) {j : ℕ} (hj : j ≤ n) :
    (#((C.pi j (hj.trans ℓ.ord_le)).inner (ℓ.bodyDomain X 0)) : ℝ) ≤
      5 ^ 4 * (104 * C.R n : ℝ) ^ 4 * (C.L : ℝ) ^ (4 * (n - j)) := by
  let g := C.pi j (hj.trans ℓ.ord_le)
  have hc := (card_le_card ((g.unionSites_inner_subset (ℓ.bodyDomain X 0)).trans
    bodyDomain_zero.subset)).trans (hX.card_componentNbhd_le 2)
  rw [card_unionSites] at hc
  suffices #(g.inner (ℓ.bodyDomain X 0)) ≤ 5 ^ 4 * (104 * C.R n) ^ 4 * C.L ^ (4 * (n - j)) by
    exact_mod_cast this
  apply Nat.le_of_mul_le_mul_right _ (pow_pos g.side_pos 4)
  refine hc.trans ?_
  rw [show g.side = _ from C.pi_side _, mul_comm 4, pow_mul, mul_assoc _ ((C.L ^ (n - j)) ^ 4),
    ← mul_pow (C.L ^ (n - j)), mul_left_comm (C.L ^ _), ← pow_add, Nat.sub_add_cancel hj,
    ← mul_pow, ← mul_pow]
  apply Nat.pow_le_pow_left
  rw [show 5 * (104 * C.R n) * (C.M * C.L ^ n) = 520 * (C.M * C.R n * C.L ^ n) by ring]
  exact Nat.mul_le_mul_right _ (by decide)

/-- The cutoff for the two ranges of scales. -/
def bodyFarSize (C : CubeSystem) (n h j : ℕ) : ℝ :=
  if j ≤ h then C.R h / 2 * (C.L : ℝ) ^ (h - j) else 4 * (C.R n : ℝ)

/-- The two sums over the orders in part (6). -/
theorem sum_far_scales (C : CubeSystem) (n d : ℕ) :
    let h := n - d
    ∑ j : Fin n, (C.L : ℝ) ^ (4 * (n - (j.val + 1))) *
      Real.exp (-bodyFarSize C n h (j + 1)) ≤
    (∑ j ∈ range (h + 1), (C.L : ℝ) ^ (4 * (n - j)) *
      Real.exp (-(C.R h / 2 * (C.L : ℝ) ^ (h - j)))) +
      d * (C.L : ℝ) ^ (4 * d) * Real.exp (-(4 * (C.R n : ℝ))) := by
  intro h
  let f := fun j ↦ (C.L : ℝ) ^ (4 * (n - j)) * Real.exp (-bodyFarSize C n h j)
  have hh : h ≤ n := Nat.sub_le _ _
  have he : ∑ j : Fin n, f (j.val + 1) ≤ ∑ j ∈ range (n + 1), f j := by
    rw [sum_range_succ', Fin.sum_univ_eq_sum_range (fun j ↦ f (j + 1))]
    exact le_add_of_nonneg_right (by unfold f; positivity)
  refine he.trans ?_
  rw [show n + 1 = h + 1 + (n - h) by omega, sum_range_add]
  refine add_le_add (sum_le_sum fun j hj ↦ ?_) ?_
  · simp only [f,bodyFarSize,ite_eq_left (Nat.le_of_lt_succ (mem_range.1 hj)),le_refl]
  have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  calc
    _ ≤ ∑ _j ∈ range (n - h), (C.L : ℝ) ^ (4 * d) * Real.exp (-(4 * (C.R n : ℝ))) := by
      refine sum_le_sum fun j _ ↦ ?_
      simp only [f, bodyFarSize, ite_eq_right (show ¬ h + 1 + j ≤ h by omega)]
      gcongr
      unfold h
      omega
    _ ≤ _ := by
      rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
      gcongr
      unfold h
      omega

/-- Sum the changes of the readings over the large domains of the body.
The bound on each reading is the exponential bound of its class. -/
theorem forSmall_far_body (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams}
      {X : Finset (C.pi n ℓ.ord_le).Idx}, ℓ.IsSmallOld P X →
      ∀ N₀, s.IsDepth D C n N₀ P.depth → ∀ κ : ℝ, kappaC + 1 ≤ κ →
      ∀ (S : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx))
        (v : ∀ j : Fin n, Finset (C.pi (j + 1) (ℓ.succ_le_k j)).Idx → ℂ),
      (∀ j, ∀ Y ∈ S j, Y ∈ Cubes.domains (C.pi (j + 1) (ℓ.succ_le_k j)).num ∧
        (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites Y ⊆ ℓ.bodyDomain X 0 ∧
        bodyFarSize C n (P.oldOrder n) (j + 1) ≤ (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y ∧
        ‖v j Y‖ ≤ B * Real.exp (-κ * (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y)) →
      ‖∑ j, ∑ Y ∈ S j, v j Y‖ ≤ ε := by
  have h₇ := PolymerGrid.D7_pos
  have hK : 0 ≤ 5 ^ 4 * (B * PolymerGrid.D7) := by positivity
  refine (forSmall_far_change D hL hK hε).mono ?_
  intro s C H hCL n ℓ P X hX N₀ hd κ hκ S v hv
  have hh := H hCL n ℓ.ord_le N₀ P.depth hd
  rw [← hCL] at hh
  refine (norm_sum_le ..).trans (le_trans ?_ hh)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_far_scales C n P.depth) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  let a := bodyFarSize C n (P.oldOrder n) (j + 1)
  have h := norm_sum_domains_in_le (g := C.pi (j + 1) (ℓ.succ_le_k j))
    (Y := ℓ.bodyDomain X 0) (S := S j) (le_sub_iff_add_le.2 hκ)
    (show 0 ≤ B * Real.exp (-a) by positivity)
    (fun Y hy ↦ ⟨(hv j Y hy).1,(hv j Y hy).2.1⟩) (v j) (fun Y hy ↦ by
      refine (hv j Y hy).2.2.2.trans ?_
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hB
      apply Real.exp_le_exp.2
      have ha : a ≤ (C.pi (j + 1) (ℓ.succ_le_k j)).linSize Y := (hv j Y hy).2.2.1
      linarith only [ha])
  refine (h.trans (mul_le_mul_of_nonneg_right (card_body_inner hX j.2) (by positivity))).trans_eq ?_
  unfold a OperationParams.oldOrder
  ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The attached boundary terms in the body left after taking out the
short lower domains. Above the old order no size condition is imposed. -/
def bodyFarBoundary (t : CoreTerm C G n) (P : OperationParams)
    (X : Finset (C.pi n t.label.ord_le).Idx) (j : Fin n) :
    Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx) :=
  (t.label.boundaryDomains j).filter fun Y ↦
    t.label.readingSet j.2 Y ((t.bFamily j).support Y) ⊆ t.label.bodyDomain X 0 ∧
    ¬ Disjoint ((t.bFamily j).support Y)
      (t.label.Z (P.oldOrder n) ∩ (C.pi n t.label.ord_le).unionSites X) ∧
    (j.val + 1 ≤ P.oldOrder n → (C.R (P.oldOrder n) : ℝ) * C.L ^ (P.oldOrder n - (j + 1)) / 2 <
      (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)

/-- Part (6) for the boundary terms outside the short lower sum. Only
the two endpoint readings are required, both in the original domains. -/
theorem forSmall_far_boundary (D : ThresholdData) {L : ℕ} (hL : 16 ≤ L)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
      {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
      {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {P : OperationParams}
      {X : Finset (C.pi n t.label.ord_le).Idx}, t.IsDensityTerm c Dc Sp →
      t.label.IsSmallOld P X → t.label.IsolatedRelics → c.B₀ ≤ B → kappaC + 1 ≤ c.κ →
      ∀ N₀, s.IsDepth D C n N₀ P.depth →
      ∀ (F : ScaleForms N C.size) (p : t.Pending)
        (Q Q₀ : ∀ j : Fin n, ∀ Y : Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx,
          BdArgs N C.size (j + 1) ((t.bFamily j).support Y)),
      (∀ j, ∀ Y ∈ bodyFarBoundary t P X j, Q j Y ∈ (t.bFamily j).domain Y F p ∧
        Q₀ j Y ∈ (t.bFamily j).domain Y F p) →
      ‖∑ j, ∑ Y ∈ bodyFarBoundary t P X j,
        (t.bFamily j Y (Q j Y).1 F p (Q j Y).2.1 (Q j Y).2.2 -
          t.bFamily j Y (Q₀ j Y).1 F p (Q₀ j Y).2.1 (Q₀ j Y).2.2)‖ ≤ ε := by
  obtain ⟨γ₁,h₁,h₁',H⟩ := forSmall_far_body D (show 1 < L by omega) (mul_nonneg two_pos.le hB) hε
  obtain ⟨γ₂,h₂,_,H'⟩ := exists_gamma_of_eventually (eventually_gt_atTop (1 : ℝ))
  refine ⟨min γ₁ γ₂,lt_min h₁ h₂,(min_le_left _ _).trans_lt h₁',?_⟩
  intro γ hγ hsmall s C hs hCL N _ G _ n t c Dc Sp P X ht hX hiso hb hκ N₀ hd F p Q Q₀ hm
  refine H γ hγ (hsmall.trans (min_le_left _ _)) hs hCL hX N₀ hd _ hκ
    (bodyFarBoundary t P X) _ ?_
  intro j Y hY
  obtain ⟨hdom,hread,ha,hl⟩ := mem_filter.1 hY
  obtain ⟨_,h,_⟩ := ht.boundary j
  refine ⟨(mem_filter.1 hdom).1, (CubeSystem.unionSites_subset_scaleSet j.2 t.label.ord_le _).trans
    (subset_union_left.trans hread), ?_, ?_⟩
  · unfold bodyFarSize
    split_ifs with hj
    · rw [div_mul_eq_mul_div]
      exact (hl hj).le
    · have hR : 16 ≤ C.R (j + 1) := (show 16 ≤ C.L by omega).trans
        (hs.L_le_R (H' γ hγ (hsmall.trans (min_le_right _ _))) (t.label.succ_le_k j))
      rw [h.support_eq _ hdom] at ha
      refine le_trans ?_ (high_boundary_large hX hiso (by omega) hR hdom
        (w := (t.bFamily j).width) (by rcases h.width_eq with h|h <;> rw [h]; decide) h.range_le ha)
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (C.R_anti j.2 t.label.ord_le)) (by norm_num)
  · obtain ⟨hm₁,hm₀⟩ := hm j Y hY
    refine (norm_sub_le ..).trans ((add_le_add (h.norm_le _ hdom F p _ hm₁)
      (h.norm_le _ hdom F p _ hm₀)).trans ?_)
    rw [← two_mul, ← mul_assoc]
    gcongr

end LumpedOscillation

end CoreLean.WilsonLoop

end
