module

public import CoreLean.WilsonLoop.Core.BoundarySumNear
public import CoreLean.WilsonLoop.Core.BoxShellCount
public import CoreLean.WilsonLoop.Core.RelicReach
public import CoreLean.WilsonLoop.Core.SeparatedLabels

/-!
# Boundary and relic terms by shallowest layer

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (6), `eq:countable` and `lem:relic-reach`(ii).
Use disjointness before summing over the relic scales. Charging each region
for the volume of one of its cubes leaves only one power of its radius.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label CoreTerm

namespace LumpedOscillation

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- The volume of the region around `W_h` in the unit of the scale `h`. -/
theorem volume_old_region_le (hX : ℓ.IsSmallOld P X) :
    #(ℓ.oldNbhd X (P.oldOrder n) 10) ≤
      (100 * (C.L * C.R (P.oldOrder n + 1))) ^ 4 * (C.M * C.L ^ P.oldOrder n) ^ 4 := by
  have h := hX.inCube_inter (P.oldOrder n + 1) (Nat.le_succ _) hX.oldOrder_lt
  rw [hX.Z_inter _ le_rfl hX.oldOrder_lt] at h
  exact h.card_le.trans_eq (by rw [pow_succ]; ring)

/-- The number of cubes of the layer `l` in the region used for comparison. -/
theorem card_old_blocks_le (hX : ℓ.IsSmallOld P X) {l : ℕ} (hl : l ≤ P.oldOrder n) :
    #((C.pi l (hl.trans (hX.oldOrder_lt.le.trans ℓ.ord_le))).inner
      (ℓ.oldNbhd X (P.oldOrder n) 3)) ≤
      (100 * (C.L * C.R (P.oldOrder n + 1))) ^ 4 * C.L ^ (4 * (P.oldOrder n - l)) := by
  let g := C.pi l (hl.trans (hX.oldOrder_lt.le.trans ℓ.ord_le))
  have ht := (card_le_card ((g.unionSites_inner_subset (ℓ.oldNbhd X (P.oldOrder n) 3)).trans
    (oldNbhd_mono (by decide : 3 ≤ 10)))).trans (volume_old_region_le hX)
  rw [card_unionSites] at ht
  apply Nat.le_of_mul_le_mul_right _ (pow_pos g.side_pos 4)
  refine ht.trans_eq ?_
  rw [mul_assoc, show g.side = _ from C.pi_side _, mul_comm 4, pow_mul, ← mul_pow (C.L ^ (P.oldOrder n - l)),
    mul_left_comm (C.L ^ _), ← pow_add, Nat.sub_add_cancel hl]

/-- One relic of scale `m` pays for `R_m⁴` through its volume. The comparison
of radii costs the remaining factor `L^(h-m)` in the fifth power. -/
theorem relicCount_mul_le {s : StepNumbers} {D : ThresholdData}
    (hs : s.IsAdmissible D C) (hγ : 1 ≤ logInv D.γ) {h m l : ℕ}
    (hh : h + 1 ≤ C.k) (hm : m ≤ h) (hl : l ≤ m + 1) {Z : Finset (Site C.size)}
    (hZ : C.IsRelicBox m Z) :
    relicCount C s.ĝ m * ((C.M : ℝ) * C.L ^ h) ^ 4 ≤
      2 * PolymerGrid.D7 * 104 ^ 4 * (C.L * C.R (h + 1) : ℝ) *
        (C.L : ℝ) ^ (5 * (h - l + 1)) * #Z := by
  have hvol : (C.M * C.R m * C.L ^ m) ^ 4 ≤ #Z := by
    obtain ⟨y,hy⟩ := hZ.nonempty
    obtain ⟨hk,c,v,_,he⟩ := hZ
    have hu : (C.r m hk).IsUnion Z := he ▸ isUnion_unionSites _
    have hv := card_le_card (hu y hy)
    rwa [card_sites, C.r_side] at hv
  have hm' := hm.trans (Nat.le_of_succ_le hh)
  have hx := hγ.trans (hs.logInv_ge hm')
  have hlog : Real.log ((s.ĝ m ^ 2)⁻¹) ^ 2 ≤ (C.R m : ℝ) := by
    rw [← inv_pow, ← logInv, ← Real.rpow_two]
    refine (Real.rpow_le_rpow_of_exponent_le hx D.two_le_r).trans ?_
    rw [CubeSystem.R, Nat.cast_pow]
    exact (hs.R_least m hm').1
  have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
  have hr : (C.R m : ℝ) ≤ (C.L * C.R (h + 1) : ℝ) * (C.L : ℝ) ^ (h - m) :=
    by exact_mod_cast C.R_le_pow_mul hm hh
  have hv : ((C.M : ℝ) * C.R m * C.L ^ m) ^ 4 ≤ #Z := by exact_mod_cast hvol
  have h₇ := PolymerGrid.D7_pos
  have he : (C.L : ℝ) ^ h = C.L ^ (h - m) * (C.L : ℝ) ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  unfold relicCount
  calc
    _ ≤ 2 * PolymerGrid.D7 * (104 * C.R m : ℝ) ^ 4 *
        ((C.L * C.R (h + 1) : ℝ) * (C.L : ℝ) ^ (h - m)) *
        ((C.M : ℝ) * C.L ^ h) ^ 4 := by
      have h' := hlog.trans hr
      gcongr
    _ = 2 * PolymerGrid.D7 * 104 ^ 4 * (C.L * C.R (h + 1) : ℝ) *
        (C.L : ℝ) ^ (5 * (h - m)) * ((C.M : ℝ) * C.R m * C.L ^ m) ^ 4 := by
      rw [he, mul_comm 5, pow_mul]
      ring
    _ ≤ _ := by gcongr; omega

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {t : CoreTerm C G n} {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C}

/-- Sum of the relic numbers for the terms of one layer in the treated
component. This estimate uses all relic scales simultaneously. -/
theorem sum_relic_layer_le {s : StepNumbers} {D : ThresholdData} (hs : s.IsAdmissible D C)
    (hγ : 1 ≤ logInv D.γ) (hL : 4 ≤ C.L) (hR : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1)
    (ht : t.IsDensityTerm c Dc Sp) (hconf : t.label.ConfinedRelics) (hiso : t.label.IsolatedRelics)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X)
    (l : ℕ) (I : Finset t.label.relics)
    (hI : ∀ q ∈ I, q.1.2 ⊆ (C.pi n t.label.ord_le).unionSites X ∧
      t.label.layerIndex ((t.relicTerm q.1 q.2).term.support {(t.relicTerm q.1 q.2).cube}) q.1.1 = l) :
    let h := P.oldOrder n
    let R := (C.L * C.R (h + 1) : ℝ)
    ∑ q ∈ I, relicCount C s.ĝ q.1.1 ≤
      2 * PolymerGrid.D7 * 104 ^ 4 * R * (C.L : ℝ) ^ (5 * (h - l + 1)) * (100 * R) ^ 4 := by
  intro h R
  have hm (q : t.label.relics) (hq : q ∈ I) : q.1.1 ≤ h :=
    hX.relic_scale_le_oldOrder hiso q.2 (hI q hq).1
  have hl (q : t.label.relics) (hq : q ∈ I) : l ≤ q.1.1 + 1 := by
    obtain ⟨ρ',hb,_⟩ := ht.relic q.1 q.2
    rw [← (hI q hq).2]
    refine max_le (Finset.sup_le fun i hi ↦ ?_) (Nat.le_succ _)
    obtain ⟨hi,hm⟩ := mem_filter.1 hi
    by_contra! hlt
    rw [hb.support_eq _ (Set.mem_singleton _)] at hm
    exact hm (Label.disjoint_boundarySupport_relic hconf hL q.2 _ (hR q.1.1)
      (mem_inner.1 (ht.relic_cube q.1 q.2).1)
      (by rcases hb.width_eq with h|h <;> rw [h]; decide) hb.range_le hlt
      (Nat.lt_succ_iff.1 (mem_range.1 hi)))
  have hu : (I.biUnion fun q ↦ q.1.2) ⊆ t.label.oldNbhd X h 10 := by
    rw [← hX.Z_inter _ le_rfl hX.oldOrder_lt]
    intro x hx
    obtain ⟨q,hq,hx⟩ := mem_biUnion.1 hx
    exact mem_inter.2 ⟨t.label.Z_mono ((hm q hq).trans (Nat.le_succ h))
      (t.label.relic_subset_Z q.2 hx), (hI q hq).1 hx⟩
  have hc := (card_le_card hu).trans (volume_old_region_le hX)
  rw [card_biUnion (fun q _ q' _ hne ↦ t.label.relic_disjoint _ q.2 _ q'.2
    (fun he ↦ hne (Subtype.ext he)))] at hc
  have hv : ∑ q ∈ I, (#q.1.2 : ℝ) ≤ (100 * R) ^ 4 * ((C.M : ℝ) * C.L ^ h) ^ 4 := by
    unfold R h
    exact_mod_cast hc
  have hM : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos C.eM
  have hLp := C.L_pos
  have h₇ := PolymerGrid.D7_pos
  apply le_of_mul_le_mul_right _ (show 0 < ((C.M : ℝ) * C.L ^ h) ^ 4 by positivity)
  rw [sum_mul, mul_assoc _ ((100 * R) ^ 4)]
  refine (sum_le_sum fun q hq ↦ relicCount_mul_le hs hγ (hX.oldOrder_lt.trans_le t.label.ord_le)
    (hm q hq) (hl q hq) (t.label.relic_box _ q.2)).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Boundary terms of one layer whose index domains lie in `W_h^{∼3}`.
The count uses one parent cube of each domain and includes all lower scales
at that cube, as in `eq:countable`. -/
theorem sum_boundary_layer_le (hc : t.HasCountableBoundaryTerms)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : t.label.IsSmallOld P X)
    {l : ℕ} (hl : l ≤ P.oldOrder n)
    (I : ∀ j : Fin n, Finset (Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx))
    (hI : ∀ j, ∀ Y ∈ I j, Y ∈ t.label.boundaryDomains j ∧ ¬ (t.bFamily j).VanishesAt Y ∧
      t.label.layerIndex ((t.bFamily j).support Y) (j + 1) = l ∧
      (C.pi (j + 1) (t.label.succ_le_k j)).unionSites Y ⊆ t.label.oldNbhd X (P.oldOrder n) 3)
    {B : ℝ} (hB : 0 ≤ B)
    (b : ∀ j : Fin n, Finset (C.pi (j + 1) (t.label.succ_le_k j)).Idx → ℝ)
    (hb : ∀ j, ∀ Y ∈ I j, b j Y ≤ B * Real.exp (-(kappaC + 1) *
      (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)) :
    ∑ j, ∑ Y ∈ I j, b j Y ≤ (100 * (C.L * C.R (P.oldOrder n + 1)) : ℝ) ^ 4 *
      (C.L : ℝ) ^ (4 * (P.oldOrder n - l)) * (B * (2 * PolymerGrid.D7)) := by
  have hln := hl.trans hX.oldOrder_lt.le
  have hlk := hln.trans t.label.ord_le
  let E := (C.pi l hlk).inner (t.label.oldNbhd X (P.oldOrder n) 3)
  have hu : (C.pi l hlk).IsUnion (t.label.oldNbhd X (P.oldOrder n) 3) :=
    (isUnion_oldNbhd hX.oldOrder_lt 3).of_dvd ((C.pi_side_dvd_pi_of_le
      (hl.trans (Nat.le_succ _)) (hX.oldOrder_lt.trans_le t.label.ord_le)).trans
        (C.pi_side_dvd_r _))
  let e := fun (j : Fin n) Y ↦ Real.exp (-(kappaC + 1) *
    (C.pi (j + 1) (t.label.succ_le_k j)).linSize Y)
  have hcov : ∀ j, ∀ Y ∈ I j, ∃ Δ ∈ E, (j : ℕ) + 1 ≤ l ∧ t.CountsBoundary l hlk Δ j Y := by
    intro j Y hY
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hI j Y hY
    obtain ⟨y,hy⟩ := (Cubes.mem_domains.1 (mem_filter.1 h₁).1).nonempty
    have hj : j.val + 1 ≤ l := h₃ ▸ le_max_right _ _
    let g := C.pi (j + 1) (t.label.succ_le_k j)
    let x := g.centre y
    have hxy : g.cubeOf x ∈ Y := by unfold x; rwa [cubeOf_centre]
    exact ⟨_,mem_inner.2 (hu x (h₄ (mem_unionSites.2 hxy))),hj,h₁,h₂,h₃,
      mem_cover.2 ⟨_,hxy,parent_cubeOf (C.pi_side_dvd_pi_of_le hj hlk) x⟩⟩
  have h₇ := PolymerGrid.D7_pos
  calc
    _ ≤ ∑ j, ∑ Y ∈ I j, ∑ Δ ∈ E, if j.val + 1 ≤ l ∧ t.CountsBoundary l hlk Δ j Y
        then B * e j Y else 0 := by
      refine sum_le_sum fun j _ ↦ sum_le_sum fun Y hY ↦ ?_
      obtain ⟨Δ,hΔ,hd⟩ := hcov j Y hY
      refine (hb j Y hY).trans (le_trans (le_of_eq ?_) (single_le_sum (fun δ _ ↦ ?_) hΔ))
      · rw [ite_eq_left hd]
      · split_ifs
        · exact mul_nonneg hB (Real.exp_nonneg _)
        · exact le_rfl
    _ ≤ ∑ _Δ ∈ E, B * (2 * PolymerGrid.D7) := by
      rw [sum_congr rfl fun j _ ↦ sum_comm, sum_comm]
      refine sum_le_sum fun Δ _ ↦ le_trans ?_ (mul_le_mul_of_nonneg_left (hc l hln Δ) hB)
      rw [CoreTerm.boundaryCount, mul_sum]
      refine sum_le_sum fun j _ ↦ ?_
      rw [← sum_filter, mul_sum]
      refine sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ ?_) (fun _ _ _ ↦ mul_nonneg hB (Real.exp_nonneg _))
      obtain ⟨_,hjl,hy⟩ := mem_filter.1 hY
      exact mem_filter.2 ⟨(mem_filter.1 hy.1).1,hjl,.inl hy⟩
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by unfold E; exact_mod_cast card_old_blocks_le hX hl)
        (by positivity)

end LumpedOscillation

end CoreLean.WilsonLoop

end
