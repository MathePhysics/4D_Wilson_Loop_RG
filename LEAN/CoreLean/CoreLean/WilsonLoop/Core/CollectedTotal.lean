module

public import CoreLean.WilsonLoop.Core.CollectedSum

@[expose] public section

/-!
# The sum of a collected family

Core (`BALABAN_CORE.tex`), proof of `lem:collected-terms`(iii): the sum of the family collected from `𝐑^{(j)}` over its domains and points is the sum of
`𝐑^{(j)}` over the domains, since each `X` contributes `N_{X^{(D)}}` times with the weight `1/N_{X^{(D)}}` (`RTermFamily.sum_collectedInto`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}

variable {j : ℕ} {hj : j ≤ C.k}

omit [NeZero N] in
/-- **The sum of the collected family over its domains and points is the sum of the `𝐑`-terms** (Core, proof of `lem:collected-terms`(iii)). -/
theorem RTermFamily.sum_collectedInto (R : RTermFamily N (C.pi j hj)) {m D : ℕ} (hw : R.width = 0 ∨ R.width ≤ 3 ∧ 2 ≤ D) (h : j + D = m)
    (hm : m ≤ C.k) (a : ℂ) (hG : G.LieInput) (U : Config N C.size) :
    ∑ z, (R.collectedInto h hm).sumIn a hG univ U z = ∑ X ∈ domains (C.pi j hj).num, R X (PairOn.ofCurrent a hG (R.sites X) U) := by
  subst h
  set T : Finset (C.pi (j + D) hm).Idx → ℂ := fun Xh =>
    ∑ X ∈ C.collectedFrom j D hm Xh, R.valueOn X (PairOn.ofCurrent a hG ((C.pi (j + D) hm).unionSites Xh) U) with hT
  have h1 : ∑ z, (R.collectedInto rfl hm).sumIn a hG univ U z = ∑ Xh ∈ domains (C.pi (j + D) hm).num, T Xh := by
    have h2 : ∀ z, (R.collectedInto rfl hm).sumIn a hG univ U z = ∑ Xh ∈ domains (C.pi (j + D) hm).num,
        if z ∈ (C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh) then
          (((C.cells (j + D) hm).pointsIn ((C.pi (j + D) hm).unionSites Xh)).card : ℂ)⁻¹ * T Xh else 0 := fun z => by
      rw [← sum_filter]
      exact sum_congr (filter_congr fun X _ => and_iff_left (subset_univ _)) fun _ _ => rfl
    rw [sum_congr rfl fun z _ => h2 z, sum_comm]
    refine sum_congr rfl fun Xh hXh => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀, one_mul]
    obtain ⟨c, hc⟩ := (mem_domains.1 hXh).nonempty
    refine Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 ?_)
    rw [CubeGrid.card_pointsIn_unionSites (C.cells_side_dvd_pi hm)]
    exact Nat.mul_pos (card_pos.2 ⟨c, hc⟩) (pow_pos (Nat.div_pos (Nat.le_of_dvd (C.pi (j + D) hm).side_pos (C.cells_side_dvd_pi hm))
      (C.cells (j + D) hm).side_pos) 4)
  rw [h1]
  have h3 : ∀ Xh ∈ domains (C.pi (j + D) hm).num, T Xh =
      ∑ X ∈ (domains (C.pi j hj).num).filter fun X => C.contractIter j D hm X = Xh, R X (PairOn.ofCurrent a hG (R.sites X) U) := fun Xh _ => by
    refine sum_congr (by ext X; rw [CubeSystem.mem_collectedFrom, mem_filter, mem_domains]) fun X hX => ?_
    have hs : R.sites X ⊆ (C.pi (j + D) hm).unionSites Xh :=
      (C.unionSites_enlargeIter_subset_contractIter hw hm X).trans_eq (by rw [(mem_filter.1 hX).2])
    rw [R.valueOn_eq hs, PairOn.restrict_ofCurrent]
  rw [sum_congr rfl h3]
  exact sum_fiberwise_of_maps_to (fun X hX => mem_domains.2 (CubeSystem.IsConn.contractIter hm (mem_domains.1 hX))) _

end CoreLean.WilsonLoop
