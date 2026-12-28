/-
`lem:contracted-geometry`(iii) of BALABAN_CORE.tex for `D = ∅` and `l = 1`, the first inequality.

* `one_adm`: for an admissible family `G` of a union `Z` of fine cubes, `La d'(Z') ≤ (1 + 324/L)|G| + 162a`: a coarse cube
  `Q ⊂ Z'` is joined to a point `x_Q ∈ G` by one segment, in a fine cube of `Z` which touches a fine cube of `Q`. The points `x_Q`
  are counted as in `three_adm`.
* `contracted_iii_one`: `L d'(Z') ≤ (1 + 324/L) d(Z) + 162`.
-/
module

public import CoreLean.ContractedThree

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean
namespace Contracted
namespace Grid

variable {g : Grid} {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

/-- **The construction of (iii) for `D = ∅`, `l = 1`.** -/
theorem one_adm (hh : 1 ≤ h) {Z : Finset g.Idx} {S : Finset Seg} (hS : g.Adm Z ∅ S) (hZ : Z.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * g.a * (coarse g h n' hn).d (prime hn Z) ∅ ≤
      (1 + 324 / ((2 * h + 1 : ℕ) : ℝ)) * g.cost ∅ S + 162 * g.a := by
  classical
  have ha := g.ha
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hL3 : 3 ≤ L := by rw [hLdef]; push_cast; linarith only [hh']
  have hL0 : 0 < L := by linarith only [hL3]
  have : NeZero n' := (coarse g h n' hn).hn
  rw [← hLdef]
  -- the segments
  have hdata : ∀ Q : (coarse g h n' hn).Idx, ∃ (σ : Seg) (x : g.T), Q ∈ prime hn Z →
      x ∈ ⋃ σ ∈ S, segSet g.s g.N σ ∧ x ∈ segSet g.s g.N σ ∧ (segSet g.s g.N σ ∩ (coarse g h n' hn).cube Q).Nonempty ∧
      segSet g.s g.N σ ⊆ g.cubes Z ∧ eu σ.2 ≤ 2 * g.a ∧ dist x ((coarse g h n' hn).centre Q) ≤ L * g.a / 2 + g.a := fun Q => by
    by_cases hQ : Q ∈ prime hn Z
    · obtain ⟨q₀, hq₀, hK⟩ := Finset.mem_image.1 hQ
      obtain ⟨-, q₁, hq₁, ht₁⟩ := Finset.mem_filter.1 hq₀
      obtain ⟨σ, hσ, x, hx1, hx2⟩ := hS.2.1 _ hq₁
      obtain ⟨p₀, hp₀, hp₀'⟩ := touch_inter ht₁
      obtain ⟨σ₁, a1, a2, a3, a4⟩ := exists_seg_cube hx2 hp₀
      have hp₀Q : p₀ ∈ (coarse g h n' hn).cube Q := hK ▸ cube_subset_coarse q₀ hp₀'
      refine ⟨σ₁, x, fun _ => ⟨mem_iUnion₂.2 ⟨σ, hσ, hx1⟩, a2, ⟨p₀, a3, hp₀Q⟩, a1.trans (cube_subset_cubes hq₁), a4, ?_⟩⟩
      have e1 := dist_le_of_mem_cube hx2 hp₀
      have e4 : dist p₀ ((coarse g h n' hn).centre Q) ≤ L * g.a / 2 := by
        rw [hLdef]; exact Metric.mem_closedBall.1 hp₀Q
      have e6 := dist_triangle x p₀ ((coarse g h n' hn).centre Q)
      linarith only [e1, e4, e6]
    · exact ⟨pt 0, g.centre 0, fun h' => absurd h' hQ⟩
  choose s₁ xF hF using hdata
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset (coarse g h n' hn).Idx, Z' = prime hn Z := ⟨_, rfl⟩
  rw [← hZ'] at hF ⊢
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Seg, S' = S ∪ Z'.image s₁ := ⟨_, rfl⟩
  have hG : IsPreconnected (⋃ σ ∈ S, segSet g.s g.N σ) := by
    have := hS.2.2; rwa [cubes_empty, union_empty] at this
  have hAdm : (coarse g h n' hn).Adm Z' ∅ S' := by
    refine ⟨fun σ hσ => ?_, fun Q hQ => ?_, ?_⟩
    · have hsub : g.cubes Z ⊆ (coarse g h n' hn).cubes Z' := by
        rw [hZ']; exact cubes_subset_prime _
      rw [hS'] at hσ
      rcases Finset.mem_union.1 hσ with hσ | hσ
      · exact (hS.1 σ hσ).trans hsub
      · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ
        exact (hF Q hQ).2.2.2.1.trans hsub
    · refine ⟨s₁ Q, ?_, (hF Q hQ).2.2.1⟩
      rw [hS']
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)
    · have e : (⋃ σ ∈ S', segSet g.s g.N σ) = (⋃ σ ∈ S, segSet g.s g.N σ) ∪ ⋃ Q ∈ Z', segSet g.s g.N (s₁ Q) := by
        rw [hS', Finset.set_biUnion_union, Finset.set_biUnion_finset_image]
      have hc : IsPreconnected (⋃ σ ∈ S', segSet g.s g.N σ) := by
        rw [e]
        exact isPreconnected_hub hG Z' _ (fun _ _ => isPreconnected_segSet' _) fun Q hQ => ⟨xF Q, (hF Q hQ).2.1, (hF Q hQ).1⟩
      rw [cubes_empty, union_empty]
      exact hc
  -- the count
  obtain ⟨c₀, hc₀⟩ := hZ
  obtain ⟨σ₀, hσ₀, x₀, hx₀, -⟩ := hS.2.1 c₀ hc₀
  have hball : ∀ p : g.T, (Z'.filter fun Q => dist p (xF Q) ≤ L * g.a / 2).card ≤ 81 := fun p => by
    refine (Finset.card_le_card ?_).trans ((coarse g h n' hn).card_near_le p (R := L * g.a + g.a) ?_)
    · intro Q hQ
      rw [Finset.mem_filter] at hQ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := (hF Q hQ.1).2.2.2.2.2
      have h2 := dist_triangle ((coarse g h n' hn).centre Q) (xF Q) p
      rw [dist_comm _ (xF Q), dist_comm (xF Q) p] at h2
      linarith only [h1, h2, hQ.2]
    · show L * g.a + g.a < 3 * (((2 * h + 1 : ℕ) : ℝ) * g.a) / 2
      rw [← hLdef]
      have : 3 * g.a ≤ L * g.a := mul_le_mul_of_nonneg_right hL3 ha.le
      linarith only [this, ha]
  have hcount : (Z'.card : ℝ) ≤ 81 + 162 / (L * g.a) * g.cost ∅ S := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Z') (fun Q => dist x₀ (xF Q) ≤ L * g.a / 2)
    have h1 := hball x₀
    have h2 := count_mass (g := g) (S := S) (F := {x₀}) isClosed_singleton (singleton_nonempty _)
      (by rw [union_eq_left.2 (singleton_subset_iff.2 (mem_iUnion₂.2 ⟨σ₀, hσ₀, hx₀⟩))]; exact hG)
      (Z'.filter fun Q => ¬ dist x₀ (xF Q) ≤ L * g.a / 2) xF (fun Q hQ => (hF Q (Finset.mem_filter.1 hQ).1).1)
      (r := L * g.a / 2) (by positivity)
      (fun Q hQ z hz => by rw [mem_singleton_iff.1 hz]; exact not_le.1 (Finset.mem_filter.1 hQ).2) (m := 81)
      (fun p => (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))).trans (hball p))
    have h3 : ∑ σ ∈ S, lenOut g.s g.N {x₀} σ ≤ g.cost ∅ S := Finset.sum_le_sum fun σ _ =>
      lenOut_anti (by rw [cubes_empty]; exact empty_subset _) σ
    have h4 : ((Z'.filter fun Q => ¬ dist x₀ (xF Q) ≤ L * g.a / 2).card : ℝ) ≤ 162 / (L * g.a) * g.cost ∅ S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h81 : ((81 : ℕ) : ℝ) = 81 := by norm_num
      rw [h81] at h2
      linarith only [h2, h3]
    have h5 : (Z'.card : ℝ) = ((Z'.filter fun Q => dist x₀ (xF Q) ≤ L * g.a / 2).card : ℝ) +
        ((Z'.filter fun Q => ¬ dist x₀ (xF Q) ≤ L * g.a / 2).card : ℝ) := by exact_mod_cast hsplit.symm
    have h6 : ((Z'.filter fun Q => dist x₀ (xF Q) ≤ L * g.a / 2).card : ℝ) ≤ 81 := by exact_mod_cast h1
    linarith only [h4, h5, h6]
  -- the cost
  have hl0 : ∀ σ, 0 ≤ lenOut g.s g.N (∅ : Set g.T) σ := fun σ => lenOut_nonneg _ σ
  have him : ∑ σ ∈ Z'.image s₁, lenOut g.s g.N (∅ : Set g.T) σ ≤ 2 * g.a * Z'.card := by
    refine (sum_image_le' _ _ hl0).trans ((Finset.sum_le_sum fun Q hQ => (lenOut_le_eu _ _).trans (hF Q hQ).2.2.2.2.1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcost : (coarse g h n' hn).cost ∅ S' ≤ g.cost ∅ S + 2 * g.a * Z'.card := by
    have e1 : (coarse g h n' hn).cost ∅ S' = ∑ σ ∈ S', lenOut g.s g.N (∅ : Set g.T) σ := by
      unfold cost; rw [cubes_empty]
    have e2 : g.cost ∅ S = ∑ σ ∈ S, lenOut g.s g.N (∅ : Set g.T) σ := by unfold cost; rw [cubes_empty]
    rw [e1, e2, hS']
    exact (sum_union_le' _ _ hl0).trans (add_le_add_right him _)
  have h1 := a_mul_d_le hAdm
  have h2 : (coarse g h n' hn).a = L * g.a := by rw [hLdef]
  rw [h2] at h1
  have h3 : 2 * g.a * (81 + 162 / (L * g.a) * g.cost ∅ S) = 324 / L * g.cost ∅ S + 162 * g.a := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 2 * g.a)
  rw [h3] at h4
  linarith only [h1, hcost, h4]

/-- **`lem:contracted-geometry`(iii) for `D = ∅`**: `L d'(Z') ≤ (1 + 324/L) d(Z) + 162`. -/
theorem contracted_iii_one (hh : 1 ≤ h) {Z : Finset g.Idx} (hZ : g.Conn Z) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d (prime hn Z) ∅ ≤ (1 + 324 / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + 162 := by
  have ha := g.ha
  have hne := exists_adm (g := g) hZ (Finset.empty_subset Z)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 1 + 324 / ((2 * h + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨S, hS, hcS⟩ := exists_adm_le hne (by positivity : 0 < ε / (1 + 324 / ((2 * h + 1 : ℕ) : ℝ)))
  have h1 := one_adm (hn := hn) hh hS (Conn.nonempty hZ)
  have h2 := mul_le_mul_of_nonneg_left hcS hc.le
  have h3 : (1 + 324 / ((2 * h + 1 : ℕ) : ℝ)) * (g.a * (g.d Z ∅ + ε / (1 + 324 / ((2 * h + 1 : ℕ) : ℝ)))) =
      g.a * ((1 + 324 / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + ε) := by field_simp
  rw [h3] at h2
  refine le_of_mul_le_mul_left ?_ ha
  linarith only [h1, h2]

end Grid
end Contracted
end CoreLean
