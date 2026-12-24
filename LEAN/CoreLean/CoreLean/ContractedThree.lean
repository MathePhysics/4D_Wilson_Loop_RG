/-
`lem:contracted-geometry`(iii) of BALABAN_CORE.tex for `D = ∅` and `l = 3`, and the pieces of `lem:activity-sum`.

* `three_adm`: for an admissible family `G` of a union `Z` of fine cubes, `La d'(Z'_3) ≤ (1 + 972/L)|G| + 486a`. For a
  coarse cube `Q ⊂ Z'_3` a path of three segments joins a point `x_Q ∈ G` to `Q` through the chain of touching cubes. In
  the place of the arcs of the core the points `x_Q` at a distance `> La/2` from one point of `G` are counted by
  `count_mass`, and at most `81` lie nearer; the constants are those of the core.
* `contracted_iii_three`: `L d'(Z'_3) ≤ (1 + 972/L) d(Z) + 486`.
* `point_piece`: for the cubes `E` which contain a point, `E'_3` is connected and `L d'(E'_3) ≤ 486`.
* `d_congr`: the linear size depends on the period `sN` only.
* `card_K_fiber_le`: a coarse cube contains at most `L⁴` fine cubes.
-/
module

public import CoreLean.ContractedCoarse

@[expose] public section

open Set Real MeasureTheory
open scoped ENNReal NNReal

noncomputable section

namespace CoreLean
namespace Contracted
namespace Grid

variable {g : Grid} {h n' : ℕ} {hn : g.n = (2 * h + 1) * n'}

/-- Two points of touching cubes with a chain: a point of a cube and a point of a cube which touches it. -/
lemma dist_le_of_mem_cube {c : g.Idx} {x y : g.T} (hx : x ∈ g.cube c) (hy : y ∈ g.cube c) : dist x y ≤ g.a := by
  have h1 := Metric.mem_closedBall.1 hx
  have h2 := Metric.mem_closedBall.1 hy
  have := dist_triangle_right x y (g.centre c)
  linarith

/-- **The construction of (iii) for `D = ∅`, `l = 3`.** -/
theorem three_adm (hh : 4 ≤ h) {Z : Finset g.Idx} {S : Finset Seg} (hS : g.Adm Z ∅ S) (hZ : Z.Nonempty) :
    ((2 * h + 1 : ℕ) : ℝ) * g.a * (coarse g h n' hn).d (prime hn (tilde (tilde Z))) ∅ ≤
      (1 + 972 / ((2 * h + 1 : ℕ) : ℝ)) * g.cost ∅ S + 486 * g.a := by
  classical
  have ha := g.ha
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = ((2 * h + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hh' : (4 : ℝ) ≤ h := by exact_mod_cast hh
  have hL9 : 9 ≤ L := by rw [hLdef]; push_cast; linarith
  have hL0 : 0 < L := by linarith
  have : NeZero n' := (coarse g h n' hn).hn
  obtain ⟨gc, hgc⟩ : ∃ gc : Grid, gc = coarse g h n' hn := ⟨_, rfl⟩
  rw [← hLdef]
  -- the chains
  have hdata : ∀ Q : (coarse g h n' hn).Idx, ∃ (σ₁ σ₂ σ₃ : Seg) (x : g.T), Q ∈ prime hn (tilde (tilde Z)) →
      x ∈ ⋃ σ ∈ S, segSet g.s g.N σ ∧ x ∈ segSet g.s g.N σ₁ ∧
      (segSet g.s g.N σ₁ ∩ segSet g.s g.N σ₂).Nonempty ∧ (segSet g.s g.N σ₂ ∩ segSet g.s g.N σ₃).Nonempty ∧
      (segSet g.s g.N σ₃ ∩ (coarse g h n' hn).cube Q).Nonempty ∧
      (segSet g.s g.N σ₁ ⊆ g.cubes (tilde (tilde Z)) ∧ segSet g.s g.N σ₂ ⊆ g.cubes (tilde (tilde Z)) ∧
        segSet g.s g.N σ₃ ⊆ g.cubes (tilde (tilde Z))) ∧
      (eu σ₁.2 ≤ 2 * g.a ∧ eu σ₂.2 ≤ 2 * g.a ∧ eu σ₃.2 ≤ 2 * g.a) ∧
      dist x ((coarse g h n' hn).centre Q) ≤ L * g.a / 2 + 3 * g.a := fun Q => by
    by_cases hQ : Q ∈ prime hn (tilde (tilde Z))
    · obtain ⟨q₀, hq₀, hK⟩ := Finset.mem_image.1 hQ
      obtain ⟨-, q₁, hq₁, ht₁⟩ := Finset.mem_filter.1 hq₀
      obtain ⟨-, q₂, hq₂, ht₂⟩ := Finset.mem_filter.1 hq₁
      obtain ⟨-, q₃, hq₃, ht₃⟩ := Finset.mem_filter.1 hq₂
      obtain ⟨σ, hσ, x, hx1, hx2⟩ := hS.2.1 _ hq₃
      obtain ⟨p₂, hp₂, hp₂'⟩ := touch_inter ht₃
      obtain ⟨p₁, hp₁, hp₁'⟩ := touch_inter ht₂
      obtain ⟨p₀, hp₀, hp₀'⟩ := touch_inter ht₁
      obtain ⟨σ₁, a1, a2, a3, a4⟩ := exists_seg_cube hx2 hp₂
      obtain ⟨σ₂, b1, b2, b3, b4⟩ := exists_seg_cube hp₂' hp₁
      obtain ⟨σ₃, c1, c2, c3, c4⟩ := exists_seg_cube hp₁' hp₀
      have hp₀Q : p₀ ∈ (coarse g h n' hn).cube Q := hK ▸ cube_subset_coarse q₀ hp₀'
      refine ⟨σ₁, σ₂, σ₃, x, fun _ => ⟨mem_iUnion₂.2 ⟨σ, hσ, hx1⟩, a2, ⟨p₂, a3, b2⟩, ⟨p₁, b3, c2⟩, ⟨p₀, c3, hp₀Q⟩,
        ⟨a1.trans (cube_subset_cubes (subset_tilde _ (subset_tilde _ hq₃))),
          b1.trans (cube_subset_cubes (subset_tilde _ hq₂)), c1.trans (cube_subset_cubes hq₁)⟩, ⟨a4, b4, c4⟩, ?_⟩⟩
      have e1 := dist_le_of_mem_cube hx2 hp₂
      have e2 := dist_le_of_mem_cube hp₂' hp₁
      have e3 := dist_le_of_mem_cube hp₁' hp₀
      have e4 : dist p₀ ((coarse g h n' hn).centre Q) ≤ L * g.a / 2 := by
        rw [hLdef]; exact Metric.mem_closedBall.1 hp₀Q
      have e5 := dist_triangle4 x p₂ p₁ p₀
      have e6 := dist_triangle x p₀ ((coarse g h n' hn).centre Q)
      linarith only [e1, e2, e3, e4, e5, e6]
    · exact ⟨pt 0, pt 0, pt 0, g.centre 0, fun h' => absurd h' hQ⟩
  choose s₁ s₂ s₃ xF hF using hdata
  obtain ⟨Z', hZ'⟩ : ∃ Z' : Finset (coarse g h n' hn).Idx, Z' = prime hn (tilde (tilde Z)) := ⟨_, rfl⟩
  rw [← hZ'] at hF ⊢
  obtain ⟨S', hS'⟩ : ∃ S' : Finset Seg, S' = S ∪ (Z'.image s₁ ∪ (Z'.image s₂ ∪ Z'.image s₃)) := ⟨_, rfl⟩
  have hG : IsPreconnected (⋃ σ ∈ S, segSet g.s g.N σ) := by
    have := hS.2.2; rwa [cubes_empty, union_empty] at this
  -- the paths
  obtain ⟨Pa, hPa⟩ : ∃ Pa : (coarse g h n' hn).Idx → Set g.T,
      Pa = fun Q => (segSet g.s g.N (s₁ Q) ∪ segSet g.s g.N (s₂ Q)) ∪ segSet g.s g.N (s₃ Q) := ⟨_, rfl⟩
  have hPc : ∀ Q ∈ Z', IsPreconnected (Pa Q) := fun Q hQ => by
    obtain ⟨-, -, ⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩, -⟩ := hF Q hQ
    rw [hPa]
    exact (IsPreconnected.union p hp hp' (isPreconnected_segSet' _) (isPreconnected_segSet' _)).union q
      (Or.inr hq) hq' (isPreconnected_segSet' _)
  have hAdm : (coarse g h n' hn).Adm Z' ∅ S' := by
    refine ⟨fun σ hσ => ?_, fun Q hQ => ?_, ?_⟩
    · have hsub : g.cubes (tilde (tilde Z)) ⊆ (coarse g h n' hn).cubes Z' := by
        rw [hZ']; exact cubes_subset_prime _
      rw [hS'] at hσ
      rcases Finset.mem_union.1 hσ with hσ | hσ
      · exact ((hS.1 σ hσ).trans (cubes_mono ((subset_tilde Z).trans (subset_tilde _)))).trans hsub
      · rcases Finset.mem_union.1 hσ with hσ | hσ
        · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ; exact (hF Q hQ).2.2.2.2.2.1.1.trans hsub
        · rcases Finset.mem_union.1 hσ with hσ | hσ
          · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ; exact (hF Q hQ).2.2.2.2.2.1.2.1.trans hsub
          · obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.1 hσ; exact (hF Q hQ).2.2.2.2.2.1.2.2.trans hsub
    · refine ⟨s₃ Q, ?_, (hF Q hQ).2.2.2.2.1⟩
      rw [hS']
      exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hQ)))
    · have e : (⋃ σ ∈ S', segSet g.s g.N σ) = (⋃ σ ∈ S, segSet g.s g.N σ) ∪ ⋃ Q ∈ Z', Pa Q := by
        rw [hS', hPa]
        ext z
        simp only [Finset.mem_union, Finset.mem_image, mem_iUnion, mem_union, exists_prop]
        constructor
        · rintro ⟨σ, hσ | ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩ | ⟨Q, hQ, rfl⟩, hz⟩
          · exact Or.inl ⟨σ, hσ, hz⟩
          · exact Or.inr ⟨Q, hQ, Or.inl (Or.inl hz)⟩
          · exact Or.inr ⟨Q, hQ, Or.inl (Or.inr hz)⟩
          · exact Or.inr ⟨Q, hQ, Or.inr hz⟩
        · rintro (⟨σ, hσ, hz⟩ | ⟨Q, hQ, (hz | hz) | hz⟩)
          · exact ⟨σ, Or.inl hσ, hz⟩
          · exact ⟨s₁ Q, Or.inr (Or.inl ⟨Q, hQ, rfl⟩), hz⟩
          · exact ⟨s₂ Q, Or.inr (Or.inr (Or.inl ⟨Q, hQ, rfl⟩)), hz⟩
          · exact ⟨s₃ Q, Or.inr (Or.inr (Or.inr ⟨Q, hQ, rfl⟩)), hz⟩
      have hc : IsPreconnected (⋃ σ ∈ S', segSet g.s g.N σ) := by
        rw [e]
        exact isPreconnected_hub hG Z' Pa hPc fun Q hQ =>
          ⟨xF Q, by rw [hPa]; exact Or.inl (Or.inl (hF Q hQ).2.1), (hF Q hQ).1⟩
      rw [cubes_empty, union_empty]
      exact hc
  -- the count
  obtain ⟨c₀, hc₀⟩ := hZ
  obtain ⟨σ₀, hσ₀, x₀, hx₀, -⟩ := hS.2.1 c₀ hc₀
  have hball : ∀ p : g.T, (Z'.filter fun Q => dist p (xF Q) ≤ L * g.a / 2).card ≤ 81 := fun p => by
    refine (Finset.card_le_card ?_).trans ((coarse g h n' hn).card_near_le p (R := L * g.a + 3 * g.a) ?_)
    · intro Q hQ
      rw [Finset.mem_filter] at hQ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 := (hF Q hQ.1).2.2.2.2.2.2.2
      have h2 := dist_triangle ((coarse g h n' hn).centre Q) (xF Q) p
      rw [dist_comm _ (xF Q), dist_comm (xF Q) p] at h2
      linarith only [h1, h2, hQ.2]
    · show L * g.a + 3 * g.a < 3 * (((2 * h + 1 : ℕ) : ℝ) * g.a) / 2
      rw [← hLdef]
      have : 9 * g.a ≤ L * g.a := mul_le_mul_of_nonneg_right hL9 ha.le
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
  have him : ∀ f : (coarse g h n' hn).Idx → Seg, (∀ Q ∈ Z', eu (f Q).2 ≤ 2 * g.a) →
      ∑ σ ∈ Z'.image f, lenOut g.s g.N (∅ : Set g.T) σ ≤ 2 * g.a * Z'.card := fun f hf => by
    refine (sum_image_le' _ _ hl0).trans ((Finset.sum_le_sum fun Q hQ => (lenOut_le_eu _ _).trans (hf Q hQ)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]; linarith
  have hcost : (coarse g h n' hn).cost ∅ S' ≤ g.cost ∅ S + 6 * g.a * Z'.card := by
    have e1 : (coarse g h n' hn).cost ∅ S' = ∑ σ ∈ S', lenOut g.s g.N (∅ : Set g.T) σ := by
      unfold cost; rw [cubes_empty]
    have e2 : g.cost ∅ S = ∑ σ ∈ S, lenOut g.s g.N (∅ : Set g.T) σ := by unfold cost; rw [cubes_empty]
    rw [e1, e2, hS']
    refine (sum_union_le' _ _ hl0).trans ?_
    have u1 := sum_union_le' (Z'.image s₁) (Z'.image s₂ ∪ Z'.image s₃) hl0
    have u2 := sum_union_le' (Z'.image s₂) (Z'.image s₃) hl0
    have v1 := him s₁ fun Q hQ => (hF Q hQ).2.2.2.2.2.2.1.1
    have v2 := him s₂ fun Q hQ => (hF Q hQ).2.2.2.2.2.2.1.2.1
    have v3 := him s₃ fun Q hQ => (hF Q hQ).2.2.2.2.2.2.1.2.2
    linarith only [u1, u2, v1, v2, v3]
  have h1 := a_mul_d_le hAdm
  have h2 : (coarse g h n' hn).a = L * g.a := by rw [hLdef]
  rw [h2] at h1
  have h3 : 6 * g.a * (81 + 162 / (L * g.a) * g.cost ∅ S) = 972 / L * g.cost ∅ S + 486 * g.a := by
    field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 6 * g.a)
  rw [h3] at h4
  linarith only [h1, hcost, h4]

/-- **`lem:contracted-geometry`(iii) for `D = ∅` and `l = 3`**: `L d'(Z'_3) ≤ (1 + 972/L) d(Z) + 486`. -/
theorem contracted_iii_three (hh : 4 ≤ h) {Z : Finset g.Idx} (hZ : g.Conn Z) :
    ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d (prime hn (tilde (tilde Z))) ∅ ≤
      (1 + 972 / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + 486 := by
  have ha := g.ha
  have hne := exists_adm (g := g) hZ (Finset.empty_subset Z)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < 1 + 972 / ((2 * h + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨S, hS, hcS⟩ := exists_adm_le hne (by positivity : 0 < ε / (1 + 972 / ((2 * h + 1 : ℕ) : ℝ)))
  have h1 := three_adm (hn := hn) hh hS (Conn.nonempty hZ)
  have h2 := mul_le_mul_of_nonneg_left hcS hc.le
  have h3 : (1 + 972 / ((2 * h + 1 : ℕ) : ℝ)) * (g.a * (g.d Z ∅ + ε / (1 + 972 / ((2 * h + 1 : ℕ) : ℝ)))) =
      g.a * ((1 + 972 / ((2 * h + 1 : ℕ) : ℝ)) * g.d Z ∅ + ε) := by field_simp
  rw [h3] at h2
  refine le_of_mul_le_mul_left ?_ ha
  linarith only [h1, h2]

/-- **The piece of a point**: the cubes `E` which contain the point `x`. -/
theorem point_piece (hh : 4 ≤ h) {x : g.T} {E : Finset g.Idx} (hE : ∀ c ∈ E, x ∈ g.cube c) (hne : E.Nonempty) :
    (coarse g h n' hn).Conn (prime hn (tilde (tilde E))) ∧
      ((2 * h + 1 : ℕ) : ℝ) * (coarse g h n' hn).d (prime hn (tilde (tilde E))) ∅ ≤ 486 := by
  classical
  have ha := g.ha
  obtain ⟨c₀, hc₀⟩ := hne
  have ht : ∀ c ∈ E, Touch c₀ c := fun c hc => by
    by_contra hcon
    have := far_of_not_touch hcon (hE c₀ hc₀) (hE c hc)
    rw [dist_self] at this
    linarith
  have hT : g.Conn (tilde E) := by
    refine conn_iff.2 ⟨⟨c₀, subset_tilde E hc₀⟩, ?_⟩
    have key : ∀ a ∈ tilde E, Relation.ReflTransGen
        (fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ u ∈ tilde E ∧ v ∈ tilde E) c₀ a := fun a ha' => by
      obtain ⟨-, c, hc, hca⟩ := Finset.mem_filter.1 ha'
      exact (reach_of_touch hc₀ (ht c hc)).trans (reach_of_touch hc hca)
    intro a ha' b hb
    refine Relation.ReflTransGen.trans ?_ (key b hb)
    exact Relation.ReflTransGen.mono
      (p := fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ u ∈ tilde E ∧ v ∈ tilde E)
      (fun u v huv => ⟨huv.1.symm, huv.2.2, huv.2.1⟩) _ _ (Relation.ReflTransGen.swap _ _ (key a ha'))
  refine ⟨conn_prime (conn_tilde hT), ?_⟩
  have hS : g.Adm E ∅ {g.ptOf x} := by
    refine ⟨fun σ hσ => ?_, fun c hc => ⟨g.ptOf x, Finset.mem_singleton_self _, x, ?_, hE c hc⟩, ?_⟩
    · rw [Finset.mem_singleton.1 hσ, segSet_ptOf, singleton_subset_iff]
      exact cube_subset_cubes hc₀ (hE c₀ hc₀)
    · rw [segSet_ptOf]; rfl
    · rw [cubes_empty, union_empty, Finset.set_biUnion_singleton]
      exact isPreconnected_segSet' _
  have hc0 : g.cost ∅ {g.ptOf x} = 0 := by
    unfold cost; rw [Finset.sum_singleton, lenOut_ptOf]
  have h1 := three_adm (hn := hn) hh hS ⟨c₀, hc₀⟩
  rw [hc0, mul_zero, zero_add] at h1
  refine le_of_mul_le_mul_left ?_ ha
  linarith only [h1]

/-! ### The dependence on the period -/

/-- The length outside `F` on the torus of period `p`. -/
def lenP (p : ℝ) (F : Set (Fin 4 → AddCircle p)) (σ : Seg) : ℝ :=
  eu σ.2 * (volume {θ ∈ Icc (0 : ℝ) 1 | (fun ν => ((σ.1 + θ • σ.2) ν : AddCircle p)) ∉ F}).toReal

/-- The cube of side `a`. -/
def cubeP (p a : ℝ) {n : ℕ} (c : Fin 4 → ZMod n) : Set (Fin 4 → AddCircle p) :=
  Metric.closedBall (fun ν => ((a * ((c ν).val : ℝ) : ℝ) : AddCircle p)) (a / 2)

/-- The linear size on the torus of period `p`. -/
def dP (p a : ℝ) {n : ℕ} (X D : Finset (Fin 4 → ZMod n)) : ℝ :=
  a⁻¹ * sInf ((fun S : Finset Seg => ∑ σ ∈ S, lenP p (⋃ c ∈ D, cubeP p a c) σ) ''
    {S | (∀ σ ∈ S, (fun θ : ℝ => (fun ν => ((σ.1 + θ • σ.2) ν : AddCircle p))) '' Icc 0 1 ⊆ ⋃ c ∈ X, cubeP p a c) ∧
      (∀ c ∈ X, ∃ σ ∈ S, ((fun θ : ℝ => (fun ν => ((σ.1 + θ • σ.2) ν : AddCircle p))) '' Icc 0 1 ∩ cubeP p a c).Nonempty) ∧
      IsPreconnected ((⋃ σ ∈ S, (fun θ : ℝ => (fun ν => ((σ.1 + θ • σ.2) ν : AddCircle p))) '' Icc 0 1) ∪
        ⋃ c ∈ D, cubeP p a c)})

lemma d_eq_dP (g : Grid) (X D : Finset g.Idx) : g.d X D = dP (g.s * g.N) g.a X D := rfl

/-- **The linear size depends on the period `sN` only.** -/
theorem d_congr (s s' : ℝ) (N N' : ℕ) (a a' : ℝ) (n : ℕ) (ha hP hn ha' hP' hn') (haa : a = a') (hp : s * N = s' * N')
    (X D : Finset (Fin 4 → ZMod n)) : Grid.d ⟨s, N, a, n, ha, hP, hn⟩ X D = Grid.d ⟨s', N', a', n, ha', hP', hn'⟩ X D := by
  subst haa
  rw [d_eq_dP, d_eq_dP]
  show dP (s * N) a X D = dP (s' * N') a X D
  rw [hp]

/-! ### The fine cubes of a coarse cube -/

/-- **A coarse cube contains at most `L⁴` fine cubes.** -/
theorem card_K_fiber_le (C : (coarse g h n' hn).Idx) :
    (Finset.univ.filter fun c : g.Idx => K hn c = C).card ≤ (2 * h + 1) ^ 4 := by
  classical
  have : NeZero n' := (coarse g h n' hn).hn
  have hsub : (Finset.univ.filter fun c : g.Idx => K hn c = C) ⊆
      (Finset.univ : Finset (Fin 4 → Fin (2 * h + 1))).image
        (fun r ν => ((((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + ((r ν : ℕ) : ℤ) - h : ℤ) : ZMod g.n)) := by
    intro c hc
    have hK := (Finset.mem_filter.1 hc).2
    refine Finset.mem_image.2 ⟨fun ν => ⟨((((c ν).val : ℤ) + h) % ((2 * h + 1 : ℕ) : ℤ)).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := Int.emod_lt_of_pos (((c ν).val : ℤ) + h) (b := ((2 * h + 1 : ℕ) : ℤ)) (by positivity)
      have := Int.emod_nonneg (((c ν).val : ℤ) + h) (b := ((2 * h + 1 : ℕ) : ℤ)) (by positivity)
      omega
    · funext ν
      have hnn := Int.emod_nonneg (((c ν).val : ℤ) + h) (b := ((2 * h + 1 : ℕ) : ℤ)) (by positivity)
      have hKν : ((Kz h ((c ν).val : ℤ) : ℤ) : ZMod n') = (((C ν).val : ℤ) : ZMod n') := by
        have := congrFun hK ν
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
        exact this
      obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hKν
      have hdiv := Int.emod_add_mul_ediv (((c ν).val : ℤ) + h) ((2 * h + 1 : ℕ) : ℤ)
      have hKz : Kz h ((c ν).val : ℤ) = (((c ν).val : ℤ) + h) / ((2 * h + 1 : ℕ) : ℤ) := by unfold Kz; push_cast; rfl
      rw [← hKz] at hdiv
      have e : ((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) + ((((c ν).val : ℤ) + h) % ((2 * h + 1 : ℕ) : ℤ)) - h =
          ((c ν).val : ℤ) + ((g.n : ℕ) : ℤ) * t := by
        have h1 : ((g.n : ℕ) : ℤ) = ((2 * h + 1 : ℕ) : ℤ) * (n' : ℤ) := by exact_mod_cast hn
        have h2 : ((C ν).val : ℤ) = Kz h ((c ν).val : ℤ) + n' * t := by linarith only [ht]
        rw [h1, h2, mul_add, ← mul_assoc]
        linarith only [hdiv]
      show ((((2 * h + 1 : ℕ) : ℤ) * ((C ν).val : ℤ) +
        ((((((c ν).val : ℤ) + h) % ((2 * h + 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ) - h : ℤ) : ZMod g.n) = c ν
      rw [Int.toNat_of_nonneg hnn, e]
      push_cast
      simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Grid
end Contracted
end CoreLean

end
