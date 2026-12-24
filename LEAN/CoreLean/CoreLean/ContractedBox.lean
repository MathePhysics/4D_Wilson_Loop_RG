module

public import CoreLean.ContractedGeometry

@[expose] public section

/-!
# The cubes of a grid which meet a small closed ball are wall-connected

For a grid of side `a` with `n` cubes in each direction and a closed `ℓ^∞`-ball of radius `ρ` with `2ρ + a < an`, the
cubes which meet the ball are those whose centres lie within `R = ρ + a/2` of its centre. Lifted to `ℝ⁴`, these are the
classes of the integer vectors `K` with `|aK_ν - yt_ν| ≤ R` for every `ν`, a box of integer vectors; two of them are
joined by unit steps inside the box, each a step to a cube which shares a wall (`n ≥ 2`). This is the statement of
the proof of `lem:determinant-polymers`(i) that the cubes of `π_{n+1}` which meet a closed cube `Q_l` form a connected
union.

* `exists_int_of_meet`, `meet_of_int`, `ball_reach`.
-/

open Set Real

noncomputable section

namespace CoreLean
namespace Contracted
namespace Grid

variable {g : Grid}

/-- The cubes `c` which meet the closed ball. -/
def Meets (g : Grid) (y : g.T) (ρ : ℝ) (c : g.Idx) : Prop := (g.cube c ∩ Metric.closedBall y ρ).Nonempty

lemma abs_coord_le {v : Fin 4 → ℝ} {r : ℝ} (h : ‖v‖ ≤ r) (ν : Fin 4) : |v ν| ≤ r := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm v ν).trans h

/-- **A cube which meets the ball has an integer lift within `R` of the lift of the centre.** -/
lemma exists_int_of_meet {yt : Fin 4 → ℝ} {ρ : ℝ} {c : g.Idx} (h : g.Meets (proj g.s g.N yt) ρ c) :
    ∃ K : Fin 4 → ℤ, (fun ν => (K ν : ZMod g.n)) = c ∧ ∀ ν, |g.a * K ν - yt ν| ≤ ρ + g.a / 2 := by
  obtain ⟨x, hx1, hx2⟩ := h
  have hd : dist (g.centre c) (proj g.s g.N yt) ≤ ρ + g.a / 2 := by
    calc dist (g.centre c) (proj g.s g.N yt) ≤ dist (g.centre c) x + dist x (proj g.s g.N yt) :=
          dist_triangle _ _ _
      _ ≤ g.a / 2 + ρ := add_le_add (by rw [dist_comm]; exact Metric.mem_closedBall.1 hx1)
          (Metric.mem_closedBall.1 hx2)
      _ = ρ + g.a / 2 := by ring
  obtain ⟨z, hz, hzn⟩ := exists_lift_near (g := g) hd
  have hm : ∀ ν, ∃ m : ℤ, z ν = g.a * (((c ν).val : ℤ) + m * g.n : ℤ) := fun ν => by
    have h1 : ((z ν : ℝ) : AddCircle (g.s * g.N)) = ((g.lift c ν : ℝ) : AddCircle (g.s * g.N)) := by
      have := congrFun hz ν
      simpa [proj, centre] using this
    have h2 : (((z ν - g.lift c ν) : ℝ) : AddCircle (g.s * g.N)) = 0 := by
      rw [AddCircle.coe_sub, h1, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 h2
    refine ⟨m, ?_⟩
    rw [zsmul_eq_mul, ← g.hP] at hm
    simp only [lift] at hm
    push_cast
    linarith
  choose m hm using hm
  refine ⟨fun ν => ((c ν).val : ℤ) + m ν * g.n, funext fun ν => ?_, fun ν => ?_⟩
  · push_cast
    simp
  · rw [← hm ν]
    exact abs_coord_le hzn ν

/-- **The class of an integer vector within `R` of the lift of the centre meets the ball.** -/
lemma meet_of_int {yt : Fin 4 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {K : Fin 4 → ℤ}
    (hK : ∀ ν, |g.a * K ν - yt ν| ≤ ρ + g.a / 2) :
    g.Meets (proj g.s g.N yt) ρ (fun ν => (K ν : ZMod g.n)) := by
  have ha := g.ha
  set w : Fin 4 → ℝ := fun ν => yt ν + max (-ρ) (min ρ (g.a * K ν - yt ν))
  have hw1 : ‖w - yt‖ ≤ ρ := norm_le_of_coord hρ fun ν => by
    simp only [w, Pi.sub_apply, add_sub_cancel_left]
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have hw2 : ‖w - fun ν => g.a * (K ν : ℝ)‖ ≤ g.a / 2 := norm_le_of_coord (by linarith) fun ν => by
    simp only [w, Pi.sub_apply]
    have h := hK ν
    rw [abs_le] at h ⊢
    constructor
    · rcases le_total ρ (g.a * K ν - yt ν) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h1]
        rcases le_total (-ρ) (g.a * K ν - yt ν) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
    · rcases le_total ρ (g.a * K ν - yt ν) with h1 | h1
      · rw [min_eq_left h1, max_eq_right (by linarith)]; linarith
      · rw [min_eq_right h1]
        rcases le_total (-ρ) (g.a * K ν - yt ν) with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
  refine ⟨proj g.s g.N w, ?_, ?_⟩
  · show proj g.s g.N w ∈ Metric.closedBall (g.centre fun ν => (K ν : ZMod g.n)) (g.a / 2)
    rw [← proj_int, Metric.mem_closedBall]
    exact (dist_proj_le _ _).trans (by rw [dist_eq_norm]; exact hw2)
  · rw [Metric.mem_closedBall]
    exact (dist_proj_le _ _).trans (by rw [dist_eq_norm]; exact hw1)

/-- **The cubes which meet a small closed ball are joined by chains of cubes which share a wall and meet it.** -/
theorem ball_reach {yt : Fin 4 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : 2 * ρ + g.a < g.a * g.n) {c c' : g.Idx}
    (hc : g.Meets (proj g.s g.N yt) ρ c) (hc' : g.Meets (proj g.s g.N yt) ρ c') :
    Relation.ReflTransGen (fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ g.Meets (proj g.s g.N yt) ρ u ∧
      g.Meets (proj g.s g.N yt) ρ v) c c' := by
  have ha := g.ha
  have hn1 : (1 : ℝ) < g.n := by
    by_contra h
    push Not at h
    have : g.a * g.n ≤ g.a := by nlinarith
    linarith
  have hn1' : 1 < g.n := by exact_mod_cast hn1
  have hone : (1 : ZMod g.n) ≠ 0 := by
    have : Fact (1 < g.n) := ⟨hn1'⟩
    exact one_ne_zero
  obtain ⟨K, rfl, hK⟩ := exists_int_of_meet hc
  obtain ⟨K', rfl, hK'⟩ := exists_int_of_meet hc'
  -- induction on the `ℓ¹`-distance of the integer vectors
  suffices H : ∀ d : ℕ, ∀ K₀ : Fin 4 → ℤ, (∑ ν, (K' ν - K₀ ν).natAbs) = d →
      (∀ ν, |g.a * K₀ ν - yt ν| ≤ ρ + g.a / 2) →
      Relation.ReflTransGen (fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ g.Meets (proj g.s g.N yt) ρ u ∧
        g.Meets (proj g.s g.N yt) ρ v) (fun ν => (K₀ ν : ZMod g.n)) (fun ν => (K' ν : ZMod g.n)) from
    H _ K rfl hK
  intro d
  induction d with
  | zero =>
    intro K₀ hd _
    have : K₀ = K' := funext fun ν => by
      have h := (Finset.sum_eq_zero_iff.1 hd) ν (Finset.mem_univ _)
      omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro K₀ hd hK₀
    obtain ⟨ν, hν⟩ : ∃ ν, K₀ ν ≠ K' ν := by
      by_contra h
      push Not at h
      simp [h] at hd
    set e : ℤ := if K₀ ν < K' ν then 1 else -1 with he
    set K₁ : Fin 4 → ℤ := K₀ + Pi.single ν e with hK₁
    have hK₁ν : K₁ ν = K₀ ν + e := by simp [hK₁]
    have hK₁o : ∀ μ, μ ≠ ν → K₁ μ = K₀ μ := fun μ hμ => by simp [hK₁, hμ]
    -- the new vector stays in the box
    have hbox : ∀ μ, |g.a * K₁ μ - yt μ| ≤ ρ + g.a / 2 := by
      intro μ
      by_cases hμ : μ = ν
      · subst hμ
        rw [hK₁ν]
        have h0 := hK₀ μ
        have h1 := hK' μ
        rw [abs_le] at h0 h1 ⊢
        by_cases hlt : K₀ μ < K' μ
        · have : e = 1 := by simp [he, hlt]
          rw [this]
          have hle : (K₀ μ + 1 : ℝ) ≤ K' μ := by exact_mod_cast hlt
          push_cast
          constructor <;> nlinarith
        · have : e = -1 := by simp [he, hlt]
          rw [this]
          have hle : (K' μ : ℝ) ≤ K₀ μ - 1 := by
            have : K' μ ≤ K₀ μ - 1 := by omega
            exact_mod_cast this
          push_cast
          constructor <;> nlinarith
      · rw [hK₁o μ hμ]
        exact hK₀ μ
    have hd1 : (∑ μ, (K' μ - K₁ μ).natAbs) = d := by
      have hsplit : ∀ V : Fin 4 → ℤ, (∑ μ, (K' μ - V μ).natAbs) =
          (K' ν - V ν).natAbs + ∑ μ ∈ Finset.univ.erase ν, (K' μ - V μ).natAbs := fun V =>
        (Finset.add_sum_erase _ _ (Finset.mem_univ ν)).symm
      have hrest : ∑ μ ∈ Finset.univ.erase ν, (K' μ - K₁ μ).natAbs =
          ∑ μ ∈ Finset.univ.erase ν, (K' μ - K₀ μ).natAbs :=
        Finset.sum_congr rfl fun μ hμ => by rw [hK₁o μ (Finset.ne_of_mem_erase hμ)]
      rw [hsplit K₀] at hd
      rw [hsplit K₁, hrest, hK₁ν]
      have : (K' ν - (K₀ ν + e)).natAbs + 1 = (K' ν - K₀ ν).natAbs := by
        by_cases hlt : K₀ ν < K' ν
        · have : e = 1 := by simp [he, hlt]
          rw [this]; omega
        · have : e = -1 := by simp [he, hlt]
          rw [this]; omega
      omega
    refine Relation.ReflTransGen.head ⟨⟨?_, ⟨ν, decide (K₀ ν < K' ν)⟩, ?_⟩, meet_of_int hρ hK₀, meet_of_int hρ hbox⟩
      (ih K₁ hd1 hbox)
    · intro heq
      have h := congrFun heq ν
      rw [hK₁ν] at h
      push_cast at h
      apply hone
      by_cases hlt : K₀ ν < K' ν
      · have : e = 1 := by simp [he, hlt]
        rw [this] at h
        push_cast at h
        exact (add_eq_left.1 h.symm)
      · have : e = -1 := by simp [he, hlt]
        rw [this] at h
        push_cast at h
        have := (add_eq_left.1 h.symm)
        exact neg_eq_zero.1 this
    · funext μ
      simp only [wallNbr]
      by_cases hlt : K₀ ν < K' ν
      · have : e = 1 := by simp [he, hlt]
        simp only [hlt, decide_true, ↓reduceIte, Pi.add_apply]
        by_cases hμ : μ = ν
        · subst hμ; rw [hK₁ν, this]; simp
        · rw [hK₁o μ hμ]; simp [hμ]
      · have : e = -1 := by simp [he, hlt]
        simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Pi.sub_apply]
        by_cases hμ : μ = ν
        · subst hμ; rw [hK₁ν, this, Pi.single_eq_same]; push_cast; ring
        · rw [hK₁o μ hμ]; simp [hμ]

end Grid
end Contracted
end CoreLean
