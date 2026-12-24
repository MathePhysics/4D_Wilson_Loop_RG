module

public import CoreLean.LatticesTorus
public import CoreLean.Distance

@[expose] public section

/-!
# The cells of a grid of the torus which meet a small closed cube are joined through cells which share a wall

On the torus `Tor p`, `p = Ka`, with the closed cells `cell a c` of side `a` about the points `c` of the lattice
`Lat p a`, and a closed `ℓ^∞`-ball of radius `ρ` about `π(ỹ)` with `2ρ + a < p`: the cells which meet the ball are
those of the lattice points `π(aK)`, `K ∈ ℤ⁴`, with `|aK_ν - ỹ_ν| ≤ ρ + a/2` for every `ν`, a box of integer vectors;
two of them are joined by unit steps inside the box, each a step `± a` in one coordinate (`cell_ball_reach`). This is
the step of the proof of `lem:determinant-polymers`(i) that the cubes of `π_{n+1}` which meet a closed cube `Q_l` form
a connected union, in the form of `GDom`: lattice points joined by steps `± a` in one coordinate.
-/

open Set

noncomputable section

namespace CoreLean
namespace Lattices

variable {p : ℝ}

/-- Two lattice points of `C` joined by a step `± a` in one coordinate (the walls of the grid of side `a`). -/
def StepIn (p a : ℝ) (C : Set (Tor p)) (u v : Tor p) : Prop :=
  u ∈ C ∧ v ∈ C ∧ ∃ μ : Fin 4, v = u + Pi.single μ ((a : ℝ) : AddCircle p) ∨ u = v + Pi.single μ ((a : ℝ) : AddCircle p)

lemma StepIn.mono {a : ℝ} {C C' : Set (Tor p)} (h : C ⊆ C') {u v : Tor p} (huv : StepIn p a C u v) :
    StepIn p a C' u v :=
  ⟨h huv.1, h huv.2.1, huv.2.2⟩

lemma dist_projT_le (x y : Fin 4 → ℝ) : dist (projT p x) (projT p y) ≤ ‖x - y‖ :=
  (dist_pi_le_iff (norm_nonneg _)).2 fun ν => by
    rw [dist_eq_norm]
    exact (norm_coe_sub_le (x ν) (y ν)).trans (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) ν)

lemma norm_le_of_coord' {v : Fin 4 → ℝ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ ν, |v ν| ≤ r) : ‖v‖ ≤ r :=
  (pi_norm_le_iff_of_nonneg hr).2 fun ν => by rw [Real.norm_eq_abs]; exact h ν

/-- **A lattice point within `R` of `π(ỹ)` has an integer lift within `R` of `ỹ`.** -/
lemma lat_int_of_dist {a : ℝ} {K : ℕ} (hp : p = K * a) {c : Tor p} (hc : c ∈ Lat p a) {yt : Fin 4 → ℝ} {R : ℝ}
    (hd : dist c (projT p yt) ≤ R) :
    ∃ Kv : Fin 4 → ℤ, c = projT p (fun ν => (Kv ν : ℝ) * a) ∧ ∀ ν, |(Kv ν : ℝ) * a - yt ν| ≤ R := by
  have h : ∀ ν, ∃ k : ℤ, c ν = (((k : ℝ) * a : ℝ) : AddCircle p) ∧ |(k : ℝ) * a - yt ν| ≤ R := fun ν => by
    obtain ⟨r, hr⟩ := hc ν
    have hdν : dist (c ν) ((yt ν : ℝ) : AddCircle p) ≤ R := (dist_le_pi_dist c (projT p yt) ν).trans hd
    rw [hr, dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at hdν
    set m := round (p⁻¹ * ((r : ℝ) * a - yt ν))
    refine ⟨r - m * K, ?_, ?_⟩
    · rw [hr]
      have : ((((r - m * K : ℤ) : ℝ) * a : ℝ) : AddCircle p) = (((r : ℝ) * a : ℝ) : AddCircle p) -
          ((((m : ℤ) : ℝ) * p : ℝ) : AddCircle p) := by
        rw [← AddCircle.coe_sub, hp]; push_cast; ring_nf
      have hz : ((((m : ℤ) : ℝ) * p : ℝ) : AddCircle p) = 0 :=
        (AddCircle.coe_eq_zero_iff p).2 ⟨m, by rw [zsmul_eq_mul]⟩
      rw [this, hz, sub_zero]
    · have : ((r - m * K : ℤ) : ℝ) * a - yt ν = (r : ℝ) * a - yt ν - (m : ℝ) * p := by
        rw [hp]; push_cast; ring
      rw [this]
      exact hdν
  choose Kv hKv using h
  exact ⟨Kv, funext fun ν => (hKv ν).1, fun ν => (hKv ν).2⟩

/-- **The cell of a lattice point within `ρ + a/2` of `ỹ` meets the closed ball of radius `ρ` about `π(ỹ)`.** -/
lemma cell_meet_of_int {a : ℝ} (ha : 0 < a) {yt : Fin 4 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) {Kv : Fin 4 → ℤ}
    (hK : ∀ ν, |(Kv ν : ℝ) * a - yt ν| ≤ ρ + a / 2) :
    (cell a (projT p fun ν => (Kv ν : ℝ) * a) ∩ Metric.closedBall (projT p yt) ρ).Nonempty := by
  set w : Fin 4 → ℝ := fun ν => yt ν + max (-ρ) (min ρ ((Kv ν : ℝ) * a - yt ν))
  have hw1 : ‖w - yt‖ ≤ ρ := norm_le_of_coord' hρ fun ν => by
    simp only [w, Pi.sub_apply, add_sub_cancel_left]
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hw2 : ‖w - fun ν => (Kv ν : ℝ) * a‖ ≤ a / 2 := norm_le_of_coord' (by linarith) fun ν => by
    simp only [w, Pi.sub_apply]
    have h := hK ν
    rw [abs_le] at h ⊢
    rcases le_total ρ ((Kv ν : ℝ) * a - yt ν) with h1 | h1
    · rw [min_eq_left h1, max_eq_right (by linarith)]; constructor <;> linarith
    · rw [min_eq_right h1]
      rcases le_total (-ρ) ((Kv ν : ℝ) * a - yt ν) with h2 | h2
      · rw [max_eq_right h2]; constructor <;> linarith
      · rw [max_eq_left h2]; constructor <;> linarith
  refine ⟨projT p w, ?_, ?_⟩
  · rw [cell, Metric.mem_closedBall]
    exact (dist_projT_le _ _).trans hw2
  · rw [Metric.mem_closedBall]
    exact (dist_projT_le _ _).trans hw1

/-- The cells which meet the closed ball. -/
def ballCells (p a : ℝ) (y : Tor p) (ρ : ℝ) : Set (Tor p) :=
  {c | c ∈ Lat p a ∧ (cell a c ∩ Metric.closedBall y ρ).Nonempty}

lemma latC_mul' (a : ℝ) (Kv : Fin 4 → ℤ) : projT p (fun ν => (Kv ν : ℝ) * a) ∈ Lat p a :=
  fun ν => ⟨Kv ν, rfl⟩

/-- **The cells which meet a small closed ball are joined by steps `± a` through such cells.** -/
theorem cell_ball_reach {a : ℝ} (ha : 0 < a) {K : ℕ} (hp : p = K * a) {yt : Fin 4 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {c c' : Tor p} (hc : c ∈ ballCells p a (projT p yt) ρ) (hc' : c' ∈ ballCells p a (projT p yt) ρ) :
    Relation.ReflTransGen (StepIn p a (ballCells p a (projT p yt) ρ)) c c' := by
  have hdist : ∀ {d : Tor p}, d ∈ ballCells p a (projT p yt) ρ → dist d (projT p yt) ≤ ρ + a / 2 := by
    intro d ⟨_, x, hx1, hx2⟩
    calc dist d (projT p yt) ≤ dist d x + dist x (projT p yt) := dist_triangle _ _ _
      _ ≤ a / 2 + ρ := add_le_add (by rw [dist_comm]; exact hx1) hx2
      _ = ρ + a / 2 := by ring
  obtain ⟨Kv, rfl, hKv⟩ := lat_int_of_dist hp hc.1 (hdist hc)
  obtain ⟨Kv', rfl, hKv'⟩ := lat_int_of_dist hp hc'.1 (hdist hc')
  have hmem : ∀ V : Fin 4 → ℤ, (∀ ν, |(V ν : ℝ) * a - yt ν| ≤ ρ + a / 2) →
      projT p (fun ν => (V ν : ℝ) * a) ∈ ballCells p a (projT p yt) ρ := fun V hV =>
    ⟨latC_mul' a V, cell_meet_of_int ha hρ hV⟩
  suffices H : ∀ d : ℕ, ∀ V : Fin 4 → ℤ, (∑ ν, (Kv' ν - V ν).natAbs) = d →
      (∀ ν, |(V ν : ℝ) * a - yt ν| ≤ ρ + a / 2) →
      Relation.ReflTransGen (StepIn p a (ballCells p a (projT p yt) ρ)) (projT p fun ν => (V ν : ℝ) * a)
        (projT p fun ν => (Kv' ν : ℝ) * a) from H _ Kv rfl hKv
  intro d
  induction d with
  | zero =>
    intro V hd _
    have : V = Kv' := funext fun ν => by
      have h := (Finset.sum_eq_zero_iff.1 hd) ν (Finset.mem_univ _)
      omega
    subst this
    exact Relation.ReflTransGen.refl
  | succ d ih =>
    intro V hd hV
    obtain ⟨ν, hν⟩ : ∃ ν, V ν ≠ Kv' ν := by
      by_contra h
      push Not at h
      simp [h] at hd
    set e : ℤ := if V ν < Kv' ν then 1 else -1 with he
    set V₁ : Fin 4 → ℤ := V + Pi.single ν e with hV₁
    have hV₁ν : V₁ ν = V ν + e := by simp [hV₁]
    have hV₁o : ∀ μ, μ ≠ ν → V₁ μ = V μ := fun μ hμ => by simp [hV₁, hμ]
    have hbox : ∀ μ, |(V₁ μ : ℝ) * a - yt μ| ≤ ρ + a / 2 := by
      intro μ
      by_cases hμ : μ = ν
      · subst hμ
        rw [hV₁ν]
        have h0 := hV μ
        have h1 := hKv' μ
        rw [abs_le] at h0 h1 ⊢
        by_cases hlt : V μ < Kv' μ
        · have : e = 1 := by simp [he, hlt]
          rw [this]
          have hle : (V μ + 1 : ℝ) ≤ Kv' μ := by exact_mod_cast hlt
          push_cast
          constructor <;> nlinarith
        · have : e = -1 := by simp [he, hlt]
          rw [this]
          have hle : (Kv' μ : ℝ) ≤ V μ - 1 := by
            have : Kv' μ ≤ V μ - 1 := by omega
            exact_mod_cast this
          push_cast
          constructor <;> nlinarith
      · rw [hV₁o μ hμ]
        exact hV μ
    have hd1 : (∑ μ, (Kv' μ - V₁ μ).natAbs) = d := by
      have hsplit : ∀ W : Fin 4 → ℤ, (∑ μ, (Kv' μ - W μ).natAbs) =
          (Kv' ν - W ν).natAbs + ∑ μ ∈ Finset.univ.erase ν, (Kv' μ - W μ).natAbs := fun W =>
        (Finset.add_sum_erase _ _ (Finset.mem_univ ν)).symm
      have hrest : ∑ μ ∈ Finset.univ.erase ν, (Kv' μ - V₁ μ).natAbs =
          ∑ μ ∈ Finset.univ.erase ν, (Kv' μ - V μ).natAbs :=
        Finset.sum_congr rfl fun μ hμ => by rw [hV₁o μ (Finset.ne_of_mem_erase hμ)]
      rw [hsplit V] at hd
      rw [hsplit V₁, hrest, hV₁ν]
      have : (Kv' ν - (V ν + e)).natAbs + 1 = (Kv' ν - V ν).natAbs := by
        by_cases hlt : V ν < Kv' ν
        · have : e = 1 := by simp [he, hlt]
          rw [this]; omega
        · have : e = -1 := by simp [he, hlt]
          rw [this]; omega
      omega
    refine Relation.ReflTransGen.head ⟨hmem V hV, hmem V₁ hbox, ν, ?_⟩ (ih V₁ hd1 hbox)
    by_cases hlt : V ν < Kv' ν
    · have he1 : e = 1 := by simp [he, hlt]
      left
      funext μ
      simp only [projT, Pi.add_apply]
      by_cases hμ : μ = ν
      · subst hμ
        rw [hV₁ν, he1, Pi.single_eq_same, ← AddCircle.coe_add]
        push_cast; ring_nf
      · rw [hV₁o μ hμ, Pi.single_eq_of_ne hμ, add_zero]
    · have he1 : e = -1 := by simp [he, hlt]
      right
      funext μ
      simp only [projT, Pi.add_apply]
      by_cases hμ : μ = ν
      · subst hμ
        rw [hV₁ν, he1, Pi.single_eq_same, ← AddCircle.coe_add]
        push_cast; ring_nf
      · rw [hV₁o μ hμ, Pi.single_eq_of_ne hμ, add_zero]

end Lattices
end CoreLean
