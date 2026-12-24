module

public import CoreLean.RemStepCells

@[expose] public section

/-! # The cells which carry the ball of the radius `½a` about a point

`lem:remainder-local`, the unions of the gauge-fixing and the Jacobian terms (F599): the union assigned to a term with
the point `x` is a union of at most `2⁴` cells of side `a = Ma_n` which contains the open ball of the radius `½a` about
`x`. With `r_ν = ⌊x_ν/a⌋` (for a representative of `x_ν`), these are the cells centred at `(r + j)a`, `j ∈ {0, 1}⁴`
(`ballCells`): at most `2⁴` (`card_ballCells_le`), on the lattice of spacing `a` (`ballCells_lat`), and a point within
`½a` of `x` in every coordinate lies in one of them (`mem_ballCells`): in the coordinate `ν`, `x_ν + u` with
`|u| < ½a` and `r a ≤ x_ν < (r + 1)a` is within `½a` of `ra` or of `(r + 1)a`.
* `ballCells`, `card_ballCells_le`, `ballCells_lat`, `mem_ballCells`, `ballCells_ball`, `ballCells_self`. -/

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices

variable {p : ℝ} [Fact (0 < p)]

/-- **The cells of side `a` which carry the ball of the radius `½a` about `x`.** -/
def ballCells (a : ℝ) (x : Tor p) : Finset (Tor p) :=
  Finset.univ.image fun j : Fin 4 → Fin 2 => fun ν =>
    ((((⌊rep p (x ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) : AddCircle p)

/-- **At most `2⁴` cells.** -/
theorem card_ballCells_le (a : ℝ) (x : Tor p) : (ballCells a x).card ≤ 16 := by
  refine Finset.card_image_le.trans ?_
  simp

/-- **The cells are centred on the lattice of spacing `a`.** -/
theorem ballCells_lat (a : ℝ) (x : Tor p) : ∀ c ∈ ballCells a x, c ∈ Lat p a := by
  intro c hc
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hc
  exact fun ν => latC_mul a _

/-- **A point within `½a` of `x` in every coordinate lies in a cell of `ballCells a x`.** -/
theorem mem_ballCells {a : ℝ} (ha : 0 < a) (x z : Tor p) (h : ∀ ν, ‖z ν - x ν‖ < a / 2) :
    ∃ c ∈ ballCells a x, z ∈ cell a c := by
  have hp : 0 < p := Fact.out
  -- the coordinates: `x_ν = t_ν`, `z_ν = t_ν + u_ν` with `|u_ν| < ½a`
  have hcoord : ∀ ν, ∃ j : Fin 2, ‖z ν - ((((⌊rep p (x ν) / a⌋ + ((j : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) : AddCircle p)‖ ≤
      a / 2 := by
    intro ν
    set t := rep p (x ν) with htd
    have ht : ((t : ℝ) : AddCircle p) = x ν := coe_rep p (x ν)
    set u := rep p (z ν - x ν) with hud
    have hu : ((u : ℝ) : AddCircle p) = z ν - x ν := coe_rep p (z ν - x ν)
    have hum := rep_mem p (z ν - x ν)
    have hun : |u| < a / 2 := by
      have e : ‖((u : ℝ) : AddCircle p)‖ = |u| := (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by
        rw [abs_of_pos hp]; exact abs_le.2 ⟨hum.1, hum.2.le⟩)
      rw [← e, hu]; exact h ν
    have hz : z ν = ((t + u : ℝ) : AddCircle p) := by
      rw [AddCircle.coe_add, ht, hu]; abel
    set r := ⌊t / a⌋ with hrd
    have hr1 : (r : ℝ) * a ≤ t := by
      have := Int.floor_le (t / a)
      rwa [le_div_iff₀ ha] at this
    have hr2 : t < ((r : ℝ) + 1) * a := by
      have := Int.lt_floor_add_one (t / a)
      rwa [div_lt_iff₀ ha] at this
    have hu1 := (abs_lt.1 hun).1
    have hu2 := (abs_lt.1 hun).2
    have hsub : ∀ s : ℤ, z ν - ((((s : ℤ) : ℝ) * a : ℝ) : AddCircle p) = ((t + u - (s : ℝ) * a : ℝ) : AddCircle p) :=
      fun s => by rw [hz, ← AddCircle.coe_sub]
    rcases le_or_gt (t + u) ((r : ℝ) * a + a / 2) with hle | hgt
    · refine ⟨0, ?_⟩
      have e : ((⌊t / a⌋ + (((0 : Fin 2) : ℕ) : ℤ) : ℤ) : ℝ) = (r : ℝ) := by simp [hrd]
      rw [e, hsub r]
      refine (norm_coe_le_abs hp _).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith
    · refine ⟨1, ?_⟩
      have e : ((⌊t / a⌋ + (((1 : Fin 2) : ℕ) : ℤ) : ℤ) : ℝ) = ((r + 1 : ℤ) : ℝ) := by simp [hrd]
      rw [e, hsub (r + 1)]
      refine (norm_coe_le_abs hp _).trans (abs_le.2 ⟨?_, ?_⟩) <;> push_cast <;> linarith
  choose j hj using hcoord
  refine ⟨fun ν => ((((⌊rep p (x ν) / a⌋ + ((j ν : ℕ) : ℤ) : ℤ) : ℝ) * a : ℝ) : AddCircle p),
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [mem_cell, pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun ν => hj ν


/-- **The `½a`-ball about `x` lies in the cells of `ballCells a x`.** -/
theorem ballCells_ball {a : ℝ} (ha : 0 < a) (x z : Tor p) (h : dist z x < a / 2) :
    z ∈ ⋃ c ∈ (ballCells a x : Set (Tor p)), cell a c := by
  obtain ⟨c, hc, hzc⟩ := mem_ballCells ha x z fun ν => by
    rw [dist_eq_norm] at h
    exact (norm_le_pi_norm (z - x) ν).trans_lt h
  exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 hc, hzc⟩

/-- **`x` lies in the cells of `ballCells a x`.** -/
theorem ballCells_self {a : ℝ} (ha : 0 < a) (x : Tor p) : x ∈ ⋃ c ∈ (ballCells a x : Set (Tor p)), cell a c :=
  ballCells_ball ha x x (by rw [dist_self]; positivity)

end StepCubes
end CoreLean
