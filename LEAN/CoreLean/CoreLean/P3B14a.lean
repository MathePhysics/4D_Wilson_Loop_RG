module

public import CoreLean.P3B13b

@[expose] public section

/-! # `lem:layer-pair`, P3B14a: the points of `Y^{∼-1}` are at the distance of a cube from `Yᶜ`

For a union `Y` of cubes of a grid of side `s` (with `ℓ_𝕋 = Ms`), a point `x` of `Y^{∼-1}` and a point `w ∉ Y` have
`|x - w|_∞ ≥ s`. Otherwise the cube of the grid containing `w` (not in `Y`, so a cube of `Y^c`) and a cube containing
`x` (not in `(Y^c)^∼`) would touch, their centres being within `2s`, and the second cube would lie in `(Y^c)^∼`.
* `lat_near_touch`, `tildeNeg_far`. -/

open Set

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- Two centres of a grid at a distance less than `2s` have touching cubes. -/
theorem lat_near_touch {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {c c' : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s) (hc' : c' ∈ Lat (ellT S.L S.mT) s)
    (hnorm : ‖c' - c‖ < 2 * s) : Touch S s c c' := by
  have hv : ∀ ν, ∃ v : ℝ, ((v : ℝ) : AddCircle (ellT S.L S.mT)) = (c' - c) ν ∧ |v| ≤ s := by
    intro ν
    obtain ⟨r', hr'⟩ := (lat_sub hc' hc) ν
    obtain ⟨m, hm, hmn, -⟩ := latC_norm hs hM hp r'
    refine ⟨m * s, by rw [hr', hm], ?_⟩
    have h2 : |(m : ℝ)| * s < 2 * s := by
      rw [← hmn, ← hr']
      exact (coord_le _ ν).trans_lt hnorm
    have h3 : |(m : ℝ)| < 2 := lt_of_mul_lt_mul_right h2 hs.le
    have h4 : |m| ≤ 1 := by
      have : ((|m| : ℤ) : ℝ) < 2 := by push_cast; exact h3
      have : |m| < 2 := by exact_mod_cast this
      omega
    have h5 : |(m : ℝ)| ≤ 1 := by
      have : ((|m| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast h4
      push_cast at this
      exact this
    rw [abs_mul, abs_of_pos hs]
    nlinarith
  choose v hv hvs using hv
  let w : Torus := c + fun ν => (((1 / 2) * v ν : ℝ) : AddCircle (ellT S.L S.mT))
  refine ⟨w, ?_, ?_⟩
  · rw [mem_cell]
    simp only [w, add_sub_cancel_left]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_mul]
    have := hvs ν
    norm_num
    linarith
  · rw [mem_cell]
    have e : w - c' = fun ν => (((-(1 / 2)) * v ν : ℝ) : AddCircle (ellT S.L S.mT)) := by
      funext ν
      have h1 : (w - c') ν = (((1 / 2) * v ν : ℝ) : AddCircle (ellT S.L S.mT)) - (c' - c) ν := by
        simp only [w, Pi.sub_apply, Pi.add_apply]
        abel
      rw [h1, ← hv ν, ← AddCircle.coe_sub]
      congr 1
      ring
    rw [e]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (norm_coe_le _).trans ?_
    rw [abs_mul]
    have := hvs ν
    norm_num
    linarith

/-- **A point of `Y^{∼-1}` is at a distance of at least `s` from `Yᶜ`.** -/
theorem tildeNeg_far {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {Y : Set Torus} {x w : Torus} (hx : x ∈ tildeNeg S s 1 Y) (hw : w ∉ Y) : s ≤ dist x w := by
  by_contra hlt
  push_neg at hlt
  obtain ⟨c'', ⟨hc''L, hc''⟩, hxc''⟩ := mem_iUnion₂.1 hx
  obtain ⟨c', hc'L, hwc'⟩ := cells_cover (p := ellT S.L S.mT) hs w
  have hc'Yc : c' ∈ gridCentres S s (cubeCompl S s Y) := by
    refine ⟨hc'L, fun z hz => mem_iUnion₂.2 ⟨c', ⟨hc'L, fun hg => hw (hg.2 hwc')⟩, hz⟩⟩
  have hnorm : ‖c'' - c'‖ < 2 * s := by
    have hx' : ‖x - c''‖ ≤ s / 2 := mem_cell.1 hxc''
    have hw' : ‖w - c'‖ ≤ s / 2 := mem_cell.1 hwc'
    calc ‖c'' - c'‖ = ‖-(x - c'') + (x - w) + (w - c')‖ := by congr 1; abel
      _ ≤ ‖-(x - c'')‖ + ‖x - w‖ + ‖w - c'‖ := norm_add₃_le
      _ < s / 2 + s + s / 2 := by
          have hxw : ‖x - w‖ < s := by rw [← dist_eq_norm]; exact hlt
          rw [norm_neg]
          linarith
      _ = 2 * s := by ring
  have hT := lat_near_touch S hs hM hp hc'L hc''L hnorm
  refine hc'' ⟨hc''L, fun z hz => ?_⟩
  change z ∈ tilde S s (cubeCompl S s Y)
  exact Or.inr (mem_iUnion₂.2 ⟨c'', ⟨hc''L, c', hc'Yc, hT⟩, hz⟩)

end CoreLean.RetainedSmallField

end
