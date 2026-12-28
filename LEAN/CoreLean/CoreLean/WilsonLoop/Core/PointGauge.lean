module

public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.PairSpaceBridge
public import CoreLean.WilsonLoop.Core.PointTwist
public import CoreLean.WilsonLoop.Core.SpaceBounds

/-!
# The small gauge about a point of a scale from the gauges on the cubes

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:lumped-rotations`(i): the set
`S_y` of the sites within `a_n / 3` of a point `y` lies in a cube of the side `10 M a_n` which is a
union of cubes of `π_n`, and the condition (E2) of `def:evaluation-pairs` for the scale `n` gives a
gauge on it with `a_n ‖A‖, a_n² ‖∇_1 A‖ ≤ 10 M B_r r_n ≤ 1`: the hypothesis of
`lem:twist-interpolation` at `y`.

## Main statements

* `HasGaugeOn.exists_siteBox`: a small gauge on a box of the covering space about a site, carried to
  the ball about the site on the torus.
* `HasLayerGauges.exists_isSmallGaugeOn_pointBall`: the small gauge about a point from (E2).

## References

* Core `prop:lumped-rotations`, `lem:twist-interpolation`, `def:pair-space-layers`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

/-- **The box of `ℤ⁴` about a site** `y` of the torus: the points within `ρ` of the lift of `y` in
every coordinate. -/
def CoverBox.about {n : ℕ} (y : Site n) (ρ : ℕ) : CoverBox :=
  cube (fun ν ↦ (y ν).val - ρ) (2 * ρ + 1)

theorem CoverBox.mem_sites_about {n : ℕ} {y : Site n} {ρ : ℕ} {z : Fin 4 → ℤ} :
    z ∈ (CoverBox.about y ρ).sites ↔ ∀ ν, |z ν - (y ν).val| ≤ ρ := by
  refine forall_congr' fun ν ↦ ?_
  simp only [about, cube_corner, cube_len, abs_le]
  push_cast
  omega

@[simp]
theorem CoverBox.side_about {n : ℕ} (y : Site n) (ρ : ℕ) : (CoverBox.about y ρ).side = 2 * ρ + 1 :=
  side_cube

/-- **A small gauge on the box about a site gives one on the ball about the site**, if the ball is
smaller than the torus. -/
theorem HasGaugeOn.exists_siteBox {n : ℕ} [NeZero n] {a s r : ℝ} {U : Config N n} {y : Site n}
    {ρ : ℕ} (hρ : 2 * ρ + 1 < n) (h : HasGaugeOn G a U (CoverBox.about y ρ).sites s r) :
    ∃ v : Site n → G.carrier, IsSmallGaugeOn G a U (siteBox y ρ) s r v := by
  have hinj {z z' : Fin 4 → ℤ} (hz : ∀ ν, |z ν - z' ν| < n) (e : ofs (n := n) 0 z' = ofs 0 z) :
      z' = z := funext fun ν ↦ by
    have e' : ((z' ν : ℤ) : ZMod n) = z ν := by simpa [ofs] using congrFun e ν
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
    have h2 := Int.eq_zero_of_abs_lt_dvd h1 (hz ν)
    omega
  refine h.exists_torus (fun x ↦ ?_) (fun z hz z' hz' μ e ↦ ?_) fun z hz z' hz' e ↦ ?_
  · rw [mem_siteBox]
    refine ⟨fun hx ↦ ⟨liftNear y x, CoverBox.mem_sites_about.2 fun ν ↦ ?_, ofs_zero_liftNear y x⟩,
      ?_⟩
    · rw [abs_liftNear_sub]
      exact_mod_cast (cd_le_dinf x y ν).trans hx
    · rintro ⟨z, hz, rfl⟩
      have hy : ofs (n := n) 0 (fun ν ↦ ((y ν).val : ℤ)) = y := by
        funext ν
        simp [ofs]
      conv_lhs => rw [← hy]
      exact dinf_ofs_le (CoverBox.mem_sites_about.1 hz)
  · refine hinj (fun ν ↦ ?_) e
    have h1 := abs_le.1 (CoverBox.mem_sites_about.1 hz ν)
    have h2 := abs_le.1 (CoverBox.mem_sites_about.1 hz' ν)
    have h3 : (0 : ℤ) ≤ (Pi.single μ 1 : Fin 4 → ℤ) ν ∧ (Pi.single μ 1 : Fin 4 → ℤ) ν ≤ 1 := by
      by_cases hν : ν = μ
      · subst hν; simp
      · simp [hν]
    rw [abs_lt, Pi.add_apply]
    omega
  · refine hinj (fun ν ↦ ?_) e
    have h1 := abs_le.1 (CoverBox.mem_sites_about.1 hz ν)
    have h2 := abs_le.1 (CoverBox.mem_sites_about.1 hz' ν)
    rw [abs_lt]
    omega

/-- **The small gauge about a point from the gauges on the cubes** (Core, the proof of
`prop:lumped-rotations`(i)): if the sites within `10 M a_j` of `y` lie in `X ∩ Ω_j` and
`10 M B_r r_j ≤ 1`, then on the set `S_y` of the sites within `a_j / 3` of `y` the field has a gauge
`v` with `V^v = e^{ia₀A}` and `a_j ‖A‖, a_j² ‖∇_1 A‖ ≤ 1`. -/
theorem HasLayerGauges.exists_isSmallGaugeOn_pointBall {C : CubeSystem} {Br : ℝ}
    {Ω : ℕ → Finset (Site C.size)} {j : ℕ} {X : Finset (Site C.size)} {r : ℕ → ℝ}
    {V : Config N C.size} (h : HasLayerGauges C G Br Ω j X r V) (hj : j ≤ C.k)
    (hr : 10 * C.M * Br * r j ≤ 1) {y : Site C.size}
    (hy : ∀ x, dinf x y ≤ 10 * C.M * C.L ^ j → x ∈ X ∩ Ω j) :
    ∃ v : Site C.size → G.carrier,
      IsSmallGaugeOn G (C.spacing 0) V (pointBall (C.L ^ j) y) (C.spacing j) 1 v := by
  have hℓ : 0 < C.L ^ j := pow_pos C.L_pos _
  have hσ : C.L ^ (C.eM + j) = C.M * C.L ^ j := pow_add _ _ _
  have hM : 1 ≤ C.M := Nat.one_le_pow _ _ C.L_pos
  have hℓσ : C.L ^ j ≤ C.L ^ (C.eM + j) := hσ ▸ Nat.le_mul_of_pos_left _ hM
  obtain ⟨B, hB, hside, hsub, hdist⟩ := (CoverBox.about y (C.L ^ j / 3)).exists_isSizedCube_superset
    (σ := C.L ^ (C.eM + j)) (pow_pos C.L_pos _) (by rw [CoverBox.side_about]; omega)
  have hofs : ofs (n := C.size) 0 (fun ν ↦ ((y ν).val : ℤ)) = y := by
    funext ν
    simp [ofs]
  have hBy (z) (hz : z ∈ B.sites) : ofs 0 z ∈ X ∩ Ω j := hy _ <| by
    conv_lhs => rw [← hofs]
    refine dinf_ofs_le fun ν ↦ ?_
    have h1 := hdist z hz (fun ν ↦ ((y ν).val : ℤ))
      (CoverBox.mem_sites_about.2 fun ν ↦ by rw [sub_self, abs_zero]; positivity) ν
    rw [hσ] at h1
    push_cast at h1 ⊢
    linarith
  refine HasGaugeOn.exists_siteBox (by have := C.four_mul_pow_lt_size hj; omega)
    (((h.box_top B hB fun z hz ↦ (mem_inter.1 (hBy z hz)).2).mono fun z hz ↦
      ⟨hsub hz, (mem_inter.1 (hBy z (hsub hz))).1⟩).mono_const ?_)
  have hsp : (C.spacing 0 / C.spacing j) * (C.L : ℝ) ^ j = 1 := by
    have hL0 : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
    rw [C.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hL0)]
  calc (B.side : ℝ) * C.spacing 0 / C.spacing j * Br * r j
      = 10 * C.M * ((C.spacing 0 / C.spacing j) * (C.L : ℝ) ^ j) * Br * r j := by
        rw [hside, hσ]; push_cast; ring
    _ ≤ 1 := by rwa [hsp, mul_one]

end CoreLean.WilsonLoop
