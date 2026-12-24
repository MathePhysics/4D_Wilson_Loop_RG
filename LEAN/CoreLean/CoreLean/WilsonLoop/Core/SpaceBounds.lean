module

public import CoreLean.WilsonLoop.Core.CoverBoxHull
public import CoreLean.WilsonLoop.Core.PairSpace

@[expose] public section

/-!
# The bounds of a representative in the unit of the step

Core (`BALABAN_CORE.tex`) `lem:space-bounds`: a pair which satisfies the conditions (i)–(iii) of
`def:pair-space` at the scale `n + 1` on a union `Z` of cubes of `π_{n+1}` has, on every cube `□'`
of the side `2 M a_n` in `Z`, a gauge in which its real part is small in the unit `a_n`.

* `HasGaugeOn.of_scale`: a small gauge read at a smaller scale.
* `HasGaugeOn.exists_torus`: a small gauge on a box of the covering space, carried to the torus.
* `IsPairSpaceRep.hasGaugeOn_box`, `IsPairSpaceRep.form_le_step`, `IsPairSpaceRep.grad_le_step`,
  `IsPairSpaceRep.size_step`: `lem:space-bounds`, `eq:space-bounds`.
-/

open Finset Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices LatticePaths

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Gauge

variable {n : ℕ} {G : GaugeGroup N} {a s r q : ℝ} {U : Config N n} {D : Set (Fin 4 → ℤ)}

/-- **A small gauge at a smaller scale**: the bound improves by the quotient `q ≤ 1` of the
scales. -/
theorem HasGaugeOn.of_scale (h : HasGaugeOn G a U D s r) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    HasGaugeOn G a U D (s * q) (r * q) :=
  let ⟨v, A, hb, hc⟩ := h
  ⟨v, A, fun μ z hz hz' ↦ ⟨(hb μ z hz hz').1, (hb μ z hz hz').2.1, by
      rw [mul_right_comm]; exact mul_le_mul_of_nonneg_right (hb μ z hz hz').2.2 hq0⟩,
    fun μ ν z h₀ h₁ h₂ h₃ ↦ by
      have h4 := hc μ ν z h₀ h₁ h₂ h₃
      have hr : 0 ≤ r := le_trans (by positivity) h4
      calc (s * q) ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (z + Pi.single μ 1) - A ν z)‖
          = s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (z + Pi.single μ 1) - A ν z)‖ * (q * q) := by ring
        _ ≤ r * (q * q) := mul_le_mul_of_nonneg_right h4 (mul_nonneg hq0 hq0)
        _ ≤ r * q := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq0 hq1) hr⟩

/-- **A small gauge carried to the torus by the covering map**: if the covering map is injective on
the points of `ℤ⁴` which are points of `D` or neighbours of them, a small gauge on `D` gives a gauge
transformation `v` of the sites of the image `X` of `D` and a `1`-form `A` with values in `𝔤` with
`U^v = e^{i a A}` on the bonds of `X`, and with the same bounds of `A` and `∇_{id} A`. -/
theorem HasGaugeOn.exists_torus [NeZero n] (h : HasGaugeOn G a U D s r) {X : Finset (Site n)}
    (hX : ∀ x, x ∈ X ↔ ∃ z ∈ D, ofs 0 z = x)
    (hinj : ∀ z ∈ D, ∀ z' ∈ D, ∀ μ, ofs (n := n) 0 z' = ofs 0 (z + Pi.single μ 1) →
      z' = z + Pi.single μ 1)
    (hinj' : ∀ z ∈ D, ∀ z' ∈ D, ofs (n := n) 0 z' = ofs 0 z → z' = z) :
    ∃ (v : Site n → G.carrier) (A : Form1 N n),
      (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧
        (v b.2 : GLN) * U b.1 b.2 * ((v (b.2 + unit n b.1) : GLN))⁻¹ =
          expU ((I * a) • A b.1 b.2) ∧ s * ‖A b.1 b.2‖ ≤ r) ∧
      ∀ x μ ν, plaqCorners x μ ν ⊆ X →
        s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x)‖ ≤ r := by
  classical
  obtain ⟨v, A, hb, hc⟩ := h
  -- the lift of a site of `X`
  let lift : Site n → Fin 4 → ℤ := fun x ↦ if hx : ∃ z ∈ D, ofs 0 z = x then hx.choose else 0
  have hlift : ∀ z ∈ D, lift (ofs 0 z) = z := fun z hz ↦ by
    have hx : ∃ z' ∈ D, ofs (n := n) 0 z' = ofs 0 z := ⟨z, hz, rfl⟩
    simp only [lift, dite_eq_left hx]
    exact hinj' z hz _ hx.choose_spec.1 hx.choose_spec.2
  have hofs : ∀ (z : Fin 4 → ℤ) (μ : Fin 4), ofs 0 z + unit n μ = ofs 0 (z + Pi.single μ 1) :=
    fun z μ ↦ by rw [ofs_add_single, one_smul]
  -- a neighbour of a point of `D` with its image in `X` lies in `D`
  have hstep : ∀ z ∈ D, ∀ μ, ofs 0 z + unit n μ ∈ X → z + Pi.single μ 1 ∈ D := fun z hz μ hx ↦ by
    obtain ⟨z', hz', he⟩ := (hX _).1 hx
    exact hinj z hz z' hz' μ (he.trans (hofs z μ)) ▸ hz'
  refine ⟨fun x ↦ v (lift x), fun μ x ↦ A μ (lift x), fun b hb' ↦ ?_, fun x μ ν hp ↦ ?_⟩
  · obtain ⟨μ, x⟩ := b
    obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb'
    obtain ⟨z, hz, rfl⟩ := (hX x).1 hx
    have hz' := hstep z hz μ hx'
    have := hb μ z hz hz'
    dsimp only
    rwa [hofs, hlift z hz, hlift _ hz']
  · have h0 : x ∈ X := hp (by simp [plaqCorners])
    have h1 : x + unit n μ ∈ X := hp (by simp [plaqCorners])
    have h2 : x + unit n ν ∈ X := hp (by simp [plaqCorners])
    have h3 : x + unit n μ + unit n ν ∈ X := hp (by simp [plaqCorners])
    obtain ⟨z, hz, rfl⟩ := (hX x).1 h0
    have hzμ := hstep z hz μ h1
    have hzν := hstep z hz ν h2
    rw [hofs] at h3
    have := hc μ ν z hz hzν hzμ (hstep _ hzμ ν h3)
    dsimp only
    rwa [hofs, hlift z hz, hlift _ hzμ]

end Gauge

section Space

variable {C : CubeSystem} {G : GaugeGroup N} {βd Br : ℝ} {n : ℕ} {Z : Finset (Site C.size)}
  {α₀ α₁ γ₀ : ℝ} {q : PairOn N Z} {U : SupportField G Z} {A' : Form1 N C.size}

/-- `a_n = a_{n+1} / L`. -/
theorem spacing_eq_succ_mul_inv (C : CubeSystem) (n : ℕ) :
    C.spacing n = C.spacing (n + 1) * (C.L : ℝ)⁻¹ := by
  have h := C.spacing_div_spacing n (n + 1)
  rw [show ((n : ℤ) - ((n + 1 : ℕ) : ℤ)) = -1 by push_cast; ring, zpow_neg_one] at h
  rw [← h, mul_div_cancel₀ _ (C.spacing_pos (n + 1)).ne']

/-- **`lem:space-bounds`, the gauge** (`eq:space-bounds`): on a box `□'` of the covering space with
sides of at most `2 M a_n` whose image lies in the union `Z` of cubes of `π_{n+1}`, the real part
has a gauge `U^v = e^{i a₀ A}` with `a_n ‖A‖_∞, a_n² ‖∇_{id} A‖_∞ ≤ 2 M B_r α'₀ / L`.
`HasGaugeOn.exists_torus` carries it to the image of `□'`. -/
theorem IsPairSpaceConfigRep.hasGaugeOn_box (h : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A')
    (hBr : 0 ≤ Br) (hα₀ : 0 ≤ α₀) (hn : n + 1 ≤ C.k) {Zc : Finset (C.pi (n + 1) hn).Idx}
    (hZ : Z = (C.pi (n + 1) hn).unionSites Zc) {B : CoverBox} (hB0 : ∀ ν, 0 < B.len ν)
    (hB : ∀ ν, B.len ν ≤ 2 * C.M * C.L ^ n) (hBZ : ∀ z ∈ B.sites, ofs 0 z ∈ Z) :
    HasGaugeOn G (C.spacing 0) (U.extend 1).toConfig B.sites (C.spacing n)
      (2 * C.M * Br * α₀ / C.L) := by
  set σ : ℕ := (C.pi (n + 1) hn).side with hσdef
  have hσodd : Odd σ := (C.pi (n + 1) hn).odd_side
  have hσeq : σ = C.M * C.L ^ (n + 1) := C.pi_side hn
  have hσL : σ = C.L ^ (C.eM + (n + 1)) := by rw [hσeq, CubeSystem.M, ← pow_add]
  have hL3 := C.three_le_L
  set a : Fin 4 → ℤ := B.corner with ha
  set b : Fin 4 → ℤ := fun ν ↦ B.corner ν + B.len ν - 1 with hb
  have hab : ∀ ν, a ν ≤ b ν := fun ν ↦ by have := hB0 ν; simp only [ha, hb]; omega
  have hBσ : ∀ ν, B.len ν ≤ σ := fun ν ↦ (hB ν).trans <| by
    rw [hσeq, pow_succ, mul_comm (C.L ^ n), ← mul_assoc, mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
  have habσ : ∀ ν, b ν < a ν + σ := fun ν ↦ by
    have := hBσ ν; simp only [ha, hb]; omega
  have hsites : ∀ z : Fin 4 → ℤ, z ∈ B.sites ↔ ∀ ν, a ν ≤ z ν ∧ z ν ≤ b ν := fun z ↦
    forall_congr' fun ν ↦ and_congr_right fun _ ↦ by simp only [hb]; omega
  -- the image of the hull lies in `Z`
  have hhull : ∀ z ∈ (CoverBox.cubeHull σ a b).sites, ofs 0 z ∈ Z := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := CoverBox.exists_mem_arcIdx_eq_of_mem_cubeHull hσodd.pos hab hz
    have hwZ := hBZ w ((hsites w).2 hw)
    rw [hZ, CubeGrid.mem_unionSites] at hwZ ⊢
    have : (C.pi (n + 1) hn).cubeOf (ofs 0 z) = (C.pi (n + 1) hn).cubeOf (ofs 0 w) := by
      funext ν
      simp only [CubeGrid.cubeOf, ofs, Pi.add_apply, Pi.zero_apply, zero_add]
      rw [blockIdx_intCast (C.pi (n + 1) hn).side_mul_num hσodd,
        blockIdx_intCast (C.pi (n + 1) hn).side_mul_num hσodd, hwz ν]
    rwa [this]
  have hside := CoverBox.side_cubeHull_le hσodd.pos habσ
  have hside' : (CoverBox.cubeHull σ a b).side ≤ 20 * C.L * C.M * C.L ^ (n + 1) :=
    hside.trans <| by
      rw [hσeq, ← mul_assoc]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have h1 := h.box (CoverBox.cubeHull σ a b) (hσL ▸ CoverBox.isUnionOfCubes_cubeHull) hside' hhull
  have h2 := (h1.mono fun z hz ↦ CoverBox.subset_sites_cubeHull hσodd.pos ((hsites z).1 hz)).of_scale
    (q := (C.L : ℝ)⁻¹) (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ C.L)))
  rw [← spacing_eq_succ_mul_inv] at h2
  refine h2.mono_const ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ hBr) hα₀) (by positivity)
  have hsp : C.spacing 0 / C.spacing (n + 1) * (C.L : ℝ) ^ (n + 1) = 1 := by
    have hL0 : (C.L : ℝ) ≠ 0 := by exact_mod_cast C.L_pos.ne'
    rw [C.spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast,
      inv_mul_cancel₀ (pow_ne_zero _ hL0)]
  have hpos : 0 ≤ C.spacing 0 / C.spacing (n + 1) :=
    div_nonneg (C.spacing_pos 0).le (C.spacing_pos _).le
  calc ((CoverBox.cubeHull σ a b).side : ℝ) * C.spacing 0 / C.spacing (n + 1)
      = (CoverBox.cubeHull σ a b).side * (C.spacing 0 / C.spacing (n + 1)) := by ring
    _ ≤ ((2 * (C.M * C.L ^ (n + 1)) : ℕ) : ℝ) * (C.spacing 0 / C.spacing (n + 1)) :=
        mul_le_mul_of_nonneg_right (by rw [← hσeq]; exact_mod_cast hside) hpos
    _ = 2 * C.M * (C.spacing 0 / C.spacing (n + 1) * (C.L : ℝ) ^ (n + 1)) := by push_cast; ring
    _ = 2 * C.M := by rw [hsp, mul_one]

/-- **`lem:space-bounds`, the form** (`eq:space-bounds`): `a_n ‖A'‖_∞ ≤ α'₁ / L` on `Z`. -/
theorem IsPairSpaceConfigRep.form_le_step (h : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A')
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn Z) : C.spacing n * ‖A' b.1 b.2‖ ≤ α₁ / C.L := by
  rw [spacing_eq_succ_mul_inv, mul_right_comm, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (h.form_le b hb) (by positivity)

/-- **`lem:space-bounds`, the differences** (`eq:space-bounds`):
`a_n² ‖∇_U A'‖_∞ ≤ α'₁ / L` on `Z`. -/
theorem IsPairSpaceConfigRep.grad_le_step (h : IsPairSpaceConfigRep C G Br (n + 1) α₀ α₁ q U A')
    {x : Site C.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ Z) :
    C.spacing n ^ 2 * ‖Dfw (C.spacing 0 : ℂ) (U.extend 1).toConfig μ (A' ν) x‖ ≤ α₁ / C.L := by
  have h1 := h.grad_le x μ ν hx
  have hα₁ : 0 ≤ α₁ := le_trans (by positivity) h1
  have hL : (C.L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast C.L_pos)
  have hL0 : 0 ≤ (C.L : ℝ)⁻¹ := by positivity
  rw [spacing_eq_succ_mul_inv, mul_pow, mul_right_comm, div_eq_mul_inv]
  calc _ ≤ α₁ * (C.L : ℝ)⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ α₁ * (C.L : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_of_le_one_left hL0 hL) hα₁

/-- **`lem:space-bounds`, the second entry**: the five numbers of the forms of `𝐉`, formed at the
scale `n` on a set `Y ⊆ Z`, are at most `γ₀ / L²`. -/
theorem IsPairSpaceRep.size_step (h : IsPairSpaceRep C G βd Br (n + 1) α₀ α₁ γ₀ q U A')
    (hγ : 0 ≤ γ₀) (hβ : 0 ≤ βd) {Y : Finset (Site C.size)} (hY : Y ⊆ Z) :
    HasDivergenceSize G C.toScales (U.extend 1).toConfig Y n βd (γ₀ / C.L ^ 2)
      fun b ↦ q.J ⟨b, bondsIn_mono hY b.2⟩ := by
  have h1 := (h.size.of_scale_le (Nat.le_succ n) hγ hβ).restrict hY
  have h2 : (C.spacing n / C.spacing (n + 1)) ^ 2 * γ₀ = γ₀ / C.L ^ 2 := by
    rw [spacing_eq_succ_mul_inv, mul_div_cancel_left₀ _ (C.spacing_pos (n + 1)).ne', inv_pow,
      inv_mul_eq_div]
  rwa [h2] at h1

end Space

end WilsonLoop

end CoreLean

end
