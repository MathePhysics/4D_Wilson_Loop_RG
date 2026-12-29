module

public import CoreLean.RetainedLandauBoxStencil
public import CoreLean.WilsonLoop.Core.BoxFrames
public import CoreLean.WilsonLoop.Core.CoverGridBox

/-!
# The gauge of a cube of the covering space on the torus

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:box-gauge`: the gauge of a cube is obtained
on the covering space, by `thm:minimiser`(iv), and read on the torus.  This file carries a gauge
transformation and a form with the bounds of `eq:minimiser-regularity` and `eq:minimiser-holder`
from a set of the covering space to a cube `□ = box x₀ q` of the torus, as an `IsBoxFrame`, in a
smaller unit `a_n ≤ a_j`.  The side `q` satisfies `q + L^n ≤ ℓ_𝕋/a₀`: then two sites of the cube at
a distance of at most `a_n` have this distance on the covering space.

## Main definitions

* `cubeLift x₀`: the lift of the sites of a cube with the least corner `x₀` to the covering space.
* `IsCoverGauge`: a gauge on a set of the covering space with the bounds of `eq:cube-landau`, in the
  unit `a_j` with a constant `K`.

## Main statements

* `IsCoverGauge.norm_le`, `IsCoverGauge.unitNorm_le`, `IsCoverGauge.norm_Ds2_D1_le`: the bounds of
  `eq:box-gauge` on the torus in a unit `a_n ≤ a_j`.
* `IsCoverGauge.isBoxFrame`: the frame on the torus, with a Hölder bound.

## References

* Core, `lem:box-gauge`, `eq:box-gauge`, `eq:box-gauge-holder`, `prop:second-configuration` (b).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa LatticePaths RelativeAverage RetainedGauge Transports

section Lift

variable {m : ℕ} [NeZero m]

/-- The lift of the torus to the cube of the covering space of side `m` with the least corner
`x₀`, whose coordinates are those in `[0, m)`. -/
def cubeLift (x₀ x : Site m) : Fin 4 → ℤ := fun μ ↦ ((x₀ μ).val : ℤ) + ((x μ - x₀ μ).val : ℤ)

theorem ofs_cubeLift (x₀ x : Site m) : ofs 0 (cubeLift x₀ x) = x := by
  funext μ
  simp [ofs, cubeLift]

theorem cubeLift_mem {x₀ x : Site m} {q : ℕ} (hx : x ∈ Cubes.box x₀ fun _ ↦ q) (μ : Fin 4) :
    ((x₀ μ).val : ℤ) ≤ cubeLift x₀ x μ ∧ cubeLift x₀ x μ < (x₀ μ).val + q := by
  have := Cubes.mem_arc.1 (Cubes.mem_box.1 hx μ)
  simp only [cubeLift]
  omega

/-- The points of the cube of the covering space project into the cube of the torus. -/
theorem ofs_mem_box {x₀ : Site m} {q : ℕ} {z : Fin 4 → ℤ}
    (hz : ∀ i, ((x₀ i).val : ℤ) ≤ z i ∧ z i < (x₀ i).val + q) :
    ofs 0 z ∈ Cubes.box x₀ fun _ ↦ q := by
  refine Cubes.mem_box.2 fun μ ↦ Cubes.mem_arc.2 ?_
  obtain ⟨h₁, h₂⟩ := hz μ
  obtain ⟨t, ht⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h₁)
  have e : ofs 0 z μ - x₀ μ = ((t : ℕ) : ZMod m) := by
    have : z μ = (x₀ μ).val + t := by linarith
    simp [ofs, this]
  rw [e, ZMod.val_natCast]
  exact (Nat.mod_le _ _).trans_lt (by omega)

/-- A bond of a cube which is smaller than the torus lifts to a bond. -/
theorem cubeLift_add_unit {x₀ x : Site m} {q : ℕ} (hq : q < m)
    (hx : x ∈ Cubes.box x₀ fun _ ↦ q) (ν : Fin 4) :
    cubeLift x₀ (x + unit m ν) = cubeLift x₀ x + Pi.single ν 1 := by
  funext μ
  have hv := Cubes.mem_arc.1 (Cubes.mem_box.1 hx μ)
  by_cases h : μ = ν
  · subst h
    have hm : Fact (1 < m) := ⟨by omega⟩
    have e : x μ + 1 - x₀ μ = (x μ - x₀ μ) + 1 := by ring
    simp only [cubeLift, unit, Pi.add_apply, Pi.single_eq_same, e]
    rw [ZMod.val_add_of_lt (by rw [ZMod.val_one]; omega), ZMod.val_one]
    push_cast
    ring
  · simp [cubeLift, unit, h]

/-- **The distance of two sites of a cube** on the torus is the one on the covering space, if it
is at most `d` and the side of the cube is at most `m - d`. -/
theorem sum_natAbs_cubeLift_sub {x₀ x z : Site m} {q d : ℕ} (hq : q + d ≤ m)
    (hx : x ∈ Cubes.box x₀ fun _ ↦ q) (hz : z ∈ Cubes.box x₀ fun _ ↦ q) (hd : d1 x z ≤ d) :
    ∑ μ, (cubeLift x₀ x μ - cubeLift x₀ z μ).natAbs = d1 x z := by
  refine sum_congr rfl fun μ _ ↦ ?_
  have hc := (cd_le_d1 x z μ).trans hd
  have h₁ := cubeLift_mem hx μ
  have h₂ := cubeLift_mem hz μ
  have e : ((cubeLift x₀ x μ - cubeLift x₀ z μ : ℤ) : ZMod m) = x μ - z μ := by
    rw [Int.cast_sub]
    exact congrArg₂ (· - ·) (by simpa [ofs] using congrFun (ofs_cubeLift x₀ x) μ)
      (by simpa [ofs] using congrFun (ofs_cubeLift x₀ z) μ)
  rw [cd] at hc ⊢
  congr 1
  have e' : ((cubeLift x₀ x μ - cubeLift x₀ z μ : ℤ) : ZMod m) =
      ((x μ - z μ).valMinAbs : ℤ) := by rw [e, ZMod.coe_valMinAbs]
  obtain ⟨s, hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e'
  rcases lt_trichotomy s 0 with h | rfl | h
  · have : (m : ℤ) * s ≤ -m := by nlinarith
    omega
  · omega
  · have : (m : ℤ) ≤ m * s := by nlinarith
    omega

end Lift

variable {N : ℕ} {S : Scales} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Differences

variable {m q : ℕ} [NeZero m] {x₀ x : Site m}
  (A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ) (a : ℂ)

/-- The first differences of a form of the covering space read on the torus. -/
theorem gradU_comp_cubeLift (hq : q < m) (hx : x ∈ Cubes.box x₀ fun _ ↦ q) (i : Fin 4 × Fin 4) :
    gradU a (1 : Config N m) (fun μ x ↦ A μ (cubeLift x₀ x)) i x =
      Dfw a (oneC : Config N 8) i.1 (coverStencil A (cubeLift x₀ x) i.2) 0 := by
  simp [gradU, Dfw, oneC, coverStencil_zero, coverStencil_unit, cubeLift_add_unit hq hx, coverUnit]

/-- `D*D A` of a form of the covering space read on the torus, at an inner bond of a cube. -/
theorem Ds2_D1_comp_cubeLift (hq : q < m) {μ : Fin 4}
    (hb : (μ, x) ∈ innerBondsIn (Cubes.box x₀ fun _ ↦ q)) :
    Ds2 a (1 : Config N m) (D1 a 1 fun μ x ↦ A μ (cubeLift x₀ x)) μ x =
      Ds2 a (oneC : Config N 8) (D1 a oneC (coverStencil A (cubeLift x₀ x))) μ 0 := by
  have hin := mem_innerBondsIn.1 hb
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs with hν
  · obtain ⟨h₁, h₂⟩ := hin ν hν
    have hx := (plaqCorners_subset_iff.1 h₁).1
    have hxν := (plaqCorners_subset_iff.1 h₂).1
    have e : cubeLift x₀ (x - unit _ ν) = cubeLift x₀ x - Pi.single ν 1 := by
      rw [eq_sub_iff_add_eq, ← cubeLift_add_unit hq hxν, sub_add_cancel]
    simp only [Dbw, Config.val, oneC, D1, Dfw, coverStencil_zero, coverStencil_unit, zero_add,
      zero_sub, coverStencil_minus_unit, coverStencil_minus_add, sub_add_cancel, neg_add_cancel,
      cubeLift_add_unit hq hx, cubeLift_add_unit hq hxν, e, coverUnit, Pi.one_apply]
  · rfl

end Differences

/-- **A gauge on a set of the covering space** (Core, `thm:minimiser`(iii), `eq:cube-landau`): the
gauge transformation `u` has its values in `G` on `P`, and `U^u = e^{ia₀A}` on the bonds of `P`,
with a form `A` with values in `𝔤` for which `a_j‖A‖`, `a_j²‖∇A‖`, `a_j³‖D*D A‖`, `a_j³‖ΔA‖` are at
most `K` on `P`. -/
structure IsCoverGauge (S : Scales) (G : GaugeGroup N) (j : ℕ) (K : ℝ) (P : Set CoverSite)
    (U : Config N S.size) (u : CoverSite → GLN) (A : Fin 4 → CoverSite → Mat) : Prop where
  gauge_mem : ∀ z ∈ P, u z ∈ G.carrier
  form_mem : ∀ i z, A i z ∈ G.lie
  gauge_eq : ∀ i z, z ∈ P → z + coverUnit i ∈ P →
    u z * U i (ofs 0 z) * (u (z + coverUnit i))⁻¹ =
      expU (Complex.I • ((S.spacing 0 : ℂ) • A i z))
  bounds : CoverGaugeBounds P (S.spacing 0) (S.spacing j) K A

namespace IsCoverGauge

variable {n j q : ℕ} {K : ℝ} {P : Set CoverSite} {U : Config N S.size}
  {u : CoverSite → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Fin 4 → CoverSite → Matrix (Fin N) (Fin N) ℂ} {x₀ x : Site S.size}

theorem K_nonneg (h : IsCoverGauge S G j K P U u A) {z : CoverSite} (hz : z ∈ P) : 0 ≤ K :=
  (mul_nonneg (S.spacing_pos j).le (norm_nonneg _)).trans (h.bounds 0 z hz).1

variable (h : IsCoverGauge S G j K P U u A) (hnj : n ≤ j)
  (hP : ∀ z : CoverSite, (∀ i, ((x₀ i).val : ℤ) ≤ z i ∧ z i < (x₀ i).val + q) → z ∈ P)

include h hnj

/-- `a_n‖A‖ ≤ K` on the cube (`eq:box-gauge`). -/
theorem norm_le {z : CoverSite} (hz : z ∈ P) (μ : Fin 4) : S.spacing n * ‖A μ z‖ ≤ K :=
  (mul_le_mul_of_nonneg_right (S.spacing_monotone hnj) (norm_nonneg _)).trans (h.bounds μ z hz).1

include hP

/-- `a_n‖A‖ + a_n²‖∇A‖ ≤ 2K` at the inner sites of the cube (`eq:box-gauge`). -/
theorem unitNorm_le (hq : q < S.size) (hx : IsInnerSite (Cubes.box x₀ fun _ ↦ q) x) :
    unitNorm 1 (fun μ x ↦ A μ (cubeLift x₀ x)) (S.spacing n) x ≤ 2 * K := by
  have hxΛ := (mem_bondsIn.1 (hx 0).1).1
  have hz : cubeLift x₀ x ∈ P := hP _ (cubeLift_mem hxΛ)
  have hK := h.K_nonneg hz
  have ha₀ := S.spacing_pos n
  have h₃ : S.spacing n * ‖fun μ ↦ A μ (cubeLift x₀ x)‖ ≤ K := by
    rw [← le_div_iff₀' ha₀]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦
      (le_div_iff₀' ha₀).2 (h.norm_le hnj hz μ)
  have h₄ : S.spacing n ^ 2 *
      ‖fun i ↦ gradU (S.spacing 0 : ℂ) 1 (fun μ x ↦ A μ (cubeLift x₀ x)) i x‖ ≤ K := by
    rw [← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (by positivity)).2 ?_
    rw [gradU_comp_cubeLift A _ hq hxΛ]
    refine le_trans ?_ ((h.bounds i.2 _ hz).2.1 i.1)
    gcongr
    exact S.spacing_monotone hnj
  exact (add_le_add h₃ h₄).trans_eq (two_mul K).symm

/-- `a_n³‖D*D A‖ ≤ K` on the inner bonds of the cube (`eq:box-gauge`). -/
theorem norm_Ds2_D1_le (hq : q < S.size) {b : Fin 4 × Site S.size}
    (hb : b ∈ innerBondsIn (Cubes.box x₀ fun _ ↦ q)) :
    S.spacing n ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) 1
      (D1 (S.spacing 0 : ℂ) 1 fun μ x ↦ A μ (cubeLift x₀ x)) b.1 b.2‖ ≤ K := by
  obtain ⟨μ, x⟩ := b
  obtain ⟨ν, hν⟩ := exists_ne μ
  have hxΛ := (plaqCorners_subset_iff.1 (mem_innerBondsIn.1 hb ν hν).1).1
  refine le_trans ?_ (h.bounds μ _ (hP _ (cubeLift_mem hxΛ))).2.2.1
  rw [Ds2_D1_comp_cubeLift A _ hq hb]
  have := S.spacing_pos n
  gcongr
  exact S.spacing_monotone hnj

/-- **A gauge of a cube of the covering space on the torus** (Core, `lem:box-gauge`, the end of the
proof: "since `a_n ≤ a_{j'}`, the quantities formed with `a_n` are not larger").  The cube of side
`q` with the least corner `x₀`, whose lift lies in `P`, has a frame in every unit `a_n ≤ a_j`, for
`q + L^n ≤ ℓ_𝕋/a₀`, if the first differences satisfy the Hölder bound `eq:minimiser-holder` on `P`
with the exponent `β` and the constant `K'`. -/
theorem isBoxFrame (hq : q + S.L ^ n ≤ S.size) {K' β t : ℝ} (hβ : 0 ≤ β)
    (hH : ∀ i ν x z, x ∈ P → z ∈ P →
      (∑ μ : Fin 4, (((x μ - z μ).natAbs : ℕ) : ℝ)) ≤ S.L ^ j →
      ‖Dfw (S.spacing 0 : ℂ) (oneC : Config N 8) ν (coverStencil A z i) 0 -
          Dfw (S.spacing 0 : ℂ) (oneC : Config N 8) ν (coverStencil A x i) 0‖ ≤
        K' / S.spacing j ^ 2 * ((∑ μ : Fin 4, (((x μ - z μ).natAbs : ℕ) : ℝ)) / S.L ^ j) ^ β)
    (hKt : 2 * K ≤ t) (hK' : 0 ≤ K') (hK't : K' ≤ t) :
    IsBoxFrame S G n β t (Cubes.box x₀ fun _ ↦ q) U (fun x ↦ u (cubeLift x₀ x))
      fun μ x ↦ A μ (cubeLift x₀ x) := by
  have hLn : 0 < S.L ^ n := pow_pos S.L_pos n
  have hqm : q < S.size := by omega
  have ha₀ := S.spacing_pos n
  have hz {x} (hx : x ∈ Cubes.box x₀ fun _ ↦ q) : cubeLift x₀ x ∈ P := hP _ (cubeLift_mem hx)
  refine ⟨fun x hx ↦ h.gauge_mem _ (hz hx), fun b _ ↦ h.form_mem _ _, fun b hb ↦ ?_,
    fun b hb ↦ ?_, fun x hx ↦ (h.unitNorm_le hnj hP hqm hx).trans hKt,
      fun x z γ hx hz₁ hγ hd ↦ ?_⟩
  · obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hb
    have hx'' := hz hx'
    rw [cubeLift_add_unit hqm hx] at hx''
    have := h.gauge_eq b.1 _ (hz hx) hx''
    rw [ofs_cubeLift, smul_smul] at this
    rw [Config.gauge, cubeLift_add_unit hqm hx]
    exact this
  · have hx := hz (mem_bondsIn.1 hb).1
    have := h.K_nonneg hx
    exact (h.norm_le hnj hx b.1).trans (by linarith)
  · have hxΛ := (mem_bondsIn.1 (hx 0).1).1
    have hzΛ := (mem_bondsIn.1 (hz₁ 0).1).1
    have hsum : (∑ μ : Fin 4, (((cubeLift x₀ x μ - cubeLift x₀ z μ).natAbs : ℕ) : ℝ)) =
        d1 x z := by exact_mod_cast sum_natAbs_cubeLift_sub hq hxΛ hzΛ hd
    have hdj : (d1 x z : ℝ) ≤ S.L ^ j := by
      exact_mod_cast hd.trans (Nat.pow_le_pow_right S.L_pos hnj)
    have hLnj : (S.L : ℝ) ^ n ≤ S.L ^ j :=
      pow_le_pow_right₀ (by exact_mod_cast S.L_pos) hnj
    have hLn' : (0 : ℝ) < S.L ^ n := by exact_mod_cast hLn
    have ht : 0 ≤ t := hK'.trans hK't
    have hsj := S.spacing_pos j
    have hj : (0 : ℝ) < S.spacing j ^ 2 := by positivity
    have hhol : (1 : Config N S.size).hol γ = 1 := hol_oneC γ
    rw [gradIncrement, hhol, ← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (by positivity)).2 ?_
    rw [Ad_one, gradU_comp_cubeLift A _ hqm hxΛ, gradU_comp_cubeLift A _ hqm hzΛ]
    have h₁ := hH i.2 i.1 _ _ (hz hxΛ) (hz hzΛ) (hsum.trans_le hdj)
    rw [hsum] at h₁
    calc _ ≤ S.spacing j ^ 2 * (K' / S.spacing j ^ 2 * ((d1 x z : ℝ) / S.L ^ j) ^ β) := by
          gcongr
          exact S.spacing_monotone hnj
      _ = K' * ((d1 x z : ℝ) / S.L ^ j) ^ β := by field_simp
      _ ≤ t * ((d1 x z : ℝ) / S.L ^ n) ^ β := by gcongr

end IsCoverGauge

end CoreLean.WilsonLoop
