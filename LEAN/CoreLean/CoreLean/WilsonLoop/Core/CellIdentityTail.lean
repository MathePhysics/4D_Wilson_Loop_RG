module

public import CoreLean.WilsonLoop.Core.CellEnergyForm
public import CoreLean.WilsonLoop.Core.CellSumBounds
public import CoreLean.WilsonLoop.Core.SmoothPairSpace
public import CoreLean.WilsonLoop.Core.LinearSizeDiameter

/-!
# The affine Hessian tail on one torus

Supplement `lem:cell-identity`(i), for the domains of Core `eq:cell-energy`.
On the torus the affine coordinate differences are read in the half-side cube
about the cell. The mixed Cauchy bound on the chart with zero second entry
and Core `eq:domain-sum-tail` give an absolute sum with one unit of decay lost.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

/-- The polynomial cost of affine variations uses one unit of exponential decay
(Supplement `lem:cell-identity`(i) and `lem:affine-two-runs`). -/
theorem Real.two_add_sq_le_four_mul_exp {d : ℝ} (hd : 0 ≤ d) :
    (2 + d) ^ 2 ≤ 4 * Real.exp d := by
  calc
    _ ≤ (2 * Real.exp (d / 2)) ^ 2 := by
      gcongr
      linarith [Real.add_one_le_exp (d / 2)]
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; norm_num; ring

namespace CoreLean.WilsonLoop.RegularFamily

open RetainedSmallField Blocks

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section

variable {n : ℕ} [NeZero n] {π c : CubeGrid n}

/-- Supplement `lem:cell-identity`(i). The mixed version of `affineForm` in the
free pair chart. The current has zero tangent here by `hessLin_constCurvatureForm`. -/
def mixedAffineForm (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ)
    (o : Site n) (F F' : Fin 4 → Fin 4 → Mat) (X : Finset π.Idx) (z : c.Idx) : ℂ :=
  fderiv ℂ (fderiv ℂ (fun v : NearForms n hG ↦ E X (nearChart hG a (π.unionSites X) v) z))
    0 (toNearForms hG (constCurvatureForm a o F, 0))
      (toNearForms hG (constCurvatureForm a o F', 0))

/-- The diagonal is the affine Hessian of Core `lem:cell-energy`. -/
@[simp] theorem mixedAffineForm_self (E : RegularFamily N π c) (hG : G.LieInput)
    (a : ℝ) (o : Site n) (F : Fin 4 → Fin 4 → Mat) (X : Finset π.Idx) (z : c.Idx) :
    E.mixedAffineForm hG a o F F X z = E.affineForm hG a o F X z := rfl

end

variable {C : CubeSystem} {j : ℕ} {hj : j ≤ C.k}

/-- **The size of the affine field of constant curvature** (Supplement, the proof of
`lem:cell-identity`(i)): on a domain `X` through the cell `b`, in the cube of half the side of the
torus about it, the field `L^F` about a site of the cell has the size `2 (d(X) + 4) M a_j² |F|`. -/
theorem isNearSize_constCurvatureForm_affine (hG : G.LieInput)
    (h32 : 32 * (C.pi j hj).side ≤ C.size)
    {b : (C.pi j hj).Idx} {o : Site C.size} (ho : o ∈ (C.pi j hj).sites b)
    {X : Finset (C.pi j hj).Idx} (hX : Cubes.IsConn X) (hb : b ∈ X)
    (hQ : (C.pi j hj).unionSites X ⊆ siteBox ((C.pi j hj).centre b) (C.size / 4))
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ μ ν, F μ ν ∈ G.lieC) (β : ℝ) :
    IsNearSize G C.toScales ((C.pi j hj).unionSites X) j β
      (2 * (((C.pi j hj).linSize X + 4) * C.M) * (C.spacing j ^ 2 * ‖F‖))
      (constCurvatureForm (C.spacing 0) o F, 0) := by
  let π := C.pi j hj
  let d := π.linSize X
  have hd : 0 ≤ d := π.linSize_nonneg X
  have hM : 1 ≤ (C.M : ℝ) := by exact_mod_cast Nat.one_le_pow C.eM C.L C.L_pos
  have hdist : dinf (π.centre b) o ≤ π.side := by
    rw [dinf_comm]
    exact (mem_siteBox.mp (CubeGrid.sites_subset_siteBox b ho)).trans (by unfold π; omega)
  refine isNearSize_constCurvatureForm_of_box (S := C.toScales)
    (R := C.size / 4 + π.side) (R' := (⌈d⌉₊ + 2) * π.side + π.side) hG hF
    (fun μ ν ↦ mul_le_mul_of_nonneg_left
      ((norm_le_pi_norm (F μ) ν).trans (norm_le_pi_norm F μ)) (sq_nonneg _))
    (fun x hx ↦ (dinf_triangle x (π.centre b) o).trans
      (Nat.add_le_add (mem_siteBox.mp (hQ hx)) hdist))
    (by have := (C.pi j hj).side_pos; unfold π; omega)
    (fun x hx ↦ (dinf_triangle x (π.centre b) o).trans (Nat.add_le_add
      (mem_siteBox.mp (CubeGrid.unionSites_subset_siteBox_centre hX (Nat.le_ceil _) hb hx))
      hdist)) (one_le_mul_of_one_le_of_one_le (by linarith) hM) ?_ β
  unfold π
  rw [CubeSystem.pi_side]
  push_cast
  have he := Nat.ceil_lt_add_one hd
  convert mul_le_mul_of_nonneg_right (show (⌈d⌉₊ : ℝ) + 3 ≤ d + 4 by linarith)
    (show 0 ≤ (C.M : ℝ) * C.L ^ j by positivity) using 1 <;> unfold d π <;> ring

/-- **The size of the affine fields against the decay of the terms** (Supplement, the proof of
`lem:cell-identity`(i)): the square of `d + 4` costs one unit of the rate `κ`. -/
theorem affine_decay_le {d M E a f g ρ κ : ℝ} (hd : 0 ≤ d) (hE : 0 ≤ E)
    (hf : 0 ≤ f) (hg : 0 ≤ g) :
    16 * (E * Real.exp (-κ * d)) * ((2 * ((d + 4) * M) * (a ^ 2 * f)) *
      (2 * ((d + 4) * M) * (a ^ 2 * g)) / ρ ^ 2) ≤
      1024 * ρ⁻¹ ^ 2 * E * M ^ 2 * a ^ 4 * f * g * Real.exp (-(κ - 1) * d) := by
  have h : (d + 4) ^ 2 ≤ 16 * Real.exp d := by
    nlinarith [Real.two_add_sq_le_four_mul_exp hd]
  rw [show -(κ - 1) * d = -κ * d + d by ring, Real.exp_add]
  convert mul_le_mul_of_nonneg_left h
    (show 0 ≤ 64 * ρ⁻¹ ^ 2 * E * M ^ 2 * a ^ 4 * f * g * Real.exp (-κ * d) by
      positivity) using 1 <;> ring

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- Supplement `lem:cell-identity`(i), on one torus. The inverse chart radius
`K₀` is uniform in the step, block size and torus. Sum over any collection of
domains in the coordinate cube of Core `lem:cell-energy` through the base cell. -/
theorem exists_sum_norm_mixedAffineForm_le {L : ℕ} (hL : 28 ≤ L)
    {P₀ : DerivedConstants G.lieInput_of_compactSpace L} (hP₀ : P₀.Good)
    {α₀ α₁ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) :
    ∃ K₀ > (0 : ℝ), ∀ {C : CubeSystem} (P : PairSpaceParams N C G), C.L = L →
      P.setting.consts.SameNumbers P₀ → ∀ {j : ℕ} (hj : j + 1 ≤ C.k),
      32 * (C.pi (j + 1) hj).side ≤ C.size → ∀ {E₀ κ : ℝ}, kappaC + 1 ≤ κ →
      ∀ {E : RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj)},
      E.IsRegular G (fun X ↦ pairSpace P (j + 1) ((C.pi (j + 1) hj).unionSites X) α₀ α₁ α₀) E₀ κ →
      ∀ (b : (C.pi (j + 1) hj).Idx) (o : Site C.size), o ∈ (C.pi (j + 1) hj).sites b →
      ∀ (F F' : Fin 4 → Fin 4 → Mat), (∀ μ ν, F μ ν ∈ G.lieC) →
      (∀ μ ν, F' μ ν ∈ G.lieC) → ∀ (D : ℝ) (s : Finset (Finset (C.pi (j + 1) hj).Idx)),
      (∀ X ∈ s, Cubes.IsConn X ∧ b ∈ X ∧ D ≤ (C.pi (j + 1) hj).linSize X ∧
        (C.pi (j + 1) hj).unionSites X ⊆ siteBox ((C.pi (j + 1) hj).centre b) (C.size / 4)) →
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn ((C.pi (j + 1) hj).sites b), ∑ X ∈ s,
        ‖E.mixedAffineForm P.setting.hG (C.spacing 0) o F F' X z‖ ≤
        1024 * PolymerGrid.D7 * K₀ ^ 2 * E₀ * C.M ^ 6 *
          Real.exp (-(κ - kappaC - 1) * D) * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F'‖ := by
  obtain ⟨ρ, hρ, hm⟩ := exists_mem_pairSpace_of_isFieldOfSize hL hP₀ hα₀ hα₁
  refine ⟨ρ⁻¹, by positivity, ?_⟩
  intro C P e hP j hj h32 E₀ κ hκ E hE b o ho F F' hF hF' D s hs
  let π := C.pi (j + 1) hj
  let c := C.cells (j + 1) hj
  have hE₀ := hE.nonneg fun _ ↦ ⟨_, PairOn.trivial_mem_pairSpace hα₀.le hα₁.le hα₀.le⟩
  have hmem (X : Finset π.Idx) {v : Form1 N C.size × Form1 N C.size}
      (hv : IsNearSize G C.toScales (π.unionSites X) (j + 1) P.βd ρ v) :
      nearPair (C.spacing 0) (π.unionSites X) v.1 v.2 ∈
        pairSpace P (j + 1) (π.unionSites X) α₀ α₁ α₀ :=
    hm P e hP hj (fun i _ ↦ hv.fst_mem i.1 i.2) (fun _ ↦ rfl)
      hv.field (fun i ↦ hv.snd_mem i.val.1 i.val.2) hv.entry
  let A := 1024 * ρ⁻¹ ^ 2 * E₀ * (C.M : ℝ) ^ 2 * C.spacing (j + 1) ^ 4 * ‖F‖ * ‖F'‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hsum (z : c.Idx) (hz : z ∈ c.pointsIn (π.sites b)) :
      ∑ X ∈ s, ‖E.mixedAffineForm P.setting.hG (C.spacing 0) o F F' X z‖ ≤
        A * Real.exp (-((κ - 1 - kappaC) * D)) * PolymerGrid.D7 := by
    let R (X) := (↑‖E.mixedAffineForm P.setting.hG (C.spacing 0) o F F' X z‖ : ℂ)
    have h := CubeGrid.norm_sum_domains_le (π := π) (κ := κ - 1) (D := D) (by linarith)
      hA b (s := s) (fun X hx ↦ ⟨(hs X hx).1, (hs X hx).2.1⟩) (fun X hx ↦ (hs X hx).2.2.1) R
    suffices ht : ∀ X ∈ s, ‖R X‖ ≤ A * Real.exp (-(κ - 1) * π.linSize X) by
      simpa [R, ← Complex.ofReal_sum, abs_of_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)]
        using h ht
    intro X hx
    obtain ⟨hX, hb, -, hQ⟩ := hs X hx
    have hz' : z ∈ c.pointsIn (π.unionSites X) := by
      rw [CubeGrid.mem_pointsIn, CubeGrid.mem_unionSites, CubeGrid.mem_sites.mp
        (CubeGrid.mem_pointsIn.mp hz)]
      exact hb
    have hd := π.linSize_nonneg X
    have hM : 0 < (C.M : ℝ) := by exact_mod_cast pow_pos C.L_pos C.eM
    have ha := C.spacing_pos (j + 1)
    simp only [R, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    by_cases hf : F = 0
    · simp [hf, mixedAffineForm, A, Prod.mk_zero_zero]
    by_cases hf' : F' = 0
    · simp [hf', mixedAffineForm, A, Prod.mk_zero_zero]
    have hf₁ := norm_pos_iff.mpr hf
    have hf₂ := norm_pos_iff.mpr hf'
    refine (hE.norm_secondForm_le_of_isNearSize_of_isNearSize (Cubes.mem_domains.mpr hX)
      hz' hρ (hmem X) (by positivity) (by positivity)
      (isNearSize_constCurvatureForm_affine P.setting.hG h32 ho hX hb hQ hF _)
      (isNearSize_constCurvatureForm_affine P.setting.hG h32 ho hX hb hQ hF' _)).trans ?_
    exact affine_decay_le hd hE₀ hf₁.le hf₂.le
  refine (sum_le_card_nsmul _ _ _ hsum).trans_eq ?_
  rw [CubeSystem.card_pointsIn_pi hj, nsmul_eq_mul, Nat.cast_pow,
    show κ - 1 - kappaC = κ - kappaC - 1 by ring, neg_mul]
  unfold A
  ring

end CoreLean.WilsonLoop.RegularFamily
