module

public import CoreLean.ShortestExists
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular
public import CoreLean.WilsonLoop.Core.BoxTorusExtension
public import CoreLean.WilsonLoop.Core.LowerCells
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Core.UnitBound
public import CoreLean.WilsonLoop.Core.BoxFrameUnits

/-!
# The gauge of a cell in a regular configuration

Core `sec:regular-values`, “The gauge of the cell”: on the cube `Q_*(□)` of a cell of the layer
`i ≥ j + 2` a configuration of `𝔘_W(α)` is, in a gauge, the exponential of a small form with a
Hölder bound of its first differences.

## Main statements

* `Label.HasCurrentGauge`: the gauge of the cell with its bounds, and
  `Label.HasCurrentGauge.isSmoothPair`, the smooth pair of the current in it.
* `Label.exists_ball_subset_box`: a cube of the torus about `Q_*(□)`, whose neighbourhood of the
  width `M a_{i-1}` lies in `Ω_{i-1}`;
  `Label.exists_ball_subset_box_subset_siteBox` places it
  within the distance `2 M a_{i-1}` of the centre.
* `IsBoxFrame.hasCurrentGauge`: a gauge of `eq:box-gauge` on such a cube in the unit `a_{i-1}`
  is one of `Label.HasCurrentGauge`.
* `exists_hasCurrentGauge_of_mem_regularFields`: the gauge of the cell for the configurations of
  `𝔘_W(α)`, `α` small; `exists_hasCurrentGauge_of_mem_regularFields_domainSeq` is the statement for
  any sequence of domains about the cell.

## Implementation notes

* **The index of the cube.**  The Core chooses `i' ∈ {i, i + 1}` according to the distance of
  `Ω_{i+1}` from the cube.  Here `lem:box-gauge` (`exists_boxGauge_of_mem_regularFields`) is applied
  in the unit `a_{i-1}`: the neighbourhood of `Q_*(□)` lies in `Ω_{i-1}`, and the choice of the
  index is part of the proof of that theorem.  The bounds in the unit `a_i` follow with a factor of
  at most `L³`, which the smallness of `α` absorbs, so that `i' = i` always serves.
* **The exponent.**  The Hölder bound at the exponent `β_d` gives those at the exponents
  `β' ≤ β_d` with the same constant, so that `α` does not depend on `β'`.

## References

* Core `sec:regular-values`, “The gauge of the cell”; `lem:box-gauge`, `thm:minimiser`(iv).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths RelativeAverage RetainedSmallField Transports

variable {N : ℕ} {G : GaugeGroup N}

/-! ### The gauge -/

/-- The estimates from Core `thm:minimiser`(iv) on the restriction to `Q_*`, in the
unit `a_j`, with `h' = a_j / a_{i'}` for `i' = i` or `i+1`. The last estimate is
for the current in the same gauge (Core `lem:layer-gauges`). -/
def Label.HasCurrentGauge {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {j : ℕ} (hj : j ≤ C.k)
    (b : (C.pi j hj).Idx) (hG : G.LieInput) (U : Config N C.size) (t β' : ℝ) : Prop :=
  ∃ i' ∈ ({ℓ.cellLayer hj b, ℓ.cellLayer hj b + 1} : Set ℕ),
    ∃ (u : Site C.size → G.carrier) (A : Form1 N C.size),
    (∀ e ∈ bondsIn (ℓ.lowerCellCube hj b), A e.1 e.2 ∈ G.lieC) ∧
    (∀ e ∈ bondsIn (ℓ.lowerCellCube hj b), U.gauge (fun x ↦ u x) e.1 e.2 =
      expU ((Complex.I * C.spacing 0) • A e.1 e.2)) ∧
    (∀ e ∈ bondsIn (ℓ.lowerCellCube hj b), C.spacing j * ‖A e.1 e.2‖ ≤
      ((C.L : ℝ) ^ (i' - j))⁻¹ * t) ∧
    (∀ x μ ν, plaqCorners x μ ν ⊆ ℓ.lowerCellCube hj b →
      C.spacing j ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
        ((C.L : ℝ) ^ (i' - j))⁻¹ ^ 2 * t) ∧
    (∀ x x' μ ν, plaqCorners x μ ν ⊆ ℓ.lowerCellCube hj b →
      plaqCorners x' μ ν ⊆ ℓ.lowerCellCube hj b →
      C.spacing j ^ 2 *
          ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
        2 * ((C.L : ℝ) ^ (i' - j))⁻¹ ^ (2 + β') * t *
          ((d1 x x' : ℝ) / C.L ^ j) ^ β') ∧
    (∀ e ∈ innerBondsIn (ℓ.lowerCellCube hj b), C.spacing j ^ 3 *
      ‖current (C.spacing 0 : ℂ) hG (U.gauge fun x ↦ u x) e.1 e.2‖ ≤
        ((C.L : ℝ) ^ (i' - j))⁻¹ ^ 3 * t)

/-- **The near part** (Core `sec:regular-values`): take `K = ψ = 0` and
`p = J(U^u)`. Pass from `h' = a_j/a_{i'}` to `h = a_j/a_i` by monotonicity. -/
theorem Label.HasCurrentGauge.isSmoothPair [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {C : CubeSystem} {n j : ℕ} {ℓ : Label C n}
    {hj : j ≤ C.k} {b : (C.pi j hj).Idx} {hG : G.LieInput} {U : Config N C.size}
    {t βd β' : ℝ} (h : ℓ.HasCurrentGauge hj b hG U t β') (hU : LatticeKappa.IsGField G U)
    (ht : 0 ≤ t) (hβ : β' ∈ Set.Ioc 0 βd) :
    IsSmoothPair G j βd ((C.L : ℝ) ^ (ℓ.cellLayer hj b - j))⁻¹ t β'
      (PairOn.ofCurrent (C.spacing 0) hG (ℓ.lowerCellCube hj b) U) := by
  obtain ⟨i', hi, u, A, ha, he, hA, hg, hd, hJ⟩ := h
  have hi' : ℓ.cellLayer hj b ≤ i' := by
    rcases hi with rfl | h
    · exact le_rfl
    · exact (Nat.le_succ _).trans_eq (Set.mem_singleton_iff.1 h).symm
  have hL : 1 ≤ (C.L : ℝ) := by exact_mod_cast C.L_pos
  refine (isSmoothPair_ofCurrent (βd := βd) hG
    (fun μ x ↦ G.carrier_le_complexified (hU μ x)) u (by positivity) ht ha he hA hg hd hJ).mono
      (by positivity) ?_ ht le_rfl (hβ.1.le.trans hβ.2) hβ.1.le
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL (Nat.sub_le_sub_right hi' j))

/-! ### The change of the unit -/

/-- A bound in the unit `q a` is one in the unit `a` with the ratio `(L q)⁻¹`, at the price of
`L^m`. -/
private theorem pow_mul_le_of_pow_mul_le {a q l x K t : ℝ} (hq : 0 < q) (hl : 0 < l) (m : ℕ)
    (h : (q * a) ^ m * x ≤ K) (ht : l ^ m * K ≤ t) : a ^ m * x ≤ (l * q)⁻¹ ^ m * t := by
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc a ^ m * x * (l * q) ^ m = l ^ m * ((q * a) ^ m * x) := by ring
    _ ≤ l ^ m * K := by gcongr
    _ ≤ t := ht

/-! ### The cube about the cell -/

/-- **A ball of the maximum distance is a box** (Core `sec:notation`): the sites within the distance
`ρ` of `c` form a box of the torus of the side `2ρ + 1`, if this is less than the torus. -/
theorem exists_box_eq_siteBox {m : ℕ} [NeZero m] (c : Site m) {ρ : ℕ} (hρ : 2 * ρ + 1 < m) :
    ∃ x₀ : Site m, Cubes.box x₀ (fun _ ↦ 2 * ρ + 1) = siteBox c ρ := by
  refine ⟨(ballBox c ρ hρ).corner, Finset.Subset.antisymm (fun y hy ↦ ?_) fun x hx ↦
    Cubes.mem_box.2 fun μ ↦ Cubes.mem_arc.2 (Nat.lt_succ_of_le (val_sub_ballBox_corner_le hρ hx μ))⟩
  refine mem_siteBox_of_mem_ballBox hρ ⟨fun μ ↦ ((y μ - (ballBox c ρ hρ).corner μ).val : ℤ),
    fun μ ↦ ?_, ?_⟩
  · have h₁ := Cubes.mem_arc.1 (Cubes.mem_box.1 hy μ)
    simp only [Pi.zero_apply, ballBox] at h₁ ⊢
    omega
  · funext μ
    simp [ofs]

section Cube

variable {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}

/-- **The half side of `Q_*(□)`** (Core `lem:cell-smooth`, `sec:regular-values`): for a cell of a
layer `i ≥ j + 2` it is at most a quarter of `M a_{i-1}`. -/
theorem Label.four_mul_lowerCellCube_radius_le (hL : 16 ≤ C.L) (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    4 * ((ℓ.cellReach hj b + 2) * (C.pi j hj).side) ≤
      C.M * C.L ^ (ℓ.cellLayer hj b - 1) := by
  obtain ⟨e, he⟩ : ∃ e, ℓ.cellLayer hj b = j + 1 + e + 1 := ⟨ℓ.cellLayer hj b - (j + 2), by omega⟩
  have h₁ : 8 * ℓ.cellReach hj b ≤ C.L ^ (e + 1) := by
    rw [Label.cellReach, ite_eq_left hi, he, show j + 1 + e + 1 - j - 1 = e + 1 by omega]
    exact Nat.mul_div_le _ _
  have h₂ : 16 ≤ C.L ^ (e + 1) := hL.trans (Nat.le_self_pow (by omega) _)
  calc 4 * ((ℓ.cellReach hj b + 2) * (C.pi j hj).side)
      = (4 * ℓ.cellReach hj b + 8) * (C.M * C.L ^ j) := by rw [CubeSystem.pi_side]; ring
    _ ≤ C.L ^ (e + 1) * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
    _ = C.M * C.L ^ (ℓ.cellLayer hj b - 1) := by rw [he, Nat.add_sub_cancel]; ring

/-- **The neighbourhood of a cell in the next domain** (Core `eq:separation`): for a cell of a layer
`i ≥ j + 2` the sites within the distance `27 M a_{i-1}` of its centre lie in `Ω_{i-1}`. -/
theorem Label.siteBox_centre_subset_Ω_of_add_two_le (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    siteBox ((C.pi j hj).centre b) (27 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆
      ℓ.Ω (ℓ.cellLayer hj b - 1) := fun x hx ↦ by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  refine (ℓ.sep (ℓ.cellLayer hj b - 1) (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
    (show (C.pi j hj).centre b ∈ ℓ.Ω (ℓ.cellLayer hj b - 1 + 1) by
      rw [Nat.sub_add_cancel (by omega)]; exact Label.centre_mem_Ω_cellLayer)
    ((mem_siteBox.1 hx).trans (by rw [mul_assoc]; omega))

/-- **The cube about `Q_*(□)`** (Core `sec:regular-values`, “The gauge of the cell”): for a cell of
a layer `i ≥ j + 2` the sites within the distance `2` of `Q_*(□)` lie in a cube of the torus of a
side of at most `104 M a_{i-1}`, smaller than the torus by `a_{i-1}`, whose neighbourhood of the
width `M a_{i-1}` lies within the distance `2 M a_{i-1}` of the centre of the cell. -/
theorem Label.exists_ball_subset_box_subset_siteBox (hL : 16 ≤ C.L)
    (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    ∃ (x₀ : Site C.size) (q : ℕ), 0 < q ∧ q ≤ 104 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ∧
      q + C.L ^ (ℓ.cellLayer hj b - 1) ≤ C.size ∧
      siteBox ((C.pi j hj).centre b) ((ℓ.cellReach hj b + 2) * (C.pi j hj).side + 2) ⊆
        Cubes.box x₀ (fun _ ↦ q) ∧
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ⊆
        siteBox ((C.pi j hj).centre b) (2 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) := by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hnk := ℓ.ord_le
  have hρP := ℓ.four_mul_lowerCellCube_radius_le hL hi
  obtain ⟨e, he⟩ : ∃ e, ℓ.cellLayer hj b = j + 1 + e + 1 := ⟨ℓ.cellLayer hj b - (j + 2), by omega⟩
  rw [he, Nat.add_sub_cancel] at hρP ⊢
  set P := C.L ^ (j + 1 + e) with hP
  set ρ := (ℓ.cellReach hj b + 2) * (C.pi j hj).side with hρ
  have hPL : 16 ≤ P := hL.trans (Nat.le_self_pow (by omega) _)
  have hM : 16 ≤ C.M := hL.trans (Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _)
  -- the half side of `Q_*(□)` is at most `M a_{i-1} / 4`
  have hD : 4 * ρ ≤ C.M * P := hρP
  have hsize : 2 * (C.M * P) ≤ C.size := by
    change 2 * (C.L ^ C.eM * C.L ^ (j + 1 + e)) ≤ 2 * C.L ^ (C.mT + C.k)
    rw [← pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (by have := C.eM_le_mT; omega))
  have hMP : 16 * P ≤ C.M * P := Nat.mul_le_mul_right _ hM
  have hlt : 2 * (ρ + 2) + 1 < C.size := by omega
  obtain ⟨x₀, hx₀⟩ := exists_box_eq_siteBox ((C.pi j hj).centre b) hlt
  refine ⟨x₀, 2 * (ρ + 2) + 1, by omega, by omega, by omega, hx₀.ge, fun x hx ↦ ?_⟩
  rw [hx₀] at hx
  obtain ⟨y, hy', hxy⟩ := mem_siteNbhd.1 hx
  have h₁ := mem_siteBox.1 hy'
  exact mem_siteBox.2 ((dinf_triangle x y _).trans (by omega))

/-- **The cube about `Q_*(□)`** (Core `sec:regular-values`, “The gauge of the cell”): for a cell of
a layer `i ≥ j + 2` the sites within the distance `2` of `Q_*(□)` lie in a cube of the torus of a
side of at most `104 M a_{i-1}`, smaller than the torus by `a_{i-1}`, whose neighbourhood of the
width `M a_{i-1}` lies in `Ω_{i-1}`. -/
theorem Label.exists_ball_subset_box (hL : 16 ≤ C.L) (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    ∃ (x₀ : Site C.size) (q : ℕ), 0 < q ∧ q ≤ 104 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ∧
      q + C.L ^ (ℓ.cellLayer hj b - 1) ≤ C.size ∧
      siteBox ((C.pi j hj).centre b) ((ℓ.cellReach hj b + 2) * (C.pi j hj).side + 2) ⊆
        Cubes.box x₀ (fun _ ↦ q) ∧
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (C.M * C.L ^ (ℓ.cellLayer hj b - 1)) ⊆
        ℓ.Ω (ℓ.cellLayer hj b - 1) := by
  obtain ⟨x₀, q, h₁, h₂, h₃, h₄, h₅⟩ := ℓ.exists_ball_subset_box_subset_siteBox hL hi
  exact ⟨x₀, q, h₁, h₂, h₃, h₄, h₅.trans ((siteBox_mono _ (Nat.mul_le_mul_right _
    (by norm_num))).trans (Label.siteBox_centre_subset_Ω_of_add_two_le hi))⟩

end Cube

/-! ### The gauge of the cell -/

/-- **A gauge of the box is a gauge of the cell** (Core `sec:regular-values`, “The gauge of the
cell”): on a set which contains the sites within the distance `2` of `Q_*(□)`, a gauge with the
bounds `eq:box-gauge`, `eq:box-gauge-holder` in the unit `a_{i-1}`, with constants `K` at the
exponent `β_d`, gives `Label.HasCurrentGauge` with `i' = i` for the exponents `β' ≤ β_d`, if
`L³ K ≤ t` and the current of `U` is bounded by `K` in the same unit. -/
theorem IsBoxFrame.hasCurrentGauge {C : CubeSystem} {n j : ℕ} {ℓ : Label C n} {hj : j ≤ C.k}
    {b : (C.pi j hj).Idx} (hi : j + 2 ≤ ℓ.cellLayer hj b) {Λ : Finset (Site C.size)}
    (hΛ : siteBox ((C.pi j hj).centre b) ((ℓ.cellReach hj b + 2) * (C.pi j hj).side + 2) ⊆ Λ)
    {U : Config N C.size} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N C.size}
    {K βd t : ℝ} (hK : 0 ≤ K)
    (h : IsBoxFrame C.toScales G (ℓ.cellLayer hj b - 1) βd K Λ U v A) (hG : G.LieInput)
    (hJ : ∀ e ∈ innerBondsIn (ℓ.lowerCellCube hj b), C.spacing (ℓ.cellLayer hj b - 1) ^ 3 *
      ‖current (C.spacing 0 : ℂ) hG U e.1 e.2‖ ≤ K)
    (ht : (C.L : ℝ) ^ 3 * K ≤ t) {β' : ℝ} (hβ : β' ∈ Set.Ioc 0 βd) (hβ₁ : β' ≤ 1) :
    ℓ.HasCurrentGauge hj b hG U t β' := by
  classical
  obtain ⟨e, he⟩ : ∃ e, ℓ.cellLayer hj b = j + 1 + e + 1 := ⟨ℓ.cellLayer hj b - (j + 2), by omega⟩
  rw [he, Nat.add_sub_cancel] at h hJ
  set q : ℝ := (C.L : ℝ) ^ (e + 1) with hq
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hL₀ : (0 : ℝ) < C.L := zero_lt_one.trans_le hL
  have hq₀ : 0 < q := by positivity
  have hs : C.spacing (j + 1 + e) = q * C.spacing j := by
    rw [← div_eq_iff (C.spacing_pos j).ne', C.spacing_div_spacing, hq, ← zpow_natCast]
    congr 1
    push_cast
    ring
  have hexp : (C.L : ℝ) ^ (ℓ.cellLayer hj b - j) = C.L * q := by
    rw [he, hq, show j + 1 + e + 1 - j = (e + 1) + 1 by omega, pow_succ']
  have hK₁ (m : ℕ) (hm : m ≤ 3) : (C.L : ℝ) ^ m * K ≤ t :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hm) hK).trans ht
  have hsub : ℓ.lowerCellCube hj b ⊆ Λ := (siteBox_mono _ (Nat.le_add_right _ 2)).trans hΛ
  have hin {x} (hx : x ∈ ℓ.lowerCellCube hj b) : IsInnerSite Λ x :=
    isInnerSite_of_forall_dinf_le (fun z hz ↦ hΛ (mem_siteBox.2 (by rwa [dinf_comm])))
      (by rw [dinf_comm]; exact mem_siteBox.1 hx)
  let u : Site C.size → G.carrier := fun x ↦
    if hx : x ∈ Λ then ⟨v x, h.gauge_mem x hx⟩ else 1
  have hu {x} (hx : x ∈ Λ) : (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = v x := by
    simp only [u, dite_eq_left hx]
  have hgrad (x) (hx : x ∈ ℓ.lowerCellCube hj b) (μ ν : Fin 4) :
      C.spacing (j + 1 + e) ^ 2 * ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤ K := by
    have h₁ := h.unitNorm_le x (hin hx)
    have h₂ := norm_le_pi_norm (fun i ↦ gradU (C.spacing 0 : ℂ) 1 A i x) (μ, ν)
    have h₃ := (C.spacing_pos (j + 1 + e)).le
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans (le_trans ?_ h₁)
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨ℓ.cellLayer hj b, Or.inl rfl, u, A, fun e he ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_,
    fun x μ ν hx ↦ ?_, fun x x' μ ν hx hx' ↦ ?_, fun e he ↦ ?_⟩
  · exact (G.mem_lie_iff.1 (h.form_mem e (bondsIn_mono hsub he))).1
  · have he' := bondsIn_mono hsub he
    obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 he'
    rw [← h.gauge_eq e he', Config.gauge, Config.gauge, hu h₁, hu h₂]
  · have h₁ := h.norm_le e (bondsIn_mono hsub he)
    rw [hexp]
    simpa using pow_mul_le_of_pow_mul_le hq₀ hL₀ 1 (by rwa [pow_one, ← hs])
      (hK₁ 1 (by norm_num))
  · rw [hexp]
    exact pow_mul_le_of_pow_mul_le hq₀ hL₀ 2 (by
      rw [← hs]; exact hgrad x (hx (mem_plaqCorners_self x μ ν)) μ ν) (hK₁ 2 (by norm_num))
  · -- the increments in the unit `a_{i-1}`: near by the frame, far by the bounds of the values
    have hx₀ := hx (mem_plaqCorners_self x μ ν)
    have hx := hin hx₀
    have hx' := hx' (mem_plaqCorners_self x' μ ν)
    set P : ℝ := (C.L : ℝ) ^ (j + 1 + e) with hP
    have hP₀ : 0 < P := by positivity
    have hnear : (q * C.spacing j) ^ 2 *
        ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
          2 * K * ((d1 x x' : ℝ) / P) ^ β' := by
      rw [← hs]
      rcases le_total (d1 x x') (C.L ^ (j + 1 + e)) with hd | hd
      · obtain ⟨γ, hγ⟩ := exists_shortest x x'
        have h₁ := h.gradIncrement_le x x' γ hx (hin hx') hγ hd
        have h₂ : ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖ ≤
            gradIncrement 1 A x x' γ := by
          refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ (μ, ν))
          simp [gradU, Config.hol_one, Ad_one]
        have h₃ : ((d1 x x' : ℝ) / P) ^ βd ≤ ((d1 x x' : ℝ) / P) ^ β' :=
          Scales.div_L_pow_rpow_le (S := C.toScales) le_rfl hβ.1.le hβ.2 hd
        calc _ ≤ C.spacing (j + 1 + e) ^ 2 * gradIncrement 1 A x x' γ := by gcongr
          _ ≤ K * ((d1 x x' : ℝ) / P) ^ βd := h₁
          _ ≤ K * ((d1 x x' : ℝ) / P) ^ β' := by gcongr
          _ ≤ 2 * K * ((d1 x x' : ℝ) / P) ^ β' := by
            gcongr
            linarith
      · have hcast : ((C.L ^ (j + 1 + e) : ℕ) : ℝ) = P := by push_cast; rfl
        have h₁ : (1 : ℝ) ≤ ((d1 x x' : ℝ) / P) ^ β' :=
          Real.one_le_rpow ((one_le_div hP₀).2 (hcast ▸ Nat.cast_le.2 hd)) hβ.1.le
        calc _ ≤ C.spacing (j + 1 + e) ^ 2 * (‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x'‖ +
              ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖) := by
              gcongr
              exact norm_sub_le _ _
          _ ≤ 2 * K := by
            rw [mul_add, two_mul]
            exact add_le_add (hgrad x' hx' μ ν) (hgrad x hx₀ μ ν)
          _ ≤ 2 * K * ((d1 x x' : ℝ) / P) ^ β' := le_mul_of_one_le_right (by positivity) h₁
    -- the change of the unit
    have hdiv : (d1 x x' : ℝ) / P = q⁻¹ * ((d1 x x' : ℝ) / (C.L : ℝ) ^ j) := by
      rw [hP, hq, add_assoc, add_comm 1 e, pow_add]
      field_simp
    have hpow : (C.L : ℝ) ^ (2 + β') * K ≤ t := by
      refine (mul_le_mul_of_nonneg_right ?_ hK).trans ht
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hL (by push_cast; linarith)
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity)] at hnear
    set D : ℝ := ((d1 x x' : ℝ) / (C.L : ℝ) ^ j) ^ β'
    have hD : 0 ≤ D := Real.rpow_nonneg (by positivity) _
    rw [hexp, mul_inv, Real.mul_rpow (by positivity) (by positivity)]
    have hLp : 0 < (C.L : ℝ) ^ (2 + β') := Real.rpow_pos_of_pos hL₀ _
    have hqp : q⁻¹ ^ (2 + β') = q⁻¹ ^ 2 * q⁻¹ ^ β' := by
      rw [Real.rpow_add (by positivity), Real.rpow_two]
    rw [hqp, Real.inv_rpow hL₀.le]
    calc _ = q⁻¹ ^ 2 * ((q * C.spacing j) ^ 2 *
          ‖Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x' - Dfw (C.spacing 0 : ℂ) 1 μ (A ν) x‖) := by
          field_simp
      _ ≤ q⁻¹ ^ 2 * (2 * K * (q⁻¹ ^ β' * D)) := by gcongr
      _ = 2 * (((C.L : ℝ) ^ (2 + β'))⁻¹ * (q⁻¹ ^ 2 * q⁻¹ ^ β')) *
          ((C.L : ℝ) ^ (2 + β') * K) * D := by field_simp
      _ ≤ _ := by gcongr
  · rw [hexp, current_gauge_of_mem_carrier _ hG U fun x ↦ (u x).2]
    refine pow_mul_le_of_pow_mul_le hq₀ hL₀ 3 ?_ (hK₁ 3 le_rfl)
    rw [← hs]
    refine le_trans (le_of_eq ?_) (hJ e he)
    congr 1
    exact SupportCont.opNorm_Ad_unitary (G.unitary _ (u _).2) _

/-- **The gauge of the cell in a configuration which is regular for any sequence** (Core
`sec:regular-values`, “The gauge of the cell”; `lem:box-gauge`, `thm:minimiser`(iv)): for a block
size `M = L^{eM}` which is not too small and every `t > 0` there is an `α > 0` with the following
property.  Let `{D_l}` be a sequence of domains with a block size of at least `M` and a separation
of at least `27`, which need not be the sequence of the label, and let `D_{i-1}` contain the sites
within the distance `2 M a_{i-1}` of the centre of a cell of a layer `i ≥ j + 2` of the label.
Then every configuration of `𝔘_W(α)` for this sequence, `W ⊇ D₁`, continued to the torus by any
field, has on `Q_*(□)` a gauge of `Label.HasCurrentGauge` with the constant `t`, for all exponents
`β' ≤ β_d`. -/
theorem exists_hasCurrentGauge_of_mem_regularFields_domainSeq [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] [NeZero N] (hG : G.LieInput) {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ α : ℝ, 0 < α ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k}
        {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
      ∀ {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (D : DomainSeq C.toScales e he R),
        C.eM ≤ e → 27 ≤ R → siteBox ((C.pi j hj).centre b)
          (2 * (C.M * C.L ^ (ℓ.cellLayer hj b - 1))) ⊆ D.Ω (ℓ.cellLayer hj b - 1) →
      ∀ {W : Finset (Site C.size)}, D.Ω 1 ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields D W hG α →
      ∀ B : GField G C.size, ∀ β' ∈ Set.Ioc 0 βd,
        ℓ.HasCurrentGauge hj b hG (U.extend B).toConfig t β' := by
  obtain ⟨m₀, c, B₀, B', hc, hB₀, hB', H⟩ :=
    exists_boxGauge_of_mem_regularFields (G := G) hG (L := L) (by omega)
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  -- the constant of the frame and of the current, in units of `α`
  set M : ℝ := (L : ℝ) ^ eM with hM
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hM₀ : 0 < M := by positivity
  have hB'₀ : 0 ≤ B' βd := hB₀.trans (hB' βd)
  set A₀ : ℝ := B' βd * M + 1 with hA₀
  have hA₀pos : 0 < A₀ := by positivity
  refine ⟨min (c / M) (t / (L ^ 3 * A₀)), by positivity, ?_⟩
  set α : ℝ := min (c / M) (t / (L ^ 3 * A₀)) with hα
  have hα₀ : 0 < α := by positivity
  intro C hCL hCe n ℓ j hj b hi e he R _ D heD hR hD W hW U hU B β' hβ
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have hnk := ℓ.ord_le
  obtain ⟨x₀, q, hq, hqM, hqS, hΛ, hΛB⟩ :=
    ℓ.exists_ball_subset_box_subset_siteBox (hCL ▸ hL) hi
  have hΛΩ := hΛB.trans hD
  have hCM : (C.M : ℝ) = M := by rw [hM, ← hCL, ← hCe]; exact Nat.cast_pow _ _
  have hΩW : D.Ω (ℓ.cellLayer hj b - 1) ⊆ W :=
    (D.Ω_anti (by omega : 1 ≤ ℓ.cellLayer hj b - 1)).trans hW
  obtain ⟨v, A, h⟩ := H (S := C.toScales) hCL D (M := C.M)
    (by rw [CubeSystem.M, hCL, hCe]; exact Nat.pow_le_pow_right (by omega) heM)
    (Nat.pow_le_pow_right C.L_pos heD) hR
    (by omega : ℓ.cellLayer hj b - 1 ≤ C.k) hq hqM hqS hW
    (subset_inter (hΛΩ.trans hΩW) hΛΩ) hα₀.le
    (by rw [hCM, ← le_div_iff₀' hM₀]; exact min_le_left _ _) hU
  have hΛW : Cubes.box x₀ (fun _ ↦ q) ⊆ W := (subset_siteNbhd _ _).trans (hΛΩ.trans hΩW)
  have hQ : ℓ.lowerCellCube hj b ⊆ Cubes.box x₀ fun _ ↦ q :=
    (siteBox_mono _ (Nat.le_add_right _ 2)).trans hΛ
  have hβd₀ : 0 < βd := hβ.1.trans_le hβ.2
  have hF := (h.isBoxFrame βd hβd₀ hβd).congr_field
    ((SupportField.eqOnBondsIn_extend 1 B U).mono hΛW)
  rw [hCM] at hF
  have hKF : B' βd * (M * α) ≤ A₀ * α := by rw [hA₀]; nlinarith
  refine IsBoxFrame.hasCurrentGauge hi hΛ (K := A₀ * α) (by positivity) (hF.mono_const hKF) hG
    (fun e he ↦ ?_) ?_ hβ (hβ.2.trans hβd.le)
  · have he₁ := mem_bondsIn.1 (innerBondsIn_subset_bondsIn _ he)
    have hQΩ := hQ.trans ((subset_siteNbhd _ _).trans hΛΩ)
    have hJ := (((mem_regularFields_iff_extend U B).1 hU).2 _ (by omega) e
      (innerBondsIn_mono (hQ.trans hΛW) he) (mem_bondsIn.2 ⟨hQΩ he₁.1, hQΩ he₁.2⟩))
    rw [le_div_iff₀' (pow_pos (C.spacing_pos _) 3)] at hJ
    refine hJ.trans (le_mul_of_one_le_left hα₀.le ?_)
    rw [hA₀]
    linarith [mul_nonneg hB'₀ hM₀.le]
  · rw [hCL, ← mul_assoc, ← le_div_iff₀' (by positivity)]
    exact min_le_right _ _

/-- **The gauge of the cell in a regular configuration** (Core `sec:regular-values`, “The gauge of
the cell”; `lem:box-gauge`, `thm:minimiser`(iv)): for a block size `M = L^{eM}` which is not too
small and every `t > 0` there is an `α > 0` such that on `Q_*(□)`, for a cell of a layer
`i ≥ j + 2`, every configuration of `𝔘_W(α)` with `W ⊇ Ω₁`, continued to the torus by any field,
has a gauge of `Label.HasCurrentGauge` with the constant `t`, for all exponents `β' ≤ β_d`. -/
theorem exists_hasCurrentGauge_of_mem_regularFields [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] [NeZero N] (hG : G.LieInput) {L : ℕ} (hL : 16 ≤ L) :
    ∃ m₀ : ℕ, ∀ {βd : ℝ}, βd < 1 → ∀ {t : ℝ}, 0 < t → ∀ {eM : ℕ}, m₀ ≤ eM → ∃ α : ℝ, 0 < α ∧
      ∀ {C : CubeSystem}, C.L = L → C.eM = eM → ∀ {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k}
        {b : (C.pi j hj).Idx}, j + 2 ≤ ℓ.cellLayer hj b →
      ∀ {W : Finset (Site C.size)}, ℓ.Ω 1 ⊆ W →
      ∀ {U : SupportField G W}, U ∈ regularFields ℓ.toDomainSeq W hG α →
      ∀ B : GField G C.size, ∀ β' ∈ Set.Ioc 0 βd,
        ℓ.HasCurrentGauge hj b hG (U.extend B).toConfig t β' := by
  obtain ⟨m₀, H⟩ := exists_hasCurrentGauge_of_mem_regularFields_domainSeq (G := G) hG hL
  refine ⟨m₀, fun {βd} hβd {t} ht {eM} heM ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := H hβd ht heM
  exact ⟨α, hα, fun hCL hCe _ ℓ _ _ _ hi _ hW _ hU ↦ h hCL hCe ℓ hi ℓ.toDomainSeq le_rfl le_rfl
    ((siteBox_mono _ (Nat.mul_le_mul_right _ (by norm_num))).trans
      (Label.siteBox_centre_subset_Ω_of_add_two_le hi)) hW hU⟩

end CoreLean.WilsonLoop
