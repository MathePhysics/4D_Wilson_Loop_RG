module

public import CoreLean.WilsonLoop.Core.UnitSizeLayers
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.TwoLatticeCurrent
import CoreLean.WilsonLoop.Proof.HolderBoundOnScale
import CoreLean.WilsonLoop.Proof.SecondEntryCurvature

/-!
# Curvature pairs from a receiving layer into the ambient domain

## Main statements

* `exists_isOfSizeOn_curv_on_ambient_of_cube` gives the five bounds for the curvature triple
  in a fixed old unit. The first site of each Hölder pair is in `Y`, the second in `X`.
  The room is a cube of fixed small side in the old unit and four fine steps.
* `exists_isOfSizeOn_curv_of_collar_of_cube` tests both sites on the receiving patch `Y`.
  A cube of fixed small side and two fine steps suffice.
* `exists_isOfSizeOn_curv_on_ambient` and `exists_isOfSizeOn_curv_of_collar` are the cases
  of a cube of one old spacing.
* `exists_isOfSizeOn_curv_of_unit_collar` takes the incoming bounds in site units
  when the sites around `Y` have spacing at least that of the receiving layer.

## Implementation notes

The Hölder estimate is applied on a cube of `m` fine steps, and two more steps cover the
cells. Two further steps inside `X` suffice for the interior bonds there. The pairs between
`m` and `L^j` steps use the supremum. Both cells of such a pair lie in `X`, so the bound is
needed only for the plaquettes of `X`.

The conclusion concerns the size of the strong B triple refreshed after `eq:data-error`.
The projection and the difference of the two currents in `eq:cut-equal` are separate.

## References

Supplement `eq:cut-holder`, `eq:cut-equal`, `eq:data-error`. Core `eq:local-divergence-size`,
`def:evaluation-pairs`, `def:chain-fields`, `lem:glued-admissible`.
-/

public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Blocks LatticePaths

/-- **The five bounds of the curvature triple on a receiving layer** for Supplement
`eq:cut-equal`, from a cube of fixed small side as in the proof of `eq:cut-holder`.
The cube has radius `m` fine steps with `c L^j ≤ m ≤ L^j`, and the constant depends on `c`.

The current representation in its own connection, the size of its forms and the plaquette
bound are assumed here (expected from Core `lem:glued-admissible` and the change of reference
in `eq:cut-holder`). For the room around `Y` (expected from Core `def:chain-fields`) we assume
a collar of `m + 4` steps in `X`. The size is needed only through `m + 2` steps, in the
single unit `a_j`. All pairs from `Y` into `X` are included. Those longer than `m` use the
supremum, so the plaquette bound is assumed within `L^j + 2` steps of `Y`, but only for the
plaquettes of `X`, as in Core `lem:glued-admissible`(i). -/
theorem exists_isOfSizeOn_curv_on_ambient_of_cube {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (m : ℕ), m ≤ S.L ^ j → c * S.L ^ j ≤ m →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y (m + 2)) j D η →
      siteNbhd Y (m + 4) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j + 2), plaqCorners y μ ν ⊆ X →
        ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U X Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_secondEntryForms_of_cube hD hD' N Θ hc
  refine ⟨(C + 2 * Real.sqrt N) / c, by positivity, ?_⟩
  intro G hG S j hj U hU η hη hΘ m hmL hcm X Y F hF hsize hX hplaq
  have haj := S.spacing_pos j
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (Nat.cast_pos.mpr S.L_pos) j
  have hm : (0 : ℝ) < m := (mul_pos hc hLj).trans_le hcm
  have hm' : 0 < m := by exact_mod_cast hm
  have hZT : siteNbhd Y (m + 2) ⊆ siteNbhd Y (S.L ^ j + 2) :=
    siteNbhd_mono (Subset.refl Y) (by omega)
  -- The outer two steps put the current stencil and all plaquette corners in `X`.
  have hroom (y) (hy : y ∈ siteNbhd Y (m + 2)) (w) (hw : dinf w y ≤ 2) : w ∈ X :=
    hX (siteNbhd_siteNbhd_subset Y (m + 2) 2 (mem_siteNbhd.mpr ⟨y, hy, hw⟩))
  have hcorner (y) (hy : y ∈ siteNbhd Y (m + 2)) (μ ν) : plaqCorners y μ ν ⊆ X :=
    plaqCorners_subset_of_forall_plaqCell fun o ho ↦ hroom y hy _ <|
      mem_siteBox.mp <| ofs_mem_siteBox _ fun i ↦ by
        have := mem_Icc_of_mem_plaqCell ho i
        rw [Set.mem_Icc] at this
        rw [abs_le]
        push_cast
        omega
  have hcube (x) (hx : x ∈ Y) (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ m) :
      ofs x z ∈ siteNbhd Y (m + 2) :=
    mem_siteNbhd.mpr ⟨x, hx, le_trans (mem_siteBox.mp (ofs_mem_siteBox _ hz))
      (Nat.le_add_right _ 2)⟩
  obtain ⟨hsup, hH⟩ := H hG S j hj U hU hη hΘ m hmL hcm X (siteNbhd Y (m + 2))
    (siteNbhd Y (m + 2)) Y F hF hsize (fun y hy ↦ mem_innerBondsIn_of_dinf_le (hroom y hy))
    (fun μ ν y hy ↦ hplaq μ ν y (hZT hy) (hcorner y hy μ ν)) (Subset.refl _)
    inter_subset_left hcube
  -- The supremum at the plaquettes of `X`.
  have hsupX (i : Fin 4 × Fin 4) (y) (hy : y ∈ siteNbhd Y (S.L ^ j + 2))
      (hyX : ∀ o ∈ plaqCell i.1 i.2, ofs y o ∈ X) :
      ‖curv (S.spacing 0) hG U i.1 i.2 y‖ ≤ Real.sqrt N * η / S.spacing j ^ 2 :=
    (le_div_iff₀' (by positivity)).mpr (sq_mul_norm_curv_le_of_plaq hG hU
      (hplaq i.1 i.2 y hy (plaqCorners_subset_of_forall_plaqCell hyX)))
  have hcell (i : Fin 4 × Fin 4) : ∀ o ∈ plaqCell i.1 i.2, ∀ ν, o ν ∈ Set.Icc 0 2 :=
    fun _ ho ↦ mem_Icc_of_mem_plaqCell ho
  have hYT : Y ⊆ siteNbhd Y (S.L ^ j + 2) := subset_siteNbhd Y _
  -- Pairs up to `m` see only the cube. The longer ones in `X` use the supremum.
  have hnear := (hH.of_scale_le (by positivity) hD.le hm' hmL).of_local
    (X := X ∩ siteNbhd Y (S.L ^ j + 2)) hcell inter_subset_right
  have hfar := (hnear.of_le_scale hU.gauge (by positivity) hD.le hm' hmL
    (fun i y hy h ↦ hsupX i y (hYT hy) fun o ho ↦ mem_of_mem_inter_left (h o ho))
    (fun i y hy h ↦ hsupX i y (mem_of_mem_inter_right hy) fun o ho ↦
      mem_of_mem_inter_left (h o ho))).of_local (X := X) hcell (Subset.refl _)
  have ht : (((S.L ^ j : ℕ) : ℝ) / m) ^ D ≤ c⁻¹ :=
    (Real.rpow_le_self_of_one_le ((one_le_div₀ hm).mpr (by exact_mod_cast hmL)) hD'.le).trans
      (by rw [div_le_iff₀ hm, ← div_eq_inv_mul, le_div_iff₀' hc]; exact_mod_cast hcm)
  have hCc : C ≤ (C + 2 * Real.sqrt N) / c := by
    have hc1 : c ≤ 1 := le_of_mul_le_mul_right
      (hcm.trans (by rw [one_mul]; exact_mod_cast hmL)) hLj
    rw [le_div_iff₀ hc]
    exact (mul_le_of_le_one_right hC hc1).trans (le_add_of_nonneg_right (by positivity))
  refine SecondEntryForms.isOfSizeOn_curv hG (by positivity)
    (fun μ ν y hy ↦ (hsup μ ν y (subset_siteNbhd Y _ hy)).trans
      (mul_le_mul_of_nonneg_right hCc hη)) (hfar.mono_const ?_) (Subset.refl X) (Subset.refl Y)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
  ring

/-- **The five bounds of the curvature triple on a receiving layer** for Supplement
`eq:cut-equal`, the case `m = L^j` of `exists_isOfSizeOn_curv_on_ambient_of_cube`.
The current representation in its own connection, the size of its forms and the plaquette
bound are assumed here (expected from Core `lem:glued-admissible`
and the change of reference in `eq:cut-holder`). The two bounds on the collar use the
single spacing `a_j`, even if the collar crosses a change of scale.

For the room around `Y` (Core `def:chain-fields`) we assume a full collar of `L^j + 4`
fine steps in `X`. The size and plaquette bounds are needed only through `L^j + 2`.
All pairs counted in `X` with first site in `Y` are included. The constant is uniform
in the scale, field and domains for inputs bounded by `Θ`. -/
theorem exists_isOfSizeOn_curv_on_ambient {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y (S.L ^ j + 2)) j D η →
      siteNbhd Y (S.L ^ j + 4) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j + 2), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U X Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_isOfSizeOn_curv_on_ambient_of_cube hD hD' N Θ one_pos
  exact ⟨C, hC, fun hG S j hj U hU η hη hΘ X Y F hF hsize hX hplaq ↦
    H hG S j hj U hU hη hΘ (S.L ^ j) le_rfl (by simp) X Y F hF hsize hX
      fun μ ν y hy _ ↦ hplaq μ ν y hy⟩

/-- **The strong curvature triple on a receiving patch** (Supplement `eq:cut-equal`,
`eq:data-error`), from a cube of fixed small side as in the proof of `eq:cut-holder`.
The cube has radius `m` fine steps with `c L^j ≤ m ≤ L^j`, and the constant depends on `c`.
Assume the field, current and plaquette inputs of
`exists_holder_curv_of_secondEntryForms_of_cube`, the size and plaquette bounds on the collar
of `m` steps around `Y`, and a collar of `m + 2` steps in `X` (the room is expected from Core
`def:chain-fields`). The five numbers are tested on `Y` itself, in the same old unit. -/
theorem exists_isOfSizeOn_curv_of_collar_of_cube {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (m : ℕ), m ≤ S.L ^ j → c * S.L ^ j ≤ m →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y m) j D η →
      siteNbhd Y (m + 2) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y m, ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U Y Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_holder_curv_of_secondEntryForms_of_cube hD hD' N Θ hc
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ m hmL hcm X Y F hF hsize hX hplaq
  have hroom (y) (hy : y ∈ siteNbhd Y m) (w) (hw : dinf w y ≤ 2) : w ∈ X :=
    hX (siteNbhd_siteNbhd_subset Y m 2 (mem_siteNbhd.mpr ⟨y, hy, hw⟩))
  have hcube (x) (hx : x ∈ Y) (z : Fin 4 → ℤ) (hz : ∀ i, |z i| ≤ m) :
      ofs x z ∈ siteNbhd Y m :=
    mem_siteNbhd.mpr ⟨x, hx, mem_siteBox.mp (ofs_mem_siteBox _ hz)⟩
  obtain ⟨hsup, hH⟩ := H hG S j hj U hU hη hΘ m hmL hcm X (siteNbhd Y m) (siteNbhd Y m) Y F
    hF hsize (fun y hy ↦ mem_innerBondsIn_of_dinf_le (hroom y hy)) hplaq (Subset.refl _)
    inter_subset_left hcube
  have hY := subset_siteNbhd Y m
  exact SecondEntryForms.isOfSizeOn_curv hG (mul_nonneg hC hη)
    (fun μ ν y hy ↦ hsup μ ν y (hY hy)) (hH.mono hY (Subset.refl Y)) (Subset.refl Y)
    (Subset.refl Y)

/-- **The strong curvature triple on a receiving patch** (Supplement `eq:cut-equal`,
`eq:data-error`). This is the case `m = L^j` of
`exists_isOfSizeOn_curv_of_collar_of_cube`. Assume the field, current and plaquette inputs of
`eq:cut-holder` as in `exists_holder_curv_of_secondEntryForms`. A sufficient
geometric hypothesis here is that the domain contains a collar of `L^j + 2` fine steps
around the patch.
Only the smaller collar of `L^j` steps is tested for the size and plaquette bounds.
The conclusion tests the five numbers on the patch itself, in the same old unit. -/
theorem exists_isOfSizeOn_curv_of_collar {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      F.IsOfSizeOn U X (siteNbhd Y (S.L ^ j)) j D η →
      siteNbhd Y (S.L ^ j + 2) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing j) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U Y Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_isOfSizeOn_curv_of_collar_of_cube hD hD' N Θ one_pos
  exact ⟨C, hC, fun hG S j hj U hU η hη hΘ ↦
    H hG S j hj U hU hη hΘ (S.L ^ j) le_rfl (by simp)⟩

/-- **Refresh the curvature triple from the old site units** after Supplement
`eq:data-error`. Assume the joined current representation on `X`, its five bounds in
the old site units and the corresponding plaquette estimate on the tested collar
(expected from Core `lem:glued-admissible` and the change of reference in `eq:cut-holder`).

For the room around `Y` this theorem still assumes the full collar of `L^j + 4` fine steps in
`X`, not only a cube of fixed small side. Assume also that every site tested has old scale at
least `j`. Then both input bounds hold in unit `a_j` with the same `η`. The conclusion of
`exists_isOfSizeOn_curv_on_ambient` retains pairs from `Y` into `X` in this unit. -/
theorem exists_isOfSizeOn_curv_of_unit_collar {D : ℝ} (hD : 0 < D) (hD' : D < 1)
    (N : ℕ) [NeZero N] (Θ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {G : GaugeGroup N} (hG : G.LieInput) (S : Scales)
      (j : ℕ), j ≤ S.k →
      ∀ (U : Config N S.size), LatticeKappa.IsGField G U → ∀ {η : ℝ}, 0 ≤ η → η ≤ Θ →
      ∀ (X Y : Finset (Site S.size)) (F : SecondEntryForms N S.size),
      F.IsFormOf G (S.spacing 0) U X
        (fun b ↦ current (S.spacing 0) hG U b.1.1 b.1.2) →
      ∀ {e R : ℕ} {he : e ≤ S.mT} (Ω : DomainSeq S e he R),
      F.IsOfUnitSizeOn Ω U X D η →
      (∀ y ∈ siteNbhd Y (S.L ^ j + 2), j ≤ Ω.toDomSeq.sc y) →
      siteNbhd Y (S.L ^ j + 4) ⊆ X →
      (∀ μ ν, ∀ y ∈ siteNbhd Y (S.L ^ j + 2), ‖(plaq U μ ν y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤
        η * (S.spacing 0 / S.spacing (Ω.toDomSeq.sc y)) ^ 2) →
      (⟨curv (S.spacing 0) hG U, 0, 0⟩ : SecondEntryForms N S.size).IsOfSizeOn
        U X Y j D (C * η) := by
  obtain ⟨C, hC, H⟩ := exists_isOfSizeOn_curv_on_ambient hD hD' N Θ
  refine ⟨C, hC, ?_⟩
  intro G hG S j hj U hU η hη hΘ X Y F hF e R he Ω hsize hsc hX hplaq
  have hsub : siteNbhd Y (S.L ^ j + 2) ⊆ X :=
    (siteNbhd_mono (Subset.refl Y) (Nat.add_le_add_left (by decide : 2 ≤ 4) _)).trans hX
  refine H hG S j hj U hU hη hΘ X Y F hF (hsize.isOfSizeOn hD.le hsub hsc) hX ?_
  intro μ ν y hy
  have hr := S.spacing_monotone (hsc y hy)
  refine (hplaq μ ν y hy).trans (mul_le_mul_of_nonneg_left ?_ hη)
  exact pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le (S.spacing_pos _).le)
    (div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos j) hr) 2

end CoreLean.WilsonLoop
