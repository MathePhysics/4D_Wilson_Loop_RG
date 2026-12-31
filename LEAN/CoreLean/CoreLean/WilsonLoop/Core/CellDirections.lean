module

public import CoreLean.WilsonLoop.Core.CellAffineBounds
public import CoreLean.WilsonLoop.Core.CellAffineCurrent
public import CoreLean.WilsonLoop.Core.CellChart

/-!
# Directions of the simultaneous chart at a smooth pair

Core `lem:cell-smooth`. The sizes use a bound `D ≥ 1` on the distance in scale
units. For a domain through the cell one can use `D = 8(d+2)M`. The affine
direction is also needed for domains beyond the cutoff.

## Main definitions

`cellFirstSize` and `cellRestSize` bound the leading directions and the remainder.

## Main statements

`exists_affine_cellSize` handles the curvature direction on its own.
`IsSmoothPairRep.exists_cellDirections` constructs all three directions simultaneously.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {j R : ℕ}
    {Q : Finset (Site S.size)} {o : Site S.size} {D h t β βd : ℝ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- Radial bound on the chart box in scale units. -/
theorem cell_dist_le (hd : (4 * R : ℝ) / S.L ^ j ≤ D)
    {x : Site S.size} (hx : x ∈ siteBox o R) : (d1 o x : ℝ) / S.L ^ j ≤ D := by
  have h := d1_le_four_dinf o x
  rw [dinf_comm] at h
  refine le_trans ?_ hd
  gcongr
  exact_mod_cast h.trans (Nat.mul_le_mul_left 4 (mem_siteBox.mp hx))

/-- Size of the transformed pair and of the pure affine direction. -/
def cellFirstSize (D h t : ℝ) : ℝ := 20000000 * D * h ^ 2 * t

/-- Size of the remainder with its second entry. -/
def cellRestSize (D h t β : ℝ) : ℝ := 20000000 * D ^ 2 * h ^ (2 + β) * t

/-- The first direction grows linearly with the chart radius (Core `lem:cell-smooth`). -/
theorem cellFirstSize_eq (D h t : ℝ) :
    cellFirstSize D h t = 20000000 * D * h ^ 2 * t := rfl

/-- Nonnegativity of the first size in Core `lem:cell-smooth`. -/
theorem cellFirstSize_nonneg (hD : 0 ≤ D) (ht : 0 ≤ t) : 0 ≤ cellFirstSize D h t := by
  rw [cellFirstSize_eq]
  positivity

/-- The remainder carries the Hölder gain in Core `lem:cell-smooth`. -/
theorem cellRestSize_eq (D h t β : ℝ) :
    cellRestSize D h t β = 20000000 * D ^ 2 * h ^ (2 + β) * t := rfl

/-- Nonnegativity of the remainder size in Core `lem:cell-smooth`. -/
theorem cellRestSize_nonneg (hh : 0 ≤ h) (ht : 0 ≤ t) : 0 ≤ cellRestSize D h t β := by
  rw [cellRestSize_eq]
  positivity

/-- The leading direction admits a positive chart radius (Core `lem:cell-smooth`). -/
theorem cellFirstSize_pos (hD : 0 < D) (hh : 0 < h) (ht : 0 < t) :
    0 < cellFirstSize D h t := by
  rw [cellFirstSize_eq]
  positivity

/-- The remainder admits a positive chart radius (Core `lem:cell-smooth`). -/
theorem cellRestSize_pos (hD : 0 < D) (hh : 0 < h) (ht : 0 < t) :
    0 < cellRestSize D h t β := by
  rw [cellRestSize_eq]
  positivity

private theorem exists_cellDirection (hG : G.LieInput) {A : Form1 N S.size}
    (hA : ∀ b ∈ bondsIn Q, A b.1 b.2 ∈ G.lieC)
    {J : bondsIn Q → Mat} (hJ : ∀ b, J b ∈ G.lieC) :
    ∃ V : CellPairIdx S.size → G.lieCSubmodule hG,
      (∀ b ∈ bondsIn Q, (V (.inl b)).val = (S.spacing 0 : ℂ) • A b.1 b.2) ∧
      ∀ b : bondsIn Q, (V (.inr b.val)).val = J b := by
  classical
  let U : Fin 4 × Site S.size → G.lieCSubmodule hG := fun b ↦
    if hb : b ∈ bondsIn Q then (S.spacing 0 : ℂ) • ⟨_, hA b hb⟩ else 0
  let W : Fin 4 × Site S.size → G.lieCSubmodule hG := fun b ↦
    if hb : b ∈ bondsIn Q then ⟨_, hJ ⟨b, hb⟩⟩ else 0
  exact ⟨Sum.elim U W, fun b hb ↦ by simp [U, hb], fun b ↦ by simp [W, b.property]⟩

private theorem affine_field_size (hn : 12 ≤ S.size) (hQ : Q ⊆ siteBox o (S.size / 4))
    (hd : ∀ x ∈ Q, (d1 o x : ℝ) / S.L ^ j ≤ D) (hD : 1 ≤ D) (ht : 0 ≤ t)
    {F : Fin 4 → Fin 4 → Mat} (hb : ∀ μ ν, S.spacing j ^ 2 * ‖F μ ν‖ ≤ 32832 * h ^ 2 * t) :
    IsFieldOfSize S 1 Q j (cellFirstSize D h t) (constCurvatureForm (S.spacing 0) o F) := by
  have hj := S.spacing_pos j
  have hc (ν : Fin 4) (x : Site S.size) (hx : x ∈ Q) :
      S.spacing j * ‖linExp (S.spacing 0) (fun i ↦ F i ν) (crdAt o) x‖ ≤
        D * (32832 * h ^ 2 * t) := by
    have hn' (i : Fin 4) : S.spacing j * ‖F i ν‖ ≤ 32832 * h ^ 2 * t / S.spacing j := by
      rw [le_div_iff₀' hj, ← mul_assoc, ← sq]
      exact hb i ν
    refine (mul_le_mul_of_nonneg_left (norm_linExp_crdAt_le_of_spacing hn' o x) hj.le).trans ?_
    rw [mul_left_comm, mul_div_cancel₀ _ hj.ne']
    exact mul_le_mul_of_nonneg_right (hd x hx) (by positivity)
  constructor
  · intro b hb'
    change S.spacing j * ‖(2 : ℂ)⁻¹ •
      linExp (S.spacing 0) (fun i ↦ F i b.1) (crdAt o) b.2‖ ≤ _
    rw [norm_smul, norm_inv, show ‖(2 : ℂ)‖ = 2 by norm_num, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hc _ _ (mem_bondsIn.mp hb').1)
      (by norm_num : 0 ≤ (2 : ℝ)⁻¹)).trans (by
        rw [cellFirstSize_eq]
        have : 0 ≤ D := by linarith
        linarith only [show 0 ≤ D * h ^ 2 * t by positivity])
  · intro x μ ν hx
    have hu : dinf x o ≤ S.size / 4 + 1 := (mem_siteBox.mp
      (hQ (hx (mem_plaqCorners_self _ _ _)))).trans (by omega)
    have ha : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (S.spacing_pos 0).ne'
    rw [Dfw, Pi.one_apply, Pi.one_apply, Ad_one, constCurvatureForm_step_of_twelve_le hn _ hu,
      add_sub_cancel_left, smul_comm, inv_smul_smul₀ ha, norm_smul, norm_inv,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_left_comm, cellFirstSize_eq]
    have := mul_le_mul_of_nonneg_right hD (show 0 ≤ h ^ 2 * t by positivity)
    linarith only [this, hb μ ν, show 0 ≤ h ^ 2 * t by positivity]

/-- The affine direction in Core `lem:cell-smooth` on domains in the energy box, including those
omitted from the near sum in `eq:cell-smooth`. -/
theorem exists_affine_cellSize (hG : G.LieInput) (hn : 12 ≤ S.size)
    (hQ : Q ⊆ siteBox o (S.size / 4)) (hd : ∀ x ∈ Q, (d1 o x : ℝ) / S.L ^ j ≤ D)
    (hD : 1 ≤ D) (ht : 0 ≤ t) (βd : ℝ)
    {F : Fin 4 → Fin 4 → Mat} (hm : ∀ μ ν, F μ ν ∈ G.lieC)
    (hb : ∀ μ ν, S.spacing j ^ 2 * ‖F μ ν‖ ≤ 32832 * h ^ 2 * t) :
    ∃ V : CellPairIdx S.size → G.lieCSubmodule hG,
      CellSize S Q j βd (cellFirstSize D h t) V ∧
      (∀ b : bondsIn Q, (V (.inl b.val)).val = (S.spacing 0 : ℂ) •
        constCurvatureForm (S.spacing 0) o F b.1.1 b.1.2) ∧
      ∀ b : bondsIn Q, V (.inr b.val) = 0 := by
  have ha (b) (_ : b ∈ bondsIn Q) :
      constCurvatureForm (S.spacing 0) o F b.1 b.2 ∈ G.lieC := by
    rw [constCurvatureForm_apply]
    exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sum_mem
      fun i _ ↦ (G.lieCSubmodule hG).smul_mem _ (hm i _))
  obtain ⟨V, hV, h₀⟩ := exists_cellDirection hG ha (J := 0)
    (fun _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
  have hs : 0 ≤ cellFirstSize D h t := cellFirstSize_nonneg (zero_le_one.trans hD) ht
  refine ⟨V, ⟨⟨_, ha, hV, affine_field_size hn hQ hd hD ht hb⟩, ?_⟩,
    fun b ↦ hV _ b.property, fun b ↦ Subtype.ext (h₀ b)⟩
  refine HasDivergenceSize.of_norm_le hs fun b hb ↦ ?_
  rw [h₀, Pi.zero_apply]
  exact ⟨GaugeGroup.lie_subset_lieC G.zero_mem_lie, by simpa using hs⟩

namespace IsSmoothPairRep

variable [NeZero N] {q : PairOn N (siteBox o R)} {u : Site S.size → G.carrier}
    {A : Form1 N S.size} {F : SecondEntryForms N S.size}
    (H : IsSmoothPairRep j βd h t β q u A F)
    (hr : 2 ≤ R) (hR : 2 * (4 * R + 1) < S.size)
    (hh : h ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (he : h * t ≤ 1 / 1024) (hs : (4 * R : ℝ) / S.L ^ j * (h * t) ≤ 1 / 512)
    (hD : 1 ≤ D) (hd : (4 * R : ℝ) / S.L ^ j ≤ D)

include H hr hR hh ht he hs hD hd

private theorem first_field_size :
    IsFieldOfSize S 1 (siteBox o R) j (cellFirstSize D h t)
      (cellGaugeForm (S.spacing 0) o A) := by
  have ht₀ := ht.1
  have h₁ := mul_le_mul_of_nonneg_right hD (show 0 ≤ h ^ 2 * t by positivity)
  rw [cellFirstSize_eq]
  constructor
  · intro b hb
    have h₂ := mul_le_mul_of_nonneg_right (cell_dist_le hd (mem_bondsIn.mp hb).1)
      (show 0 ≤ h ^ 2 * t by positivity)
    exact (H.norm_cellGaugeForm_le hr hR ⟨hh.1.le, hh.2⟩ ht he hs hb).trans
      (by linarith only [h₂, h₁, show 0 ≤ h ^ 2 * t by positivity])
  · intro x μ ν hx
    exact (H.norm_grad_cellGaugeForm_le hr hR ⟨hh.1.le, hh.2⟩ ht he hs hx).1.trans
      (by linarith only [h₁, show 0 ≤ h ^ 2 * t by positivity])

private theorem rest_field_size (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    IsFieldOfSize S 1 (siteBox o R) j (cellRestSize D h t β)
      (cellGaugeForm (S.spacing 0) o A -
        cellAffine (S.spacing 0) o (cellGaugeForm (S.spacing 0) o A)) := by
  have ht₀ := ht.1
  have hh₀ := hh.1
  have bound {x : Site S.size} (hx : x ∈ siteBox o R) {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 2) :
      16810048 * h ^ (2 + β) * t * ((d1 o x : ℝ) / S.L ^ j) ^ b ≤ cellRestSize D h t β := by
    have hd' : ((d1 o x : ℝ) / S.L ^ j) ^ b ≤ D ^ 2 := by
      rw [← Real.rpow_two]
      exact (Real.rpow_le_rpow (by positivity) (cell_dist_le hd hx) hb.1).trans
        (Real.rpow_le_rpow_of_exponent_le hD hb.2)
    refine le_trans (b := 20000000 * h ^ (2 + β) * t * D ^ 2) ?_ ?_
    · gcongr
      norm_num
    · rw [cellRestSize_eq]
      exact le_of_eq (by ring)
  obtain ⟨h₁, h₂⟩ := H.cellAffine_remainder hr hR hh ht he hs hβ
  exact ⟨fun b hb ↦ (h₁ b hb).trans (bound (mem_bondsIn.mp hb).1
      ⟨by linarith [hβ.1], by linarith [hβ.2]⟩),
    fun x μ ν hx ↦ (h₂ x μ ν hx).trans (bound (hx (mem_plaqCorners_self _ _ _))
      ⟨hβ.1, by linarith [hβ.2]⟩)⟩

/-- Core `lem:cell-smooth`. Construct the three directions on a domain of the
chart box. Both the transformed pair and the remainder have the same second
entry. The potential removes the entire gradient, also off the domain by the
choice of extension of the remainder. -/
theorem exists_cellDirections (hG : G.LieInput) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hQ : Q ⊆ siteBox o R) {J : bondsIn Q → Mat} (hm : ∀ b, J b ∈ G.lieC)
    (hJ : HasDivergenceSize G S 1 Q j βd
      (82 * (1 + (4 * R : ℝ) / S.L ^ j) * h ^ (2 + β) * t) J) :
    ∃ (U V W : CellPairIdx S.size → G.lieCSubmodule hG) (l : Site S.size → G.lieCSubmodule hG),
      U = pairGradient l + (V + W) ∧
      CellSize S Q j βd (cellFirstSize D h t) U ∧
      CellSize S Q j βd (cellFirstSize D h t) V ∧
      CellSize S Q j βd (cellRestSize D h t β) W ∧
      (∀ b : bondsIn Q, (U (.inl b.val)).val = (S.spacing 0 : ℂ) •
        cellGaugeForm (S.spacing 0) o A b.1.1 b.1.2) ∧
      (∀ b : bondsIn Q, (U (.inr b.val)).val = J b) ∧
      (∀ b : bondsIn Q, (V (.inl b.val)).val = (S.spacing 0 : ℂ) •
        constCurvatureForm (S.spacing 0) o
          (cellCurvature (S.spacing 0) o (cellGaugeForm (S.spacing 0) o A)) b.1.1 b.1.2) ∧
      ∀ b : bondsIn Q, V (.inr b.val) = 0 := by
  let B := cellGaugeForm (S.spacing 0) o A
  have hB : ∀ b ∈ bondsIn (siteBox o R), B b.1 b.2 ∈ G.lieC :=
    fun _ hb ↦ H.cellGaugeForm_mem hG hr hh.1.le ht.1 he hs hb
  have hB' := fun b hb ↦ hB b (bondsIn_mono hQ hb)
  obtain ⟨ha, hl, hf⟩ := cellAffine_mem hG hr hB (S.spacing 0)
  obtain ⟨U, hu, hu'⟩ := exists_cellDirection hG hB' hm
  obtain ⟨V, hv, hv', hv₀⟩ := exists_affine_cellSize hG (S := S) (j := j) (by omega)
    (show Q ⊆ siteBox o (S.size / 4) from fun x hx ↦ mem_siteBox.mpr
      ((mem_siteBox.mp (hQ hx)).trans (by omega))) (fun _ hx ↦ cell_dist_le hd (hQ hx))
    hD ht.1 βd hf (H.norm_cellCurvature_le hr hR hh ht he hs)
  let l : Site S.size → G.lieCSubmodule hG := fun x ↦ ⟨_, hl x⟩
  let W := U - pairGradient l - V
  have hw (b : bondsIn Q) : (W (.inr b.val)).val = J b := by
    simp [W, pairGradient, hv₀ b, hu' b]
  have hh₀ := hh.1
  have ht₀ := ht.1
  have hsmall : h ^ (2 + β) ≤ h ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith [hβ.1])
  have hd' : 82 * (1 + (4 * R : ℝ) / S.L ^ j) ≤ 20000000 * D := by linarith
  refine ⟨U, V, W, l, by unfold W; abel, ⟨⟨B, hB', hu,
    (H.first_field_size hr hR hh ht he hs hD hd).mono hQ⟩, ?_⟩, hv,
    ⟨⟨B - cellAffine (S.spacing 0) o B, ?_, ?_,
      (H.rest_field_size hr hR hh ht he hs hD hd hβ).mono hQ⟩, ?_⟩,
    fun b ↦ hu _ b.property, hu', hv', hv₀⟩
  · rw [show (fun b : bondsIn Q ↦ (U (.inr b.val)).val) = J by exact funext hu']
    exact hJ.mono_const (by rw [cellFirstSize_eq]; gcongr)
  · exact fun b hb ↦ (G.lieCSubmodule hG).sub_mem (hB' b hb) (ha _ _)
  · intro b hb
    have heq := cellAffine_eq (S.spacing_pos 0) hR (bondsIn_mono hQ hb) B
    have h₀ : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast (S.spacing_pos 0).ne'
    change (U (.inl b)).val - (l (b.2 + unit _ b.1) - l b.2).val - (V (.inl b)).val =
      _ • (B b.1 b.2 - cellAffine (S.spacing 0) o B b.1 b.2)
    rw [hu b hb, hv' ⟨b, hb⟩, heq]
    simp only [D0, Dfw, Pi.one_apply, Ad_one, smul_sub, smul_add, smul_inv_smul₀ h₀,
      Submodule.coe_sub, l, B]
    abel
  · rw [show (fun b : bondsIn Q ↦ (W (.inr b.val)).val) = J by exact funext hw]
    have hd₂ := hd'.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hD
      (by decide : (2 : ℕ) ≠ 0)) (by norm_num))
    exact hJ.mono_const (by rw [cellRestSize_eq]; gcongr)

end IsSmoothPairRep

end CoreLean.WilsonLoop
