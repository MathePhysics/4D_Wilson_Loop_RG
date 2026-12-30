module

public import CoreLean.ActionTorus
public import CoreLean.CoverMoments
public import CoreLean.PolTorusWard
public import CoreLean.RemainderLink
public import CoreLean.RetainedInteriorStraddling
public import CoreLean.ZoneIso
public import CoreLean.WilsonLoop.Core.CutoffAffineField

/-!
# The data of the affine field with a cut-off

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The data of the affine field": the averages `B̃ = a_j Q_j L̃` of the affine field with the cut-off are affine in the position of the bond near the cell, with coefficients of the size `a_j² f`, and the divergence of the curvature of `L̃` vanishes near the cell.

* `hessLin_cutoffAffineField_eq_zero`: the divergence of the curvature vanishes at the sites within a quarter of the side of the torus.
* `Qt_cutoffAffineField`: the averages are affine.
* `exists_cutoffAffineField_data`: the data with their bounds, in the form of `IsCellKernel.norm_kernelForm_le_of_affine`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedUnit RetainedSmallField RetainedGauge RetainedVariational SmallFieldBlocks Polarisation
open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The field near the origin -/

section Field

variable {n : ℕ} [NeZero n]

/-- The site `x + s` for a vector `s` of integers. -/
def shiftSite (x : Site n) (s : Fin 4 → ℤ) : Site n := fun i ↦ x i + (s i : ZMod n)

omit [NeZero n] in
theorem shiftSite_shiftSite (x : Site n) (s t : Fin 4 → ℤ) : shiftSite (shiftSite x s) t = shiftSite x (s + t) := by
  funext i
  simp only [shiftSite, Pi.add_apply]
  push_cast
  ring

omit [NeZero n] in
theorem add_unit_eq_shiftSite (x : Site n) (μ : Fin 4) : x + unit n μ = shiftSite x (Pi.single μ 1) := by
  funext i
  by_cases h : i = μ
  · subst h; simp [shiftSite, unit]
  · simp [shiftSite, unit, h]

omit [NeZero n] in
theorem sub_unit_eq_shiftSite (x : Site n) (μ : Fin 4) : x - unit n μ = shiftSite x (-Pi.single μ 1) := by
  funext i
  by_cases h : i = μ
  · subst h; simp [shiftSite, unit, sub_eq_add_neg]
  · simp [shiftSite, unit, h]

/-- The coordinates of `x + s` have no jump for `x` within a quarter of the side and `s` within a sixteenth. -/
theorem relCoord_shiftSite {x : Site n} {s : Fin 4 → ℤ} (hx : ∀ i, |relCoord x i| ≤ 1 / 4) (hs : ∀ i, 16 * |s i| ≤ n) (i : Fin 4) :
    (shiftSite x s i).valMinAbs = (x i).valMinAbs + s i ∧ |relCoord (shiftSite x s) i| ≤ 5 / 16 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have h1 := hx i
  simp only [relCoord, abs_div, abs_of_pos hn] at h1
  rw [div_le_iff₀ hn] at h1
  have h2 : 16 * |((s i : ℤ) : ℝ)| ≤ n := by exact_mod_cast hs i
  have h3 : |((x i).valMinAbs : ℝ) + ((s i : ℤ) : ℝ)| ≤ 5 / 16 * n := (abs_add_le _ _).trans (by linarith only [h1, h2])
  have h4 : 2 * |((x i).valMinAbs : ℝ) + ((s i : ℤ) : ℝ)| < n := by linarith only [h3, hn]
  have h5 : (shiftSite x s i).valMinAbs = (x i).valMinAbs + s i := valMinAbs_add_intCast _ _ (by exact_mod_cast h4)
  refine ⟨h5, ?_⟩
  simp only [relCoord, h5, abs_div, abs_of_pos hn]
  rw [div_le_iff₀ hn]
  push_cast
  exact h3

omit [NeZero N] in
/-- The field with the cut-off at `x + s`, by the coordinates. -/
theorem cutoffAffineField_shiftSite (a : ℝ) {x₀ : Site n} (hx₀ : ∀ i, |relCoord x₀ i| ≤ 1 / 16) (F : Fin 4 → Fin 4 → Mat) (ν : Fin 4) {x : Site n} {s : Fin 4 → ℤ} (hx : ∀ i, |relCoord x i| ≤ 1 / 4) (hs : ∀ i, 16 * |s i| ≤ n) :
    cutoffAffineField a x₀ F ν (shiftSite x s) = ∑ κ, ((a / 2 * ((x κ).valMinAbs + s κ - (x₀ κ).valMinAbs) : ℝ) : ℂ) • F κ ν := by
  have h := relCoord_shiftSite hx hs
  rw [cutoffAffineField_eq a x₀ F ν fun i ↦ (h i).2, constCurvatureForm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [smul_smul, valMinAbs_sub_of_le (lt_of_le_of_lt (h κ).2 (by norm_num)) (hx₀ κ), (h κ).1]
  congr 1
  push_cast
  ring

omit [NeZero N] in
/-- The curvature of the field is constant near the origin. -/
theorem D1_cutoffAffineField {a : ℝ} (ha : 0 < a) (hn : 32 ≤ n) {x₀ : Site n} (hx₀ : ∀ i, |relCoord x₀ i| ≤ 1 / 16) (F : Fin 4 → Fin 4 → Mat) (μ ν : Fin 4) {x : Site n} (hx : ∀ i, |relCoord x i| ≤ 1 / 4) {s : Fin 4 → ℤ} (hs : ∀ i, |s i| ≤ 1) :
    D1 (a : ℂ) RelativeAverage.oneC (cutoffAffineField a x₀ F) μ ν (shiftSite x s) = (2 : ℂ)⁻¹ • F μ ν - (2 : ℂ)⁻¹ • F ν μ := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hd : ∀ ρ τ : Fin 4, cutoffAffineField a x₀ F ρ (shiftSite x s + unit n τ) - cutoffAffineField a x₀ F ρ (shiftSite x s) = ((a / 2 : ℝ) : ℂ) • F τ ρ := fun ρ τ ↦ by
    have hs1 : ∀ i, |(Pi.single τ 1 : Fin 4 → ℤ) i| ≤ 1 := fun i ↦ by
      by_cases h : i = τ
      · subst h; simp
      · simp [h]
    rw [add_unit_eq_shiftSite, shiftSite_shiftSite, cutoffAffineField_shiftSite a hx₀ F ρ hx fun i ↦ ?_, cutoffAffineField_shiftSite a hx₀ F ρ hx fun i ↦ ?_, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single τ (fun κ _ hκ ↦ ?_) fun h ↦ absurd (Finset.mem_univ τ) h]
    · rw [← sub_smul]
      congr 1
      simp only [Pi.add_apply, Pi.single_eq_same]
      push_cast
      ring
    · rw [← sub_smul]
      simp [Pi.single_eq_of_ne hκ]
    · have := hs i
      omega
    · have h1 := (abs_add_le (s i) ((Pi.single τ 1 : Fin 4 → ℤ) i)).trans (add_le_add (hs i) (hs1 i))
      rw [Pi.add_apply]
      omega
  rw [D1_oneC, hd, hd, smul_smul, smul_smul]
  have e : (a : ℂ)⁻¹ * ((a / 2 : ℝ) : ℂ) = (2 : ℂ)⁻¹ := by
    push_cast
    field_simp
  rw [e]

/-- **The divergence of the curvature of the field vanishes near the origin.** -/
theorem hessLin_cutoffAffineField_eq_zero (hG : G.LieInput) {a : ℝ} (ha : 0 < a) (ha' : (a : ℂ) ≠ 0) (hn : 32 ≤ n) {x₀ : Site n} (hx₀ : ∀ i, |relCoord x₀ i| ≤ 1 / 16) (F : Fin 4 → Fin 4 → Mat) (μ : Fin 4) {x : Site n} (hx : ∀ i, |relCoord x i| ≤ 1 / 4) :
    hessLin (a : ℂ) hG ha' RelativeAverage.oneC (cutoffAffineField a x₀ F) μ x = 0 := by
  refine hessLin_oneC_eq_zero hG ha' fun ν ↦ ?_
  have h0 : x = shiftSite x 0 := by funext i; simp [shiftSite]
  rw [sub_unit_eq_shiftSite, D1_cutoffAffineField ha hn hx₀ F ν μ hx fun i ↦ ?_]
  · conv_rhs => rw [h0]
    rw [D1_cutoffAffineField ha hn hx₀ F ν μ hx fun i ↦ by simp]
  · by_cases h : i = ν
    · subst h; simp
    · simp [h]

end Field

/-! ### The averages -/

section Average

variable (S : SeqDom) {j : ℕ}

/-- The first site of the bonds of `T^{(j)}` at the point `y`. -/
def firstSite (j : ℕ) (y : Site (nn (hS S) S.mT S.k j)) : Site (SequenceAverages.N0 S) := fun i ↦ ((S.L ^ j * (y i).val : ℕ) : ZMod (SequenceAverages.N0 S))

theorem N0_eq_mul_nn (hj : j ≤ S.k) : SequenceAverages.N0 S = S.L ^ j * nn (hS S) S.mT S.k j := by
  rw [N0_eq, nn, ← L_eq, show S.mT + S.k = j + (S.mT + (S.k - j)) by omega, pow_add]
  ring

variable {S}

theorem ef_firstSite (hj : j ≤ S.k) (y : Site (nn (hS S) S.mT S.k j)) : S.ef (firstSite S j y) = levelPoint S j y := by
  funext i
  have h1 : S.L ^ j * (y i).val < SequenceAverages.N0 S := by
    rw [N0_eq_mul_nn S hj]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos S.Lpos j)
  rw [levelPoint_apply S hj]
  change ((((((S.L ^ j * (y i).val : ℕ) : ZMod (SequenceAverages.N0 S)).val : ℝ) * eta S.L S.k : ℝ)) : AddCircle (ellT S.L S.mT)) = _
  rw [ZMod.val_natCast_of_lt h1]
  congr 1
  rw [sp]
  push_cast
  ring

theorem firstSite_inLat (hj : j ≤ S.k) (y : Site (nn (hS S) S.mT S.k j)) : Blocks.InLat S.L j (firstSite S j y) := by
  refine (inLat_iff S.Lpos (N0_eq S) _).2 ?_
  have h := levelPoint_mem_lattice S hj y
  rw [← ef_firstSite hj y] at h
  exact h

/-- The coordinates of the first site are `L^j` times those of the point. -/
theorem valMinAbs_firstSite (hj : j ≤ S.k) (y : Site (nn (hS S) S.mT S.k j)) (i : Fin 4) : (firstSite S j y i).valMinAbs = (S.L : ℤ) ^ j * nc y i := by
  have hN := N0_eq_mul_nn S hj
  have hL : (0 : ℤ) < (S.L : ℤ) ^ j := by exact_mod_cast pow_pos S.Lpos j
  have h1 := ZMod.valMinAbs_mem_Ioc (y i)
  rw [mem_Ioc] at h1
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ?_⟩
  · have h2 : ((nn (hS S) S.mT S.k j : ℕ) : ℤ) ∣ ((y i).val : ℤ) - nc y i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, nc, ZMod.coe_valMinAbs, sub_self]
    obtain ⟨q, hq⟩ := h2
    rw [firstSite, ← sub_eq_zero]
    have h3 : (((S.L ^ j * (y i).val : ℕ) : ZMod (SequenceAverages.N0 S))) - (((S.L : ℤ) ^ j * nc y i : ℤ) : ZMod (SequenceAverages.N0 S)) = (((SequenceAverages.N0 S : ℕ) : ℤ) * q : ℤ) := by
      rw [show ((SequenceAverages.N0 S : ℕ) : ℤ) * q = ((S.L ^ j * (y i).val : ℕ) : ℤ) - (S.L : ℤ) ^ j * nc y i by rw [hN]; push_cast; linear_combination (-(S.L : ℤ) ^ j) * hq]
      push_cast
      ring
    rw [h3]
    push_cast
    rw [ZMod.natCast_self, zero_mul]
  · rw [mem_Ioc, hN]
    push_cast
    have e : (S.L : ℤ) ^ j * nc y i * 2 = (S.L : ℤ) ^ j * ((y i).valMinAbs * 2) := by rw [nc]; ring
    rw [e, ← mul_neg]
    exact ⟨mul_lt_mul_of_pos_left h1.1 hL, mul_le_mul_of_nonneg_left h1.2 hL.le⟩

/-- A sum over a block as a sum over the offsets. -/
theorem sum_Blk_offsets {M : Type*} [AddCommMonoid M] (hj : j ≤ S.k) {y : Site (SequenceAverages.N0 S)} (hy : Blocks.InLat S.L j y) (g : Site (SequenceAverages.N0 S) → M) :
    ∑ x ∈ Blk S.toDomSeq j y, g x = ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), g (phi S.toDomSeq j y o) :=
  sum_Blk (S := S.toDomSeq) j hj hy g

/-- The offsets of a block with a step along the bond are at most a sixteenth of the side of the torus. -/
theorem abs_offset_le (hj : j ≤ S.k) (hnn : 32 ≤ nn (hS S) S.mT S.k j) {o : Fin 4 → ℕ} (ho : o ∈ DiscretePoincare.box 4 (S.L ^ j)) {t : ℕ} (ht : t < S.L ^ j) (κ i : Fin 4) :
    16 * |(o i : ℤ) - Blocks.half S.L j + if i = κ then (t : ℤ) else 0| ≤ SequenceAverages.N0 S := by
  have h1 := Blocks.two_half_add_one S.L_odd j
  have h2 : o i < S.L ^ j := by
    rw [DiscretePoincare.box, Fintype.mem_piFinset] at ho
    exact Finset.mem_range.1 (ho i)
  have h3 : S.L ^ j * 32 ≤ SequenceAverages.N0 S := by
    rw [N0_eq_mul_nn S hj]
    exact Nat.mul_le_mul_left _ hnn
  have h4 : |(o i : ℤ) - Blocks.half S.L j + if i = κ then (t : ℤ) else 0| ≤ 2 * (S.L ^ j : ℕ) := by
    rw [abs_le]
    split_ifs <;> constructor <;> omega
  omega

omit [NeZero N] in
/-- **The averages of the field are affine near the origin** (Core, the proof of `lem:cell-energy`, "The data of the affine field"). -/
theorem Qt_cutoffAffineField (hj : j ≤ S.k) (hnn : 32 ≤ nn (hS S) S.mT S.k j) (a : ℝ) {x₀ : Site (SequenceAverages.N0 S)} (hx₀ : ∀ i, |relCoord x₀ i| ≤ 1 / 16) (F : Fin 4 → Fin 4 → Mat) (κ : Fin 4) {y : Site (nn (hS S) S.mT S.k j)} (hy : ∀ i, |(nc y i : ℝ)| ≤ nn (hS S) S.mT S.k j / 4) :
    SFBounds.Qt S (cutoffAffineField a x₀ F) j (firstSite S j y) κ = SFBounds.Qt S (cutoffAffineField a x₀ F) j (firstSite S j 0) κ + ∑ ρ, ((a / 2 * (S.L : ℝ) ^ j * nc y ρ : ℝ) : ℂ) • F ρ κ := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hnn0 : (0 : ℝ) < nn (hS S) S.mT S.k j := by exact_mod_cast (by omega : 0 < nn (hS S) S.mT S.k j)
  have hN : ((SequenceAverages.N0 S : ℕ) : ℝ) = (S.L : ℝ) ^ j * nn (hS S) S.mT S.k j := by rw [N0_eq_mul_nn S hj]; push_cast; rfl
  have hfield : ∀ {z : Site (nn (hS S) S.mT S.k j)}, (∀ i, |(nc z i : ℝ)| ≤ nn (hS S) S.mT S.k j / 4) → ∀ o ∈ DiscretePoincare.box 4 (S.L ^ j), ∀ t ∈ Finset.range (S.L ^ j),
      cutoffAffineField a x₀ F κ (phi S.toDomSeq j (firstSite S j z) o + ((t : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) κ) =
        ∑ ρ, ((a / 2 * (((S.L : ℤ) ^ j * nc z ρ : ℤ) + ((o ρ : ℤ) - Blocks.half S.L j + if ρ = κ then (t : ℤ) else 0 : ℤ) - (x₀ ρ).valMinAbs) : ℝ) : ℂ) • F ρ κ := fun {z} hz o ho t ht ↦ by
    have h1 : phi S.toDomSeq j (firstSite S j z) o + ((t : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) κ = shiftSite (firstSite S j z) fun i ↦ (o i : ℤ) - Blocks.half S.L j + if i = κ then (t : ℤ) else 0 := by
      funext i
      by_cases h : i = κ
      · subst h
        simp [phi, shiftSite, unit]
        ring
      · simp [phi, shiftSite, unit, h]
    have h2 : ∀ i, |relCoord (firstSite S j z) i| ≤ 1 / 4 := fun i ↦ by
      rw [relCoord, valMinAbs_firstSite hj, hN]
      push_cast
      rw [mul_div_mul_left _ _ hL.ne', abs_div, abs_of_pos hnn0, div_le_iff₀ hnn0]
      exact (hz i).trans_eq (by ring)
    rw [h1, cutoffAffineField_shiftSite a hx₀ F κ h2 fun i ↦ abs_offset_le hj hnn ho (Finset.mem_range.1 ht) κ i]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [valMinAbs_firstSite hj]
  have h0 : ∀ i, |(nc (0 : Site (nn (hS S) S.mT S.k j)) i : ℝ)| ≤ nn (hS S) S.mT S.k j / 4 := fun i ↦ by
    simp only [nc, Pi.zero_apply, ZMod.valMinAbs_zero, Int.cast_zero, abs_zero]
    positivity
  have hc : ((((S.L ^ j : ℕ) : ℂ)) ^ 5) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (pow_pos S.Lpos j).ne')
  rw [SFBounds.Qt, SFBounds.Qt, sum_Blk_offsets hj (firstSite_inLat hj y), sum_Blk_offsets hj (firstSite_inLat hj 0)]
  have hsum : ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), ∑ t ∈ Finset.range (S.L ^ j), cutoffAffineField a x₀ F κ (phi S.toDomSeq j (firstSite S j y) o + ((t : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) κ) =
      ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), ∑ t ∈ Finset.range (S.L ^ j), cutoffAffineField a x₀ F κ (phi S.toDomSeq j (firstSite S j 0) o + ((t : ℕ) : ZMod (SequenceAverages.N0 S)) • unit (SequenceAverages.N0 S) κ) +
        (((S.L ^ j : ℕ) : ℂ)) ^ 5 • ∑ ρ, ((a / 2 * (S.L : ℝ) ^ j * nc y ρ : ℝ) : ℂ) • F ρ κ := by
    have h1 : (((S.L ^ j : ℕ) : ℂ)) ^ 5 • ∑ ρ, ((a / 2 * (S.L : ℝ) ^ j * nc y ρ : ℝ) : ℂ) • F ρ κ = ∑ _o ∈ DiscretePoincare.box 4 (S.L ^ j), ∑ _t ∈ Finset.range (S.L ^ j), ∑ ρ, ((a / 2 * (S.L : ℝ) ^ j * nc y ρ : ℝ) : ℂ) • F ρ κ := by
      rw [Finset.sum_const, Finset.sum_const, DiscretePoincare.card_box, Finset.card_range, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ]
      push_cast
      ring_nf
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o ho ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hfield hy o ho t ht, hfield h0 o ho t ht, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← add_smul]
    congr 1
    simp only [nc, Pi.zero_apply, ZMod.valMinAbs_zero]
    push_cast
    ring
  rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [NeZero N] in
/-- An average is at most the bound of the field. -/
theorem norm_Qt_le_of_le (hj : j ≤ S.k) {A : Form1 N (SequenceAverages.N0 S)} {m : ℝ} (hA : ∀ μ x, ‖A μ x‖ ≤ m) {y : Site (SequenceAverages.N0 S)} (hy : Blocks.InLat S.L j y) (κ : Fin 4) : ‖SFBounds.Qt S A j y κ‖ ≤ m := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  rw [SFBounds.Qt, sum_Blk_offsets hj hy, norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ (by push_cast; positivity)]
  refine (norm_sum_le_of_le (n := fun _ ↦ (S.L : ℝ) ^ j * m) _ fun o _ ↦ (norm_sum_le_of_le (n := fun _ ↦ m) _ fun t _ ↦ hA _ _).trans_eq ?_).trans_eq ?_
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  · rw [Finset.sum_const, DiscretePoincare.card_box, nsmul_eq_mul]
    push_cast
    ring

end Average

/-! ### The data -/

/-- The data of a fine field at a bond of the torus sequence. -/
theorem Lseq_zoneBond {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) (A : Form1 N (SequenceAverages.N0 S)) (y : Site (nn (hS S) S.mT S.k j)) (κ : Fin 4) :
    RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (zoneBond S Q hj y κ) A = ((sp S.L S.k j : ℝ) : ℂ) • SFBounds.Qt S A j (firstSite S j y) κ := by
  have h1 : BlockFormDirichlet.LayerBump.initialFine (zoneT S Q univ j hj) (zoneBond S Q hj y κ) = firstSite S j y := by
    change crd S 0 (levelPoint S j y) = _
    rw [← ef_firstSite hj y]
    exact crd_zero_emb S _
  refine (RemainderLink.Lseq_apply (S := zoneT S Q univ j hj) _ _ _ _ A).trans (congrArg (((sp S.L S.k j : ℝ) : ℂ) • ·) ((Qseq_oneC_Qt (zoneT S Q univ j hj) A (zoneBond S Q hj y κ)).trans ?_))
  rw [h1]
  rfl

/-- **The data of the affine field** (Core, the proof of `lem:cell-energy`): for a torus of at least `32` points of `T^{(j)}` per side and a base point near the origin, the data `B̃ = a_j Q_j L̃` are at most `C a_j² N f`, and at the bonds within a quarter of the side they are `g_κ + ∑_ρ n_ρ(y) H_{ρκ}` with `|H| ≤ a_j² f`. -/
theorem exists_cutoffAffineField_data : ∃ C : ℝ, 0 < C ∧ ∀ {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k), 32 ≤ nn (hS S) S.mT S.k j → ∀ {x₀ : Site (SequenceAverages.N0 S)}, (∀ i, |relCoord x₀ i| ≤ 1 / 16) →
    ∀ {F : Fin 4 → Fin 4 → Mat} {f : ℝ}, (∀ κ ν, ‖F κ ν‖ ≤ f) → ∃ (g : Fin 4 → Mat) (H : Fin 4 → Fin 4 → Mat), (∀ ρ κ, ‖H ρ κ‖ ≤ sp S.L S.k j ^ 2 * f) ∧
      (∀ κ (y : Site (nn (hS S) S.mT S.k j)), (∀ i, |(nc y i : ℝ)| ≤ nn (hS S) S.mT S.k j / 4) → RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (zoneBond S Q hj y κ) (cutoffAffineField (a0 S) x₀ F) = g κ + ∑ ρ, (nc y ρ : ℝ) • H ρ κ) ∧
      (∀ κ y, ‖RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) RelativeAverage.oneC (zoneBond S Q hj y κ) (cutoffAffineField (a0 S) x₀ F)‖ ≤ C * (sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f)) ∧
      ∀ κ (y : Site (nn (hS S) S.mT S.k j)), ‖g κ + ∑ ρ, (nc y ρ : ℝ) • H ρ κ‖ ≤ C * (sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f) := by
  obtain ⟨C, hC, hbound⟩ := exists_cutoffAffineField_bounds (N := N)
  refine ⟨C + 2, by positivity, fun {S hG} Q {j} hj hnn {x₀} hx₀ {F f} hF ↦ ?_⟩
  have hsp : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hspa : sp S.L S.k j = (S.L : ℝ) ^ j * a0 S := rfl
  have hf : 0 ≤ f := (norm_nonneg _).trans (hF 0 0)
  have hnn0 : (0 : ℝ) < nn (hS S) S.mT S.k j := by exact_mod_cast (by omega : 0 < nn (hS S) S.mT S.k j)
  have hN16 : 16 ≤ SequenceAverages.N0 S := by
    rw [N0_eq_mul_nn S hj]
    have := Nat.mul_le_mul (Nat.one_le_pow j S.L S.Lpos) hnn
    omega
  have hN : ((SequenceAverages.N0 S : ℕ) : ℝ) = (S.L : ℝ) ^ j * nn (hS S) S.mT S.k j := by rw [N0_eq_mul_nn S hj]; push_cast; rfl
  have hval := (hbound (SequenceAverages.N0 S) hN16 (a0_pos S) hx₀ hF).1
  have hB : ∀ κ y, ‖((sp S.L S.k j : ℝ) : ℂ) • SFBounds.Qt S (cutoffAffineField (a0 S) x₀ F) j (firstSite S j y) κ‖ ≤ C * (sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f) := fun κ y ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsp]
    refine (mul_le_mul_of_nonneg_left (norm_Qt_le_of_le hj hval (firstSite_inLat hj y) κ) hsp.le).trans_eq ?_
    rw [hN, hspa]
    ring
  have hH : ∀ ρ κ, ‖((sp S.L S.k j ^ 2 / 2 : ℝ) : ℂ) • F ρ κ‖ ≤ sp S.L S.k j ^ 2 / 2 * f := fun ρ κ ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hF ρ κ) (by positivity)
  refine ⟨fun κ ↦ ((sp S.L S.k j : ℝ) : ℂ) • SFBounds.Qt S (cutoffAffineField (a0 S) x₀ F) j (firstSite S j 0) κ, fun ρ κ ↦ ((sp S.L S.k j ^ 2 / 2 : ℝ) : ℂ) • F ρ κ, fun ρ κ ↦ (hH ρ κ).trans ?_, fun κ y hy ↦ ?_, fun κ y ↦ ?_, fun κ y ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right (half_le_self (by positivity)) hf
  · have h2 : ((sp S.L S.k j : ℝ) : ℂ) • SFBounds.Qt S (cutoffAffineField (a0 S) x₀ F) j (firstSite S j y) κ =
        ((sp S.L S.k j : ℝ) : ℂ) • SFBounds.Qt S (cutoffAffineField (a0 S) x₀ F) j (firstSite S j 0) κ + ∑ ρ, (nc y ρ : ℝ) • (((sp S.L S.k j ^ 2 / 2 : ℝ) : ℂ) • F ρ κ) := ?_
    · exact (Lseq_zoneBond Q hj _ y κ).trans h2
    rw [Qt_cutoffAffineField hj hnn (a0 S) hx₀ F κ hy, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← Complex.coe_smul, smul_smul, smul_smul]
    congr 1
    rw [hspa]
    push_cast
    ring
  · exact (le_of_eq (congrArg norm (Lseq_zoneBond Q hj _ y κ))).trans <| (hB κ y).trans (mul_le_mul_of_nonneg_right (by linarith only) (by positivity))
  · have h1 : ‖∑ ρ, (nc y ρ : ℝ) • (((sp S.L S.k j ^ 2 / 2 : ℝ) : ℂ) • F ρ κ)‖ ≤ 2 * (sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f) := by
      refine (norm_sum_le_of_le (n := fun _ ↦ nn (hS S) S.mT S.k j / 2 * (sp S.L S.k j ^ 2 / 2 * f)) _ fun ρ _ ↦ ?_).trans ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (Cover.abs_nc_le y ρ) (hH ρ κ) (norm_nonneg _) (by positivity)
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        have h2 : 0 ≤ sp S.L S.k j ^ 2 * nn (hS S) S.mT S.k j * f := by positivity
        linarith only [h2]
    refine (norm_add_le _ _).trans ((add_le_add (hB κ 0) h1).trans_eq (by ring))

end CoreLean.WilsonLoop

end
