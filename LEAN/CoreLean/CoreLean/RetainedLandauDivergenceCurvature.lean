import CoreLean.RetainedLandauDivergenceVertexBounds
import CoreLean.VecCommutatorIII

/-! The two curvature factors in the weak divergence-form vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete LatticePaths Matrix Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" x "]" => vectorBlockSpacing S x

/-- An inverse adjoint action differs from the identity by a term
controlled by the original matrix's distance to the identity. -/
theorem landau_Ad_inv_near_one (W : Matˣ) (hW : ‖(W : Mat) - 1‖ ≤ 1 / 2) (Z : Mat) :
    ‖Ad W⁻¹ Z - Z‖ ≤ 4 * ‖(W : Mat) - 1‖ * ‖Z‖ := by
  let Wi : Mat := ↑W⁻¹
  have hWiW : Wi * (W : Mat) = 1 := by simp [Wi]
  have he : Wi - 1 = Wi * (1 - (W : Mat)) := by rw [Matrix.mul_sub, Matrix.mul_one, hWiW]
  have hNorm : ‖Wi - 1‖ ≤ ‖Wi‖ * ‖(W : Mat) - 1‖ := by
    rw [he, ← norm_neg ((W : Mat) - 1), neg_sub]
    exact norm_mul_le _ _
  have hWi : ‖Wi‖ ≤ 2 := by
    have h₁ : ‖Wi‖ ≤ ‖Wi - 1‖ + ‖(1 : Mat)‖ := by
      calc
        ‖Wi‖ = ‖(Wi - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    nlinarith [norm_one_mat_le (N := N),
      mul_le_mul_of_nonneg_left hW (norm_nonneg Wi)]
  have hE : Ad W⁻¹ Z - Z = Wi * (Z * ((W : Mat) - 1) - ((W : Mat) - 1) * Z) := by
    change Wi * Z * (W : Mat) - Z = _
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    rw [← Matrix.mul_assoc Wi (W : Mat) Z, hWiW, Matrix.one_mul, ← Matrix.mul_assoc]
    noncomm_ring
  rw [hE]
  have hInner : ‖Z * ((W : Mat) - 1) - ((W : Mat) - 1) * Z‖ ≤ 2 * ‖(W : Mat) - 1‖ * ‖Z‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq (by ring))
  exact ((norm_mul_le _ _).trans (mul_le_mul hWi hInner (norm_nonneg _) (by norm_num))).trans_eq (by ring)

private theorem landau_near_scale_lower (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (x z : Fine) (hz : Blocks.d1 x z ≤ 2) : S.toDomSeq.sc x - 1 ≤ S.toDomSeq.sc z := by
  have hOne : landauWeightOfRate (S := S) 0 (fun _ => 1) := by norm_num [landauWeightOfRate]
  have h := (landau_near_weight_spacing le_rfl hRM (fun _ => 1) hOne x z hz).2
  have hL : (1 : ℝ) < S.L := by exact_mod_cast (show 1 < S.L by have := S.three_le_L; omega)
  by_contra! hh
  have hlt : S.toDomSeq.sc z + 1 < S.toDomSeq.sc x := by omega
  have hp := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hL hlt) (a0_pos S)
  rw [pow_succ] at hp
  apply hp.not_ge
  exact h.trans_eq (by unfold vectorBlockSpacing; ring)

set_option maxRecDepth 4096 in
private theorem landau_plaquette_of_near {V : Config N (SequenceAverages.N0 S)}
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (x z : Fine) (μ ν : Fin 4) (h₀ : Blocks.d1 x z ≤ 2)
    (h₁ : Blocks.d1 x (z + unit _ μ) ≤ 2) (h₂ : Blocks.d1 x (z + unit _ ν) ≤ 2)
    (h₃ : Blocks.d1 x (z + unit _ μ + unit _ ν) ≤ 2) :
    ‖(plaq V μ ν z : Mat) - 1‖ ≤ 1 / 4 ∧
      ‖(plaq V μ ν z : Mat) - 1‖ ≤ (1 / 4 : ℝ) * ((S.L : ℝ) * (a0 S / spacing[x]))^2 := by
  let j := S.toDomSeq.sc x - 1
  have hj : j ≤ S.k := (Nat.sub_le _ _).trans (S.toDomSeq.sc_le x)
  have hΩ : PlaqIn (S.toDomSeq.Ω j) μ ν z :=
    ⟨(S.toDomSeq.mem_iff z j).2 (landau_near_scale_lower hRM x z h₀),
      (S.toDomSeq.mem_iff _ j).2 (landau_near_scale_lower hRM x _ h₁),
      (S.toDomSeq.mem_iff _ j).2 (landau_near_scale_lower hRM x _ h₂),
      (S.toDomSeq.mem_iff _ j).2 (landau_near_scale_lower hRM x _ h₃)⟩
  have hsp : sp S.L S.k j = a0 S * (S.L : ℝ)^j := by unfold a0 sp; ring
  have ha := a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hspPos : 0 < sp S.L S.k j := by rw [hsp]; exact mul_pos ha (pow_pos (zero_lt_one.trans_le hL) _)
  have hPl := plaqBound_all (by positivity) (hP j hj) μ ν z hΩ
  have hCap : a0 S / sp S.L S.k j ≤ 1 := (div_le_one hspPos).mpr (by
    rw [hsp]
    exact le_mul_of_one_le_right ha.le (one_le_pow₀ hL))
  have hInv : a0 S / sp S.L S.k j ≤ (S.L : ℝ) * (a0 S / spacing[x]) := by
    have hAx : spacing[x] ≤ (S.L : ℝ) * sp S.L S.k j := by
      unfold vectorBlockSpacing
      rw [hsp]
      have hh : S.toDomSeq.sc x ≤ j + 1 := by dsimp only [j]; omega
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hh) ha.le).trans_eq (by rw [pow_succ]; ring)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (vectorBlockSpacing_pos S x)).mpr
    calc
      _ ≤ (a0 S / sp S.L S.k j) * ((S.L : ℝ) * sp S.L S.k j) :=
        mul_le_mul_of_nonneg_left hAx (div_nonneg ha.le hspPos.le)
      _ = _ := by field_simp [hspPos.ne']
  exact ⟨hPl.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ha.le hspPos.le) hCap 2) (by norm_num)).trans_eq (by norm_num)),
    hPl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg ha.le hspPos.le) hInv 2) (by norm_num))⟩

private theorem landau_curvature_factor (x : Fine) {δ Z : ℝ} (hZ : 0 ≤ Z)
    (hδ : δ ≤ (1 / 4 : ℝ) * ((S.L : ℝ) * (a0 S / spacing[x]))^2) :
    ((a0 S)^2)⁻¹ * (16 * δ * Z) ≤ 4 * (S.L : ℝ)^2 * spacing[x]⁻¹^2 * Z := by
  have ha := a0_pos S
  have hx := vectorBlockSpacing_pos S x
  calc
    _ ≤ ((a0 S)^2)⁻¹ * (16 * ((1 / 4 : ℝ) * ((S.L : ℝ) * (a0 S / spacing[x]))^2) * Z) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ (by norm_num)) hZ) (by positivity)
    _ = _ := by field_simp [ha.ne', hx.ne'] <;> ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3100000 in
-- Compare the parallel transports around the forward and backward plaquettes.
/-- The two curvature terms in the weak vertex lose two powers of the
local spacing under the manuscript's scaled plaquette bound. -/
theorem retained_landau_vertex_curvature {V : Config N (SequenceAverages.N0 S)}
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hP : ∀ j ≤ S.k, PlaqBound V (S.toDomSeq.Ω j) ((1 / 4 : ℝ) * (a0 S / sp S.L S.k j)^2))
    (hTr : ∀ (μ : Fin 4) (z : Fine) (Z : Mat),
      ‖Ad (V μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (V μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (f : Scalars) (x : Fine) (μ ν : Fin 4) :
    ‖D1 (aC S) V (D0 (aC S) V f) μ ν x‖ ≤
      4 * (S.L : ℝ)^2 * spacing[x]⁻¹^2 * ‖f (x + unit _ μ + unit _ ν)‖ ∧
    ‖kappaT (aC S) V μ ν f x‖ ≤ 4 * (S.L : ℝ)^2 * spacing[x]⁻¹^2 * ‖f (x - unit _ μ - unit _ ν)‖ := by
  have hPair (p : Fine) (Z : Mat) :
      ‖Ad (V ν p * V μ (p + unit _ ν)) Z‖ ≤ 4 * ‖Z‖ := by
    rw [Ad_mul]
    have h := (hTr ν p (Ad (V μ (p + unit _ ν)) Z)).1.trans
      (mul_le_mul_of_nonneg_left (hTr μ (p + unit _ ν) Z).1 (by norm_num))
    exact h.trans_eq (by ring)
  have hPairInv (p : Fine) (Z : Mat) :
      ‖Ad (V ν p * V μ (p + unit _ ν))⁻¹ Z‖ ≤ 4 * ‖Z‖ := by
    rw [_root_.mul_inv_rev, Ad_mul]
    have h := (hTr μ (p + unit _ ν) (Ad (V ν p)⁻¹ Z)).2.trans
      (mul_le_mul_of_nonneg_left (hTr ν p Z).2 (by norm_num))
    exact h.trans_eq (by ring)
  have hC : ‖aC S‖ = a0 S := by
    change ‖(a0 S : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
  constructor
  · have hx₀ : Blocks.d1 x x ≤ 2 := by rw [d1_self]; norm_num
    have hx₁ : Blocks.d1 x (x + unit _ μ) ≤ 2 := (d1_add_unit_le x μ).trans (by norm_num)
    have hx₂ : Blocks.d1 x (x + unit _ ν) ≤ 2 := (d1_add_unit_le x ν).trans (by norm_num)
    have hx₃ : Blocks.d1 x (x + unit _ μ + unit _ ν) ≤ 2 :=
      (d1_triangle _ (x + unit _ μ) _).trans
        (Nat.add_le_add (d1_add_unit_le x μ) (d1_add_unit_le (x + unit _ μ) ν))
    obtain ⟨hSmall, hScaled⟩ := landau_plaquette_of_near hRM hP x x μ ν hx₀ hx₁ hx₂ hx₃
    let Z := f (x + unit _ μ + unit _ ν)
    let T := Ad (V ν x * V μ (x + unit _ ν)) Z
    have hAd := VecCommutatorIII.Ad_near_one (plaq V μ ν x) (hSmall.trans (by norm_num)) T
    rw [D1_D0, norm_smul, norm_inv, norm_pow, hC]
    change ((a0 S)^2)⁻¹ * ‖Ad (plaq V μ ν x) T - T‖ ≤ _
    calc
      _ ≤ ((a0 S)^2)⁻¹ * (4 * ‖(plaq V μ ν x : Mat) - 1‖ * ‖T‖) :=
        mul_le_mul_of_nonneg_left hAd (by positivity)
      _ ≤ ((a0 S)^2)⁻¹ * (4 * ‖(plaq V μ ν x : Mat) - 1‖ * (4 * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hPair x Z) (by positivity)) (by positivity)
      _ = ((a0 S)^2)⁻¹ * (16 * ‖(plaq V μ ν x : Mat) - 1‖ * ‖Z‖) := by ring
      _ ≤ _ := landau_curvature_factor x (norm_nonneg _) hScaled
  · let z := x - unit _ μ - unit _ ν
    have hx₀ : Blocks.d1 x z ≤ 2 :=
      (d1_triangle _ (x - unit _ μ) _).trans
        (Nat.add_le_add (d1_sub_unit_le x μ) (d1_sub_unit_le (x - unit _ μ) ν))
    have hx₁ : Blocks.d1 x (z + unit _ μ) ≤ 2 := by
      rw [show z + unit _ μ = x - unit _ ν by dsimp only [z]; abel]
      exact (d1_sub_unit_le x ν).trans (by norm_num)
    have hx₂ : Blocks.d1 x (z + unit _ ν) ≤ 2 := by
      rw [show z + unit _ ν = x - unit _ μ by dsimp only [z]; abel]
      exact (d1_sub_unit_le x μ).trans (by norm_num)
    have hx₃ : Blocks.d1 x (z + unit _ μ + unit _ ν) ≤ 2 := by
      rw [show z + unit _ μ + unit _ ν = x by dsimp only [z]; abel, d1_self]
      norm_num
    obtain ⟨hSmall, hScaled⟩ := landau_plaquette_of_near hRM hP x z μ ν hx₀ hx₁ hx₂ hx₃
    let Z := f z
    let T := Ad (plaq V μ ν z)⁻¹ Z - Z
    have hAd := landau_Ad_inv_near_one (plaq V μ ν z) (hSmall.trans (by norm_num)) Z
    rw [kappaT, norm_smul, norm_inv, norm_pow, hC]
    change ((a0 S)^2)⁻¹ * ‖Ad (V ν z * V μ (z + unit _ ν))⁻¹ T‖ ≤ _
    calc
      _ ≤ ((a0 S)^2)⁻¹ * (4 * ‖T‖) := mul_le_mul_of_nonneg_left (hPairInv z T) (by positivity)
      _ ≤ ((a0 S)^2)⁻¹ * (4 * (4 * ‖(plaq V μ ν z : Mat) - 1‖ * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAd (by norm_num)) (by positivity)
      _ = ((a0 S)^2)⁻¹ * (16 * ‖(plaq V μ ν z : Mat) - 1‖ * ‖Z‖) := by ring
      _ ≤ _ := landau_curvature_factor x (norm_nonneg _) hScaled

end

end CoreLean.WalkLocal
