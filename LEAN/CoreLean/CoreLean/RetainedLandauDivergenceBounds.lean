import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.PairDirichletVectorGradient

/-! Weighted Green responses for the two derivative terms of the Landau vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
  Transports VecUnits WalkBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Form2 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD) (PairConcrete.aC_ne S)

/-- A two-form divergence is the backward contracted source, with the
diagonal omitted as in the definition of the covariant codifferential. -/
theorem landauTwoFormDivergence_eq (V : Config N (SequenceAverages.N0 S)) (K : Tensor) :
    Ds2 (a₀ : ℂ) V K =
      physicalVectorDivergence false (a₀ : ℂ) V (fun ν μ x => if ν ≠ μ then K ν μ x else 0) := by
  funext μ x
  rw [physicalVectorDivergence_apply]
  unfold Ds2
  apply Finset.sum_congr rfl
  intro ν _
  by_cases hν : ν ≠ μ
  · simp [hν, signedDiff]
  · simp [hν, signedDiff, Dbw, Ad]

/-- The signed physical tensor divergence as a linear map. -/
def physicalVectorDivergenceL (b : Bool) (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) : Tensor →ₗ[ℂ] Forms :=
  ∑ ν : Fin 4, (vectorSignedDiff b a V ν).comp (LinearMap.proj ν)

theorem physicalVectorDivergenceL_apply (b : Bool) (a : ℂ)
    (V : Config N (SequenceAverages.N0 S)) (J : Tensor) :
    physicalVectorDivergenceL b a V J = physicalVectorDivergence b a V J := by
  rw [physicalVectorDivergenceL, physicalVectorDivergence_eq_sum, LinearMap.sum_apply]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- Localize each tensor component once and sum both outputs using the same kernel estimate.
/-- The retained vector Green operator on either signed divergence of a
tensor, in any positive weight of the rate used by the Landau proposition. -/
theorem retained_landau_vector_divergence_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hβ₀ : 0 ≤ β₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hc : 0 ≤ c) (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (d : Bool) (J : Tensor) (hM : 0 ≤ M)
    (hJ : ∀ (p : Bp S) ν μ,
      w p * scalarCutoffNorm U p ε (determiningCutoff p) (J ν μ) ≤ spacing[p] ^ (-2 : ℝ) * M) :
    let C := max (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀)
    landauFieldNorm V w (Green[hG,V,ΩD] (physicalVectorDivergence d (a₀ : ℂ) V J)) ≤
      (S.L : ℝ) ^ (4 : ℝ) * C * c * M := by
  classical
  intro C
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let C₀ := 768 * Bβ * (1 + Z)
  let Λ (p : Bp S) := spacing[p] ^ (-2 : ℝ) * M / w p
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  let Jp (p : Bp S) : Tensor := fun ν μ => hmulL (determiningCutoff p) (J ν μ)
  let F := Green[hG,V,ΩD] ∘ₗ physicalVectorDivergenceL d (a₀ : ℂ) V
  let u := F J
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw.1 p).le
  have hPart (p : Bp S) (ν μ : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => Jp p ν μ) + ‖Jp p ν μ‖ ≤ Λ p :=
    (le_div_iff₀ (hw.1 p)).mpr (by rw [mul_comm]; exact hJ p ν μ)
  have hVal (p : Bp S) (ν μ : Fin 4) (z : Fine) : ‖Jp p ν μ z‖ ≤ Λ p :=
    (norm_le_pi_norm _ z).trans ((le_add_of_nonneg_left holderNorm_nonneg).trans (hPart p ν μ))
  have hHold (p : Bp S) (ν μ : Fin 4) :
      holderNorm S.L (S.toDomSeq.sc p.1) U ε (fun (_ : Unit) => Jp p ν μ) ≤ Λ p :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hPart p ν μ)
  have hSupp (p : Bp S) (ν μ : Fin 4) (z : Fine) (hz : aB S p ≤ (Blocks.dinf z p.1 : ℝ)) :
      Jp p ν μ z = 0 := by
    have h := (determiningCutoff_holder hRM p (β := 0) le_rfl (by norm_num)).supported z
      (by dsimp only [aB] at hz; exact_mod_cast hz)
    simp [Jp, hmulL, hmul, h]
  have hSplit : ∑ p : Bp S, Jp p = J := by
    funext ν μ z
    simp only [Finset.sum_apply]
    change (∑ p : Bp S, (determiningCutoff p z : ℂ) • J ν μ z) = J ν μ z
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, determiningCutoff_sum, Complex.ofReal_one, one_smul]
  have hResponse : u = ∑ p : Bp S, F (Jp p) := by
    change F J = _
    rw [← hSplit, map_sum]
  have hF (Q : Tensor) : F Q = Green[hG,V,ΩD] (physicalVectorDivergence d (a₀ : ℂ) V Q) :=
    congrArg Green[hG,V,ΩD] (physicalVectorDivergenceL_apply d (a₀ : ℂ) V Q)
  have hRows (y p : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
      ‖F (Jp p) i x‖ ≤ C₀ * spacing[y] ^ (1 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have hcut := determiningCutoff_holder hRM y (β := 0) le_rfl (by norm_num)
    have h := (hP.sourceHolder y p 0 le_rfl hβ₀ (determiningCutoff y) 1 Z
      (by norm_num) hZ hcut false d i 0 (Jp p) (Λ p) (hΛ p) (hSupp p) (hVal p)).1
    rw [← hF] at h
    have hNorm : ‖fun z => (determiningCutoff y z : ℂ) • F (Jp p) i z‖ ≤ _ :=
      (le_add_of_nonneg_left holderNorm_nonneg).trans h.1
    have hAt := (norm_le_pi_norm _ x).trans hNorm
    have hLower := determiningCutoff_lower hRM y x hx
    have hz : 0 ≤ determiningCutoff y x := (by norm_num : (0 : ℝ) ≤ 1 / 768).trans hLower
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hz] at hAt
    have hh := (mul_le_mul_of_nonneg_right hLower (norm_nonneg (F (Jp p) i x))).trans hAt
    rw [Real.rpow_one]
    dsimp only [C₀]
    linarith only [hh]
  have hGradRows (y p : Bp S) (i κ : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
      ‖vectorSignedDiff true (a₀ : ℂ) V κ (F (Jp p)) i x‖ ≤
        (2 * B'₀) * spacing[y] ^ (0 : ℝ) * Real.exp (-(r * dB S y p)) * Λ p := by
    have h := (hP.sourcePointwise y p x hx true d i κ (Jp p) (Λ p) (hΛ p) (hVal p)).2
      (hSupp p) (Λ p) (hΛ p) (hHold p)
    rw [← hF] at h
    exact h.trans_eq (by rw [Real.rpow_zero]; ring)
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p] ^ (-2 : ℝ) * M := by
    rw [show w p * Λ p = spacing[p] ^ (-2 : ℝ) * M by dsimp only [Λ]; field_simp [(hw.1 p).ne']]
  have hKernel (y : Bp S) {B q v : ℝ} (hB : 0 ≤ B)
      (hv : v ≤ ∑ p : Bp S, B * spacing[y] ^ q * Real.exp (-(r * dB S y p)) * Λ p) :
      w y * v ≤ (S.L : ℝ) ^ (4 : ℝ) * B * c * spacing[y] ^ ((-2 : ℝ) + q) * M := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
      (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
      (δ := r) (θ := r / 8) (B₀ := B) (p := q) hL (a0_pos S) S.RMS_pos hScale
      (by norm_num : |(-2 : ℝ)| ≤ 4) hB hM (dB_nonneg S)
      (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le) hΛ
      (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p) (y := y) (hSum y)
      (by simpa only [mul_comm a₀, aB] using hv)
    simpa only [mul_comm a₀, aB] using h
  have hValue (y : Bp S) (i : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
      w y * ‖u i x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * C₀ * c * spacing[y] ^ (-1 : ℝ) * M := by
    have h := hKernel y hC₀ (q := 1) (v := ‖u i x‖) (by
      rw [hResponse, Finset.sum_apply, Finset.sum_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hRows y p i x hx))
    simpa only [show (-2 : ℝ) + 1 = -1 by norm_num] using h
  have hGrad (y : Bp S) (i κ : Fin 4) (x : Fine) (hx : x ∈ block[y]) :
      w y * ‖vectorSignedDiff true (a₀ : ℂ) V κ u i x‖ ≤
        (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * spacing[y] ^ (-2 : ℝ) * M := by
    have h := hKernel y (show 0 ≤ 2 * B'₀ by positivity)
      (q := 0) (v := ‖vectorSignedDiff true (a₀ : ℂ) V κ u i x‖) (by
        rw [hResponse, map_sum, Finset.sum_apply, Finset.sum_apply]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => hGradRows y p i κ x hx))
    simpa only [add_zero] using h
  have hSp (x : Fine) :
      vectorBlockSpacing S x = spacing[⟨bc S.toDomSeq x, bc_mem_detB S x⟩] := by
    unfold vectorBlockSpacing aB
    rw [sc_bc]
  -- Convert the two output orders to the field norm at their determining blocks.
  rw [← hF]
  apply max_le
  · apply landauValueNorm_le
    intro i x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    rw [hSp x, show -(-1 : ℝ) = 1 by norm_num, Real.rpow_one]
    change w y * spacing[y] * ‖u i x‖ ≤ _
    have h := hValue y i x (mem_blk_bc S x)
    rw [Real.rpow_neg_one] at h
    calc
      _ = spacing[y] * (w y * ‖u i x‖) := by ring
      _ ≤ spacing[y] * ((S.L : ℝ) ^ (4 : ℝ) * C₀ * c * spacing[y]⁻¹ * M) :=
        mul_le_mul_of_nonneg_left h (hSpacing y).le
      _ = (S.L : ℝ) ^ (4 : ℝ) * C₀ * c * M * (spacing[y] * spacing[y]⁻¹) := by ring
      _ = (S.L : ℝ) ^ (4 : ℝ) * C₀ * c * M := by rw [mul_inv_cancel₀ (hSpacing y).ne', mul_one]
      _ ≤ _ := by dsimp only [C, C₀, Z]; gcongr; exact le_max_left _ _
  · apply landauValueNorm_le
    intro i x
    let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    rw [hSp x, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hDer : vectorSignedDiff true (a₀ : ℂ) V i.1 u i.2 x = Dfw (a₀ : ℂ) V i.1 (u i.2) x := by
      rw [vectorSignedDiff_apply]
      rfl
    change w y * spacing[y]^2 * ‖Dfw (a₀ : ℂ) V i.1 (u i.2) x‖ ≤ _
    rw [← hDer]
    have h := hGrad y i.2 i.1 x (mem_blk_bc S x)
    rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast] at h
    calc
      _ = spacing[y]^2 * (w y * ‖vectorSignedDiff true (a₀ : ℂ) V i.1 u i.2 x‖) := by ring
      _ ≤ spacing[y]^2 * ((S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * (spacing[y]^2)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * M * (spacing[y]^2 * (spacing[y]^2)⁻¹) := by ring
      _ = (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c * M :=
        by rw [mul_inv_cancel₀ (pow_pos (hSpacing y) 2).ne', mul_one]
      _ ≤ _ := by dsimp only [C]; gcongr; exact le_max_right _ _

end

end CoreLean.WalkLocal
