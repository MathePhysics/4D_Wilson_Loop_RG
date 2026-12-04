import CoreLean.RetainedGlobalHolder
import CoreLean.RetainedLandauDivergenceConclusion

/-! The manuscript coefficients for the divergence-form tensor and gradient responses. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "a₀" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Fg[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

/-- The two coefficients used in the scalar vertex estimate are bounded
by the corresponding coefficients of the global weighted lemmas. -/
theorem retained_landau_vertex_coefficients_le_global (S : SeqDom)
    {r B₀ Bβ : ℝ} (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hBβ : 0 ≤ Bβ) :
    let c := S.toContSeq.c1 (1 / 2) (r / 2)
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    (S.L : ℝ)^(4 : ℝ) * B₀ * c ≤ retainedGlobalBoundConstant S r B₀ ∧
    ((48 + 288 * (S.L : ℝ)) * ((S.L : ℝ)^2 * Real.exp ((r / 8) * (16 * S.L))) *
      ((S.L : ℝ)^(4 : ℝ) * Bβ * (1 + Z) * c)) / 4 ≤
      retainedGlobalSourceHolderConstant S r B₀ Bβ := by
  intro c Z
  let l := (S.L : ℝ)
  have hl₃ : 3 ≤ l := by
    change (3 : ℝ) ≤ S.L
    exact_mod_cast S.three_le_L
  have hl : 1 ≤ l := by linarith
  have hl₀ : 0 ≤ l := by linarith
  have hc : 0 ≤ c := by dsimp only [c, Summation.ContSeq.c1]; positivity
  have hB : 0 ≤ retainedGlobalBoundConstant S r B₀ := by
    unfold retainedGlobalBoundConstant
    change 0 ≤ (1 + 2 * Real.exp r) * (l^4 * B₀ * c)
    positivity
  simp only [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
  constructor
  · exact le_mul_of_one_le_left (by change 0 ≤ l^4 * B₀ * c; positivity)
      (by linarith only [(Real.exp_pos r).le])
  · have hRate : (r / 8) * (16 * l) ≤ r * l^4 := by
      have hQuad : 2 * l ≤ l^2 := by nlinarith only [hl₃, sq_nonneg (l - 3)]
      have hPow : l^2 ≤ l^4 := pow_le_pow_right₀ hl (by decide)
      nlinarith only [mul_le_mul_of_nonneg_left (hQuad.trans hPow) hr]
    have hFactor : (48 + 288 * l) / 4 ≤ 2^7 * l^10 := by
      have hPow : l ≤ l^10 := by simpa only [pow_one] using pow_le_pow_right₀ hl (show 1 ≤ 10 by decide)
      norm_num
      linarith only [hl, hPow]
    let k := l^6 * (1 + Z) * c * Bβ
    have hk : 0 ≤ k := by dsimp only [k, Z]; positivity
    change (48 + 288 * l) * (l^2 * Real.exp ((r / 8) * (16 * l))) *
      (l^4 * Bβ * (1 + Z) * c) / 4 ≤ _
    calc
      _ = (48 + 288 * l) / 4 * Real.exp ((r / 8) * (16 * l)) * k := by dsimp only [k]; ring
      _ ≤ (2^7 * l^10 * Real.exp (r * l^4)) * k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hFactor (Real.exp_le_exp.2 hRate) (Real.exp_pos _).le (by positivity)) hk
      _ = retainedHolderNeighbourConstant S r * (2^7 * l^6 * (Z + 1) * c * Bβ) := by
        unfold retainedHolderNeighbourConstant
        change (2^7 * l^10 * Real.exp (r * l^4)) * k =
          l^10 * Real.exp (r * l^4) * (2^7 * l^6 * (Z + 1) * c * Bβ)
        dsimp only [k]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg (by positivity) hB))
        (by unfold retainedHolderNeighbourConstant; positivity)

private theorem landauLocalHolderNorm_le_of_select {ι κ : Type} [Finite ι] [Finite κ]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β σ : ℝ) (f : ι → Scalars) (g : κ → Scalars)
    (hSelect : ∀ i, (∃ j, f i = g j) ∨ f i = 0) :
    landauLocalHolderNorm V w β σ f ≤ landauLocalHolderNorm V w β σ g := by
  choose A H hA hH hTotal hVal hDiff using fun y => local_box_envelopes V w hw β σ g y
  refine retained_local_holder_norm_le V w (fun y => (hw y).le) β σ f A H _ hA hH ?_ ?_ ?_
  · intro y i x hx
    rcases hSelect i with ⟨j, hj⟩ | hi
    · rw [hj]
      exact hVal y j x hx
    · rw [hi, Pi.zero_apply, norm_zero]
      exact hA y
  · intro y i x x' path hx hx' hne hLen hPath
    rcases hSelect i with ⟨j, hj⟩ | hi
    · rw [hj]
      exact hDiff y j x x' path hx hx' hne hLen hPath
    · rw [hi, Pi.zero_apply, Pi.zero_apply]
      have hZero : Ad (V.hol path) (0 : Mat) = 0 := by simp [Ad]
      rw [hZero, sub_zero, norm_zero]
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _) (hH y)
  · intro y
    have ha : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
    calc
      _ = spacing[y]^(-σ) * (w y * (A y + H y)) := by ring
      _ ≤ spacing[y]^(-σ) * (spacing[y]^σ * landauLocalHolderNorm V w β σ g) :=
        mul_le_mul_of_nonneg_left (hTotal y) (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]

private theorem retained_landau_value_bound_of_local {ι : Type} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ y, 0 < w y)
    (β σ : ℝ) (f : ι → Scalars) {M : ℝ} (hM : landauLocalHolderNorm V w β σ f ≤ M) :
    RetainedWeightedValueBound w σ f M := by
  intro y i x hx
  obtain ⟨A, H, hA, hH, hTotal, hVal, _⟩ := local_box_envelopes V w hw β σ f y
  have hInside : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := by
    exact_mod_cast dinf_lt_of_blk S hx
  have hp := mul_pos (a0_pos S) (aB_pos S y)
  exact (mul_le_mul_of_nonneg_left ((hVal i x hInside).trans (le_add_of_nonneg_right hH))
    (hw y).le).trans (hTotal.trans (mul_le_mul_of_nonneg_left hM (Real.rpow_nonneg hp.le _)))

set_option maxHeartbeats 2000000 in
-- Normalize the pointwise estimates at the actual determining block.
private theorem retained_landau_fieldNorm_le_of_weighted {V : Config N (SequenceAverages.N0 S)}
    (w : Bp S → ℝ) (f : Forms) {M : ℝ}
    (hVal : RetainedWeightedValueBound w (-1) f M)
    (hDiff : ∀ κ, RetainedWeightedValueBound w (-2) (vectorSignedDiff true (a₀ : ℂ) V κ f) M) :
    landauFieldNorm V w f ≤ M := by
  have hSpacing (x : Fine) :
      vectorBlockSpacing S x = spacing[⟨bc S.toDomSeq x, bc_mem_detB S x⟩] := by
    unfold vectorBlockSpacing aB
    rw [sc_bc]
  have normalize (x : Fine) (σ : ℝ) (u : ℝ)
      (h : landauSiteWeight w x * u ≤ vectorBlockSpacing S x ^ σ * M) :
      landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * u ≤ M := by
    have ha := vectorBlockSpacing_pos S x
    calc
      _ = vectorBlockSpacing S x ^ (-σ) * (landauSiteWeight w x * u) := by ring
      _ ≤ vectorBlockSpacing S x ^ (-σ) * (vectorBlockSpacing S x ^ σ * M) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg ha.le _)
      _ = _ := by rw [← mul_assoc, ← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero, one_mul]
  apply max_le
  · apply landauValueNorm_le
    intro i x
    apply normalize
    rw [hSpacing]
    exact hVal _ i x (mem_blk_bc S x)
  · apply landauValueNorm_le
    intro i x
    apply normalize
    rw [hSpacing]
    have hDifference : vectorSignedDiff true (a₀ : ℂ) V i.1 f i.2 x =
        Dfw (aC S) V i.1 (f i.2) x := by
      rw [vectorSignedDiff_apply]
      rfl
    change landauSiteWeight w x * ‖Dfw (aC S) V i.1 (f i.2) x‖ ≤ _
    rw [← hDifference]
    exact hDiff i.1 _ i.2 x (mem_blk_bc S x)

set_option maxHeartbeats 2500000 in
-- Use the two physical estimates on the same tensor, with their respective weights.
/-- A signed vector divergence has the field bound with the two coefficients
from the weighted and mixed Hölder lemmas. -/
theorem retained_landau_vector_divergence_field_bound {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α β r B₀ Bβ B'₀ B'β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hBounds : VectorPhysicalPropagatorClaims hG ΩD U (expMul 1 X U) r β β B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM) (d : Bool)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (f : TwoForms) {M : ℝ} (hM : 0 ≤ M)
    (hf : landauLocalHolderNorm (expMul 1 X U) w β (-2) (fun i : Fin 4 × Fin 4 => f i.1 i.2) ≤ M) :
    let V := expMul 1 X U
    landauFieldNorm V w (Fg[hG,V,ΩD] (physicalVectorDivergence d (a₀ : ℂ) V f)) ≤
      (retainedGlobalBoundConstant S r B₀ + retainedGlobalMixedHolderConstant S r B₀ B'₀) * M := by
  intro V
  let Bg := retainedGlobalBoundConstant S r B₀
  let Bh := retainedGlobalMixedHolderConstant S r B₀ B'₀
  let B := (S.L : ℝ)^4 * B₀ * S.toContSeq.c1 (1 / 2) (r / 2)
  have hB : 0 ≤ B := by dsimp only [B, Summation.ContSeq.c1]; positivity
  have hBg : 0 ≤ Bg := by
    change 0 ≤ (1 + 2 * Real.exp r) * B
    positivity
  have hBg' : B ≤ Bg :=
    le_mul_of_one_le_left hB (by linarith only [(Real.exp_pos r).le])
  have hBh : 0 ≤ Bh := by dsimp only [Bh, retainedGlobalMixedHolderConstant, Summation.ContSeq.c1]; positivity
  have hV := retained_global_vector_divergence_bounds hG hBounds hr hB₀ hSep hSum d w hw
    (-2) (by norm_num) f M hM (retained_landau_value_bound_of_local V w hw.1 β _ _ hf)
  have hD := retained_global_vector_mixed_holder_bounds hG U X hU hα hReg hBounds
    hr hβ hβ₁ hB₀ hB'₀ hSep hSum hRM d w hw (-2) (by norm_num) f
  have hGap (y : Bp S) (σ : ℝ) : 0 ≤ spacing[y]^σ :=
    Real.rpow_nonneg (mul_pos (a0_pos S) (aB_pos S y)).le _
  apply retained_landau_fieldNorm_le_of_weighted
  · intro y i x hx
    have h := hV y i x hx
    rw [show (-2 : ℝ) + 1 = -1 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hBg'.trans (le_add_of_nonneg_right hBh)) hM) (hGap y (-1)))
  · intro κ y i x hx
    exact (hD κ y i x hx).trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hf hBh).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hBg) hM)) (hGap y (-2)))

set_option maxHeartbeats 2500000 in
-- Normalize the diagonal and off-diagonal source arrays before applying the common bound.
/-- The retained propagator estimates for a tensor divergence and a
scalar gradient, using the manuscript's global coefficients. -/
theorem retained_landau_canonical_divergence_responses {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (X : Forms) {α β r B₀ Bβ B'₀ B'β : ℝ}
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hα : 32 * (S.L : ℝ) * α ≤ 1) (hReg : RegA S.toDomSeq X α)
    (hBounds : VectorPhysicalPropagatorClaims hG ΩD U (expMul 1 X U) r β β B₀ Bβ B'₀ B'β)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β ≤ 1) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀)
    (hSep : 32 * Real.log S.L / r ≤ RM) (hSum : S.toContSeq.r1 (1 / 2) (r / 2) ≤ RM)
    (hRM : (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w) (K : TwoForms) (ψ : Scalars)
    {M₂ M₀ : ℝ} (hM₂ : 0 ≤ M₂) (hM₀ : 0 ≤ M₀)
    (hK : landauLocalHolderNorm (expMul 1 X U) w β (-2) (fun i : Fin 4 × Fin 4 => K i.1 i.2) ≤ M₂)
    (hψ : landauLocalHolderNorm (expMul 1 X U) w β (-2) (fun (_ : Unit) => ψ) ≤ M₀) :
    let V := expMul 1 X U
    let B := retainedGlobalBoundConstant S r B₀ + retainedGlobalMixedHolderConstant S r B₀ B'₀
    landauFieldNorm V w (Fg[hG,V,ΩD] (Ds2 (aC S) V K)) ≤ B * M₂ ∧
    landauFieldNorm V w (Fg[hG,V,ΩD] (D0L (aC S) V ψ)) ≤ B * M₀ := by
  intro V B
  let gK : Fin 4 × Fin 4 → Scalars := fun i => K i.1 i.2
  let rawK : TwoForms := fun ν μ x => if ν ≠ μ then K ν μ x else 0
  have hk := landauLocalHolderNorm_le_of_select V w hw.1 β (-2)
    (fun i : Fin 4 × Fin 4 => rawK i.1 i.2) gK (by
      intro i
      by_cases hi : i.1 ≠ i.2
      · exact Or.inl ⟨i, by funext x; simp only [rawK, gK, if_pos hi]⟩
      · exact Or.inr (by funext x; simp only [rawK, if_neg hi, Pi.zero_apply]))
  have hs := landauLocalHolderNorm_le_of_select V w hw.1 β (-2)
    (fun i : Fin 4 × Fin 4 => scalarGradientSource ψ i.1 i.2) (fun (_ : Unit) => ψ) (by
      intro i
      by_cases hi : i.1 = i.2
      · exact Or.inl ⟨(), by rw [scalarGradientSource, if_pos hi]⟩
      · exact Or.inr (by rw [scalarGradientSource, if_neg hi]))
  constructor
  · rw [landauTwoFormDivergence_eq]
    exact retained_landau_vector_divergence_field_bound hG U X hU hα hReg hBounds
      hr hβ hβ₁ hB₀ hB'₀ hSep hSum hRM false w hw rawK hM₂ (hk.trans hK)
  · rw [← scalarGradientSource_divergence]
    exact retained_landau_vector_divergence_field_bound hG U X hU hα hReg hBounds
      hr hβ hβ₁ hB₀ hB'₀ hSep hSum hRM true w hw (scalarGradientSource ψ) hM₀ (hs.trans hψ)

end

end CoreLean.WalkLocal
