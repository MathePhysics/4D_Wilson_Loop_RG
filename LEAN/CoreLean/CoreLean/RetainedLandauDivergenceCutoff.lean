import CoreLean.RetainedLandauDivergenceStatement
import CoreLean.DeterminingBlockCutoff
import CoreLean.PairDirichletScalarResponse

/-! Localization of the Hölder data for the divergence-form current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Use the cutoff modulus on pairs that cross the boundary of the expanded cube.
/-- The local value and Hölder bounds on a determining cube control the
physical cutoff norm, including pairs with one site outside the cube. -/
theorem landauScalarCutoffBounds_of_local (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (β : ℝ) (ζ : Fine → ℝ) (f : Scalars) {Z₀ Zβ A H C : ℝ}
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hValue : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f x‖ ≤ A)
    (hModulus : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x') - f x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β * H)
    (hTransport : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x')‖ ≤ C * ‖f x'‖) :
    ‖hmulL ζ f‖ ≤ Z₀ * A ∧
    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ f) ≤ Z₀ * H + Zβ * C * A := by
  let u : Scalars := hmulL ζ f
  have hNorm : ‖u‖ ≤ Z₀ * A := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hZ₀ hA)).mpr fun x => ?_
    change ‖(ζ x : ℂ) • f x‖ ≤ _
    rw [norm_smul, Complex.norm_real]
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · exact mul_le_mul (hζ.norm_le x) (hValue x hx) (norm_nonneg _) hZ₀
    · simpa only [hζ.supported x (Nat.le_of_not_gt hx), Complex.ofReal_zero,
        norm_zero, abs_zero, zero_mul] using mul_nonneg hZ₀ hA
  have hCp : 0 ≤ C := zero_le_one.trans hC
  have hBound : 0 ≤ Z₀ * H + Zβ * C * A := by positivity
  have hHolder : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => u) ≤
      Z₀ * H + Zβ * C * A := by
    refine (holderNorm_le_iff hBound).mpr fun _ x x' γ hne hd hpath => ?_
    let t := ((Blocks.d1 x x' : ℝ) / aB S y)^β
    have ht : 0 ≤ t := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    apply (term_le_iff hne S.Lpos _ _).mpr
    change ‖Ad (V.hol γ) ((ζ x' : ℂ) • f x') - (ζ x : ℂ) • f x‖ ≤ t * _
    rw [Ad_smul]
    have hzDiff : |ζ x' - ζ x| ≤ Zβ * t := hζ.modulus x x' hd
    have hCA : A ≤ C * A := le_mul_of_one_le_left hA hC
    by_cases hx : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1
    · by_cases hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1
      · have hD := hModulus x x' γ hx hx' hne hd hpath
        have hs :
            (ζ x' : ℂ) • Ad (V.hol γ) (f x') - (ζ x : ℂ) • f x =
              (ζ x' : ℂ) • (Ad (V.hol γ) (f x') - f x) +
                (((ζ x' - ζ x : ℝ) : ℂ)) • f x := by
          rw [Complex.ofReal_sub]
          module
        rw [hs]
        calc
          _ ≤ |ζ x'| * ‖Ad (V.hol γ) (f x') - f x‖ + |ζ x' - ζ x| * ‖f x‖ := by
            simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs] using
              norm_add_le ((ζ x' : ℂ) • (Ad (V.hol γ) (f x') - f x))
                (((ζ x' - ζ x : ℝ) : ℂ) • f x)
          _ ≤ Z₀ * (t * H) + (Zβ * t) * (C * A) :=
            add_le_add (mul_le_mul (hζ.norm_le x') hD (norm_nonneg _) hZ₀)
              (mul_le_mul hzDiff ((hValue x hx).trans hCA) (norm_nonneg _) (mul_nonneg hZβ ht))
          _ = _ := by ring
      · rw [hζ.supported x' (Nat.le_of_not_gt hx'), Complex.ofReal_zero, zero_smul, zero_sub,
          norm_neg, norm_smul, Complex.norm_real]
        have hz : |ζ x| ≤ Zβ * t := by
          simpa only [hζ.supported x' (Nat.le_of_not_gt hx'), zero_sub, abs_neg] using hzDiff
        calc
          _ ≤ (Zβ * t) * (C * A) :=
            mul_le_mul hz ((hValue x hx).trans hCA) (norm_nonneg _) (mul_nonneg hZβ ht)
          _ ≤ _ := by nlinarith [mul_nonneg ht (mul_nonneg hZ₀ hH)]
    · rw [hζ.supported x (Nat.le_of_not_gt hx), Complex.ofReal_zero, zero_smul, sub_zero]
      by_cases hx' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1
      · rw [norm_smul, Complex.norm_real]
        have hz : |ζ x'| ≤ Zβ * t := by
          simpa only [hζ.supported x (Nat.le_of_not_gt hx), sub_zero] using hzDiff
        have hTrans := (hTransport x x' γ hx' hd hpath).trans
          (mul_le_mul_of_nonneg_left (hValue x' hx') hCp)
        calc
          _ ≤ (Zβ * t) * (C * A) :=
            mul_le_mul hz hTrans (norm_nonneg _) (mul_nonneg hZβ ht)
          _ ≤ _ := by nlinarith [mul_nonneg ht (mul_nonneg hZ₀ hH)]
      · rw [hζ.supported x' (Nat.le_of_not_gt hx'), Complex.ofReal_zero, zero_smul, norm_zero]
        exact mul_nonneg ht hBound
  exact ⟨hNorm, hHolder⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Use the cutoff modulus on pairs that cross the boundary of the expanded cube.
/-- The local value and Hölder bounds on a determining cube control the
physical cutoff norm, including pairs with one site outside the cube. -/
theorem landauScalarCutoffNorm_of_local (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (β : ℝ) (ζ : Fine → ℝ) (f : Scalars) {Z₀ Zβ A H C : ℝ}
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hC : 1 ≤ C)
    (hValue : ∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f x‖ ≤ A)
    (hModulus : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      x ≠ x' → Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x') - f x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β * H)
    (hTransport : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x')‖ ≤ C * ‖f x'‖) :
    scalarCutoffNorm V y β ζ f ≤ Z₀ * H + (Z₀ + Zβ * C) * A := by
  obtain ⟨hVal, hHold⟩ := landauScalarCutoffBounds_of_local V y β ζ f
    hζ hZ₀ hZβ hA hH hC hValue hModulus hTransport
  change holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => hmulL ζ f) + ‖hmulL ζ f‖ ≤ _
  exact (add_le_add hHold hVal).trans_eq (by ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Extract the local suprema at one block before converting to the cutoff norm.
/-- The weighted local Hölder norm supplies the scalar cutoff sizes of
every component at every determining block. -/
theorem landauScalarCutoffNorm_le_localHolder {ι : Type*} [Finite ι]
    (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    (y : Bp S) (β σ : ℝ) (ζ : Fine → ℝ) (f : ι → Scalars) (i : ι) {Z₀ Zβ C : ℝ}
    (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hC : 1 ≤ C) (hTransport : ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f i x')‖ ≤ C * ‖f i x'‖) :
    w y * scalarCutoffNorm V y β ζ (f i) ≤
      (Z₀ + Zβ * C) * (a0 S * aB S y)^σ * landauLocalHolderNorm V w β σ f := by
  let j (p : Bp S) := S.toDomSeq.sc p.1
  let cube (p : Bp S) : Set Fine := {x | Blocks.dinf p.1 x < S.L ^ j p}
  let values (p : Bp S) : Set ℝ := {t | ∃ k x, x ∈ cube p ∧ t = ‖f k x‖}
  let terms (p : Bp S) : Set ℝ := {t | ∃ k x x' γ,
    x ∈ cube p ∧ x' ∈ cube p ∧ x ≠ x' ∧ Blocks.d1 x x' ≤ S.L ^ j p ∧ IsShortest x x' γ ∧
    t = ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j p)^(-β) * ‖Ad (V.hol γ) (f k x') - f k x‖}
  let P (p : Bp S) := sSup (values p)
  let H (p : Bp S) := sSup (terms p)
  let a (p : Bp S) := a0 S * aB S p
  have ha : 0 < a y := mul_pos (a0_pos S) (aB_pos S y)
  have hPe : BddAbove (values y) := by
    refine ((Set.finite_range (fun q : ι × Fine => ‖f q.1 q.2‖)).subset ?_).bddAbove
    rintro t ⟨k, x, _, rfl⟩
    exact ⟨(k, x), rfl⟩
  have hHe : BddAbove (terms y) := by
    apply (holderTerms_finite (L := S.L) (j := j y) (U := V) (β := β) (f := f)).bddAbove.mono
    rintro t ⟨k, x, x', γ, _, _, hne, hd, hpath, rfl⟩
    exact ⟨k, x, x', γ, hne, hd, hpath, rfl⟩
  have hP : 0 ≤ P y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, rfl⟩
    exact norm_nonneg _
  have hH : 0 ≤ H y := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    positivity
  have hCube (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ j y) : x ∈ cube y := by
    change Blocks.dinf y.1 x < S.L ^ j y
    rwa [Blocks.dinf_comm y.1 x]
  have hLocalValue (x : Fine) (hx : Blocks.dinf x y.1 < S.L ^ j y) : ‖f i x‖ ≤ P y :=
    le_csSup hPe ⟨i, x, hCube x hx, rfl⟩
  have hLocalModulus (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
      (hx : Blocks.dinf x y.1 < S.L ^ j y) (hx' : Blocks.dinf x' y.1 < S.L ^ j y)
      (hne : x ≠ x') (hd : Blocks.d1 x x' ≤ S.L ^ j y) (hpath : IsShortest x x' γ) :
      ‖Ad (V.hol γ) (f i x') - f i x‖ ≤ ((Blocks.d1 x x' : ℝ) / aB S y)^β * H y := by
    apply (term_le_iff hne S.Lpos _ _).mp
    exact le_csSup hHe ⟨i, x, x', γ, hCube x hx, hCube x' hx', hne, hd, hpath, rfl⟩
  have hCut := landauScalarCutoffNorm_of_local V y β ζ (f i) hζ hZ₀ hZβ hP hH hC
    hLocalValue hLocalModulus hTransport
  let D := Z₀ + Zβ * C
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hD₀ : Z₀ ≤ D := le_add_of_nonneg_right (mul_nonneg hZβ (zero_le_one.trans hC))
  have hLocal : w y * (a y)^(-σ) * (P y + H y) ≤ landauLocalHolderNorm V w β σ f :=
    le_ciSup (Set.finite_range (fun p : Bp S => w p * (a p)^(-σ) * (P p + H p))).bddAbove y
  have hFactors : (a y)^σ * (a y)^(-σ) = 1 := by
    rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
  calc
    _ ≤ w y * (Z₀ * H y + D * P y) := mul_le_mul_of_nonneg_left hCut (hw y)
    _ ≤ w y * (D * (P y + H y)) := by
      apply mul_le_mul_of_nonneg_left _ (hw y)
      rw [mul_add, add_comm (D * P y)]
      exact add_le_add (mul_le_mul_of_nonneg_right hD₀ hH) le_rfl
    _ = D * (a y)^σ * (w y * (a y)^(-σ) * (P y + H y)) := by
      rw [show D * (a y)^σ * (w y * (a y)^(-σ) * (P y + H y)) =
        w y * (D * (P y + H y)) * ((a y)^σ * (a y)^(-σ)) by ring, hFactors, mul_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hLocal (mul_nonneg hD (Real.rpow_nonneg ha.le _))

end

end CoreLean.WalkLocal
