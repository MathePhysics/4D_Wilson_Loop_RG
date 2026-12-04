import CoreLean.RetainedLandauDivergenceVertex
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.LandauConstants

/-! Combine the physical scalar responses in the local Hölder norm of the vertex. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SequenceAverages SequenceOperators
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "TwoForms" => Form2 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "spacing[" y "]" => (a0 S * aB S y)

private def landauCubeValues (y : Bp S) (u : Scalars) : Set ℝ :=
  {t | ∃ x : Fine, Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧ t = ‖u x‖}

private def landauCubeTerms (V : Config N (SequenceAverages.N0 S)) (y : Bp S) (β : ℝ)
    (u : Scalars) : Set ℝ :=
  {t | ∃ (x x' : Fine) (path : List Bnd),
    Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧
    Blocks.dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧
    Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧ IsShortest x x' path ∧
    t = ((Blocks.d1 x x' : ℝ) / aB S y)^(-β) * ‖Ad (V.hol path) (u x') - u x‖}

private theorem landauCubeValues_bddAbove (y : Bp S) (u : Scalars) :
    BddAbove (landauCubeValues y u) := by
  refine ((Set.finite_range (fun x : Fine => ‖u x‖)).subset ?_).bddAbove
  rintro t ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

private theorem landauCubeTerms_bddAbove (V : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (β : ℝ) (u : Scalars) : BddAbove (landauCubeTerms V y β u) := by
  apply (holderTerms_finite (L := S.L) (j := S.toDomSeq.sc y.1) (U := V) (β := β)
    (f := fun (_ : Unit) => u)).bddAbove.mono
  rintro t ⟨x, x', path, _, _, hne, hd, hp, rfl⟩
  exact ⟨(), x, x', path, hne, hd, hp, rfl⟩

private theorem landauLocalScalarNorm_eq (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (β σ : ℝ) (u : Scalars) :
    landauLocalHolderNorm V w β σ (fun (_ : Unit) => u) =
      ⨆ y : Bp S, w y * spacing[y]^(-σ) *
        (sSup (landauCubeValues y u) + sSup (landauCubeTerms V y β u)) := by
  unfold landauLocalHolderNorm landauCubeValues landauCubeTerms
  simp only [Set.mem_setOf_eq, exists_const, aB]

/-- The weighted local scalar Hölder norm is nonnegative. -/
theorem landauLocalScalarNorm_nonneg (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (β σ : ℝ) (u : Scalars) :
    0 ≤ landauLocalHolderNorm V w β σ (fun (_ : Unit) => u) := by
  let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  rw [landauLocalScalarNorm_eq]
  have hValue : 0 ≤ sSup (landauCubeValues y u) := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hTerm : 0 ≤ sSup (landauCubeTerms V y β u) := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨x, x', path, _, _, _, _, _, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
      (norm_nonneg _)
  have hY := le_ciSup (Set.finite_range (fun p : Bp S => w p * spacing[p]^(-σ) *
    (sSup (landauCubeValues p u) + sSup (landauCubeTerms V p β u)))).bddAbove y
  exact (mul_nonneg (mul_nonneg (hw y)
    (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _)) (add_nonneg hValue hTerm)).trans hY

/-- A field's pointwise weighted norm is bounded by its local Hölder
norm at the same order. -/
theorem landauLocalScalarNorm_value_le (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (β σ : ℝ) (u : Scalars) :
    landauValueNorm w σ (fun (_ : Unit) => u) ≤ landauLocalHolderNorm V w β σ (fun (_ : Unit) => u) := by
  apply landauValueNorm_le
  intro i x
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hW : landauSiteWeight w x = w y := rfl
  have ha : vectorBlockSpacing S x = spacing[y] := by
    unfold vectorBlockSpacing aB y
    rw [sc_bc]
  have hInside : Blocks.dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 := by
    rw [Blocks.dinf_comm]
    have hx := dinf_lt_of_blk S (mem_blk_bc S x)
    exact_mod_cast hx
  have hValue := le_csSup (landauCubeValues_bddAbove y u) ⟨x, hInside, rfl⟩
  have hTerm : 0 ≤ sSup (landauCubeTerms V y β u) := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨x, x', path, _, _, _, _, _, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
      (norm_nonneg _)
  rw [landauLocalScalarNorm_eq, hW, ha]
  have hAt := le_ciSup (Set.finite_range (fun p : Bp S => w p * spacing[p]^(-σ) *
    (sSup (landauCubeValues p u) + sSup (landauCubeTerms V p β u)))).bddAbove y
  exact (mul_le_mul_of_nonneg_left (hValue.trans (le_add_of_nonneg_right hTerm))
    (mul_nonneg (hw y) (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _))).trans hAt

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
-- Bound both local suprema, then put them back under the same weight.
/-- The scalar local norm of a linear combination is bounded by the
corresponding linear combination with absolute coefficients. -/
theorem landauLocalScalarNorm_combo_le (V : Config N (SequenceAverages.N0 S))
    (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (β σ : ℝ)
    (a b : ℂ) (u v : Scalars) :
    landauLocalHolderNorm V w β σ (fun (_ : Unit) => a • u + b • v) ≤
      ‖a‖ * landauLocalHolderNorm V w β σ (fun (_ : Unit) => u) +
        ‖b‖ * landauLocalHolderNorm V w β σ (fun (_ : Unit) => v) := by
  letI : Nonempty (Bp S) := ⟨⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩⟩
  simp only [landauLocalScalarNorm_eq]
  apply ciSup_le
  intro y
  let P (f : Scalars) := sSup (landauCubeValues y f)
  let H (f : Scalars) := sSup (landauCubeTerms V y β f)
  let W := w y * spacing[y]^(-σ)
  have hW : 0 ≤ W := mul_nonneg (hw y)
    (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _)
  have hP (f : Scalars) : 0 ≤ P f := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨_, _, rfl⟩
    exact norm_nonneg _
  have hH (f : Scalars) : 0 ≤ H f := by
    refine Real.sSup_nonneg ?_
    rintro t ⟨x, x', path, _, _, _, _, _, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _)
      (norm_nonneg _)
  have hValue : P (a • u + b • v) ≤ ‖a‖ * P u + ‖b‖ * P v := by
    refine Real.sSup_le ?_ (add_nonneg (mul_nonneg (norm_nonneg _) (hP u))
      (mul_nonneg (norm_nonneg _) (hP v)))
    rintro t ⟨x, hx, rfl⟩
    change ‖a • u x + b • v x‖ ≤ _
    have hu : ‖u x‖ ≤ P u := le_csSup (landauCubeValues_bddAbove y u) ⟨x, hx, rfl⟩
    have hv : ‖v x‖ ≤ P v := le_csSup (landauCubeValues_bddAbove y v) ⟨x, hx, rfl⟩
    exact (norm_add_le _ _).trans (by rw [norm_smul, norm_smul]; gcongr)
  have hMod : H (a • u + b • v) ≤ ‖a‖ * H u + ‖b‖ * H v := by
    refine Real.sSup_le ?_ (add_nonneg (mul_nonneg (norm_nonneg _) (hH u))
      (mul_nonneg (norm_nonneg _) (hH v)))
    rintro t ⟨x, x', path, hx, hx', hne, hd, hpath, rfl⟩
    let δ := ((Blocks.d1 x x' : ℝ) / aB S y)^(-β)
    let Sx := V.hol path
    have hδ : 0 ≤ δ := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    have hu : δ * ‖Ad Sx (u x') - u x‖ ≤ H u :=
      le_csSup (landauCubeTerms_bddAbove V y β u) ⟨x, x', path, hx, hx', hne, hd, hpath, rfl⟩
    have hv : δ * ‖Ad Sx (v x') - v x‖ ≤ H v :=
      le_csSup (landauCubeTerms_bddAbove V y β v) ⟨x, x', path, hx, hx', hne, hd, hpath, rfl⟩
    change δ * ‖Ad Sx (a • u x' + b • v x') - (a • u x + b • v x)‖ ≤ _
    have he : Ad Sx (a • u x' + b • v x') - (a • u x + b • v x) =
        a • (Ad Sx (u x') - u x) + b • (Ad Sx (v x') - v x) := by
      rw [Ad_add, Ad_smul, Ad_smul, smul_sub, smul_sub]
      abel
    rw [he]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans ?_
    rw [norm_smul, norm_smul]
    calc
      _ = ‖a‖ * (δ * ‖Ad Sx (u x') - u x‖) + ‖b‖ * (δ * ‖Ad Sx (v x') - v x‖) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
  have hAt (f : Scalars) : W * (P f + H f) ≤
      ⨆ y : Bp S, w y * spacing[y]^(-σ) *
        (sSup (landauCubeValues y f) + sSup (landauCubeTerms V y β f)) :=
    le_ciSup (Set.finite_range (fun p : Bp S => w p * spacing[p]^(-σ) *
      (sSup (landauCubeValues p f) + sSup (landauCubeTerms V p β f)))).bddAbove y
  change W * (P (a • u + b • v) + H (a • u + b • v)) ≤ _
  refine (mul_le_mul_of_nonneg_left (add_le_add hValue hMod) hW).trans ?_
  calc
    _ = ‖a‖ * (W * (P u + H u)) + ‖b‖ * (W * (P v + H v)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hAt u) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hAt v) (norm_nonneg _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
-- Apply the projection bound only to the two scalar arguments in the supported formula.
/-- Assemble the actual `ψ_s` estimate of clause (iii) from the local
commutator and scalar value and divergence responses. -/
theorem landauDivergencePsi_localHolder_of_responses {G : GaugeGroup N} (hG : G.LieInput)
    (d : Data S N) (K : TwoForms) (ψ : Scalars) (p A : Forms)
    (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) {β EL Bg Bph Θ γ n : ℝ}
    (hEL : 0 ≤ EL) (hBg : 0 ≤ Bg) (hBph : 0 ≤ Bph) (hΘγ : 0 ≤ Θ * γ) (hn : 0 ≤ n) :
    let lam := dirichletGaugeFunction S hG d A
    let k₀ := k0V (aC S) d.U A lam K ψ p
    let k₁ := kV (aC S) d.U A lam K ψ p
    let bracket : Scalars := fun x => brk (ψ x) (lam x)
    let F := Gp S hG d.inN d.log d.U d.aa d.ΩD
    let P := PsD S hG d.inN d.log d.U d.aa d.ΩD
    let val := F k₀
    let src := F (Ds1L (aC S) d.U k₁)
    let size := fun f : Scalars => landauLocalHolderNorm d.U w β (-2) (fun (_ : Unit) => f)
    let Cψ := (1 + 4 * EL * Bg) * (5 + 6 * EL * Bg * 400 + 6 * Bph * 400)
    size bracket ≤ 10 * (Θ * γ) * n →
    size (P bracket) ≤ 4 * EL * Bg * size bracket →
    size val ≤ 4 * EL * Bg * (3 * 400 * (Θ * γ) * n) →
    size src ≤ 4 * (Bph * (3 * 400 * (Θ * γ) * n)) →
    size (P (val + src)) ≤ 4 * EL * Bg * size (val + src) →
    size (landauDivergencePsi hG d K ψ p A) ≤ Cψ * (Θ * γ) * n := by
  intro lam k₀ k₁ bracket F P val src size Cψ hBracket hPBracket hVal hSrc hPSum
  let R := RsD S hG d.inN d.log d.U d.aa d.ΩD
  let k := k₀ + Ds1L (aC S) d.U k₁
  have hLocal (a b : ℂ) (u v : Scalars) : size (a • u + b • v) ≤ ‖a‖ * size u + ‖b‖ * size v :=
    landauLocalScalarNorm_combo_le d.U w hw β (-2) a b u v
  have hSum : size (val + src) ≤ size val + size src := by simpa using hLocal 1 1 val src
  have hEq : R (F k) = val + src - P (val + src) := by
    have h := dirichlet_scalar_response_split S hG d k
    change R (F k) = F k - P (F k) at h
    rw [h]
    dsimp only [k, val, src]
    rw [map_add]
  have hR : size (R (F k)) ≤ (1 + 4 * EL * Bg) * (size val + size src) := by
    have hSub : size (val + src - P (val + src)) ≤ size (val + src) + size (P (val + src)) := by
      have h := hLocal 1 (-1) (val + src) (P (val + src))
      rw [one_smul, neg_one_smul, norm_neg, norm_one, one_mul, one_mul] at h
      rw [sub_eq_add_neg]
      exact h
    rw [hEq]
    calc
      _ ≤ size (val + src) + size (P (val + src)) := hSub
      _ ≤ (1 + 4 * EL * Bg) * size (val + src) := by linarith only [hPSum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by positivity)
  have hMix : size ((Complex.I / 2) • bracket + (Complex.I / 2) • P bracket) ≤
      size bracket / 2 + size (P bracket) / 2 := by
    have h := hLocal (Complex.I / 2) (Complex.I / 2) bracket (P bracket)
    rw [norm_div, Complex.norm_I, Complex.norm_ofNat] at h
    exact h.trans_eq (by ring)
  have hPsi : size (landauDivergencePsi hG d K ψ p A) ≤
      size bracket / 2 + size (P bracket) / 2 + size (R (F k)) / 2 := by
    let a := (Complex.I / 2) • bracket + (Complex.I / 2) • P bracket
    have h := hLocal 1 (1 / 2) a (R (F k))
    rw [one_smul, norm_one, one_mul, norm_div, norm_one, Complex.norm_ofNat] at h
    exact (h.trans (add_le_add hMix (le_refl (1 / 2 * size (R (F k)))))).trans_eq (by ring)
  exact LandauConstants.psi_s_bound hEL hBg hBph (by norm_num) hΘγ hn hBracket hPBracket
    hVal hSrc hR hPsi (landauLocalScalarNorm_nonneg d.U w hw β (-2) bracket)

end

end CoreLean.WalkLocal
