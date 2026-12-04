import CoreLean.RetainedLandauDivergenceScalar
import CoreLean.HolderTelescope

/-! Local Hölder envelopes from a scalar field and its weighted gradient. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)

set_option maxRecDepth 4096 in
/-- Compare a fine site in the twice-enlarged cube with the block's
spacing and weight. This includes every site used by a shortest path
of block length with one endpoint in the enlarged block. -/
theorem landau_enlarged_block_weight_spacing {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (y : Bp S) (z : Fine) (hz : (Blocks.dinf z y.1 : ℝ) < 2 * aB S y) :
    w y ≤ Real.exp (ρ * (8 * S.L + 2)) * landauSiteWeight w z ∧
      spacing[y] ≤ (S.L : ℝ) * vectorBlockSpacing S z := by
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM' : 2 * (S.L : ℝ) ≤ RM := by nlinarith only [hRM, hL3]
  have hDist := dF_cube_le S hRM' hz
  have hCenter : dB S y (center z) ≤ 8 * S.L + 2 := by
    change S.dF y.1 (bc S.toDomSeq z) ≤ _
    linarith only [S.dF_triangle y.1 z (bc S.toDomSeq z), hDist, dF_bc_le S z]
  constructor
  · exact (hw.2 y _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hCenter hρ)) (hw.1 _).le)
  have hRatio : S.dF y.1 z / RM < 1 := by
    apply (div_lt_iff₀ S.RMS_pos).2
    nlinarith only [hDist, hRM, hL3]
  have hSc : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc z + 1 := by
    by_contra! h
    have hNat : S.toDomSeq.sc z + 2 ≤ S.toDomSeq.sc y.1 := by omega
    have hReal : (S.toDomSeq.sc z : ℝ) + 2 ≤ S.toDomSeq.sc y.1 := by exact_mod_cast hNat
    have hDiff := (le_abs_self ((S.toDomSeq.sc y.1 : ℝ) - S.toDomSeq.sc z)).trans
      (sc_sub_le_dF S y.1 z)
    change (S.toDomSeq.sc y.1 : ℝ) - S.toDomSeq.sc z ≤ 1 + S.dF y.1 z / RM at hDiff
    linarith
  unfold aB vectorBlockSpacing
  calc
    _ ≤ a₀ * (S.L : ℝ)^(S.toDomSeq.sc z + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hSc) (a0_pos S).le
    _ = _ := by rw [pow_succ]; ring

private theorem scalar_bondDiff_eq_gradient (V : Config N (SequenceAverages.N0 S))
    (f : Scalars) (b : Bnd) :
    bondDiff V f b = (a₀ : ℂ) • physicalScalarDifference S V b.pos b.dir f b.site := by
  have ha : (a₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (a0_pos S).ne'
  rw [physicalScalarDifference_apply]
  rcases b with ⟨x, i, e⟩
  cases e <;> simp only [bondDiff, Bond.plus, Config.val, Bool.false_eq_true,
    ite_true, ite_false, Dfw, Dbw, Pi.smul_apply, smul_smul, mul_inv_cancel₀ ha, one_smul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
-- The path is telescoped after transferring each weighted bond gradient to the same block.
/-- Weighted scalar values of order `-k` and gradients of order
`-(k+1)` furnish the local value and Hölder envelopes on an enlarged
determining cube. -/
theorem retained_landau_scalar_local_holder_of_gradient
    (V : Config N (SequenceAverages.N0 S)) {ρ β M : ℝ}
    (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hM : 0 ≤ M)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (y : Bp S) (hTrans : VectorBlockTransports S V y 2)
    (f : Scalars) (k : ℕ) (hk : k ≤ 2)
    (hValue : ∀ x, landauSiteWeight w x * vectorBlockSpacing S x^k * ‖f x‖ ≤ M)
    (hGrad : ∀ b κ x, landauSiteWeight w x * vectorBlockSpacing S x^(k + 1) *
      ‖physicalScalarDifference S V b κ f x‖ ≤ M) :
    let E := (S.L : ℝ)^3 * Real.exp (ρ * (8 * S.L + 2))
    let D := E * M / (w y * spacing[y]^k)
    (∀ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → ‖f x‖ ≤ D) ∧
    ∀ x x' (γ : List Bnd), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (f x') - f x‖ ≤ 2 * (((Blocks.d1 x x' : ℝ) / aB S y)^β) * D := by
  intro E D
  let a := aB S y
  have ha := aB_pos S y
  have hs := mul_pos (a0_pos S) ha
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hD : 0 ≤ D := div_nonneg (mul_nonneg hE hM) (mul_nonneg (hw.1 y).le (pow_nonneg hs.le _))
  have hDiv : 0 < w y * spacing[y]^k := mul_pos (hw.1 y) (pow_pos hs _)
  have hW (q : ℕ) (hq : q ≤ 3) (z : Fine) (hz : (Blocks.dinf z y.1 : ℝ) < 2 * a) :
      w y * spacing[y]^q ≤ E * (landauSiteWeight w z * vectorBlockSpacing S z^q) := by
    obtain ⟨hWt, hSp⟩ := landau_enlarged_block_weight_spacing hρ hRM w hw y z hz
    calc
      _ ≤ (Real.exp (ρ * (8 * S.L + 2)) * landauSiteWeight w z) *
          ((S.L : ℝ) * vectorBlockSpacing S z)^q :=
        mul_le_mul hWt (pow_le_pow_left₀ hs.le hSp _) (pow_nonneg hs.le _)
          (mul_nonneg (Real.exp_pos _).le (hw.1 _).le)
      _ = (S.L : ℝ)^q * Real.exp (ρ * (8 * S.L + 2)) *
          (landauSiteWeight w z * vectorBlockSpacing S z^q) := by rw [mul_pow]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hw.1 _).le (pow_nonneg (vectorBlockSpacing_pos S z).le _))
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hq) (Real.exp_pos _).le
  constructor
  · intro x hx
    have hx' : (Blocks.dinf x y.1 : ℝ) < 2 * a := by
      have h : (Blocks.dinf x y.1 : ℝ) < a := by dsimp only [a, aB]; exact_mod_cast hx
      linarith
    apply (le_div_iff₀ hDiv).mpr
    calc
      _ = (w y * spacing[y]^k) * ‖f x‖ := by ring
      _ ≤ (E * (landauSiteWeight w x * vectorBlockSpacing S x^k)) * ‖f x‖ :=
        mul_le_mul_of_nonneg_right (hW k (by omega) x hx') (norm_nonneg _)
      _ = E * (landauSiteWeight w x * vectorBlockSpacing S x^k * ‖f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hValue x) hE
  intro x x' γ hx hd hγ
  obtain ⟨hpath, hend, hlen⟩ := hγ
  have hPrefix (π : List Bnd) (hπ : π <+: γ) (Z : Mat) :
      ‖Ad (1 : Matˣ) (Ad (V.hol π) Z)‖ ≤ 2 * ‖Z‖ := by
    rw [Ad_one]
    have hP : IsPath x π := by
      obtain ⟨l, hl⟩ := hπ
      exact (isPath_append.mp (hl.symm ▸ hpath)).1
    exact hTrans x π (Or.inl hx) hP (hπ.length_le.trans (hlen.trans_le hd)) Z
  have hT := telescope_le V f γ x 1 hpath hPrefix
  rw [Ad_one, hend] at hT
  have hterm (b : Bnd) (hb : b ∈ γ) : ‖bondDiff V f b‖ ≤ D / a := by
    let z := b.site
    have hstep : Blocks.d1 x z ≤ Blocks.d1 x x' := hlen ▸ (path_ends hpath b hb).1
    have hz : (Blocks.dinf z y.1 : ℝ) < 2 * a := by
      have h₁ := Blocks.dinf_triangle z x y.1
      have h₂ : Blocks.dinf z x ≤ Blocks.d1 x z := by
        rw [Blocks.dinf_comm]
        exact Blocks.dinf_le_d1 _ _
      have h₃ : Blocks.dinf z y.1 < 2 * S.L ^ S.toDomSeq.sc y.1 := by omega
      dsimp only [a, aB]
      exact_mod_cast h₃
    let u := ‖physicalScalarDifference S V b.pos b.dir f z‖
    have hGrad' : u ≤ D / spacing[y] := by
      apply (le_div_iff₀ hs).mpr
      apply (le_div_iff₀ hDiv).mpr
      calc
        _ = (w y * spacing[y]^(k + 1)) * u := by rw [pow_succ]; ring
        _ ≤ (E * (landauSiteWeight w z * vectorBlockSpacing S z^(k + 1))) * u :=
          mul_le_mul_of_nonneg_right (hW (k + 1) (by omega) z hz) (norm_nonneg _)
        _ = E * (landauSiteWeight w z * vectorBlockSpacing S z^(k + 1) * u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hGrad b.pos b.dir z) hE
    rw [scalar_bondDiff_eq_gradient, norm_smul, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    calc
      _ ≤ a₀ * (D / spacing[y]) := mul_le_mul_of_nonneg_left hGrad' (a0_pos S).le
      _ = _ := by dsimp only [a]; field_simp [(a0_pos S).ne', ha.ne']
  have hSum : (γ.map fun b => ‖bondDiff V f b‖).sum ≤ γ.length * (D / a) := by
    have h := List.sum_le_length_nsmul (γ.map fun b => ‖bondDiff V f b‖) (D / a)
      (fun t ht => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ht
        exact hterm b hb)
    simpa only [List.length_map, nsmul_eq_mul] using h
  let t := (Blocks.d1 x x' : ℝ) / a
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one ha).mpr (by dsimp only [a, aB]; exact_mod_cast hd)
  have htPow : t ≤ t ^ β := by
    rcases hβ.eq_or_lt with h0 | hpos
    · rw [← h0, Real.rpow_zero]
      exact ht₁
    · exact LocalLaplacian.rpow_ge_self ht ht₁ hpos hβ₁
  refine hT.trans ((mul_le_mul_of_nonneg_left hSum (by norm_num)).trans ?_)
  rw [hlen]
  calc
    _ = 2 * t * D := by dsimp only [t]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htPow (by norm_num)) hD

end

end CoreLean.WalkLocal
