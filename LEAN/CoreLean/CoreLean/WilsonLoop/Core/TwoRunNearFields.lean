module

public import CoreLean.WilsonLoop.Core.TwoRunCutoffs
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.DivergenceBounds
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.TwoRunBlockNorms
import CoreLean.WilsonLoop.Core.TwoRunDifferenceAverages
import CoreLean.WilsonLoop.Core.TwoRunLiftComparison
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear

/-!
# The difference and the divergence of a field near a cube, in two runs

The local factors `D_U h²_□` and `h²_□ D*_U` of two runs, compared at one site of run A (Supplement
`lem:two-run-one-cube`(i)): for a field `u` of run B whose block norms with the Hölder exponent `b`
are at most `M` near `□`, the defects are `O((a₀/a_n)^b M)`.

## Main definitions

* `TwoRunWalkSetting.IsNearField`: the bounds of a field of run B near a site of run A.

## Main statements

* `TwoRunWalkSetting.isNearField_of_blockNorm`: these bounds follow from those of the block norms.
* `exists_norm_difference_defect_le`, `exists_norm_divergence_defect_le`: the defects at a site of
  `□̃⁰`.
* `difference_divergence_defect_eq_zero`: the defects vanish outside `□̃⁰`.

## Implementation notes

* The maps `𝓛ᵀ`, `Q₁`, `Q'₁` are compared with the values at the centre of a block, where the
  functions `h²_□` of the two runs agree.  The defect of the difference is then a sum of five terms,
  and each is small by the oscillation of `D_U u`, by the curvature or by the derivatives of `h²_□`.

## References

* Supplement `lem:two-run-one-cube`(i), `lem:two-run-averages`(ii), `lem:divergence-relations`.
* Core `def:block-bounds`(ii), `lem:partition-of-unity`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkBridge WalkLocal
  WalkFamilies BlockHolonomies Transports Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace TwoRunWalkSetting

variable {W : TwoRunWalkSetting N} {q : DCube W.hD} {q' : DCube W.hD'}

/-- **A field of run B near a site of run A** (Supplement `lem:two-run-one-cube`(i)): within `10a₀`
of the site `x`, the values, the covariant differences and the oscillation of the differences of
`u`, as a block norm `M` with the Hölder exponent `b` bounds them. -/
structure IsNearField (W : TwoRunWalkSetting N) (x : Site (SequenceAverages.N0 W.A)) {k : ℕ}
    (u : Fin k → Form0 N (SequenceAverages.N0 W.sh.fine)) (M b : ℝ) : Prop where
  /-- The bound is nonnegative. -/
  nonneg : 0 ≤ M
  /-- The values are at most `a_n M`. -/
  value : ∀ z, dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A → ∀ i,
    ‖u i z‖ ≤ sp W.A.L W.A.k W.n * M
  /-- The covariant differences are at most `M`. -/
  diff : ∀ z, dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A → ∀ i μ,
    ‖Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) z‖ ≤ M
  /-- The differences at sites at a distance at most `2L` of run B, transported along a shortest
  path, agree up to `16 (a₀/a_n)^b M`. -/
  osc : ∀ z z', dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A →
    dist (W.sh.fine.ef z') (W.A.ef x) ≤ 10 * a0 W.A → z ≠ z' → dinf z' z ≤ 2 * W.A.L →
    ∀ γ, IsShortest z z' γ → ∀ i μ,
    ‖Ad (W.Φ.U.hol γ) (Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) z') -
      Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) z‖ ≤ 16 * W.gain ^ b * M

/-- The oscillation of the differences along one bond. -/
theorem IsNearField.norm_Ad_Dfw_add_unit_sub_le {x : Site (SequenceAverages.N0 W.A)} {k : ℕ}
    {u : Fin k → Form0 N (SequenceAverages.N0 W.sh.fine)} {M b : ℝ} (hu : W.IsNearField x u M b)
    (hL : 28 ≤ W.A.L) {z : Site (SequenceAverages.N0 W.sh.fine)}
    (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 9 * a0 W.A) (i : Fin k) (μ κ : Fin 4) :
    ‖Ad (W.Φ.U κ z) (Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) (z + unit _ κ)) -
      Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) z‖ ≤ 16 * W.gain ^ b * M := by
  have hn : 2 * 1 < SequenceAverages.N0 W.sh.fine := by
    have h₁ : W.sh.fine.L ≤ W.sh.fine.L ^ (W.sh.fine.mT + W.sh.fine.k) :=
      Nat.le_self_pow (by have := W.sh.fine.one_le_mT; omega) _
    have h₂ := SequenceAverages.N0_eq W.sh.fine
    have h₃ : W.sh.fine.L = W.A.L := rfl
    omega
  have hγ := Transports.isShortest_seg z κ hn
  rw [one_smul] at hγ
  have h₁ := hγ.2.2
  have h₂ := dist_triangle (W.sh.fine.ef (z + unit _ κ)) (W.sh.fine.ef z) (W.A.ef x)
  have h₃ := dist_ef_add_unit z κ
  have h₄ := W.sh.a0_fine_le_a0
  have h := hu.osc z (z + unit _ κ) (by linarith [a0_pos W.A]) (by linarith) (fun e ↦ ?_)
    ((dinf_comm _ _).trans_le ((dinf_le_d1 _ _).trans ((d1_add_unit_le z κ).trans (by omega))))
    _ hγ i μ
  · simpa [LatticePaths.seg, Config.hol, Config.val] using h
  · rw [← e, d1_self] at h₁
    simp [LatticePaths.seg] at h₁

/-- A field near a site of `□̃⁰`, from its block norms on `□̃⁵`. -/
theorem isNearField_of_blockNorm [NeZero N] (hL : 28 ≤ W.A.L) (hU : W.Φ.U.IsGaugeField)
    (hq : IsSameCube W.sh q.1 q'.1) {k : ℕ} {b M : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hM₀ : 0 ≤ M)
    {u : Fin k → Form0 N (SequenceAverages.N0 W.sh.fine)}
    (hM : ∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 5 → retainedBlockNorm W.Φ.U b (.field k) u z ≤ M)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 0) : W.IsNearField x u M b := by
  have hfull := W.torus.isFull_fine
  have hblk := blockNorm_le_near hL hq (r := 0)
    (fun z hz ↦ hM z (enl_mono q'.1 (by norm_num) hz)) hx
  have ha := a0_pos W.sh.fine
  have hnear {z} (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A) :
      dinf z (W.sh.fineBase x) ≤ 20 * W.A.L := by
    rw [W.sh.dist_fine_ef_ef, ← W.sh.L_mul_a0_fine, ← mul_assoc] at hz
    have := le_of_mul_le_mul_right hz ha
    have : (dinf z (W.sh.fineBase x) : ℝ) ≤ ((10 * W.A.L : ℕ) : ℝ) := by push_cast; exact this
    have := Nat.cast_le.1 this
    omega
  have e : a0 W.sh.fine * (W.sh.fine.L : ℝ) ^ (W.n + 1) = sp W.A.L W.A.k W.n :=
    (mul_comm _ _).trans (W.A.sp_shift W.n)
  refine ⟨hM₀, fun z hz i ↦ ?_, fun z hz i μ ↦ hfull.norm_Dfw_le_of_blockNorm hblk (hnear hz) i μ,
    fun z z' hz hz' hne hd γ hγ i μ ↦ ?_⟩
  · rw [← e]
    exact hfull.norm_apply_le_of_blockNorm hblk (hnear hz) i
  refine (hfull.norm_Ad_Dfw_sub_le_of_blockNorm hU hb hblk (hnear hz) (hnear hz') hne hγ i
    μ).trans ?_
  have hd₁ : (d1 z z' : ℝ) ≤ 8 * W.A.L := by
    have h₁ := d1_le_four_dinf z z'
    rw [dinf_comm] at h₁
    exact_mod_cast h₁.trans ((Nat.mul_le_mul_left 4 hd).trans_eq (by ring))
  have hL₀ : (0 : ℝ) < W.A.L := by exact_mod_cast W.A.Lpos
  have hle : (d1 z z' : ℝ) / (W.sh.fine.L : ℝ) ^ (W.n + 1) ≤ 8 * W.gain := by
    change _ / (W.A.L : ℝ) ^ (W.n + 1) ≤ _
    rw [gain_eq, div_le_iff₀ (by positivity), pow_succ]
    refine hd₁.trans_eq ?_
    field_simp
  have hpow := (Real.rpow_le_rpow (by positivity) hle hb).trans
    (W.rpow_mul_gain_le (by norm_num) hb')
  calc _ ≤ 2 * M * (8 * W.gain ^ b) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by ring

/-- A field which vanishes on `□̃⁵` is zero near the sites of `□̃⁰`. -/
theorem isNearField_zero (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1) {k : ℕ} (b : ℝ)
    {u : Fin k → Form0 N (SequenceAverages.N0 W.sh.fine)} (hu : ∀ z ∈ enl q'.1 5, ∀ i, u i z = 0)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 0) : W.IsNearField x u 0 b := by
  have ha := a0_pos W.A
  have h₀ {z} (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 11 * a0 W.A) (i) : u i z = 0 :=
    hu z (enl_mono q'.1 (by norm_num) (mem_enl_fine_of_dist_le hL hq hx (hz.trans (by linarith)))) i
  have hD {z} (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A) (i μ) :
      Dfw (a0 W.sh.fine : ℂ) W.Φ.U μ (u i) z = 0 := by
    have h₁ := dist_triangle (W.sh.fine.ef (z + unit _ μ)) (W.sh.fine.ef z) (W.A.ef x)
    have h₂ := dist_ef_add_unit z μ
    have h₃ := W.sh.a0_fine_le_a0
    rw [Dfw, h₀ (by linarith), h₀ (hz.trans (by linarith))]
    simp [Ad]
  refine ⟨le_rfl, fun z hz i ↦ ?_, fun z hz i μ ↦ ?_, fun z z' hz hz' _ _ γ _ i μ ↦ ?_⟩
  · rw [h₀ (hz.trans (by linarith)), norm_zero, mul_zero]
  · rw [hD hz, norm_zero]
  · rw [hD hz, hD hz']
    simp [Ad]

end TwoRunWalkSetting

private theorem norm_ofReal_smul (r : ℝ) (X : Mat) : ‖(r : ℂ) • X‖ = |r| * ‖X‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

private theorem norm_inv_ofReal_smul {a : ℝ} (ha : 0 < a) (X : Mat) :
    ‖(a : ℂ)⁻¹ • X‖ = a⁻¹ * ‖X‖ := by
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]

/-- **The oscillation of the difference of a cut field** along a bond (Supplement
`lem:two-run-one-cube`(i)), by the Leibniz rule. -/
theorem norm_Ad_Dfw_hmul_sub_le {n : ℕ} [NeZero n] {U : Config N n} {a : ℝ}
    (ha : 0 < a) {φ : Site n → ℝ} {l : Form0 N n} {z : Site n} {μ κ : Fin 4} {e₁ e₂ o M R : ℝ}
    (h₀ : |φ (z + unit _ κ + unit _ μ)| ≤ 1)
    (h₁ : |φ (z + unit _ κ + unit _ μ) - φ (z + unit _ μ)| ≤ e₁)
    (h₁' : |φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ)| ≤ e₁)
    (h₂ : |φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ) - φ (z + unit _ μ) + φ z| ≤ e₂)
    (ho : ‖Ad (U κ z) (Dfw (a : ℂ) U μ l (z + unit _ κ)) - Dfw (a : ℂ) U μ l z‖ ≤ o)
    (hM : ∀ μ, ‖Dfw (a : ℂ) U μ l z‖ ≤ M) (hR : ‖l z‖ ≤ R) :
    ‖Ad (U κ z) (Dfw (a : ℂ) U μ (hmul φ l) (z + unit _ κ)) - Dfw (a : ℂ) U μ (hmul φ l) z‖ ≤
      o + 2 * e₁ * M + a⁻¹ * e₂ * R := by
  have hl := MultiscaleAverages.mul_norm_Dfw ha U κ l z
  have e : Ad (U κ z) (Dfw (a : ℂ) U μ (hmul φ l) (z + unit _ κ)) - Dfw (a : ℂ) U μ (hmul φ l) z =
      (φ (z + unit _ κ + unit _ μ) : ℂ) •
          (Ad (U κ z) (Dfw (a : ℂ) U μ l (z + unit _ κ)) - Dfw (a : ℂ) U μ l z) +
        ((φ (z + unit _ κ + unit _ μ) - φ (z + unit _ μ) : ℝ) : ℂ) • Dfw (a : ℂ) U μ l z +
        (a : ℂ)⁻¹ • ((φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ) : ℝ) : ℂ) •
          (Ad (U κ z) (l (z + unit _ κ)) - l z) +
        (a : ℂ)⁻¹ • ((φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ) - φ (z + unit _ μ) + φ z
          : ℝ) : ℂ) • l z := by
    rw [WalkFamilies.Dfw_hmul, WalkFamilies.Dfw_hmul]
    simp only [Ad_add, Ad_smul]
    push_cast
    module
  have he₁ := (abs_nonneg _).trans h₁
  have he₂ := (abs_nonneg _).trans h₂
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left ((norm_add_le _ _).trans
    (add_le_add_left (norm_add_le _ _) _)) _).trans ?_
  rw [norm_ofReal_smul, norm_ofReal_smul, norm_inv_ofReal_smul ha, norm_ofReal_smul,
    norm_inv_ofReal_smul ha, norm_ofReal_smul, ← hl]
  have k₁ := mul_le_mul h₀ ho (norm_nonneg _) zero_le_one
  have k₂ := mul_le_mul h₁ (hM μ) (norm_nonneg _) he₁
  have k₃ : a⁻¹ * (|φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ)| *
      (a * ‖Dfw (a : ℂ) U κ l z‖)) ≤ e₁ * M := by
    calc _ = |φ (z + unit _ κ + unit _ μ) - φ (z + unit _ κ)| * ‖Dfw (a : ℂ) U κ l z‖ := by
          field_simp
      _ ≤ _ := mul_le_mul h₁' (hM κ) (norm_nonneg _) he₁
  have k₄ := mul_le_mul_of_nonneg_left (mul_le_mul h₂ hR (norm_nonneg _) he₂)
    (inv_nonneg.2 ha.le)
  linarith

open TwoRunWalkSetting

/-- **The difference of the cut field `h²_□ u` near a site** (Supplement
`lem:two-run-one-cube`(i)): it is `O(M)`, and its oscillation along a bond is `O((a₀/a_n)^b M)`. -/
theorem exists_norm_D0L_hmul_h2D_le (L : ℕ) (hL : 28 ≤ L) :
    ∃ K > 0, ∀ {N : ℕ} {W : TwoRunWalkSetting N}, W.A.L = L → ∀ (q' : DCube W.hD')
      {u : Form0 N (SequenceAverages.N0 W.sh.fine)} {M b : ℝ}, b ≤ 1 →
      ∀ {x : Site (SequenceAverages.N0 W.A)}, W.IsNearField x (fun _ : Fin 1 ↦ u) M b →
      ∀ z, dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A → ∀ μ,
      ‖D0L (aC W.sh.fine) W.Φ.U (hmul (h2D W.hD' q'.1) u) μ z‖ ≤ K * M ∧ ∀ κ,
      ‖Ad (W.Φ.U κ z) (D0L (aC W.sh.fine) W.Φ.U (hmul (h2D W.hD' q'.1) u) μ (z + unit _ κ)) -
        D0L (aC W.sh.fine) W.Φ.U (hmul (h2D W.hD' q'.1) u) μ z‖ ≤ K * W.gain ^ b * M := by
  obtain ⟨K₁, hK₁, hosc⟩ := exists_abs_h2D_sub_le L
  obtain ⟨K₂, hK₂, hsec⟩ := exists_abs_h2D_second_sub_le L
  refine ⟨16 + 2 * K₁ + K₂, by positivity, ?_⟩
  rintro N W rfl q' u M b hb x hu z hz μ
  have hM := hu.nonneg
  have ha := a0_pos W.A
  have haB := a0_pos W.sh.fine
  have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  have hs := W.sM_pos
  have hsps : sp W.A.L W.A.k W.n ≤ sM W.A W.n := by linarith [W.twelve_mul_sp_le_sM]
  have hLa := W.sh.L_mul_a0_fine
  have hL₀ : (0 : ℝ) < W.A.L := by exact_mod_cast W.A.Lpos
  set φ := h2D W.hD' q'.1
  set gb := W.gain ^ b
  set ρ := a0 W.sh.fine / sM W.A W.n with hρ
  have hgb₀ : 0 < gb := Real.rpow_pos_of_pos W.gain_pos b
  have hρ₀ : 0 < ρ := div_pos haB hs
  have hρg : ρ ≤ gb := (div_le_div_of_nonneg_right W.sh.a0_fine_le_a0 hs.le).trans
    (W.a0_div_sM_le_gain.trans (W.gain_le_rpow hb))
  have hρs : ρ * sp W.A.L W.A.k W.n ≤ a0 W.sh.fine := by
    rw [hρ, div_mul_eq_mul_div, div_le_iff₀ hs]
    exact mul_le_mul_of_nonneg_left hsps haB.le
  have hφ (z) : |φ z| ≤ 1 := abs_h2D_le_one q' z
  have hφ₁ (z) (κ : Fin 4) : |φ (z + unit _ κ) - φ z| ≤ K₁ * ρ := by
    have h := hosc W rfl q' (z + unit _ κ) z (t := (W.A.L : ℝ)⁻¹)
      ((dist_ef_add_unit z κ).trans_eq (by rw [← hLa]; field_simp))
    refine h.trans_eq ?_
    rw [hρ, ← hLa]
    field_simp
  have hz' : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A := hz.trans (by linarith)
  refine ⟨?_, fun κ ↦ ?_⟩
  · rw [D0L_apply, D0, WalkFamilies.Dfw_hmul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_ofReal_smul, norm_inv_ofReal_smul haB, norm_ofReal_smul]
    have k₁ := mul_le_mul (hφ (z + unit _ μ)) (hu.diff z hz' 0 μ) (norm_nonneg _) zero_le_one
    have k₂ : (a0 W.sh.fine)⁻¹ * (|φ (z + unit _ μ) - φ z| * ‖u z‖) ≤ K₁ * M := by
      rw [inv_mul_le_iff₀ haB]
      calc _ ≤ K₁ * ρ * (sp W.A.L W.A.k W.n * M) :=
            mul_le_mul (hφ₁ z μ) (hu.value z hz' 0) (norm_nonneg _) (by positivity)
        _ = K₁ * M * (ρ * sp W.A.L W.A.k W.n) := by ring
        _ ≤ K₁ * M * a0 W.sh.fine := by gcongr
        _ = _ := by ring
    have k₃ : (1 + K₁) * M ≤ (16 + 2 * K₁ + K₂) * M :=
      mul_le_mul_of_nonneg_right (by linarith) hM
    linarith
  · refine (norm_Ad_Dfw_hmul_sub_le haB (hφ _) (e₁ := K₁ * ρ) ?_ (hφ₁ _ _) (hsec W rfl q' z κ μ)
      (hu.norm_Ad_Dfw_add_unit_sub_le hL (hz.trans (by linarith)) 0 μ κ)
      (hu.diff z hz' 0) (hu.value z hz' 0)).trans ?_
    · rw [add_right_comm]
      exact hφ₁ _ _
    · have k₁ : K₁ * ρ * M ≤ K₁ * gb * M := by gcongr
      have k₂ : (a0 W.sh.fine)⁻¹ * (K₂ * ρ ^ 2) * (sp W.A.L W.A.k W.n * M) ≤ K₂ * gb * M := by
        calc _ = (a0 W.sh.fine)⁻¹ * (K₂ * ρ * M * (ρ * sp W.A.L W.A.k W.n)) := by ring
          _ ≤ (a0 W.sh.fine)⁻¹ * (K₂ * ρ * M * a0 W.sh.fine) := by gcongr
          _ = K₂ * ρ * M := by field_simp
          _ ≤ _ := by gcongr
      linarith

/-- The defect of the difference of a product, split at the centre of a block: `φ'`, `ψ'` are the
values of the cutoffs at the ends of the bonds of the two runs and `ψ` the common value at `x`. -/
private theorem difference_defect_split (a b φ' ψ' ψ : ℝ) (F P Q D v : Mat) :
    F - ((ψ' : ℂ) • P + (a : ℂ)⁻¹ • ((ψ' - ψ : ℝ) : ℂ) • Q) =
      (F - ((φ' : ℂ) • D + (b : ℂ)⁻¹ • ((φ' - ψ : ℝ) : ℂ) • v)) - (ψ' : ℂ) • (P - D) +
        ((φ' - ψ' : ℝ) : ℂ) • D - (a : ℂ)⁻¹ • ((ψ' - ψ : ℝ) : ℂ) • (Q - v) +
        ((b⁻¹ * (φ' - ψ) - a⁻¹ * (ψ' - ψ) : ℝ) : ℂ) • v := by
  push_cast
  module

/-- **The defect of the local difference** (Supplement `lem:two-run-one-cube`(i)) at a site of
`□̃⁰`: `𝓛ᵀ D_U h²_□ u` and `D_Ũ h²_□ Q'₁u` differ by `O((a₀/a_n)^b M)` at a site near which `u` is
bounded by `M` with the Hölder exponent `b`. -/
theorem exists_norm_difference_defect_le [NeZero N] (G : GaugeGroup N) (L RW RX : ℕ)
    (hL : 28 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {W : TwoRunWalkSetting N} {m₀ e₀ mM : ℕ} {β cc cE γ : ℝ},
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → 0 ≤ cc → cc ≤ c →
      ∀ {q : DCube W.hD} {q' : DCube W.hD'}, IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ {u : Form0 N (SequenceAverages.N0 W.sh.fine)} {M b : ℝ}, b ≤ 1 →
      ∀ {x : Site (SequenceAverages.N0 W.A)}, x ∈ enl q.1 0 →
      W.IsNearField x (fun _ : Fin 1 ↦ u) M b → ∀ μ,
      ‖W.sh.formMap W.Φ.U (D0L (aC W.sh.fine) W.Φ.U (hmul (h2D W.hD' q'.1) u)) μ x -
        D0L (aC W.A) (W.sh.averageMap W.Φ.U) (hmul (h2D W.hD q.1) (W.sh.scalarMap W.Φ.U u)) μ x‖ ≤
        C * W.gain ^ b * M := by
  obtain ⟨c₀, hc₀, C₀, hC₀, H⟩ := IsLocalShift.exists_norm_maps_sub_centre_le G L (by omega)
  obtain ⟨c₁, hc₁, HD⟩ := IsLocalShift.exists_fieldMap_D0L_apply N L
  obtain ⟨K, hK, hcut⟩ := exists_norm_D0L_hmul_h2D_le L hL
  obtain ⟨K₁, hK₁, hquot⟩ := exists_abs_h2D_quotient_sub_le L
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨min (min (c₀ / 10) (1 / 10)) (min (c₁ / 10) (1 / (5120 * Real.sqrt N))), by positivity,
    C₀ * (2 * K) + C₀ * 17 + K₁ + K₁ * (C₀ * 2) + K₁, by positivity, ?_⟩
  intro W m₀ e₀ mM β cc cE γ hW hcc₀ hcc q q' hq hY u M b hb x hx hu μ
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have hM := hu.nonneg
  have ha := a0_pos W.A
  have hsp := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  have hs := W.sM_pos
  have hsps : sp W.A.L W.A.k W.n ≤ sM W.A W.n := by linarith [W.twelve_mul_sp_le_sM]
  have hg := W.gain_pos
  have hgb := W.gain_le_rpow hb
  have hr := W.a0_div_sM_le_gain
  -- the plaquettes near the site
  have hcc' : 10 * cc ≤ 1 := by
    linarith [hcc.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hP := hW.plaqBoundHS_near_centre hLA hcc₀
    (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hq hY (enl_mono q.1 (by norm_num) hx)
  replace hP := hP.mono (R := {z | dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A})
    (fun z hz ↦ (Set.mem_ofPred.1 hz).trans (by linarith)) le_rfl
  set ω := 10 * cc * W.gain ^ 2
  have hω₀ : 0 ≤ ω := by positivity
  have hg2 : W.gain ^ 2 ≤ W.gain := by nlinarith [W.gain_le_one]
  have hωg : ω ≤ W.gain := (mul_le_of_le_one_left (by positivity) hcc').trans hg2
  have hωc : ω ≤ 10 * cc := mul_le_of_le_one_right (by positivity) (hg2.trans W.gain_le_one)
  have hωc₀ : ω ≤ c₀ := by linarith [hcc.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hωc₁ : ω ≤ c₁ := by linarith [hcc.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have h10 {z} (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A) :
      dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A := hz.trans (by linarith)
  set φ := h2D W.hD' q'.1
  set ψ := h2D W.hD q.1
  set gb := W.gain ^ b
  have hgb₀ : 0 < gb := Real.rpow_pos_of_pos hg b
  -- the three averages against the values at the centre
  have hw := (H W.sh hW.L_eq (w := D0L (aC W.sh.fine) W.Φ.U (hmul φ u)) (M := K * M)
    (o := K * gb * M) hω₀ hωc₀ hW.gauge hP (hcut hW.L_eq q' hb hu) μ).1
  have hDu := (H W.sh hW.L_eq (w := D0L (aC W.sh.fine) W.Φ.U u) (M := M)
    (o := 16 * gb * M) hω₀ hωc₀ hW.gauge hP (fun z hz μ ↦ ⟨hu.diff z (h10 hz) 0 μ, fun κ ↦
      hu.norm_Ad_Dfw_add_unit_sub_le hLA (hz.trans (by linarith)) 0 μ κ⟩) μ).2.1
  have hu₀ := (H W.sh hW.L_eq (w := fun _ ↦ u) (M := sp W.A.L W.A.k W.n * M)
    (o := a0 W.sh.fine * M) hω₀ hωc₀ hW.gauge hP (fun z hz μ ↦ ⟨hu.value z (h10 hz) 0, fun κ ↦ by
      rw [← MultiscaleAverages.mul_norm_Dfw (a0_pos W.sh.fine)]
      exact mul_le_mul_of_nonneg_left (hu.diff z (h10 hz) 0 κ) (a0_pos W.sh.fine).le⟩) μ).2.2
  have hx₀ : dist (W.sh.fine.ef (W.sh.fineBase x)) (W.A.ef x) ≤ 10 * a0 W.A := by
    rw [W.sh.ef_fineBase, dist_self]; positivity
  have hψ₀ : φ (W.sh.fineBase x) = ψ x := h2D_fineBase hq _
  obtain ⟨hδA, hδB, hκ⟩ := hquot W hW.L_eq hq x μ
  have hQ := HD W.sh hW.L_eq hW.gauge.gauge (hP.mono (fun _ h ↦ h) hωc₁) u μ
  set x₀ := W.sh.fineBase x
  set F := W.sh.formMap W.Φ.U (D0L (aC W.sh.fine) W.Φ.U (hmul φ u)) μ x
  set Q := W.sh.scalarMap W.Φ.U u x
  set P := W.sh.fieldMap W.Φ.U (D0L (aC W.sh.fine) W.Φ.U u) μ x
  set Du := D0L (aC W.sh.fine) W.Φ.U u μ x₀
  have e₁ : D0L (aC W.A) (W.sh.averageMap W.Φ.U) (hmul ψ (W.sh.scalarMap W.Φ.U u)) μ x =
      (ψ (x + unit _ μ) : ℂ) • P +
        (a0 W.A : ℂ)⁻¹ • ((ψ (x + unit _ μ) - ψ x : ℝ) : ℂ) • Q :=
    (WalkFamilies.Dfw_hmul _ _ μ ψ _ x).trans
      (congrArg (fun X ↦ (ψ (x + unit _ μ) : ℂ) • X + _) hQ.symm)
  have e₂ : D0L (aC W.sh.fine) W.Φ.U (hmul φ u) μ x₀ = (φ (x₀ + unit _ μ) : ℂ) • Du +
      (a0 W.sh.fine : ℂ)⁻¹ • ((φ (x₀ + unit _ μ) - ψ x : ℝ) : ℂ) • u x₀ := by
    rw [← hψ₀]
    exact WalkFamilies.Dfw_hmul _ _ μ φ u x₀
  rw [e₁, difference_defect_split (a0 W.A) (a0 W.sh.fine) (φ (x₀ + unit _ μ)) _ _ F P Q Du (u x₀),
    ← e₂]
  refine (norm_add_le _ _).trans ((add_le_add_left ((norm_sub_le _ _).trans (add_le_add_left
    ((norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)) _)) _).trans ?_)
  rw [norm_ofReal_smul, norm_ofReal_smul, norm_inv_ofReal_smul ha, norm_ofReal_smul,
    norm_ofReal_smul]
  have hωM : ω * M ≤ gb * M := by gcongr; exact hωg.trans hgb
  have hr' : a0 W.A / sM W.A W.n ≤ gb := hr.trans hgb
  have s₁ : ‖F - D0L (aC W.sh.fine) W.Φ.U (hmul φ u) μ x₀‖ ≤ C₀ * (2 * K) * gb * M := by
    refine hw.trans ?_
    calc _ = C₀ * (K * gb * M + K * (ω * M)) := by ring
      _ ≤ C₀ * (K * gb * M + K * (gb * M)) := by gcongr
      _ = _ := by ring
  have s₂ : |ψ (x + unit _ μ)| * ‖P - Du‖ ≤ C₀ * 17 * gb * M := by
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hDu.trans ?_)
    · rw [show ψ (x + unit _ μ) = φ _ from (h2D_fineBase hq _).symm]
      exact abs_h2D_le_one q' _
    · calc _ ≤ C₀ * (16 * gb * M + gb * M) := by gcongr
        _ = _ := by ring
  have s₃ : |φ (x₀ + unit _ μ) - ψ (x + unit _ μ)| * ‖Du‖ ≤ K₁ * gb * M :=
    mul_le_mul (hδB.trans (by gcongr)) (hu.diff x₀ hx₀ 0 μ) (norm_nonneg _) (by positivity)
  have s₄ : (a0 W.A)⁻¹ * (|ψ (x + unit _ μ) - ψ x| * ‖Q - u x₀‖) ≤ K₁ * (C₀ * 2) * gb * M := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hδA hu₀ (norm_nonneg _) (by positivity))
      (inv_nonneg.2 ha.le)).trans ?_
    have k : ω * sp W.A.L W.A.k W.n ≤ gb * sM W.A W.n :=
      mul_le_mul (hωg.trans hgb) hsps hsp.le hgb₀.le
    have k' : a0 W.sh.fine ≤ gb * sM W.A W.n := W.sh.a0_fine_le_a0.trans ((div_le_iff₀ hs).1 hr')
    calc _ = K₁ * C₀ * M * (a0 W.sh.fine + ω * sp W.A.L W.A.k W.n) / sM W.A W.n := by field_simp
      _ ≤ K₁ * C₀ * M * (gb * sM W.A W.n + gb * sM W.A W.n) / sM W.A W.n := by gcongr
      _ = _ := by field_simp; ring
  have s₅ : |(a0 W.sh.fine)⁻¹ * (φ (x₀ + unit _ μ) - ψ x) -
      (a0 W.A)⁻¹ * (ψ (x + unit _ μ) - ψ x)| * ‖u x₀‖ ≤ K₁ * gb * M := by
    refine (mul_le_mul hκ (hu.value x₀ hx₀ 0) (norm_nonneg _) (by positivity)).trans ?_
    calc _ = K₁ * (a0 W.A / sM W.A W.n) * (sp W.A.L W.A.k W.n / sM W.A W.n) * M := by field_simp
      _ ≤ K₁ * gb * 1 * M := by gcongr; exact (div_le_one hs).2 hsps
      _ = _ := by ring
  linarith

/-- **The defect of the local divergence** (Supplement `lem:two-run-one-cube`(i)) at a site of
`□̃⁰`: `Q'₁ h²_□ D*_U u` and `h²_□ D*_Ũ Q₁u` differ by `O((a₀/a_n)^b M)` at a site near which `u` is
bounded by `M` with the Hölder exponent `b`. -/
theorem exists_norm_divergence_defect_le [NeZero N] (G : GaugeGroup N) (L RW RX : ℕ)
    (hL : 28 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {W : TwoRunWalkSetting N} {m₀ e₀ mM : ℕ} {β cc cE γ : ℝ},
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → 0 ≤ cc → cc ≤ c →
      ∀ {q : DCube W.hD} {q' : DCube W.hD'}, IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ {u : Form1 N (SequenceAverages.N0 W.sh.fine)} {M b : ℝ}, b ≤ 1 →
      ∀ {x : Site (SequenceAverages.N0 W.A)}, x ∈ enl q.1 0 → W.IsNearField x u M b →
      ‖W.sh.scalarMap W.Φ.U (hmul (h2D W.hD' q'.1) (Ds1L (aC W.sh.fine) W.Φ.U u)) x -
        hmul (h2D W.hD q.1)
          (Ds1L (aC W.A) (W.sh.averageMap W.Φ.U) (W.sh.fieldMap W.Φ.U u)) x‖ ≤
        C * W.gain ^ b * M := by
  obtain ⟨c₀, hc₀, C₀, hC₀, H⟩ := IsLocalShift.exists_norm_maps_commutator_le G L (by omega)
  obtain ⟨c₁, hc₁, C₁, hC₁, HD⟩ := IsLocalShift.exists_norm_Ds1_fieldMap_sub_le N L (by omega)
  obtain ⟨K₁, hK₁, hosc⟩ := exists_abs_h2D_sub_le L
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨min (min (c₀ / 10) (1 / 10)) (min (c₁ / 10) (1 / (5120 * Real.sqrt N))), by positivity,
    C₀ * (K₁ * 7 * 4) + C₁ * 2, by positivity, ?_⟩
  intro W m₀ e₀ mM β cc cE γ hW hcc₀ hcc q q' hq hY u M b hb x hx hu
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have hM := hu.nonneg
  have ha := a0_pos W.A
  have hg := W.gain_pos
  have hgb := W.gain_le_rpow hb
  have hr := W.a0_div_sM_le_gain
  have hcc' : 10 * cc ≤ 1 := by
    linarith [hcc.trans ((min_le_left _ _).trans (min_le_right _ _))]
  have hP := hW.plaqBoundHS_near_centre hLA hcc₀
    (hcc.trans ((min_le_right _ _).trans (min_le_right _ _))) hq hY (enl_mono q.1 (by norm_num) hx)
  set ω := 10 * cc * W.gain ^ 2 with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hg2 : W.gain ^ 2 ≤ W.gain := by nlinarith [W.gain_le_one]
  have hωc : ω ≤ 10 * cc := mul_le_of_le_one_right (by positivity) (hg2.trans W.gain_le_one)
  have hωc₀ : ω ≤ c₀ := by linarith [hcc.trans ((min_le_left _ _).trans (min_le_left _ _))]
  have hωc₁ : ω ≤ c₁ := by linarith [hcc.trans ((min_le_right _ _).trans (min_le_left _ _))]
  set φ := h2D W.hD' q'.1
  set ψ := h2D W.hD q.1
  set gb := W.gain ^ b
  have hgb₀ : 0 < gb := Real.rpow_pos_of_pos hg b
  have hψ₀ : φ (W.sh.fineBase x) = ψ x := h2D_fineBase hq _
  -- the divergence near the site is at most `4M`
  have hDs (z) (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 7 * a0 W.A) :
      ‖Ds1L (aC W.sh.fine) W.Φ.U u z‖ ≤ 4 * M := by
    rw [Ds1L_apply, Ds1_eq_neg_sum_Ad_gradU, norm_neg]
    refine (norm_sum_le_of_le _ (n := fun _ ↦ M) fun κ _ ↦ ?_).trans_eq (by simp)
    rw [SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hW.gauge.gauge κ _))]
    refine hu.diff _ ?_ κ κ
    have h₁ := dist_triangle_left (W.sh.fine.ef (z - unit _ κ)) (W.A.ef x) (W.sh.fine.ef z)
    have h₂ := dist_ef_add_unit (z - unit _ κ) κ
    rw [sub_add_cancel] at h₂
    linarith [W.sh.a0_fine_le_a0]
  have hcomm := (H W.sh hW.L_eq (x := x) (φ := φ) (w := fun _ ↦ Ds1L (aC W.sh.fine) W.Φ.U u)
    (τ := K₁ * (7 * (a0 W.A / sM W.A W.n))) (M := 4 * M) hW.gauge
    (hP.mono (fun z hz ↦ (Set.mem_ofPred.1 hz).trans (by linarith)) hωc₀)
    (fun z hz ↦ hosc W hW.L_eq q' z _ (by rwa [W.sh.ef_fineBase])) (fun z hz _ ↦ hDs z hz) 0).2.2
  rw [hψ₀] at hcomm
  have h2 {z} (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 2 * a0 W.A) :
      dist (W.sh.fine.ef z) (W.A.ef x) ≤ 10 * a0 W.A := hz.trans (by linarith)
  have hdiv := HD W.sh hW.L_eq (x := x) (u := u) (w := 2 * gb) (n := W.n + 1) hW.gauge.gauge hω₀
    hωc₁ hM (by positivity) ?_ hP (fun z hz i ↦ ⟨(hu.value z (h2 hz) i).trans_eq ?_,
      hu.diff z (h2 hz) i⟩)
    (fun z z' hz hz' hne hd γ hγ i μ ↦
      (hu.osc z z' (h2 hz) (h2 hz') hne (hd.trans_eq (by rw [hW.L_eq])) γ hγ i μ).trans_eq
        (by ring))
  rotate_left
  · have h₁ : W.gain * (L : ℝ) ^ W.n = 1 := by
      have : (0 : ℝ) < W.A.L := by exact_mod_cast W.A.Lpos
      rw [W.gain_eq, hW.L_eq]
      rw [hW.L_eq] at this
      field_simp
    calc _ = 10 * cc * W.gain * L * (W.gain * (L : ℝ) ^ W.n) := by rw [hω]; ring
      _ = 10 * cc * W.gain * L := by rw [h₁, mul_one]
      _ ≤ 1 * gb * L := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hgb₀.le (L.cast_nonneg : (0 : ℝ) ≤ L)]
  · rw [← hW.L_eq]
    exact congrArg (· * M) (W.A.sp_shift W.n).symm
  have hsplit : W.sh.scalarMap W.Φ.U (hmul φ (Ds1L (aC W.sh.fine) W.Φ.U u)) x -
      hmul ψ (Ds1L (aC W.A) (W.sh.averageMap W.Φ.U) (W.sh.fieldMap W.Φ.U u)) x =
      (W.sh.scalarMap W.Φ.U (hmul φ (Ds1L (aC W.sh.fine) W.Φ.U u)) x -
        (ψ x : ℂ) • W.sh.scalarMap W.Φ.U (Ds1L (aC W.sh.fine) W.Φ.U u) x) -
      (ψ x : ℂ) • (Ds1 (aC W.A) (W.sh.averageMap W.Φ.U) (W.sh.fieldMap W.Φ.U u) x -
        W.sh.scalarMap W.Φ.U (Ds1 (aC W.sh.fine) W.Φ.U u) x) := by
    rw [smul_sub]
    exact (sub_sub_sub_cancel_right _ _ _).symm
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_ofReal_smul]
  have s₁ := hcomm.trans (b := _) (c := C₀ * (K₁ * 7 * 4) * gb * M) (by
    calc _ = C₀ * (K₁ * 7 * 4) * (a0 W.A / sM W.A W.n) * M := by ring
      _ ≤ _ := by gcongr; exact hr.trans hgb)
  have s₂ := (mul_le_of_le_one_left (norm_nonneg _)
    (show |ψ x| ≤ 1 from hψ₀ ▸ abs_h2D_le_one q' _)).trans hdiv
  linarith

/-- **The defects of the local difference and of the local divergence vanish outside `□̃⁰`**
(Supplement `lem:two-run-one-cube`(i)). -/
theorem difference_divergence_defect_eq_zero {W : TwoRunWalkSetting N} {q : DCube W.hD}
    {q' : DCube W.hD'} (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∉ enl q.1 0) :
    (∀ (u : Form0 N (SequenceAverages.N0 W.sh.fine)) μ,
      W.sh.formMap W.Φ.U (D0L (aC W.sh.fine) W.Φ.U (hmul (h2D W.hD' q'.1) u)) μ x -
        D0L (aC W.A) (W.sh.averageMap W.Φ.U)
          (hmul (h2D W.hD q.1) (W.sh.scalarMap W.Φ.U u)) μ x = 0) ∧
    ∀ u : Form1 N (SequenceAverages.N0 W.sh.fine),
      W.sh.scalarMap W.Φ.U (hmul (h2D W.hD' q'.1) (Ds1L (aC W.sh.fine) W.Φ.U u)) x -
        hmul (h2D W.hD q.1)
          (Ds1L (aC W.A) (W.sh.averageMap W.Φ.U) (W.sh.fieldMap W.Φ.U u)) x = 0 := by
  have ha := a0_pos W.A
  have hz (z) (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 20 * a0 W.A) : h2D W.hD' q'.1 z = 0 :=
    h2D_eq_zero_of_dist_le hL hq hx hz
  have h₀ := h2D_eq_zero hL hq hx
  refine ⟨fun u μ ↦ ?_, fun u ↦ ?_⟩
  · have h₁ : h2D W.hD q.1 (x + unit _ μ) = 0 := by
      rw [← h2D_fineBase hq]
      exact hz _ (by rw [W.sh.ef_fineBase]; linarith [dist_ef_add_unit x μ])
    rw [W.sh.formMap_congr W.Φ.U (w' := 0) (fun z h ν ↦ ?_), map_zero]
    · rw [D0L_apply, D0, WalkFamilies.Dfw_hmul, h₀, h₁]
      simp
    · have h₂ := dist_triangle (W.sh.fine.ef (z + unit _ ν)) (W.sh.fine.ef z) (W.A.ef x)
      have h₃ := dist_ef_add_unit z ν
      have h₄ := W.sh.a0_fine_le_a0
      rw [D0L_apply, D0, WalkFamilies.Dfw_hmul, hz z (by linarith), hz _ (by linarith)]
      simp
  · rw [W.sh.scalarMap_congr W.Φ.U (l' := 0) (fun z h ↦ by simp [hmul, hz z (by linarith)]),
      map_zero]
    simp [hmul, h₀]

end CoreLean.WilsonLoop
