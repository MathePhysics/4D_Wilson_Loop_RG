module

public import CoreLean.UnitFormLocal
public import CoreLean.WilsonLoop.Core.BondLoops
public import CoreLean.WilsonLoop.Core.FaceLift
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NearIdentity
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The axial lift of a datum on one bond to the face between its blocks

Let `c = (y, y + L e_μ)`, `L = 2h + 1`, be a bond of a block lattice and `U` a gauge field of the
fine lattice whose plaquettes on the two blocks of `c` are within `α` of `1`.  The Supplement
(`lem:average-lift`) lifts a matrix `Z` given at `c` with the *axial* transports: `𝓛⁰Z` is
`L Ad_{U_ax(y, z)}⁻¹ Z` on the bonds which cross from `B(c_-)` to `B(c_+)`, and `0` elsewhere.  This
file proves the statement (i) of the lemma on one bond: the linear part of the average satisfies
`Q^{pl}(U)𝓛⁰ = 𝒯_c` with an endomorphism `𝒯_c` which reads `U` on the two blocks only, preserves
`𝔤`, and is within `2¹² L² α` of the identity.

The Core's lift (`Core/FaceLift.lean`, `def:chain-fields`) has the mean transports instead of the
axial ones, and its estimate is not uniform in `L`.

## Main definitions

* `CoreLean.RelativeAverage.crossForm`: the form with a constant value on the bonds which cross.
* `CoreLean.RelativeAverage.axialFaceLift₀`, `CoreLean.RelativeAverage.axialFaceMean`: the maps
  `𝓛⁰` and `𝒯_c` on one bond.
* `CoreLean.RelativeAverage.HasPlaqBoundAt`, `CoreLean.RelativeAverage.IsSmallAt`: the hypotheses on
  the field at a bond, a bound of the plaquettes on the two blocks and its smallness.

## Main statements

* `CoreLean.RelativeAverage.norm_avgM_sub_one_le`: the average of a configuration near `1`.
* `CoreLean.RelativeAverage.avgM_moveC_crossForm`,
  `CoreLean.RelativeAverage.norm_Qpl_crossForm_sub_le`: the average, and its linear part, along a
  constant form on the face.
* `CoreLean.RelativeAverage.IsSmallAt.norm_axialFaceMean_sub_le`: **`‖𝒯_c - 1‖ ≤ 2¹² L² α`**, for
  `2¹⁴ L² α ≤ 1`.
* `CoreLean.RelativeAverage.axialFaceMean_congr`: `𝒯_c` reads the field on `B¹(c)` only;
  `CoreLean.RelativeAverage.mapsTo_axialFaceMean_lie`: it preserves `𝔤`.
* `CoreLean.RelativeAverage.IsSmallAt.isUnit_axialFaceMean`,
  `CoreLean.RelativeAverage.IsSmallAt.norm_inverse_axialFaceMean_le`,
  `CoreLean.RelativeAverage.IsSmallAt.norm_inverse_axialFaceMean_sub_le`: the inverse.

## Implementation notes

* The source computes `𝒯_c` from the derivatives of `log(e^{iY}H)` and the closed paths of the loops
  of the average.  Here the axial gauge makes `𝓛⁰Z` a constant form on the face, a constant form
  on the face is a gauge transformation up to conjugations (`avgM_moveC_crossForm`), and Cauchy's
  estimate gives the derivative.  No path is cut into pieces, and the constants are absolute.
* The bound `4h + 4 ≤ n` is that of upstream's axial gauge of the two blocks (`gauge_bound`).
* The plaquettes are measured in the operator norm (`LatticePaths.PlaqBound`), which is at most `√N`
  times the normalised Hilbert–Schmidt norm `|·|` of the source; this is the `√N` of its constants.

## References

* Supplement, `lem:average-lift`(i) and its proof; Core, `lem:axial-box`, `def:relative-average`.
-/

@[expose] public section

open Matrix NormedSpace BakerCampbellHausdorff

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular RetainedUnit
  LatticeKappa

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero n] {y : Site n} {μ : Fin 4} {h : ℕ}

/-! ### The average near the trivial field -/

/-- The line `t ↦ e^{itX}` of configurations stays in the domain of the average for
`256 L ‖X‖ |t| ≤ 1`. -/
theorem differentiableAt_avgM_UX_smul (y : Site n) (μ : Fin 4) {X : Form1 N n} {t : ℂ}
    (ht : 256 * Lr h * (‖t‖ * ‖X‖) ≤ 1) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ((avgM (UX (s • X)) y μ h : GLN) : Mat)) t := by
  have h1 := analyticAt_avgM_W2 (h := h) y μ (t • X, (0 : Form1 N n)) (by
    rw [norm_zero, add_zero, norm_smul]
    change Lr h * _ ≤ _
    linarith)
  have h2 : DifferentiableAt ℂ (fun s : ℂ ↦ (s • X, (0 : Form1 N n))) t :=
    (differentiableAt_id.smul_const X).prodMk (differentiableAt_const _)
  refine (h1.differentiableAt.comp t h2).congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [Function.comp_apply, W2, RelativeAverage.moveC_zero, UX]

/-- **The average near the trivial field, linearly**: `‖M(e^{iX})(c) - 1‖ ≤ 20 L ‖X‖` for a form
`X` of matrices with `512 L ‖X‖ ≤ 1`.  Upstream's `avgM_W2_sub_one` bounds the difference by `1/14`
for `128 L ‖X‖ ≤ 1`; the linear bound is Schwarz' lemma on the line `t ↦ e^{itX}`. -/
theorem norm_avgM_UX_sub_one_le (y : Site n) (μ : Fin 4) {X : Form1 N n}
    (hX : 512 * Lr h * ‖X‖ ≤ 1) :
    ‖((avgM (UX (N := N) X) y μ h : GLN) : Mat) - 1‖ ≤ 20 * (Lr h * ‖X‖) := by
  have hL := Lr_pos h
  rcases (norm_nonneg X).eq_or_lt with h0 | h0
  · rw [norm_eq_zero.1 h0.symm, UX, RelativeAverage.moveC_zero, avgM_oneC]
    simp
  set R : ℝ := (256 * (Lr h * ‖X‖))⁻¹ with hR
  have hq : 0 < 256 * (Lr h * ‖X‖) := by positivity
  have hR0 : 0 < R := inv_pos.2 hq
  have hR2 : 1 < R := (one_lt_inv₀ hq).2 (by nlinarith)
  have hin {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) R) : 256 * Lr h * (‖t‖ * ‖X‖) ≤ 1 := by
    have h1 : ‖t‖ * (256 * (Lr h * ‖X‖)) ≤ R * (256 * (Lr h * ‖X‖)) :=
      mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hq.le
    rw [hR, inv_mul_cancel₀ hq.ne'] at h1
    linarith
  have hz : ((avgM (UX ((0 : ℂ) • X)) y μ h : GLN) : Mat) = 1 := by
    rw [zero_smul, UX, RelativeAverage.moveC_zero, avgM_oneC, Units.val_one]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 1 / 14)
    (f := fun s : ℂ ↦ ((avgM (UX (s • X)) y μ h : GLN) : Mat)) (c := 0) (R₁ := R) (z := 1)
    (fun t ht ↦ (differentiableAt_avgM_UX_smul y μ (hin ht)).differentiableWithinAt)
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm, hz]
      have h1 := avgM_W2_sub_one (h := h) y μ (t • X) 0 (by
        rw [norm_zero, add_zero, norm_smul]
        change Lr h * _ ≤ _
        linarith [hin ht])
      rwa [W2, RelativeAverage.moveC_zero] at h1)
    (by simpa using hR2)
  rw [hz, one_smul, dist_eq_norm, dist_zero_right, norm_one, mul_one] at key
  refine key.trans ?_
  rw [hR, div_inv_eq_mul]
  nlinarith [mul_pos hL h0]

/-- **A configuration near `1` has its average near `1`**: if `‖V(b) - 1‖ ≤ a` for every bond,
`1024 L a ≤ 1`, then `‖M(V)(c) - 1‖ ≤ 40 L a`. -/
theorem norm_avgM_sub_one_le (y : Site n) (μ : Fin 4) {V : Config N n} {a : ℝ}
    (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a) (ha : 1024 * Lr h * a ≤ 1) :
    LoopsGood V y μ h ∧ ‖((avgM V y μ h : GLN) : Mat) - 1‖ ≤ 40 * (Lr h * a) := by
  have hL := Lr_pos h
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hV 0 y)
  have ha1 : a ≤ 1 / 1024 := by nlinarith
  obtain ⟨X, hXV, hX⟩ : ∃ X : Form1 N n, UX X = V ∧ ‖X‖ ≤ 2 * a := by
    refine ⟨fun ν z ↦ (1 / Complex.I : ℂ) • LogM (V ν z : Mat), ?_, ?_⟩
    · funext ν z
      refine Units.ext ?_
      simp only [UX, moveC, oneC, mul_one, expU_val, smul_smul,
        mul_one_div_cancel Complex.I_ne_zero, one_smul]
      exact exp_LogM ((hV ν z).trans_lt (by linarith))
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
      rw [norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
      exact (norm_LogM_le ((hV ν z).trans (by linarith))).trans (by linarith [hV ν z])
  have hLX : Lr h * ‖X‖ ≤ 2 * (Lr h * a) := by nlinarith
  subst hXV
  refine ⟨fun x Γ Γ' ↦ ?_, (norm_avgM_UX_sub_one_le y μ (by linarith)).trans (by linarith)⟩
  have hlen := length_lpath (n := n) y μ (offP h) (ordG h) (offP_inM h) (ordG_perm h) x Γ Γ'
  have h1 := W2_hol_sub_one X 0 (lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) y μ (2 * h + 1)
    (offP h) (ordG h) x Γ Γ')
  rw [W2, RelativeAverage.moveC_zero, norm_zero, add_zero] at h1
  refine h1.trans_lt ?_
  have h2 : ((lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
      x Γ Γ').length : ℝ) * ‖X‖ ≤ 1 / 2 := by
    have : ((lpath (ι := Pts h) (P := fun x ↦ Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h)
        x Γ Γ').length : ℝ) ≤ 6 * Lr h := by exact_mod_cast hlen
    nlinarith [norm_nonneg X]
  have := (exp_small_bound (by positivity) (h2.trans (by norm_num))).trans
    (add_le_add h2 (pow_le_pow_left₀ (by positivity) h2 2))
  exact this.trans_lt (by norm_num)

/-! ### The constant form on the face -/

open scoped Classical in
/-- **The form with the constant value `W` on the bonds of the face** between the blocks of
`c = (y, y + (2h + 1) e_μ)`: those from the block `B(c_-)` to the block `B(c_+)`. -/
def crossForm (y : Site n) (μ : Fin 4) (h : ℕ) (W : Mat) : Form1 N n :=
  fun ν z ↦ if Bm y h z ∧ Bp y h μ (z + unit n ν) then W else 0

omit [NeZero n] in
theorem crossForm_smul (t : ℂ) (W : Mat) :
    crossForm y μ h (t • W) = t • crossForm y μ h W := by
  funext ν z
  simp only [crossForm, Pi.smul_apply, smul_ite, smul_zero]

/-- No bond leads from the block `B(c_+)` to the block `B(c_-)`. -/
theorem not_bm_add_unit_of_bp (hn : 4 * h + 4 ≤ n) {z : Site n} (hz : Bp y h μ z) (ν : Fin 4) :
    ¬ Bm y h (z + unit n ν) := fun hz' ↦ by
  have h1 := (hz' μ).2
  rw [StraightExtension.rep_succ hn (.inr hz) ν] at h1
  have h2 := ((hz μ).2 rfl).1
  have h3 : (0 : ℤ) ≤ (Pi.single ν (1 : ℤ) : Fin 4 → ℤ) μ := by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  rw [Pi.add_apply] at h1
  omega

/-- A bond from the block `B(c_-)` to the block `B(c_+)` has the direction of `c`. -/
theorem eq_of_bm_of_bp (hn : 4 * h + 4 ≤ n) {z : Site n} {ν : Fin 4} (hz : Bm y h z)
    (hz' : Bp y h μ (z + unit n ν)) : ν = μ := by
  by_contra hne
  have h1 := ((hz' μ).2 rfl).1
  rw [StraightExtension.rep_succ (μ := μ) hn (.inl hz) ν, Pi.add_apply,
    Pi.single_eq_of_ne (Ne.symm hne)] at h1
  have := (hz μ).2
  omega

/-- `e^{iW}` and its inverse have norms at most `3/2` for `‖W‖ ≤ 1/4`. -/
theorem norm_expU_I_smul_le {W : Mat} (hW : ‖W‖ ≤ 1 / 4) :
    ‖(expU (Complex.I • W) : Mat)‖ ≤ 3 / 2 ∧
      ‖(((expU (Complex.I • W))⁻¹ : GLN) : Mat)‖ ≤ 3 / 2 := by
  have key {X : Mat} (hX : ‖X‖ ≤ 1 / 4) : ‖exp X‖ ≤ 3 / 2 := by
    have h1 := (norm_exp_sub_one_le ℂ X).trans
      ((exp_small_bound (norm_nonneg X) (by linarith)).trans
      (add_le_add hX (pow_le_pow_left₀ (norm_nonneg X) hX 2)))
    have h2 := norm_add_le (exp X - 1) 1
    rw [sub_add_cancel] at h2
    linarith [opNorm_one_le (N := N)]
  have hI : ‖Complex.I • W‖ ≤ 1 / 4 := by rwa [norm_smul, Complex.norm_I, one_mul]
  exact ⟨by rw [expU_val]; exact key hI, by rw [expU_inv, expU_val]; exact key (by rwa [norm_neg])⟩

open scoped Classical in
/-- The configuration which is `E V(b) E⁻¹` on the bonds `b` which end in the block `B(c_+)`, and
`V` on the other bonds. -/
def conjPlus (y : Site n) (μ : Fin 4) (h : ℕ) (V : Config N n) (E : GLN) : Config N n :=
  fun ν z ↦ if Bp y h μ (z + unit n ν) then E * V ν z * E⁻¹ else V ν z

/-- **A constant form on the face is a gauge transformation up to conjugations**:
`M(e^{iB}V)(c) = M(V')(c) e^{iW}`, where `B` is the form with the constant value `W` on the face of
`c` and `V'` is `V` conjugated by `e^{iW}` on the bonds which end in `B(c_+)`: on the two blocks of
`c`, `e^{iB}V` is the transform of `V'` by the gauge transformation which is `1` on `B(c_-)` and
`e^{-iW}` on `B(c_+)`. -/
theorem avgM_moveC_crossForm (hn : 4 * h + 4 ≤ n) (V : Config N n) (W : Mat) :
    avgM (moveC V (crossForm y μ h W)) y μ h =
      avgM (conjPlus y μ h V (expU (Complex.I • W))) y μ h * expU (Complex.I • W) := by
  classical
  set E : GLN := expU (Complex.I • W)
  set g : Site n → GLN := fun z ↦ if Bp y h μ z then E⁻¹ else 1 with hg
  have h0 : Bm y h y := by
    have := bm_ofs (y := y) (h := h) (n := n) (by omega) (v := 0) fun σ ↦ by simp
    rwa [ofs_zero] at this
  have h1 : Bp y h μ (cPlus y μ h) := bp_ofs (by omega) fun σ ↦
    ⟨fun hσ ↦ by simp [Pi.single_eq_of_ne hσ], fun hσ ↦ by
      subst hσ; simp only [Pi.single_eq_same]; push_cast; omega⟩
  have hloc : avgM (moveC V (crossForm y μ h W)) y μ h =
      avgM ((conjPlus y μ h V E).gauge g) y μ h :=
    avgM_local (by omega) fun ν z hz hz' ↦ by
      rcases hz' with hz' | hz'
      · have hz1 : Bm y h z := hz.resolve_right fun h2 ↦ not_bm_add_unit_of_bp hn h2 ν hz'
        have h2 : ¬ Bp y h μ (z + unit n ν) := fun h2 ↦ disj hz' h2
        have h3 : ¬ Bp y h μ z := fun h2 ↦ disj hz1 h2
        simp [moveC, crossForm, Config.gauge, conjPlus, hg, h2, h3]
      · rcases hz with hz | hz
        · have h3 : ¬ Bp y h μ z := fun h2 ↦ disj hz h2
          simp [moveC, crossForm, Config.gauge, conjPlus, hg, hz', hz, h3, E]
        · have h3 : ¬ Bm y h z := fun h2 ↦ disj h2 hz
          simp [moveC, crossForm, Config.gauge, conjPlus, hg, hz', hz, h3, mul_assoc]
  rw [hloc, avgM_gauge]
  simp only [hg, h1, ite_true, ite_eq_right fun h2 : Bp y h μ y ↦ disj h0 h2, one_mul,
    inv_inv]

omit [NeZero n] in
/-- The conjugated configuration is near `1` with the constant `9a/4`, for `‖W‖ ≤ 1/4`. -/
theorem norm_conjPlus_sub_one_le {V : Config N n} {a : ℝ} (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a)
    {W : Mat} (hW : ‖W‖ ≤ 1 / 4) (ν : Fin 4) (z : Site n) :
    ‖(conjPlus y μ h V (expU (Complex.I • W)) ν z : Mat) - 1‖ ≤ 9 / 4 * a := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hV ν z)
  rw [conjPlus]
  split_ifs
  · obtain ⟨h1, h2⟩ := norm_expU_I_smul_le hW
    set E : GLN := expU (Complex.I • W)
    have e : ((E * V ν z * E⁻¹ : GLN) : Mat) - 1 = E * ((V ν z : Mat) - 1) * (E⁻¹ : GLN) := by
      rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
    rw [e]
    calc _ ≤ ‖(E : Mat)‖ * ‖(V ν z : Mat) - 1‖ * ‖((E⁻¹ : GLN) : Mat)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 3 / 2 * a * (3 / 2) := by gcongr; exact hV ν z
      _ = 9 / 4 * a := by ring
  · exact (hV ν z).trans (by linarith)

/-- The matrix under the logarithm of `Q^{pl}(V)` along the line `tB`, `B` the form with the
constant value `W` on the face, is within `200 L a` of `e^{itW}` for `‖W‖ ≤ 1/4`. -/
theorem norm_avgM_crossForm_mul_inv_sub_le (hn : 4 * h + 4 ≤ n) {V : Config N n} {a : ℝ}
    (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a) (ha : 2 ^ 12 * Lr h * a ≤ 1) {W : Mat}
    (hW : ‖W‖ ≤ 1 / 4) :
    ‖((avgM (moveC V (crossForm y μ h W)) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) -
      exp (Complex.I • W)‖ ≤ 200 * (Lr h * a) := by
  have hL := Lr_pos h
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hV 0 y)
  have hLa : 0 ≤ Lr h * a := by positivity
  obtain ⟨-, h1⟩ := norm_avgM_sub_one_le (h := h) y μ
    (norm_conjPlus_sub_one_le (y := y) (μ := μ) (h := h) hV hW) (by linarith)
  obtain ⟨-, h2⟩ := norm_avgM_sub_one_le y μ hV (h := h) (by linarith)
  obtain ⟨h3, -⟩ := norm_expU_I_smul_le hW
  have h4 := norm_inv_le_of_near_one (a := 1 / 100) (by norm_num) (h2.trans (by linarith))
  rw [avgM_moveC_crossForm hn, ← expU_val]
  set E : GLN := expU (Complex.I • W)
  set M := avgM (conjPlus y μ h V E) y μ h
  set M₀ := avgM V y μ h
  have e : ((M * E * M₀⁻¹ : GLN) : Mat) - E = ((M : Mat) - 1) * E * (M₀⁻¹ : GLN) -
      E * ((M₀⁻¹ : GLN) * ((M₀ : Mat) - 1)) := by
    rw [mul_sub, Units.inv_mul, mul_one, Units.val_mul, Units.val_mul]
    noncomm_ring
  rw [e]
  have h5 : ‖((M₀⁻¹ : GLN) : Mat)‖ ≤ 100 / 99 := h4.trans_eq (by norm_num)
  calc _ ≤ ‖(M : Mat) - 1‖ * ‖(E : Mat)‖ * ‖((M₀⁻¹ : GLN) : Mat)‖ +
          ‖(E : Mat)‖ * (‖((M₀⁻¹ : GLN) : Mat)‖ * ‖(M₀ : Mat) - 1‖) :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))))
    _ ≤ 40 * (Lr h * (9 / 4 * a)) * (3 / 2) * (100 / 99) +
          3 / 2 * (100 / 99 * (40 * (Lr h * a))) := by gcongr
    _ ≤ 200 * (Lr h * a) := by linarith

/-- The matrix under the logarithm of `Q^{pl}(V)` along the line `tB` is holomorphic in `t` for
`|t| ‖W‖ ≤ 1/4`. -/
theorem differentiableAt_avgM_crossForm (hn : 4 * h + 4 ≤ n) {V : Config N n} {a : ℝ}
    (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a) (ha : 2 ^ 12 * Lr h * a ≤ 1) {W : Mat} {t : ℂ}
    (ht : ‖t • W‖ ≤ 1 / 4) :
    DifferentiableAt ℂ (fun s : ℂ ↦
      ((avgM (moveC V (crossForm y μ h (s • W))) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) t := by
  have hL := Lr_pos h
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hV 0 y)
  have hE : DifferentiableAt ℂ (fun s : ℂ ↦ (expU (Complex.I • s • W) : Mat)) t := by
    simp only [expU_val]
    exact (exp_analytic _).differentiableAt.comp t
      ((differentiableAt_id.smul_const W).const_smul Complex.I)
  have hE' : DifferentiableAt ℂ (fun s : ℂ ↦ (((expU (Complex.I • s • W))⁻¹ : GLN) : Mat)) t := by
    simp only [expU_inv, expU_val]
    exact (exp_analytic _).differentiableAt.comp t
      ((differentiableAt_id.smul_const W).const_smul Complex.I).neg
  obtain ⟨hl, -⟩ := norm_avgM_sub_one_le (h := h) y μ
    (norm_conjPlus_sub_one_le (y := y) (μ := μ) (h := h) hV ht) (by linarith [mul_nonneg hL.le ha0])
  have hM := avgM_differentiableAt (fun s : ℂ ↦ conjPlus y μ h V (expU (Complex.I • s • W)))
    (p₀ := t) (fun ν z ↦ by
      simp only [conjPlus]
      split_ifs
      · simp only [Units.val_mul]
        exact (hE.mul (differentiableAt_const _)).mul hE'
      · exact differentiableAt_const _) y μ h hl
  simp only [avgM_moveC_crossForm hn, Units.val_mul]
  exact (hM.mul hE).mul (differentiableAt_const _)

/-- **The linear part of the average on a constant form on the face** (Supplement, the proof of
`lem:average-lift`(i)): for a configuration `V` with `‖V(b) - 1‖ ≤ a` on all bonds, `2¹² L a ≤ 1`,
`‖L Q^{pl}(V)B - W‖ ≤ 2¹⁰ L a ‖W‖` for the form `B` with the constant value `W` on the face.  The
matrix under the logarithm along the line `tB` is `M(V'_t)(c) e^{itW} M(V)(c)⁻¹` with a
configuration `V'_t` near `1` (`avgM_moveC_crossForm`), so that it differs from `e^{itW}` by
`O(L a)` for `|t| ‖W‖ ≤ 1/4`, and Cauchy's estimate bounds the derivative. -/
theorem norm_Qpl_crossForm_sub_le (hn : 4 * h + 4 ≤ n) {V : Config N n} {a : ℝ}
    (hV : ∀ ν z, ‖(V ν z : Mat) - 1‖ ≤ a) (ha : 2 ^ 12 * Lr h * a ≤ 1) (W : Mat) :
    ‖((2 * h + 1 : ℕ) : ℂ) • Qpl V y μ h (crossForm y μ h W) - W‖ ≤
      2 ^ 10 * (Lr h * a) * ‖W‖ := by
  have hL := Lr_pos h
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hV 0 y)
  rcases eq_or_ne W 0 with rfl | hW0
  · have : crossForm y μ h (0 : Mat) = 0 := by
      simpa using crossForm_smul (n := n) (y := y) (μ := μ) (h := h) 0 (0 : Mat)
    simp [this]
  have hW : 0 < ‖W‖ := norm_pos_iff.2 hW0
  set B := crossForm y μ h W with hB
  set P : Form1 N n → Mat := fun B ↦ ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)
    with hP
  -- the derivative of the matrix under the logarithm
  have hPd : DifferentiableAt ℂ P 0 := by
    simp only [hP, Units.val_mul]
    exact (avgM_differentiableAt (fun B ↦ moveC V B) (RelativeAverage.moveC_differentiableAt V 0)
      y μ h (by
        rw [RelativeAverage.moveC_zero]
        exact (norm_avgM_sub_one_le y μ hV (by nlinarith [mul_nonneg hL.le ha0])).1)).mul
      (differentiableAt_const _)
  have hP0 : P 0 = 1 := by simp [hP]
  have hQ : ((2 * h + 1 : ℕ) : ℂ) • Qpl V y μ h B = (1 / Complex.I : ℂ) • fderiv ℂ P 0 B := by
    have h1 := ((LogM_comp_one hPd.hasFDerivAt hP0).const_smul (1 / Complex.I : ℂ)).fderiv
    change ((2 * h + 1 : ℕ) : ℂ) • (((2 * h + 1 : ℕ) : ℂ)⁻¹ •
      fderiv ℂ (fun B ↦ (1 / Complex.I : ℂ) • LogM (P B)) 0 B) = _
    rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 (by omega))]
    exact congrArg (fun T : Form1 N n →L[ℂ] Mat ↦ T B) h1
  -- the comparison with `e^{itW}`
  have hD : HasDerivAt (fun t : ℂ ↦ P (crossForm y μ h (t • W)) - exp (Complex.I • t • W))
      (fderiv ℂ P 0 B - Complex.I • W) 0 := by
    have h1 : HasDerivAt (fun t : ℂ ↦ t • B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const B
    have h2 : HasDerivAt (fun t : ℂ ↦ t • Complex.I • W) (Complex.I • W) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const (Complex.I • W)
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (f := fun t : ℂ ↦ t • B)
      (by simpa using hPd.hasFDerivAt) h1
    have h4 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (f := fun t : ℂ ↦ t • Complex.I • W)
      (l := (exp : Mat → Mat)) (l' := (1 : Mat →L[ℂ] Mat))
      (by simpa using hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Mat)) h2
    refine (h3.sub h4).congr_of_eventuallyEq (.of_forall fun t ↦ ?_)
    simp only [Function.comp_apply, Pi.sub_apply, crossForm_smul, hB, smul_comm Complex.I t W]
  have hin {t : ℂ} (ht : t ∈ Metric.closedBall (0 : ℂ) (1 / (4 * ‖W‖))) : ‖t • W‖ ≤ 1 / 4 := by
    rw [mem_closedBall_zero_iff, le_div_iff₀ (by positivity)] at ht
    rw [norm_smul]
    linarith
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (C := 200 * (Lr h * a))
    (R := 1 / (4 * ‖W‖)) (by positivity)
    (f := fun t : ℂ ↦ P (crossForm y μ h (t • W)) - exp (Complex.I • t • W))
    (DifferentiableOn.diffContOnCl_ball (U := Metric.closedBall 0 (1 / (4 * ‖W‖)))
      (fun t ht ↦ ((differentiableAt_avgM_crossForm hn hV ha (hin ht)).sub
        ((exp_analytic _).differentiableAt.comp t ((differentiableAt_id.smul_const W).const_smul
          Complex.I))).differentiableWithinAt) subset_rfl)
    (fun t ht ↦ norm_avgM_crossForm_mul_inv_sub_le hn hV ha
      (hin (Metric.sphere_subset_closedBall ht)))
  rw [hD.deriv] at hC
  have e : (1 / Complex.I : ℂ) • fderiv ℂ P 0 B - W =
      (1 / Complex.I : ℂ) • (fderiv ℂ P 0 B - Complex.I • W) := by
    rw [smul_sub, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
  rw [hQ, e, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
  refine hC.trans ?_
  rw [div_div_eq_mul_div, div_one]
  nlinarith [mul_nonneg (mul_nonneg hL.le ha0) hW.le]

/-! ### Small plaquettes on the two blocks of a bond -/

/-- **Plaquettes at most `α` on the two blocks of a bond**: `U` is a gauge field whose plaquettes on
the blocks of `c = (y, y + (2h + 1) e_μ)` are within `α` of `1` in the operator norm, on a lattice
on which the two blocks have an axial gauge (Supplement, the hypothesis of `lem:average-lift`(i)
without the smallness). -/
structure HasPlaqBoundAt (U : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (α : ℝ) : Prop where
  /-- The lattice is large enough for the axial gauge of the two blocks. -/
  le_sites : 4 * h + 4 ≤ n
  /-- The field is unitary. -/
  isGaugeField : U.IsGaugeField
  /-- The bound is not negative. -/
  nonneg : 0 ≤ α
  /-- The plaquettes on the two blocks are within `α` of `1`. -/
  plaqBound : PlaqBound U (boxR y (loD h) (hiD h μ μ)) α

/-- **Small plaquettes on the two blocks of a bond** (Supplement, the hypothesis of
`lem:average-lift`(i)): `HasPlaqBoundAt` with `2¹⁴ L² α ≤ 1`, `L = 2h + 1`. -/
structure IsSmallAt (U : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (α : ℝ) : Prop
    extends HasPlaqBoundAt U y μ h α where
  /-- The smallness of the bound. -/
  small : 2 ^ 14 * (Lr h ^ 2 * α) ≤ 1

/-! ### The axial lift on one bond -/

/-- **In the axial gauge of the two blocks a field with small plaquettes is near `1`**: if `U` is
unitary with plaquettes within `α` of `1` in the operator norm on the two blocks of the bond
`(y, y + (2h + 1) e_μ)`, then `‖U^u(b) - 1‖ ≤ (8h + 2) α`, `u(z) = U_ax(y, z)`, on the bonds `b` of
the two blocks (upstream's `gauge_bound`; Core, `lem:axial-box`). -/
theorem HasPlaqBoundAt.norm_gauge_uG_sub_one_le {U : Config N n} {α : ℝ}
    (H : HasPlaqBoundAt U y μ h α) {ν : Fin 4} {z : Site n} (hz : BoxBond y h μ ν z) :
    ‖(U.gauge (uG U y h) ν z : Mat) - 1‖ ≤ ((8 * h + 2 : ℕ) : ℝ) * α := by
  obtain ⟨h1, h2⟩ := box_bond H.le_sites hz
  have := gauge_bound U H.isGaugeField H.le_sites y μ μ H.nonneg H.plaqBound (rep y h z) ν h1 h2
  rwa [StraightExtension.ofs_rep] at this

/-- In the axial gauge a field with small plaquettes on the two blocks of a bond agrees there with a
configuration which is near `1` on all bonds. -/
theorem HasPlaqBoundAt.exists_eq_gauge_uG_and_norm_sub_one_le {U : Config N n} {α : ℝ}
    (H : HasPlaqBoundAt U y μ h α) :
    ∃ W : Config N n, (∀ ν z, BoxBond y h μ ν z → U.gauge (uG U y h) ν z = W ν z) ∧
      ∀ ν z, ‖(W ν z : Mat) - 1‖ ≤ 4 * Lr h * α := by
  classical
  have hL := Lr_pos h
  have hα := H.nonneg
  have ha : ((8 * h + 2 : ℕ) : ℝ) * α ≤ 4 * Lr h * α := by
    refine mul_le_mul_of_nonneg_right ?_ hα
    simp only [Lr]
    push_cast
    linarith
  refine ⟨fun ν z ↦ if BoxBond y h μ ν z then U.gauge (uG U y h) ν z else 1,
    fun ν z hz ↦ (ite_eq_left hz).symm, fun ν z ↦ ?_⟩
  dsimp only
  split_ifs with hz
  · exact (H.norm_gauge_uG_sub_one_le hz).trans ha
  · simp only [Units.val_one, sub_self, norm_zero]
    positivity

/-- **In the axial gauge the average is near `1`** (Core, `lem:average-domain`(i), with an absolute
constant): `‖M(U^u)(c) - 1‖ ≤ 160 L² α`. -/
theorem IsSmallAt.norm_avgM_gauge_uG_sub_one_le {U : Config N n} {α : ℝ}
    (H : IsSmallAt U y μ h α) :
    ‖(avgM (U.gauge (uG U y h)) y μ h : Mat) - 1‖ ≤ 160 * (Lr h ^ 2 * α) := by
  obtain ⟨W, hW, hWa⟩ := H.exists_eq_gauge_uG_and_norm_sub_one_le
  have hL2 : 0 ≤ Lr h ^ 2 * α := mul_nonneg (sq_nonneg _) H.nonneg
  rw [avgM_local (V' := W) (by have := H.le_sites; omega) fun ν z hz hz' ↦ hW ν z ⟨hz, hz'⟩]
  exact (norm_avgM_sub_one_le y μ hWa (by linarith [H.small])).2.trans_eq (by ring)

open scoped Classical in
/-- **The axial lift `𝓛⁰`** of a datum `Z` on the bond `c = (y, y + L e_μ)`, `L = 2h + 1`
(Supplement, `lem:average-lift`): `L Ad_{V_ax(y, z)}⁻¹ Z` on the
bonds `(z, z')` which cross `c`, those with
`z ∈ B(c_-)` and `z' ∈ B(c_+)`, and `0` elsewhere.  The lift `faceLift₀` of the Core
(`def:chain-fields`) has the mean transports `V(y, z)` instead of the axial transports
`V_ax(y, z)` (`CoreLean.RegularAverages.uG`). -/
def axialFaceLift₀ (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →ₗ[ℂ] Form1 N n where
  toFun Z ν z := if Bm y h z ∧ Bp y h μ (z + unit n ν) then
    ((2 * h + 1 : ℕ) : ℂ) • Ad (uG V y h z)⁻¹ Z else 0
  map_add' Z Z' := by
    funext ν z
    simp only [Pi.add_apply]
    split_ifs <;> simp [Ad_add]
  map_smul' c Z := by
    funext ν z
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs
    · rw [Ad_smul, smul_comm]
    · rw [smul_zero]

omit [NeZero n] in
/-- The axial lift on a bond which crosses `c`. -/
theorem axialFaceLift₀_apply_of_cross (V : Config N n) (Z : Mat) {ν : Fin 4} {z : Site n}
    (hz : Bm y h z) (hz' : Bp y h μ (z + unit n ν)) :
    axialFaceLift₀ V y μ h Z ν z = ((2 * h + 1 : ℕ) : ℂ) • Ad (uG V y h z)⁻¹ Z :=
  ite_eq_left ⟨hz, hz'⟩

omit [NeZero n] in
/-- The axial lift vanishes on the bonds which do not cross `c`. -/
theorem axialFaceLift₀_apply_of_not_cross (V : Config N n) (Z : Mat) {ν : Fin 4} {z : Site n}
    (hz : ¬ (Bm y h z ∧ Bp y h μ (z + unit n ν))) : axialFaceLift₀ V y μ h Z ν z = 0 :=
  ite_eq_right hz

/-- **`𝒯_c = Q^{pl}(V)𝓛⁰`** on one bond, with the axial lift (Supplement, `lem:average-lift`(i)). -/
def axialFaceMean (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →L[ℂ] Mat :=
  Qpl V y μ h ∘L (axialFaceLift₀ V y μ h).toContinuousLinearMap

omit [NeZero n] in
/-- The defining identity of `𝒯_c`. -/
theorem axialFaceMean_apply (V : Config N n) (Z : Mat) :
    axialFaceMean V y μ h Z = Qpl V y μ h (axialFaceLift₀ V y μ h Z) := rfl

/-- The axial transport from the centre of a block to a point of the block reads the field on the
bonds of the block only. -/
theorem uG_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → V ν z = V' ν z) {z : Site n}
    (hz : Bm y h z) : uG V y h z = uG V' y h z :=
  StraightExtension.hol_congr_of _ fun t ht ↦ by
    obtain ⟨h1, h2⟩ := stair_in_block hn hz _ (by decide) t ht
    exact val_eq_of_pos hVV t h1 h2

/-- **`𝒯_c` reads the field on the bonds of `B¹(c)` only** (Supplement, `lem:average-lift`(i)). -/
theorem axialFaceMean_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) :
    axialFaceMean V y μ h = axialFaceMean V' y μ h := by
  have hQ : Qpl V y μ h = Qpl V' y μ h := Qt_local hn hVV
  refine ContinuousLinearMap.ext fun Z ↦ ?_
  rw [axialFaceMean_apply, axialFaceMean_apply, hQ]
  refine congrArg (Qpl V' y μ h) ?_
  funext ν z
  by_cases hz : Bm y h z ∧ Bp y h μ (z + unit n ν)
  · rw [axialFaceLift₀_apply_of_cross _ _ hz.1 hz.2, axialFaceLift₀_apply_of_cross _ _ hz.1 hz.2,
      uG_congr hn (fun ν z h1 h2 ↦ hVV ν z ⟨.inl h1, .inl h2⟩) hz.1]
  · rw [axialFaceLift₀_apply_of_not_cross _ _ hz, axialFaceLift₀_apply_of_not_cross _ _ hz]

omit [NeZero n] in
/-- In the axial gauge the axial lift is the constant form on the face. -/
theorem AdF_uG_axialFaceLift₀ (V : Config N n) (Z : Mat) :
    AdF (uG V y h) (axialFaceLift₀ V y μ h Z) =
      crossForm y μ h (((2 * h + 1 : ℕ) : ℂ) • Z) := by
  funext ν z
  change Ad (uG V y h z) (axialFaceLift₀ V y μ h Z ν z) = _
  by_cases hz : Bm y h z ∧ Bp y h μ (z + unit n ν)
  · rw [axialFaceLift₀_apply_of_cross _ _ hz.1 hz.2, crossForm, ite_eq_left hz, Ad_smul, ← Ad_mul,
      mul_inv_cancel, Ad_one]
  · rw [axialFaceLift₀_apply_of_not_cross _ _ hz, crossForm, ite_eq_right hz]
    simp [Ad]

/-- **`𝒯_c` is near the identity, uniformly in `L`** (Supplement, `lem:average-lift`(i)):
`‖𝒯_c Z - Z‖ ≤ 2¹² L² α ‖Z‖` for a gauge field `U` whose plaquettes on `B¹(c)` are within `α` of
`1`, `2¹⁴ L² α ≤ 1`.  The constants are absolute, as the plaquettes are measured in the operator
norm, which is at most `√N` times the norm `|·|` of the source (`opNorm_le_sqrt_mul_hs`). -/
theorem IsSmallAt.norm_axialFaceMean_sub_le {U : Config N n} {α : ℝ} (H : IsSmallAt U y μ h α)
    (Z : Mat) : ‖axialFaceMean U y μ h Z - Z‖ ≤ 2 ^ 12 * (Lr h ^ 2 * α) * ‖Z‖ := by
  have hL := Lr_pos h
  have hn := H.le_sites
  have hs := H.small
  obtain ⟨u, hu⟩ : ∃ u, u = uG U y h := ⟨_, rfl⟩
  obtain ⟨W, hW, hWa⟩ := H.exists_eq_gauge_uG_and_norm_sub_one_le
  rw [← hu] at hW
  have h1 : axialFaceMean U y μ h Z =
      Qpl W y μ h (crossForm y μ h (((2 * h + 1 : ℕ) : ℂ) • Z)) := by
    have h2 := Qt_gauge (h := h) (by omega) U u y μ (axialFaceLift₀ U y μ h Z)
    rw [hu, AdF_uG_axialFaceLift₀, uG_base U hn, Ad_one, ← hu] at h2
    refine (h2.symm.trans ?_ :)
    exact congrArg (fun T : Form1 N n →L[ℂ] Mat ↦ T _)
      (Qt_local (by omega) hW)
  have h2 := norm_Qpl_crossForm_sub_le (y := y) (μ := μ) hn hWa (by linarith)
    (((2 * h + 1 : ℕ) : ℂ) • Z)
  rw [← h1, ← smul_sub, norm_smul, norm_smul, Complex.norm_natCast] at h2
  change Lr h * _ ≤ _ * (Lr h * _) at h2
  refine le_of_mul_le_mul_left (h2.trans_eq ?_) hL
  ring

/-- The hypothesis of the lemma gives `‖𝒯_c - 1‖ ≤ 1/4`. -/
private theorem IsSmallAt.norm_axialFaceMean_sub_le_quarter {U : Config N n} {α : ℝ}
    (H : IsSmallAt U y μ h α) (Z : Mat) : ‖axialFaceMean U y μ h Z - Z‖ ≤ 1 / 4 * ‖Z‖ :=
  (H.norm_axialFaceMean_sub_le Z).trans
    (mul_le_mul_of_nonneg_right (by linarith [H.small]) (norm_nonneg Z))

/-- **`𝒯_c` is invertible** (Supplement, the proof of `lem:average-lift`(ii)). -/
theorem IsSmallAt.isUnit_axialFaceMean {U : Config N n} {α : ℝ} (H : IsSmallAt U y μ h α) :
    IsUnit (axialFaceMean U y μ h) :=
  ContinuousLinearMap.isUnit_of_norm_apply_sub_le (by norm_num) H.norm_axialFaceMean_sub_le_quarter

/-- `𝒯_c 𝒯_c⁻¹ = 1`. -/
theorem IsSmallAt.axialFaceMean_inverse_apply {U : Config N n} {α : ℝ} (H : IsSmallAt U y μ h α)
    (Z : Mat) : axialFaceMean U y μ h (Ring.inverse (axialFaceMean U y μ h) Z) = Z :=
  ContinuousLinearMap.apply_ringInverse_apply H.isUnit_axialFaceMean Z

/-- **`‖𝒯_c⁻¹‖ ≤ 2`** (Supplement, the proof of `lem:average-lift`(ii)). -/
theorem IsSmallAt.norm_inverse_axialFaceMean_le {U : Config N n} {α : ℝ} (H : IsSmallAt U y μ h α)
    (Z : Mat) : ‖Ring.inverse (axialFaceMean U y μ h) Z‖ ≤ 2 * ‖Z‖ := by
  linarith [ContinuousLinearMap.mul_norm_ringInverse_apply_le (by norm_num)
    H.norm_axialFaceMean_sub_le_quarter Z, norm_nonneg Z]

/-- **`‖𝒯_c⁻¹ - 1‖ ≤ 2¹³ L² α`** (Supplement, the proof of `lem:average-lift`(ii)). -/
theorem IsSmallAt.norm_inverse_axialFaceMean_sub_le {U : Config N n} {α : ℝ}
    (H : IsSmallAt U y μ h α) (Z : Mat) :
    ‖Ring.inverse (axialFaceMean U y μ h) Z - Z‖ ≤ 2 ^ 13 * (Lr h ^ 2 * α) * ‖Z‖ := by
  have h1 := H.norm_axialFaceMean_sub_le (Ring.inverse (axialFaceMean U y μ h) Z)
  rw [H.axialFaceMean_inverse_apply, norm_sub_rev] at h1
  refine h1.trans ((mul_le_mul_of_nonneg_left (H.norm_inverse_axialFaceMean_le Z) ?_).trans_eq
    (by ring))
  exact mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) H.nonneg)

/-! ### Values in the Lie algebra -/

open Filter Topology in
/-- The loops of `e^{iB}V` stay strictly inside a ball about `1` for `B` near `0` (upstream's
`eventually_loopsGood` for any radius). -/
theorem eventually_loopsIn_ball {V : Config N n} {r : ℝ}
    (hl : LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) V y μ h) :
    ∀ᶠ B in 𝓝 (0 : Form1 N n), LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) (moveC V B) y μ h := by
  refine eventually_all.2 fun x ↦ eventually_all.2 fun Γ ↦ eventually_all.2 fun Γ' ↦ ?_
  have h1 := (hol_differentiableAt (fun B ↦ moveC V B)
    (RelativeAverage.moveC_differentiableAt V (0 : Form1 N n)) (lpath (ι := Pts h)
      (P := fun x ↦ Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ')).continuousAt
  refine ((h1.sub continuousAt_const).norm).eventually_lt continuousAt_const ?_
  change ‖(((moveC V 0).hol _ : GLN) : Mat) - 1‖ < r
  rw [RelativeAverage.moveC_zero]
  exact hl x Γ Γ'

open Filter Topology in
/-- **`Q^{pl}(V)` maps `𝔤` to `𝔤`** for a gauge field `V` with values in `G` whose loops at the bond
lie strictly inside the ball of a radius of the logarithm (`GaugeGroup.IsLogRadius`): for a form `B`
with values in `𝔤` and small real `t`, `M(e^{itB}V)(c) M(V)(c)⁻¹` is an element of `G` near `1`.
Upstream's `RetainedUnit.LQt_mem_lie` has the same conclusion under its own hypothesis on the bonds
(`RetainedUnit.BondHyp`) instead of the loops. -/
theorem Qpl_mem_lie {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {V : Config N n} (hV : IsGField G V)
    (hl : LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) V y μ h) {B : Form1 N n}
    (hB : ∀ ν z, B ν z ∈ G.lie) : Qpl V y μ h B ∈ G.lie := by
  have hlog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie := fun W hW hWr ↦ by
    obtain ⟨A, hA, -, -, hA', -⟩ := hr.chart W hW hWr
    rwa [hA', smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
  have hgood : LoopsGood V y μ h := fun x Γ Γ' ↦ (hl x Γ Γ').trans hr.lt_one
  have hd := RelativeAverage.moveC_differentiableAt V (0 : Form1 N n)
  have hline : Tendsto (fun t : ℝ ↦ (t : ℂ) • B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' _ _ (by simp)
  -- the loops of `e^{itB}V` and the matrix under the logarithm stay in the ball
  have h1 : ∀ᶠ t : ℝ in 𝓝 0,
      LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) (moveC V ((t : ℂ) • B)) y μ h :=
    hline.eventually (eventually_loopsIn_ball hl)
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, ‖((avgM (moveC V ((t : ℂ) • B)) y μ h * (avgM V y μ h)⁻¹ : GLN) :
      Mat) - 1‖ < r := by
    refine hline.eventually (p := fun B' ↦
      ‖((avgM (moveC V B') y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) - 1‖ < r) ?_
    refine ContinuousAt.eventually_lt (ContinuousAt.norm (ContinuousAt.sub ?_ continuousAt_const))
      continuousAt_const ?_
    · simp only [Units.val_mul]
      exact ((avgM_differentiableAt (fun B ↦ moveC V B) hd y μ h
        (by rwa [RelativeAverage.moveC_zero])).mul (differentiableAt_const _)).continuousAt
    · simpa using hr.pos
  have h3 := QLie.fderiv_mem_real (fun B ↦ (1 / Complex.I : ℂ) •
    LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)) hG.isClosed_lie G.zero_mem_lie
    (fun a ha b hb ↦ (G.lieSubmodule hG).sub_mem ha hb) (fun t a ha ↦ G.smul_mem_lie ha t) B (by
      filter_upwards [h1, h2] with t ht ht'
      refine hlog _ (G.carrier.mul_mem ?_ (G.carrier.inv_mem ?_)) ht'.le
      · refine avgM_mem_of_log_radius G G.isClosed_mats hlog _ (fun ν z ↦ ?_) y μ h
          fun x Γ Γ' ↦ (ht x Γ Γ').le
        exact G.carrier.mul_mem (exp_mem_of_lie G (G.smul_mem_lie (hB ν z) t)) (hV ν z)
      · exact avgM_mem_of_log_radius G G.isClosed_mats hlog V hV y μ h fun x Γ Γ' ↦ (hl x Γ Γ').le)
  have h4 := G.smul_mem_lie h3 ((2 * h + 1 : ℕ) : ℝ)⁻¹
  rwa [Complex.ofReal_inv, Complex.ofReal_natCast] at h4

/-- **`𝒯_c` maps `𝔤` into itself** (Supplement, `lem:average-lift`(i)), for a gauge field whose
loops at the bond lie strictly inside the ball of a radius of the logarithm. -/
theorem mapsTo_axialFaceMean_lie {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {V : Config N n} (hV : IsGField G V)
    (hl : LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) V y μ h) :
    Set.MapsTo (axialFaceMean V y μ h) G.lie G.lie := fun Z hZ ↦ by
  refine Qpl_mem_lie hr hG hV hl fun ν z ↦ ?_
  change axialFaceLift₀ V y μ h Z ν z ∈ G.lie
  by_cases hz : Bm y h z ∧ Bp y h μ (z + unit n ν)
  · rw [axialFaceLift₀_apply_of_cross _ _ hz.1 hz.2]
    have := G.smul_mem_lie (G.Ad_mem_lie (U := (uG V y h z)⁻¹)
      (G.carrier.inv_mem (hV.hol_mem _)) hZ) ((2 * h + 1 : ℕ) : ℝ)
    rwa [Complex.ofReal_natCast] at this
  · rw [axialFaceLift₀_apply_of_not_cross _ _ hz]
    exact G.zero_mem_lie

/-- **`𝒯_c⁻¹` maps `𝔤` into itself**, where `𝒯_c` is invertible
(`IsSmallAt.isUnit_axialFaceMean`). -/
theorem mapsTo_inverse_axialFaceMean_lie {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {V : Config N n} (hV : IsGField G V)
    (hl : LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) V y μ h) (hu : IsUnit (axialFaceMean V y μ h)) :
    Set.MapsTo (Ring.inverse (axialFaceMean V y μ h) : Mat →L[ℂ] Mat) G.lie G.lie :=
  ContinuousLinearMap.mapsTo_ringInverse (S := G.lieSubmodule hG) hu
    (mapsTo_axialFaceMean_lie hr hG hV hl)

end RelativeAverage

end CoreLean
