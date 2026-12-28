module

public import CoreLean.WilsonLoop.Core.UnitAverageEstimates

/-!
# The bonds which cross from one block of `c` to the other in the linear part of `eq:unit-average`

The central bond `b_0(c)` of a bond `c = (μ, y)` of the block lattice is one of the `L³` bonds of
the unit lattice which go from the block `B^1(c_-)` to the block `B^1(c_+)`: the bonds
`(μ, L y + v)` with `v_μ = h`, `|v_σ| ≤ h`, `L = 2h + 1`.  Each of them enters the average of `c` as
the central bond does (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the remark before
`lem:unit-average-bond`): it lies on no path inside a block, and on `L` of the straight paths
`[x, x + L e_μ]`, `x ∈ B^1(c_-)`, so that at the trivial field `L Q̃ δ_b Z = L⁻³ Z`.  Near the
trivial field the linear part differs by at most `4 ‖A‖_c / r_0²` (the proof of
`lem:unit-average-bond`(i)), which is at most `L⁻³/8`; so `Z ↦ (Q̃ δ_b Z)(c)` is injective at every
crossing bond `b`, as `q_c` is.

## Main statements

* `CoreLean.RelativeAverage.TsumL_single_ofs`, `Qpl_oneC_single_ofs`: the line sums and
  `L Q^{pl}(1)` on a form carried by a crossing bond.
* `CoreLean.WilsonLoop.norm_smul_unitQ_moveC_one_sub_le`: `‖L (Q̃(e^{iA}) B - Q̃(1) B)(c)‖ ≤
  4 ‖A‖_c ‖B‖ / r_0²` for every form `B`.
* `CoreLean.WilsonLoop.IsNearTrivialWith.eq_zero_of_unitQ_single_ofs_eq_zero`: the injectivity of
  `Z ↦ (Q̃ δ_b Z)(c)`.

## Implementation notes

* `Core/UnitAverageTrivial.lean` and `Core/UnitAverageLinearPart.lean` treat the central bond, the
  case `v = h e_μ`, and the restriction of `Q̃` to it, `q_c`.

## References

* Core, `def:block-paths`, `def:unit-average`, `lem:unit-average-bond`(i).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular

variable {n : ℕ} [NeZero n] {h : ℕ} {μ : Fin 4} {v : Fin 4 → ℤ}

/-- **The line sums carry each crossing bond `L` times** (Core, the remark before
`lem:unit-average-bond`): on a lattice with at least `4h + 2` sites per side, for an offset `v` of
the block with `v_μ = h`, the form `δ_b Z` carried by the bond `b` from `y + v` to `y + v + e_μ` has
`TsumL(δ_b Z) = L⁻³ Z`, `L = 2h + 1`: at each step `j ≤ 2h`, the straight path `[x, x + L e_μ]`
passes through `b` for exactly one point `x = y + v - j e_μ` of the block. -/
theorem TsumL_single_ofs (hn : 4 * h + 2 ≤ n) (y : Site n) (hv : InM h v) (hvμ : v μ = h)
    (Z : Mat) :
    TsumL y μ h (Form1.single (μ, ofs y v) Z) = (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hpt (j : ℕ) (hj : j ∈ Finset.range (2 * h + 1)) : ∑ x : Pts h,
      Form1.single (μ, ofs y v) Z μ (ofs y (offP h x) + j • unit n μ) = Z := by
    have hj := Finset.mem_range.1 hj
    obtain ⟨x₀, hx₀⟩ := offP_surj h (v := v - Pi.single μ (j : ℤ)) fun σ ↦ by
      by_cases hσ : σ = μ
      · subst hσ
        simp only [Pi.sub_apply, Pi.single_eq_same]
        omega
      · simpa [Pi.single_eq_of_ne hσ] using hv σ
    have hx (x : Pts h) : ofs y (offP h x) + j • unit n μ = ofs y v ↔ x = x₀ := by
      rw [← natCast_zsmul, ← ofs_add_single]
      refine ⟨fun e ↦ offP_inj h ?_, fun e ↦ by rw [e, hx₀, sub_add_cancel]⟩
      rw [hx₀, eq_sub_iff_add_eq]
      refine ofs_inj_lt y e fun σ ↦ ?_
      have h1 := offP_inM h x σ
      have h2 := hv σ
      by_cases hσ : σ = μ
      · subst hσ
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [abs_lt]
        omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
        rw [abs_lt]
        omega
    simp only [Form1.single_apply, Prod.mk.injEq, true_and, hx, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  simp only [TsumL, smul_apply, FunLike.coe_sum, Finset.sum_apply, segZ_nat, BsumL_seg_true,
    evalL_apply]
  rw [Finset.sum_comm, Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  congr 1
  have : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

/-- **`L Q^{pl}(1) δ_b Z = L⁻³ Z` at a crossing bond `b`** (Core, the remark before
`lem:unit-average-bond`): at the trivial configuration, for the bond `b` from `y + v` to
`y + v + e_μ`, `v` an offset of the block with `v_μ = h`; the two site terms do not see a bond which
joins the two blocks (`siteL_ofs_eq_zero`), and the line term is `L⁻³ Z` (`TsumL_single_ofs`). -/
theorem Qpl_oneC_single_ofs (hn : 4 * h + 2 ≤ n) (y : Site n) (hv : InM h v) (hvμ : v μ = h)
    (Z : Mat) :
    ((2 * h + 1 : ℕ) : ℂ) • Qpl (oneC (N := N)) y μ h (Form1.single (μ, ofs y v) Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 3)⁻¹ • Z := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hb {S : Set (Site n)} (hS : ¬ (ofs y v ∈ S ∧ ofs y v + unit n μ ∈ S)) (ρ : Fin 4)
      (z : Site n) (hz : z ∈ S) (hz' : z + unit n ρ ∈ S) :
      Form1.single (μ, ofs y v) Z ρ z = 0 := by
    refine Form1.single_apply_of_ne Z fun e ↦ hS ?_
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨hz, hz'⟩
  have hm : Bm y h (ofs y v) := bm_ofs hn hv
  have hp : Bp y h μ (ofs y v + unit n μ) := by
    rw [← one_zsmul (unit n μ), ← ofs_add_single]
    refine bp_ofs hn fun σ ↦ ⟨fun hσ ↦ by simpa [Pi.single_eq_of_ne hσ] using hv σ, fun hσ ↦ ?_⟩
    subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega
  have h₁ : siteL (N := N) y h (Form1.single (μ, ofs y v) Z) = 0 := by
    have h0 := siteL_ofs_eq_zero (N := N) y 0 (S := {z | Bm y h z})
      (fun v hv ↦ by rw [zero_add]; exact bm_ofs hn hv) (hb fun ⟨_, h'⟩ ↦ disj h' hp)
    rwa [ofs_zero] at h0
  have h₂ : siteL (N := N) (cPlus y μ h) h (Form1.single (μ, ofs y v) Z) = 0 :=
    siteL_ofs_eq_zero y _ (S := {z | Bp y h μ z}) (fun v hv ↦ bp_ofs hn (inP_shift hv))
      (hb fun ⟨h', _⟩ ↦ disj hm h')
  rw [Qpl_eq_smul_fderiv, (hasFDerivAt_unitLog_oneC y μ h).fderiv, smul_apply, smul_smul,
    mul_inv_cancel₀ hL, one_smul, add_apply, sub_apply, h₁, h₂, sub_zero, zero_add,
    TsumL_single_ofs hn y hv hvμ]

end RelativeAverage

namespace WilsonLoop

open AverageHolo LatticePaths

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N} {V : Config N (L * m)}
  {c : Fin 4 × Site m} {v : Fin 4 → ℤ}

/-- **`L Q̃ δ_b Z = L⁻³ Z` at a crossing bond `b` of `c`, at the trivial field**
(`RelativeAverage.Qpl_oneC_single_ofs`): the bond `b = (μ, L y + v)`, `c = (μ, y)`, `v` an offset of
the block with `v_μ = ⌊L/2⌋`. -/
theorem smul_unitQ_one_single_ofs (hr : 0 < r) (hL : Odd L) (hm : 2 ≤ m)
    (hv : AxialReference.InM (L / 2) v) (hvμ : v c.1 = (L / 2 : ℕ)) (Z : Mat) :
    (L : ℂ) • unitQ r L (1 : Config N (L * m)) (Form1.single (c.1, ofs (scaleSite L c.2) v) Z)
      c.1 c.2 = ((L : ℂ) ^ 3)⁻¹ • Z := by
  have hQ := RelativeAverage.Qpl_oneC_single_ofs (N := N)
    ((Nat.four_mul_div_two_add_two_le_mul_iff hL).2 hm) (scaleSite L c.2) hv hvμ Z
  rw [Nat.two_mul_div_two_add_one_of_odd hL, RelativeAverage.oneC_eq_one] at hQ
  rw [unitQ_apply_eq_Qpl hL (Config.avgLoopsLtAt_one (μ := c.1) (y := c.2) hr), hQ]

/-- **The linear part near the trivial field, on every form** (Core, the proof of
`lem:unit-average-bond`(i)): for `‖A‖_c < r_0/4`,
`‖L (Q̃(e^{iA}) B - Q̃(1) B)(c)‖ ≤ 4 ‖A‖_c ‖B‖ / r_0²`: the derivative at `t = 0` of the bound
`norm_unitAvgLog_moveC_one_sub_le` of `F(e^{iA}; t B)(c) - F(1; t B)(c)`.  At the central bond this
is `norm_smul_unitQc_moveC_one_sub_le`. -/
theorem norm_smul_unitQ_moveC_one_sub_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {A : Form1 N (L * m)} (hA : blockNorm L c A < unitRadius r L / 4) (B : Form1 N (L * m)) :
    ‖(L : ℂ) • unitQ r L (moveC 1 A) B c.1 c.2 - (L : ℂ) • unitQ r L 1 B c.1 c.2‖ ≤
      4 * blockNorm L c A / unitRadius r L ^ 2 * ‖B‖ := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  set A' := Form1.restrictOn (blockPair L c.1 c.2) A
  have hA' : ‖A'‖ < unitRadius r L / 4 := by rwa [← blockNorm_eq_norm_restrictOn]
  have hq : unitQ r L (moveC 1 A) B c.1 c.2 = unitQ r L (moveC 1 A') B c.1 c.2 :=
    unitQ_congr_config hL hm (fun σ w hw hw' ↦ by
      simp only [moveC, A', Form1.restrictOn_apply_of_mem A ⟨hw, hw'⟩]) B
  have h₁ := differentiableAt_unitAvgLog_moveC_one_apply_zero (G := G) (c := c) hr hL hm
    ((blockNorm_le_norm c _).trans hA'.le)
  have h₂ := differentiableAt_unitAvgLog_moveC_one_apply_zero (G := G) (c := c) hr hL hm
    (A' := 0) (by rw [blockNorm_zero]; positivity)
  rw [moveC_zero] at h₂
  have hD := (h₁.hasFDerivAt.sub h₂.hasFDerivAt).le_of_lip'
    (C := 4 * ‖A'‖ / unitRadius r L ^ 2) (by positivity) (by
      filter_upwards [Metric.ball_mem_nhds (0 : Form1 N (L * m)) h0] with B hB
      simp only [Pi.sub_apply, unitAvgLog_zero, Pi.zero_apply, sub_zero]
      exact (norm_unitAvgLog_moveC_one_sub_le (G := G) (c := c) hr hL hm hA'
        (mem_ball_zero_iff.1 hB)).trans_eq (by ring))
  rw [hq, unitQ_apply, unitQ_apply, smul_smul, smul_smul, mul_inv_cancel₀ hL0, one_smul, one_smul,
    blockNorm_eq_norm_restrictOn]
  exact ContinuousLinearMap.le_of_opNorm_le _ hD B

/-- **`Z ↦ (Q̃ δ_b Z)(c)` is injective at every crossing bond `b` of `c`** under the hypothesis of
`lem:unit-average-bond`: with the gauge `u` of the hypothesis and `W = Ad_u Z`,
`L (Q̃ δ_b Z)(c) = L (Q̃(e^{iA}) δ_b W)(c)` is within `4 ‖A‖_c ‖W‖ / r_0² ≤ ‖W‖/(8 L³)` of
`L⁻³ W`.  For the central bond this is the invertibility of `q_c` (`isUnit_unitQc`). -/
theorem IsNearTrivialWith.eq_zero_of_unitQ_single_ofs_eq_zero {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)} (h : IsNearTrivialWith L G V c (unitNearRadius r L) u A)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hv : AxialReference.InM (L / 2) v)
    (hvμ : v c.1 = (L / 2 : ℕ)) {Z : Mat}
    (hZ : unitQ r L V (Form1.single (c.1, ofs (scaleSite L c.2) v) Z) c.1 c.2 = 0) : Z = 0 := by
  have h0 := unitRadius_pos hr.pos hL.pos
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hL.pos
  rw [h.unitQ_apply_eq hL hm, RelativeAverage.AdF_single] at hZ
  set w := u (c.1, ofs (scaleSite L c.2) v).2
  have hle := norm_smul_unitQ_moveC_one_sub_le (c := c) hr hL hm
    (h.blockNorm_le.trans_lt (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos))
    (Form1.single (c.1, ofs (scaleSite L c.2) v) (Ad w Z))
  rw [hZ, smul_zero, zero_sub, norm_neg, smul_unitQ_one_single_ofs hr.pos hL hm hv hvμ, norm_smul,
    Form1.norm_single, norm_inv, norm_pow, Complex.norm_natCast] at hle
  have hA : 4 * blockNorm L c A / unitRadius r L ^ 2 ≤ ((L : ℝ) ^ 3)⁻¹ / 8 := by
    have := h.blockNorm_le
    rw [unitNearRadius, le_div_iff₀ (by positivity)] at this
    rw [div_le_div_iff₀ (by positivity) (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    linarith
  have hW : Ad w Z = 0 := by
    have h3 : 0 < ((L : ℝ) ^ 3)⁻¹ := by positivity
    have := hle.trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (Ad w Z)])
  have hZ' := congrArg (Ad w⁻¹) hW
  rwa [← Ad_mul, inv_mul_cancel, Ad_one, show Ad w⁻¹ (0 : Mat) = 0 by simp [Ad]] at hZ'

end WilsonLoop

end CoreLean
