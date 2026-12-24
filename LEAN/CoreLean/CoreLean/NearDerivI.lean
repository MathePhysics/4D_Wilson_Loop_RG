module

public import CoreLean.NearDerivII

@[expose] public section

/-! # `prop:near-derivatives`(i)

Proof of `prop:near-derivatives`(i): "the pair of `W^Z_j(B'')` on `X` is the restriction of `(e^{ia₀𝓗(B'')},
J(e^{ia₀𝓗(B'')}))`, which at the interior bonds is the moved pair `(e^{ia₀𝓗(B'')}, 𝟎_{𝓗(B'')})` and lies in
`𝔘^c_j(X; α₀, α₁)`. Hence the term at the pair of `W^Z_j(B'')` on `X` is `F(𝓗(B''))`. Both `F` and `𝓗` are holomorphic,
and `𝓗(0) = 0`, so that the formula for the derivatives of a composition gives (i)."

The term at the pair of `W^Z_j(B'')` is `F(𝓗_𝔤(B''))` near `B'' = 0` (`nearTerm_eq`), and `F` equals the term at the moved
pair, `𝐀 ↦ 𝐄(X, (e^{ia₀𝐀}, 𝟎_𝐀), z)` (`movedTerm`), wherever `‖𝐀‖_X ⩽ c₁₅min{α₀, α₁}` (`field_term_facts`), which holds
near `𝐀 = 0` because `‖𝐀‖_X ⩽ K_X‖𝐀‖_∞` (`xNormF_le_norm`: the values, the differences `a₀⁻¹(𝐀(x + a₀e_μ) − 𝐀(x))`, and
the Hölder quotients, whose weight `(d/L^j)^{−β}` is at most `L^j` for `0 ⩽ β ⩽ 1` and `d ⩾ 1`). The derivative of the order
`m` of `F ∘ 𝓗_𝔤` at `0` is then Faà di Bruno's sum over the ordered partitions (`iteratedFDeriv_comp`,
`FormalMultilinearSeries.taylorComp`), the core's sum over the partitions `N(1), …, N(r)` of the derivative of the order
`r` of `movedTerm` at `𝓗_𝔤(0) = 0` applied to the derivatives of the orders `#N(p)` of `𝓗_𝔤` at `0`.
* `xNormK`, `norm_ev_le`, `norm_gradL_le`, `xNormF_le_norm`, `norm_liftForm_le`, `xNorm_le_norm`, `near_i_core`,
  `near_derivatives_i`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology ContDiff

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- The constant `K_X` of `‖𝐀‖_X ⩽ K_X‖𝐀‖_∞`. -/
def xNormK (j : ℕ) : ℝ :=
  max (sp S.L S.k j) (max (sp S.L S.k j ^ 2 * (2 / a0 S)) (sp S.L S.k j ^ 2 * (S.L : ℝ) ^ j * (4 / a0 S)))

omit [NeZero N] in
theorem norm_ev_le (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖A μ x‖ ≤ ‖A‖ :=
  (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)

omit [NeZero N] in
theorem norm_gradL_le (q : Fin 4 × Fin 4) (x : Site (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    ‖gradL S q x A‖ ≤ 2 / a0 S * ‖A‖ := by
  have ha := a0_pos S
  simp only [gradL, evL, smul_apply, sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := norm_sub_le (A q.2 (x + unit (SequenceAverages.N0 S) q.1)) (A q.2 x)
  have h1 := norm_ev_le S A q.2 (x + unit (SequenceAverages.N0 S) q.1)
  have h2 := norm_ev_le S A q.2 x
  calc (a0 S)⁻¹ * ‖A q.2 (x + unit (SequenceAverages.N0 S) q.1) - A q.2 x‖ ≤ (a0 S)⁻¹ * (‖A‖ + ‖A‖) :=
        mul_le_mul_of_nonneg_left (h.trans (add_le_add h1 h2)) (inv_nonneg.2 ha.le)
    _ = 2 / a0 S * ‖A‖ := by ring

omit [NeZero N] in
/-- **`‖𝐀‖_X ⩽ K_X‖𝐀‖_∞`** for `0 ⩽ β ⩽ 1`. -/
theorem xNormF_le_norm (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (A : Form1 N (SequenceAverages.N0 S)) : xNormF S X j β A ≤ xNormK S j * ‖A‖ := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hK0 : 0 ≤ xNormK S j := le_max_of_le_left hsp.le
  refine (xNormF_isSupOf S X j β).2 _ _ (mul_nonneg hK0 (norm_nonneg _)) fun k => ?_
  rcases k with q | q | t
  · simp only [xNormL, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hsp.le]
    calc sp S.L S.k j * ‖evL S q.1.1 q.1.2 A‖ ≤ sp S.L S.k j * ‖A‖ :=
          mul_le_mul_of_nonneg_left (norm_ev_le S A _ _) hsp.le
      _ ≤ xNormK S j * ‖A‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hsp2 : 0 ≤ sp S.L S.k j ^ 2 := sq_nonneg _
    simp only [xNormL, Sum.elim_inr, Sum.elim_inl, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hsp2]
    calc sp S.L S.k j ^ 2 * ‖gradL S (q.1.1, q.1.2.1) q.1.2.2 A‖ ≤ sp S.L S.k j ^ 2 * (2 / a0 S * ‖A‖) :=
          mul_le_mul_of_nonneg_left (norm_gradL_le S _ _ A) hsp2
      _ = sp S.L S.k j ^ 2 * (2 / a0 S) * ‖A‖ := by ring
      _ ≤ xNormK S j * ‖A‖ :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)
  · obtain ⟨⟨i, x, x', γ'⟩, -, hne, -, -⟩ := t
    have hd0 : (1 : ℝ) ≤ Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hne
    have hw0 : 0 ≤ holderWeight S j β x x' := by unfold holderWeight; positivity
    -- the weight `(d/L^j)^{−β}` is at most `L^j`
    have hw : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) ≤ (S.L : ℝ) ^ j := by
      have hy0 : 0 < (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j := by positivity
      rw [Real.rpow_neg hy0.le, ← Real.inv_rpow hy0.le, inv_div]
      set y := (S.L : ℝ) ^ j / (Blocks.d1 x x' : ℝ) with hy
      have hyL : y ≤ (S.L : ℝ) ^ j := div_le_self (by positivity) hd0
      have hy0' : 0 ≤ y := by positivity
      rcases le_or_gt 1 y with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hβ1).trans (by rw [Real.rpow_one]; exact hyL)
      · exact (Real.rpow_le_one hy0' h1.le hβ0).trans hL1
    simp only [xNormL, Sum.elim_inr, smul_apply, sub_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hw0]
    have hg : ‖gradL S i x' A - gradL S i x A‖ ≤ 4 / a0 S * ‖A‖ := by
      have := norm_sub_le (gradL S i x' A) (gradL S i x A)
      have h1 := norm_gradL_le S i x' A
      have h2 := norm_gradL_le S i x A
      have e : 4 / a0 S * ‖A‖ = 2 / a0 S * ‖A‖ + 2 / a0 S * ‖A‖ := by ring
      linarith only [this, h1, h2, e]
    unfold holderWeight
    have hsp2 : 0 ≤ sp S.L S.k j ^ 2 := sq_nonneg _
    calc sp S.L S.k j ^ 2 * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β) * ‖gradL S i x' A - gradL S i x A‖
        ≤ sp S.L S.k j ^ 2 * (S.L : ℝ) ^ j * (4 / a0 S * ‖A‖) := by
          gcongr
      _ = sp S.L S.k j ^ 2 * (S.L : ℝ) ^ j * (4 / a0 S) * ‖A‖ := by ring
      _ ≤ xNormK S j * ‖A‖ :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _)

omit [NeZero N] in
theorem norm_liftForm_le (hG : G.LieInput) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    ‖liftFormL hG A‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
    (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)

omit [NeZero N] in
theorem xNorm_le_norm (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    xNorm hG X j β A ≤ xNormK S j * ‖A‖ :=
  (xNormF_le_norm S X j hβ0 hβ1 _).trans (mul_le_mul_of_nonneg_left (norm_liftForm_le S hG A)
    (le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le))

variable {S}

/-- **(i) at the level of `F`**: if `F = movedTerm` and `F` is holomorphic where `‖·‖_X ⩽ ρ`, the derivatives of the term
at the pair of `W^Z_j(B'')` at `B'' = 0` are Faà di Bruno's sums of the derivatives of `movedTerm` at `0` and of `𝓗_𝔤` at
`0`. -/
theorem near_i_core {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) (E : TermFamily (N := N) S) (X : Set (Tor (ellT S.L S.mT)))
    (z : Tor (ellT S.L S.mT)) {β ρ : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hρ : 0 < ρ)
    (hF : ∀ A, xNorm hG X j β A ≤ ρ → AnalyticAt ℂ (fieldTerm hG E X z) A ∧
      fieldTerm hG E X z A = movedTerm hG E X z A) (m : ℕ) :
    iteratedFDeriv ℂ m (nearTerm c E X z) 0 =
      (ftaylorSeries ℂ (movedTerm hG E X z) 0).taylorComp (ftaylorSeries ℂ (zoneHK c) 0) m := by
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos
    unfold cubeEps; positivity
  have hK0 : 0 ≤ xNormK S j := le_max_of_le_left (Lattices.sp_pos (k := S.k) S.Lpos j).le
  -- `F = movedTerm` near `𝐀 = 0`
  have hnb : {A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG | xNorm hG X j β A ≤ ρ} ∈
      𝓝 (0 : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) := by
    have hδ : 0 < ρ / (xNormK S j + 1) := div_pos hρ (by linarith only [hK0])
    filter_upwards [ball_mem_nhds _ hδ] with A hA
    rw [mem_ball_zero_iff] at hA
    have h1 := xNorm_le_norm S hG X j hβ0 hβ1 A
    have h2 : xNormK S j * ‖A‖ ≤ (xNormK S j + 1) * (ρ / (xNormK S j + 1)) :=
      mul_le_mul (by linarith only) hA.le (norm_nonneg _) (by linarith only [hK0])
    have h3 : (xNormK S j + 1) * (ρ / (xNormK S j + 1)) = ρ := by field_simp
    show xNorm hG X j β A ≤ ρ
    linarith only [h1, h2, h3]
  have hFM : fieldTerm hG E X z =ᶠ[𝓝 0] movedTerm hG E X z := Filter.mem_of_superset hnb fun A hA => (hF A hA).2
  -- the term at the pair of `W^Z_j(B'')` is `movedTerm ∘ 𝓗_𝔤` near `B'' = 0`
  have h0 : ‖(0 : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG)‖ < Q.P.C_d * cubeEps S Q := by
    rw [norm_zero]; exact hr
  have hHa := zoneHK_analyticAt c h0
  have ht : Tendsto (zoneHK c) (𝓝 0) (𝓝 0) := by
    have := hHa.continuousAt.tendsto
    rwa [zoneHK_zero c] at this
  have hev1 : nearTerm c E X z =ᶠ[𝓝 0] fieldTerm hG E X z ∘ zoneHK c := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h0)] with B' hB'
    exact nearTerm_eq c E X z (mem_ball_zero_iff.1 hB')
  have hev : nearTerm c E X z =ᶠ[𝓝 0] movedTerm hG E X z ∘ zoneHK c := hev1.trans (hFM.comp_tendsto ht)
  rw [((hev.iteratedFDeriv ℂ m).eq_of_nhds)]
  have hx0 : xNorm hG X j β 0 ≤ ρ := by
    have := xNorm_le_norm S hG X j hβ0 hβ1 0
    rw [norm_zero, mul_zero] at this
    linarith only [this, hρ]
  have hM : ContDiffAt ℂ m (movedTerm hG E X z) (zoneHK c 0) := by
    rw [zoneHK_zero c]
    exact (hF 0 hx0).1.contDiffAt.congr_of_eventuallyEq hFM.symm
  rw [iteratedFDeriv_comp hM hHa.contDiffAt (le_refl (m : WithTop ℕ∞)), zoneHK_zero c]

open Classical in
/-- **`prop:near-derivatives`(i)** (see the module documentation): `E^{(m)}`, the derivative of the order `m` of `𝐄̃_X` at
`B'' = 0`, is the sum over the ordered partitions `c` of `{1, …, m}` of the derivative of the order `#c` of
`𝐀 ↦ 𝐄(X, (e^{ia₀𝐀}, 𝟎_𝐀), z)` at `𝐀 = 0` applied to the derivatives of the orders of the parts of `𝓗_𝔤` at `0`. -/
theorem near_derivatives_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ : ℝ, 0 < a₆ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {Z X : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj : j ≤ S.k), IsLocDomain S j X →
    ∀ (c : ZoneChart S Q Z j hj) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X, ∀ m : ℕ,
      iteratedFDeriv ℂ m (nearTerm c T.E X z) 0 =
        (ftaylorSeries ℂ (movedTerm hG T.E X z) 0).taylorComp (ftaylorSeries ℂ (zoneHK c) 0) m := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, ha₆, fun S Q hSL hSame hϱ hM Z X j hj hXl c α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz m => ?_⟩
  refine near_i_core c T.E X z Q.βd_pos.le Q.βd_lt_one.le (mul_pos hc₁₅ (lt_min hα₀ hα₁)) (fun A hA => ?_) m
  obtain ⟨-, h2, -, h4⟩ := hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a T X hXl z hz A
    (fieldBounds_of_xNormF S hA)
  exact ⟨h2, h4⟩

end RetainedSmallField
end CoreLean

end
