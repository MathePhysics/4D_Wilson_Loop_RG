module

public import CoreLean.BlockExtensionCut
public import CoreLean.WalkScalarDirichletFrame
public import CoreLean.RetainedAdmissiblePairTransports
public import CoreLean.WalkUnitsL2W
public import CoreLean.WalkFBound

@[expose] public section

/-! # The frame of a cube of a walk of `G'`

BALABAN_CORE.tex, l. 9820 (`lem:scalar-walk-expansion`): an admissible pair for `𝔔_w` is small on every cube `□̃_l^9`
of the walk, and the factor of `□_l` is formed from the configuration on `□̃_l^5`. The bounds of the factors are
proved (`thm:walks`) at configurations small on every cube of `𝒟`; this file supplies, for one cube, such a
configuration which agrees with the given one on `□̃⁵`.

* `cut_extension2`: `cut_extension` (`lem:block-extension`) with the smallness on `□̃^{K+2}` in place of `□̃^{K+9}`
  (the proof uses the sites within `(K + 1)s + s/2 + 3a₀ ≤ (K + 3)s` of the centre only, `s = M_wa_j ≥ 4a₀`);
* `frame_cfg`: with `K = 5`, `V = (e^{ia₀B})^{v⁻¹}` agrees with `𝐔` on `□̃⁵`, is small on every cube `□̃'^5` with the
  numbers `(0, 27L⁴(α + α₁))` (`A = 0`, `U₀ = 1^{v⁻¹}`; the cubes meeting `□̃⁶` have scales at most `j + 2`,
  `sc_le_of_near`, `sc_ge_of_near`), and moves no matrix by more than `e^{18(α + α₁)/a_j}` at a bond;
* `frame_of_smallCfg`: the same from the smallness of `𝔔_w` on `□̃⁹` (`smallCfg`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {j : ℕ} {c : Tor (ellT S.L S.mT)} {K : ℕ}

/-- **The extension by the cut-off** from `□̃^{K+2}` (`cut_extension` with the margin `2` in place of `9`): from
`𝐔 = e^{ia₀A''}U₀` small on `□̃^{K+2}` (`SmallWith` at the scale `j`, `α + α₁ ≤ 1/32`), `v` with values in `G` and
`𝐁 = Ψ(χÃ, χA)` with values in `𝔤^c`, vanishing outside `□̃^{K+1}`, with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K`,
`a_j‖𝐁‖ ≤ 9(α + α₁)` and `a_j²‖∇_{id}𝐁‖ ≤ 27(α + α₁)` at every bond. -/
theorem cut_extension2 (G : GaugeGroup N) (hG : G.LieInput) (hM4 : 4 ≤ S.L ^ S.mM)
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 32)
    (hSW : RetainedUnit.SmallWith G S j (tcube S j c (K + 2)) U0 A'' α α₁) :
    ∃ (v : Site (SequenceAverages.N0 S) → GLN) (B : Form1 N (SequenceAverages.N0 S)),
      (∀ x, v x ∈ G.carrier) ∧ (∀ μ x, B μ x ∈ G.lieC) ∧
      (∀ μ x, x ∉ tcube S j c (K + 1) → B μ x = 0) ∧
      (∀ μ x, x ∈ tcube S j c K → x + unit _ μ ∈ tcube S j c K →
        AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B μ x = (AverageHolo.moveC U0 A'').gauge v μ x) ∧
      (∀ μ x, (S.L : ℝ) ^ j * ‖B μ x‖ ≤ 9 * (α + α₁)) ∧
      ∀ μ ν x, ((S.L : ℝ) ^ j) ^ 2 * ‖B μ (x + unit _ ν) - B μ x‖ ≤ 27 * (α + α₁) := by
  obtain ⟨A, v, hv, hA, hA'', hgauge, hval, hdiff⟩ := hSW
  have hs := sM_pos (S := S) j
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ hL1
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by linarith
  have hM4' : (4 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM4
  have hsa : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ j * a0 S := by
    simp only [sM, sp, a0]; ring
  have hLa : 0 < (S.L : ℝ) ^ j * a0 S := by positivity
  have h4a : 4 * a0 S ≤ sM S j := by
    rw [hsa]
    have h1 : 4 * ((S.L : ℝ) ^ j * a0 S) ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * a0 S) :=
      mul_le_mul_of_nonneg_right hM4' hLa.le
    have h2 : a0 S ≤ (S.L : ℝ) ^ j * a0 S := le_mul_of_one_le_left ha.le hLj
    nlinarith
  have hLstep : (S.L : ℝ) ^ j * (4 * a0 S / sM S j) ≤ 1 := by
    rw [hsa, mul_div_assoc', div_le_one (by positivity)]
    have h1 : 4 * ((S.L : ℝ) ^ j * a0 S) ≤ ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * a0 S) :=
      mul_le_mul_of_nonneg_right hM4' hLa.le
    linarith
  -- the distances to the centre
  have hstep : ∀ x ν, dist (S.ef (x + unit _ ν)) c ≤ dist (S.ef x) c + a0 S := fun x ν =>
    (dist_triangle _ (S.ef x) _).trans (by linarith [dist_ef_add_unit x ν])
  have hstep' : ∀ x ν, dist (S.ef x) c ≤ dist (S.ef (x + unit _ ν)) c + a0 S := fun x ν =>
    (dist_triangle _ (S.ef (x + unit _ ν)) _).trans (by rw [dist_comm]; linarith [dist_ef_add_unit x ν])
  have hQ : ∀ x, dist (S.ef x) c ≤ ((K : ℝ) + 1) * sM S j + sM S j / 2 + 3 * a0 S → x ∈ tcube S j c (K + 2) := by
    intro x hx
    show dist (S.ef x) c ≤ (((K + 2 : ℕ) : ℝ) + 1) * sM S j
    push_cast; nlinarith
  have hnear : ∀ x μ ν, (dist (S.ef x) c < ((K : ℝ) + 1) * sM S j + sM S j / 2 ∨
      dist (S.ef (x + unit _ ν)) c < ((K : ℝ) + 1) * sM S j + sM S j / 2) →
      x ∈ tcube S j c (K + 2) ∧ x + unit _ μ ∈ tcube S j c (K + 2) ∧ x + unit _ ν ∈ tcube S j c (K + 2) ∧
        x + unit _ ν + unit _ μ ∈ tcube S j c (K + 2) := by
    intro x μ ν h
    have h1 := hstep x μ
    have h2 := hstep x ν
    have h3 := hstep (x + unit _ ν) μ
    have h4 := hstep' x ν
    rcases h with h | h
    · exact ⟨hQ _ (by linarith), hQ _ (by linarith), hQ _ (by linarith), hQ _ (by linarith)⟩
    · exact ⟨hQ _ (by linarith), hQ _ (by linarith), hQ _ (by linarith), hQ _ (by linarith)⟩
  have iso : ∀ x (Z : Mat), ‖Ad (v x) Z‖ = ‖Z‖ := fun x Z =>
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hv x)) Z
  -- the two cut exponents
  obtain ⟨X, hX⟩ : ∃ X : Fin 4 → Site (SequenceAverages.N0 S) → Mat,
      X = fun μ x => ((cutχ S j c K x : ℝ) : ℂ) • Ad (v x) (A'' μ x) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Fin 4 → Site (SequenceAverages.N0 S) → Mat,
      Y = fun μ x => ((cutχ S j c K x : ℝ) : ℂ) • A μ x := ⟨_, rfl⟩
  have hX0 : ∀ μ x, cutχ S j c K x = 0 → X μ x = 0 := fun μ x h => by
    rw [hX]; simp only [h, Complex.ofReal_zero, zero_smul]
  have hY0 : ∀ μ x, cutχ S j c K x = 0 → Y μ x = 0 := fun μ x h => by
    rw [hY]; simp only [h, Complex.ofReal_zero, zero_smul]
  have hXY : ∀ μ x, (S.L : ℝ) ^ j * ‖X μ x‖ ≤ α₁ ∧ (S.L : ℝ) ^ j * ‖Y μ x‖ ≤ α := by
    intro μ x
    by_cases h : cutχ S j c K x = 0
    · rw [hX0 μ x h, hY0 μ x h, norm_zero, mul_zero]
      exact ⟨hα₁, hα⟩
    · obtain ⟨hx, hxμ, -, -⟩ := hnear x μ μ (Or.inl (cutχ_supp h))
      obtain ⟨h1, h2⟩ := hval μ x hx hxμ
      have hc1 := cutχ_le_one (S := S) (j := j) (c := c) (K := K) x
      have hc0 := cutχ_nonneg (S := S) (j := j) (c := c) (K := K) x
      rw [hX, hY]
      dsimp only
      rw [CubeSmallField.norm_real_smul _ hc0 (Ad (v x) (A'' μ x)), CubeSmallField.norm_real_smul _ hc0 (A μ x),
        iso]
      constructor
      · calc (S.L : ℝ) ^ j * (cutχ S j c K x * ‖A'' μ x‖) ≤ (S.L : ℝ) ^ j * ‖A'' μ x‖ :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc1) hLj0
          _ ≤ α₁ := h2
      · calc (S.L : ℝ) ^ j * (cutχ S j c K x * ‖A μ x‖) ≤ (S.L : ℝ) ^ j * ‖A μ x‖ :=
              mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hc1) hLj0
          _ ≤ α := h1
  have hsmall : ∀ μ x, ‖X μ x‖ ≤ 1 / 32 ∧ ‖Y μ x‖ ≤ 1 / 32 := by
    intro μ x
    obtain ⟨h1, h2⟩ := hXY μ x
    exact ⟨(le_mul_of_one_le_left (norm_nonneg _) hLj).trans (h1.trans (by linarith)),
      (le_mul_of_one_le_left (norm_nonneg _) hLj).trans (h2.trans (by linarith))⟩
  have hB0 : ∀ μ x, cutχ S j c K x = 0 → psi (X μ x) (Y μ x) = 0 := fun μ x h => by
    rw [hX0 μ x h, hY0 μ x h]; exact psi_zero_left (by simp)
  refine ⟨v, fun μ x => psi (X μ x) (Y μ x), hv, ?_, ?_, ?_, ?_, ?_⟩
  · -- the values in `𝔤^c`
    intro μ x
    have hXm : X μ x ∈ G.lieC := by
      rw [hX]; exact (G.lieCSubmodule hG).smul_mem _ (CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hv x) (hA'' μ x))
    have hYm : Y μ x ∈ G.lieC := by
      rw [hY]; exact (G.lieCSubmodule hG).smul_mem _ (CoreLean.GaugeGroup.lie_subset_lieC (hA μ x))
    exact psi_mem hG hXm hYm (by linarith [(hsmall μ x).1, (hsmall μ x).2])
  · -- the vanishing outside `□̃^{K+1}`
    intro μ x hx
    refine hB0 μ x (by_contra fun h => hx ?_)
    have := cutχ_supp h
    show dist (S.ef x) c ≤ (((K + 1 : ℕ) : ℝ) + 1) * sM S j
    push_cast; linarith
  · -- the agreement on the bonds of `□̃^K`
    intro μ x hx hxμ
    have hx' : dist (S.ef x) c ≤ ((K : ℝ) + 1) * sM S j := hx
    have hxμ' : dist (S.ef (x + unit _ μ)) c ≤ ((K : ℝ) + 1) * sM S j := hxμ
    have hχ : cutχ S j c K x = 1 := cutχ_eq_one hx'
    have hxQ : x ∈ tcube S j c (K + 2) := hQ x (by linarith)
    have hxμQ : x + unit _ μ ∈ tcube S j c (K + 2) := hQ _ (by linarith)
    have hE : v x * U0 μ x * (v (x + unit _ μ))⁻¹ = expU (Complex.I • A μ x) := hgauge μ x hxQ hxμQ
    obtain ⟨h1, h2⟩ := hval μ x hxQ hxμQ
    have hB : psi (X μ x) (Y μ x) = psi (Ad (v x) (A'' μ x)) (A μ x) := by
      rw [hX, hY]; simp only [hχ, Complex.ofReal_one, one_smul]
    show expU (Complex.I • psi (X μ x) (Y μ x)) * (1 : Config N (SequenceAverages.N0 S)) μ x =
      v x * (expU (Complex.I • A'' μ x) * U0 μ x) * (v (x + unit _ μ))⁻¹
    rw [show ((1 : Config N (SequenceAverages.N0 S)) μ x) = 1 from rfl, mul_one, hB]
    have e1 : v x * (expU (Complex.I • A'' μ x) * U0 μ x) * (v (x + unit _ μ))⁻¹ =
        (v x * expU (Complex.I • A'' μ x) * (v x)⁻¹) * (v x * U0 μ x * (v (x + unit _ μ))⁻¹) := by group
    rw [e1, hE, expU_conj, Ad_smul]
    have hn1 : ‖Ad (v x) (A'' μ x)‖ ≤ 1 / 32 := by
      rw [iso]; exact (le_mul_of_one_le_left (norm_nonneg _) hLj).trans (h2.trans (by linarith))
    have hn2 : ‖A μ x‖ ≤ 1 / 32 := (le_mul_of_one_le_left (norm_nonneg _) hLj).trans (h1.trans (by linarith))
    apply Units.ext
    simp only [expU_val, Units.val_mul]
    exact exp_I_psi (by linarith [Real.log_two_gt_d9])
  · -- the bound of the values
    intro μ x
    have h := CubeSmallField.norm_psi_le9 (hsmall μ x).1 (hsmall μ x).2
    obtain ⟨h1, h2⟩ := hXY μ x
    calc (S.L : ℝ) ^ j * ‖psi (X μ x) (Y μ x)‖ ≤ (S.L : ℝ) ^ j * (9 * ‖X μ x‖ + ‖Y μ x‖) :=
          mul_le_mul_of_nonneg_left h hLj0
      _ = 9 * ((S.L : ℝ) ^ j * ‖X μ x‖) + (S.L : ℝ) ^ j * ‖Y μ x‖ := by ring
      _ ≤ 9 * (α + α₁) := by linarith
  · -- the bound of the differences
    intro μ ν x
    show ((S.L : ℝ) ^ j) ^ 2 * ‖psi (X μ (x + unit _ ν)) (Y μ (x + unit _ ν)) - psi (X μ x) (Y μ x)‖ ≤ _
    by_cases h0 : cutχ S j c K x = 0 ∧ cutχ S j c K (x + unit _ ν) = 0
    · rw [hB0 _ _ h0.2, hB0 _ _ h0.1, sub_self, norm_zero, mul_zero]
      positivity
    have hP : dist (S.ef x) c < ((K : ℝ) + 1) * sM S j + sM S j / 2 ∨
        dist (S.ef (x + unit _ ν)) c < ((K : ℝ) + 1) * sM S j + sM S j / 2 := by
      by_cases h1 : cutχ S j c K x = 0
      · exact Or.inr (cutχ_supp fun h2 => h0 ⟨h1, h2⟩)
      · exact Or.inl (cutχ_supp h1)
    obtain ⟨hx, hxμ, hxν, hxνμ⟩ := hnear x μ ν hP
    obtain ⟨hdA, hdA''⟩ := hdiff ν ν μ x hx hxν hxμ hxν hxνμ
    obtain ⟨hvA0, hvA''0⟩ := hval μ x hx hxμ
    obtain ⟨-, hvA''1⟩ := hval μ (x + unit _ ν) hxν hxνμ
    have hEν : v x * U0 ν x * (v (x + unit _ ν))⁻¹ = expU (Complex.I • A ν x) := hgauge ν x hx hxν
    have htd := CubeSmallField.transported_difference (v x) (v (x + unit _ ν)) (U0 ν x) _ hEν
      (A'' μ (x + unit _ ν)) (A'' μ x)
    have hq1 := mul_nonneg hLj0 (norm_nonneg (A ν x))
    have hq2 := mul_nonneg (pow_nonneg hLj0 2) (norm_nonneg (A μ (x + unit _ ν) - A μ x))
    have hq3 := mul_nonneg hLj0 (norm_nonneg (A'' ν x))
    have hAνL : (S.L : ℝ) ^ j * ‖A ν x‖ ≤ α := by linarith
    have hgA : ((S.L : ℝ) ^ j) ^ 2 * ‖A μ (x + unit _ ν) - A μ x‖ ≤ α := by linarith
    have hgA'' : ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 ν x) (A'' μ (x + unit _ ν)) - A'' μ x‖ ≤ α₁ := by linarith
    have hAν : ‖A ν x‖ ≤ 1 / 32 := (le_mul_of_one_le_left (norm_nonneg _) hLj).trans (hAνL.trans (by linarith))
    have hcomm := norm_Ad_exp_sub_le hAν (Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν)))
    rw [iso] at hcomm
    have hÃ : ‖Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν)) - Ad (v x) (A'' μ x)‖ ≤
        ‖Ad (U0 ν x) (A'' μ (x + unit _ ν)) - A'' μ x‖ + 6 * ‖A ν x‖ * ‖A'' μ (x + unit _ ν)‖ := by
      have e : Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν)) - Ad (v x) (A'' μ x) =
          Ad (v x) (Ad (U0 ν x) (A'' μ (x + unit _ ν)) - A'' μ x) -
            (Ad (expU (Complex.I • A ν x)) (Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν))) -
              Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν))) := by
        rw [htd]; abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      rw [iso]
      linarith
    have hχd : (S.L : ℝ) ^ j * |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| ≤ 1 :=
      (mul_le_mul_of_nonneg_left (cutχ_step x ν) hLj0).trans hLstep
    have hc1 := cutχ_le_one (S := S) (j := j) (c := c) (K := K) (x + unit _ ν)
    have hc0 := cutχ_nonneg (S := S) (j := j) (c := c) (K := K) (x + unit _ ν)
    -- the differences of `χÃ` and `χA`
    have hXd : ‖X μ (x + unit _ ν) - X μ x‖ ≤ ‖Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν)) - Ad (v x) (A'' μ x)‖ +
        |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| * ‖A'' μ x‖ := by
      rw [hX]
      have := cut_diff_le (r₀ := cutχ S j c K x) hc0 hc1 (Ad (v x) (A'' μ x))
        (Ad (v (x + unit _ ν)) (A'' μ (x + unit _ ν)))
      rwa [iso] at this
    have hYd : ‖Y μ (x + unit _ ν) - Y μ x‖ ≤ ‖A μ (x + unit _ ν) - A μ x‖ +
        |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| * ‖A μ x‖ := by
      rw [hY]
      exact cut_diff_le (r₀ := cutχ S j c K x) hc0 hc1 (A μ x) (A μ (x + unit _ ν))
    have hp1 : ((S.L : ℝ) ^ j * ‖A ν x‖) * ((S.L : ℝ) ^ j * ‖A'' μ (x + unit _ ν)‖) ≤ α * α₁ :=
      mul_le_mul hAνL hvA''1 (mul_nonneg hLj0 (norm_nonneg _)) hα
    have hp2 : ((S.L : ℝ) ^ j * |cutχ S j c K (x + unit _ ν) - cutχ S j c K x|) * ((S.L : ℝ) ^ j * ‖A'' μ x‖) ≤
        1 * α₁ := mul_le_mul hχd hvA''0 (mul_nonneg hLj0 (norm_nonneg _)) zero_le_one
    have hp3 : ((S.L : ℝ) ^ j * |cutχ S j c K (x + unit _ ν) - cutχ S j c K x|) * ((S.L : ℝ) ^ j * ‖A μ x‖) ≤
        1 * α := mul_le_mul hχd hvA0 (mul_nonneg hLj0 (norm_nonneg _)) zero_le_one
    have hXL : ((S.L : ℝ) ^ j) ^ 2 * ‖X μ (x + unit _ ν) - X μ x‖ ≤ α₁ + 6 * (α * α₁) + α₁ := by
      have hbd := hXd.trans (add_le_add hÃ le_rfl)
      have e : ((S.L : ℝ) ^ j) ^ 2 * (‖Ad (U0 ν x) (A'' μ (x + unit _ ν)) - A'' μ x‖ +
          6 * ‖A ν x‖ * ‖A'' μ (x + unit _ ν)‖ + |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| * ‖A'' μ x‖) =
          ((S.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 ν x) (A'' μ (x + unit _ ν)) - A'' μ x‖ +
            6 * (((S.L : ℝ) ^ j * ‖A ν x‖) * ((S.L : ℝ) ^ j * ‖A'' μ (x + unit _ ν)‖)) +
            ((S.L : ℝ) ^ j * |cutχ S j c K (x + unit _ ν) - cutχ S j c K x|) * ((S.L : ℝ) ^ j * ‖A'' μ x‖) := by
        ring
      have h := mul_le_mul_of_nonneg_left hbd (pow_nonneg hLj0 2)
      rw [e] at h
      linarith
    have hYL : ((S.L : ℝ) ^ j) ^ 2 * ‖Y μ (x + unit _ ν) - Y μ x‖ ≤ α + α := by
      have e : ((S.L : ℝ) ^ j) ^ 2 * (‖A μ (x + unit _ ν) - A μ x‖ +
          |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| * ‖A μ x‖) =
          ((S.L : ℝ) ^ j) ^ 2 * ‖A μ (x + unit _ ν) - A μ x‖ +
            ((S.L : ℝ) ^ j * |cutχ S j c K (x + unit _ ν) - cutχ S j c K x|) * ((S.L : ℝ) ^ j * ‖A μ x‖) := by
        ring
      have h := mul_le_mul_of_nonneg_left hYd (pow_nonneg hLj0 2)
      rw [e] at h
      linarith
    have hL9 := CubeSmallField.psi_lip9 (hsmall μ x).1 (hsmall μ x).2 (hsmall μ (x + unit _ ν)).1
      (hsmall μ (x + unit _ ν)).2
    have h6 : α * α₁ ≤ 1 / 32 * α₁ := mul_le_mul_of_nonneg_right (by linarith) hα₁
    have h := mul_le_mul_of_nonneg_left hL9 (pow_nonneg hLj0 2)
    have e : ((S.L : ℝ) ^ j) ^ 2 * (9 * (‖X μ (x + unit _ ν) - X μ x‖ + ‖Y μ (x + unit _ ν) - Y μ x‖)) =
        9 * (((S.L : ℝ) ^ j) ^ 2 * ‖X μ (x + unit _ ν) - X μ x‖ +
          ((S.L : ℝ) ^ j) ^ 2 * ‖Y μ (x + unit _ ν) - Y μ x‖) := by ring
    rw [e] at h
    linarith

/-- **A configuration small on `□̃⁷` agrees on `□̃⁵` with one small on every cube** (the frame of a cube of a walk):
from `𝐔 = e^{ia₀A''}U₀` small on `□̃⁷` (`SmallWith` at the scale `j` of `□`, `α + α₁ ≤ 1/32`) there are a gauge
transformation `v` with values in `G` and a form `B` (`cut_extension2` with `K = 5`) such that `V = (e^{ia₀B})^{v⁻¹}`
agrees with `𝐔` on the bonds of `□̃⁵`, is small on every cube `□̃'^5` of a cube of `𝒟` with the numbers
`(0, 27L⁴(α + α₁))` (the scales of the cubes meeting `□̃⁶` are at most `j + 2`), and moves no matrix by more than the
factor `e^{18(α + α₁)/a_j}` at any bond (`a_j = L^j` in the lattice units). -/
theorem frame_cfg (G : GaugeGroup N) (hG : G.LieInput) (hM4 : 4 ≤ S.L ^ S.mM) {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} (q : (WalkBridge.toScales S hM hR).Idx)
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 32)
    (hSW : RetainedUnit.SmallWith G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 7) U0 A'' α α₁) :
    ∃ V : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        V μ x = AverageHolo.moveC U0 A'' μ x) ∧
      (∀ r : (WalkBridge.toScales S hM hR).Idx, (WalkBridge.toDomains S hM hR).InD q →
        (WalkBridge.toDomains S hM hR).InD r →
        SmallOn G S r.1 (tcube S r.1 (cubeC hM hR (q := r)) 5) V 0 (27 * (S.L : ℝ) ^ 4 * (α + α₁))) ∧
      (∃ (U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)),
        LatticeKappa.IsGField G U₀ ∧ (∀ μ x, A μ x ∈ G.lieC) ∧
        (∀ μ x, V μ x = expU (Complex.I • A μ x) * U₀ μ x) ∧
        (∀ μ x, (S.L : ℝ) ^ (q.1 : ℕ) * ‖A μ x‖ ≤ 9 * (α + α₁)) ∧
        (∀ μ ν x, ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ 27 * (α + α₁)) ∧
        ∀ μ x, x ∉ tcube S q.1 (cubeC hM hR (q := q)) 6 → A μ x = 0) ∧
      ∀ (b : Bond (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (V.val b) Z‖ ≤ Real.exp (18 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ)) * ‖Z‖ := by
  obtain ⟨v, B, hv, hB, hB0, hagree, hval, hdiff⟩ :=
    cut_extension2 (K := 5) G hG hM4 hα hα₁ hsum hSW
  set c := cubeC hM hR (q := q)
  set j : ℕ := (q.1 : ℕ)
  let w : Site (SequenceAverages.N0 S) → GLN := fun x => (v x)⁻¹
  have hw : ∀ x, w x ∈ G.carrier := fun x => G.carrier.inv_mem (hv x)
  have iso : ∀ x (Z : Mat), ‖Ad (w x) Z‖ = ‖Z‖ := fun x Z =>
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hw x)) Z
  let V : Config N (SequenceAverages.N0 S) := (AverageHolo.moveC (1 : Config N (SequenceAverages.N0 S)) B).gauge w
  have hV : ∀ μ x, V μ x = expU (Complex.I • Ad (w x) (B μ x)) * (w x * (w (x + unit _ μ))⁻¹) := by
    intro μ x
    show w x * (expU (Complex.I • B μ x) * 1) * (w (x + unit _ μ))⁻¹ = _
    rw [mul_one, ← Ad_smul, ← expU_conj]
    group
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLj0 : (0 : ℝ) ≤ (S.L : ℝ) ^ j := by positivity
  refine ⟨V, ?_, ?_, ?_, ?_⟩
  · -- the agreement on `□̃⁵`
    intro μ x hx hxμ
    have h := hagree μ x hx hxμ
    show w x * AverageHolo.moveC 1 B μ x * (w (x + unit _ μ))⁻¹ = _
    rw [h]
    show (v x)⁻¹ * (v x * AverageHolo.moveC U0 A'' μ x * (v (x + unit _ μ))⁻¹) * ((v (x + unit _ μ))⁻¹)⁻¹ = _
    group
  · -- small on every cube
    intro r hq hr
    -- the scales of the cubes meeting the support
    have hscale : ∀ x, dist (S.ef x) c ≤ 7 * sM S j + a0 S →
        x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 → (r.1 : ℕ) ≤ j + 2 := by
      intro x hxq hxr
      have hs := sM_pos (S := S) j
      have ha4 : 4 * a0 S ≤ sM S j := by
        have hsa : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ j * a0 S := by simp only [sM, sp, a0]; ring
        have hM4' : (4 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM4
        have hLj : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ hL1
        have ha := a0_pos S
        rw [hsa]; nlinarith [mul_le_mul_of_nonneg_right hM4' (mul_nonneg hLj0 ha.le)]
      have h1 : S.toDomSeq.sc x ≤ j + 1 := WalkLocal.sc_le_of_near hM hR hq (by linarith)
      have hxr' : dist (S.ef x) (cubeC hM hR (q := r)) ≤ 10 * sM S r.1 := by
        have h := hxr
        have hs' := sM_pos (S := S) r.1
        change dist (S.ef x) _ ≤ ((5 : ℕ) + 1 : ℝ) * sM S r.1 at h
        push_cast at h; linarith
      have h2 : (r.1 : ℕ) ≤ S.toDomSeq.sc x + 1 := WalkLocal.sc_ge_of_near hM hR hr hxr'
      omega
    have hLr : ∀ x, dist (S.ef x) c ≤ 7 * sM S j + a0 S →
        x ∈ tcube S r.1 (cubeC hM hR (q := r)) 5 → (S.L : ℝ) ^ (r.1 : ℕ) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
      intro x hxq hxr
      rw [← pow_add]
      exact pow_le_pow_right₀ hL1 (by have := hscale x hxq hxr; omega)
    have hsupp : ∀ μ x, B μ x ≠ 0 → dist (S.ef x) c ≤ 7 * sM S j := by
      intro μ x hx
      by_contra h
      apply hx
      refine hB0 μ x fun hx6 => h ?_
      have h6 : dist (S.ef x) c ≤ (((5 + 1 : ℕ) : ℝ) + 1) * sM S j := hx6
      push_cast at h6; linarith
    refine ⟨(1 : Config N (SequenceAverages.N0 S)).gauge w, fun μ x => Ad (w x) (B μ x), 0, v, hv,
      fun μ x => G.zero_mem_lie, fun μ x => CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hw x) (hB μ x), ?_, ?_, ?_, ?_⟩
    · intro μ x _ _
      rw [hV]
      show _ = _ * (w x * 1 * (w (x + unit _ μ))⁻¹)
      rw [mul_one]
    · intro μ x _ _
      show v x * (w x * 1 * (w (x + unit _ μ))⁻¹) * (v (x + unit _ μ))⁻¹ = expU (Complex.I • (0 : Form1 N _) μ x)
      simp only [Pi.zero_apply, smul_zero, expU_zero]
      show v x * ((v x)⁻¹ * 1 * ((v (x + unit _ μ))⁻¹)⁻¹) * (v (x + unit _ μ))⁻¹ = 1
      group
    · intro μ x hx hxμ
      refine ⟨by simp, ?_⟩
      rw [iso]
      by_cases h : B μ x = 0
      · rw [h, norm_zero, mul_zero]; positivity
      · have hLx := hLr x (by linarith [hsupp μ x h, a0_pos S]) hx
        have hv9 := hval μ x
        calc (S.L : ℝ) ^ (r.1 : ℕ) * ‖B μ x‖ ≤ ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j) * ‖B μ x‖ :=
              mul_le_mul_of_nonneg_right hLx (norm_nonneg _)
          _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * ‖B μ x‖) := by ring
          _ ≤ (S.L : ℝ) ^ 2 * (9 * (α + α₁)) := mul_le_mul_of_nonneg_left hv9 (by positivity)
          _ ≤ 27 * (S.L : ℝ) ^ 4 * (α + α₁) := by
              have hL2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
              nlinarith [mul_le_mul_of_nonneg_right hL2 (add_nonneg hα hα₁)]
    · intro μ ν x hx hν hμ hμν
      refine ⟨by simp, ?_⟩
      have e : Ad ((1 : Config N (SequenceAverages.N0 S)).gauge w μ x) (Ad (w (x + unit _ μ)) (B ν (x + unit _ μ))) -
          Ad (w x) (B ν x) = Ad (w x) (B ν (x + unit _ μ) - B ν x) := by
        show Ad (w x * 1 * (w (x + unit _ μ))⁻¹) (Ad (w (x + unit _ μ)) (B ν (x + unit _ μ))) - _ = _
        rw [← Ad_mul, mul_one, inv_mul_cancel_right, Ad_sub]
      rw [e, iso]
      by_cases h : B ν (x + unit _ μ) - B ν x = 0
      · rw [h, norm_zero, mul_zero]; positivity
      · have hnear : dist (S.ef x) c ≤ 7 * sM S j + a0 S := by
          by_cases h0 : B ν x = 0
          · have h1 : B ν (x + unit _ μ) ≠ 0 := fun h1 => h (by rw [h0, h1, sub_zero])
            have := hsupp ν _ h1
            have hd : dist (S.ef x) c ≤ dist (S.ef (x + unit _ μ)) c + a0 S :=
              (dist_triangle _ (S.ef (x + unit _ μ)) _).trans
                (by rw [dist_comm]; linarith [dist_ef_add_unit x μ])
            linarith
          · linarith [hsupp ν x h0, a0_pos S]
        have hLx := hLr x hnear hx
        have hd27 := hdiff ν μ x
        have hsq : ((S.L : ℝ) ^ (r.1 : ℕ)) ^ 2 ≤ (S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ j) ^ 2 := by
          have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (r.1 : ℕ) := by positivity
          calc ((S.L : ℝ) ^ (r.1 : ℕ)) ^ 2 ≤ ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j) ^ 2 := pow_le_pow_left₀ h0 hLx 2
            _ = _ := by ring
        calc ((S.L : ℝ) ^ (r.1 : ℕ)) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖ ≤
              ((S.L : ℝ) ^ 4 * ((S.L : ℝ) ^ j) ^ 2) * ‖B ν (x + unit _ μ) - B ν x‖ :=
              mul_le_mul_of_nonneg_right hsq (norm_nonneg _)
          _ = (S.L : ℝ) ^ 4 * (((S.L : ℝ) ^ j) ^ 2 * ‖B ν (x + unit _ μ) - B ν x‖) := by ring
          _ ≤ (S.L : ℝ) ^ 4 * (27 * (α + α₁)) := mul_le_mul_of_nonneg_left hd27 (by positivity)
          _ = 27 * (S.L : ℝ) ^ 4 * (α + α₁) := by ring
  · -- the structure `V = e^{ia₀A}U₀`
    refine ⟨(1 : Config N (SequenceAverages.N0 S)).gauge w, fun μ x => Ad (w x) (B μ x),
      fun μ x => ?_, fun μ x => CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hw x) (hB μ x), fun μ x => ?_, fun μ x => ?_,
      fun μ ν x => ?_, fun μ x hx => ?_⟩
    · show w x * 1 * (w (x + unit _ μ))⁻¹ ∈ G.carrier
      exact G.carrier.mul_mem (G.carrier.mul_mem (hw x) G.carrier.one_mem) (G.carrier.inv_mem (hw _))
    · rw [hV]
      show _ = _ * (w x * 1 * (w (x + unit _ μ))⁻¹)
      rw [mul_one]
    · rw [iso]; exact hval μ x
    · have e : Ad ((1 : Config N (SequenceAverages.N0 S)).gauge w μ x) (Ad (w (x + unit _ μ)) (B ν (x + unit _ μ))) -
          Ad (w x) (B ν x) = Ad (w x) (B ν (x + unit _ μ) - B ν x) := by
        show Ad (w x * 1 * (w (x + unit _ μ))⁻¹) (Ad (w (x + unit _ μ)) (B ν (x + unit _ μ))) - _ = _
        rw [← Ad_mul, mul_one, inv_mul_cancel_right, Ad_sub]
      rw [e, iso]
      exact hdiff ν μ x
    · show Ad (w x) (B μ x) = 0
      rw [hB0 μ x hx]
      simp [Ad]
  · -- the bonds
    have hLjp : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
    have hBn : ∀ μ x, ‖B μ x‖ ≤ 9 * (α + α₁) / (S.L : ℝ) ^ j := fun μ x => by
      rw [le_div_iff₀ hLjp, mul_comm]; exact hval μ x
    have hE : ∀ X : Mat, ‖X‖ ≤ 9 * (α + α₁) / (S.L : ℝ) ^ j → ∀ (a b : GLN),
        (a : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ →
        (b : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ → ∀ Z : Mat,
        ‖Ad (a * expU (Complex.I • X) * b) Z‖ ≤ Real.exp (18 * (α + α₁) / (S.L : ℝ) ^ j) * ‖Z‖ := by
      intro X hX a b ha hb Z
      rw [Ad_mul, Ad_mul, SupportCont.opNorm_Ad_unitary ha]
      refine (RetainedAdmissiblePair.norm_Ad_exp_le X _).trans ?_
      rw [SupportCont.opNorm_Ad_unitary hb]
      have e18 : 18 * (α + α₁) / (S.L : ℝ) ^ j = 2 * (9 * (α + α₁) / (S.L : ℝ) ^ j) := by ring
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by rw [e18]; linarith)) (norm_nonneg _)
    have hu : ∀ x, ((w x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x => G.unitary _ (hw x)
    have hui : ∀ x, (((w x)⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := fun x =>
      G.unitary _ (G.carrier.inv_mem (hw x))
    intro b Z
    rcases b with ⟨x, μ, s⟩
    cases s
    · show ‖Ad (V μ (x - unit _ μ))⁻¹ Z‖ ≤ _
      have e : (V μ (x - unit _ μ))⁻¹ = w (x - unit _ μ + unit _ μ) *
          expU (Complex.I • (-B μ (x - unit _ μ))) * (w (x - unit _ μ))⁻¹ := by
        show (w (x - unit _ μ) * (expU (Complex.I • B μ (x - unit _ μ)) * 1) *
          (w (x - unit _ μ + unit _ μ))⁻¹)⁻¹ = _
        rw [smul_neg, ← expU_inv]
        group
      rw [e]
      exact hE _ (by rw [norm_neg]; exact hBn _ _) _ _ (hu _) (hui _) Z
    · show ‖Ad (V μ x) Z‖ ≤ _
      have e : V μ x = w x * expU (Complex.I • B μ x) * (w (x + unit _ μ))⁻¹ := by
        show w x * (expU (Complex.I • B μ x) * 1) * (w (x + unit _ μ))⁻¹ = _
        rw [mul_one]
      rw [e]
      exact hE _ (hBn _ _) _ _ (hu _) (hui _) Z

/-- `SmallWith` on a set gives `SmallWith` on a subset. -/
lemma smallWith_mono {G : GaugeGroup N} {j : ℕ} {Q Q' : Set (Site (SequenceAverages.N0 S))} (hQ : Q' ⊆ Q)
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (h : RetainedUnit.SmallWith G S j Q U0 A'' α α₁) : RetainedUnit.SmallWith G S j Q' U0 A'' α α₁ := by
  obtain ⟨A, v, hv, hA, hA'', hg, hval, hdiff⟩ := h
  exact ⟨A, v, hv, hA, hA'', fun μ x hx hx' => hg μ x (hQ hx) (hQ hx'),
    fun μ x hx hx' => hval μ x (hQ hx) (hQ hx'),
    fun μ μ' ν x h1 h2 h3 h4 h5 => hdiff μ μ' ν x (hQ h1) (hQ h2) (hQ h3) (hQ h4) (hQ h5)⟩

/-- **The frame of a cube of a walk** from the smallness of `𝔔_w`: a configuration small on `□̃⁹` (`smallCfg`) agrees
on the bonds of `□̃⁵` with a configuration small on every cube `□̃'^5` with the numbers `(0, 27L⁴(α + α₁))`. -/
theorem frame_of_smallCfg (G : GaugeGroup N) (hG : G.LieInput) (hM4 : 4 ≤ S.L ^ S.mM) {hM : 12 ≤ S.L ^ S.mM}
    {hR : 12 * S.L ≤ S.R} (q : (WalkBridge.toScales S hM hR).Idx) {U : Config N (SequenceAverages.N0 S)}
    {α α₁ : ℝ} (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 32) (hU : smallCfg G q.1 (enl q 9) U α α₁) :
    ∃ V : Config N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        V μ x = U μ x) ∧
      (∀ r : (WalkBridge.toScales S hM hR).Idx, (WalkBridge.toDomains S hM hR).InD q →
        (WalkBridge.toDomains S hM hR).InD r →
        SmallOn G S r.1 (tcube S r.1 (cubeC hM hR (q := r)) 5) V 0 (27 * (S.L : ℝ) ^ 4 * (α + α₁))) ∧
      (∃ (U₀ : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)),
        LatticeKappa.IsGField G U₀ ∧ (∀ μ x, A μ x ∈ G.lieC) ∧
        (∀ μ x, V μ x = expU (Complex.I • A μ x) * U₀ μ x) ∧
        (∀ μ x, (S.L : ℝ) ^ (q.1 : ℕ) * ‖A μ x‖ ≤ 9 * (α + α₁)) ∧
        (∀ μ ν x, ((S.L : ℝ) ^ (q.1 : ℕ)) ^ 2 * ‖Ad (U₀ μ x) (A ν (x + unit _ μ)) - A ν x‖ ≤ 27 * (α + α₁)) ∧
        ∀ μ x, x ∉ tcube S q.1 (cubeC hM hR (q := q)) 6 → A μ x = 0) ∧
      ∀ (b : Bond (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (V.val b) Z‖ ≤ Real.exp (18 * (α + α₁) / (S.L : ℝ) ^ (q.1 : ℕ)) * ‖Z‖ := by
  obtain ⟨U0, B, hUB, hSW⟩ := hU
  have h79 : tcube S q.1 (cubeC hM hR (q := q)) 7 ⊆ enl q 9 := tcube_mono S q.1 _ (by norm_num)
  obtain ⟨V, hV, hsm, hst, hb⟩ := frame_cfg G hG hM4 q hα hα₁ hsum (smallWith_mono h79 hSW)
  have h59 : tcube S q.1 (cubeC hM hR (q := q)) 5 ⊆ enl q 9 := tcube_mono S q.1 _ (by norm_num)
  exact ⟨V, fun μ x hx hx' => (hV μ x hx hx').trans (hUB μ x (h59 hx) (h59 hx')).symm, hsm, hst, hb⟩

end WalkFamilies
end CoreLean
