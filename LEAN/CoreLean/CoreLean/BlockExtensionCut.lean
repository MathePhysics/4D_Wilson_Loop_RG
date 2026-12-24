module

public import CoreLean.LocalUnitsProof

@[expose] public section

/-! # `lem:block-extension`: the extension of a configuration from a cube by a cut-off

BALABAN_CORE.tex, l. 10273–10297, and (d), l. 10301. Let `𝐔 = e^{ia₀A''}U₀` on the bonds of `Q = □̃^{K+9}` be small in
the unit `a_j` (`SmallWith`, with the gauge transformation `v`, `U₀^v = e^{ia₀A}`). The cut-off `χ` (`cutχ`) is a
function of the `ℓ^∞`-distance `d` to the centre: `1` for `d ≤ (K + 1)s`, `0` for `d ≥ (K + 1)s + s/2`, linear between
`(K + 1)s + s/4` and `(K + 1)s + s/2`, where `s = M_wa_j`; so `|χ(x + e_ν) - χ(x)| ≤ 4a₀/s` (`cutχ_step`), which is
the bound of the core with `C_χ = 4` (only the first differences of `χ` are used). With `Ã = Ad_v A''` and
`𝐁 = Ψ(χÃ, χA)` (`lem:product`, the exponents written as `a₀𝐁`):

* `𝐁` has values in `𝔤^c`, vanishes outside `□̃^{K+1}`, and `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K`;
* `a_j‖𝐁‖ ≤ 9(α + α₁)` and `a_j²‖∇_{id}𝐁‖ ≤ 27(α + α₁)` at every bond (`cut_extension`): `Ψ` is `9`-Lipschitz on the
  matrices of norm at most `1/32` (`psi_lip9`), the differences of `Ã` with the trivial transport are those of `A''`
  with the transport `U₀` up to `(Ad_{e^{ia₀A}} - 1)Ã` (`transported_difference`, `norm_Ad_exp_sub_le`), and the
  differences of `χ` contribute `a_j · 4a₀/s · a_j‖A''‖ ≤ α₁` (and `≤ α` for `A`) as `M_w ≥ 4`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The clamp `t ↦ min 1 (max 0 t)` is `1`-Lipschitz. -/
lemma clamp_lip (a b : ℝ) : |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
  have h1 := abs_min_sub_min_le_max (1 : ℝ) (max 0 a) 1 (max 0 b)
  have h2 := abs_max_sub_max_le_max (0 : ℝ) a 0 b
  simp only [sub_self, abs_zero] at h1 h2
  rw [max_eq_right (abs_nonneg (max 0 a - max 0 b))] at h1
  rw [max_eq_right (abs_nonneg (a - b))] at h2
  exact h1.trans h2

/-- **The cut-off `χ` of `□̃^K`** (core l. 10281), `s = M_wa_j`: `1` within `(K + 1)s` of the centre, `0` beyond
`(K + 1)s + s/2`, with the slope `4/s` in between. -/
def cutχ (S : SeqDom) (j : ℕ) (c : Tor (ellT S.L S.mT)) (K : ℕ) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  min 1 (max 0 ((((K : ℝ) + 1) * sM S j + sM S j / 2 - dist (S.ef x) c) / (sM S j / 4)))

variable {S : SeqDom} {j : ℕ} {c : Tor (ellT S.L S.mT)} {K : ℕ}

lemma cutχ_nonneg (x : Site (SequenceAverages.N0 S)) : 0 ≤ cutχ S j c K x :=
  le_min zero_le_one (le_max_left _ _)

lemma cutχ_le_one (x : Site (SequenceAverages.N0 S)) : cutχ S j c K x ≤ 1 := min_le_left _ _

lemma cutχ_eq_one {x : Site (SequenceAverages.N0 S)} (hx : dist (S.ef x) c ≤ ((K : ℝ) + 1) * sM S j) :
    cutχ S j c K x = 1 := by
  have hs := sM_pos (S := S) j
  have h1 : 1 ≤ (((K : ℝ) + 1) * sM S j + sM S j / 2 - dist (S.ef x) c) / (sM S j / 4) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  exact min_eq_left (h1.trans (le_max_right _ _))

lemma cutχ_supp {x : Site (SequenceAverages.N0 S)} (hx : cutχ S j c K x ≠ 0) :
    dist (S.ef x) c < ((K : ℝ) + 1) * sM S j + sM S j / 2 := by
  by_contra h
  push_neg at h
  have hs := sM_pos (S := S) j
  have h0 : (((K : ℝ) + 1) * sM S j + sM S j / 2 - dist (S.ef x) c) / (sM S j / 4) ≤ 0 :=
    div_nonpos_iff.2 (Or.inr ⟨by linarith, by positivity⟩)
  apply hx
  unfold cutχ
  rw [max_eq_left h0, min_eq_right zero_le_one]

/-- `|χ(x + e_ν) - χ(x)| ≤ 4a₀/s`. -/
lemma cutχ_step (x : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    |cutχ S j c K (x + unit _ ν) - cutχ S j c K x| ≤ 4 * a0 S / sM S j := by
  have hs := sM_pos (S := S) j
  refine (clamp_lip _ _).trans ?_
  have e : (((K : ℝ) + 1) * sM S j + sM S j / 2 - dist (S.ef (x + unit _ ν)) c) / (sM S j / 4) -
      (((K : ℝ) + 1) * sM S j + sM S j / 2 - dist (S.ef x) c) / (sM S j / 4) =
      (dist (S.ef x) c - dist (S.ef (x + unit _ ν)) c) / (sM S j / 4) := by ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < sM S j / 4)]
  have hd : |dist (S.ef x) c - dist (S.ef (x + unit _ ν)) c| ≤ a0 S :=
    (abs_dist_sub_le _ _ _).trans (by rw [dist_comm]; exact dist_ef_add_unit x ν)
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith [abs_nonneg (dist (S.ef x) c - dist (S.ef (x + unit _ ν)) c)]

/-- The difference of `rZ` at two points, `r ∈ [0, 1]` the cut-off: `‖r₁Z₁ - r₀Z₀‖ ≤ ‖Z₁ - Z₀‖ + |r₁ - r₀|‖Z₀‖`. -/
lemma cut_diff_le {r₀ r₁ : ℝ} (h0 : 0 ≤ r₁) (h1 : r₁ ≤ 1) (Z₀ Z₁ : Mat) :
    ‖((r₁ : ℝ) : ℂ) • Z₁ - ((r₀ : ℝ) : ℂ) • Z₀‖ ≤ ‖Z₁ - Z₀‖ + |r₁ - r₀| * ‖Z₀‖ := by
  have e : ((r₁ : ℝ) : ℂ) • Z₁ - ((r₀ : ℝ) : ℂ) • Z₀ =
      ((r₁ : ℝ) : ℂ) • (Z₁ - Z₀) + ((r₁ - r₀ : ℝ) : ℂ) • Z₀ := by
    simp only [Complex.ofReal_sub, sub_smul, smul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CubeSmallField.norm_real_smul r₁ h0 (Z₁ - Z₀), norm_smul, Complex.norm_real, Real.norm_eq_abs]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1) le_rfl

/-- **The extension by the cut-off** (core l. 10279–10297 with `□̃^K` in place of `□̃^{32L}`, (d)): from `𝐔 = e^{ia₀A''}U₀`
small on `□̃^{K+9}` (`SmallWith` at the scale `j`, `α + α₁ ≤ 1/32`), `v` with values in `G` and `𝐁 = Ψ(χÃ, χA)` with
values in `𝔤^c`, vanishing outside `□̃^{K+1}`, with `e^{ia₀𝐁} = 𝐔^v` on the bonds of `□̃^K`, `a_j‖𝐁‖ ≤ 9(α + α₁)` and
`a_j²‖∇_{id}𝐁‖ ≤ 27(α + α₁)` at every bond. -/
theorem cut_extension (G : GaugeGroup N) (hG : G.LieInput) (hM4 : 4 ≤ S.L ^ S.mM)
    {U0 : Config N (SequenceAverages.N0 S)} {A'' : Form1 N (SequenceAverages.N0 S)} {α α₁ : ℝ}
    (hα : 0 ≤ α) (hα₁ : 0 ≤ α₁) (hsum : α + α₁ ≤ 1 / 32)
    (hSW : RetainedUnit.SmallWith G S j (tcube S j c (K + 9)) U0 A'' α α₁) :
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
  have hQ : ∀ x, dist (S.ef x) c ≤ ((K : ℝ) + 1) * sM S j + sM S j / 2 + 3 * a0 S → x ∈ tcube S j c (K + 9) := by
    intro x hx
    show dist (S.ef x) c ≤ (((K + 9 : ℕ) : ℝ) + 1) * sM S j
    push_cast; nlinarith
  have hnear : ∀ x μ ν, (dist (S.ef x) c < ((K : ℝ) + 1) * sM S j + sM S j / 2 ∨
      dist (S.ef (x + unit _ ν)) c < ((K : ℝ) + 1) * sM S j + sM S j / 2) →
      x ∈ tcube S j c (K + 9) ∧ x + unit _ μ ∈ tcube S j c (K + 9) ∧ x + unit _ ν ∈ tcube S j c (K + 9) ∧
        x + unit _ ν + unit _ μ ∈ tcube S j c (K + 9) := by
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
    have hxQ : x ∈ tcube S j c (K + 9) := hQ x (by linarith)
    have hxμQ : x + unit _ μ ∈ tcube S j c (K + 9) := hQ _ (by linarith)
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

end WalkFamilies
end CoreLean

end
