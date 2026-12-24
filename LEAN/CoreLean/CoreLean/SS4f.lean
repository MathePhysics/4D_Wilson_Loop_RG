module

public import CoreLean.SS4e

@[expose] public section

/-! # `prop:space-stability`, SS4f: the remainder `𝐅(𝐔, 𝐀)` and the form `p'`

Proof of `prop:space-stability`(i), "The second entry": "the fourth is bounded by `eq:current-remainder`, whose
hypotheses hold because `α₀` and `ρ` are at most `c₆` and the maps `Ad_{𝐔(b)}^{±1}` change the operator norm by a
factor of at most `2` [...]: `a³‖𝐅(𝐔, 𝐀)‖_∞ ≤ C₈((ρ + 2ρ)(2ρ + α₀) + ρ³) ≤ 3C₈ρ`." Here
`_root_.CoreLean.current_remainder` with `m₀ = ‖𝐀‖_∞ ≤ ρ/a`, `m₁ = 2ρ/a²` (`grad_moved_le`), `h = α₀(a₀/a)²`, and its
constant `512N` (`C₈ = 1024N` in the core).
* `pairConfig_complexified`, `Fcur_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- The configuration of a pair with a representative is `G^c`-valued. -/
theorem pairConfig_complexified (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S}
    {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (hq : PairConditions Q j X α₀ α₁ γ₀ q U A') :
    ∀ μ x, pairConfig S q μ x ∈ G.complexified := fun μ x => by
  show supportedConfigValue S (fineSet S X) q.1 μ x ∈ _
  unfold supportedConfigValue
  split_ifs with h
  · rw [hq.rep]
    refine G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • A' ⟨(μ, x), h⟩,
      (G.lieCSubmodule hG).smul_mem _ (hq.form_mem _), ?_⟩) (hComplex (hq.real_mem _))
    rw [mul_smul]
  · exact G.complexified.one_mem

/-- **`a³‖𝐅(𝐔, 𝐀)‖ ≤ 3C₈ρ`** at an interior bond of `X`. -/
theorem Fcur_bound (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (hq : PairConditions Q j X α₀ α₁ γ₀ q U A')
    (A : Form1 N (SequenceAverages.N0 S)) (hAl : ∀ μ x, A μ x ∈ G.lieC) {ρ : ℝ}
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hI : IsInteriorBond S (fineSet S X) μ x) :
    sp S.L S.k j ^ 3 * ‖Fcur S hG (pairConfig S q) A μ x‖ ≤ 3 * (512 * N) * ρ := by
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact_mod_cast S.Lpos | omega
  have hsqrt : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hnz0 : 0 ≤ sup1On S X (formValue S X A') := supOn_nonneg fun _ => norm_nonneg _
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ1 : ρ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_right hsqrt hρ0
    linarith only [this, hρs]
  have hnorm : ‖aC S‖ = a0 S := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have haC : aC S ≠ 0 := by
    intro h; have := congrArg norm h; rw [hnorm, norm_zero] at this; linarith
  -- the bonds and plaquettes of the star of `(μ, x)`
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → pairConfig S q κ y =
      expU ((Complex.I * aC S) • formValue S X A' κ y) * supportedConfigValue S (fineSet S X) U κ y :=
    fun κ y hy => by
      show supportedConfigValue S (fineSet S X) q.1 κ y = _
      rw [configValue_on S q.1 hy, configValue_on S U hy, formValue_on S A' hy]
      exact hq.rep _
  have hUG : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → supportedConfigValue S (fineSet S X) U κ y ∈ G.carrier :=
    fun κ y hy => by rw [configValue_on S U hy]; exact hq.real_mem _
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖formValue S X A' κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h0 : ‖formValue S X A' κ y‖ ≤ sup1On S X (formValue S X A') :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
        (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (κ, y)) hy
    have h1 := mul_le_mul haj h0 (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  have pA : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖A κ y‖ ≤ sup1On S X A := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (κ, y)) hy
  have hgrad := grad_moved_le S hG hq A hA1 hA2 hα₁
  set m₁ := 2 * ρ / sp S.L S.k j ^ 2 with hm₁
  have hsj2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have pD : ∀ κ la y, PlaqIn (fineSet S X) κ la y → ‖Dfw (aC S) (pairConfig S q) κ (A la) y‖ ≤ m₁ :=
    fun κ la y hy => by
      rw [hm₁, le_div_iff₀ hsj2, mul_comm]
      exact hgrad κ la y hy
  -- the star: for `ν ≠ μ`, the plaquettes `p_{μν}(x)`, `p_{μν}(x − e_ν)`
  have star : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
      PlaqIn (fineSet S X) μ ν y := fun ν hν y hy => by
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact (hI.2 ν hν).1
    · rw [Finset.mem_singleton.1 hy]; exact (hI.2 ν hν).2
  have swap : ∀ κ la y, PlaqIn (fineSet S X) κ la y → PlaqIn (fineSet S X) la κ y := fun κ la y h =>
    ⟨h.1, h.2.2.1, h.2.1, by rw [add_right_comm]; exact h.2.2.2⟩
  have hq1 : (a0 S / sp S.L S.k j) ^ 2 ≤ 1 := pow_le_one₀ (div_pos ha hsj).le ((div_le_one hsj).2 haj)
  have hh : α₀ * (a0 S / sp S.L S.k j) ^ 2 ≤ 1 / (48 * Real.sqrt N) := by
    rw [le_div_iff₀ (by positivity)]
    have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 hα₀)
      (by positivity : (0 : ℝ) ≤ 48 * Real.sqrt N)
    have e : α₀ * 1 * (48 * Real.sqrt N) = 48 * (Real.sqrt N * α₀) := by ring
    linarith only [k1, e, hsm]
  have hηm : ‖aC S‖ * sup1On S X A ≤ 1 / (48 * Real.sqrt N) := by
    rw [hnorm, le_div_iff₀ (by positivity)]
    have k1 := (mul_le_mul_of_nonneg_right haj hnA0).trans hA1
    have k2 := mul_le_mul_of_nonneg_right k1 (by positivity : (0 : ℝ) ≤ 48 * Real.sqrt N)
    have e : ρ * (48 * Real.sqrt N) = 48 / 512 * (512 * Real.sqrt N * ρ) := by ring
    linarith only [k2, e, hρs]
  have hR := _root_.CoreLean.current_remainder (aC S) hG haC (pairConfig S q)
    (pairConfig_complexified S hG hComplex hq) A hAl μ x (m₀ := sup1On S X A) (m₁ := m₁)
    (h := α₀ * (a0 S / sp S.L S.k j) ^ 2) hnA0 (by positivity) hh hηm
    (fun ν hν y hy => hq.plaq_bound ν μ y hν (swap _ _ _ (star ν hν y hy)))
    (fun ν hν y hy => by
      obtain ⟨h0, h1, h2, h3⟩ := star ν hν y hy
      have h3' : y + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
      exact ⟨pA ν y ⟨h0, h2⟩, pA μ y ⟨h0, h1⟩, pA μ _ ⟨h2, h3'⟩, pA ν _ ⟨h1, h3⟩⟩)
    (fun ν hν y hy Z => by
      obtain ⟨h0, h1, h2, -⟩ := star ν hν y hy
      rw [hrep ν y ⟨h0, h2⟩, hrep μ y ⟨h0, h1⟩]
      exact ⟨Ad_moved_le ha (sz ν y ⟨h0, h2⟩) (hUG ν y ⟨h0, h2⟩) Z,
        Ad_moved_le ha (sz μ y ⟨h0, h1⟩) (hUG μ y ⟨h0, h1⟩) Z⟩)
    (fun ν hν Z => by
      obtain ⟨h0, -, h2, -⟩ := (hI.2 ν hν).2
      have h2' : x - unit _ ν + unit _ ν ∈ fineSet S X := h2
      have hb : x - unit _ ν ∈ bondsOf (fineSet S X) ν := ⟨h0, h2'⟩
      have hv : (pairConfig S q).val ⟨x, ν, false⟩ = (pairConfig S q ν (x - unit _ ν))⁻¹ := by
        simp [Config.val]
      rw [hv, hrep ν _ hb]
      exact Ad_moved_inv_le ha (sz ν _ hb) (hUG ν _ hb) Z)
    (fun ν hν y hy => ⟨pD ν μ y (swap _ _ _ (star ν hν y hy)), pD μ ν y (star ν hν y hy)⟩)
    (fun ν hν => by
      obtain ⟨h0, -, h2, -⟩ := (hI.2 ν hν).2
      obtain ⟨-, -, h5, -⟩ := (hI.2 ν hν).1
      have hx : x - unit _ ν + unit _ ν = x := sub_add_cancel _ _
      have h2' : x - unit _ ν + unit _ ν ∈ fineSet S X := h2
      refine pD ν ν _ ⟨h0, h2', h2', ?_⟩
      rw [hx]; exact h5)
  -- the arithmetic: `a³((m₀ + a₀m₁)(m₁ + a₀⁻²h) + m₀³) ≤ (ρ + 2ρ)(2ρ + α₀) + ρ³ ≤ 3ρ`
  rw [hnorm] at hR
  have hs0 := hsj.le
  have Zb : sp S.L S.k j * sup1On S X A ≤ ρ := hA1
  have Z0 : 0 ≤ sp S.L S.k j * sup1On S X A := mul_nonneg hs0 hnA0
  have Xb : sp S.L S.k j * (a0 S * m₁) ≤ 2 * ρ := by
    have e : sp S.L S.k j * (a0 S * m₁) = a0 S / sp S.L S.k j * (2 * ρ) := by rw [hm₁]; field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_right ((div_le_one hsj).2 haj) (by linarith only [hρ0] : (0 : ℝ) ≤ 2 * ρ)
    linarith only [this]
  have Ye : sp S.L S.k j ^ 2 * (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2)) = 2 * ρ + α₀ := by
    rw [hm₁]; field_simp
  have E : sp S.L S.k j ^ 3 * ((sup1On S X A + a0 S * m₁) * (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2)) +
      sup1On S X A ^ 3) = (sp S.L S.k j * sup1On S X A + sp S.L S.k j * (a0 S * m₁)) *
        (sp S.L S.k j ^ 2 * (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2))) +
      (sp S.L S.k j * sup1On S X A) ^ 3 := by ring
  rw [Ye] at E
  have hY0 : 0 ≤ 2 * ρ + α₀ := by linarith only [hρ0, hα₀]
  have k1 := mul_le_mul_of_nonneg_right (add_le_add Zb Xb) hY0
  have k2 := pow_le_pow_left₀ Z0 Zb 3
  have hB := current_remainder_bound (C8 := 512 * N) (α₀ := α₀) (by positivity) hρ0 (by
    have : ρ ^ 2 ≤ ρ := by nlinarith
    have hα₀1 : α₀ ≤ 1 / 512 := by
      have := mul_le_mul_of_nonneg_right hsqrt hα₀
      linarith only [this, hsm]
    linarith only [this, hρ1, hα₀1])
  have hN0 : (0 : ℝ) ≤ 512 * N := by positivity
  have k3 := mul_le_mul_of_nonneg_left hR (pow_nonneg hs0 3)
  have e4 : sp S.L S.k j ^ 3 * (512 * ↑N * ((sup1On S X A + a0 S * m₁) *
      (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2)) + sup1On S X A ^ 3)) =
      512 * ↑N * (sp S.L S.k j ^ 3 * ((sup1On S X A + a0 S * m₁) *
      (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2)) + sup1On S X A ^ 3)) := by ring
  have k5 : sp S.L S.k j ^ 3 * ((sup1On S X A + a0 S * m₁) *
      (m₁ + (a0 S)⁻¹ ^ 2 * (α₀ * (a0 S / sp S.L S.k j) ^ 2)) + sup1On S X A ^ 3) ≤
      (ρ + 2 * ρ) * (2 * ρ + α₀) + ρ ^ 3 := by rw [E]; linarith only [k1, k2]
  have k6 := mul_le_mul_of_nonneg_left k5 hN0
  show sp S.L S.k j ^ 3 * ‖current (aC S) hG (expMul (aC S) A (pairConfig S q)) μ x -
    current (aC S) hG (pairConfig S q) μ x - Ds2 (aC S) (pairConfig S q) (D1 (aC S) (pairConfig S q) A) μ x‖ ≤ _
  linarith only [k3, e4, k6, hB]

end RetainedSmallField
end CoreLean

end
