module

public import CoreLean.SS3
public import CoreLean.SS4b

@[expose] public section

/-! # `prop:space-stability`, SS4c: the form `K' = D_𝐔𝐀`

Proof of `prop:space-stability`(i), "The second entry": "By `eq:difference-of-differences`, `K' = D_U𝐀 + E` with
`E_{μν}(x) = 𝖾(𝔷_μ(x), W_{μν}(x)) − 𝖾(𝔷_ν(x), W_{νμ}(x))`, where `𝖾(Z, W) ≔ a₀⁻¹(Ad_{e^{ia₀Z}} − 1)W` and
`W_{μν}(x) ≔ Ad_{U(x, x + a₀e_μ)}𝐀_ν(x + a₀e_μ)`. The function `𝖾` commutes with the adjoint action of `G` [...]
`a²‖E‖_∞ ≤ 16α₁ρ` and `a²‖E‖^{(j)}_{β,X} ≤ 48α₁ρ` [...] while `a²‖D_U𝐀‖_∞` and `a²‖D_U𝐀‖^{(j)}_{β,X}` are at most `2ρ`
by `eq:shift-domain`. Hence `a²‖K'‖_∞` and `a²‖K'‖^{(j)}_{β,X}` are at most `3ρ`."
* `efun_Ad`: the covariance of `𝖾`;
* `Dfw_moved`, `Kprime_decomp`: `K' = D_U𝐀 + E` at the plaquettes of `X`;
* `Kprime_sup`: `a²‖K'‖_∞ ≤ 2ρ + 16α₁ρ ≤ 3ρ`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`𝖾` commutes with the adjoint action**: `Ad_g𝖾(Z, W) = 𝖾(Ad_gZ, Ad_gW)`. -/
theorem efun_Ad (g : GLN) (a₀ : ℝ) (Z W : Mat) : Ad g (efun a₀ Z W) = efun a₀ (Ad g Z) (Ad g W) := by
  unfold efun
  have hsm : ∀ (r : ℝ) (M : Mat), Ad g (r • M) = r • Ad g M := fun r M => by
    rw [← Complex.coe_smul, Ad_smul, Complex.coe_smul]
  have key : expU (Complex.I • (a₀ • Ad g Z)) = g * expU (Complex.I • (a₀ • Z)) * g⁻¹ := by
    rw [expU_conj, Ad_smul, hsm]
  have hback : Ad (g⁻¹) (Ad g W) = W := by rw [← Ad_mul, inv_mul_cancel, Ad_one]
  rw [hsm, Ad_sub, key, Ad_mul, Ad_mul, hback]

/-- `D_{e^{ia₀Z}u,μ}f = D_{u,μ}f + 𝖾(Z, Ad_uf₂)` at a bond. -/
theorem Dfw_moved (a₀ : ℝ) (ha : 0 < a₀) (Z : Mat) (u : GLN) (f₂ f₁ : Mat) :
    (a₀ : ℂ)⁻¹ • (Ad (expU ((Complex.I * (a₀ : ℂ)) • Z) * u) f₂ - f₁) =
      (a₀ : ℂ)⁻¹ • (Ad u f₂ - f₁) + efun a₀ Z (Ad u f₂) := by
  unfold efun
  have hr : ∀ M : Mat, (a₀⁻¹ : ℝ) • M = (a₀ : ℂ)⁻¹ • M := fun M => by
    rw [← Complex.coe_smul, Complex.ofReal_inv]
  rw [Ad_mul, smul_I_aC, hr, ← smul_add]
  congr 1
  abel

variable (S : SeqDom)

/-- **`K' = D_U𝐀 + E`** at a plaquette of `X`, for a pair with `𝐔 = e^{ia₀𝔷}U` on the bonds of `X`. -/
theorem Kprime_decomp (U Uc : Config N (SequenceAverages.N0 S)) (z A : Form1 N (SequenceAverages.N0 S))
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (h1 : U μ x = expU ((Complex.I * aC S) • z μ x) * Uc μ x)
    (h2 : U ν x = expU ((Complex.I * aC S) • z ν x) * Uc ν x) :
    D1 (aC S) U A μ ν x = D1 (aC S) Uc A μ ν x +
      (efun (a0 S) (z μ x) (Ad (Uc μ x) (A ν (x + unit _ μ))) -
        efun (a0 S) (z ν x) (Ad (Uc ν x) (A μ (x + unit _ ν)))) := by
  have ha := a0_pos S
  simp only [D1, Dfw]
  rw [h1, h2]
  rw [Dfw_moved (a0 S) ha (z μ x) (Uc μ x), Dfw_moved (a0 S) ha (z ν x) (Uc ν x)]
  abel

/-- **`a²‖K'‖_∞ ≤ 3ρ`.** -/
theorem Kprime_sup (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairConditions Q j X α₀ α₁ γ₀ q U A') (A : Form1 N (SequenceAverages.N0 S)) {ρ : ℝ}
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hα₁ : 512 * α₁ ≤ 1) :
    sp S.L S.k j ^ 2 * sup2On S X (D1 (aC S) (pairConfig S q) A) ≤ 3 * ρ := by
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hnz0 : 0 ≤ sup1On S X (formValue S X A') := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → pairConfig S q κ y =
      expU ((Complex.I * aC S) • formValue S X A' κ y) * supportedConfigValue S (fineSet S X) U κ y :=
    fun κ y hy => by
      show supportedConfigValue S (fineSet S X) q.1 κ y = _
      rw [configValue_on S q.1 hy, configValue_on S U hy, formValue_on S A' hy]
      exact hq.rep _
  have pz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖formValue S X A' κ y‖ ≤ sup1On S X (formValue S X A') :=
    fun κ y hy => le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (κ, y)) hy
  have pA : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖A κ y‖ ≤ sup1On S X A := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖A q.1 q.2‖) (a := (κ, y)) hy
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖formValue S X A' κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h1 := mul_le_mul haj (pz κ y hy) (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  have hUG : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → supportedConfigValue S (fineSet S X) U κ y ∈ G.carrier :=
    fun κ y hy => by rw [configValue_on S U hy]; exact hq.real_mem _
  have hpt : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      ‖D1 (aC S) (pairConfig S q) A μ ν x‖ ≤
        2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A +
          16 * (sup1On S X (formValue S X A') * sup1On S X A) := by
    intro μ ν x hP
    obtain ⟨h0, hμ, hν, hμν⟩ := hP
    have hνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have bμ : x ∈ bondsOf (fineSet S X) μ := ⟨h0, hμ⟩
    have bν : x ∈ bondsOf (fineSet S X) ν := ⟨h0, hν⟩
    rw [Kprime_decomp S _ _ _ A (hrep μ x bμ) (hrep ν x bν)]
    have g1 : ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (μ, ν) x‖ ≤
        supGradOn S X (supportedConfigValue S (fineSet S X) U) A :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (q.1, q.2.1) q.2.2‖)
        (a := (μ, ν, x)) ⟨h0, hμ, hν, hμν⟩
    have g2 : ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (ν, μ) x‖ ≤
        supGradOn S X (supportedConfigValue S (fineSet S X) U) A :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (q.1, q.2.1) q.2.2‖)
        (a := (ν, μ, x)) ⟨h0, hν, hμ, hνμ⟩
    have hD : ‖D1 (aC S) (supportedConfigValue S (fineSet S X) U) A μ ν x‖ ≤
        ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (μ, ν) x‖ +
          ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U) A (ν, μ) x‖ := norm_sub_le _ _
    have e1 := efun_bound ha (sz μ x bμ) (Ad (supportedConfigValue S (fineSet S X) U μ x) (A ν (x + unit _ μ)))
    have e2 := efun_bound ha (sz ν x bν) (Ad (supportedConfigValue S (fineSet S X) U ν x) (A μ (x + unit _ ν)))
    rw [GaugeGroup.opNorm_Ad (hUG μ x bμ)] at e1
    rw [GaugeGroup.opNorm_Ad (hUG ν x bν)] at e2
    have m1 := mul_le_mul (pz μ x bμ) (pA ν _ ⟨hμ, hμν⟩) (norm_nonneg _) hnz0
    have m2 := mul_le_mul (pz ν x bν) (pA μ _ ⟨hν, hνμ⟩) (norm_nonneg _) hnz0
    have t1 := norm_add_le (D1 (aC S) (supportedConfigValue S (fineSet S X) U) A μ ν x)
      (efun (a0 S) (formValue S X A' μ x) (Ad (supportedConfigValue S (fineSet S X) U μ x) (A ν (x + unit _ μ))) -
        efun (a0 S) (formValue S X A' ν x) (Ad (supportedConfigValue S (fineSet S X) U ν x) (A μ (x + unit _ ν))))
    have t2 := norm_sub_le
      (efun (a0 S) (formValue S X A' μ x) (Ad (supportedConfigValue S (fineSet S X) U μ x) (A ν (x + unit _ μ))))
      (efun (a0 S) (formValue S X A' ν x) (Ad (supportedConfigValue S (fineSet S X) U ν x) (A μ (x + unit _ ν))))
    have k1 : 8 * ‖formValue S X A' μ x‖ * ‖A ν (x + unit _ μ)‖ =
        8 * (‖formValue S X A' μ x‖ * ‖A ν (x + unit _ μ)‖) := by ring
    have k2 : 8 * ‖formValue S X A' ν x‖ * ‖A μ (x + unit _ ν)‖ =
        8 * (‖formValue S X A' ν x‖ * ‖A μ (x + unit _ ν)‖) := by ring
    linarith only [g1, g2, hD, e1, e2, m1, m2, t1, t2, k1, k2]
  -- the supremum
  have hsj2 : 0 < sp S.L S.k j ^ 2 := by positivity
  have hbound : sup2On S X (D1 (aC S) (pairConfig S q) A) ≤
      2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A +
        16 * (sup1On S X (formValue S X A') * sup1On S X A) :=
    (supOn_le_iff (add_nonneg (mul_nonneg (by norm_num) (supOn_nonneg fun _ => norm_nonneg _))
      (mul_nonneg (by norm_num) (mul_nonneg hnz0 hnA0)))).2 fun q hq => hpt q.1 q.2.1 q.2.2 hq.2
  have m := mul_le_mul_of_nonneg_left hbound hsj2.le
  have k3 := mul_le_mul hq.form_sup hA1 (by positivity) hα₁0
  have k4 := mul_le_mul_of_nonneg_right hα₁ hρ0
  have e5 : sp S.L S.k j ^ 2 * (2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A +
      16 * (sup1On S X (formValue S X A') * sup1On S X A)) =
      2 * (sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A) +
        16 * (sp S.L S.k j * sup1On S X (formValue S X A') * (sp S.L S.k j * sup1On S X A)) := by ring
  linarith only [m, k3, k4, e5, hA2, hρ0]

end RetainedSmallField
end CoreLean

end
