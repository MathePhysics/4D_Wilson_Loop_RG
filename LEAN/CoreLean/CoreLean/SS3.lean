module

public import CoreLean.LR5
public import CoreLean.SS1
public import CoreLean.SS2

@[expose] public section

/-! # `prop:space-stability`, SS3: the first differences relative to `𝐔` and the plaquettes of the moved pair

Proof of `prop:space-stability`(i), "The first differences with respect to the two configurations": for a bond
`b = (x, x + a₀e_μ)`, `Ad_{𝐔(b)} = Ad_{e^{ia₀𝔷(b)}}Ad_{U(b)}`, so that `eq:difference-of-differences`
`‖(D_{𝐔,μ}f)(x) − (D_{U,μ}f)(x)‖ ≤ 8‖𝔷‖_∞‖f‖_∞`; "in particular `a²‖∇_𝐔𝐀‖_∞ ≤ ρ + 8α₁ρ ≤ 2ρ`". "The plaquettes. The
maps `Ad_{𝐔(b)}` change the operator norm by a factor of at most `2` [...] so Corollary `cor:moved-plaquette` gives
`|(e^{ia₀𝐀}𝐔)(∂p) − 𝐔(∂p)| ≤ 10ρ(a₀/a)²` at every plaquette `p` of `X`, which with the condition (iii) for `𝐔` is the
bound of the plaquettes with `α₀ + C₂₂ρ`" (`C₂₂ ≥ 10`).
* `Ad_moved_le`, `dcov_moved_le`, `grad_moved_le`, `moved_pair_plaquettes`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `e^{ia₀Z}` with `a₀ = (a₀ : ℂ)` complex is `e^{i(a₀Z)}` with the real multiple. -/
theorem smul_I_aC {a₀ : ℝ} (Z : Mat) : (Complex.I * (a₀ : ℂ)) • Z = Complex.I • (a₀ • Z) := by
  rw [mul_smul, Complex.coe_smul]

/-- **`Ad_{e^{ia₀𝔷}u}` changes the operator norm by a factor of at most `2`** for `u ∈ G` and `a₀‖𝔷‖ ≤ 1/32`. -/
theorem Ad_moved_le {a₀ : ℝ} (ha : 0 < a₀) {z : Mat} (hz : a₀ * ‖z‖ ≤ 1 / 32) {u : GLN} (hu : u ∈ G.carrier)
    (W : Mat) : ‖Ad (expU ((Complex.I * (a₀ : ℂ)) • z) * u) W‖ ≤ 2 * ‖W‖ := by
  rw [Ad_mul, smul_I_aC]
  have h := SpaceStability.difference_of_differences ha hz (Ad u W)
  rw [GaugeGroup.opNorm_Ad hu, inv_mul_le_iff₀ ha] at h
  have h2 := norm_le_insert' (Ad (expU (Complex.I • (a₀ • z))) (Ad u W)) (Ad u W)
  rw [GaugeGroup.opNorm_Ad hu] at h2
  have h3 := mul_le_mul_of_nonneg_right hz (norm_nonneg W)
  have e : a₀ * (8 * ‖z‖ * ‖W‖) = 8 * (a₀ * ‖z‖ * ‖W‖) := by ring
  linarith only [h, h2, h3, e, norm_nonneg W]

/-- **`eq:difference-of-differences`** for `D_{𝐔,μ}𝐀_ν`: with `𝐔(b) = e^{ia₀𝔷(b)}u`,
`‖(D_{𝐔,μ}𝐀_ν)(x) − (D_{u,μ}𝐀_ν)(x)‖ ≤ 8‖𝔷(b)‖‖𝐀_ν(x + a₀e_μ)‖`. -/
theorem dcov_moved_le {a₀ : ℝ} (ha : 0 < a₀) {z : Mat} (hz : a₀ * ‖z‖ ≤ 1 / 32) {u : GLN} (hu : u ∈ G.carrier)
    (W₂ W₁ : Mat) :
    ‖(a₀ : ℂ)⁻¹ • (Ad (expU ((Complex.I * (a₀ : ℂ)) • z) * u) W₂ - W₁) - (a₀ : ℂ)⁻¹ • (Ad u W₂ - W₁)‖ ≤
      8 * ‖z‖ * ‖W₂‖ := by
  rw [← smul_sub, sub_sub_sub_cancel_right, Ad_mul, smul_I_aC, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  have h := SpaceStability.difference_of_differences ha hz (Ad u W₂)
  rwa [GaugeGroup.opNorm_Ad hu] at h

variable (S : SeqDom)

/-- **`a²‖∇_𝐔𝐀‖_∞ ≤ 2ρ`** (`eq:difference-of-differences`: `a²‖∇_𝐔𝐀‖ ≤ ρ + 8α₁ρ`) at the components whose cells lie
in `X`. -/
theorem grad_moved_le (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairConditions Q j X α₀ α₁ γ₀ q U A') (A : Form1 N (SequenceAverages.N0 S)) {ρ : ℝ}
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hα₁ : 512 * α₁ ≤ 1) :
    ∀ κ la y, PlaqIn (fineSet S X) κ la y → sp S.L S.k j ^ 2 * ‖Dcov (pairConfig S q) A (a0 S) κ la y‖ ≤ 2 * ρ := by
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  set Uc := supportedConfigValue S (fineSet S X) U with hUc
  set z := formValue S X A' with hz
  have hnz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  -- the bonds of `X`: `𝐔 = e^{ia₀𝔷}U`, `U ∈ G`, `a₀‖𝔷‖ ≤ 1/32`, `a_j‖𝐀‖ ≤ ρ`
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ →
      pairConfig S q κ y = expU ((Complex.I * aC S) • z κ y) * Uc κ y := fun κ y hy => by
    show supportedConfigValue S (fineSet S X) q.1 κ y = _
    rw [configValue_on S q.1 hy, hUc, configValue_on S U hy, hz, formValue_on S A' hy]
    exact hq.rep _
  have hG' : ∀ κ y, Uc κ y ∈ G.carrier := fun κ y => by
    rw [hUc]; unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have pz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖z κ y‖ ≤ sup1On S X z := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖z q.1 q.2‖) (a := (κ, y)) hy
  have pA : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → sp S.L S.k j * ‖A κ y‖ ≤ ρ := fun κ y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖A q.1 q.2‖) (a := (κ, y)) hy) hsj.le).trans hA1
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖z κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h1 := mul_le_mul haj (pz κ y hy) (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  have hD : ∀ κ la y, PlaqIn (fineSet S X) κ la y →
      sp S.L S.k j ^ 2 * ‖Dcov (pairConfig S q) A (a0 S) κ la y‖ ≤ 2 * ρ := fun κ la y hy => by
    obtain ⟨h0, hκ, hla, hκla⟩ := hy
    have hb : y ∈ bondsOf (fineSet S X) κ := ⟨h0, hκ⟩
    have hb2 : y + unit _ κ ∈ bondsOf (fineSet S X) la := ⟨hκ, hκla⟩
    have e : Dcov (pairConfig S q) A (a0 S) κ la y =
        (a0 S : ℂ)⁻¹ • (Ad (expU ((Complex.I * (a0 S : ℂ)) • z κ y) * Uc κ y) (A la (y + unit _ κ)) - A la y) := by
      simp only [Dcov]; rw [hrep κ y hb]
    have h1 := dcov_moved_le ha (sz κ y hb) (hG' κ y) (A la (y + unit _ κ)) (A la y)
    rw [← e] at h1
    have h2 := norm_le_insert' (Dcov (pairConfig S q) A (a0 S) κ la y)
      ((a0 S : ℂ)⁻¹ • (Ad (Uc κ y) (A la (y + unit _ κ)) - A la y))
    have hg : ‖(a0 S : ℂ)⁻¹ • (Ad (Uc κ y) (A la (y + unit _ κ)) - A la y)‖ ≤ supGradOn S X Uc A :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
        PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖Transports.gradU (aC S) Uc A (q.1, q.2.1) q.2.2‖)
        (a := (κ, la, y)) ⟨h0, hκ, hla, hκla⟩
    have hsum : ‖Dcov (pairConfig S q) A (a0 S) κ la y‖ ≤
        ‖(a0 S : ℂ)⁻¹ • (Ad (Uc κ y) (A la (y + unit _ κ)) - A la y)‖ + 8 * ‖z κ y‖ * ‖A la (y + unit _ κ)‖ := by
      linarith only [h1, h2]
    have k1 := mul_le_mul_of_nonneg_left hsum (sq_nonneg (sp S.L S.k j))
    have k2 := mul_le_mul_of_nonneg_left hg (sq_nonneg (sp S.L S.k j))
    -- `a²·8‖𝔷‖‖𝐀‖ ≤ 8(a‖𝔷‖)(a‖𝐀‖) ≤ 8α₁ρ`
    have k3 : sp S.L S.k j * ‖z κ y‖ ≤ α₁ := (mul_le_mul_of_nonneg_left (pz κ y hb) hsj.le).trans hq.form_sup
    have k4 := mul_le_mul k3 (pA la _ hb2) (by positivity) hα₁0
    have e5 : sp S.L S.k j ^ 2 * (8 * ‖z κ y‖ * ‖A la (y + unit _ κ)‖) =
        8 * ((sp S.L S.k j * ‖z κ y‖) * (sp S.L S.k j * ‖A la (y + unit _ κ)‖)) := by ring
    have e6 : sp S.L S.k j ^ 2 * (‖(a0 S : ℂ)⁻¹ • (Ad (Uc κ y) (A la (y + unit _ κ)) - A la y)‖ +
        8 * ‖z κ y‖ * ‖A la (y + unit _ κ)‖) = sp S.L S.k j ^ 2 *
          ‖(a0 S : ℂ)⁻¹ • (Ad (Uc κ y) (A la (y + unit _ κ)) - A la y)‖ +
        sp S.L S.k j ^ 2 * (8 * ‖z κ y‖ * ‖A la (y + unit _ κ)‖) := by ring
    have k6 := mul_le_mul_of_nonneg_right hα₁ hρ0
    linarith only [k1, k2, k4, e5, e6, hA2, k6, hρ0]
  exact hD

/-- **The plaquettes of the moved pair**: `|(e^{ia₀𝐀}𝐔)(∂p) − id| ≤ (α₀ + 10ρ)(a₀/a_j)²` at the plaquettes of `X`. -/
theorem moved_pair_plaquettes (hG : G.LieInput) {Q : PairSetting hG S} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (hq : PairConditions Q j X α₀ α₁ γ₀ q U A') (A : Form1 N (SequenceAverages.N0 S)) {ρ : ℝ}
    (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1) (hρs : ρ ≤ 1 / 512) :
    ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq (move (pairConfig S q) A (a0 S)) μ ν x : Mat) - 1) ≤ (α₀ + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 := by
  intro μ ν x hne hP
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  set Uc := supportedConfigValue S (fineSet S X) U with hUc
  set z := formValue S X A' with hz
  have hnz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  -- the bonds of `X`: `𝐔 = e^{ia₀𝔷}U`, `U ∈ G`, `a₀‖𝔷‖ ≤ 1/32`, `a_j‖𝐀‖ ≤ ρ`
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ →
      pairConfig S q κ y = expU ((Complex.I * aC S) • z κ y) * Uc κ y := fun κ y hy => by
    show supportedConfigValue S (fineSet S X) q.1 κ y = _
    rw [configValue_on S q.1 hy, hUc, configValue_on S U hy, hz, formValue_on S A' hy]
    exact hq.rep _
  have hG' : ∀ κ y, Uc κ y ∈ G.carrier := fun κ y => by
    rw [hUc]; unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have pz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖z κ y‖ ≤ sup1On S X z := fun κ y hy =>
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖z q.1 q.2‖) (a := (κ, y)) hy
  have pA : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → sp S.L S.k j * ‖A κ y‖ ≤ ρ := fun κ y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖A q.1 q.2‖) (a := (κ, y)) hy) hsj.le).trans hA1
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖z κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h1 := mul_le_mul haj (pz κ y hy) (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  have hAd : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ∀ W : Mat, ‖Ad (pairConfig S q κ y) W‖ ≤ 2 * ‖W‖ :=
    fun κ y hy W => by rw [hrep κ y hy]; exact Ad_moved_le ha (sz κ y hy) (hG' κ y) W
  -- `a_j²‖D_{𝐔}𝐀‖ ≤ ρ + 8α₁ρ ≤ 2ρ` at the components with cells in `X`
  have hD := grad_moved_le S hG hq A hA1 hA2 hα₁
  have hPνμ : PlaqIn (fineSet S X) ν μ x := by
    obtain ⟨h0, hμ, hν, hμν⟩ := hP
    exact ⟨h0, hν, hμ, by rwa [add_right_comm]⟩
  obtain ⟨h0, hμ, hν, hμν⟩ := hP
  have hνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
  have hplaq := (moved_plaquette_cfg hN (pairConfig S q) A μ ν x ha haj hα₀ hρ0 (hAd μ x ⟨h0, hμ⟩)
    (hAd ν x ⟨h0, hν⟩) (hq.plaq_bound μ ν x hne ⟨h0, hμ, hν, hμν⟩) (pA μ x ⟨h0, hμ⟩) (pA ν _ ⟨hμ, hμν⟩)
    (pA μ _ ⟨hν, hνμ⟩) (pA ν x ⟨h0, hν⟩) (hD μ ν x ⟨h0, hμ, hν, hμν⟩) (hD ν μ x hPνμ) hsm hρs).2
  have hP0 := hq.plaq_bound μ ν x hne ⟨h0, hμ, hν, hμν⟩
  have htri := hs_add_le ((plaq (move (pairConfig S q) A (a0 S)) μ ν x : Mat) - (plaq (pairConfig S q) μ ν x : Mat))
    ((plaq (pairConfig S q) μ ν x : Mat) - 1)
  rw [sub_add_sub_cancel] at htri
  have hhs := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N))
    ((plaq (move (pairConfig S q) A (a0 S)) μ ν x : Mat) - (plaq (pairConfig S q) μ ν x : Mat))
  have e : (α₀ + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 =
      α₀ * (a0 S / sp S.L S.k j) ^ 2 + 10 * ρ * (a0 S / sp S.L S.k j) ^ 2 := by ring
  linarith only [htri, hhs, hplaq, hP0, e]

end RetainedSmallField
end CoreLean

end
