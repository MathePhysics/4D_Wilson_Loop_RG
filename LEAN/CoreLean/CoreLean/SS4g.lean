module

public import CoreLean.SS4d
public import CoreLean.SS4f

@[expose] public section

/-! # `prop:space-stability`, SS4g: the second entry of the moved pair

Proof of `prop:space-stability`(i), "The second entry": "forms of the second entry of the moved pair are `K + K'`,
`ψ + ψ'`, and the form `p'` below. At the interior bonds `𝐉' = D^*_U(K + K') + D_U(ψ + ψ') + p'`,
`p' ≔ p + (D^*_𝐔 − D^*_U)K' + (D_𝐔 − D_U)ψ' + 𝐅(𝐔, 𝐀)` [...] the five numbers `eq:local-divergence-size` of `K + K'`
and `ψ + ψ'` are at most `γ₀ + 3ρ`. In `p'`, the second term [...] is at most `24‖𝔷‖_∞‖K'‖_∞`, the third is at most
`8‖𝔷‖_∞‖ψ'‖_∞` [...] Altogether `a³‖p'‖_∞ ≤ γ₀ + (80α₁ + 3C₈)ρ ≤ γ₀ + (1 + 3C₈)ρ`, and the second entry of the moved
pair is of the size `γ₀ + C₂₂ρ` with respect to `U`." Here `C₂₂ = 13 + 3·1024N`; the remainder bound obtained has the
constant `3·512N`.
* `pMoved`, `ds2_moved_le`, `pprime_sup`, `moved_second_size`. -/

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

/-- The form `p' = p + (D^*_𝐔 − D^*_U)K' + (D_𝐔 − D_U)ψ' + 𝐅(𝐔, 𝐀)`, `K' = D_𝐔𝐀`. -/
def pMoved (hG : G.LieInput) (U Uc : Config N (SequenceAverages.N0 S)) (p A : Form1 N (SequenceAverages.N0 S))
    (ψ' : Form0 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => p μ x + (Ds2 (aC S) U (D1 (aC S) U A) μ x - Ds2 (aC S) Uc (D1 (aC S) U A) μ x) +
    (D0 (aC S) U ψ' μ x - D0 (aC S) Uc ψ' μ x) + Fcur S hG U A μ x

/-- **`‖(D^*_𝐔 − D^*_U)F‖ ≤ 24‖𝔷‖_∞‖F‖_∞`** at an interior bond of `X`. -/
theorem ds2_moved_le (U Uc : Config N (SequenceAverages.N0 S)) (z : Form1 N (SequenceAverages.N0 S))
    {X : Set (Tor (ellT S.L S.mT))} (hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ →
      U κ y = expU ((Complex.I * aC S) • z κ y) * Uc κ y)
    (hUG : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → Uc κ y ∈ G.carrier)
    (sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖z κ y‖ ≤ 1 / 32)
    (F : Form2 N (SequenceAverages.N0 S)) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hI : IsInteriorBond S (fineSet S X) μ x) :
    ‖Ds2 (aC S) U F μ x - Ds2 (aC S) Uc F μ x‖ ≤ 24 * (sup1On S X z * sup2On S X F) := by
  have ha := a0_pos S
  have hz0 : 0 ≤ sup1On S X z := supOn_nonneg fun _ => norm_nonneg _
  have hF0 : 0 ≤ sup2On S X F := supOn_nonneg fun _ => norm_nonneg _
  have e : Ds2 (aC S) U F μ x - Ds2 (aC S) Uc F μ x = ∑ ν, if ν ≠ μ then
      (Dbw (aC S) U ν (F ν μ) x - Dbw (aC S) Uc ν (F ν μ) x) else 0 := by
    simp only [Ds2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs <;> simp
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ ν, ‖(if ν ≠ μ then (Dbw (aC S) U ν (F ν μ) x - Dbw (aC S) Uc ν (F ν μ) x) else 0)‖ ≤
      if ν ≠ μ then 8 * (sup1On S X z * sup2On S X F) else 0 := by
    intro ν
    split_ifs with hν
    · obtain ⟨h0, h1, h2, h3⟩ := (hI.2 ν hν).2
      have h2' : x - unit _ ν + unit _ ν ∈ fineSet S X := h2
      have hb : x - unit _ ν ∈ bondsOf (fineSet S X) ν := ⟨h0, h2'⟩
      have hP : ν ≠ μ ∧ PlaqIn (fineSet S X) ν μ (x - unit _ ν) :=
        ⟨hν, ⟨h0, h2', h1, by rw [add_right_comm]; exact h3⟩⟩
      have hv : ∀ V : Config N (SequenceAverages.N0 S), V.val ⟨x, ν, false⟩ = (V ν (x - unit _ ν))⁻¹ :=
        fun V => by simp [Config.val]
      have eD : Dbw (aC S) U ν (F ν μ) x - Dbw (aC S) Uc ν (F ν μ) x =
          (a0 S : ℂ)⁻¹ • (Ad ((expU ((Complex.I * (a0 S : ℂ)) • z ν (x - unit _ ν)) * Uc ν (x - unit _ ν))⁻¹)
            (F ν μ (x - unit _ ν)) - F ν μ x) -
          (a0 S : ℂ)⁻¹ • (Ad (Uc ν (x - unit _ ν))⁻¹ (F ν μ (x - unit _ ν)) - F ν μ x) := by
        simp only [Dbw, hv]; rw [hrep ν _ hb]
      rw [eD]
      have h4 := dbw_moved_le ha (sz ν _ hb) (hUG ν _ hb) (F ν μ (x - unit _ ν)) (F ν μ x)
      have pz : ‖z ν (x - unit _ ν)‖ ≤ sup1On S X z :=
        le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
          (f := fun q => ‖z q.1 q.2‖) (a := (ν, x - unit _ ν)) hb
      have pF : ‖F ν μ (x - unit _ ν)‖ ≤ sup2On S X F :=
        le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
          q.1 ≠ q.2.1 ∧ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2) (f := fun q => ‖F q.1 q.2.1 q.2.2‖)
          (a := (ν, μ, x - unit _ ν)) hP
      have k := mul_le_mul pz pF (norm_nonneg _) hz0
      have e5 : 8 * ‖z ν (x - unit _ ν)‖ * ‖F ν μ (x - unit _ ν)‖ =
          8 * (‖z ν (x - unit _ ν)‖ * ‖F ν μ (x - unit _ ν)‖) := by ring
      linarith only [h4, k, e5]
    · simp
  refine (Finset.sum_le_sum fun ν _ => hterm ν).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Finset.filter_ne' Finset.univ μ,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith only [mul_nonneg hz0 hF0]

/-- **`a³‖p'‖_∞ ≤ γ₀ + (1 + 3C₈)ρ`** (with the constant `512N` of `current_remainder` for `C₈`). -/
theorem pprime_sup (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (hq : PairConditions Q j X α₀ α₁ γ₀ q U A')
    (p : Form1 N (SequenceAverages.N0 S)) (hp : sp S.L S.k j ^ 3 * supInteriorOn S X p ≤ γ₀)
    (A : Form1 N (SequenceAverages.N0 S)) (hAl : ∀ μ x, A μ x ∈ G.lieC) (ψ' : Form0 N (SequenceAverages.N0 S))
    {ρ : ℝ} (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hψ1 : sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ)
    (hK' : sp S.L S.k j ^ 2 * sup2On S X (D1 (aC S) (pairConfig S q) A) ≤ 3 * ρ)
    (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) :
    sp S.L S.k j ^ 3 * supInteriorOn S X
      (pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) U) p A ψ') ≤
      γ₀ + (1 + 3 * (512 * N)) * ρ := by
  have ha := a0_pos S
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hs3 : 0 < sp S.L S.k j ^ 3 := by positivity
  have haj : a0 S ≤ sp S.L S.k j := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact_mod_cast S.Lpos | omega
  have hnz0 : 0 ≤ sup1On S X (formValue S X A') := supOn_nonneg fun _ => norm_nonneg _
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hψ0 : 0 ≤ sup0On S X ψ' := supOn_nonneg fun _ => norm_nonneg _
  have hK0 : 0 ≤ sup2On S X (D1 (aC S) (pairConfig S q) A) := supOn_nonneg fun _ => norm_nonneg _
  have hp0 : 0 ≤ supInteriorOn S X p := supOn_nonneg fun _ => norm_nonneg _
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  have hα₁0 : 0 ≤ α₁ := le_trans (mul_nonneg hsj.le hnz0) hq.form_sup
  have hγ0 : 0 ≤ γ₀ := le_trans (mul_nonneg hs3.le hp0) hp
  have hrep : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → pairConfig S q κ y =
      expU ((Complex.I * aC S) • formValue S X A' κ y) * supportedConfigValue S (fineSet S X) U κ y :=
    fun κ y hy => by
      show supportedConfigValue S (fineSet S X) q.1 κ y = _
      rw [configValue_on S q.1 hy, configValue_on S U hy, formValue_on S A' hy]
      exact hq.rep _
  have hUG : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → supportedConfigValue S (fineSet S X) U κ y ∈ G.carrier :=
    fun κ y hy => by rw [configValue_on S U hy]; exact hq.real_mem _
  have pz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ‖formValue S X A' κ y‖ ≤ sup1On S X (formValue S X A') :=
    fun κ y hy => le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X) q.1)
      (f := fun q => ‖formValue S X A' q.1 q.2‖) (a := (κ, y)) hy
  have sz : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → a0 S * ‖formValue S X A' κ y‖ ≤ 1 / 32 := fun κ y hy => by
    have h1 := mul_le_mul haj (pz κ y hy) (norm_nonneg _) hsj.le
    linarith only [h1, hq.form_sup, hα₁]
  -- the bound at an interior bond
  have hpt : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      sp S.L S.k j ^ 3 * ‖pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) U) p A ψ' μ x‖ ≤
        γ₀ + (1 + 3 * (512 * N)) * ρ := by
    intro μ x hI
    have pp : ‖p μ x‖ ≤ supInteriorOn S X p :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => IsInteriorBond S (fineSet S X) q.1 q.2)
        (f := fun q => ‖p q.1 q.2‖) (a := (μ, x)) hI
    have hds := ds2_moved_le S (pairConfig S q) (supportedConfigValue S (fineSet S X) U) (formValue S X A')
      hrep hUG sz (D1 (aC S) (pairConfig S q) A) hI
    -- `(D_𝐔 − D_U)ψ'`
    have hb : x ∈ bondsOf (fineSet S X) μ := hI.1
    have eD : D0 (aC S) (pairConfig S q) ψ' μ x - D0 (aC S) (supportedConfigValue S (fineSet S X) U) ψ' μ x =
        (a0 S : ℂ)⁻¹ • (Ad (expU ((Complex.I * (a0 S : ℂ)) • formValue S X A' μ x) *
          supportedConfigValue S (fineSet S X) U μ x) (ψ' (x + unit _ μ)) - ψ' x) -
        (a0 S : ℂ)⁻¹ • (Ad (supportedConfigValue S (fineSet S X) U μ x) (ψ' (x + unit _ μ)) - ψ' x) := by
      simp only [D0, Dfw]; rw [hrep μ x hb]
    have hd0 := dcov_moved_le ha (sz μ x hb) (hUG μ x hb) (ψ' (x + unit _ μ)) (ψ' x)
    rw [← eD] at hd0
    have pψ : ‖ψ' (x + unit _ μ)‖ ≤ sup0On S X ψ' :=
      le_supOn (P := fun y : Site (SequenceAverages.N0 S) => y ∈ fineSet S X) (f := fun y => ‖ψ' y‖)
        (a := x + unit _ μ) hb.2
    have hF := Fcur_bound S hG hComplex hq A hAl hA1 hA2 hα₀ hsm hα₁ hρs hI
    -- the triangle inequality
    simp only [pMoved]
    generalize Ds2 (aC S) (pairConfig S q) (D1 (aC S) (pairConfig S q) A) μ x -
      Ds2 (aC S) (supportedConfigValue S (fineSet S X) U) (D1 (aC S) (pairConfig S q) A) μ x = d1 at hds ⊢
    generalize D0 (aC S) (pairConfig S q) ψ' μ x - D0 (aC S) (supportedConfigValue S (fineSet S X) U) ψ' μ x =
      d2 at hd0 ⊢
    generalize Fcur S hG (pairConfig S q) A μ x = f at hF ⊢
    have n1 := norm_add_le (p μ x + d1 + d2) f
    have n2 := norm_add_le (p μ x + d1) d2
    have n3 := norm_add_le (p μ x) d1
    have hsum : ‖p μ x + d1 + d2 + f‖ ≤ ‖p μ x‖ + ‖d1‖ + ‖d2‖ + ‖f‖ := by linarith only [n1, n2, n3]
    have m := mul_le_mul_of_nonneg_left hsum hs3.le
    rw [mul_add, mul_add, mul_add] at m
    have k1 := mul_le_mul_of_nonneg_left pp hs3.le
    have k2 := mul_le_mul_of_nonneg_left hds hs3.le
    have e2 : sp S.L S.k j ^ 3 * (24 * (sup1On S X (formValue S X A') * sup2On S X (D1 (aC S) (pairConfig S q) A))) =
        24 * ((sp S.L S.k j * sup1On S X (formValue S X A')) *
          (sp S.L S.k j ^ 2 * sup2On S X (D1 (aC S) (pairConfig S q) A))) := by ring
    have k2' := mul_le_mul hq.form_sup hK' (by positivity) hα₁0
    have k3 := mul_le_mul_of_nonneg_left hd0 hs3.le
    have k3a := mul_le_mul_of_nonneg_left (pz μ x hb) hsj.le
    have k3b := mul_le_mul_of_nonneg_left pψ (sq_nonneg (sp S.L S.k j))
    have k3c := mul_le_mul (k3a.trans hq.form_sup) (k3b.trans hψ1) (by positivity) hα₁0
    have e3 : sp S.L S.k j ^ 3 * (8 * ‖formValue S X A' μ x‖ * ‖ψ' (x + unit _ μ)‖) =
        8 * ((sp S.L S.k j * ‖formValue S X A' μ x‖) * (sp S.L S.k j ^ 2 * ‖ψ' (x + unit _ μ)‖)) := by ring
    have k4 := mul_le_mul_of_nonneg_right hα₁ hρ0
    have e5 : (1 + 3 * (512 * (N : ℝ))) * ρ = ρ + 3 * (512 * N) * ρ := by ring
    linarith only [m, k1, hp, k2, e2, k2', k3, k3c, e3, hF, k4, e5, hρ0, hα₁0]
  have hH0 : 0 ≤ (γ₀ + (1 + 3 * (512 * N)) * ρ) / sp S.L S.k j ^ 3 := by positivity
  have hb : supInteriorOn S X (pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) U) p A ψ') ≤
      (γ₀ + (1 + 3 * (512 * N)) * ρ) / sp S.L S.k j ^ 3 :=
    (supOn_le_iff hH0).2 fun r hr => by
      rw [le_div_iff₀ hs3, mul_comm]; exact hpt r.1 r.2 hr
  have := mul_le_mul_of_nonneg_left hb hs3.le
  rwa [mul_div_cancel₀ _ hs3.ne'] at this

/-- **The second entry of the moved pair is of the size `γ₀ + C₂₂ρ`** at scale `j` on `X` with respect to `U`, with
the forms `K + K'`, `ψ + ψ'`, `p'`. -/
theorem moved_second_size (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) {Q : PairSetting hG S} {j : ℕ}
    (hjk : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat} (hq : PairConditions Q j X α₀ α₁ γ₀ q U A')
    (A : Form1 N (SequenceAverages.N0 S)) (hAl : ∀ μ x, A μ x ∈ G.lieC) (ψ' : Form0 N (SequenceAverages.N0 S))
    (hψl : ∀ y, ψ' y ∈ G.lieC) {ρ : ℝ} (hA1 : sp S.L S.k j * sup1On S X A ≤ ρ)
    (hA2 : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ)
    (hA3 : sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ)
    (hψ1 : sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ)
    (hψ2 : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ' ≤ ρ)
    (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1)
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) :
    IsOfSize S hG Q.βd X (supportedConfigValue S (fineSet S X) U) j (γ₀ + (13 + 3 * (1024 * N)) * ρ)
      (movedSecond S hG (pairConfig S q) (formValue S X q.2) A ψ') := by
  obtain ⟨hγ0, K, ψ, p, hD⟩ := hq.second_size
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hnA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hρ0 : 0 ≤ ρ := le_trans (mul_nonneg hsj.le hnA0) hA1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hΓ3 : γ₀ + 3 * ρ ≤ γ₀ + (13 + 3 * (1024 * N)) * ρ := by nlinarith
  have hΓ1 : γ₀ + ρ ≤ γ₀ + (13 + 3 * (1024 * N)) * ρ := by nlinarith
  have hΓp : γ₀ + (1 + 3 * (512 * N)) * ρ ≤ γ₀ + (13 + 3 * (1024 * N)) * ρ := by nlinarith
  have hKs := Kprime_sup S hG hq A hA1 hA2 hα₁
  have hKh := Kprime_holder S hG hjk hq A hA1 hA2 hA3 hα₀ hsm hα₁
  have hpp := pprime_sup S hG hComplex hq p hD.p_sup A hAl ψ' hA1 hA2 hψ1 hKs hα₀ hsm hα₁ hρs
  have hUc := pairConfig_complexified S hG hComplex hq
  have hUr : ∀ μ x, supportedConfigValue S (fineSet S X) U μ x ∈ G.complexified := fun μ x => by
    apply hComplex; unfold supportedConfigValue
    split_ifs
    · exact hq.real_mem _
    · exact G.carrier.one_mem
  have hK'l : ∀ μ ν x, D1 (aC S) (pairConfig S q) A μ ν x ∈ G.lieC := D1_mem (aC S) hG hUc hAl
  have hD0l : ∀ (V : Config N (SequenceAverages.N0 S)), (∀ μ x, V μ x ∈ G.complexified) →
      ∀ μ x, D0 (aC S) V ψ' μ x ∈ G.lieC := fun V hV μ x =>
    (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hV μ x) (hψl _)) (hψl _))
  have hmovc : ∀ μ x, expMul (aC S) A (pairConfig S q) μ x ∈ G.complexified := fun μ x =>
    G.complexified.mul_mem (Subgroup.subset_closure ⟨aC S • A μ x, (G.lieCSubmodule hG).smul_mem _ (hAl μ x),
      by rw [mul_smul]⟩) (hUc μ x)
  refine ⟨by nlinarith, K + D1 (aC S) (pairConfig S q) A, ψ + ψ',
    pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) U) p A ψ', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun μ ν x hne hP => (G.lieCSubmodule hG).add_mem (hD.K_mem μ ν x hne hP) (hK'l μ ν x)
  · exact fun x hx => (G.lieCSubmodule hG).add_mem (hD.ψ_mem x hx) (hψl x)
  · intro μ x hI
    have h1 := (G.lieCSubmodule hG).sub_mem (Ds2_mem (aC S) hG hUc hK'l μ x) (Ds2_mem (aC S) hG hUr hK'l μ x)
    have h2 := (G.lieCSubmodule hG).sub_mem (hD0l _ hUc μ x) (hD0l _ hUr μ x)
    have h3 : Fcur S hG (pairConfig S q) A μ x ∈ G.lieC :=
      (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).sub_mem (current_mem (aC S) hG hmovc μ x)
        (current_mem (aC S) hG hUc μ x)) (Ds2_mem (aC S) hG hUc hK'l μ x)
    exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
      (hD.p_mem μ x hI) h1) h2) h3
  · intro μ x hI
    have hadd : Ds2 (aC S) (supportedConfigValue S (fineSet S X) U) (K + D1 (aC S) (pairConfig S q) A) μ x =
        Ds2 (aC S) (supportedConfigValue S (fineSet S X) U) K μ x +
          Ds2 (aC S) (supportedConfigValue S (fineSet S X) U) (D1 (aC S) (pairConfig S q) A) μ x := by
      have := congrFun (congrFun (Ds2_add_smul (aC S) (supportedConfigValue S (fineSet S X) U) K
        (D1 (aC S) (pairConfig S q) A) 1) μ) x
      simpa using this
    simp only [movedSecond, pMoved]
    rw [hD.eq μ x hI, hadd, D0_add]
    abel
  · have h := supOn_add_le (P := fun r : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      r.1 ≠ r.2.1 ∧ PlaqIn (fineSet S X) r.1 r.2.1 r.2.2) (fun r => K r.1 r.2.1 r.2.2)
      (fun r => D1 (aC S) (pairConfig S q) A r.1 r.2.1 r.2.2)
    have m := mul_le_mul_of_nonneg_left h (sq_nonneg (sp S.L S.k j))
    show sp S.L S.k j ^ 2 * sup2On S X (K + D1 (aC S) (pairConfig S q) A) ≤ _
    have e : sp S.L S.k j ^ 2 * (sup2On S X K + sup2On S X (D1 (aC S) (pairConfig S q) A)) =
        sp S.L S.k j ^ 2 * sup2On S X K + sp S.L S.k j ^ 2 * sup2On S X (D1 (aC S) (pairConfig S q) A) := by ring
    have m' : sp S.L S.k j ^ 2 * sup2On S X (K + D1 (aC S) (pairConfig S q) A) ≤
        sp S.L S.k j ^ 2 * (sup2On S X K + sup2On S X (D1 (aC S) (pairConfig S q) A)) := m
    linarith only [m', e, hD.K_sup, hKs, hΓ3]
  · have h := holderNormOn_add_le (L := S.L) (j := j) (U := supportedConfigValue S (fineSet S X) U) (β := Q.βd)
      (f := fun r : Fin 4 × Fin 4 => K r.1 r.2) (g := fun r : Fin 4 × Fin 4 => D1 (aC S) (pairConfig S q) A r.1 r.2)
      (P := fun r x x' => r.1 ≠ r.2 ∧ pairBox S (squareOffsets r.1 r.2) (squareOffsets_nonempty _ _) x x' ⊆ X)
    have m' : sp S.L S.k j ^ 2 * holder2On S X j (supportedConfigValue S (fineSet S X) U) Q.βd
        (K + D1 (aC S) (pairConfig S q) A) ≤ sp S.L S.k j ^ 2 *
          (holder2On S X j (supportedConfigValue S (fineSet S X) U) Q.βd K +
            holder2On S X j (supportedConfigValue S (fineSet S X) U) Q.βd (D1 (aC S) (pairConfig S q) A)) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m'
    linarith only [m', hD.K_holder, hKh, hΓ3]
  · have h := supOn_add_le (P := fun y : Site (SequenceAverages.N0 S) => y ∈ fineSet S X) ψ ψ'
    have m' : sp S.L S.k j ^ 2 * sup0On S X (ψ + ψ') ≤ sp S.L S.k j ^ 2 * (sup0On S X ψ + sup0On S X ψ') :=
      mul_le_mul_of_nonneg_left h (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m'
    linarith only [m', hD.ψ_sup, hψ1, hΓ1]
  · have h := holderNormOn_add_le (L := S.L) (j := j) (U := supportedConfigValue S (fineSet S X) U) (β := Q.βd)
      (f := fun _ : Unit => ψ) (g := fun _ : Unit => ψ')
      (P := fun _ x x' => pairBox S siteOffsets siteOffsets_nonempty x x' ⊆ X)
    have m' : sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd (ψ + ψ') ≤
        sp S.L S.k j ^ 2 * (holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ +
          holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ') :=
      mul_le_mul_of_nonneg_left h (sq_nonneg (sp S.L S.k j))
    rw [mul_add] at m'
    linarith only [m', hD.ψ_holder, hψ2, hΓ1]
  · linarith only [hpp, hΓp]
  · intro μ ν x hne hP
    have h1 : D1 (aC S) (pairConfig S q) A ν μ x = -D1 (aC S) (pairConfig S q) A μ ν x := (neg_sub _ _).symm
    show K ν μ x + D1 (aC S) (pairConfig S q) A ν μ x = -(K μ ν x + D1 (aC S) (pairConfig S q) A μ ν x)
    rw [hD.K_skew μ ν x hne hP, h1, neg_add]

end RetainedSmallField
end CoreLean

end
