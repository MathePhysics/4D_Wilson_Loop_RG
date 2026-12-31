module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.EvaluationPairs

@[expose] public section

/-!
# The explicit conditions on a domain of a finer scale

A pair which satisfies the explicit conditions for a scale `g` on a set `X'` satisfies them for a scale `j ≤ g` on a set `X ⊂ X'`, with
the same gauge field and the same forms, as soon as at every site the bounds of the quantities in the unit of the layer for `g` imply the
bounds in the unit of the layer for `j` (`ExplicitConditions.restrict`). The uses:

* `lem:base-current`(i) (Core, `BALABAN_CORE.tex`) and the corresponding statement on (E1) and (E3) in the proof of `lem:real-point`:
  `ExplicitConditions.restrict_scale`, for `j < g` with the factors `θc_{j,i}`, and for `j = g` with the factors of the hypothesis;
* `lem:deep-restriction`: `ExplicitConditions.deep`, for a pair whose quantities in the one unit `a_m` are at most fixed numbers, on a
  domain in `Ω_j`; the condition (E2) is `LayerGauges.deep`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- **The comparison of the bounds of two scales** at the sites of `X`: a site of the layer `l` for the scale `j` lies in a layer `m ≥ l`
for the scale `g`, and a quantity which carries `k ≥ 1` powers of the unit and is at most `u'_m` in the unit `a_m` is at most `u_l` in the
unit `a_l`. -/
def LayerLe (Ω' Ω : ℕ → Set Torus) (g j : ℕ) (X : Set Torus) (u' u : ℕ → ℝ) : Prop :=
  ∀ x : Fine, S.ef x ∈ X → ∀ l m, InLayer S Ω j l x → InLayer S Ω' g m x → l ≤ m ∧ ∀ k : ℕ, 1 ≤ k → ∀ T : ℝ, 0 ≤ T →
    sp S.L S.k m ^ k * T ≤ u' m → sp S.L S.k l ^ k * T ≤ u l

/-- **The explicit conditions on a smaller set for a lower scale.** -/
theorem ExplicitConditions.restrict {βd : ℝ} (hβ0 : 0 ≤ βd) {Ω' Ω : ℕ → Set Torus} (h0 : Ω' 0 = Set.univ) {g j : ℕ} {X' X : Set Torus}
    (hX : X ⊆ X') {d' d ρ₀' ρ₀ ρ₁' ρ₁ : ℕ → ℝ} {CJ : ℝ} {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms}
    {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd Ω' g X' d' ρ₀' ρ₁' CJ Ub J U A' K ψ p)
    (h₀ : LayerLe Ω' Ω g j X (fun i => d' i * ρ₀' i) fun i => d i * ρ₀ i)
    (h₁ : LayerLe Ω' Ω g j X (fun i => d' i * ρ₁' i) fun i => d i * ρ₁ i)
    (hJ : LayerLe Ω' Ω g j X (fun i => d' i * (ρ₀' i / CJ)) fun i => d i * (ρ₀ i / CJ)) :
    ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p := by
  have ha := a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hfin : fineSet S X ⊆ fineSet S X' := preimage_mono hX
  have hs0 := fun i => Lattices.sp_pos (k := S.k) S.Lpos i
  have hbd : ∀ {μ x}, x ∈ bondsOf (fineSet S X) μ → x ∈ bondsOf (fineSet S X') μ := fun h => ⟨hfin h.1, hfin h.2⟩
  have hpl : ∀ {μ ν x}, PlaqIn (fineSet S X) μ ν x → PlaqIn (fineSet S X') μ ν x := fun h => ⟨hfin h.1, hfin h.2.1, hfin h.2.2.1, hfin h.2.2.2⟩
  have hin : ∀ {μ x}, IsInteriorBond S (fineSet S X) μ x → IsInteriorBond S (fineSet S X') μ x := fun h =>
    ⟨hbd h.1, fun ν hν => ⟨hpl (h.2 ν hν).1, hpl (h.2 ν hν).2⟩⟩
  have hconv : ∀ {i} {T D : ℝ}, T ≤ D * (a0 S / sp S.L S.k i) ^ 2 ↔ sp S.L S.k i ^ 2 * (T / a0 S ^ 2) ≤ D := fun {i T D} => by
    have := hs0 i
    rw [div_pow, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity), le_div_iff₀ (by positivity), mul_comm T]
  have hrp : ∀ {x x' : Fine}, x ≠ x' → ∀ {l m : ℕ}, l ≤ m → ∀ t : ℝ, 0 ≤ t →
      ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ l) ^ (-βd) * t ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ m) ^ (-βd) * t :=
    fun {x x'} hxx {l m} hlm t ht => by
      have hd : (0 : ℝ) < Blocks.d1 x x' := by exact_mod_cast Transports.d1_pos hxx
      have hLl : (0 : ℝ) < (S.L : ℝ) ^ l := pow_pos (by linarith only [hL1]) l
      have hLm : (0 : ℝ) < (S.L : ℝ) ^ m := pow_pos (by linarith only [hL1]) m
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (div_pos hd hLm)
        (div_le_div_of_nonneg_left hd.le hLl (pow_le_pow_right₀ hL1 hlm)) (neg_nonpos.2 hβ0)) ht
  have hw0 : ∀ {x x' : Fine} {l : ℕ} {t : ℝ}, 0 ≤ t → 0 ≤ ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ l) ^ (-βd) * t := fun ht =>
    mul_nonneg (Real.rpow_nonneg (by positivity) _) ht
  have hplq : ∀ {V : Cfg}, (∀ i x, InLayer S Ω' g i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X') μ ν x →
      hs ((plaq V μ ν x : Mat) - 1) ≤ d' i * ρ₀' i * (a0 S / sp S.L S.k i) ^ 2) → ∀ i x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν →
      PlaqIn (fineSet S X) μ ν x → hs ((plaq V μ ν x : Mat) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2 := fun {V} h i x hx μ ν hne hP => by
    obtain ⟨m, hm, -⟩ := exists_inLayer h0 g x
    exact hconv.2 ((h₀ x hP.1 i m hx hm).2 2 (by norm_num) _ (div_nonneg (hs_nonneg _) (by positivity)) (hconv.1 (h m x hm μ ν hne (hpl hP))))
  refine
    { rep := fun μ x hx => hq.rep μ x (hbd hx)
      real_mem := hq.real_mem
      pair_mem := hq.pair_mem
      form_mem := fun μ x hx => hq.form_mem μ x (hbd hx)
      plaq_real := hplq hq.plaq_real
      plaq_pair := hplq hq.plaq_pair
      form_sup := fun i x hx μ hb => ?_
      form_grad := fun i x hx μ ν hP => ?_
      K_mem := fun μ ν x hne hP => hq.K_mem μ ν x hne (hpl hP)
      ψ_mem := fun x hx => hq.ψ_mem x (hfin hx)
      p_mem := fun μ x hI => hq.p_mem μ x (hin hI)
      K_skew := fun μ ν x hne hP => hq.K_skew μ ν x hne (hpl hP)
      second := fun μ x hI => hq.second μ x (hin hI)
      K_sup := fun i x hx μ ν hne hP => ?_
      K_holder := fun i x hx μ ν x' γ hne hbox hxx hd hγ => ?_
      ψ_sup := fun i x hx hxX => ?_
      ψ_holder := fun i x hx x' γ hbox hxx hd hγ => ?_
      p_sup := fun i x hx μ hI => ?_ }
  all_goals obtain ⟨m, hm, -⟩ := exists_inLayer h0 g x
  · have h := (h₁ x hb.1 i m hx hm).2 1 le_rfl _ (norm_nonneg (A' μ x)) (by rw [pow_one]; exact hq.form_sup m x hm μ (hbd hb))
    rwa [pow_one] at h
  · exact (h₁ x hP.1 i m hx hm).2 2 (by norm_num) _ (norm_nonneg _) (hq.form_grad m x hm μ ν (hpl hP))
  · exact (hJ x hP.1 i m hx hm).2 2 (by norm_num) _ (norm_nonneg _) (hq.K_sup m x hm μ ν hne (hpl hP))
  · have hxX : S.ef x ∈ X := hbox (left_mem_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) x x')
    obtain ⟨hlm, h⟩ := hJ x hxX i m hx hm
    exact h 2 (by norm_num) _ (hw0 (norm_nonneg _)) ((mul_le_mul_of_nonneg_left (hrp hxx hlm _ (norm_nonneg _)) (pow_pos (hs0 m) 2).le).trans
      (hq.K_holder m x hm μ ν x' γ hne (hbox.trans hX) hxx (hd.trans (Nat.pow_le_pow_right S.Lpos hlm)) hγ))
  · exact (hJ x hxX i m hx hm).2 2 (by norm_num) _ (norm_nonneg _) (hq.ψ_sup m x hm (hfin hxX))
  · have hxX : S.ef x ∈ X := hbox (left_mem_pairBox S siteOffsets_nonempty (by simp [siteOffsets]) x x')
    obtain ⟨hlm, h⟩ := hJ x hxX i m hx hm
    exact h 2 (by norm_num) _ (hw0 (norm_nonneg _)) ((mul_le_mul_of_nonneg_left (hrp hxx hlm _ (norm_nonneg _)) (pow_pos (hs0 m) 2).le).trans
      (hq.ψ_holder m x hm x' γ (hbox.trans hX) hxx (hd.trans (Nat.pow_le_pow_right S.Lpos hlm)) hγ))
  · exact (hJ x hI.1.1 i m hx hm).2 3 (by norm_num) _ (norm_nonneg _) (hq.p_sup m x hm μ (hin hI))

/-! ### A lower scale with the radii of the construction -/

/-- **A quantity at a site of a higher layer**: in the unit `a_l`, `l < m`, it is at most `r_l/16` if it is at most `r_m` in the unit `a_m`. -/
theorem quantity_lower (hL : 28 ≤ S.L) {l m : ℕ} (hlm : l < m) {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) {k : ℕ} (hk : 1 ≤ k)
    {T : ℝ} (hT0 : 0 ≤ T) (hT : sp S.L S.k m ^ k * T ≤ r m) : sp S.L S.k l ^ k * T ≤ 1 / 16 * r l := by
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  obtain ⟨s, rfl⟩ : ∃ s, m = l + (s + 1) := ⟨m - l - 1, by omega⟩
  have hsl := Lattices.sp_pos (k := S.k) S.Lpos l
  have hq0 : (0 : ℝ) < S.L ^ (s + 1) := by positivity
  have esp : sp S.L S.k (l + (s + 1)) = sp S.L S.k l * (S.L : ℝ) ^ (s + 1) := by simp only [sp]; rw [pow_add]; ring
  have h4 : (S.L : ℝ) ^ (s + 1) ≤ ((S.L : ℝ) ^ (s + 1)) ^ k := le_self_pow₀ (one_le_pow₀ (by linarith only [hL'])) (by omega)
  have h5 : (S.L : ℝ) ^ (s + 1) * (sp S.L S.k l ^ k * T) ≤ r (l + (s + 1)) :=
    (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ((le_of_eq (by rw [esp, mul_pow]; ring)).trans hT)
  have h6 := hgr l _ hlm
  rw [show l + (s + 1) - l = s + 1 by omega] at h6
  have h7 : (12 : ℝ) * 2 ^ (s + 1) ≤ S.L ^ (s + 1) := by
    have a1 : (14 : ℝ) ^ (s + 1) * 2 ^ (s + 1) ≤ S.L ^ (s + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by linarith only [hL']) _
    have a2 : (12 : ℝ) ≤ 14 ^ (s + 1) := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 14) (by omega))
    exact (mul_le_mul_of_nonneg_right a2 (by positivity)).trans a1
  refine le_of_mul_le_mul_left ?_ hq0
  linarith only [h5, h6, mul_le_mul_of_nonneg_right h7 (hr l)]

/-- The factors lie between `1/16` and `1`. -/
theorem StepRadii.IsValid.factor_mem {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (s : PairSize) {l j : ℕ} (hlj : l ≤ j) :
    1 / 16 ≤ ρ.factor s j l ∧ ρ.factor s j l ≤ 1 := by
  have hθ0 : 0 ≤ ρ.θ := by linarith only [hρ.half_le]
  have hβ1 : ρ.β ≤ 1 := by linarith only [hρ.β_le]
  have h1 := (layer_sum_le hρ.half_le hρ.lt_one.le hρ.β_nonneg hρ.β_le hlj le_rfl).2
  have h2 : 0 ≤ ρ.θ * ρ.β / 4 * 2⁻¹ ^ (j - l) := by have := mul_nonneg hθ0 hρ.β_nonneg; positivity
  have h3 : 1 / 16 ≤ ρ.θ * layerFactor ρ.β j l := by linarith only [h1, h2]
  cases s with
  | strict => exact ⟨h3, mul_le_one₀ hρ.lt_one.le (layerFactor_nonneg hβ1 _ _) (layerFactor_le_one hρ.β_nonneg _ _)⟩
  | large =>
    refine ⟨h3.trans (le_add_of_nonneg_right (mul_nonneg (le_min ?_ ?_) (by positivity))), layerFactorPlus_le_one hθ0 hρ.lt_one.le
      hρ.β_nonneg hβ1 _ _⟩
    · have := mul_nonneg hρ.β_nonneg hθ0; positivity
    · exact mul_nonneg (by linarith only [hρ.lt_one]) (by linarith only [hβ1])

/-- The factors of the smaller sets are at most those of the larger ones. -/
theorem StepRadii.IsValid.strict_le {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (s : PairSize) (j l : ℕ) :
    ρ.factor .strict j l ≤ ρ.factor s j l := by
  cases s with
  | strict => exact le_rfl
  | large =>
    refine le_add_of_nonneg_right (mul_nonneg (le_min ?_ ?_) (by positivity))
    · have := mul_nonneg hρ.β_nonneg (show 0 ≤ ρ.θ by linarith only [hρ.half_le]); positivity
    · exact mul_nonneg (by linarith only [hρ.lt_one]) (by linarith only [hρ.β_le])

theorem StepRadii.IsValid.le_large {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (s : PairSize) (j l : ℕ) :
    ρ.factor s j l ≤ ρ.factor .large j l := by
  cases s with
  | strict => exact hρ.strict_le .large j l
  | large => exact le_rfl

/-- The size of a pair for a lower scale: the smaller radii if the scale is strictly lower. -/
def lowerSize (g j : ℕ) (s : PairSize) : PairSize := if j < g then .strict else s

/-- The index of the layer of a site does not increase when the label is replaced by a smaller one of a lower scale. -/
theorem inLayer_le {g j : ℕ} (hjg : j ≤ g) {Ω' Ω : ℕ → Set Torus} (hanti : ∀ i < g, Ω' (i + 1) ⊆ Ω' i) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) {x : Fine}
    {l m : ℕ} (hl : InLayer S Ω j l x) (hm : InLayer S Ω' g m x) : l ≤ m := by
  by_contra hc
  have hsub : ∀ t, m + 1 + t ≤ g → Ω' (m + 1 + t) ⊆ Ω' (m + 1) := fun t => by
    induction t with
    | zero => exact fun _ => subset_rfl
    | succ t ih => exact fun ht => (hanti (m + 1 + t) (by omega)).trans (ih (by omega))
  refine hm.notMem (by have := hl.le; omega) (hsub (l - (m + 1)) (by have := hl.le; omega) ?_)
  rw [show m + 1 + (l - (m + 1)) = l by omega]
  exact hΩ l hl.le hl.mem

/-- The explicit conditions with larger factors. -/
theorem ExplicitConditions.mono {βd : ℝ} (hβ0 : 0 ≤ βd) {Ω : ℕ → Set Torus} (h0 : Ω 0 = Set.univ) {j : ℕ} (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i)
    {X : Set Torus} {d' d ρ₀ ρ₁ : ℕ → ℝ} (hd : ∀ i ≤ j, d' i ≤ d i) (hρ₀ : ∀ i, 0 ≤ ρ₀ i) (hρ₁ : ∀ i, 0 ≤ ρ₁ i) {CJ : ℝ} (hCJ : 0 ≤ CJ)
    {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd Ω j X d' ρ₀ ρ₁ CJ Ub J U A' K ψ p) : ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ Ub J U A' K ψ p := by
  have key : ∀ {t : ℕ → ℝ}, (∀ i, 0 ≤ t i) → LayerLe Ω Ω j j X (fun i => d' i * t i) fun i => d i * t i := fun {t} ht x _ l m hl hm => by
    obtain rfl := (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hl hm).antisymm (inLayer_le le_rfl hanti (fun _ _ => subset_rfl) hm hl)
    exact ⟨le_rfl, fun k _ T _ hT => hT.trans (mul_le_mul_of_nonneg_right (hd l hl.le) (ht l))⟩
  exact hq.restrict hβ0 h0 subset_rfl (key hρ₀) (key hρ₁) (key (t := fun i => ρ₀ i / CJ) fun i => div_nonneg (hρ₀ i) hCJ)

/-- **The factors of two scales `j ≤ g`** at the same layer. -/
theorem StepRadii.IsValid.factor_le_lower {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (s : PairSize) {g j l : ℕ} (hjg : j ≤ g) (hl : l ≤ j) : ρ.factor s g l ≤ ρ.factor (lowerSize g j s) j l := by
  unfold lowerSize
  split_ifs with hj
  · obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    have h1 := (layer_sum_le hρ.half_le hρ.lt_one.le hρ.β_nonneg hρ.β_le hl (show j ≤ n by omega)).1
    have h2 : 0 ≤ ρ.θ * ρ.β / 4 * 2⁻¹ ^ (n - l) := by
      have := mul_nonneg (show 0 ≤ ρ.θ by linarith only [hρ.half_le]) hρ.β_nonneg; positivity
    exact (hρ.le_large s _ _).trans (show layerFactorPlus ρ.θ ρ.β (n + 1) l ≤ ρ.θ * layerFactor ρ.β j l by linarith only [h1, h2])
  · rw [show g = j by omega]

/-- **The comparison of the factors of two scales `j ≤ g`** for nested sequences of domains. -/
theorem layerLe_factor (hL : 28 ≤ S.L) {ρ : StepRadii} (hρ : ρ.IsValid N S.L) (s : PairSize) {g j : ℕ} (hjg : j ≤ g)
    {Ω' Ω : ℕ → Set Torus} (h0 : Ω' 0 = Set.univ) (hanti : ∀ i < g, Ω' (i + 1) ⊆ Ω' i) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i) (X : Set Torus) {r : ℕ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) :
    LayerLe Ω' Ω g j X (fun i => ρ.factor s g i * r i) fun i => ρ.factor (lowerSize g j s) j i * r i := fun x _ l m hl hm => by
  have hlm : l ≤ m := inLayer_le hjg hanti hΩ hl hm
  refine ⟨hlm, fun k hk T hT0 hT => ?_⟩
  rcases hlm.eq_or_lt with rfl | hlt
  · -- the same layer
    exact hT.trans (mul_le_mul_of_nonneg_right (hρ.factor_le_lower s hjg hl.le) (hr l))
  · have h1 := quantity_lower hL hlt hr hgr hk hT0 (hT.trans (mul_le_of_le_one_left (hr m) (hρ.factor_mem s hm.le).2))
    exact h1.trans (mul_le_mul_of_nonneg_right (hρ.factor_mem _ hl.le).1 (hr l))

/-- **The explicit conditions for a lower scale** (`lem:base-current`(i), and the same for (E1) and (E3)): with the radii `θρ` for `j < g`,
and with the radii of the hypothesis for `j = g`. -/
theorem ExplicitConditions.restrict_scale (hL : 28 ≤ S.L) {βd : ℝ} (hβ0 : 0 ≤ βd) {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {s : PairSize}
    {g j : ℕ} (hjg : j ≤ g) {Ω' Ω : ℕ → Set Torus} (h0 : Ω' 0 = Set.univ) (hanti : ∀ i < g, Ω' (i + 1) ⊆ Ω' i) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i)
    {X' X : Set Torus} (hX : X ⊆ X') {Ub : Cfg} {J : Forms} {U : Cfg} {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd Ω' g X' (ρ.factor s g) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J U A' K ψ p) :
    ExplicitConditions S G βd Ω j X (ρ.factor (lowerSize g j s) j) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J U A' K ψ p := by
  have hCJ : 0 < ρ.CJ := by linarith only [hρ.one_le_CJ]
  exact hq.restrict hβ0 h0 hX (layerLe_factor hL hρ s hjg h0 hanti hΩ X hρ.ρ₀_nonneg hρ.growth₀)
    (layerLe_factor hL hρ s hjg h0 hanti hΩ X hρ.ρ₁_nonneg hρ.growth₁)
    (layerLe_factor hL hρ s hjg h0 hanti hΩ X (r := fun i => ρ.ρ₀ i / ρ.CJ) (fun i => div_nonneg (hρ.ρ₀_nonneg i) hCJ.le) fun i g hig => by
      have h1 := div_le_div_of_nonneg_right (hρ.growth₀ i g hig) hCJ.le
      exact h1.trans_eq (mul_div_assoc _ _ _))

/-! ### A domain of a much finer scale -/

/-- **The comparison of the layers on a deep domain** (`lem:deep-restriction`): for a domain in `Ω_j`, a number which is at most `r` in the unit `a_m` of the whole torus is at most `θu_j` in the unit `a_j`, if `r/L^{m-j} ≤ θu_j`. -/
theorem layerLe_deep {ρ : StepRadii} {j m : ℕ} (hjm : j < m) {Ω : ℕ → Set Torus} (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) {X : Set Torus} (hXΩ : X ⊆ Ω j) {r t : ℝ} (hr : 0 ≤ r)
    (hrt : r / (S.L : ℝ) ^ (m - j) ≤ ρ.θ * t) {u : ℕ → ℝ} (hu : u j = t) : LayerLe (fun _ => Set.univ) Ω m j X (fun _ => 1 * r) fun i => ρ.factor .strict j i * u i := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hq0 : (0 : ℝ) < (S.L : ℝ) ^ (m - j) := pow_pos (by linarith only [hL1]) _
  intro x hxX l m' hl hm
  have hm' : m' = m := by
    by_contra hc
    exact hm.notMem (by have := hm.le; omega) (Set.mem_univ _)
  have hlj : l = j := by
    by_contra hc
    have hsub : ∀ t, l + 1 + t ≤ j → Ω (l + 1 + t) ⊆ Ω (l + 1) := fun t => by
      induction t with
      | zero => exact fun _ => subset_rfl
      | succ t ih => exact fun ht => (hanti (l + 1 + t) (by omega)).trans (ih (by omega))
    have hlj : l < j := by have := hl.le; omega
    refine hl.notMem hlj (hsub (j - (l + 1)) (by omega) ?_)
    rw [show l + 1 + (j - (l + 1)) = j by omega]
    exact hXΩ hxX
  subst hm' hlj
  refine ⟨hjm.le, fun k hk T hT0 hT => ?_⟩
  have esp : sp S.L S.k m' = sp S.L S.k l * (S.L : ℝ) ^ (m' - l) := by
    simp only [sp]; rw [show (S.L : ℝ) ^ m' = (S.L : ℝ) ^ l * (S.L : ℝ) ^ (m' - l) by rw [← pow_add]; congr 1; omega]; ring
  have hsl := Lattices.sp_pos (k := S.k) S.Lpos l
  have h4 : (S.L : ℝ) ^ (m' - l) ≤ ((S.L : ℝ) ^ (m' - l)) ^ k := le_self_pow₀ (one_le_pow₀ hL1) (by omega)
  have h5 : (S.L : ℝ) ^ (m' - l) * (sp S.L S.k l ^ k * T) ≤ r :=
    (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ((le_of_eq (by rw [esp, mul_pow]; ring)).trans (hT.trans_eq (one_mul r)))
  show _ ≤ ρ.θ * layerFactor ρ.β l l * u l
  rw [layerFactor_self, mul_one, hu]
  exact ((le_div_iff₀' hq0).2 h5).trans hrt

/-- **`lem:deep-restriction`, (E1), (E3), (E4)**: a pair on `X ⊂ Ω_j` whose quantities in the one unit `a_m`, `m > j`, are at most the fixed
numbers `r̄₀`, `r̄₁`, `r̄₀/C_J` satisfies the conditions for scale `j` with the radii `θρ`, if `L^{-(m-j)}r̄₀ ≤ θρ_{0,j}` and
`L^{-(m-j)}r̄₁ ≤ θρ_{1,j}`. The hypothesis is stated as the explicit conditions for the sequence whose domains are all the torus. -/
theorem ExplicitConditions.deep {βd : ℝ} (hβ0 : 0 ≤ βd) {ρ : StepRadii} (hCJ : 1 ≤ ρ.CJ) {j m : ℕ} (hjm : j < m) {Ω : ℕ → Set Torus}
    (hanti : ∀ i < j, Ω (i + 1) ⊆ Ω i) {X' X : Set Torus} (hX : X ⊆ X') (hXΩ : X ⊆ Ω j) {r₀ r₁ : ℝ} (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (h₀ : r₀ / (S.L : ℝ) ^ (m - j) ≤ ρ.θ * ρ.ρ₀ j) (h₁ : r₁ / (S.L : ℝ) ^ (m - j) ≤ ρ.θ * ρ.ρ₁ j) {Ub : Cfg} {J : Forms} {U : Cfg}
    {A' : Forms} {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)} {p : Forms}
    (hq : ExplicitConditions S G βd (fun _ => Set.univ) m X' (fun _ => 1) (fun _ => r₀) (fun _ => r₁) ρ.CJ Ub J U A' K ψ p) :
    ExplicitConditions S G βd Ω j X (ρ.factor .strict j) ρ.ρ₀ ρ.ρ₁ ρ.CJ Ub J U A' K ψ p := by
  have hCJ0 : 0 < ρ.CJ := by linarith only [hCJ]
  refine hq.restrict hβ0 rfl hX (layerLe_deep hjm hanti hXΩ hr₀ h₀ rfl) (layerLe_deep hjm hanti hXΩ hr₁ h₁ rfl) ?_
  refine layerLe_deep hjm hanti hXΩ (r := r₀ / ρ.CJ) (t := ρ.ρ₀ j / ρ.CJ) (u := fun i => ρ.ρ₀ i / ρ.CJ) (div_nonneg hr₀ hCJ0.le) ?_ rfl
  rw [div_right_comm, mul_div_assoc']
  exact div_le_div_of_nonneg_right h₀ hCJ0.le

omit [NeZero N] in
/-- A gauge on a set in the units of a finer scale. -/
theorem HasGaugeOn.scale {n : ℕ} {a s s' r r' : ℝ} {U : Config N n} {D : Set (Fin 4 → ℤ)} (h : HasGaugeOn G a U D s r) (hs' : 0 < s')
    (hss : s' ≤ s) (hr : s' / s * r ≤ r') : HasGaugeOn G a U D s' r' := by
  obtain ⟨v, A, h₁, h₂⟩ := h
  have hs : 0 < s := hs'.trans_le hss
  have hq0 : 0 ≤ s' / s := (div_pos hs' hs).le
  have hq1 : s' / s ≤ 1 := (div_le_one hs).2 hss
  refine ⟨v, A, fun μ z hz hz' => ⟨(h₁ μ z hz hz').1, (h₁ μ z hz hz').2.1, ?_⟩, fun μ ν z z0 z1 z2 z3 => ?_⟩
  · refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left (h₁ μ z hz hz').2.2 hq0).trans hr)
    field_simp
  · have h3 := h₂ μ ν z z0 z1 z2 z3
    have hr0 : 0 ≤ r := (by positivity : (0 : ℝ) ≤ _).trans h3
    refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg (s' / s))).trans
      ((mul_le_mul_of_nonneg_right (pow_le_of_le_one hq0 hq1 two_ne_zero) hr0).trans hr))
    field_simp

/-- The distance of the images of two points of the covering space. -/
theorem dist_ef_cover_le (S : SeqDom) {z z' : Fin 4 → ℤ} {D : ℕ} (h : ∀ ν, |z ν - z' ν| ≤ D) :
    dist (S.ef (ofs 0 z)) (S.ef (ofs 0 z')) ≤ D * a0 S := by
  rw [WalkFamilies.dist_ef_le_dinf]
  refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
  have h1 : Blocks.dinf (ofs (n := SequenceAverages.N0 S) 0 z) (ofs 0 z') ≤ D := Finset.sup_le fun ν _ => by
    have e : ofs (n := SequenceAverages.N0 S) 0 z ν - ofs 0 z' ν = ((z ν - z' ν : ℤ) : ZMod _) := by
      simp only [ofs, Pi.zero_apply, zero_add]; push_cast; ring
    have h2 := ZMod.natAbs_min_of_le_div_two (SequenceAverages.N0 S) (ofs (n := SequenceAverages.N0 S) 0 z ν - ofs 0 z' ν).valMinAbs
      (z ν - z' ν) (by rw [ZMod.coe_valMinAbs, e]) (ZMod.natAbs_valMinAbs_le _)
    have h3 : (z ν - z' ν).natAbs ≤ D := by have := h ν; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this
    show (ofs (n := SequenceAverages.N0 S) 0 z ν - ofs 0 z' ν).valMinAbs.natAbs ≤ D
    exact h2.trans h3
  exact_mod_cast h1

/-- **A cube of the grid `π_m` around a cube of the grid of a finer scale**: a box with sides of at most `σ` lies in a cube of `10⁴` cubes of
the grid of side `σ`. -/
theorem exists_sized_cover (B : CoverBox) {σ : ℕ} (hσ : 1 ≤ σ) (hB : B.side ≤ σ) :
    ∃ B' : CoverBox, B'.IsSizedCube σ ∧ B'.side = 10 * σ ∧ B.sites ⊆ B'.sites := by
  have hside : (⟨fun ν => (σ : ℤ) * ((B.corner ν + ((σ : ℤ) - 1) / 2) / σ) - ((σ : ℤ) - 1) / 2, fun _ => 10 * σ⟩ : CoverBox).side = 10 * σ :=
    le_antisymm (Finset.sup_le fun _ _ => le_rfl) (Finset.le_sup (f := fun _ : Fin 4 => 10 * σ) (Finset.mem_univ 0))
  refine ⟨_, ⟨fun _ _ => rfl, fun ν => ⟨⟨(B.corner ν + ((σ : ℤ) - 1) / 2) / σ, by ring⟩, ⟨10, by ring⟩⟩, by rw [hside], by rw [hside]; omega⟩,
    hside, fun z hz ν => ?_⟩
  have hσ0 : (0 : ℤ) < σ := by exact_mod_cast hσ
  have h1 := Int.mul_ediv_add_emod (B.corner ν + ((σ : ℤ) - 1) / 2) σ
  have h2 := Int.emod_nonneg (B.corner ν + ((σ : ℤ) - 1) / 2) hσ0.ne'
  have h3 := Int.emod_lt_of_pos (B.corner ν + ((σ : ℤ) - 1) / 2) hσ0
  have h4 : (B.len ν : ℤ) ≤ σ := by exact_mod_cast (B.len_le_side ν).trans hB
  obtain ⟨h5, h6⟩ := hz ν
  show (σ : ℤ) * ((B.corner ν + ((σ : ℤ) - 1) / 2) / σ) - ((σ : ℤ) - 1) / 2 ≤ z ν ∧
    z ν < (σ : ℤ) * ((B.corner ν + ((σ : ℤ) - 1) / 2) / σ) - ((σ : ℤ) - 1) / 2 + ((10 * σ : ℕ) : ℤ)
  push_cast
  constructor <;> linarith only [h1, h2, h3, h4, h5, h6, hσ0]

/-- **`lem:deep-restriction`, (E2)**: if every point within the distance `20Ma_m` of `X` lies in `Ω_m`, and `U` has on the cubes of the
scale `m` in `Ω_m` the gauges with the number `r̄₀`, then it has those of (E2) for the scale `j < m` and `X`, with `θρ_{0,j}`. -/
theorem LayerGauges.deep (hL : 28 ≤ S.L) {Br : ℝ} (hBr : 0 ≤ Br) {j m : ℕ} (hjm : j < m) {Ω : ℕ → Set Torus}
    (hanti : ∀ i < m, Ω (i + 1) ⊆ Ω i) {X' X : Set Torus} (hX : X ⊆ X')
    (hint : ∀ x ∈ X, ∀ z, dist x z ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k m) → z ∈ Ω m) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {r : ℕ → ℝ} (hrj : 0 ≤ r j)
    (h₀ : r₀ / (S.L : ℝ) ^ (m - j) ≤ r j) {U : Cfg}
    (hU : ∀ B : CoverBox, B.IsSizedCube (S.L ^ (S.mM + m)) → (∀ z ∈ B.sites, S.ef (ofs 0 z) ∈ Ω m) →
      HasGaugeOn G (a0 S) U {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X'} (sp S.L S.k m) (B.side * a0 S / sp S.L S.k m * Br * r₀)) :
    LayerGauges S G Br Ω j X r U := by
  have ha := a0_pos S
  have hL' : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hsa : ∀ i, sp S.L S.k i = a0 S * (S.L : ℝ) ^ i := fun i => by simp only [sp, a0]; ring
  have hs0 := fun i => Lattices.sp_pos (k := S.k) S.Lpos i
  have hsub : ∀ {l}, l ≤ m → Ω m ⊆ Ω l := fun {l} hl => by
    obtain ⟨t, rfl⟩ : ∃ t, m = l + t := ⟨m - l, by omega⟩
    clear hU h₀ hint hjm
    induction t with
    | zero => exact subset_rfl
    | succ t ih => exact (hanti (l + t) (by omega)).trans (ih (fun i hi => hanti i (by omega)) (by omega))
  -- a box whose side is at most `20` cubes of a scale `i ≤ m`
  have hdist : ∀ {i : ℕ}, i ≤ m → ∀ {D : ℕ}, D ≤ 20 * S.L ^ (S.mM + i) → (D : ℝ) * a0 S ≤ 20 * ((S.L : ℝ) ^ S.mM * sp S.L S.k m) :=
    fun {i} hi {D} hD => by
      have h1 : (D : ℝ) ≤ 20 * (S.L : ℝ) ^ (S.mM + i) := by exact_mod_cast hD
      have h2 : (S.L : ℝ) ^ (S.mM + i) ≤ (S.L : ℝ) ^ (S.mM + m) := pow_le_pow_right₀ (by linarith only [hL']) (by omega)
      rw [hsa, show (S.L : ℝ) ^ S.mM * (a0 S * (S.L : ℝ) ^ m) = (S.L : ℝ) ^ (S.mM + m) * a0 S by rw [pow_add]; ring, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))) ha.le
  have hbox : ∀ {B : CoverBox} {z z' : Fin 4 → ℤ}, z ∈ B.sites → z' ∈ B.sites → ∀ ν, |z ν - z' ν| ≤ (B.side : ℕ) := fun {B z z'} hz hz' ν => by
    have h1 := hz ν; have h2 := hz' ν
    have h3 : (B.len ν : ℤ) ≤ B.side := by exact_mod_cast B.len_le_side ν
    rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3]
  constructor
  · -- no cube of a class of a lower index meets `X`
    intro i hi B hB
    have hempty : ∀ z, ¬ (z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X) := fun z hz => by
      obtain ⟨hsz, -, z₁, hz₁, hz₂⟩ := hB
      have h1 := hint _ hz.2 (S.ef (ofs 0 z₁)) ((dist_ef_cover_le S (hbox hz.1 hz₁)).trans (hdist (by omega) hsz.2.2.2))
      refine (Finset.mem_sdiff.1 hz₂).2 ?_
      simp only [sitesOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hsub (by omega) h1
    exact ⟨1, 0, fun μ z hz => absurd hz (hempty z), fun μ ν z hz => absurd hz (hempty z)⟩
  · intro B hB hBΩ
    by_cases hne : ∃ z, z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X
    · obtain ⟨z₀, hz₀, hzX⟩ := hne
      have hside : B.side ≤ S.L ^ (S.mM + m) := by
        refine hB.2.2.2.trans ?_
        calc 20 * S.L ^ (S.mM + j) ≤ S.L ^ 1 * S.L ^ (S.mM + j) := by rw [pow_one]; exact Nat.mul_le_mul_right _ (by omega)
          _ = S.L ^ (1 + (S.mM + j)) := (pow_add _ _ _).symm
          _ ≤ S.L ^ (S.mM + m) := Nat.pow_le_pow_right S.Lpos (by omega)
      obtain ⟨B', hB', hs', hBB⟩ := exists_sized_cover B (Nat.one_le_pow _ _ S.Lpos) hside
      have h1 := hU B' hB' fun z hz => hint _ hzX _ ((dist_ef_cover_le S (hbox (hBB hz₀) hz)).trans (hdist le_rfl (by rw [hs']; omega)))
      refine (h1.mono (D' := {z | z ∈ B.sites ∧ S.ef (ofs 0 z) ∈ X}) fun z hz => ⟨hBB hz.1, hX hz.2⟩).scale (hs0 j) ?_ ?_
      · rw [hsa, hsa]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hL']) hjm.le) ha.le
      · have hq0 : (0 : ℝ) < (S.L : ℝ) ^ (m - j) := by positivity
        have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by positivity
        have hLM : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
        have e1 : (S.L : ℝ) ^ m = (S.L : ℝ) ^ j * (S.L : ℝ) ^ (m - j) := by rw [← pow_add]; congr 1; omega
        have e2 : sp S.L S.k j / sp S.L S.k m * (B'.side * a0 S / sp S.L S.k m * Br * r₀) =
            10 * (S.L : ℝ) ^ S.mM * Br * (r₀ / (S.L : ℝ) ^ (m - j)) := by
          rw [hs', hsa, hsa, e1]; push_cast; rw [pow_add, e1]; field_simp
        have e3 : (10 : ℝ) * (S.L : ℝ) ^ S.mM ≤ B.side * a0 S / sp S.L S.k j := by
          rw [hsa, le_div_iff₀ (by positivity)]
          have h2 : (10 : ℝ) * (S.L : ℝ) ^ (S.mM + j) ≤ B.side := by exact_mod_cast hB.2.2.1
          rw [pow_add] at h2
          have h3 := mul_le_mul_of_nonneg_right h2 ha.le
          linarith only [h3]
        rw [e2]
        exact mul_le_mul (mul_le_mul_of_nonneg_right e3 hBr) h₀ (by positivity) (mul_nonneg ((by positivity : (0 : ℝ) ≤ _).trans e3) hBr)
    · exact ⟨1, 0, fun μ z hz => absurd ⟨z, hz⟩ hne, fun μ ν z hz => absurd ⟨z, hz⟩ hne⟩

end CoreLean.WilsonLoop

end
