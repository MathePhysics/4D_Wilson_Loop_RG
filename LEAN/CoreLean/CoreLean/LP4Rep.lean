module

public import CoreLean.LP4a
public import CoreLean.LP4y

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4Rep: the representative of `𝔘^c_l(□₀)`

Let `X ⊂ W` lie in `Ω_l`, `𝐔 = e^{ia₀H}U₀` with `U₀` a gauge field and `H` with values in `𝔤^c`, with the bounds of
(i) with a constant `C` on `W` (the plaquettes of `U₀` and `𝐔`, the current of `𝐔`, and `H` with its covariant
gradient), the hypotheses of the derived minimiser of `X`, and the derived minimiser equal to `𝐔^g` on the bonds of `X`
with `g ∈ G^c`, `‖Ad_g Z‖ ≤ 2‖Z‖`. If `√N C ≤ C_dl`, the restriction of `(𝐔, J(𝐔))` to `X` with the real part `U₀` and
the form `H` is a representative of `𝔘^c_l(X; 2C_dl(α₀ + α₁), C_dlα₁)` (`def:cube-gauge`): conditions (i)–(iii) of
`def:pair-space` from LP4a (the units of `X` are at least `a_l`), and the bounds of the derived minimiser on `X^{∼−2}`
from `gauge_bounds_tildeNeg`.
* `moveC_mem_complexified`, `derivedMinimiser_restrict`, `cube_pair_rep`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem moveC_mem_complexified (hComplex : G.carrier ≤ G.complexified) {n : ℕ}
    (U₀ : Config N n) (hU₀ : LatticeKappa.IsGField G U₀) (A : Form1 N n) (hA : ∀ μ x, A μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site n) : AverageHolo.moveC U₀ A μ x ∈ G.complexified :=
  G.complexified.mul_mem (Subgroup.subset_closure ⟨A μ x, hA μ x, rfl⟩) (hComplex (hU₀ μ x))

/-- The derived minimiser reads its arguments on the bonds of `X` only. -/
theorem derivedMinimiser_restrict {hG : G.LieInput} (S : SeqDom) (P : DerivedConstants hG S.L) (mc n : ℕ)
    (hn : n ≤ S.k) (hmc : mc ≤ S.mT) (hm : P.m₁ ≤ mc) (X : Set (Tor (ellT S.L S.mT)))
    (U V : Config N (SequenceAverages.N0 S)) :
    derivedMinimiser S hG P mc n hn hmc hm X
        (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
        (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) V)) =
      derivedMinimiser S hG P mc n hn hmc hm X U V := by
  have e : ∀ W : Config N (SequenceAverages.N0 S),
      restrictSupport (derivedReblock S hG P mc n hn hmc hm X) (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X)
        (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) W)) =
      restrictSupport (derivedReblock S hG P mc n hn hmc hm X)
        (SeqDom.ef (derivedReblock S hG P mc n hn hmc hm X) ⁻¹' X) W := fun W => by
    funext b
    exact support_config_value_on S (fineSet S X) W b.val.1 b.val.2 b.property
  unfold derivedMinimiser
  rw [e U, e V]

/-- **The representative of `𝔘^c_l(X)`** (see the module documentation). -/
theorem cube_pair_rep (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (S : SeqDom)
    (Q : PairSetting hG S) {l : ℕ} (hl : l ≤ S.k) (hmM : 1 ≤ S.mM) (X : Set (Tor (ellT S.L S.mT)))
    {W : Set (Site (SequenceAverages.N0 S))} (hXW : fineSet S X ⊆ W) (hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω l)
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀G : LatticeKappa.IsGField G U₀)
    (H : Form1 N (SequenceAverages.N0 S)) (hHl : ∀ μ x, H μ x ∈ G.lieC)
    {C Cdl α₀ α₁ : ℝ} (hC : 0 ≤ C) (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hCdl : Real.sqrt N * C ≤ Cdl)
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn W μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ C * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2 ∧
      hs ((plaq (AverageHolo.moveC U₀ (aC S • H)) μ ν x : Mat) - 1) ≤
        C * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2)
    (hJ : ∀ μ x, x ∈ bondsOf W μ →
      bondUnit S μ x ^ 3 * ‖current (aC S) hG (AverageHolo.moveC U₀ (aC S • H)) μ x‖ ≤ C * (α₀ + α₁))
    (hF : ∀ x ∈ W, ∀ μ ν, vectorBlockSpacing S x * ‖H μ x‖ + vectorBlockSpacing S x ^ 2 *
      ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (H μ (x + unit _ ν)) - H μ x)‖ ≤ C * α₁)
    (hDef : DerivedHypotheses S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le X
      (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀))
      (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (AverageHolo.moveC U₀ (aC S • H)))))
    (g : Site (SequenceAverages.N0 S) → Matˣ) (hgc : ∀ x, g x ∈ G.complexified)
    (hAd : ∀ x (Z : Mat), ‖Ad (g x) Z‖ ≤ 2 * ‖Z‖)
    (hWeq : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le X U₀ (AverageHolo.moveC U₀ (aC S • H)) μ x =
        ((AverageHolo.moveC U₀ (aC S • H)).gauge g) μ x) :
    CubePairRep Q l hl X (2 * Cdl * (α₀ + α₁)) (Cdl * α₁)
      (restrictPair S X (AverageHolo.moveC U₀ (aC S • H)) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • H))))
      (restrictSupport S (fineSet S X) U₀) (restrictForm S X H) := by
  set UY := AverageHolo.moveC U₀ (aC S • H) with hUY
  have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hCC : C ≤ Cdl := (le_mul_of_one_le_left hC hN1).trans hCdl
  have hab : 0 ≤ α₀ + α₁ := add_nonneg hα₀ hα₁
  have hC2 : C * (α₀ + α₁) ≤ 2 * Cdl * (α₀ + α₁) := by
    have : C ≤ 2 * Cdl := hCC.trans (le_mul_of_one_le_left (hC.trans hCC) (by norm_num))
    exact mul_le_mul_of_nonneg_right this hab
  have hc0 : 0 ≤ C * (α₀ + α₁) := mul_nonneg hC hab
  have hUYc : ∀ μ x, UY μ x ∈ G.complexified := fun μ x =>
    moveC_mem_complexified hComplex U₀ hU₀G _ (fun μ' x' => (G.lieCSubmodule hG).smul_mem _ (hHl μ' x')) μ x
  have hJlie : ∀ μ x, current (aC S) hG UY μ x ∈ G.lieC := fun μ x => current_mem (aC S) hG hUYc μ x
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos l
  -- the derived minimiser equals `𝐔^g` on the bonds of `X`
  have hW' : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le X
        (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀))
        (pairConfig S (restrictPair S X UY (current (aC S) hG UY))) μ x = (UY.gauge g) μ x := fun μ x hx => by
    rw [show pairConfig S (restrictPair S X UY (current (aC S) hG UY)) =
      supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) UY) from rfl,
      derivedMinimiser_restrict]
    exact hWeq μ x hx
  set W₀ := derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le X
    (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U₀))
    (pairConfig S (restrictPair S X UY (current (aC S) hG UY))) with hW₀
  obtain ⟨hDP, hDJ⟩ := gauge_bounds_tildeNeg hG S (n := l - 1) (by omega) hmM X W₀ UY g hgc hAd hW'
  refine ⟨fun b => hJlie _ _, fun b => ?_, fun b => hU₀G _ _, fun μ ν x hμν hP => ?_, fun b => hHl _ _, ?_, ?_,
    fun μ ν x hμν hP => ?_, ?_, hDef, fun μ ν x hμν hP => ?_, fun μ x hx => ?_⟩
  · -- `rep`
    show expU (Complex.I • (aC S • H b.val.1 b.val.2)) * U₀ b.val.1 b.val.2 =
      expU ((Complex.I * aC S) • H b.val.1 b.val.2) * U₀ b.val.1 b.val.2
    rw [smul_smul]
  · -- `real_plaq`
    exact (cube_plaq S X hXW hXl U₀ hc0 (fun μ ν x hμν hP => (hPl μ ν x hμν hP).1) μ ν x hμν hP).trans
      (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
  · -- `form_sup`
    refine (cube_form_sup S X hXW hXl H (mul_nonneg hC hα₁) fun x hx μ => ?_).trans
      (mul_le_mul_of_nonneg_right hCC hα₁)
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (vectorBlockSpacing_pos S x).le 2) (norm_nonneg _)))
      (hF x hx μ μ)
  · -- `form_grad`
    refine (cube_form_grad S X hXW hXl U₀ H (mul_nonneg hC hα₁) fun x hx μ ν _ => ?_).trans
      (mul_le_mul_of_nonneg_right hCC hα₁)
    exact le_trans (le_add_of_nonneg_left (mul_nonneg (vectorBlockSpacing_pos S x).le (norm_nonneg _))) (hF x hx μ ν)
  · -- `plaq_bound`
    exact (cube_plaq S X hXW hXl UY hc0 (fun μ ν x hμν hP => (hPl μ ν x hμν hP).2) μ ν x hμν hP).trans
      (mul_le_mul_of_nonneg_right hC2 (sq_nonneg _))
  · -- `second_size`
    exact cube_second_size S X hG Q.βd hXW hXl _ (current (aC S) hG UY)
      (mul_nonneg (mul_nonneg (by norm_num) (hC.trans hCC)) hab) hJlie
      (fun μ x hx => (hJ μ x hx).trans hC2)
  · -- `derived_plaq`
    obtain ⟨hPX, hb⟩ := hDP μ ν x hP
    have hPW : PlaqIn W μ ν x := ⟨hXW hPX.1, hXW hPX.2.1, hXW hPX.2.2.1, hXW hPX.2.2.2⟩
    have hunit : sp S.L S.k l ≤ plaqUnit S μ ν x := plaqUnit_ge_sp S fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · exact hXl _ hPX.1
      · exact hXl _ hPX.2.1
      · exact hXl _ hPX.2.2.1
      · exact hXl _ hPX.2.2.2
    have h1 := (hPl μ ν x hμν hPW).2
    have h2 := sq_ratio_mono S (l := l) (mul_nonneg hC hab) hunit
    calc hs ((plaq W₀ μ ν x : Mat) - 1) ≤ 2 * Real.sqrt N * hs ((plaq UY μ ν x : Mat) - 1) := hb
      _ ≤ 2 * Real.sqrt N * (C * (α₀ + α₁) * (a0 S / sp S.L S.k l) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      _ = 2 * (Real.sqrt N * C) * (α₀ + α₁) * (a0 S / sp S.L S.k l) ^ 2 := by ring
      _ ≤ 2 * Cdl * (α₀ + α₁) * (a0 S / sp S.L S.k l) ^ 2 := by
          gcongr
  · -- `derived_current`
    obtain ⟨hxX, hb⟩ := hDJ μ x hx
    have hunit : sp S.L S.k l ≤ bondUnit S μ x := bondUnit_ge_sp S (hXl _ hxX.1) (hXl _ hxX.2)
    have h1 := hJ μ x ⟨hXW hxX.1, hXW hxX.2⟩
    have hsp3 : sp S.L S.k l ^ 3 ≤ bondUnit S μ x ^ 3 := pow_le_pow_left₀ hsp.le hunit 3
    calc sp S.L S.k l ^ 3 * ‖current (aC S) hG W₀ μ x‖
        ≤ sp S.L S.k l ^ 3 * (2 * ‖current (aC S) hG UY μ x‖) := mul_le_mul_of_nonneg_left hb (pow_nonneg hsp.le 3)
      _ = 2 * (sp S.L S.k l ^ 3 * ‖current (aC S) hG UY μ x‖) := by ring
      _ ≤ 2 * (bondUnit S μ x ^ 3 * ‖current (aC S) hG UY μ x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsp3 (norm_nonneg _)) (by norm_num)
      _ ≤ 2 * (C * (α₀ + α₁)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 2 * Cdl * (α₀ + α₁) := by
          have := mul_le_mul_of_nonneg_right hCC hab
          linarith only [this]


end RetainedSmallField
end CoreLean

end
