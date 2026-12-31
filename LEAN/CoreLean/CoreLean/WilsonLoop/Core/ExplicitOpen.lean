module

public import CoreLean.AverageHoloLogRel
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.BaseFormBounds
public import CoreLean.WilsonLoop.Core.EvalPairAgree
public import CoreLean.WilsonLoop.Core.ExplicitConditions
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.NormsContinuous
public import CoreLean.WilsonLoop.GaugeGroup.ComplexifiedLogarithm
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryLogarithm

/-!
# The explicit conditions near a pair which satisfies them with room

Core, `prop:chain-membership`(iii): if a pair satisfies the explicit conditions and the Hölder bound with smaller numbers, then all pairs near it satisfy them, with the same gauge field and with first forms and remainders near those of the pair.

* `ExplicitConditions.eventually_of_family`: the explicit conditions.
* `HasHolderBound.eventually`: the Hölder bound.
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField LatticePaths Transports PairConcrete AverageHolo ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {T : Type*} [TopologicalSpace T] {a₀ : T} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}

/-- A number which is bounded with room at a point is bounded near it. -/
theorem eventually_le_of_lt {f : T → ℝ} {u v : ℝ} (hf : ContinuousAt f a₀) (h : f a₀ ≤ u) (huv : u < v) : ∀ᶠ a in 𝓝 a₀, f a ≤ v :=
  (hf.eventually_lt_const (h.trans_lt huv)).mono fun _ h ↦ h.le

/-- The first differences on a plaquette depend continuously on the form on its bonds. -/
theorem continuousAt_gradU {A : T → Form1 N (SequenceAverages.N0 S)} {R : Set (Site (SequenceAverages.N0 S))} (hA : ∀ μ, ∀ x ∈ bondsOf R μ, ContinuousAt (fun a ↦ A a μ x) a₀) (U : Config N (SequenceAverages.N0 S)) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : PlaqIn R μ ν x) : ContinuousAt (fun a ↦ gradU (aC S) U (A a) (μ, ν) x) a₀ := by
  have h₁ : ContinuousAt (fun a ↦ A a ν x) a₀ := hA ν x ⟨hx.1, hx.2.2.1⟩
  have h₂ : ContinuousAt (fun a ↦ A a ν (x + unit _ μ)) a₀ := hA ν (x + unit _ μ) ⟨hx.2.1, hx.2.2.2⟩
  exact ((((continuousAt_const (y := (U μ x : Matrix (Fin N) (Fin N) ℂ))).mul h₂).mul (continuousAt_const (y := ((U μ x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val))).sub h₁).const_smul (aC S)⁻¹

/-- The first differences on a plaquette read the form on its bonds only. -/
theorem gradU_congr_of_bondsOf {A A₁ : Form1 N (SequenceAverages.N0 S)} {R : Set (Site (SequenceAverages.N0 S))} (hA : ∀ μ, ∀ x ∈ bondsOf R μ, A μ x = A₁ μ x) (U : Config N (SequenceAverages.N0 S)) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : PlaqIn R μ ν x) : gradU (aC S) U A (μ, ν) x = gradU (aC S) U A₁ (μ, ν) x := by
  change (aC S)⁻¹ • (Ad (U μ x) (A ν (x + unit _ μ)) - A ν x) = (aC S)⁻¹ • (Ad (U μ x) (A₁ ν (x + unit _ μ)) - A₁ ν x)
  rw [hA ν x ⟨hx.1, hx.2.2.1⟩, hA ν (x + unit _ μ) ⟨hx.2.1, hx.2.2.2⟩]

/-- **The explicit conditions hold near a pair which satisfies them with room.** The forms `K` and `ψ` of the second entry satisfy the smaller bounds at all parameters, and the first form and the remainder of the pair are read on the bonds of the set only. -/
theorem ExplicitConditions.eventually_of_family {βd CJ : ℝ} (hCJ : 0 < CJ) {d' ρ₀' ρ₁' d ρ₀ ρ₁ : ℕ → ℝ} (h₀ : ∀ i ≤ j, d' i * ρ₀' i < d i * ρ₀ i) (h₁ : ∀ i ≤ j, d' i * ρ₁' i < d i * ρ₁ i)
    {Ub : T → Config N (SequenceAverages.N0 S)} {J A p : T → Form1 N (SequenceAverages.N0 S)} {K : T → Form2 N (SequenceAverages.N0 S)} {ψ : T → Form0 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)}
    {J₀ A₀ p₀ : Form1 N (SequenceAverages.N0 S)} (h : ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ (Ub a₀) J₀ U A₀ (K a₀) (ψ a₀) p₀)
    (hA₀ : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A a₀ μ x = A₀ μ x) (hp₀ : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p a₀ μ x = p₀ μ x)
    (hK : ∀ᶠ a in 𝓝 a₀, ∃ (Ub₁ : Config N (SequenceAverages.N0 S)) (J₁ A₁ p₁ : Form1 N (SequenceAverages.N0 S)), ExplicitConditions S G βd Ω j X d' ρ₀' ρ₁' CJ Ub₁ J₁ U A₁ (K a) (ψ a) p₁)
    (hUb : ContinuousAt Ub a₀) (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ContinuousAt (fun a ↦ A a μ x) a₀) (hp : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → ContinuousAt (fun a ↦ p a μ x) a₀)
    (hrep : ∀ᶠ a in 𝓝 a₀, ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub a μ x = expU ((Complex.I * aC S) • A a μ x) * U μ x ∧ A a μ x ∈ G.lieC) (hG : ∀ᶠ a in 𝓝 a₀, ∀ μ x, Ub a μ x ∈ G.complexified)
    (hJ : ∀ᶠ a in 𝓝 a₀, ∀ μ x, IsInteriorBond S (fineSet S X) μ x → p a μ x ∈ G.lieC ∧ J a μ x = Ds2 (aC S) U (K a) μ x + D0 (aC S) U (ψ a) μ x + p a μ x) :
    ∀ᶠ a in 𝓝 a₀, ExplicitConditions S G βd Ω j X d ρ₀ ρ₁ CJ (Ub a) (J a) U (A a) (K a) (ψ a) (p a) := by
  have h₂ (i : ℕ) (hi : i ≤ j) : d' i * (ρ₀' i / CJ) < d i * (ρ₀ i / CJ) := by
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (h₀ i hi) hCJ
  have e₁ : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq (Ub a) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ d i * ρ₀ i * (a0 S / sp S.L S.k i) ^ 2 := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hμν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    have hc : ContinuousAt (fun a ↦ hs ((plaq (Ub a) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)) a₀ :=
      continuous_hs.continuousAt.comp ((Units.continuous_val.continuousAt.comp ((RetainedUnit.continuous_hol (N := N) (plaqPath μ ν x)).continuousAt.comp hUb)).sub continuousAt_const)
    exact eventually_le_of_lt hc (h.plaq_pair i x hx μ ν hμν hP) (mul_lt_mul_of_pos_right (h₀ i hi) (pow_pos (div_pos (a0_pos S) (Lattices.sp_pos S.Lpos i)) 2))
  have e₂ : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖A a μ x‖ ≤ d i * ρ₁ i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    exact eventually_le_of_lt ((hA μ x hb).norm.const_mul (sp S.L S.k i)) (by rw [hA₀ μ x hb]; exact h.form_sup i x hx μ hb) (h₁ i hi)
  have e₃ : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖gradU (aC S) U (A a) (μ, ν) x‖ ≤ d i * ρ₁ i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_imp_distrib_left.2 fun hP ↦ ?_
    exact eventually_le_of_lt ((continuousAt_gradU hA U hP).norm.const_mul (sp S.L S.k i ^ 2)) (by rw [gradU_congr_of_bondsOf hA₀ U hP]; exact h.form_grad i x hx μ ν hP) (h₁ i hi)
  have e₄ : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ, IsInteriorBond S (fineSet S X) μ x → sp S.L S.k i ^ 3 * ‖p a μ x‖ ≤ d i * (ρ₀ i / CJ) := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
    exact eventually_le_of_lt ((hp μ x hb).norm.const_mul (sp S.L S.k i ^ 3)) (by rw [hp₀ μ x hb]; exact h.p_sup i x hx μ hb) (h₂ i hi)
  filter_upwards [e₁, e₂, e₃, e₄, hK, hrep, hG, hJ] with a k₁ k₂ k₃ k₄ ⟨Ub₁, J₁, A₁, p₁, hE⟩ hrep hG hJ
  exact {
    rep := fun μ x hx ↦ (hrep μ x hx).1
    real_mem := h.real_mem
    pair_mem := hG
    form_mem := fun μ x hx ↦ (hrep μ x hx).2
    plaq_real := fun i x hx μ ν hμν hP ↦ (h.plaq_real i x hx μ ν hμν hP).trans (mul_le_mul_of_nonneg_right (h₀ i hx.le).le (sq_nonneg _))
    plaq_pair := fun i x hx ↦ k₁ i hx.le x hx
    form_sup := fun i x hx ↦ k₂ i hx.le x hx
    form_grad := fun i x hx ↦ k₃ i hx.le x hx
    K_mem := hE.K_mem
    ψ_mem := hE.ψ_mem
    p_mem := fun μ x hb ↦ (hJ μ x hb).1
    K_skew := hE.K_skew
    second := fun μ x hb ↦ (hJ μ x hb).2
    K_sup := fun i x hx μ ν hμν hP ↦ (hE.K_sup i x hx μ ν hμν hP).trans (h₂ i hx.le).le
    K_holder := fun i x hx μ ν x' γ hμν hb hne hd hγ ↦ (hE.K_holder i x hx μ ν x' γ hμν hb hne hd hγ).trans (h₂ i hx.le).le
    ψ_sup := fun i x hx hX ↦ (hE.ψ_sup i x hx hX).trans (h₂ i hx.le).le
    ψ_holder := fun i x hx x' γ hb hne hd hγ ↦ (hE.ψ_holder i x hx x' γ hb hne hd hγ).trans (h₂ i hx.le).le
    p_sup := fun i x hx ↦ k₄ i hx.le x hx }

/-- **The Hölder bound holds near a form which satisfies it with room.** -/
theorem HasHolderBound.eventually {β : ℝ} {t' t : ℕ → ℝ} (ht : ∀ i ≤ j, t' i < t i) {A : T → Form1 N (SequenceAverages.N0 S)} {U : Config N (SequenceAverages.N0 S)} {A₀ : Form1 N (SequenceAverages.N0 S)} (h : HasHolderBound S β Ω j X t' U A₀) (hA₀ : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A a₀ μ x = A₀ μ x)
    (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, ContinuousAt (fun a ↦ A a μ x) a₀) : ∀ᶠ a in 𝓝 a₀, HasHolderBound S β Ω j X t U (A a) := by
  have hfin (x x' : Site (SequenceAverages.N0 S)) : {γ : List (Bond (SequenceAverages.N0 S)) | IsShortest x x' γ}.Finite :=
    (List.finite_length_eq (Bond (SequenceAverages.N0 S)) (d1 x x')).subset fun γ hγ ↦ hγ.2.2
  have key : ∀ᶠ a in 𝓝 a₀, ∀ i ∈ Iic j, ∀ x, InLayer S Ω j i x → ∀ μ ν x', ∀ γ ∈ {γ : List (Bond (SequenceAverages.N0 S)) | IsShortest x x' γ}, (∀ y, d1 x y ≤ d1 x x' → ∀ κ l, PlaqIn (fineSet S X) κ l y) → x ≠ x' → d1 x x' ≤ S.L ^ i →
      sp S.L S.k i ^ 2 * (((d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-β) * ‖Ad (U.hol γ) (gradU (aC S) U (A a) (μ, ν) x') - gradU (aC S) U (A a) (μ, ν) x‖) ≤ t i := by
    refine (eventually_all_finite (finite_Iic j)).2 fun i hi ↦ eventually_all.2 fun x ↦ eventually_imp_distrib_left.2 fun hx ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun ν ↦ eventually_all.2 fun x' ↦ (eventually_all_finite (hfin x x')).2 fun γ hγ ↦
      eventually_imp_distrib_left.2 fun hP ↦ eventually_imp_distrib_left.2 fun hne ↦ eventually_imp_distrib_left.2 fun hd ↦ ?_
    have c₁ := continuousAt_gradU hA U (hP x' le_rfl μ ν)
    have c₂ := continuousAt_gradU hA U (hP x (by rw [d1_self]; exact Nat.zero_le _) μ ν)
    have c₃ : ContinuousAt (fun a ↦ Ad (U.hol γ) (gradU (aC S) U (A a) (μ, ν) x')) a₀ := ((continuousAt_const (y := (U.hol γ : Matrix (Fin N) (Fin N) ℂ))).mul c₁).mul (continuousAt_const (y := ((U.hol γ)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val))
    exact eventually_le_of_lt (((c₃.sub c₂).norm.const_mul _).const_mul _) (by rw [gradU_congr_of_bondsOf hA₀ U (hP x' le_rfl μ ν), gradU_congr_of_bondsOf hA₀ U (hP x (by rw [d1_self]; exact Nat.zero_le _) μ ν)]; exact h i x hx μ ν x' γ hP hne hd hγ) (ht i hi)
  exact key.mono fun a ha i x hx μ ν x' γ hP hne hd hγ ↦ ha i hx.le x hx μ ν x' γ hγ hP hne hd

/-! ### A family along the segments near a given one -/

/-- A point `e^{ia₀A}U` of the complex group near a point with a small exponent in `𝔤^c`: the exponent of the nearby points. -/
theorem eventually_logForm [CompactSpace G.carrier] {V : T → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Matrix (Fin N) (Fin N) ℂ} {a : ℂ} (ha : a ≠ 0) (hU : U ∈ G.carrier)
    (hV : ContinuousAt (fun q ↦ (V q : Matrix (Fin N) (Fin N) ℂ)) a₀) (hVG : ∀ᶠ q in 𝓝 a₀, V q ∈ G.complexified) (h : V a₀ = expU ((Complex.I * a) • A₀) * U) (hA : a • A₀ ∈ G.lieC) (hA' : ‖a • A₀‖ ≤ 1 / 1024) :
    (1 / (Complex.I * a)) • LogM ((V a₀ * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = A₀ ∧
    ContinuousAt (fun q ↦ (1 / (Complex.I * a)) • LogM ((V q * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) a₀ ∧
    ∀ᶠ q in 𝓝 a₀, ‖((V q * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 ∧ LogM ((V q * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := by
  have hI : Complex.I * a ≠ 0 := mul_ne_zero Complex.I_ne_zero ha
  have e₁ : V a₀ * U⁻¹ = expU (Complex.I • (a • A₀)) := by rw [h, mul_inv_cancel_right, smul_smul]
  have hQ : ContinuousAt (fun q ↦ ((V q * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) a₀ := hV.mul continuousAt_const
  have hn : ‖((V a₀ * U⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    rw [e₁]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hA'.trans (by norm_num))).trans_lt (by linarith only [hA'])
  refine ⟨?_, ?_, ?_⟩
  · rw [e₁, expU_val, LogM_exp (by rw [norm_smul, Complex.norm_I, one_mul]; linarith only [hA', Real.log_two_gt_d9]), smul_smul, smul_smul, mul_assoc, one_div_mul_cancel hI, one_smul]
  · exact ((analyticOnNhd_LogM _ hn).continuousAt.comp_of_eq hQ rfl).const_smul (1 / (Complex.I * a))
  · have h₁ := G.eventually_logM_mem_lieC_nhds_exp hA hA'
    rw [← expU_val, ← e₁] at h₁
    filter_upwards [(hQ.sub continuousAt_const).norm.eventually_lt_const hn, hQ.eventually h₁, hVG] with q k₁ k₂ k₃
    exact ⟨k₁, k₂ _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left k₃) (Subgroup.mem_sup_right (G.carrier.inv_mem hU))) rfl⟩

/-- The logarithm of a point of `G` near `1` with values in `𝔤^c` is in `i𝔤`. -/
theorem logForm_mem_lie (hG : G.LieInput) {W : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hW : W ∈ G.carrier) (h : ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) (hl : LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC) (r : ℝ) :
    (1 / (Complex.I * (r : ℂ))) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := by
  have h₁ : IsSelfAdjoint ((-Complex.I) • LogM (W : Matrix (Fin N) (Fin N) ℂ)) := isSelfAdjoint_neg_I_smul_logM (G.unitary _ hW) h
  have h₂ : (-Complex.I) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie := by
    have h₃ := (GaugeGroup.lieC_parts hG ((GaugeGroup.lieCSubmodule hG).smul_mem (-Complex.I) hl)).1
    rwa [show ((-Complex.I) • LogM (W : Matrix (Fin N) (Fin N) ℂ)).conjTranspose = (-Complex.I) • LogM (W : Matrix (Fin N) (Fin N) ℂ) from h₁, ← two_smul ℂ, smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at h₃
  have e : (1 / (Complex.I * (r : ℂ))) • LogM (W : Matrix (Fin N) (Fin N) ℂ) = ((r⁻¹ : ℝ) : ℂ) • ((-Complex.I) • LogM (W : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [smul_smul, one_div, mul_inv, Complex.inv_I, Complex.ofReal_inv, mul_comm]
  rw [e]
  exact G.smul_mem_lie h₂ _

/-- **A property near the segment** from `-i` to `i` holds along the segments `ζ ↦ a + bζ` of all points `a + ib` near it. -/
theorem eventually_along_segment {E : Type*} [TopologicalSpace E] {e₀ : E} {P : E → ℂ → Prop} (h : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), P q.1 q.2) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ q : E × ℂ in 𝓝 (e₀, (y : ℂ) * Complex.I), ∀ y' ∈ Icc (-1 : ℝ) 1, P q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ((y' : ℂ) * Complex.I)) := by
  intro y hy
  refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun (q : E × ℂ) (y' : ℝ) ↦ P q.1 ((q.2.re : ℂ) + (q.2.im : ℂ) * ((y' : ℂ) * Complex.I))) fun y' hy' ↦ ?_
  have hc : Continuous fun z : (E × ℂ) × ℝ ↦ (z.1.1, (z.1.2.re : ℂ) + (z.1.2.im : ℂ) * ((z.2 : ℂ) * Complex.I)) := by fun_prop
  have hyy : y * y' ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [abs_mul]; exact (mul_le_mul (abs_le.2 hy) (abs_le.2 hy') (abs_nonneg y') zero_le_one).trans_eq (one_mul 1))
  have e : ((y : ℂ) * Complex.I).re = 0 ∧ ((y : ℂ) * Complex.I).im = y := by simp
  have ht := hc.tendsto ((e₀, (y : ℂ) * Complex.I), y')
  simp only [e.1, e.2] at ht
  rw [show ((0 : ℝ) : ℂ) + (y : ℂ) * ((y' : ℂ) * Complex.I) = ((y * y' : ℝ) : ℂ) * Complex.I by push_cast; ring] at ht
  exact ht.eventually (h (y * y') hyy)

end CoreLean.WilsonLoop

end
