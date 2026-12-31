module

public import CoreLean.WilsonLoop.Core.BasePlaquettes
public import CoreLean.WilsonLoop.Core.CollarFlow
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily

/-!
# The configuration before a link from the field of a collar flow

Core, `prop:second-configuration`, `eq:second-configuration`, `prop:chain-membership`(iii): a link of the chain gives its configuration as `(e^{ia₀𝔶}W₀)^k` with the field `𝔶` of the collar flow and a base `W₀ = e^{ia₀𝐒₀}U` over the reference field `U`.  If the base, the field, and the transformation are holomorphic over a family of pairs,
then the configurations are a family `IsFamilyMoveOn` before the next link, with the form `a₀⁻¹Ψ(a₀𝔶, a₀𝐒₀)`.

## Main statements

* `DomainSeq.isComplexMoveOn_of_isBaseRep`: one configuration before the next link.
* `DomainSeq.isFamilyMoveOn_of_isBaseRep`: **the family before the next link**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices AverageHolo PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The configuration `(e^{ia₀𝔶}W₀)^k` before a link** (Core, `eq:second-configuration`, `cor:moved-plaquette`, `lem:product`): the conditions of a gauged move for one member of a family as in `DomainSeq.isFamilyMoveOn_of_isBaseRep`. -/
theorem DomainSeq.isComplexMoveOn_of_isBaseRep (hG : G.LieInput) {S : Scales} {e e' e₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₀ : e₀ ≤ S.mT} {R R' R₀ : ℕ} {𝔖 : LocalisedSetting he R he' R'} {D₀ : DomainSeq S e₀ he₀ R₀} {T : Finset (Site S.size)} {U : GField G S.size} {βd α τ m ρ : ℝ}
    (hT : T ⊆ 𝔖.Y) (hunit : ∀ x ∈ T, D₀.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hτm : τ + m ≤ 1 / 1024) (hρ : α + 20 * (τ + m) ≤ ρ) (hU : D₀.PlaqDevLE T α U) {A y H : Form1 N S.size} {W₀ W : Config N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hb₁ : IsBaseRep 𝔖 hG βd τ U.toConfig A W₀) (hy₁ : ∀ x ∈ T, unitNorm U.toConfig y (𝔖.D.spacingAt x) x ≤ m) (hy₂ : ∀ b ∈ bondsIn T, y b.1 b.2 ∈ G.lieC) (hH₁ : ∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lieC ∧ D₀.spacingAt b.2 * ‖H b.1 b.2‖ ≤ ρ)
    (hk₁ : ∀ x ∈ T, k x ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (k x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k x)⁻¹ X‖ ≤ 2 * ‖X‖) (hW₁ : EqOnBondsIn T W ((expMul (S.spacing 0 : ℂ) y W₀).gauge k)) :
    ∀ i ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing i) (T ∩ D₀.Ω i) U (fun μ x ↦ if (μ, x) ∈ bondsIn T then ((S.spacing 0 : ℂ))⁻¹ • psi ((S.spacing 0 : ℂ) • y μ x) ((S.spacing 0 : ℂ) • A μ x) else 0) H k W := by
  have h₀ := S.spacing_pos 0
  have h₀' : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  have hs (a : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) (ha : S.spacing 0 ≤ a) {t : ℝ} (h : a * ‖M‖ ≤ t) : ‖(S.spacing 0 : ℂ) • M‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg M)).trans h
  have hle₀ (i) : S.spacing 0 ≤ S.spacing i := S.spacing_monotone (Nat.zero_le i)
  -- the two forms at a bond, in the unit of the given sequence
  have hsize (hb : IsBaseRep 𝔖 hG βd τ U.toConfig A W₀) (hz : ∀ x ∈ T, unitNorm U.toConfig y (𝔖.D.spacingAt x) x ≤ m) {b} (hbT : b ∈ bondsIn T) :
      𝔖.D.spacingAt b.2 * ‖y b.1 b.2‖ ≤ m ∧ 𝔖.D.spacingAt b.2 * ‖A b.1 b.2‖ ≤ τ :=
    ⟨(mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (hz _ (mem_bondsIn.1 hbT).1), (mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (hb.unitNorm_le _ (hT (mem_bondsIn.1 hbT).1))⟩
  have hsmall (hb : IsBaseRep 𝔖 hG βd τ U.toConfig A W₀) (hz : ∀ x ∈ T, unitNorm U.toConfig y (𝔖.D.spacingAt x) x ≤ m) {b} (hbT : b ∈ bondsIn T) :
      ‖(S.spacing 0 : ℂ) • y b.1 b.2‖ ≤ m ∧ ‖(S.spacing 0 : ℂ) • A b.1 b.2‖ ≤ τ :=
    ⟨hs _ _ (hle₀ _) (hsize hb hz hbT).1, hs _ _ (hle₀ _) (hsize hb hz hbT).2⟩
  intro i hi
  have hTi : T ∩ D₀.Ω i ⊆ T := Finset.inter_subset_left
  have hsc {x} (hx : x ∈ T ∩ D₀.Ω i) : S.spacing i ≤ D₀.spacingAt x := S.spacing_monotone ((D₀.toDomSeq.mem_iff x _).1 (D₀.mem_toDomSeq_Ω.2 (Finset.mem_inter.1 hx).2))
  refine ⟨fun q hq ↦ (hU i hi q hq).trans (mul_le_mul_of_nonneg_right (by linarith only [hρ, hτ, hm]) (sq_nonneg _)), fun b hb ↦ ?_, fun b hb ↦ ?_, fun b hb ↦ ?_, fun x hx ↦ (hk₁ x (hTi hx)).1, fun x hx ↦ (hk₁ x (hTi hx)).2⟩
  all_goals have hbT := bondsIn_mono hTi hb
  · obtain ⟨h₁, h₂⟩ := hsmall hb₁ hy₁ hbT
    rw [hW₁ b hbT, Config.gauge, Config.gauge]
    congr 2
    rw [moveC, Pi.smul_apply, Pi.smul_apply, ite_eq_left hbT, smul_inv_smul₀ h₀', expU_I_smul_psi (h₁.trans (by linarith only [hτm, hτ])) (h₂.trans (by linarith only [hτm, hm])), mul_assoc]
    have h₃ := hb₁.eq b (bondsIn_mono (hT.trans 𝔖.Y_subset_X) hbT)
    rw [expMul, h₃, expMul, mul_smul, mul_smul]
  · obtain ⟨h₁, h₂⟩ := hsmall hb₁ hy₁ hbT
    obtain ⟨h₃, h₄⟩ := hsize hb₁ hy₁ hbT
    have ha := (hsc (mem_bondsIn.1 hb).1).trans (S.spacing_monotone (hunit _ (mem_bondsIn.1 hbT).1))
    rw [ite_eq_left hbT]
    refine ⟨(G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ (hy₂ b hbT)) ((G.lieCSubmodule hG).smul_mem _ (hb₁.form_mem b (bondsIn_mono (hT.trans 𝔖.Y_subset_X) hbT))) (h₁.trans_lt (by linarith only [hτm, hτ])) (h₂.trans_lt (by linarith only [hτm, hm]))), ?_⟩
    have h₅ := norm_psi_le_mul (X := (S.spacing 0 : ℂ) • y b.1 b.2) (Y := (S.spacing 0 : ℂ) • A b.1 b.2) (by linarith only [h₁, h₂, hτm])
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le, ← mul_add, mul_left_comm] at h₅
    have h₆ : ‖((S.spacing 0 : ℂ))⁻¹ • psi ((S.spacing 0 : ℂ) • y b.1 b.2) ((S.spacing 0 : ℂ) • A b.1 b.2)‖ ≤ 3 / 2 * (‖y b.1 b.2‖ + ‖A b.1 b.2‖) := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀]
      exact h₅
    have h₇ := (mul_le_mul_of_nonneg_left h₆ (S.spacing_pos i).le).trans (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [mul_left_comm, mul_add] at h₇
    change _ ≤ 3 / 2 * (𝔖.D.spacingAt b.2 * _ + 𝔖.D.spacingAt b.2 * _) at h₇
    linarith only [h₇, h₃, h₄, hρ, hα, hτ, hm]
  · exact ⟨(hH₁ b hbT).1, (mul_le_mul_of_nonneg_right (hsc (mem_bondsIn.1 hb).1) (norm_nonneg _)).trans (hH₁ b hbT).2⟩

/-- **The configurations `(e^{ia₀𝔶(z)}W₀(z))^{k(z)}` before a link** (Core, `eq:second-configuration`, `cor:moved-plaquette`, `lem:product`): let `W₀(z) = e^{ia₀𝐒₀(z)}U` be a base with the constant `τ` near the segment from `-i` to `i`, `N(𝔶(z); x) ≤ m` at the sites of `T`, let the plaquettes of `U` in `T` be at most `α` in the units of the layers of a sequence `D₀` whose
units on `T` are at most those of the given sequence, and let `𝐒₀`, `𝔶`, `k`, and the form `H` be holomorphic on the segment and real at the real `z` near zero.  Then for `α + 20(τ + m) ≤ ρ` the configurations are a family `IsFamilyMoveOn` with the constant `ρ`. -/
theorem DomainSeq.isFamilyMoveOn_of_isBaseRep (hG : G.LieInput) {S : Scales} {e e' e₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₀ : e₀ ≤ S.mT} {R R' R₀ : ℕ} {𝔖 : LocalisedSetting he R he' R'} {D₀ : DomainSeq S e₀ he₀ R₀} {T : Finset (Site S.size)} {U : GField G S.size} {βd α τ m ρ : ℝ}
    (hT : T ⊆ 𝔖.Y) (hunit : ∀ x ∈ T, D₀.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) (hα : 0 ≤ α) (hαN : √N * α ≤ 1 / 512) (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hτm : τ + m ≤ 1 / 1024) (hρ : α + 20 * (τ + m) ≤ ρ) (hU : D₀.PlaqDevLE T α U)
    {A y H : ℂ → Form1 N S.size} {W₀ W : ℂ → Config N S.size} {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    -- near the segment
    (hbase : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), IsBaseRep 𝔖 hG βd τ U.toConfig (A z) (W₀ z))
    (hy : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), (∀ x ∈ T, unitNorm U.toConfig (y z) (𝔖.D.spacingAt x) x ≤ m) ∧ ∀ b ∈ bondsIn T, y z b.1 b.2 ∈ G.lieC)
    (hH : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), ∀ b ∈ bondsIn T, H z b.1 b.2 ∈ G.lieC ∧ D₀.spacingAt b.2 * ‖H z b.1 b.2‖ ≤ ρ)
    (hk : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), ∀ x ∈ T, k z x ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (k z x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k z x)⁻¹ X‖ ≤ 2 * ‖X‖)
    (hW : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((t : ℂ) * Complex.I), EqOnBondsIn T (W z) ((expMul (S.spacing 0 : ℂ) (y z) (W₀ z)).gauge (k z)))
    -- holomorphic on the segment
    (hAa : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ A z b.1 b.2) (t * Complex.I)) (hya : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ y z b.1 b.2) (t * Complex.I))
    (hHa : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ b ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ H z b.1 b.2) (t * Complex.I)) (hka : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ x ∈ T, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (t * Complex.I))
    -- real at the real parameters
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn T, A x b.1 b.2 ∈ G.lie ∧ y x b.1 b.2 ∈ G.lie ∧ H x b.1 b.2 ∈ G.lie) ∧ ∀ s ∈ T, k x s ∈ G.carrier) :
    D₀.IsFamilyMoveOn G ρ T U (fun z μ x ↦ if (μ, x) ∈ bondsIn T then ((S.spacing 0 : ℂ))⁻¹ • psi ((S.spacing 0 : ℂ) • y z μ x) ((S.spacing 0 : ℂ) • A z μ x) else 0) H k W := by
  have h₀ := S.spacing_pos 0
  have h₀' : (S.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h₀.ne'
  have hs (a : ℝ) (M : Matrix (Fin N) (Fin N) ℂ) (ha : S.spacing 0 ≤ a) {t : ℝ} (h : a * ‖M‖ ≤ t) : ‖(S.spacing 0 : ℂ) • M‖ ≤ t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg M)).trans h
  have hle₀ (i) : S.spacing 0 ≤ S.spacing i := S.spacing_monotone (Nat.zero_le i)
  -- the two forms at a bond, in the unit of the given sequence
  have hsize {z : ℂ} (hb : IsBaseRep 𝔖 hG βd τ U.toConfig (A z) (W₀ z)) (hz : ∀ x ∈ T, unitNorm U.toConfig (y z) (𝔖.D.spacingAt x) x ≤ m) {b} (hbT : b ∈ bondsIn T) :
      𝔖.D.spacingAt b.2 * ‖y z b.1 b.2‖ ≤ m ∧ 𝔖.D.spacingAt b.2 * ‖A z b.1 b.2‖ ≤ τ :=
    ⟨(mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (hz _ (mem_bondsIn.1 hbT).1), (mul_norm_le_unitNorm (S.spacing_pos _).le b.1).trans (hb.unitNorm_le _ (hT (mem_bondsIn.1 hbT).1))⟩
  have hsmall {z : ℂ} (hb : IsBaseRep 𝔖 hG βd τ U.toConfig (A z) (W₀ z)) (hz : ∀ x ∈ T, unitNorm U.toConfig (y z) (𝔖.D.spacingAt x) x ≤ m) {b} (hbT : b ∈ bondsIn T) :
      ‖(S.spacing 0 : ℂ) • y z b.1 b.2‖ ≤ m ∧ ‖(S.spacing 0 : ℂ) • A z b.1 b.2‖ ≤ τ :=
    ⟨hs _ _ (hle₀ _) (hsize hb hz hbT).1, hs _ _ (hle₀ _) (hsize hb hz hbT).2⟩
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨fun t ht b hb ↦ ?_, hHa, hka, fun t ht ↦ ?_, ?_, ?_⟩
  · -- the form is holomorphic
    simp only [Prod.mk.eta, ite_eq_left hb]
    obtain ⟨h₁, h₂⟩ := hsmall (hbase t ht).self_of_nhds (hy t ht).self_of_nhds.1 hb
    have hmem : ((S.spacing 0 : ℂ) • y (t * Complex.I) b.1 b.2, (S.spacing 0 : ℂ) • A (t * Complex.I) b.1 b.2) ∈ {v : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ | ‖v.1‖ + ‖v.2‖ < Real.log 2} :=
      (add_le_add h₁ h₂).trans_lt (by linarith only [hτm, Real.log_two_gt_d9])
    have hψ := analyticOnNhd_psi _ hmem
    have hyb : AnalyticAt ℂ (fun z ↦ (S.spacing 0 : ℂ) • y z b.1 b.2) (t * Complex.I) := (hya t ht b hb).fun_const_smul (c := (S.spacing 0 : ℂ))
    have hAb : AnalyticAt ℂ (fun z ↦ (S.spacing 0 : ℂ) • A z b.1 b.2) (t * Complex.I) := (hAa t ht b hb).fun_const_smul (c := (S.spacing 0 : ℂ))
    exact (hψ.comp_of_eq (hyb.prod hAb) rfl).fun_const_smul (c := (S.spacing 0 : ℂ)⁻¹)
  · -- the conditions near the segment
    filter_upwards [hbase t ht, hy t ht, hH t ht, hk t ht, hW t ht] with z hb₁ ⟨hy₁, hy₂⟩ hH₁ hk₁ hW₁
    exact DomainSeq.isComplexMoveOn_of_isBaseRep hG (βd := βd) hT hunit hα hτ hm hτm hρ hU hb₁ hy₁ hy₂ hH₁ hk₁ hW₁
  · -- the gauge field at a real parameter
    filter_upwards [hreal, hx.eventually (hbase 0 h0), hx.eventually (hy 0 h0), hx.eventually (hW 0 h0)] with x ⟨hx₁, hx₂⟩ hb₁ ⟨hy₁, _⟩ hW₁
    have hval : ∀ b ∈ bondsIn T, expMul (S.spacing 0 : ℂ) (y x) (W₀ x) b.1 b.2 ∈ G.carrier := fun b hb ↦ by
      refine expMul_apply_mem_carrier _ (hx₁ b hb).2.1 ?_
      rw [hb₁.eq b (bondsIn_mono (hT.trans 𝔖.Y_subset_X) hb)]
      exact expMul_apply_mem_carrier _ (hx₁ b hb).1 (U b.1 b.2).2
    classical
    obtain ⟨V, hV⟩ : ∃ V : GField G S.size, EqOnBondsIn T (expMul (S.spacing 0 : ℂ) (y x) (W₀ x)) V.toConfig :=
      ⟨fun μ z ↦ if h : (μ, z) ∈ bondsIn T then ⟨_, hval (μ, z) h⟩ else 1, fun b hb ↦ by simp only [GField.toConfig_apply, Prod.mk.eta, hb, dite_true]⟩
    obtain ⟨k', hk'⟩ : ∃ k' : Site S.size → G.carrier, ∀ z ∈ T, (k' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) = k x z :=
      ⟨fun z ↦ if h : z ∈ T then ⟨_, hx₂ z h⟩ else 1, fun z hz ↦ by simp only [hz, dite_true]⟩
    refine ⟨V.gauge k', fun b hb ↦ ?_, fun i hi p hp ↦ ?_⟩
    · rw [hW₁ b hb, Config.gauge, hV b hb, ← hk' _ (mem_bondsIn.1 hb).1, ← hk' _ (mem_bondsIn.1 hb).2]
      rfl
    · obtain ⟨x₀, μ, ν⟩ := p
      have hc := (mem_plaquettesIn.1 hp).2
      have hcT := hc.trans Finset.inter_subset_left
      have hc' : plaqCorners x₀ μ ν ⊆ 𝔖.Y ∩ 𝔖.D.Ω i := fun z hz ↦ by
        obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 (hc hz)
        exact Finset.mem_inter.2 ⟨hT h₁, 𝔖.D.mem_toDomSeq_Ω.1 ((𝔖.D.toDomSeq.mem_iff z i).2 (((D₀.toDomSeq.mem_iff z i).1 (D₀.mem_toDomSeq_Ω.2 h₂)).trans (hunit z h₁)))⟩
      have hU' : (plaqDev U (x₀, μ, ν) : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2 := hU i hi (x₀, μ, ν) hp
      rw [coe_plaqDev] at hU'
      have h₁ := hb₁.hs_plaq_expMul_sub_one_le (GField.isGField_toConfig U) hα hαN hτm hc' hU' (hy₁ x₀ (hcT (mem_plaqCorners_self x₀ μ ν)))
      rw [plaq_congr_of_bondsIn hV hcT] at h₁
      rw [plaqDev_gauge, coe_plaqDev]
      exact h₁.trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))
  · filter_upwards [hreal, hx.eventually (hH 0 h0)] with x hx₁ hH₁ b hb
    exact ⟨(hx₁.1 b hb).2.2, (hH₁ b hb).2⟩

end CoreLean.WilsonLoop

end
