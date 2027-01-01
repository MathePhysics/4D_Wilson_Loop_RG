module

public import CoreLean.WilsonLoop.Core.FlowStepForms
public import CoreLean.WilsonLoop.Core.FormedMoveForm
public import CoreLean.WilsonLoop.Core.PairFlowBase

/-!
# The move of a pair of the constructions over its base

Core, `def:evaluation-pairs`, `def:chain-base`(iii), `prop:membership-through`: a pair of `𝔈_n(Y; θρ)` is `e^{ia₀𝔄}W₀` for the configuration `W₀` of its base and a `1`-form `𝔄`, which is small in the unit of its scale. If the pair is continued by its gauge field, then the logarithm gives this form on every bond, and it vanishes off the domain.

## Main statements

* `logForm_of_mem_formedSet`: **the move of a pair over its base**.

## References

* Core `def:evaluation-pairs`, `def:chain-base`, `lem:factor-field`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **The move of a pair over its base** (Core, `def:evaluation-pairs`, `def:chain-base`(iii), `lem:factor-field`(ii)): let a pair of the constructions over the gauge field `V` be continued by `V` off its domain `X₀`, and let `W = e^{ia₀𝐒}V` be the configuration of its base, with the form `𝐒` which the pair carries on `X₀`. Then the configuration of the pair
is `e^{ia₀𝔄}W` on every bond for the logarithm `𝔄`, which has values in `𝔤^c`, vanishes off `X₀`, and satisfies `a_j‖𝔄‖, a_j²‖∇_V𝔄‖ ≤ 4ρ_{2,j}` for the scale `j` of the pair. -/
theorem logForm_of_mem_formedSet {C : CubeSystem} (hL : 28 ≤ C.L) {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {α : ℕ → ℝ} {𝔅 : RootBases (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT)) (Site (SequenceAverages.N0 D₀.toSeqDom)) (Config N (SequenceAverages.N0 D₀.toSeqDom))}
    {s : PairSize} {p : PairData D₀.toSeqDom N × BaseForms N D₀.toSeqDom} (hρ : ρ.IsValid N D₀.toSeqDom.L) (hp : p ∈ formedSet Q ρ (stepRoots hG D₀.toSeqDom α 𝔅) s) {X₀ : Finset (Site C.size)} (hX : p.1.X = C.toScales.toTorus X₀) {V : GField G C.size} (hU : p.1.U = V.toConfig.cast D₀.size_eq_N0)
    (hoff : ∀ b ∉ bondsIn X₀, p.1.Ub b.1 (b.2.cast D₀.size_eq_N0) = V.toConfig b.1 b.2) (hsm : 4 * ρ.ρ₂ p.1.j ≤ 1 / 4) {W : Config N C.size} (hW : W = expMul (C.spacing 0 : ℂ) (Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom p.1.X) p.2.base)) V.toConfig)
    {𝔄 : Form1 N C.size} (h𝔄 : 𝔄 = logForm (S := C.toScales) W (p.1.Ub.cast D₀.size_eq_N0.symm)) :
    p.1.Ub.cast D₀.size_eq_N0.symm = expMul (C.spacing 0 : ℂ) 𝔄 W ∧
      (∀ b : Fin 4 × Site C.size, 𝔄 b.1 b.2 ∈ G.lieC ∧ C.spacing p.1.j * ‖𝔄 b.1 b.2‖ ≤ 4 * ρ.ρ₂ p.1.j ∧ ‖((p.1.Ub.cast D₀.size_eq_N0.symm b.1 b.2 * (W b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) ∧
      (∀ b ∉ bondsIn X₀, 𝔄 b.1 b.2 = 0) ∧ ∀ (μ ν : Fin 4) (x : Site C.size), plaqCorners x μ ν ⊆ X₀ → C.spacing p.1.j ^ 2 * ‖gradU (C.spacing 0 : ℂ) V.toConfig 𝔄 (μ, ν) x‖ ≤ 4 * ρ.ρ₂ p.1.j := by
  obtain ⟨⟨j, Ω, X, Ub, J, U⟩, F⟩ := p
  dsimp only at hX hU hoff hsm hW h𝔄 ⊢
  subst hX hU
  obtain ⟨⟨r, tw, P', hin, hform⟩, -⟩ := hp
  obtain ⟨hr, -, hrU, -⟩ := hin.formed.shape
  dsimp only at hrU
  have hρ₂ : 0 ≤ 4 * ρ.ρ₂ j := mul_nonneg (by norm_num) (mul_nonneg hρ.c_nonneg (hρ.ρ₀_nonneg j))
  have hXt := D₀.ef_preimage_toTorus X₀
  have hmem {μ : Fin 4} {x : Site C.size} : x.cast D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ ↔ (μ, x) ∈ bondsIn X₀ := cast_mem_bondsOf_fineSet_iff hXt
  have haC : aC D₀.toSeqDom = (C.spacing 0 : ℂ) := congrArg _ D₀.a0_toSeqDom
  have hsp : sp D₀.toSeqDom.L D₀.toSeqDom.k j = C.spacing j := D₀.sp_toSeqDom j
  have hs₀ : 0 < C.spacing 0 := C.toScales.spacing_pos 0
  have hs : C.spacing 0 ≤ C.spacing j := C.toScales.spacing_monotone (Nat.zero_le j)
  -- the field of the move on the bonds of the domain
  obtain ⟨A₀, hA₀, hA₀'⟩ := hin.formed.exists_moveForm (S := D₀.toSeqDom) hL hρ (fun μ x ↦ by rw [← hrU, Config.cast_apply_eq]; exact V.isGField_toConfig μ (x.cast D₀.size_eq_N0.symm)) fun μ x _ ↦ congrFun (congrFun hr.2.2.1 μ) x
  dsimp only at hA₀ hA₀'
  rw [hsp] at hA₀ hA₀'
  obtain ⟨A, hA⟩ : ∃ A : Form1 N C.size, A = fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then A₀ μ (x.cast D₀.size_eq_N0) else 0 := ⟨_, rfl⟩
  have hAin {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∈ bondsIn X₀) : A μ x = A₀ μ (x.cast D₀.size_eq_N0) := by rw [hA]; exact ite_eq_left h
  have hAoff {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∉ bondsIn X₀) : A μ x = 0 := by rw [hA]; exact ite_eq_right h
  have hAb (μ : Fin 4) (x : Site C.size) : A μ x ∈ G.lieC ∧ C.spacing j * ‖A μ x‖ ≤ 4 * ρ.ρ₂ j := by
    by_cases h : (μ, x) ∈ bondsIn X₀
    · rw [hAin h]
      exact (hA₀ μ _ (hmem.2 h)).1
    · rw [hAoff h, norm_zero, mul_zero]
      exact ⟨(G.lieCSubmodule hG).zero_mem, hρ₂⟩
  have hAs (μ : Fin 4) (x : Site C.size) : C.spacing 0 * ‖A μ x‖ ≤ 1 / 4 := (mul_le_mul_of_nonneg_right hs (norm_nonneg _)).trans ((hAb μ x).2.trans hsm)
  -- the configuration of the pair
  have hWoff {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∉ bondsIn X₀) : W μ x = V.toConfig μ x := by
    have e : Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) F.base) μ x = 0 := by
      rw [Form1.cast_apply_eq]
      exact Form1.restrictOn_apply_of_notMem F.base fun h' ↦ h (hmem.1 h')
    rw [hW, expMul, e, smul_zero, expU_zero, one_mul]
  have hWin {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∈ bondsIn X₀) : W μ x = r.W μ (x.cast D₀.size_eq_N0) := by
    have e : Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) F.base) μ x = F.base μ (x.cast D₀.size_eq_N0) := by
      rw [Form1.cast_apply_eq]
      exact Form1.restrictOn_apply_of_mem F.base (hmem.2 h)
    have h₁ := hform.form.rep μ _ (hmem.2 h)
    dsimp only at h₁
    rw [h₁, hW, haC]
    simp only [expMul, e, Config.cast_apply_cast]
  have hrep (μ : Fin 4) (x : Site C.size) : Ub.cast D₀.size_eq_N0.symm μ x = expU ((Complex.I * (C.spacing 0 : ℂ)) • A μ x) * W μ x := by
    rw [Config.cast_apply_eq]
    by_cases h : (μ, x) ∈ bondsIn X₀
    · have h₁ := (hA₀ μ _ (hmem.2 h)).2
      rw [haC, smul_smul] at h₁
      rw [hAin h, hWin h]
      exact h₁
    · rw [hAoff h, smul_zero, expU_zero, one_mul, hWoff h]
      exact hoff (μ, x) h
  have hlog : 𝔄 = A := by
    funext μ x
    rw [h𝔄]
    exact logForm_eq_of_eq_expU_mul (S := C.toScales) (hrep μ x) ((hAs μ x).trans_lt (by linarith only [Real.log_two_gt_d9]))
  rw [hlog]
  refine ⟨funext fun μ ↦ funext fun x ↦ hrep μ x, fun b ↦ ⟨(hAb b.1 b.2).1, (hAb b.1 b.2).2, ?_⟩, fun b hb ↦ hAoff hb, fun μ ν x hx ↦ ?_⟩
  · have hn : ‖(C.spacing 0 : ℂ) • A b.1 b.2‖ ≤ 1 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs₀.le]
      exact hAs b.1 b.2
    rw [hrep b.1 b.2, mul_inv_cancel_right, ← smul_smul]
    exact (norm_expU_I_smul_sub_one_le_two_mul (hn.trans (by norm_num))).trans_lt (by linarith only [hn])
  · have h₁ := hA₀' μ ν (x.cast D₀.size_eq_N0) ((plaqIn_fineSet_cast_iff hXt).2 hx)
    have hx₀ : x ∈ X₀ := hx (mem_plaqCorners_self x μ ν)
    have e₁ : (ν, x) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨hx₀, hx (by simp [plaqCorners])⟩
    have e₂ : (ν, x + unit _ μ) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨hx (by simp [plaqCorners]), hx (by simp [plaqCorners])⟩
    have e₃ : gradU (C.spacing 0 : ℂ) V.toConfig A (μ, ν) x = gradU (aC D₀.toSeqDom) (V.toConfig.cast D₀.size_eq_N0) A₀ (μ, ν) (x.cast D₀.size_eq_N0) := by
      have e₄ : A₀ = Form1.cast D₀.size_eq_N0 (Form1.cast D₀.size_eq_N0.symm A₀) := by rw [Form1.cast_cast, Form1.cast_rfl]
      rw [haC, e₄]
      change Dfw (C.spacing 0 : ℂ) V.toConfig μ (A ν) x = Dfw (C.spacing 0 : ℂ) (V.toConfig.cast D₀.size_eq_N0) μ (Form1.cast D₀.size_eq_N0 (Form1.cast D₀.size_eq_N0.symm A₀) ν) (x.cast D₀.size_eq_N0)
      rw [Dfw_cast]
      simp only [Dfw, hAin e₁, hAin e₂, Form1.cast_apply_eq]
    rw [e₃]
    exact h₁

end CoreLean.WilsonLoop

end
