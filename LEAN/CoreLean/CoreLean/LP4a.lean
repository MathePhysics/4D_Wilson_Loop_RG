module

public import CoreLean.AA2a
public import CoreLean.LPV1b
public import CoreLean.LP5p

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4a: the conditions of `def:pair-space` on `□₀`

The first step of the proof of (iv). Let `X` (the set `□₀`) have its fine sites in a set `W` (the sites of `Y^{∼−1}`)
on which (i) gives the bounds `eq:layer-pair-field` and `eq:layer-pair-bounds` with the unit of the lowest layer, and in
`Ω_l`, where these units are at least `a_l`. Then:
* `cube_real_plaq`, `cube_plaq`: the plaquettes of `U₀` and of `𝐔^Y` on `X` are at most `c₀(a₀/a_l)²`;
* `cube_form_sup`, `cube_form_grad`: `a_l‖𝓗‖ ≤ c₁` and `a_l²‖∇_{U₀}𝓗‖ ≤ c₁` on `X`;
* `cube_second_size`: `J(𝐔^Y)` is of the size `c₀` at scale `l` on `X`, with `K = 0`, `ψ = 0`, `p = J(𝐔^Y)` (the first
  property after `def:local-divergence-form`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

section Units

variable (S : SeqDom) {l : ℕ}

theorem plaqUnit_ge_sp {μ ν : Fin 4} {x : Fine[S]}
    (h : ∀ y, y = x ∨ y = x + unit _ μ ∨ y = x + unit _ ν ∨ y = x + unit _ μ + unit _ ν → S.ef y ∈ S.Ω l) :
    sp S.L S.k l ≤ plaqUnit S μ ν x := by
  have h1 := WalkFamilies.sp_le_vectorBlockSpacing S (x := x) (h x (Or.inl rfl))
  have h2 := WalkFamilies.sp_le_vectorBlockSpacing S (x := x + unit _ μ) (h _ (Or.inr (Or.inl rfl)))
  have h3 := WalkFamilies.sp_le_vectorBlockSpacing S (x := x + unit _ ν) (h _ (Or.inr (Or.inr (Or.inl rfl))))
  have h4 := WalkFamilies.sp_le_vectorBlockSpacing S (x := x + unit _ μ + unit _ ν) (h _ (Or.inr (Or.inr (Or.inr rfl))))
  exact le_min (le_min h1 h2) (le_min h3 h4)

theorem bondUnit_ge_sp {μ : Fin 4} {x : Fine[S]} (h0 : S.ef x ∈ S.Ω l) (h1 : S.ef (x + unit _ μ) ∈ S.Ω l) :
    sp S.L S.k l ≤ bondUnit S μ x :=
  le_min (WalkFamilies.sp_le_vectorBlockSpacing S h0) (WalkFamilies.sp_le_vectorBlockSpacing S h1)

/-- `c(a₀/a)² ≤ c(a₀/a_l)²` for `a ≥ a_l`. -/
theorem sq_ratio_mono {c a : ℝ} (hc : 0 ≤ c) (ha : sp S.L S.k l ≤ a) :
    c * (a0 S / a) ^ 2 ≤ c * (a0 S / sp S.L S.k l) ^ 2 := by
  have hl := Lattices.sp_pos (k := S.k) S.Lpos l
  have h0 := a0_pos S
  have : a0 S / a ≤ a0 S / sp S.L S.k l := div_le_div_of_nonneg_left h0.le hl ha
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg h0.le (hl.le.trans ha)) this 2) hc

end Units

section Fields

variable (S : SeqDom) {l : ℕ} (X : Set (Tor (ellT S.L S.mT))) {W : Set Fine[S]}

/-- The four bonds of a plaquette of `X` are bonds of `X`. -/
theorem plaq_restrict_eq (U : Cfg[S]) {μ ν : Fin 4} {x : Fine[S]} (hP : PlaqIn (fineSet S X) μ ν x) :
    plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) μ ν x = plaq U μ ν x := by
  obtain ⟨h0, hμ, hν, hμν⟩ := hP
  have hνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
  exact SmallPlaquettes.plaq_congr _ _ μ ν x (support_config_value_on S _ U μ x ⟨h0, hμ⟩)
    (support_config_value_on S _ U ν _ ⟨hμ, hμν⟩) (support_config_value_on S _ U μ _ ⟨hν, hνμ⟩)
    (support_config_value_on S _ U ν x ⟨h0, hν⟩)

/-- **The plaquettes on `□₀`.** -/
theorem cube_plaq (hXW : fineSet S X ⊆ W) (hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω l) (U : Cfg[S]) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀)
    (hplaq : ∀ μ ν x, μ ≠ ν → PlaqIn W μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ c₀ * (a0 S / plaqUnit S μ ν x) ^ 2)
    (μ ν : Fin 4) (x : Fine[S]) (hμν : μ ≠ ν) (hP : PlaqIn (fineSet S X) μ ν x) :
    hs ((plaq (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U)) μ ν x : Mat) - 1) ≤
      c₀ * (a0 S / sp S.L S.k l) ^ 2 := by
  rw [plaq_restrict_eq S X U hP]
  have hPW : PlaqIn W μ ν x := ⟨hXW hP.1, hXW hP.2.1, hXW hP.2.2.1, hXW hP.2.2.2⟩
  refine (hplaq μ ν x hμν hPW).trans (sq_ratio_mono S hc₀ (plaqUnit_ge_sp S fun y hy => ?_))
  rcases hy with rfl | rfl | rfl | rfl
  exacts [hXl _ hP.1, hXl _ hP.2.1, hXl _ hP.2.2.1, hXl _ hP.2.2.2]

/-- **`a_l‖𝓗‖ ≤ c₁` on `□₀`.** -/
theorem cube_form_sup (hXW : fineSet S X ⊆ W) (hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω l)
    (H : Form1 N (SequenceAverages.N0 S)) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hH : ∀ x ∈ W, ∀ μ, vectorBlockSpacing S x * ‖H μ x‖ ≤ c₁) :
    sp S.L S.k l * sup1On S X (formValue S X (restrictForm S X H)) ≤ c₁ := by
  classical
  have hl := Lattices.sp_pos (k := S.k) S.Lpos l
  have hsup : sup1On S X (formValue S X (restrictForm S X H)) ≤ c₁ / sp S.L S.k l := by
    refine (supOn_le_iff (div_nonneg hc₁ hl.le)).2 fun q hq => ?_
    have hq' : (q.1, q.2) ∈ supportBondSet S (fineSet S X) := hq
    simp only [formValue, dif_pos hq', restrictForm]
    rw [le_div_iff₀ hl]
    have h1 := WalkFamilies.sp_le_vectorBlockSpacing S (x := q.2) (hXl _ hq.1)
    have h2 := hH q.2 (hXW hq.1) q.1
    nlinarith [norm_nonneg (H q.1 q.2)]
  have := mul_le_mul_of_nonneg_left hsup hl.le
  rwa [mul_div_cancel₀ _ hl.ne'] at this

/-- **`a_l²‖∇_{U₀}𝓗‖ ≤ c₁` on `□₀`.** -/
theorem cube_form_grad (hXW : fineSet S X ⊆ W) (hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω l) (U : Cfg[S])
    (H : Form1 N (SequenceAverages.N0 S)) {c₁ : ℝ} (hc₁ : 0 ≤ c₁)
    (hH : ∀ x ∈ W, ∀ μ ν, PlaqIn (fineSet S X) ν μ x → vectorBlockSpacing S x ^ 2 *
      ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U ν x) (H μ (x + unit _ ν)) - H μ x)‖ ≤ c₁) :
    sp S.L S.k l ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
      (formValue S X (restrictForm S X H)) ≤ c₁ := by
  classical
  have hl := Lattices.sp_pos (k := S.k) S.Lpos l
  have hl2 : 0 < sp S.L S.k l ^ 2 := by positivity
  have hsup : supGradOn S X (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) U))
      (formValue S X (restrictForm S X H)) ≤ c₁ / sp S.L S.k l ^ 2 := by
    refine (supOn_le_iff (div_nonneg hc₁ hl2.le)).2 fun q hq => ?_
    obtain ⟨μ, ν, x⟩ := q
    obtain ⟨h0, hμ, hν, hμν⟩ := hq
    have hb1 : (ν, x + unit _ μ) ∈ supportBondSet S (fineSet S X) := ⟨hμ, hμν⟩
    have hb2 : (ν, x) ∈ supportBondSet S (fineSet S X) := ⟨h0, hν⟩
    have hU := support_config_value_on S _ U μ x ⟨h0, hμ⟩
    simp only [Transports.gradU, Dfw, formValue, dif_pos hb1, dif_pos hb2, restrictForm, hU]
    rw [le_div_iff₀ hl2]
    have h1 := WalkFamilies.sp_le_vectorBlockSpacing S (x := x) (hXl _ h0)
    have h2 := hH x (hXW h0) ν μ ⟨h0, hμ, hν, hμν⟩
    have hv := vectorBlockSpacing_pos S x
    have h12 : sp S.L S.k l ^ 2 ≤ vectorBlockSpacing S x ^ 2 := pow_le_pow_left₀ hl.le h1 2
    calc ‖(aC S)⁻¹ • (Ad (U μ x) (H ν (x + unit _ μ)) - H ν x)‖ * sp S.L S.k l ^ 2
        ≤ ‖(aC S)⁻¹ • (Ad (U μ x) (H ν (x + unit _ μ)) - H ν x)‖ * vectorBlockSpacing S x ^ 2 :=
          mul_le_mul_of_nonneg_left h12 (norm_nonneg _)
      _ ≤ c₁ := by rw [mul_comm]; exact h2
  have := mul_le_mul_of_nonneg_left hsup hl2.le
  rwa [mul_div_cancel₀ _ hl2.ne'] at this

/-- **`J(𝐔^Y)` is of the size `c₀` at scale `l` on `□₀`**, with `K = 0`, `ψ = 0`, `p = J`. -/
theorem cube_second_size (hG : G.LieInput) (βd : ℝ) (hXW : fineSet S X ⊆ W)
    (hXl : ∀ x ∈ fineSet S X, S.ef x ∈ S.Ω l) (U : Cfg[S]) (J : Form1 N (SequenceAverages.N0 S)) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (hJl : ∀ μ x, J μ x ∈ G.lieC)
    (hJ : ∀ μ x, x ∈ bondsOf W μ → bondUnit S μ x ^ 3 * ‖J μ x‖ ≤ c₀) :
    IsOfSize S hG βd X U l c₀ (formValue S X (restrictForm S X J)) := by
  classical
  have hl := Lattices.sp_pos (k := S.k) S.Lpos l
  have hl3 : 0 < sp S.L S.k l ^ 3 := by positivity
  set p := formValue S X (restrictForm S X J) with hp
  refine ⟨hc₀, 0, 0, p, ⟨fun _ _ _ _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ => (G.lieCSubmodule hG).zero_mem,
    fun μ x hI => ?_, fun μ x _ => ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => neg_zero.symm⟩⟩
  · have hb : (μ, x) ∈ supportBondSet S (fineSet S X) := hI.1
    simp only [p, formValue, dif_pos hb, restrictForm]
    exact hJl μ x
  · rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]; simp
  · have : sup2On S X (0 : Form2 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith [sq_nonneg (sp S.L S.k l)]
  · have : holder2On S X l U βd (0 : Form2 N (SequenceAverages.N0 S)) ≤ 0 :=
      (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
    nlinarith [sq_nonneg (sp S.L S.k l)]
  · have : sup0On S X (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun _ _ => by simp
    nlinarith [sq_nonneg (sp S.L S.k l)]
  · have : holder0On S X l U βd (0 : Form0 N (SequenceAverages.N0 S)) ≤ 0 :=
      (holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ => by simp [Ad]
    nlinarith [sq_nonneg (sp S.L S.k l)]
  · have hsup : supInteriorOn S X p ≤ c₀ / sp S.L S.k l ^ 3 := by
      refine (supOn_le_iff (div_nonneg hc₀ hl3.le)).2 fun q hI => ?_
      have hb : (q.1, q.2) ∈ supportBondSet S (fineSet S X) := hI.1
      simp only [p, formValue, dif_pos hb, restrictForm]
      rw [le_div_iff₀ hl3]
      have h1 := bondUnit_ge_sp S (l := l) (hXl _ hI.1.1) (hXl _ hI.1.2)
      have h2 := hJ q.1 q.2 ⟨hXW hI.1.1, hXW hI.1.2⟩
      have h13 : sp S.L S.k l ^ 3 ≤ bondUnit S q.1 q.2 ^ 3 := pow_le_pow_left₀ hl.le h1 3
      calc ‖J q.1 q.2‖ * sp S.L S.k l ^ 3 ≤ ‖J q.1 q.2‖ * bondUnit S q.1 q.2 ^ 3 :=
            mul_le_mul_of_nonneg_left h13 (norm_nonneg _)
        _ ≤ c₀ := by rw [mul_comm]; exact h2
    have := mul_le_mul_of_nonneg_left hsup hl3.le
    rwa [mul_div_cancel₀ _ hl3.ne'] at this

end Fields

end RetainedSmallField
end CoreLean

end
