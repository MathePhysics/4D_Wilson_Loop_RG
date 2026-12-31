module

public import CoreLean.WilsonLoop.Core.PullBackPairs

/-!
# Regular families of pairs

Supplement `def:regular-families`: the families of pairs of run B, holomorphic on the disc
`|ϑ| < 4`, whose points and pull-backs (`IsLocalShift.pullBack`) are representatives of the spaces
of the two runs, with the bounds of the forms of the Supplement on `X⁺` and, at the real
parameters, with the stronger exponent `β_b = (1 + β_d)/2`.

## Main definitions

* `plusDomain`: the set `X⁺` of the points within the `ℓ^∞`-distance `6a₀` of `X`.
* `IsLocalShift.IsRegularFamily`: Supplement `def:regular-families`.
* `IsLocalShift.familyPoint`: the point `q_i` of a family.

## Main statements

* `pairSpaceRep_one`: the trivial pair is a representative of `𝔘^c_j(X; α₀, α₁, γ₀)`.
* `IsLocalShift.IsRegularFamily.rep_point`, `IsLocalShift.IsRegularFamily.pullBack_rep_point`: the
  point of a regular family and its pull-back are pairs of the spaces of the two runs.
* `IsLocalShift.isRegularFamily_zero`: the constant family at the trivial configuration is a
  regular family, for all nonnegative constants.

## Implementation notes

* The scales are those of the Supplement: the scale `a_j`, `j ≥ 0`, is the index `j` of run A and
  the index `j + 1` of run B (`Lattices.SeqDom.sp_shift`).
* The forms are given on the whole torus (`BaseForms`); the conditions on the forms of run B read
  them on `X⁺` only, a family on `X⁺` being a family here after the extension by zero. The
  conditions on the pull-back read them through the map `Lt` in the place of `𝓛ᵀ` (see the module
  docstring of `Core/PullBackPairs.lean` on the locality).
* The conditions of holomorphy and reality read the four forms `(A', K, ψ, p)` of a family through
  `BaseForms.withoutBase`: the form of the base is not one of them.

## References

* Supplement `def:regular-families`, `eq:pull-back`.
* Core `def:pair-space`, `def:local-divergence-form`, `eq:local-divergence-size`.
-/

@[expose] public section

open Set Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The trivial pair is a representative -/

section Trivial

variable {S : SeqDom}

/-- **The trivial pair is a representative of `𝔘^c_j(X; α₀, α₁, γ₀)`** with the real part `1` and
the form `0` (Core `def:pair-space`), for nonnegative constants. The condition (iv) is
`RetainedSmallField.derivedBounds_one`. -/
theorem pairSpaceRep_one (Q : PairSetting hG S) (haV0 : 0 ≤ Q.P.aV0) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) {α₀ α₁ γ₀ : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hγ : 0 ≤ γ₀) :
    PairSpaceRep Q j X α₀ α₁ γ₀ (restrictPair S X 1 0) (restrictSupport S (fineSet S X) 1) 0 := by
  have hz : (0 : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hcfg : pairConfig S (restrictPair S X (1 : Config N (SequenceAverages.N0 S)) 0) = 1 :=
    supportedConfigValue_restrictSupport_one _
  have hform : formValue S X (0 : XBonds S X → Mat) = 0 := by
    funext μ x
    simp only [formValue]
    split <;> rfl
  have hplaq (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      hs ((plaq (1 : Config N (SequenceAverages.N0 S)) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k j) ^ 2 :=
    plaq_one_le S μ ν x h₀ j
  refine
    { second_mem := fun _ ↦ hz
      rep := fun _ ↦ by simp [restrictPair, restrictSupport, expU_zero]
      real_mem := fun _ ↦ G.carrier.one_mem
      real_plaq := fun μ ν x _ _ ↦ by
        rw [supportedConfigValue_restrictSupport_one]; exact hplaq μ ν x
      real_boxes := fun B _ ↦ ?_
      form_mem := fun _ ↦ hz
      form_sup := ?_
      form_grad := ?_
      plaq_bound := fun μ ν x _ _ ↦ by rw [hcfg]; exact hplaq μ ν x
      second_size := by
        change IsOfSize S hG Q.βd X _ j γ₀ (formValue S X 0)
        rw [hform]
        exact isOfSize_zero hG Q.βd X _ j hγ
      derived := by
        rw [supportedConfigValue_restrictSupport_one, hcfg]
        exact derivedBounds_one S Q.P haV0 Q.mc_le Q.m₁_le j X h₀ }
  · rw [supportedConfigValue_restrictSupport_one]
    have hK : 0 ≤ boxSide S j B / sp S.L S.k j * Q.Br * α₀ := by
      unfold boxSide
      exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (gridSide_pos S _ j).le) hsp.le) (zero_le_one.trans Q.one_le_Br)) h₀
    refine ⟨fun _ ↦ 1, fun _ _ ↦ 0, fun _ _ ↦ G.carrier.one_mem, fun _ _ _ _ ↦ ?_,
      fun _ _ _ _ ↦ by simpa using hK, fun _ _ _ _ _ _ _ ↦ by simpa using hK⟩
    simp [expU_zero]
  · rw [hform]
    exact (mul_nonpos_of_nonneg_of_nonpos hsp.le (sup1On_zero_nonpos X)).trans h₁
  · rw [hform]
    exact (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hsp.le 2)
      (supGradOn_zero_nonpos X _)).trans h₁

end Trivial

/-! ### The neighbourhood of a domain -/

/-- **The set `X⁺`** of Supplement `def:regular-families`: the points within the `ℓ^∞`-distance
`6a₀` of `X`, with the spacing `a₀` of the finest lattice of run A (the distance of the torus is
the `ℓ^∞`-distance). -/
def plusDomain (A : SeqDom) (X : Set (Tor (ellT A.L A.mT))) : Set (Tor (ellT A.L A.mT)) :=
  cthickening (6 * a0 A) X

theorem subset_plusDomain (A : SeqDom) (X : Set (Tor (ellT A.L A.mT))) : X ⊆ plusDomain A X :=
  self_subset_cthickening X

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  LatticePaths RetainedVariational WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {A : SeqDom} (s : A.IsLocalShift)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### Regular families of pairs -/

/-- **A regular family of scale `j` on `X` with the constants `(α₀, α₁, α_r)`** (Supplement
`def:regular-families`): a gauge field `U` of run B and holomorphic forms
`ϑ ↦ F ϑ = (A'_ϑ, K_ϑ, ψ_ϑ, p_ϑ)` of run B on `|ϑ| < 4`, read on `X⁺ = plusDomain A X`, with the
pairs `q_ϑ = (e^{ia_{-1}A'_ϑ}U, f^B_{𝔰_ϑ})` (`BaseForms.pairOn`) and their pull-backs
`P(q_ϑ, 𝔰_ϑ)` (`pullBack`, with the map `Lt` in the place of `𝓛ᵀ`), such that

* (i) `U` is a gauge field on the bonds of `X⁺` with `|U(∂p) - id| ≤ α_r(a_{-1}/a_j)²` at the
  plaquettes of `X⁺`;
* (ii) for every `ϑ`: `q_ϑ|_X` is a representative of `𝔘^{c,B}_j(X; α₀, α₁)` with the real part `U`
  and the form `A'_ϑ`; `A'_ϑ` has values in `𝔤^c` and its two numbers on `X⁺` are at most `α₁`;
  the five numbers of `𝔰_ϑ` on `X⁺`, with the transports of `U`, are at most `α₀/2`; and
  `P(q_ϑ, 𝔰_ϑ)|_X` is a representative of `𝔘^{c,A}_j(X; α₀, α₁)` with the real part `M(U)`, the
  form `Y_U(A'_ϑ)` and the forms `Π𝔰_ϑ`;
* (iii) for real `ϑ ∈ [-2, 2]`: the four forms have values in `𝔤` on `X⁺`, the two numbers of
  `A'_ϑ` on `X⁺` are at most `α₁/2`, the five numbers of `𝔰_ϑ` on `X⁺` with the exponent
  `β_b = (1 + β_d)/2` are at most `α₀/2`, and those of `Π𝔰_ϑ` on `X`, with the transports of
  `M(U)`, are at most `3α₀/4`.

The scale `a_j` is the index `j + 1` of run B and `j` of run A. The Hölder numbers on a set are
taken over the pairs whose smallest box lies in the set, as in `DivergenceFormsOn`. The point of
the family is `q_i` (`familyPoint`). -/
structure IsRegularFamily (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)) (j : ℕ)
    (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ αr : ℝ) (U : Config N (SequenceAverages.N0 s.fine))
    (F : ℂ → BaseForms N s.fine) : Prop where
  /-- (i) `U` is a gauge field on the bonds of `X⁺`. -/
  real_mem : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier
  /-- (i) The plaquettes of `U` on `X⁺`. -/
  plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
    hs ((plaq U μ ν x : Mat) - 1) ≤ αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2
  /-- The forms are holomorphic on `|ϑ| < 4`, where they are read. -/
  analyticAt : ∀ ϑ ∈ ball (0 : ℂ) 4,
    FormsAnalyticAt (S := s.fine) (plusDomain A X) (fun ϑ ↦ (F ϑ).withoutBase) ϑ
  /-- (ii) `A'_ϑ` has values in `𝔤^c` on the bonds of `X⁺`. -/
  form_mem : ∀ ϑ ∈ ball (0 : ℂ) 4, ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ,
    (F ϑ).A μ x ∈ G.lieC
  /-- (ii) `q_ϑ|_X` is a representative of `𝔘^{c,B}_j(X; α₀, α₁)` with the real part `U`. -/
  rep : ∀ ϑ ∈ ball (0 : ℂ) 4, PairSpaceRep QB (j + 1) X α₀ α₁ α₀ ((F ϑ).pairOn X U)
    (restrictSupport s.fine (fineSet s.fine X) U) (restrictForm s.fine X (F ϑ).A)
  /-- (ii) `a_j‖A'_ϑ‖_∞ ≤ α₁` on `X⁺`. -/
  form_sup : ∀ ϑ ∈ ball (0 : ℂ) 4,
    sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) (F ϑ).A ≤ α₁
  /-- (ii) `a_j²‖∇_UA'_ϑ‖_∞ ≤ α₁` on `X⁺`. -/
  form_grad : ∀ ϑ ∈ ball (0 : ℂ) 4,
    sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U (F ϑ).A ≤ α₁
  /-- (ii) The five numbers of `𝔰_ϑ` on `X⁺` are at most `α₀/2`. -/
  forms : ∀ ϑ ∈ ball (0 : ℂ) 4,
    DivergenceFormsOn s.fine hG QB.βd (plusDomain A X) U (j + 1) (α₀ / 2)
    ((F ϑ).second U) (F ϑ).K (F ϑ).ψ (F ϑ).p
  /-- (ii) `P(q_ϑ, 𝔰_ϑ)|_X` is a representative of `𝔘^{c,A}_j(X; α₀, α₁)` with the real part `M(U)`
  and the form `Y_U(A'_ϑ)`. -/
  pullBack_rep : ∀ ϑ ∈ ball (0 : ℂ) 4, PairSpaceRep QA j X α₀ α₁ α₀
    ((s.pullForms U Lt (F ϑ)).pairOn X (s.twoRunAverage U))
    (restrictSupport A (fineSet A X) (s.twoRunAverage U))
    (restrictForm A X (s.pullForms U Lt (F ϑ)).A)
  /-- (ii) The forms `Π𝔰_ϑ` show that the second entry of `P(q_ϑ, 𝔰_ϑ)` has the size `α₀` on `X`. -/
  pullBack_forms : ∀ ϑ ∈ ball (0 : ℂ) 4, DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j α₀
    ((s.pullForms U Lt (F ϑ)).second (s.twoRunAverage U)) (s.pullForms U Lt (F ϑ)).K
    (s.pullForms U Lt (F ϑ)).ψ (s.pullForms U Lt (F ϑ)).p
  /-- (iii) The forms have values in `𝔤` on `X⁺` at real `ϑ ∈ [-2, 2]`. -/
  real : ∀ t ∈ Icc (-2 : ℝ) 2, FormsReal (S := s.fine) G (plusDomain A X) (F t).withoutBase
  /-- (iii) `a_j‖A'_ϑ‖_∞ ≤ α₁/2` on `X⁺`. -/
  real_form_sup : ∀ t ∈ Icc (-2 : ℝ) 2,
    sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) (F t).A ≤ α₁ / 2
  /-- (iii) `a_j²‖∇_UA'_ϑ‖_∞ ≤ α₁/2` on `X⁺`. -/
  real_form_grad : ∀ t ∈ Icc (-2 : ℝ) 2,
    sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U (F t).A ≤ α₁ / 2
  /-- (iii) The five numbers of `𝔰_ϑ` on `X⁺` with the exponent `β_b = (1 + β_d)/2` are at most
  `α₀/2`. -/
  real_forms : ∀ t ∈ Icc (-2 : ℝ) 2,
    DivergenceFormsOn s.fine hG ((1 + QB.βd) / 2) (plusDomain A X) U
    (j + 1) (α₀ / 2) ((F t).second U) (F t).K (F t).ψ (F t).p
  /-- (iii) The five numbers of `Π𝔰_ϑ` on `X`, with the transports of `M(U)`, are at most
  `3α₀/4`. -/
  real_pullForms : ∀ t ∈ Icc (-2 : ℝ) 2, DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j
    (3 * α₀ / 4) ((s.pullForms U Lt (F t)).second (s.twoRunAverage U)) (s.pullForms U Lt (F t)).K
    (s.pullForms U Lt (F t)).ψ (s.pullForms U Lt (F t)).p

/-- **The point of a family**, the forms `F i` of `q_i` (Supplement `def:regular-families`). -/
def familyPoint (F : ℂ → BaseForms N s.fine) : BaseForms N s.fine :=
  F Complex.I

/-- The point `i` of the family lies in the disc `|ϑ| < 4` where the family is given. -/
theorem I_mem_ball_four : Complex.I ∈ ball (0 : ℂ) 4 := by
  rw [mem_ball_zero_iff, Complex.norm_I]
  norm_num

variable {s}

/-- The pair of the point of a regular family is a representative of `𝔘^{c,B}_j(X; α₀, α₁)`. -/
theorem IsRegularFamily.rep_point {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
    {F : ℂ → BaseForms N s.fine} (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) :
    (s.familyPoint F).pairOn X U ∈ pairSpace₂ QB (j + 1) X α₀ α₁ :=
  ⟨_, _, h.rep _ I_mem_ball_four⟩

/-- The pull-back of the point of a regular family is a pair of `𝔘^{c,A}_j(X; α₀, α₁)`. -/
theorem IsRegularFamily.pullBack_rep_point {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
    {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)} {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} {α₀ α₁ αr : ℝ} {U : Config N (SequenceAverages.N0 s.fine)}
    {F : ℂ → BaseForms N s.fine} (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F) :
    (s.pullForms U Lt (s.familyPoint F)).pairOn X (s.twoRunAverage U) ∈ pairSpace₂ QA j X α₀ α₁ :=
  ⟨_, _, h.pullBack_rep _ I_mem_ball_four⟩

/-- **The constant family of the zero forms at the trivial configuration is a regular family**, for
all nonnegative constants (the non-vacuity of Supplement `def:regular-families`). -/
theorem isRegularFamily_zero (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (hA : 0 ≤ QA.P.aV0) (hB : 0 ≤ QB.P.aV0)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)) (j : ℕ)
    (X : Set (Tor (ellT A.L A.mT))) {α₀ α₁ αr : ℝ} (h₀ : 0 ≤ α₀) (h₁ : 0 ≤ α₁) (hr : 0 ≤ αr) :
    s.IsRegularFamily QA QB Lt j X α₀ α₁ αr 1 fun _ ↦ 0 := by
  have hz : (0 : Mat) ∈ G.lieC := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have h0 : (0 : Mat) ∈ G.lie := G.zero_mem_lie
  have hsp := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have hsup := sup1On_zero_nonpos (N := N) (S := s.fine) (plusDomain A X)
  have hgrad := supGradOn_zero_nonpos (S := s.fine) (plusDomain A X) (1 : Config N _)
  have hrepB : PairSpaceRep QB (j + 1) X α₀ α₁ α₀ ((0 : BaseForms N s.fine).pairOn X 1)
      (restrictSupport s.fine (fineSet s.fine X) 1)
      (restrictForm s.fine X (0 : BaseForms N s.fine).A) := by
    simp only [BaseForms.pairOn, BaseForms.cfg_zero, BaseForms.second_zero]
    exact pairSpaceRep_one QB hB (j + 1) X h₀ h₁ h₀
  have hrepA : PairSpaceRep QA j X α₀ α₁ α₀
      ((s.pullForms 1 Lt 0).pairOn X (s.twoRunAverage 1))
      (restrictSupport A (fineSet A X) (s.twoRunAverage 1))
      (restrictForm A X (s.pullForms 1 Lt 0).A) := by
    simp only [BaseForms.pairOn, pullForms_zero, twoRunAverage_one, BaseForms.cfg_zero,
      BaseForms.second_zero]
    exact pairSpaceRep_one QA hA j X h₀ h₁ h₀
  have hfA : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage 1) j α₀
      ((s.pullForms 1 Lt 0).second (s.twoRunAverage 1)) (s.pullForms 1 Lt 0).K
      (s.pullForms 1 Lt 0).ψ (s.pullForms 1 Lt 0).p := by
    rw [pullForms_zero]
    exact BaseForms.divergenceFormsOn_zero _ _ _ _ h₀
  exact
    { real_mem := fun _ _ _ ↦ G.carrier.one_mem
      plaq := fun μ ν x _ _ ↦ plaq_one_le s.fine μ ν x hr (j + 1)
      analyticAt := fun _ _ ↦ ⟨fun _ _ _ ↦ analyticAt_const, fun _ _ _ _ _ ↦ analyticAt_const,
        fun _ _ ↦ analyticAt_const, fun _ _ _ ↦ analyticAt_const, fun _ _ _ ↦ analyticAt_const⟩
      form_mem := fun _ _ _ _ _ ↦ hz
      rep := fun _ _ ↦ hrepB
      form_sup := fun _ _ ↦ (mul_nonpos_of_nonneg_of_nonpos hsp.le hsup).trans h₁
      form_grad := fun _ _ ↦ (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hsp.le 2) hgrad).trans h₁
      forms := fun _ _ ↦ BaseForms.divergenceFormsOn_zero _ _ _ _ (by positivity)
      pullBack_rep := fun _ _ ↦ hrepA
      pullBack_forms := fun _ _ ↦ hfA
      real := fun _ _ ↦ ⟨fun _ _ _ ↦ h0, fun _ _ _ _ _ ↦ h0, fun _ _ ↦ h0, fun _ _ _ ↦ h0,
        fun _ _ _ ↦ h0⟩
      real_form_sup := fun _ _ ↦ (mul_nonpos_of_nonneg_of_nonpos hsp.le hsup).trans (by positivity)
      real_form_grad := fun _ _ ↦
        (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hsp.le 2) hgrad).trans (by positivity)
      real_forms := fun _ _ ↦ BaseForms.divergenceFormsOn_zero _ _ _ _ (by positivity)
      real_pullForms := fun _ _ ↦ by
        rw [pullForms_zero]
        exact BaseForms.divergenceFormsOn_zero _ _ _ _ (by positivity) }

end Lattices.SeqDom.IsLocalShift

end CoreLean
