module

public import CoreLean.WilsonLoop.Core.FreeFieldPairs
public import CoreLean.WilsonLoop.Core.DerivedFamily

/-!
# The join of a pair with a free field over the trivial pair

Supplement `lem:free-field-pairs` over the trivial pair, in the joined class `derivedOver`: a pair
`(e^{ia₀𝐀}, 𝐉)` over the gauge field `1`, with a small field and a second entry of a small size, is
joined to real pairs within the sets `𝔈°_j(X; ρ̄)`. The family is explicit: every form `M` of the
pair (the field, the second entry and the forms `K`, `ψ`, `p` of the second entry) is replaced by
`matLine M z = ½(M + M*) + z (-i/2)(M - M*)`, which is `M` at `z = i`, real at real `z`, and an
average of `M` and its adjoint on the segment from `-i` to `i`. The conditions of a free field are
linear in the forms over a real gauge field, so that they hold on the whole segment with the same
bounds.

## Main statements

* `DivergenceFormsOn.segment`, `IsFreeField.segment`: the bounds of a divergence form and of a free
  field over a real gauge field hold on the segment.
* `IsFreeField.joinedToReal_trivialRoot`: the join of a pair with a free field over the trivial root
  within the deep pairs.
* `freeField_mem_derivedOver_trivialRoot`: such a pair, if it is a representative of
  `𝔘^c_j(X; α₀, α₁)` over the gauge field `1`, is a pair of `derivedOver`.

## Implementation notes

* `freeField_mem_deepRepOver` is the statement over an arbitrary root of the pointwise class
  `deepRepOver`, which contains `derivedOver` (`derivedOver_subset_deepRepOver`). Over a root at
  complex data a join would move the root as well; the trivial root is fixed along the family.
* `JoinedToReal` is the join to real pairs by which `derivedOver` reads the "Continuation along a
  formation" of Core `def:other-terms`. In the maintainers' reading of Core `def:derived-terms`
  (MathePhysics/4D_Wilson_Loop_RG#114) the join is part of the formation, so that `derivedOver`
  is the set `𝔓_j(X)` of the Supplement's lemma, and `freeField_mem_derivedOver_trivialRoot` is
  its conclusion over the trivial pair; membership in the larger pointwise class `deepRepOver`
  follows.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:derived-terms`, `def:evaluation-pairs`, `def:other-terms`, `def:local-divergence-form`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete RetainedGauge LatticePaths MultiscaleAverages WalkLocal RetainedUnit WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The line of a matrix is the matrix at `i`. Unlike in `matLine_I`, the matrix need not lie in
`𝔤^c`. -/
theorem matLine_apply_I (M : Mat) : matLine M Complex.I = M := by
  rw [matLine, smul_smul, show Complex.I * (-Complex.I / 2) = 1 / 2 by
    linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← smul_add, add_add_sub_cancel,
    ← two_smul ℂ M, smul_smul, one_div_mul_cancel two_ne_zero, one_smul]

/-! ### The bounds on the segment -/

section Segment

variable {y : ℝ} {U : Config N (SequenceAverages.N0 S)} {j : ℕ}

omit [NeZero N] in
/-- The supremum of a form on the segment is at most that of the form. -/
theorem supOn_norm_matLine_le {ι : Type*} [Finite ι] (P : ι → Prop) (f : ι → Mat)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    supOn P (fun i ↦ ‖matLine (f i) (y * Complex.I)‖) ≤ supOn P fun i ↦ ‖f i‖ :=
  (supOn_le_iff (supOn_nonneg fun _ ↦ norm_nonneg _)).2 fun _ hi ↦
    (norm_matLine_segment _ hy).trans (le_supOn (f := fun i ↦ ‖f i‖) hi)

/-- The Hölder number of a form on the segment, with the transports of a real gauge field, is at
most that of the form. -/
theorem holderNormOn_matLine_le (hU : ∀ μ x, U μ x ∈ G.carrier) {ι : Type*} [Finite ι] (β : ℝ)
    (f : ι → Form0 N (SequenceAverages.N0 S))
    (P : ι → Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S) → Prop)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    holderNormOn S.L j U β (fun i x ↦ matLine (f i x) (y * Complex.I)) P ≤
      holderNormOn S.L j U β f P := by
  refine (holderNormOn_le_iff holderNormOn_nonneg).2 fun i x x' γ hP hx hd hγ ↦ ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    ((holderNormOn_le_iff holderNormOn_nonneg).1 le_rfl i x x' γ hP hx hd hγ)
  rw [← matLine_Ad (hol_mem_G G fun t _ ↦ val_mem_G G hU t), ← matLine_sub]
  exact norm_matLine_segment _ hy

/-- **The forms of a second entry on the segment** (Core `def:local-divergence-form`): over a real
gauge field, if `𝐉 = D^*_U K + D_U ψ + p` is of the size `γ` with the forms `K`, `ψ`, `p`, then so
are the matrices `matLine 𝐉 z` with the forms `matLine K z`, `matLine ψ z`, `matLine p z`, at every
point `z` of the segment from `-i` to `i`. -/
theorem _root_.CoreLean.RetainedSmallField.DivergenceFormsOn.segment
    (hU : ∀ μ x, U μ x ∈ G.carrier) {β γ : ℝ} {X : Set (Tor (ellT S.L S.mT))}
    {J p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} (h : DivergenceFormsOn S hG β X U j γ J K ψ p)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    DivergenceFormsOn S hG β X U j γ (fun μ x ↦ matLine (J μ x) (y * Complex.I))
      (fun μ ν x ↦ matLine (K μ ν x) (y * Complex.I)) (fun x ↦ matLine (ψ x) (y * Complex.I))
      fun μ x ↦ matLine (p μ x) (y * Complex.I) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  have hgo {i : ℕ} {a b : ℝ} (hab : a ≤ b) (hb : sp S.L S.k j ^ i * b ≤ γ) :
      sp S.L S.k j ^ i * a ≤ γ := (mul_le_mul_of_nonneg_left hab (pow_pos hs _).le).trans hb
  exact
    { K_mem := fun μ ν x hne hx ↦ matLine_mem hG (h.K_mem μ ν x hne hx) _
      ψ_mem := fun x hx ↦ matLine_mem hG (h.ψ_mem x hx) _
      p_mem := fun μ x hx ↦ matLine_mem hG (h.p_mem μ x hx) _
      eq := fun μ x hx ↦ by
        rw [matLine_Ds2 hU, matLine_D0 hU, ← matLine_add, ← matLine_add, ← h.eq μ x hx]
      K_sup := hgo (supOn_norm_matLine_le _ (fun q : Fin 4 × Fin 4 × _ ↦ K q.1 q.2.1 q.2.2) hy)
        h.K_sup
      K_holder := hgo (holderNormOn_matLine_le hU β (fun q : Fin 4 × Fin 4 ↦ K q.1 q.2) _ hy)
        h.K_holder
      ψ_sup := hgo (supOn_norm_matLine_le _ ψ hy) h.ψ_sup
      ψ_holder := hgo (holderNormOn_matLine_le hU β (fun _ : Unit ↦ ψ) _ hy) h.ψ_holder
      p_sup := hgo (supOn_norm_matLine_le _ (fun q : Fin 4 × _ ↦ p q.1 q.2) hy) h.p_sup
      K_skew := fun μ ν x hne hx ↦ by rw [h.K_skew μ ν x hne hx, matLine_neg] }

/-- **A free field on the segment** (Core `def:evaluation-pairs`(iv)): over a real gauge field, the
field and the second entry of a free field are replaced by averages of themselves and their
adjoints, which are a free field with the same numbers. -/
theorem IsFreeField.segment {Q : PairSetting hG S} {ρ : StepRadii} {X : Set (Tor (ellT S.L S.mT))}
    (hU : ∀ μ x, U μ x ∈ G.carrier) {A J : Form1 N (SequenceAverages.N0 S)}
    (h : IsFreeField Q ρ j X U A J) (hy : y ∈ Icc (-1 : ℝ) 1) :
    IsFreeField Q ρ j X U (fun μ x ↦ matLine (A μ x) (y * Complex.I))
      fun μ x ↦ matLine (J μ x) (y * Complex.I) := by
  have hs := Lattices.sp_pos (k := S.k) S.Lpos j
  obtain ⟨hγ, K, ψ, p, hK⟩ := h.second
  refine ⟨fun μ x ↦ matLine_mem hG (h.form_mem μ x) _,
    (mul_le_mul_of_nonneg_left ?_ hs.le).trans h.form_sup,
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans h.form_grad, hγ, _, _, _, hK.segment hU hy⟩
  · exact supOn_norm_matLine_le _ (fun q : Fin 4 × _ ↦ A q.1 q.2) hy
  · have hg (q : Fin 4 × Fin 4) (x) :
        Transports.gradU (aC S) U (fun μ x ↦ matLine (A μ x) (y * Complex.I)) q x =
          matLine (Transports.gradU (aC S) U A q x) (y * Complex.I) :=
      matLine_D0 hU (A q.2) _ q.1 x
    unfold supGradOn
    simp only [hg]
    exact supOn_norm_matLine_le _
      (fun q : Fin 4 × Fin 4 × _ ↦ Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2) hy

end Segment

/-! ### The pair with a free field over the trivial root -/

section TrivialRoot

variable {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)}
  {j k' : ℕ} {X : Set (Tor (ellT S.L S.mT))} {A J p : Form1 N (SequenceAverages.N0 S)}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}

/-- **The pair with a free field over the trivial root is a deep pair** (Supplement
`lem:free-field-pairs` over the trivial pair), with its field `𝐀` as the form `A'` and with the
forms `K`, `ψ`, `p` of its second entry, for a second entry of the size `r̄₀/(2C_J)`. -/
theorem IsFreeField.isDeepPair_trivialRoot (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (h𝓡 : trivialRoot S N k' ∈ 𝓡₀) (hj : j ≤ k')
    (h : IsFreeField Q (ρ.const r₀ r₁ c) j X 1 A J)
    (hK : DivergenceFormsOn S hG Q.βd X 1 j (r₀ / ρ.CJ / 2) J K ψ p) :
    IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X
      (⟨j, fun _ ↦ univ, X, expMul (aC S) A 1, J, 1⟩, ⟨A, K, ψ, p, 0⟩) := by
  have hr : ρ.IsFreeFieldRadii r₀ r₁ := StepRadii.IsValid.isFreeFieldRadii (Cα := max 1 (r₀ / r₁)) hρ
  have hq := h.explicit_trivial hρ
    (div_nonneg (div_nonneg hr.r₀_nonneg (zero_le_one.trans hr.one_le_CJ)) zero_le_two) hK
  rw [← DirectAction.move_eq_expMul] at hq ⊢
  exact IsFreeField.isDeepPair (r := trivialRoot S N k') (Ω := fun _ ↦ univ)
    (F₀ := ⟨0, 0, 0, 0, 0⟩) h hr h𝓡
    ⟨hj, rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ X⟩
    (hr.isExplicit_trivial Q j X) (fun _ _ _ _ ↦ mem_univ _) ⟨rfl, fun _ _ _ _ _ _ ↦ mem_univ _⟩
    (hr.hasBaseForm_one hρ.one_le_Kreg hρ.reg_nonneg rfl rfl rfl) hq

/-- **The join of a pair with a free field over the trivial root** (Supplement
`lem:free-field-pairs` over the trivial pair, in the joined class): the pair `(e^{ia₀𝐀}, 𝐉)` over
the gauge field `1`, with its field as the form `A'` and the forms of its second entry, is joined to
real pairs within `𝔈°_j(X; ρ̄)` (`IsDeepPair`), by the family `z ↦ matLine · z` of all the forms.
The second entry has values in `𝔤^c` on all bonds, and is of the size `r̄₀/(2C_J)` with the forms
`K`, `ψ`, `p`. -/
theorem IsFreeField.joinedToReal_trivialRoot (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (h𝓡 : trivialRoot S N k' ∈ 𝓡₀) (hj : j ≤ k')
    (h : IsFreeField Q (ρ.const r₀ r₁ c) j X 1 A J) (hJ : ∀ μ x, J μ x ∈ G.lieC)
    (hK : DivergenceFormsOn S hG Q.βd X 1 j (r₀ / ρ.CJ / 2) J K ψ p) :
    JoinedToReal G {p | IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X p}
      (⟨j, fun _ ↦ univ, X, expMul (aC S) A 1, J, 1⟩, ⟨A, K, ψ, p, 0⟩) := by
  have hone (μ : Fin 4) (x) : (1 : Config N (SequenceAverages.N0 S)) μ x ∈ G.carrier :=
    G.carrier.one_mem
  have hl (M : Mat) (z : ℂ) : AnalyticAt ℂ (fun z ↦ matLine M z) z :=
    analyticAt_matLine _ analyticAt_id
  refine ⟨fun z ↦ ⟨j, fun _ ↦ univ, X, expMul (aC S) (fun μ x ↦ matLine (A μ x) z) 1,
      fun μ x ↦ matLine (J μ x) z, 1⟩, fun z ↦ BaseForms.line ⟨A, K, ψ, p, 0⟩ z, ?_, ?_,
    fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun y _ ↦ ⟨?_, fun _ _ ↦ hl _ _, ?_⟩, .of_forall fun t ↦ ⟨?_, ?_⟩,
    fun y hy ↦ (h.segment hone hy).isDeepPair_trivialRoot hρ h𝓡 hj (hK.segment hone hy)⟩
  · simp only [matLine_apply_I]
  · simp only [BaseForms.line, matLine_apply_I]
  · exact expMul_family_analyticAt (aC S) (fun _ ↦ 1) (fun z μ x ↦ matLine (A μ x) z)
      (fun _ _ ↦ analyticAt_const) fun _ _ ↦ hl _ _
  · exact ⟨fun _ _ _ ↦ hl _ _, fun _ _ _ _ _ ↦ hl _ _, fun _ _ ↦ hl _ _, fun _ _ _ ↦ hl _ _,
      fun _ _ _ ↦ analyticAt_const⟩
  · exact fun μ x ↦ ⟨expMul_mem_carrier (a0 S) (fun μ x ↦ matLine_real hG (h.form_mem μ x) t)
      hone μ x, matLine_real hG (hJ μ x) t⟩
  · exact ⟨fun μ x _ ↦ matLine_real hG (h.form_mem μ x) t,
      fun μ ν x hne hx ↦ matLine_real hG (hK.K_mem μ ν x hne hx) t,
      fun x hx ↦ matLine_real hG (hK.ψ_mem x hx) t,
      fun μ x hx ↦ matLine_real hG (hK.p_mem μ x hx) t, fun _ _ _ ↦ G.zero_mem_lie⟩

/-- **Supplement `lem:free-field-pairs` over the trivial pair, in the joined class**: let `𝐀` be a
`1`-form with values in `𝔤^c` on the bonds of `X` and with `a_j‖𝐀‖_∞, a_j²‖∇𝐀‖_∞ ≤ ρ̄₂ = c r̄₀` on
`X`, and let the pair `q` with the links `e^{ia₀𝐀}` on the bonds of `X` be, over the gauge field
`1`, a representative of `𝔘^c_j(X; α₀, α₁)`. Then `q` with the gauge field `1` is a pair of
`𝔓_j(X)` (`derivedOver`), if the trivial pair is a root.

Assumed of the numbers: `α₀ ≤ r̄₀/(2C_J)` (Core `eq:pairs-machinery`), and that the radii
`ρ.const r₀ r₁ c` are valid (`StepRadii.IsValid`), with the constant `C_α = max(1, r̄₀/r̄₁)`.
`IsFreeField.explicit_trivial` needs the latter; of the radii `freeField_mem_deepRepOver`, in the
larger class, assumes `StepRadii.IsFreeFieldRadii` only. -/
theorem freeField_mem_derivedOver_trivialRoot (hρ : (ρ.const r₀ r₁ c).IsValid N S.L)
    (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (h𝓡 : trivialRoot S N k' ∈ 𝓡₀) (hj : j ≤ k')
    (hA : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X A ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X 1 A ≤ c * r₀)
    {q : RetainedSmallField.PairOn (N := N) S X}
    (hq : q.1 = restrictSupport S (fineSet S X) (expMul (aC S) A 1)) {A' : XBonds S X → Mat}
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ q (restrictSupport S (fineSet S X) 1) A') :
    (q, restrictSupport S (fineSet S X) 1) ∈ derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X := by
  have hJ0 : 0 ≤ r₀ / ρ.CJ :=
    div_nonneg (hρ.ρ₀_nonneg 0) (zero_le_one.trans hρ.one_le_CJ)
  have hα : α₀ ≤ r₀ / ρ.CJ / 2 := by rwa [div_div, mul_comm]
  have hsize := hrep.second_size.mono hα
  rw [show supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) 1) =
    (1 : Config N (SequenceAverages.N0 S)) from one_value S X] at hsize
  obtain ⟨-, K, ψ, p, hK⟩ := id hsize
  -- the field extended by zero from the bonds of `X`
  have hon (μ x) (hx : x ∈ bondsOf (fineSet S X) μ) :
      formValue S X (restrictForm S X A) μ x = A μ x := formValue_on S _ hx
  have hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X 1 (formValue S X (restrictForm S X A))
      (formValue S X q.2) :=
    ⟨formValue_restrictForm_mem hA, by rwa [sup1On_congr hon], by rwa [supGradOn_congr hon],
      hsize.mono (half_le_self hJ0)⟩
  have hJ (μ x) : formValue S X q.2 μ x ∈ G.lieC := by
    unfold formValue
    split_ifs
    exacts [hrep.second_mem _, G.lie_subset_lieC G.zero_mem_lie]
  refine ⟨_, _, hfree.joinedToReal_trivialRoot hρ h𝓡 hj hJ hK, ?_,
    fun b _ ↦ (formValue_on S q.2 b.property).symm, rfl, A', hrep⟩
  rw [hq, ← DirectAction.move_eq_expMul, ← DirectAction.move_eq_expMul,
    restrictSupport_move_formValue_restrictForm]

end TrivialRoot

end CoreLean.WilsonLoop
