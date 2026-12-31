module

public import CoreLean.RAF14
public import CoreLean.WilsonLoop.Core.CurlAverage
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.OldTermDomain
public import CoreLean.WilsonLoop.Core.RetainedDerivedCharts
public import CoreLean.WilsonLoop.Core.TwoFormAverageMap
public import CoreLean.WilsonLoop.Core.TwoLocalSequences
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage

/-!
# The pull-back of pairs

Supplement `sec:regular-pair-tests`. To compare an old term of the two runs, a pair of run B with
the real part `U`, `q = (e^{ia_{-1}A'}U, f^B_𝔰)`, `𝔰 = (K, ψ, p)`, is sent to the pair of run A

  `P(q, 𝔰) = (e^{ia₀Y_U(A')}M(U), f^A_{Π𝔰})`  (`eq:pull-back`),

with the field `Y_U(A') = Q(U)A' + a₀⁻¹C(U; a_{-1}A')` of `eq:moved-average-field` and the map
`Π𝔰 = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of `eq:divergence-source-map`.

## Main definitions

* The average `Q^{(2)}_1` of `2`-forms from `T^{(-1)}` to `T^{(0)}`, as a linear map, is
  `MultiscaleAverages.firstQ2` of `Core/TwoFormAverageMap.lean`.
* `IsLocalShift.twoRunAverage`: the first average `M(U)` of run B, with the logarithm.
* `IsLocalShift.pullForms`: the forms `(Y_U(A'), Π𝔰)` of run A; `IsLocalShift.pullBack`: the pair
  `P(q, 𝔰)` of `eq:pull-back`.
* The zero forms (`Zero (BaseForms N S)`), the four forms without the base
  (`BaseForms.withoutBase`) and the pair of forms on a domain (`BaseForms.pairOn`).

## Main statements

* `IsLocalShift.analyticAt_pullBack`: the pull-back is holomorphic in the forms, where `Y_U` is;
  `IsLocalShift.exists_analyticAt_pullBack`: near the field zero, for a gauge field with the local
  analyticity of its averages.
* `IsLocalShift.twoRunAverage_cfg_apply`: `M(e^{ia_{-1}A'}U)` is the configuration of the
  pull-back transformed by the site factors (Supplement `lem:moved-average`(i)).

## Implementation notes

* The scales are those of the Supplement: the scale `a_j`, `j ≥ 0`, is the index `j` of run A and
  the index `j + 1` of run B (`Lattices.SeqDom.sp_shift`). The statements on run B are written in
  its own indices.
* The forms are given on the whole torus (`BaseForms`).
* The transpose `𝓛ᵀ` of the lift of Supplement `lem:form-lift` is a parameter `Lt` of the
  pull-back and of the regular families: the definitions, the zero laws (`pullForms_zero`), the
  holomorphy (`analyticAt_pullBack`) and the site factors (`twoRunAverage_cfg_apply`) hold for
  every complex-linear map in its place. The locality of the pull-back does not: the Supplement's
  `𝓛ᵀ` has the range `3a₀` (Supplement `sec:regular-pair-tests`, the paragraph before
  `eq:pull-back`), so that the pull-back on `X` reads the forms of run B on `X⁺` only, while a
  general `Lt` reads `p` everywhere. The specialisation of `Lt` to the transpose
  `MultiscaleAverages.straightLiftT` of the lift (at the level `0`, cast to the lattice of run A)
  is not made here.
* The form of the base which `BaseForms` carries (Core `def:evaluation-pairs`) is not one of the
  forms of a regular family: the pull-back has the base form zero (`pullForms_base`), and the
  conditions of a regular family read its forms through `BaseForms.withoutBase`.
* Simp rules. The projections of the zero forms, of `BaseForms.withoutBase` and of `pullForms`
  (five each) are companion simp rules of the definitions here, for the users of the pull-back
  (those of `Form2.cast`, `Form2.castₗ` and `Q2stepₗ` are in `Core/TwoFormAverageMap.lean`);
  the zero law `pullForms_zero` is proved from the first and the third group, with
  `BaseForms.ext`.
* Not stated here: the covariance of the pull-back of the whole pair under the gauge
  transformations of run B (Supplement `lem:moved-average`(i) gives the configuration only,
  `twoRunAverage_cfg_apply`), which needs the actual lift.

## References

* Supplement `eq:pull-back`, `eq:moved-average-field`, `lem:moved-average`(i)–(ii),
  `def:two-run-step`(ii), `eq:divergence-source-map`.
* Core `def:local-divergence-form`, `eq:local-divergence-size`.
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

/-! ### The forms of a pair -/

section Forms

variable {S : SeqDom}

omit [NeZero N] in
/-- Two families of forms are equal when their five forms are. -/
@[ext]
theorem BaseForms.ext {F F' : BaseForms N S} (hA : F.A = F'.A) (hK : F.K = F'.K)
    (hψ : F.ψ = F'.ψ) (hp : F.p = F'.p) (hbase : F.base = F'.base) : F = F' := by
  cases F; cases F'; congr

/-- The zero forms, with the form of the base zero. -/
instance : Zero (BaseForms N S) :=
  ⟨{ A := 0, K := 0, ψ := 0, p := 0, base := 0 }⟩

omit [NeZero N] in
@[simp] theorem BaseForms.zero_A : (0 : BaseForms N S).A = 0 := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.zero_K : (0 : BaseForms N S).K = 0 := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.zero_ψ : (0 : BaseForms N S).ψ = 0 := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.zero_p : (0 : BaseForms N S).p = 0 := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.zero_base : (0 : BaseForms N S).base = 0 := rfl

/-- **The four forms `(A', K, ψ, p)` of the explicit conditions**, with the form of the base
replaced by zero. The regular families of Supplement `def:regular-families` carry these four forms
only; their conditions of holomorphy and reality are read on this projection. -/
def BaseForms.withoutBase (F : BaseForms N S) : BaseForms N S :=
  { F with base := 0 }

omit [NeZero N] in
@[simp] theorem BaseForms.withoutBase_A (F : BaseForms N S) : F.withoutBase.A = F.A := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.withoutBase_K (F : BaseForms N S) : F.withoutBase.K = F.K := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.withoutBase_ψ (F : BaseForms N S) : F.withoutBase.ψ = F.ψ := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.withoutBase_p (F : BaseForms N S) : F.withoutBase.p = F.p := rfl
omit [NeZero N] in
@[simp] theorem BaseForms.withoutBase_base (F : BaseForms N S) : F.withoutBase.base = 0 := rfl

omit [NeZero N] in
/-- The configuration of the zero forms is the gauge field. -/
@[simp]
theorem BaseForms.cfg_zero (U : Config N (SequenceAverages.N0 S)) : (0 : BaseForms N S).cfg U = U :=
  expMul_zero_left _ U

/-- **The pair on the bonds of `X`** of the forms `(A', K, ψ, p)` over the gauge field `U`:
`(e^{ia₀A'}U, D^*_UK + D_Uψ + p)`, restricted to `X`. -/
def BaseForms.pairOn (F : BaseForms N S) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) :
    RetainedSmallField.PairOn (N := N) S X :=
  restrictPair S X (F.cfg U) (F.second U)

omit [NeZero N] in
/-- **The five numbers of the zero forms vanish**: they are of every size, with respect to every
gauge field (Core `def:local-divergence-form`). -/
theorem BaseForms.divergenceFormsOn_zero (βd : ℝ) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (j : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    DivergenceFormsOn S hG βd X U j γ ((0 : BaseForms N S).second U) 0 0 0 := by
  have hz := GaugeGroup.lie_subset_lieC G.zero_mem_lie
  have hA (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W (0 : Mat) = 0 := by simp [Ad]
  have hgo {T : ℝ} (k : ℕ) (hT : T ≤ 0) : sp S.L S.k j ^ k * T ≤ γ :=
    (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (Lattices.sp_pos S.Lpos j).le k) hT).trans hγ
  exact
    { K_mem := fun _ _ _ _ _ ↦ hz
      ψ_mem := fun _ _ ↦ hz
      p_mem := fun _ _ _ ↦ hz
      eq := fun _ _ _ ↦ rfl
      K_sup := hgo 2 ((supOn_le_iff le_rfl).2 fun _ _ ↦ by simp)
      K_holder := hgo 2 ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ ↦ by simp [hA])
      ψ_sup := hgo 2 ((supOn_le_iff le_rfl).2 fun _ _ ↦ by simp)
      ψ_holder := hgo 2 ((holderNormOn_le_iff le_rfl).2 fun _ _ _ _ _ _ _ _ ↦ by simp [hA])
      p_sup := hgo 3 ((supOn_le_iff le_rfl).2 fun _ _ ↦ by simp)
      K_skew := fun _ _ _ _ _ ↦ neg_zero.symm }

omit [NeZero N] in
/-- The second entry of the zero forms vanishes. -/
@[simp]
theorem BaseForms.second_zero (U : Config N (SequenceAverages.N0 S)) :
    (0 : BaseForms N S).second U = 0 := by
  funext μ x
  simp [BaseForms.second, Ds2, D0, Dfw, Dbw, Ad]

omit [NeZero N] in
/-- The sup norm of the zero `1`-form on a set vanishes. -/
theorem sup1On_zero_nonpos (X : Set (Tor (ellT S.L S.mT))) :
    sup1On S X (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
  (supOn_le_iff le_rfl).2 fun _ _ ↦ by simp

omit [NeZero N] in
/-- The sup norm of the covariant gradient of the zero `1`-form on a set vanishes. -/
theorem supGradOn_zero_nonpos (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) :
    supGradOn S X U (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
  (supOn_le_iff le_rfl).2 fun _ _ ↦ by simp [Transports.gradU, Dfw, Ad]

end Forms

end WilsonLoop

/-! ### The pull-back -/

namespace Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField PairConcrete
  LatticePaths RetainedVariational WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {A : SeqDom} (s : A.IsLocalShift)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The spacing of the finest lattice of run A is `L` times that of run B. -/
theorem aC_eq_mul_aC_fine : aC A = ((2 * hS A + 1 : ℕ) : ℂ) * aC s.fine := by
  have hL : ((2 * hS A + 1 : ℕ) : ℝ) = A.L := by exact_mod_cast (SequenceAverages.L_eq A).symm
  have hL0 : (A.L : ℝ) ≠ 0 := by exact_mod_cast A.Lpos.ne'
  simp only [aC, a0, eta, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hL]
  congr 1
  field_simp
  ring

/-- **`M(U)`**, the first average of run B with the logarithm (Supplement
`def:two-local-sequences`(iii), Core `eq:average-of-product`), a configuration of the finest lattice
`T^{(0)}` of run A. -/
def twoRunAverage (U : Config N (SequenceAverages.N0 s.fine)) : Config N (SequenceAverages.N0 A) :=
  firstAverage (h := hS A) (m := A.mT) (k := A.k) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U

omit [NeZero N] in
/-- The average of the trivial configuration is trivial. -/
@[simp]
theorem twoRunAverage_one : s.twoRunAverage (1 : Config N (SequenceAverages.N0 s.fine)) = 1 := by
  have h := (RetainedUnit.hasFDerivAt_Mpow_one (N := N) (hS A) A.mT (A.k + 1) 1 1).2
  rw [smul_zero, AverageHolo.moveC_zero] at h
  unfold twoRunAverage firstAverage
  exact (congrArg (Config.cast (nn_succ_succ (hS A) A.mT A.k 0)) h).trans (Config.cast_one _)

/-- **The forms of the pull-back** (Supplement `eq:pull-back`): the field `Y_U(A')` of
`eq:moved-average-field` at the base `U`, and the forms `Π𝔰 = (Q^{(2)}_1K, Q'_1ψ, 𝓛ᵀp)` of
`eq:divergence-source-map` at `U`, with the map `Lt` in the place of `𝓛ᵀ`. -/
def pullForms (U : Config N (SequenceAverages.N0 s.fine))
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (F : BaseForms N s.fine) : BaseForms N A where
  A := firstMovedField (h := hS A) (m := A.mT) (k := A.k) U (aC s.fine) F.A
  K := firstQ2 (h := hS A) (m := A.mT) (k := A.k) U F.K
  ψ := firstQp (h := hS A) (m := A.mT) (k := A.k) U F.ψ
  p := Lt F.p
  base := 0

/-- **The pull-back `P(q, 𝔰)` of a pair of run B to run A** (Supplement `eq:pull-back`): for the
pair `q = (e^{ia_{-1}A'}U, f^B_𝔰)` with the forms `F = (A', 𝔰)`, the pair
`(e^{ia₀Y_U(A')}M(U), f^A_{Π𝔰})`, `f^A_{Π𝔰} = D^*_{M(U)}Q^{(2)}_1K + D_{M(U)}Q'_1ψ + 𝓛ᵀp`. -/
def pullBack (U : Config N (SequenceAverages.N0 s.fine))
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (F : BaseForms N s.fine) : Config N (SequenceAverages.N0 A) × Form1 N (SequenceAverages.N0 A) :=
  ((s.pullForms U Lt F).cfg (s.twoRunAverage U), (s.pullForms U Lt F).second (s.twoRunAverage U))

variable {s} {U : Config N (SequenceAverages.N0 s.fine)}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
  {F : BaseForms N s.fine}

omit [NeZero N] in
@[simp] theorem pullForms_A : (s.pullForms U Lt F).A = firstMovedField U (aC s.fine) F.A := rfl
omit [NeZero N] in
@[simp] theorem pullForms_K : (s.pullForms U Lt F).K = firstQ2 U F.K := rfl
omit [NeZero N] in
@[simp] theorem pullForms_ψ : (s.pullForms U Lt F).ψ = firstQp U F.ψ := rfl
omit [NeZero N] in
@[simp] theorem pullForms_p : (s.pullForms U Lt F).p = Lt F.p := rfl
omit [NeZero N] in
@[simp] theorem pullForms_base : (s.pullForms U Lt F).base = 0 := rfl

omit [NeZero N] in
/-- The configuration of the pull-back is `e^{ia₀Y_U(A')}M(U)`. -/
theorem pullBack_config :
    (s.pullBack U Lt F).1 = expMul (aC A) (firstMovedField U (aC s.fine) F.A) (s.twoRunAverage U) :=
  rfl

omit [NeZero N] in
/-- The second entry of the pull-back is `f^A_{Π𝔰}` at `M(U)`. -/
theorem pullBack_J : (s.pullBack U Lt F).2 = (s.pullForms U Lt F).second (s.twoRunAverage U) :=
  rfl

omit [NeZero N] in
/-- The forms of the pull-back of the zero forms vanish. -/
@[simp]
theorem pullForms_zero : s.pullForms U Lt 0 = 0 := by
  ext1 <;> simp only [pullForms_A, pullForms_K, pullForms_ψ, pullForms_p, pullForms_base,
    BaseForms.zero_A, BaseForms.zero_K, BaseForms.zero_ψ, BaseForms.zero_p, BaseForms.zero_base,
    firstMovedField_zero, map_zero] <;> rfl

/-- **The pull-back is holomorphic in the forms** at a fixed gauge field `U`, where the field `Y_U`
of the family is: the configuration and the second entry of `P(q_e, 𝔰_e)` are holomorphic at `e₀`
if the forms `F e` and the field `Y_U((F e).A)` are. Near `A' = 0` the field is holomorphic by
`MultiscaleAverages.analyticAt_firstMovedField`. -/
theorem analyticAt_pullBack {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}
    {F : E → BaseForms N s.fine}
    (hY : ∀ μ x, AnalyticAt ℂ (fun e ↦ firstMovedField U (aC s.fine) (F e).A μ x) e₀)
    (hK : ∀ μ ν x, AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀)
    (hψ : ∀ x, AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀)
    (hp : ∀ μ x, AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀) :
    (∀ μ x, AnalyticAt ℂ (fun e ↦ ((s.pullBack U Lt (F e)).1 μ x : Mat)) e₀) ∧
      ∀ μ x, AnalyticAt ℂ (fun e ↦ (s.pullBack U Lt (F e)).2 μ x) e₀ := by
  have hKf : AnalyticAt ℂ (fun e ↦ (F e).K) e₀ :=
    analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun ν ↦ analyticAt_pi_iff.2 (hK μ ν)
  have hψf : AnalyticAt ℂ (fun e ↦ (F e).ψ) e₀ := analyticAt_pi_iff.2 hψ
  have hpf : AnalyticAt ℂ (fun e ↦ (F e).p) e₀ :=
    analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 (hp μ)
  have hK' := ((LinearMap.toContinuousLinearMap (firstQ2 U)).analyticAt _).comp hKf
  have hψ' := ((LinearMap.toContinuousLinearMap (firstQp U)).analyticAt _).comp hψf
  have hp' := ((LinearMap.toContinuousLinearMap Lt).analyticAt _).comp hpf
  exact analyticAt_forms (P := fun e ↦ s.pullForms U Lt (F e)) (s.twoRunAverage U) hY
    (fun μ ν x ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK' μ) ν) x)
    (fun x ↦ analyticAt_pi_iff.1 hψ' x)
    (fun μ x ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp' μ) x)

/-- **The pull-back is holomorphic near the zero field**, for a gauge field `U` with the local
analyticity of its averages (`AnLevel`, the hypothesis of
`MultiscaleAverages.analyticAt_firstMovedField`, Supplement `lem:moved-average`(ii)): there is a
neighbourhood `O` of the field zero such that along every family of forms which are holomorphic at
`e₀`, with the field `(F e₀).A` in `O`, the configuration and the second entry of the pull-back are
holomorphic at `e₀`. -/
theorem exists_analyticAt_pullBack (hU : RemainderLink.AnLevel U (hS A)) :
    ∃ O ∈ 𝓝 (0 : Form1 N (SequenceAverages.N0 s.fine)), ∀ {E : Type} [NormedAddCommGroup E]
      [NormedSpace ℂ E] {e₀ : E} {F : E → BaseForms N s.fine}, (F e₀).A ∈ O →
      (∀ μ x, AnalyticAt ℂ (fun e ↦ (F e).A μ x) e₀) →
      (∀ μ ν x, AnalyticAt ℂ (fun e ↦ (F e).K μ ν x) e₀) →
      (∀ x, AnalyticAt ℂ (fun e ↦ (F e).ψ x) e₀) → (∀ μ x, AnalyticAt ℂ (fun e ↦ (F e).p μ x) e₀) →
      (∀ μ x, AnalyticAt ℂ (fun e ↦ ((s.pullBack U Lt (F e)).1 μ x : Mat)) e₀) ∧
        ∀ μ x, AnalyticAt ℂ (fun e ↦ (s.pullBack U Lt (F e)).2 μ x) e₀ := by
  refine ⟨{A' | AnalyticAt ℂ (firstMovedField U (aC s.fine)) A'},
    (analyticAt_firstMovedField U hU (aC s.fine)).eventually_analyticAt,
    fun {E} _ _ {e₀} {F} hO hA hK hψ hp ↦ analyticAt_pullBack (fun μ x ↦ ?_) hK hψ hp⟩
  have hAf : AnalyticAt ℂ (fun e ↦ (F e).A) e₀ :=
    analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 (hA μ)
  have hY : AnalyticAt ℂ (firstMovedField U (aC s.fine)) (F e₀).A := hO
  exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hY.comp (f := fun e ↦ (F e).A) hAf) μ) x

open Classical in
omit [NeZero N] in
/-- **The average of the moved configuration is the configuration of the pull-back transformed by
the site factors** (Supplement `eq:pull-back`, `lem:moved-average`(i)):
`M(e^{ia_{-1}A'}U)(c) = v(c_-) (e^{ia₀Y_U(A')}M(U))(c) v(c_+)⁻¹` at every bond `c` of `T^{(0)}`
where the conclusion of `lem:moved-average`(i) holds (`exists_movedAverageAt`), with the site
factors `v = v_U(a_{-1}A')` of Core `eq:site-factor`, which take values in `G` for real `A'`. -/
theorem twoRunAverage_cfg_apply {t C₂ C₃ : ℝ} {μ : Fin 4} {y : Site (nn (hS A) A.mT (A.k + 1) 1)}
    (H : MovedAverageAt G U (a0 s.fine) t F.A μ y C₂ C₃) :
    s.twoRunAverage (F.cfg U) μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      RelativeAverage.siteFactor U (aC s.fine • F.A) (up (hS A) A.mT (A.k + 1) 0 y) (hS A) *
        (s.pullBack U Lt F).1 μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) *
        (RelativeAverage.siteFactor U (aC s.fine • F.A)
          (RelativeAverage.cPlus (up (hS A) A.mT (A.k + 1) 0 y) μ (hS A)) (hS A))⁻¹ := by
  have e : twoRunAverage s (F.cfg U) = firstAverage (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
      (AverageHolo.moveC U ((a0 s.fine : ℂ) • F.A)) := by
    rw [twoRunAverage, BaseForms.cfg, WalkLocal.expMul_eq_moveC]
    rfl
  rw [e]
  refine H.move.trans ?_
  rw [mul_assoc _ (expU _)]
  congr 2
  change _ = expU ((Complex.I * aC A) • _) * _
  rw [aC_eq_mul_aC_fine s]
  simp only [smul_smul]
  rfl

end Lattices.SeqDom.IsLocalShift

end CoreLean
