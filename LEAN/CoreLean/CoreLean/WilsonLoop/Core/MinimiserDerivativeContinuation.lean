module

public import CoreLean.PairDirichletBackgroundOperatorAnalytic
public import CoreLean.PropagatorsCorWideAverages
public import CoreLean.WilsonLoop.Core.FirstFixedPoint
public import CoreLean.WilsonLoop.Core.HolomorphicFamily
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeReal

/-!
# The derivative of a minimiser at complex data: the continuation

Let `c(B)` be the gauged move of a gauge field `U` by a form which is a holomorphic function of the
rows `B`.  Suppose that at real rows the derivative of `c` in a direction `δ` is
`ia₀(K - D_cκ)c`, where `K` is the lift `H₁` of the derivative of the constraint field, and `κ` the
derivative of the transformation of the gauged move of `c(B)`.  Then the same holds at complex
rows (Core, `lem:complex-minimisers`, "it suffices to prove the three assertions for `B₀` and `𝔟⁰`
with values in `𝔤`").

As in the Core, the lift is formed at the pair of `W_* = e^{iX(B)}U` and its current, before the
gauge transformation `w` with `c = W_*^w`, where it is holomorphic in the pair, and it is brought to
the frame of `c` by `Ad_w`.

## Main definitions

* `CoreLean.RetainedVariational.gaugedConfig`, `gaugedTransform`: `c` and `w` at an exponent `X`.
* `CoreLean.RetainedVariational.dataDeriv`: the derivative of the constraint field of the data.
* `CoreLean.RetainedVariational.domainCurrent`: the current on the bonds of the Dirichlet domain.
* `CoreLean.RetainedVariational.movedLift`, `gaugedLift`: the lift `H₁Ad_w⁻¹` at the pair of `W_*`, and
  `Ad_wH₁Ad_w⁻¹`.
* `CoreLean.RetainedVariational.gaugedKappa`: the function `κ`, formed at `W_*` and brought to the
  frame of `c` by `Ad_w`.
* `CoreLean.RetainedVariational.IsContinuedAt`: the charts and the operators at one row.

## Main statements

* `CoreLean.RetainedVariational.fderiv_gaugedConfig_eq_of_real`.

## References

* Core `lem:complex-minimisers`, `thm:background-field`, `def:gauged-move`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump PairConcrete SFBounds WalkLocal RetainedGauge MultiscaleAverages
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Matrix (Fin N) (Fin N) ℂ)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The transformation `w` of the gauged move of `U` by `e^{iX}`. -/
def gaugedTransform (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (X : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  principalAdmissibleTransformation S .mean U (AverageHolo.moveC U X) x

/-- The gauged move `c = (e^{iX}U)^w` of `U` (Core, `def:gauged-move`). -/
def gaugedConfig (S : SeqDom) (U : Config N (SequenceAverages.N0 S))
    (X : Form1 N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) :=
  (AverageHolo.moveC U X).gauge (gaugedTransform S U X)

/-- The derivative in the direction `δ` of the constraint field of `e^{iB'}V₀` relative to
`e^{iB}V₀`, at `B' = B`. -/
def dataDeriv (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (δ B : LBond S → Matrix (Fin N) (Fin N) ℂ) : LBond S → Matrix (Fin N) (Fin N) ℂ :=
  fderiv ℂ (fun q : Rows × Rows ↦ constraintField S .mean (retainedBackgroundMovedData V₀ q.1)
    (retainedBackgroundMovedData V₀ q.2)) (B, B) (δ, 0)

/-- **The current of a configuration, cut off at the Dirichlet domain `Ω`**: `J(V)` on the bonds with
both ends in `Ω`, and `0` on the others.  The operators with this domain read it on these bonds. -/
def domainCurrent (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (V : Config N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) := by
  classical
  exact fun μ x ↦ if x ∈ bondsOf (S.ef ⁻¹' Ω) μ then current (aC S) hG V μ x else 0

/-- **The lift at the configuration before the gauge transformation** (Core, the proof of
`lem:complex-minimisers`): `H₁Ad_w⁻¹μ`, where `H₁` is formed at `e^{iX}U` and its current on the bonds
of the Dirichlet domain `Ω`. -/
def movedLift (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) : Form1 N (SequenceAverages.N0 S) :=
  dirichletH1 hG Ω (AverageHolo.moveC U X) (domainCurrent hG Ω (AverageHolo.moveC U X)) fun c ↦
    Ad (SFCov.uC S (gaugedTransform S U X) c)⁻¹ (μ c)

/-- **The lift at the gauged move**: `Ad_wH₁Ad_w⁻¹μ`. -/
def gaugedLift (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) : Form1 N (SequenceAverages.N0 S) :=
  AdF1 (gaugedTransform S U X) (movedLift hG Ω U X μ)

/-- **The gauge function `κ` of the derivative at the gauged move**: the derivative of the
transformation of the gauged move of `e^{iX}U` in the direction of the lift, brought to the frame of
`c` by `Ad_w`. -/
def gaugedKappa (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (μ : LBond S → Matrix (Fin N) (Fin N) ℂ) (x : Site (SequenceAverages.N0 S)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Ad (gaugedTransform S U X x) (moveGaugeDeriv S (AverageHolo.moveC U X) (movedLift hG Ω U X μ) x)

/-- **The conditions at one complex row**: with the exponent `X` of the move, the averages and the
transports of `e^{iX}U` are in their charts, the lift `H₁` is holomorphic in
the pair, and the constraint field of the data is holomorphic in both entries. -/
structure IsContinuedAt (hG : G.LieInput) (Ω : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (Φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S))
    (B : LBond S → Matrix (Fin N) (Fin N) ℂ) : Prop where
  analyticAt : AnalyticAt ℂ Φ B
  chart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U
    (AverageHolo.moveC U (Φ B)) p
  chart_move : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean
    (AverageHolo.moveC U (Φ B)) (AverageHolo.moveC U (Φ B)) p
  lift : ∀ ν : retainedLayerBonds S Ω → Matrix (Fin N) (Fin N) ℂ,
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) ↦
      dirichletH1 hG Ω (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) q.1)) q.2
        (extendLayerData S ν)) (Φ B, domainCurrent hG Ω (AverageHolo.moveC U (Φ B)))
  data : AnalyticAt ℂ (fun q : (LBond S → Matrix (Fin N) (Fin N) ℂ) ×
      (LBond S → Matrix (Fin N) (Fin N) ℂ) ↦
    constraintField S .mean (retainedBackgroundMovedData V₀ q.1)
      (retainedBackgroundMovedData V₀ q.2)) (B, B)

/-- **The derivative of the transformation of a move is holomorphic in the move and in the form**
(Core, `lem:gauged-bound`), for families of moves `X(e)` and of forms `K(e)`. -/
theorem analyticAt_moveGaugeDeriv_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Config N (SequenceAverages.N0 S)} {X K : E → Form1 N (SequenceAverages.N0 S)} {B : E}
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (hX : AnalyticAt ℂ X B)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean
      (AverageHolo.moveC U (X B)) (AverageHolo.moveC U (X B)) p)
    (hK : AnalyticAt ℂ K B) (x : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun e ↦ moveGaugeDeriv S (AverageHolo.moveC U (X e)) (K e) x) B := by
  -- the transformation as a function of the base and the form
  obtain ⟨f, hf⟩ : ∃ f : E × Forms → Mat, f = fun q ↦
    (principalAdmissibleTransformation S .mean (AverageHolo.moveC U (X q.1))
      (AverageHolo.moveC (AverageHolo.moveC U (X q.1)) (aC S • q.2)) x : Mat) := ⟨_, rfl⟩
  have hfst : AnalyticAt ℂ (fun q : E × Forms ↦ q.1) (B, 0) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : E × Forms ↦ q.2) (B, 0) := analyticAt_snd
  have hfan : AnalyticAt ℂ f (B, 0) := by
    rw [hf]
    refine principalAdmissibleTransformation_move_analyticAt_on_determining_block S .mean
      (determiningBlockOfFine S x)
      (fun j hj ↦ hSize j (hj.trans_le (determiningBlockOfFine S x).property.1))
      (fun q : E × Forms ↦ AverageHolo.moveC U (X q.1)) (fun q ↦ q.2) (B, 0)
      (fun μ z _ _ ↦ ((RelativeAverage.moveC_analyticAt U (X B) μ z).comp_of_eq hX rfl).comp_of_eq hfst rfl)
      (fun μ z _ _ ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hsnd μ) z) ?_ x
      (mem_determiningBlockOfFine S x)
    rw [smul_zero, RelativeAverage.moveC_zero]
    exact hchart _
  have hzero : AnalyticAt ℂ (fun B' : E ↦ (B', (0 : Forms))) B :=
    analyticAt_id.prod analyticAt_const
  have hpair : AnalyticAt ℂ (fun B' : E ↦ ((0 : E), K B')) B := analyticAt_const.prod hK
  have hmain : AnalyticAt ℂ
      (fun B' ↦ -Complex.I • fderiv ℂ f (B', (0 : Forms)) ((0 : E), K B')) B :=
    ((hfan.fderiv.comp_of_eq hzero rfl).clm_apply hpair).fun_const_smul
  refine hmain.congr ?_
  have hev : ∀ᶠ B' in 𝓝 B, AnalyticAt ℂ f (B', (0 : Forms)) :=
    hzero.continuousAt.eventually hfan.eventually_analyticAt
  filter_upwards [hev] with B' hB'
  have hinr : HasFDerivAt (fun A : Forms ↦ (B', A)) (ContinuousLinearMap.inr ℂ E Forms) 0 :=
    hasFDerivAt_prodMk_right B' 0
  have hd := hB'.differentiableAt.hasFDerivAt.comp (0 : Forms) hinr
  have he : (fun A : Forms ↦ (principalAdmissibleTransformation S .mean (AverageHolo.moveC U (X B'))
      (AverageHolo.moveC (AverageHolo.moveC U (X B')) (aC S • A)) x : Mat)) = f ∘ fun A ↦ (B', A) := by
    rw [hf]
    rfl
  rw [moveGaugeDeriv, he, hd.fderiv]
  rfl

namespace IsContinuedAt

variable {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {Φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ}

theorem analyticAt_move (h : IsContinuedAt hG Ω U V₀ Φ B) (μ : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun B' ↦ (AverageHolo.moveC U (Φ B') μ x : Mat)) B :=
  (RelativeAverage.moveC_analyticAt U (Φ B) μ x).comp_of_eq h.analyticAt rfl

theorem analyticAt_transform (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (x : Fine) :
    AnalyticAt ℂ (fun B' ↦ (gaugedTransform S U (Φ B') x : Mat)) B :=
  principalAdmissibleTransformation_analyticAt_on_determining_block S .mean
    (determiningBlockOfFine S x)
    (fun j hj ↦ hSize j (hj.trans_le (determiningBlockOfFine S x).property.1)) (fun _ ↦ U)
    (fun B' ↦ AverageHolo.moveC U (Φ B')) B (fun _ _ _ _ ↦ analyticAt_const)
    (fun μ z _ _ ↦ h.analyticAt_move μ _) (h.chart _) x (mem_determiningBlockOfFine S x)

theorem analyticAt_config (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (μ : Fin 4) (x : Fine) :
    AnalyticAt ℂ (fun B' ↦ (gaugedConfig S U (Φ B') μ x : Mat)) B := by
  simp only [gaugedConfig, Config.gauge, Units.val_mul]
  exact ((h.analyticAt_transform hSize x).mul (h.analyticAt_move μ x)).mul
    (RelativeAverage.inv_analyticAt (h.analyticAt_transform hSize _))

/-- The derivative of the constraint field is holomorphic in the base. -/
theorem analyticAt_dataDeriv (h : IsContinuedAt hG Ω U V₀ Φ B) (δ : Rows) :
    AnalyticAt ℂ (dataDeriv V₀ δ) B := by
  have h₁ : AnalyticAt ℂ (fun B' : Rows ↦ (B', B')) B := analyticAt_id.prod analyticAt_id
  exact ((ContinuousLinearMap.apply ℂ Rows ((δ, 0) : Rows × Rows)).analyticAt _).comp_of_eq
    (h.data.fderiv.comp_of_eq h₁ rfl) rfl

/-- The lift before the gauge transformation is holomorphic in the base. -/
theorem analyticAt_movedLift (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (htr : ∀ B, truncD S (S.ef ⁻¹' Ω) (Φ B) = Φ B) (δ : Rows) :
    AnalyticAt ℂ (fun B' ↦ movedLift hG Ω U (Φ B') (dataDeriv V₀ δ B')) B := by
  have hw (x : Fine) := h.analyticAt_transform hSize x
  have hw' (x : Fine) := RelativeAverage.inv_analyticAt (hw x)
  have hJ : AnalyticAt ℂ (fun B' ↦ domainCurrent hG Ω (AverageHolo.moveC U (Φ B'))) B := by
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' Ω) μ
    · simp only [domainCurrent, ite_eq_left hx]
      exact RetainedSmallField.current_family_analyticAt (aC S) hG
        (fun B' ↦ AverageHolo.moveC U (Φ B')) (fun μ x ↦ h.analyticAt_move μ x) μ x
    · simp only [domainCurrent, ite_eq_right hx]
      exact analyticAt_const
  have hq : AnalyticAt ℂ
      (fun B' ↦ (Φ B', domainCurrent hG Ω (AverageHolo.moveC U (Φ B')))) B := h.analyticAt.prod hJ
  -- the data in the frame of the move
  have hν : AnalyticAt ℂ (fun B' ↦ retainedLayerRestrictL Ω fun c ↦
      Ad (SFCov.uC S (gaugedTransform S U (Φ B')) c)⁻¹ (dataDeriv V₀ δ B' c)) B := by
    refine ((LinearMap.toContinuousLinearMap (retainedLayerRestrictL Ω)).analyticAt _).comp_of_eq
      (analyticAt_pi_iff.2 fun c ↦ ?_) rfl
    simp only [Ad, SFCov.uC, inv_inv]
    exact ((hw' _).mul (analyticAt_pi_iff.1 (h.analyticAt_dataDeriv δ) c)).mul (hw _)
  simp only [movedLift]
  obtain ⟨T, hT⟩ : ∃ T : Rows → (retainedLayerBonds S Ω → Mat) →ₗ[ℂ] Forms,
    T = fun B' ↦ dirichletH1 hG Ω (AverageHolo.moveC U (Φ B'))
      (domainCurrent hG Ω (AverageHolo.moveC U (Φ B'))) ∘ₗ retainedLayerExtendL Ω := ⟨_, rfl⟩
  have hTν (ν : retainedLayerBonds S Ω → Mat) : AnalyticAt ℂ (fun B' ↦ T B' ν) B := by
    have h₂ := h.lift ν
    have h₁ : AnalyticAt ℂ (fun B' ↦ dirichletH1 hG Ω
        (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (Φ B')))
        (domainCurrent hG Ω (AverageHolo.moveC U (Φ B'))) (extendLayerData S ν)) B :=
      AnalyticAt.comp_of_eq (x := B)
        (f := fun B' ↦ (Φ B', domainCurrent hG Ω (AverageHolo.moveC U (Φ B')))) h₂ hq rfl
    have he : retainedLayerExtendL Ω ν = extendLayerData S ν :=
      retainedLayerExtendL_eq_extendLayerData (ΩD := Ω) (ν := ν)
    simp only [htr] at h₁
    simp only [hT, LinearMap.comp_apply, he]
    exact h₁
  have h₃ := analyticAt_linearMap_apply (T := T) hTν hν
  refine h₃.congr (.of_forall fun B' ↦ ?_)
  simp only [hT, LinearMap.comp_apply]
  exact dirichletH1_extend_restrict hG _ _ _

/-- The lift at the gauged move is holomorphic in the base. -/
theorem analyticAt_gaugedLift (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (htr : ∀ B, truncD S (S.ef ⁻¹' Ω) (Φ B) = Φ B) (δ : Rows) :
    AnalyticAt ℂ (fun B' ↦ gaugedLift hG Ω U (Φ B') (dataDeriv V₀ δ B')) B := by
  have hw (x : Fine) := h.analyticAt_transform hSize x
  have hH := h.analyticAt_movedLift hSize htr δ
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  simp only [gaugedLift, AdF1, Ad]
  exact ((hw x).mul (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH μ) x)).mul
    (RelativeAverage.inv_analyticAt (hw x))

/-- The derivative of the transformation of a move is holomorphic in the base. -/
theorem analyticAt_moveGaugeDeriv (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) {K : Rows → Forms}
    (hK : AnalyticAt ℂ K B) (x : Fine) :
    AnalyticAt ℂ (fun B' ↦ moveGaugeDeriv S (AverageHolo.moveC U (Φ B')) (K B') x) B :=
  analyticAt_moveGaugeDeriv_family hSize h.analyticAt h.chart_move hK x

/-- The gauge function of the derivative is holomorphic in the base. -/
theorem analyticAt_gaugedKappa (h : IsContinuedAt hG Ω U V₀ Φ B)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (htr : ∀ B, truncD S (S.ef ⁻¹' Ω) (Φ B) = Φ B) (δ : Rows) (x : Fine) :
    AnalyticAt ℂ (fun B' ↦ gaugedKappa hG Ω U (Φ B') (dataDeriv V₀ δ B') x) B := by
  have hw := h.analyticAt_transform hSize x
  simp only [gaugedKappa, Ad]
  exact (hw.mul (h.analyticAt_moveGaugeDeriv hSize (h.analyticAt_movedLift hSize htr δ) x)).mul
    (RelativeAverage.inv_analyticAt hw)

end IsContinuedAt

/-- **The derivative of the minimiser at complex rows** (Core, `lem:complex-minimisers`, the
identity at `W_*`): if the derivative of the gauged move in the direction `δ` has the form
`ia₀(K - D_cκ)c` at the real rows of a polydisc, then it has this form at the complex rows. -/
theorem fderiv_gaugedConfig_eq_of_real {hG : G.LieInput} {Ω : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {Φ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)} {r : ℝ}
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (htr : ∀ B, truncD S (S.ef ⁻¹' Ω) (Φ B) = Φ B)
    (h : ∀ B ∈ rowPolydiscC G (LBond S) r, IsContinuedAt hG Ω U V₀ Φ B)
    {δ : LBond S → Matrix (Fin N) (Fin N) ℂ} {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hreal : ∀ B ∈ rowPolydisc G (LBond S) r,
      fderiv ℂ (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B δ =
        (Complex.I * aC S) • (gaugedLift hG Ω U (Φ B) (dataDeriv V₀ δ B) μ x -
          D0 (aC S) (gaugedConfig S U (Φ B)) (gaugedKappa hG Ω U (Φ B) (dataDeriv V₀ δ B)) μ x) *
          (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ))
    {B : LBond S → Matrix (Fin N) (Fin N) ℂ} (hB : B ∈ rowPolydiscC G (LBond S) r) :
    fderiv ℂ (fun B ↦ (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ)) B δ =
      (Complex.I * aC S) • (gaugedLift hG Ω U (Φ B) (dataDeriv V₀ δ B) μ x -
        D0 (aC S) (gaugedConfig S U (Φ B)) (gaugedKappa hG Ω U (Φ B) (dataDeriv V₀ δ B)) μ x) *
        (gaugedConfig S U (Φ B) μ x : Matrix (Fin N) (Fin N) ℂ) := by
  refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun B hB ↦ ?_) (fun B hB ↦ ?_) hreal hB
  · exact ((ContinuousLinearMap.apply ℂ Mat δ).analyticAt _).comp_of_eq
      ((h B hB).analyticAt_config hSize μ x).fderiv rfl
  · have hK := (h B hB).analyticAt_gaugedLift hSize htr δ
    have hc := (h B hB).analyticAt_config hSize μ x
    have hκ (y : Fine) := (h B hB).analyticAt_gaugedKappa hSize htr δ y
    have hD : AnalyticAt ℂ (fun B ↦ D0 (aC S) (gaugedConfig S U (Φ B))
        (gaugedKappa hG Ω U (Φ B) (dataDeriv V₀ δ B)) μ x) B := by
      simp only [D0, Dfw, Ad]
      exact (((hc.mul (hκ _)).mul (RelativeAverage.inv_analyticAt hc)).sub (hκ x)).fun_const_smul
    exact (((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK μ) x).sub hD).fun_const_smul).mul hc

end CoreLean.RetainedVariational
