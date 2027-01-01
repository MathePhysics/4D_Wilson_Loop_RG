module

public import CoreLean.RetainedCentralJacobian
public import CoreLean.WilsonLoop.Core.BackgroundFieldDerivative
public import CoreLean.WilsonLoop.Core.BackgroundFieldFirstOrder
public import CoreLean.WilsonLoop.Core.GaugedMove
public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance
public import CoreLean.WilsonLoop.Core.LiftCovariance
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation

/-!
# The derivative of the minimiser at a real centre

The derivative of `BackgroundFieldDerivative` along a curve of real data through the data of the
centre, in place of a line.

## Main statements

* `CoreLean.RetainedVariational.IsBackgroundFieldAt.hasDerivAt_constraintChartMove_curve`.
* `CoreLean.RetainedVariational.moveGaugeDeriv_gauge`: the derivative of the transformation of a move
  is covariant.
* `CoreLean.RetainedVariational.fderiv_gaugedConfig_of_centre`: the derivative at real rows `B`, in
  the form which `fderiv_gaugedConfig_eq_of_real` continues to complex rows.

## References

* Core `lem:complex-minimisers`, `thm:background-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump PairConcrete SFBounds Filter WalkLocal RetainedGauge
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r B₆ a₅ : ℝ}
  {φ ψ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derivative of the gauged move along a curve of real data** (Core,
`lem:complex-minimisers`(i), (ii), to the first order): let `B(t)` be a curve of rows with `B(0) = 0`
and the derivative `δ` with values in `𝔤`, and let `μ` be the derivative of the constraint field of
`e^{iB(t)}V₀` relative to `V₀`.  Then the derivative of `𝒢(ψ(B(t)); U)` is `ia₀(H₁μ - D_Uκ)U`. -/
theorem IsBackgroundFieldAt.hasDerivAt_constraintChartMove_curve
    (h : IsBackgroundFieldAt hG Ω U V₀ r B₆ a₅ φ) (hr : 0 < r) (ha₅ : 0 < a₅)
    (hcollar : SupportCollar S (S.ef ⁻¹' Ω)) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) {ρ B₆' : ℝ}
    (hρ : 0 < ρ) (hψ : IsLandauFamilyOn S hG Ω V₀ U ρ B₆' ψ)
    (hQ : HasFDerivAt (relativeAverage S U)
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U).toContinuousLinearMap 0)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U U p)
    (hcf : DifferentiableAt ℂ (fun B : LBond S → Mat ↦
      constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀) 0)
    {R : ℝ → LBond S → Mat} {δ μ : LBond S → Mat} (hR₀ : R 0 = 0) (hR : HasDerivAt R δ 0)
    (hδ : ∀ c, δ c ∈ G.lie)
    (hμ : HasDerivAt (fun t : ℝ ↦
      constraintField S .mean (retainedBackgroundMovedData V₀ (R t)) V₀) μ 0) (ν : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    HasDerivAt (fun t : ℝ ↦ (constraintChartMove S U (ψ (R t)) ν x : Mat))
      ((Complex.I * aC S) • (dirichletH1 hG Ω U (current (aC S) hG U) μ ν x -
        D0 (aC S) U (moveGaugeDeriv S U (dirichletH1 hG Ω U (current (aC S) hG U) μ)) ν x) *
          (U ν x : Mat)) 0 := by
  have h₀L : (0 : LBond S → Mat) ∈ rowPolydiscC G (LBond S) ρ :=
    ⟨fun _ ↦ G.lie_subset_lieC G.zero_mem_lie, by simpa using hρ.le⟩
  have hψ₀ : ψ 0 = 0 := hψ.map_zero hρ.le
  have hline : HasDerivAt (fun t : ℝ ↦ t • δ) δ 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const δ).congr_deriv (one_smul ℝ δ)
  have hlineC : HasDerivAt (fun t : ℂ ↦ t • δ) δ 0 :=
    ((hasDerivAt_id (0 : ℂ)).smul_const δ).congr_deriv (one_smul ℂ δ)
  -- the derivative of the constraint field is the same along the line
  have hμ' : HasDerivAt (fun t : ℝ ↦
      constraintField S .mean (retainedBackgroundMovedData V₀ (t • δ)) V₀) μ 0 := by
    have h₁ := (hcf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline
      (zero_smul ℝ δ).symm
    have h₂ := (hcf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hR hR₀.symm
    exact h₁.congr_deriv (h₂.unique hμ)
  have hmain := h.hasDerivAt_constraintChartMove hr hQ hSize hchart hδ hμ'
    (h.eventually_eq_of_isLandauFamilyOn hr ha₅ hcollar hsep hρ hψ hδ) ν x
  -- the gauged move is holomorphic in the rows at zero
  have hF : DifferentiableAt ℂ (fun B : LBond S → Mat ↦
      (constraintChartMove S U (ψ B) ν x : Mat)) 0 := by
    refine (analyticAt_constraintChartMove (X := Set.univ) (fun _ _ _ _ _ _ ↦ Set.mem_univ _)
      (U := fun _ ↦ U) (A := ψ) (fun _ _ _ _ ↦ analyticAt_const) (fun μ x _ _ ↦ ?_)
      (fun p _ ↦ ?_) (Set.mem_univ x) (Set.mem_univ _)).differentiableAt
    · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hψ.analyticOnNhd 0 h₀L) μ) x
    · rw [hψ₀, smul_zero, RelativeAverage.moveC_zero]
      exact hchart p
  have hval := (hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hlineC (zero_smul ℂ δ).symm).unique
    hmain
  exact ((hF.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hR
    hR₀.symm).congr_deriv hval

/-- **The derivative of the transformation of a move is covariant** (Core, `lem:gauged-covariance`):
at `V^w` and in the direction `Ad_wK` it is `Ad_w` of that at `V` in the direction `K`. -/
theorem moveGaugeDeriv_gauge {V : Config N (SequenceAverages.N0 S)}
    {w : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean V V p)
    (hnear : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0, ∀ p : BPt S,
      RetainedGauge.AdmissibleTransformationAnalyticChart S .mean V
        (AverageHolo.moveC V (aC S • H)) p)
    (hw : ∀ x, ∀ X : Matrix (Fin N) (Fin N) ℂ, ‖Ad (w x) X‖ ≤ 2 * ‖X‖)
    (K : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    moveGaugeDeriv S (V.gauge w) (AdF1 w K) x = Ad (w x) (moveGaugeDeriv S V K x) := by
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
      ∀ A, Λ A = AdF1 (fun y ↦ (w y)⁻¹) A :=
    ⟨LinearMap.toContinuousLinearMap (SFCov.AdL1 S fun y ↦ (w y)⁻¹), fun _ ↦ rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Mat →L[ℂ] Mat, ∀ X, M X = Ad (w x) X :=
    ⟨LinearMap.toContinuousLinearMap
      (LinearMap.mulLeft ℂ (w x : Mat) ∘ₗ LinearMap.mulRight ℂ (((w x)⁻¹ : Matˣ) : Mat)),
      fun X ↦ (mul_assoc _ _ _).symm⟩
  have hinv (A : Form1 N (SequenceAverages.N0 S)) : AdF1 w (Λ A) = A := by
    rw [hΛ]
    funext μ y
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hinv' : Λ (AdF1 w K) = K := by
    rw [hΛ]
    funext μ y
    simp only [AdF1]
    rw [← Ad_mul, inv_mul_cancel, Ad_one]
  have hV := (analyticAt_principalAdmissibleTransformation_zero hSize hchart
    x).differentiableAt.hasFDerivAt
  rw [← map_zero Λ] at hV
  have hcomp := M.hasFDerivAt.comp (0 : Form1 N (SequenceAverages.N0 S))
    (hV.comp (0 : Form1 N (SequenceAverages.N0 S)) Λ.hasFDerivAt)
  rw [map_zero Λ] at hcomp
  have hΛ₀ : Tendsto Λ (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using Λ.continuous.tendsto 0
  have hmain := hcomp.congr_of_eventuallyEq
    (f₁ := fun A : Form1 N (SequenceAverages.N0 S) ↦
      (principalAdmissibleTransformation S .mean (V.gauge w)
        (AverageHolo.moveC (V.gauge w) (aC S • A)) x : Mat))
    ((hΛ₀.eventually hnear).mono fun A hA ↦ by
      have hm : AverageHolo.moveC (V.gauge w) (aC S • A) =
          (AverageHolo.moveC V (aC S • Λ A)).gauge w := by
        rw [← CoreLean.WilsonLoop.DomainSeq.moveC_gauge_smul_adF1, hinv]
      have hx := mem_determiningBlockOfFine S x
      have h₁ := principalAdmissibleTransformation_gauge (k := w)
        (hA (determiningBlockOfFine S x)) (fun y _ ↦ hw y) hx
      simp only [Function.comp_apply]
      rw [hm, h₁, hM, Ad, Units.val_mul, Units.val_mul])
  rw [moveGaugeDeriv, hmain.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hinv', hM, moveGaugeDeriv, Ad_smul]

/-- **The lift at the gauged move** (Core, `lem:gauged-covariance`): `H₁` at the pair of the gauged
move `c` of `U` by `X` and its current is the lift at the move, transformed. -/
theorem dirichletH1_gaugedConfig_eq {X : Form1 N (SequenceAverages.N0 S)}
    (hcov : LiftCovHyp hG (AverageHolo.moveC U X) (gaugedTransform S U X) Ω)
    (hY : SFCov.ChartBoth S (AverageHolo.moveC U X) (gaugedTransform S U X))
    (hd : RetainedContinuationPairData hG Ω (AverageHolo.moveC U X)
      (domainCurrent hG Ω (AverageHolo.moveC U X)))
    (hd₁ : RetainedContinuationPairData hG Ω (gaugedConfig S U X)
      (current (aC S) hG (gaugedConfig S U X)))
    (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) (d : LBond S → Mat) :
    dirichletH1 hG Ω (gaugedConfig S U X) (current (aC S) hG (gaugedConfig S U X)) d =
      gaugedLift hG Ω U X d := by
  have hJ : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' Ω) i → (i, x) ∉ retainedContinuationBoundary Ω →
      current (aC S) hG (gaugedConfig S U X) i x =
        AdF1 (gaugedTransform S U X) (domainCurrent hG Ω (AverageHolo.moveC U X)) i x := by
    intro i x hx _
    have h₂ := congrFun (congrFun (current_gauge (aC S) hG (AverageHolo.moveC U X) hcov.mem) i) x
    refine h₂.trans ?_
    simp only [AdF1, domainCurrent, ite_eq_left hx]
  have hμe : d = fun c ↦ Ad (SFCov.uC S (gaugedTransform S U X) c)
      (Ad (SFCov.uC S (gaugedTransform S U X) c)⁻¹ (d c)) := by
    funext c
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  refine (congrArg (dirichletH1 hG Ω (gaugedConfig S U X)
    (current (aC S) hG (gaugedConfig S U X))) hμe).trans ?_
  exact hcov.dirichletH1_eq hY hΩ hm hsep (fun _ _ _ ↦ rfl) hJ hd hd₁ _

/-- **The pair data of a centre of a background field**, at its own current. -/
theorem IsBackgroundFieldAt.continuationPairData (h : IsBackgroundFieldAt hG Ω U V₀ r B₆ a₅ φ) :
    RetainedContinuationPairData hG Ω U (current (aC S) hG U) :=
  have hs := h.slice 0 fun _ ↦ G.zero_mem_lie
  ⟨h.nested, hs.operators.fine, hs.operators.layer⟩

/-- **The lift at a centre of a background field has values in `𝔤`** (Core,
`def:landau-operators`), if its data have values in `𝔤` on the bonds of the layers in the domain. -/
theorem IsBackgroundFieldAt.dirichletH1_mem_lie (h : IsBackgroundFieldAt hG Ω U V₀ r B₆ a₅ φ)
    {d : LBond S → Mat} (hd : ∀ c ∈ retainedLayerBonds S Ω, d c ∈ G.lie) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    dirichletH1 hG Ω U (current (aC S) hG U) d μ x ∈ G.lie := by
  have hs := h.slice 0 fun _ ↦ G.zero_mem_lie
  rw [← dirichletH1_extend_restrict hG U (current (aC S) hG U) d]
  exact hs.operators.liftOneReal (retainedLayerRestrictL Ω d) (fun c ↦ hd c.1 c.2) μ x

/-- **The derivative of the minimiser at real rows** (Core, `lem:complex-minimisers`(i), (ii), to the
first order): let `c(B)` be the gauged move of `U` by `ia₀φ(B)`.  At real rows `B` take `c(B)` with the
data `e^{iB}V₀` as the centre of a second background field, and suppose that near `B`, in a real
direction `δ`, the minimiser about `U` is the minimiser about `c(B)`.  Then the derivative of `c` at
`B` in the direction `δ` is `ia₀(K - D_cκ)c` with the lift `K` of the derivative of the constraint
field, formed at the configuration before the gauge transformation. -/
theorem fderiv_gaugedConfig_of_centre [CompactSpace G.carrier]
    {B δ : LBond S → Matrix (Fin N) (Fin N) ℂ}
    (hc : IsContinuedAt hG Ω U V₀ (fun B ↦ aC S • φ B) B)
    (hcov : LiftCovHyp hG (AverageHolo.moveC U (aC S • φ B))
      (gaugedTransform S U (aC S • φ B)) Ω)
    (hY : SFCov.ChartBoth S (AverageHolo.moveC U (aC S • φ B)) (gaugedTransform S U (aC S • φ B)))
    (hd : RetainedContinuationPairData hG Ω (AverageHolo.moveC U (aC S • φ B))
      (domainCurrent hG Ω (AverageHolo.moveC U (aC S • φ B))))
    (hm : 2 ≤ S.mM)
    (hchart₁ : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean
      (gaugedConfig S U (aC S • φ B)) (gaugedConfig S U (aC S • φ B)) p)
    (hnear₁ : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0, ∀ p : BPt S,
      RetainedGauge.AdmissibleTransformationAnalyticChart S .mean
        (AverageHolo.moveC U (aC S • φ B))
        (AverageHolo.moveC (AverageHolo.moveC U (aC S • φ B)) (aC S • H)) p)
    (hw : ∀ x, ∀ X : Matrix (Fin N) (Fin N) ℂ,
      ‖Ad (gaugedTransform S U (aC S • φ B) x) X‖ ≤ 2 * ‖X‖)
    {φ₁ ψ₁ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}
    (h₁ : IsBackgroundFieldAt hG Ω (gaugedConfig S U (aC S • φ B))
      (retainedBackgroundMovedData V₀ B) r B₆ a₅ φ₁) (hr : 0 < r) (ha₅ : 0 < a₅)
    (hcollar : SupportCollar S (S.ef ⁻¹' Ω)) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) {ρ B₆' : ℝ}
    (hρ : 0 < ρ) (hψ : IsLandauFamilyOn S hG Ω (retainedBackgroundMovedData V₀ B)
      (gaugedConfig S U (aC S • φ B)) ρ B₆' ψ₁)
    (hQ : HasFDerivAt (relativeAverage S (gaugedConfig S U (aC S • φ B)))
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (gaugedConfig S U (aC S • φ B))).toContinuousLinearMap 0)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hcf : DifferentiableAt ℂ (fun B' : LBond S → Mat ↦
      constraintField S .mean (retainedBackgroundMovedData (retainedBackgroundMovedData V₀ B) B')
        (retainedBackgroundMovedData V₀ B)) 0)
    (hV₀ : ∀ c, V₀ c ∈ G.carrier) (hB : ∀ c, B c ∈ G.lie) (hδ : ∀ c, δ c ∈ G.lie)
    (ν : Fin 4) (x : Site (SequenceAverages.N0 S))
    (heq : ∀ᶠ t : ℝ in 𝓝 0, (constraintChartMove S U (φ (B + t • δ)) ν x : Mat) =
      constraintChartMove S (gaugedConfig S U (aC S • φ B))
        (ψ₁ (WilsonLoop.layerRows (retainedBackgroundMovedData V₀ (B + t • δ))
          (retainedBackgroundMovedData V₀ B))) ν x) :
    fderiv ℂ (fun B ↦ (gaugedConfig S U (aC S • φ B) ν x : Mat)) B δ =
      (Complex.I * aC S) • (gaugedLift hG Ω U (aC S • φ B) (dataDeriv V₀ δ B) ν x -
        D0 (aC S) (gaugedConfig S U (aC S • φ B))
          (gaugedKappa hG Ω U (aC S • φ B) (dataDeriv V₀ δ B)) ν x) *
        (gaugedConfig S U (aC S • φ B) ν x : Mat) := by
  obtain ⟨V₁, hV₁⟩ : ∃ V₁ : LBond S → Matˣ, V₁ = retainedBackgroundMovedData V₀ B := ⟨_, rfl⟩
  have hline : HasDerivAt (fun t : ℝ ↦ B + t • δ) δ 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const δ).const_add B).congr_deriv (one_smul ℝ δ)
  have hlineC : HasDerivAt (fun t : ℂ ↦ B + t • δ) δ 0 :=
    (((hasDerivAt_id (0 : ℂ)).smul_const δ).const_add B).congr_deriv (one_smul ℂ δ)
  have hl₀ : B = B + (0 : ℝ) • δ := by rw [zero_smul, add_zero]
  have hl₀C : B = B + (0 : ℂ) • δ := by rw [zero_smul, add_zero]
  have hone (c : LBond S) :
      ((retainedBackgroundMovedData V₀ B c * (V₁ c)⁻¹ : Matˣ) : Mat) - 1 = 0 := by
    rw [hV₁, mul_inv_cancel, Units.val_one, sub_self]
  -- the rows of the moved data against the data of the centre
  obtain ⟨L, hL⟩ : ∃ L : (LBond S → Mat) → LBond S → Mat, L = fun B' ↦
    WilsonLoop.layerRows (retainedBackgroundMovedData V₀ B') V₁ := ⟨_, rfl⟩
  have hLan : DifferentiableAt ℂ L B := by
    rw [hL]
    refine (analyticAt_pi_iff.2 fun c ↦ ?_ : AnalyticAt ℂ _ B).differentiableAt
    exact WilsonLoop.analyticAt_layerRows
      (V := fun B' : LBond S → Mat ↦ retainedBackgroundMovedData V₀ B') (V₀ := V₁) (c := c)
      (retained_background_moved_data_analyticAt V₀ B c) (by rw [hone c, norm_zero]; exact one_pos)
  have hL₀ : L B = 0 := by
    rw [hL, hV₁]
    exact WilsonLoop.layerRows_self _
  have hR : HasDerivAt (fun t : ℝ ↦ L (B + t • δ)) (fderiv ℂ L B δ) 0 :=
    (hLan.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline hl₀
  have hRC : HasDerivAt (fun t : ℂ ↦ L (B + t • δ)) (fderiv ℂ L B δ) 0 :=
    hLan.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hlineC hl₀C
  -- near the centre the quotient of the data is near one
  obtain ⟨r₀, hr₀⟩ := G.exists_isLogRadius
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ c : LBond S,
      ‖((retainedBackgroundMovedData V₀ (B + t • δ) c * (V₁ c)⁻¹ : Matˣ) : Mat) - 1‖ < r₀ := by
    refine Filter.eventually_all.2 fun c ↦ ?_
    have h₂ : ContinuousAt (fun t : ℝ ↦
        (retainedBackgroundMovedData V₀ (B + t • δ) c : Mat)) 0 :=
      (retained_background_moved_data_analyticAt V₀ B c).continuousAt.comp_of_eq
        hline.continuousAt hl₀.symm
    have h₃ : ContinuousAt (fun t : ℝ ↦ ‖((retainedBackgroundMovedData V₀ (B + t • δ) c *
        (V₁ c)⁻¹ : Matˣ) : Mat) - 1‖) 0 := by
      simp only [Units.val_mul]
      exact ((h₂.mul continuousAt_const).sub continuousAt_const).norm
    refine h₃.eventually (gt_mem_nhds ?_)
    show ‖((retainedBackgroundMovedData V₀ (B + (0 : ℝ) • δ) c * (V₁ c)⁻¹ : Matˣ) : Mat) - 1‖ < r₀
    rw [← hl₀, hone c, norm_zero]
    exact hr₀.pos
  have hδ' (c : LBond S) : fderiv ℂ L B δ c ∈ G.lie := by
    refine _root_.CoreLean.RetainedUnit.hasDerivAt_mem_lie hG (GaugeGroup.isClosed_lie G.isClosed_mats) ((hasDerivAt_pi.1 hRC) c) ?_
    filter_upwards [hnear] with t ht
    have hmem : retainedBackgroundMovedData V₀ (B + t • δ) c * (V₁ c)⁻¹ ∈ G.carrier := by
      rw [hV₁]
      exact G.carrier.mul_mem (_root_.CoreLean.RetainedVariational.retainedBackgroundMovedData_mem_carrier hV₀
        (fun c ↦ hG.add_mem _ (hB c) _ (G.smul_mem_lie (hδ c) t)) c)
        (G.carrier.inv_mem (_root_.CoreLean.RetainedVariational.retainedBackgroundMovedData_mem_carrier hV₀ hB c))
    obtain ⟨A, hA, -, -, hlog, -⟩ := hr₀.chart _ hmem (ht c).le
    have he : L (B + (t : ℂ) • δ) c = A := by
      rw [hL, Complex.coe_smul]
      simp only [WilsonLoop.layerRows, _root_.CoreLean.Average.logU]
      rw [hlog, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    rw [he]
    exact hA
  -- the derivative of the constraint field of the data
  have hμ : HasDerivAt (fun t : ℝ ↦ constraintField S .mean
      (retainedBackgroundMovedData V₁ (L (B + t • δ))) V₁) (dataDeriv V₀ δ B) 0 := by
    have hp : HasDerivAt (fun t : ℝ ↦ (B + t • δ, B)) (δ, (0 : LBond S → Mat)) 0 :=
      hline.prodMk (hasDerivAt_const (0 : ℝ) B)
    have h₂ := (hc.data.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq
      (0 : ℝ) hp (Prod.ext hl₀ rfl)
    refine h₂.congr_of_eventuallyEq (hnear.mono fun t ht ↦ ?_)
    have he : retainedBackgroundMovedData V₁ (L (B + t • δ)) =
        retainedBackgroundMovedData V₀ (B + t • δ) := by
      funext c
      rw [hL]
      exact WilsonLoop.expU_I_smul_layerRows_mul ((ht c).trans hr₀.lt_one)
    simp only [he, Function.comp_apply]
    rw [hV₁]
  rw [← hV₁] at h₁ hψ hcf heq
  have hmain := h₁.hasDerivAt_constraintChartMove_curve hr ha₅ hcollar hsep hρ hψ hQ hSize
    hchart₁ hcf (R := fun t : ℝ ↦ L (B + t • δ)) (by rw [← hl₀, hL₀]) hR hδ' hμ ν x
  have hconf : HasDerivAt (fun t : ℝ ↦ (gaugedConfig S U (aC S • φ (B + t • δ)) ν x : Mat))
      (fderiv ℂ (fun B ↦ (gaugedConfig S U (aC S • φ B) ν x : Mat)) B δ) 0 :=
    ((hc.analyticAt_config hSize ν x).differentiableAt.hasFDerivAt.restrictScalars
      ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline hl₀
  have hderiv := hconf.unique (hmain.congr_of_eventuallyEq (heq.mono fun t ht ↦ by
    rw [hL]
    exact ht))
  -- the lift at the centre is the lift before the gauge transformation
  have hlift : dirichletH1 hG Ω (gaugedConfig S U (aC S • φ B))
      (current (aC S) hG (gaugedConfig S U (aC S • φ B))) (dataDeriv V₀ δ B) =
        gaugedLift hG Ω U (aC S • φ B) (dataDeriv V₀ δ B) :=
    dirichletH1_gaugedConfig_eq (X := aC S • φ B) hcov hY hd h₁.continuationPairData
      (h₁.slice 0 fun _ ↦ G.zero_mem_lie).wide hm hsep (dataDeriv V₀ δ B)
  have hκ : moveGaugeDeriv S (gaugedConfig S U (aC S • φ B))
      (gaugedLift hG Ω U (aC S • φ B) (dataDeriv V₀ δ B)) =
        gaugedKappa hG Ω U (aC S • φ B) (dataDeriv V₀ δ B) :=
    funext fun y ↦ moveGaugeDeriv_gauge hSize hc.chart_move hnear₁ hw _ y
  rw [hderiv, hlift, hκ]

end CoreLean.RetainedVariational
