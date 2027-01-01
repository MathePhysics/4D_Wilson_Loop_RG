module

public import CoreLean.WilsonLoop.Core.ConstraintFieldGaugedMove
public import CoreLean.WilsonLoop.Core.FlowDatum
public import CoreLean.WilsonLoop.Core.MoveCharts

/-!
# The datum of a step of the collar flow at regular base data

Core, `lem:collar-flow`, `eq:flow-datum`.  The derivative of the constraint field is taken at data `V`
which are regular at every bond, and which are the averages of the base on the bonds which the
constraint field reads.  The constraint field at a bond does not change with this replacement.

## Main statements

* `CoreLean.WilsonLoop.constraintField_congr_right_of_uses`: the constraint field reads its second
  entry on the same bonds as the first.
* `CoreLean.WilsonLoop.exists_hasDerivAt_constraintField_step`: the datum at a small complex move of a
  reference field.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:constraint-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Filter Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational BlockPaths WalkLocal

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The constraint field at a bond reads its second entry on the bonds of
`criticalRegularConstraintUses` (Core, `eq:constraint-field`). -/
theorem constraintField_congr_right_of_uses (V : LBond S → (Mat)ˣ) {V₀ V₀' : LBond S → (Mat)ˣ}
    {c : LBond S} (hV : ∀ b, criticalRegularConstraintUses S c b → V₀ b = V₀' b) :
    constraintField S .mean V V₀ c = constraintField S .mean V V₀' c := by
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean V V₀ c.scale p = constraintFactor S .mean V V₀' c.scale p := by
    obtain ⟨j, hj⟩ : ∃ j, j = c.scale := ⟨_, rfl⟩
    rw [← hj]
    rcases j with _ | n
    · rfl
    by_cases hin : p ∈ S.Ω (n + 1)
    · simp only [constraintFactor, ite_eq_left hin]
    · have h₁ := critical_regular_constraint_local_transport S V₀ V₀' c hV n hj.symm p hp hin
      dsimp only at h₁
      simp only [constraintFactor, ite_eq_right hin, blockTransport]
      exact congrArg (expMeanLog S) (funext fun x ↦ by rw [h₁ x])
  simp only [constraintField]
  rw [hfactor _ (Or.inl rfl), hfactor _ (Or.inr rfl), hV c (Or.inl rfl)]

variable [NeZero N]

/-- **The derivative of the constraint field maps the derivative of the averages to `Q(W)H`** (Core,
`lem:collar-flow`, the identity `𝔏(m_W(A) - ∂Λ_WA) = Q(W)A`), at data `V` which are the averages of `W` on
the bonds which the constraint field reads at `c`. -/
theorem dataDeriv_averageDeriv_eq_of_uses {W : Config N (SequenceAverages.N0 S)}
    {V : LBond S → (Mat)ˣ} {c : LBond S} (hpair : AnalyticAt ℂ (constraintPair V) (0, 0))
    (hV : ∀ b, criticalRegularConstraintUses S c b → V b = layerData S W b)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean W W p)
    (hW : ∀ b : LBond S,
      SFCov.QGood1 (hS S) S.mT S.k W b.scale b.val.2.2 (crd S b.scale b.val.2.1))
    (hQ : HasFDerivAt (fun H : Form1 N (SequenceAverages.N0 S) ↦ relativeAverage S W H c)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S ↦ Mat) c).comp
        (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W).toContinuousLinearMap) 0)
    (hid : ∀ᶠ H : Form1 N (SequenceAverages.N0 S) in 𝓝 0,
      constraintField S .mean (layerData S (gaugedConfig S W (aC S • H))) (layerData S W) c =
        relativeAverage S W H c)
    (H : Form1 N (SequenceAverages.N0 S)) :
    dataDeriv V (gaugedAverageDeriv S W H) 0 c =
      Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W H c := by
  have hline : HasDerivAt (fun σ : ℂ ↦ σ • H) H 0 := by
    have h₁ := (hasDerivAt_id (0 : ℂ)).smul_const H
    rw [one_smul] at h₁
    exact h₁
  have h₁ := hasDerivAt_constraintField_curve (V₀ := V) hpair (c := c)
    (V := fun σ : ℂ ↦ layerData S (gaugedConfig S W (aC S • (σ • H)))) (Y := gaugedAverageDeriv S W H)
    (fun b hb ↦ by
      rw [hV b hb]
      simp only [zero_smul, smul_zero, gaugedConfig, RelativeAverage.moveC_zero]
      refine congrFun (congrArg (layerData S) ?_) b
      funext μ x
      simp only [Config.gauge, gaugedTransform_zero, inv_one, one_mul, mul_one])
    (fun b hb ↦ by rw [hV b hb]; exact hasDerivAt_layerData_gaugedConfig hchart (hW b) H)
  have h₂ : HasDerivAt (fun σ : ℂ ↦ relativeAverage S W (σ • H) c)
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) W H c) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun σ : ℂ ↦ σ • H) (0 : ℂ) hQ hline (zero_smul ℂ H).symm
  have h₃ : Tendsto (fun σ : ℂ ↦ σ • H) (𝓝 0) (𝓝 0) := by
    have := hline.continuousAt.tendsto
    rwa [zero_smul] at this
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [h₃.eventually hid] with σ hσ
  rw [← hσ]
  exact constraintField_congr_right_of_uses _ hV

/-- **The datum of a step** (Core, `eq:flow-datum`): there is a number `c₀ > 0`, which depends on the block
size and `G` only, with the following property.  Let `U` be a gauge field with the bounds of
`eq:base-setting` with the constant `α` on a set which contains a support, and let `W = e^{ia₀A}U` and
`Γ = e^{ia₀A₂}U` with forms which are at most `s₀` in the unit of the spacing, where `L²α, Ls₀ ≤ c₀`.  Let
the averages of `W` be `θ e^{isE}M(Γ)θ⁻¹` at the bonds which the constraint field reads at `c`, and let
`V` be data which are these averages there, and at which the constraint field is holomorphic.  Then the
constraint field of the transformed data of the flow against `V` has the derivative
`Q(W)K + 𝔏_V(E + R)` at `σ = 0`. -/
theorem exists_hasDerivAt_constraintField_step (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ S : SeqDom, S.L = L → 2 ≤ S.mT → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω Z : Set (Site (SequenceAverages.N0 S)), SupportCollar S Ω → Ω ⊆ Z →
      ∀ U : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G U →
      ∀ α s₀ : ℝ, 0 ≤ α → 0 < s₀ → (S.L : ℝ) ^ 2 * α ≤ c₀ → (S.L : ℝ) * s₀ ≤ c₀ →
      WalkLocal.RetainedBaseFieldBounds (S := S) hG Z U α →
      ∀ A A₂ : Form1 N (SequenceAverages.N0 S), (∀ μ x, A μ x ∈ G.lieC) → (∀ μ x, A₂ μ x ∈ G.lieC) →
        (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ s₀) →
        (∀ μ x, vectorBlockSpacing S x * ‖A₂ μ x‖ ≤ s₀) →
      ∀ (θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (K : Form1 N (SequenceAverages.N0 S)) (E : LBond S → Matrix (Fin N) (Fin N) ℂ) (s : ℂ)
        (c : LBond S) (V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ),
        AnalyticAt ℂ (constraintPair V) (0, 0) →
        (∀ b, criticalRegularConstraintUses S c b →
          V b = layerData S (AverageHolo.moveC U (aC S • A)) b) →
        (∀ b, criticalRegularConstraintUses S c b → layerData S (AverageHolo.moveC U (aC S • A)) b =
          θ (bondStart b) * (expU (s • Complex.I • E b) *
            layerData S (AverageHolo.moveC U (aC S • A₂)) b) * (θ (bondEnd b))⁻¹) →
        HasDerivAt (fun σ : ℂ ↦ constraintField S .mean
            (flowCurve S (AverageHolo.moveC U (aC S • A₂)) θ
              (fun x ↦ -moveGaugeDeriv S (AverageHolo.moveC U (aC S • A)) K x) K E s σ) V c)
          (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
              (AverageHolo.moveC U (aC S • A)) K c +
            dataDeriv V (fun b ↦ E b + flowRemainder S (AverageHolo.moveC U (aC S • A₂))
              (AverageHolo.moveC U (aC S • A)) θ K K E s b) 0 c) 0 := by
  obtain ⟨c₁, hc₁, hmove⟩ := exists_constraintField_gaugedMove (N := N) G hG G.isClosed_mats
    ((L - 1) / 2) (by omega)
  obtain ⟨ρ, C, hρ, -, hcharts⟩ := exists_hasMoveCharts (N := N) G ((L - 1) / 2) (by omega)
  refine ⟨min c₁ ρ, by positivity, ?_⟩
  intro S hSL hmT hRM Ω Z hΩ hΩZ U hU α s₀ hα hs₀ hαc hsc hB A A₂ hA hA₂ hAs hA₂s θ K E s c V hpair hV hWb
  have hh : hS S = (L - 1) / 2 := by have := SequenceAverages.L_eq S; omega
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  rw [le_min_iff] at hαc hsc
  have hgood := hmove S hh hmT hRM Ω Z hΩ hΩZ U hU α s₀ hα hs₀ hαc.1 hsc.1 hB
  have hchart : HasMoveCharts G S U A C := hcharts S hh U α hα hαc.2 hU
    (fun p hp ↦ determiningBlockPlaquetteChart_of_baseFieldBounds (S := S) hΩ hRM hΩZ hα hB hp) A
    fun μ x ↦ (hAs μ x).trans ((le_mul_of_one_le_left hs₀.le hL₁).trans hsc.2)
  exact hasDerivAt_constraintField_flowCurve hpair hV
    (dataDeriv_averageDeriv_eq_of_uses hpair hV hchart.chart_move (fun b ↦ (hgood A hA hAs b).1)
      (hgood A hA hAs c).2.1 (hgood A hA hAs c).2.2 K)
    (fun b _ ↦ (hgood A₂ hA₂ hA₂s b).1) hWb

end CoreLean.WilsonLoop
