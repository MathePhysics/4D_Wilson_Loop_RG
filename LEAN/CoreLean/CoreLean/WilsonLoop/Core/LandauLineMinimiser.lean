module

public import CoreLean.WilsonLoop.Core.FullSeqMinimiser
public import CoreLean.WilsonLoop.Core.LandauLineOperators
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# The minimiser along the complex lines of the background

Supplement `S-lem:top-taylor`(ii): along a complex line `A(τ)` of the background the minimiser
`H_π = G_π Q^* (Q G_π Q^*)⁻¹` (`landauMinimiser`) of the pair `(U(τ), J(τ))`,
`U(τ) = e^{ia₀A(τ)}`, is holomorphic in `τ` and its kernel is bounded, on a disc and with constants
which do not depend on the level, the torus, the field nor the sequence of domains.  This is Core
`thm:landau-operators`(i), (iii) at the pairs of the line (`Core/LandauLineOperators.lean`); for
`(Q G_π Q^*)⁻¹` see `Core/LandauLineLayerInverse.lean`.

## Main statements

* `WilsonLoop.analyticAt_landauMinimiser`: `H_π` is holomorphic along every holomorphic family of
  pairs `(e^{iX}, J(e^{iX}))` at which `thm:landau-operators` holds.
* `ZeroCouplingSetting.exists_landauMinimiser_isLandauLine`: along the complex lines of the
  background it is holomorphic and its kernel is bounded, uniformly.

## References

* Supplement `S-lem:top-taylor`(ii).
* Core `def:landau-operators`(ii), `thm:landau-operators`(i), (iii), `eq:minimiser-kernel`.
-/

@[expose] public section

open Filter Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices PairConcrete RelativeAverage SequenceAverages SequenceIndex
  WalkFamilies WalkLocal _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The minimiser `H_π` is holomorphic along the holomorphic families of regular pairs** (Core
`thm:landau-operators`(i)): where `thm:landau-operators` holds at the pair `(e^{iX(p₀)}, J)` of the
torus about `1`, `J` the current. -/
theorem analyticAt_landauMinimiser {S : SeqDom} {hG : G.LieInput} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {X : E → Form1 N (SequenceAverages.N0 S)} {p₀ : E}
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ} (hX : AnalyticAt ℂ X p₀)
    (hP : RetainedLandauOperatorsAt hG Set.univ oneC (X p₀)
      (current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (X p₀))) γ δ B Bβ Bmix)
    (ν : LBond S → Mat) :
    AnalyticAt ℂ (fun p ↦ landauMinimiser S hG (AverageHolo.moveC oneC (X p)) ν) p₀ := by
  have hH : AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S) ↦ dirichletHpi hG Set.univ (AverageHolo.moveC oneC q.1) q.2 ν)
        (X p₀, current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (X p₀))) := by
    have h := (hP.1.2.2.2.2.2.2.1 ν).1
    simpa only [truncD_univ] using h
  have hJ : AnalyticAt ℂ (fun p ↦ current (PairConcrete.aC S) hG
      (AverageHolo.moveC oneC (X p))) p₀ :=
    analyticAt_current _ hG fun μ x ↦
      AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) hX μ x
  exact AnalyticAt.comp (g := fun q : Form1 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S) ↦ dirichletHpi hG Set.univ (AverageHolo.moveC oneC q.1) q.2 ν)
      (f := fun p ↦ (X p, current (PairConcrete.aC S) hG (AverageHolo.moveC oneC (X p))))
        hH (hX.prod hJ)

/-- **The kernel of the minimiser `H_π` is bounded where `thm:landau-operators` holds** on the torus
(Core `thm:landau-operators`(iii), `eq:minimiser-kernel`), at the pair `(e^{iX}U, J)`. -/
theorem retainedLandauMinimiserKernelBounds_of_operatorsAt {S : SeqDom} {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 S)} {X J : Form1 N (SequenceAverages.N0 S)}
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hP : RetainedLandauOperatorsAt hG Set.univ U X J γ δ B Bβ Bmix) :
    RetainedLandauMinimiserKernelBounds (G := G) Set.univ U (AverageHolo.moveC U X)
      (dirichletHpi hG Set.univ (AverageHolo.moveC U X) J) δ B Bβ := by
  obtain ⟨-, -, ⟨-, -, -, hK, -⟩, -⟩ := hP
  simpa only [truncD_univ] using hK

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The minimiser `H_π` along the complex lines of the background** (Supplement
`S-lem:top-taylor`(ii); Core `thm:landau-operators`(i), (iii)): there are constants `δ > 0`,
`B' ≥ 0` and `B_β`, depending on `L` and `G` only, and for a constant `B₆` a radius `ρ > 0`, such
that in the regime, for every complex line `A(τ)` through any field `B` on every torus of the chain,
every sequence of domains `D` of the torus and every `τ` in the disc of the line with
`|τ|‖B‖_∞ < ρ`, the minimiser at the pair `(U(τ), J(τ))`, `U(τ) = e^{ia₀A(τ)}`, is holomorphic at
`τ`, and its kernel has the bound of `thm:landau-operators`(iii) with these constants. -/
theorem exists_landauMinimiser_isLandauLine [ConnectedSpace G.carrier] :
    ∃ δ > (0 : ℝ), ∃ B' ≥ (0 : ℝ), ∃ Bβ : ℝ → ℝ, ∀ {B₆ : ℝ}, 0 ≤ B₆ →
      ∃ ρ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m : ℕ)
        {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace}
        {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))} {r : ℝ},
        P.IsLandauLine n m B r B₆ A →
        ∀ (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R),
        ∀ τ ∈ ball (0 : ℂ) r, ‖τ‖ * ‖B‖ < ρ →
          (∀ ν : LBond D.toSeqDom → Mat, AnalyticAt ℂ (fun z ↦ landauMinimiser D.toSeqDom h𝔤
            (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A z)) ν) τ) ∧
          RetainedLandauMinimiserKernelBounds (S := D.toSeqDom) (G := G) Set.univ oneC
            (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ))
            (landauMinimiser D.toSeqDom h𝔤
              (AverageHolo.moveC oneC (PairConcrete.aC D.toSeqDom • A τ))) δ B' Bβ := by
  obtain ⟨K, a, -, H⟩ :=
    exists_retainedLandauOperatorsAt_isLandauLine_current (G := G) (L := L)
  refine ⟨K.δ, K.δ_pos, K.B, K.B_nonneg, K.Bβ, fun {B₆} hB₆ ↦ ?_⟩
  obtain ⟨ρ, hρ, H⟩ := H hB₆
  refine ⟨ρ, hρ, ?_⟩
  filter_upwards [H] with P H n m B A r hA D τ hτ hτB
  have hP := H n m hA D τ hτ hτB
  exact ⟨analyticAt_landauMinimiser (S := D.toSeqDom)
      (X := fun z ↦ PairConcrete.aC D.toSeqDom • A z) ((hA.analyticOnNhd τ hτ).fun_const_smul) hP,
    retainedLandauMinimiserKernelBounds_of_operatorsAt hP⟩

end ZeroCouplingSetting

end CoreLean.WilsonLoop
