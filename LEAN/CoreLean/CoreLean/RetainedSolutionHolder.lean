import CoreLean.RetainedRegularPairSetting
import CoreLean.RetainedGlobalBounds
import CoreLean.RetainedVectorSchauderComplete

/-! Weighted Hölder regularity for physical solutions on a Dirichlet domain. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks
  PairConcrete Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L^S.mM : ℕ) : ℝ)

/-- The transport hypothesis on paths starting in either determining region. -/
def RetainedSolutionTransports (V : Cfg) : Prop :=
  ∀ (y : Bp S), let j := S.toDomSeq.sc y.1
    ∀ (x : Fine), (Blocks.dinf y.1 x < S.L^j ∨ x ∈ Blk S.toDomSeq j y.1) →
      ∀ γ : List (Bond (SequenceAverages.N0 S)), Transports.IsPath x γ → γ.length ≤ S.L^j →
      ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖

/-- The coefficient in the solution estimate, with the physical
curvature and Hessian constants. -/
def retainedSolutionHolderConstant (L N : ℕ) (δ β qQ Bg : ℝ) : ℝ :=
  let EL := (L : ℝ)^10 * Real.exp (δ * (L : ℝ)^4)
  let curvature := 512 * (N : ℝ) + 252 * (N : ℝ) * Real.sqrt N
  EL * (L : ℝ)^4 * (3 + InteriorSchauder.CI β) *
    (2 + (1 / 8 : ℝ) * (L : ℝ)^4 * curvature + qQ + 8 * EL * Bg + 6 * L)

/-- The physical solution estimate for the compressed vector precision,
with the four backward sources formed on the entire fine lattice. -/
def RetainedSolutionHolderTheorem {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (ΩD : Set Torus) (U V : Cfg) (δ β₀ β ε B₀ Bβ B'₀ B'β qQ σ : ℝ)
    (w : Bp S → ℝ), 0 < δ → 0 < β → β < 1 → 1 ≤ qQ → -3 ≤ σ → σ ≤ 3 →
    0 ≤ B₀ → S.IsWide ΩD →
    max (4 * (S.L : ℝ)^2) (max (S.toContSeq.r1 (1 / 2) (δ / 2))
      (32 * Real.log S.L / δ)) ≤ RM → 16 ≤ ellT S.L S.mT →
    landauWeightOfRate (δ / 8) w →
    PhysicalPropagatorBounds hG ΩD U V δ β₀ ε B₀ Bβ B'₀ B'β →
    (∀ i x, V i x ∈ G.complexified) →
    RetainedPairSmallCubeGauges G V (retainedVectorSchauderGaugeCutoff N) →
    RetainedSolutionTransports V →
    (∀ f : Forms,
      landauValueNorm w (σ - 1) (constraintOp S (fun _ => True) logM V 1 f) ≤
        qQ * landauValueNorm w (σ + 1) f) →
  ∀ (v p : Forms) (J : Fin 4 → Forms),
    (∀ μ x, v μ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
    (∀ κ μ x, J κ μ x ∈ G.lieC) →
    let D := S.ef ⁻¹' ΩD
    (∀ μ x, x ∉ bondsOf D μ → v μ x = 0) →
    (∀ μ x, x ∈ bondsOf D μ →
      DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
        physicalVectorDivergence false (aC S) V J μ x + p μ x) →
    let grad := fun i : Fin 4 × Fin 4 => Dfw (aC S) V i.1 (v i.2)
    landauLocalHolderNorm V w β σ grad ≤
      retainedSolutionHolderConstant S.L N δ β qQ (retainedGlobalBoundConstant S δ B₀) *
        (landauValueNorm w (σ + 1) v + landauValueNorm w σ grad +
          (∑ κ, landauLocalHolderNorm V w β σ (J κ)) + landauValueNorm w (σ - 1) p)

/-- The lower-order terms in the component equation before cutting them
off to the equation cube. -/
def retainedSolutionRemainder {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (V : Cfg) (v p : Forms) : Forms :=
  fun μ x => p μ x + vectorDirichletDP hG S V D v μ x -
    (Kop (aC S) V v μ x + hessOp' (aC S) hG V v μ x +
      constraintOp S (fun _ => True) logM V 1 v μ x)

/-- The component equation holds on every retained bond and uses the
untruncated physical backward differences of the sources. -/
theorem retained_solution_component_equation {G : GaugeGroup N} (hG : G.LieInput)
    (D : Set Fine) (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified)
    (v p : Forms) (J : Fin 4 → Forms)
    (hv : ∀ μ x, v μ x ∈ G.lieC) (hvD : ∀ μ x, x ∉ bondsOf D μ → v μ x = 0)
    (hEq : ∀ μ x, x ∈ bondsOf D μ →
      DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
        physicalVectorDivergence false (aC S) V J μ x + p μ x)
    (μ : Fin 4) (x : Fine) (hx : x ∈ bondsOf D μ) :
    Lap (aC S) V (v μ) x =
      (∑ κ, Dbw (aC S) V κ (J κ μ) x) + retainedSolutionRemainder hG D V v p μ x := by
  classical
  have hvP : piF1 hG D v = v := by
    funext i z
    change (bondsOf D i).indicator (fun z => piProj hG (v i z)) z = v i z
    by_cases hz : z ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, RelativeAverage.piProj_self hG (hv i z)]
    · rw [Set.indicator_of_notMem hz, hvD i z hz]
  have hOp := congrFun (congrFun (As_sub_Delta_retained hG S V hV D hvP) μ) x
  change Asop S hG V v μ x - DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S) v μ x =
    vectorDirichletDP hG S V D v μ x at hOp
  rw [Asop_eq_laplacian_add_curvature, hEq μ x hx] at hOp
  rw [physicalVectorDivergence_apply] at hOp
  change Lap (aC S) V (v μ) x + Kop (aC S) V v μ x + hessOp' (aC S) hG V v μ x +
      constraintOp S (fun _ => True) logM V 1 v μ x -
        ((∑ κ, Dbw (aC S) V κ (J κ μ) x) + p μ x) =
    vectorDirichletDP hG S V D v μ x at hOp
  unfold retainedSolutionRemainder
  rw [← hOp]
  abel

end

end CoreLean.WalkLocal
