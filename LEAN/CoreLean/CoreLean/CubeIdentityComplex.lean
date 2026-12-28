module

public import CoreLean.RealPointsConvex
public import CoreLean.CubeObjects
public import CoreLean.CubeBallSet

@[expose] public section

/-! # `prop:cube-gauge`, CG6e-5: the identity `(𝐔₀^u)^ĝ = W` at a complex representative

Proof of `prop:cube-gauge`, "The transformation": "Hence `g` extends to a holomorphic function of `A' ∈ 𝒜`, and the
identity `(𝐔₀^u)^g = W`, which holds at the real points of the ball `𝒜`, holds on `𝒜` by Lemma `lem:real-points`(i)."

With `ĝ = ūu^{−1}`, `(𝐔₀^u)^ĝ = 𝐔₀^ū` (`gauge_ghat`). On the ball `𝒜` let `F(A') = U₀(B(A'))^ū` at a bond, `U₀` a fixed
chart's configuration at the base `U`, and `H(A') = W(A')` there. If `F` and `H` are analytic at the points of `𝒜` with
values in `𝔤^c` and agree at its real points, they agree at its points with values in `𝔤^c`
(`extend_real_identity_convex`); where the derived minimiser is `U₀(B(A'))` on the bonds of `□₀`
(`cubeDerived_eq_fixed`), this is the identity (`cube_identity_of_facts`).
* `gauge_ghat`, `cube_identity_of_facts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`(𝐔₀^u)^ĝ = 𝐔₀^ū`.** -/
theorem gauge_ghat (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (V : Config N (SequenceAverages.N0 S)) :
    (V.gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U) =
      V.gauge (blockConst (cubeT S Q n hn k) (cubeU S n k q)) := by
  funext μ x
  change (blockConst (cubeT S Q n hn k) (cubeU S n k q) x * (cubeU S n k q x)⁻¹) *
      (cubeU S n k q x * V μ x * (cubeU S n k q (x + unit (SequenceAverages.N0 S) μ))⁻¹) *
      (blockConst (cubeT S Q n hn k) (cubeU S n k q) (x + unit (SequenceAverages.N0 S) μ) *
        (cubeU S n k q (x + unit (SequenceAverages.N0 S) μ))⁻¹)⁻¹ =
    blockConst (cubeT S Q n hn k) (cubeU S n k q) x * V μ x *
      (blockConst (cubeT S Q n hn k) (cubeU S n k q) (x + unit (SequenceAverages.N0 S) μ))⁻¹
  group

/-- **The identity on the ball from its real points** (see the module documentation). -/
theorem cube_identity_of_facts (hGc : IsClosed G.mats) {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k}
    {k : Fin 4 → Fin (stepQ S n)} (c : CubeChart Q n hn k) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J : XBonds S (cube0 S n k) → Mat) {ρ : ℝ} (hρ : 0 < ρ)
    (F : (XBonds S (cube0 S n k) → Mat) → Config N (SequenceAverages.N0 S))
    (hF : ∀ μ x, ∀ A' ∈ cubeBall S n k U ρ, (∀ b, A' b ∈ G.lieC) →
      AnalyticAt ℂ (fun A'' => (((F A'').gauge (blockConst (cubeT S Q n hn k)
        (cubeU S n k (cubeMkPair n k A'' U J))) μ x : GLN) : Mat)) A')
    (hH : ∀ μ x, ∀ A' ∈ cubeBall S n k U ρ, (∀ b, A' b ∈ G.lieC) →
      AnalyticAt ℂ (fun A'' => ((c.W (cubeMkPair n k A'' U J) μ x : GLN) : Mat)) A')
    (hReal : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → ∀ A' ∈ cubeBall S n k U ρ, (∀ b, A' b ∈ G.lie) →
      (F A').gauge (blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A' U J))) μ x =
        c.W (cubeMkPair n k A' U J) μ x)
    {A' : XBonds S (cube0 S n k) → Mat} (hA : A' ∈ cubeBall S n k U ρ) (hAl : ∀ b, A' b ∈ G.lieC)
    (hFeq : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      cubeDerived (S := S) Q n hn k (cubeMkPair n k A' U J) U μ x = F A' μ x)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    (((cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (cubeU S n k (cubeMkPair n k A' U J))).gauge
      (CubeChart.ghat Q n hn k (cubeMkPair n k A' U J) U)) μ x = c.W (cubeMkPair n k A' U J) μ x := by
  have hext := extend_real_identity_convex hG hGc (cubeBall_open k U hρ) (cubeBall_convex k U hρ)
    (zero_mem_cubeBall k U hρ)
    (fun A'' => (((F A'').gauge (blockConst (cubeT S Q n hn k) (cubeU S n k (cubeMkPair n k A'' U J))) μ x : GLN) :
      Mat))
    (fun A'' => ((c.W (cubeMkPair n k A'' U J) μ x : GLN) : Mat))
    (hF μ x) (hH μ x) (fun A'' hA'' hr => congrArg (fun v : GLN => (v : Mat)) (hReal μ x hx A'' hA'' hr)) A' hA hAl
  rw [gauge_ghat]
  refine Units.ext ?_
  refine Eq.trans ?_ hext
  simp only [Config.gauge]
  rw [hFeq μ x hx]

end RetainedSmallField
end CoreLean

end
