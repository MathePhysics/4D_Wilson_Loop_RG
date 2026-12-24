module

public import CoreLean.CubeCovClause
public import CoreLean.CubeGaugeStatement
public import CoreLean.CubeChartData
public import CoreLean.CubeHoloReal

@[expose] public section

/-! # `prop:cube-gauge`, CG11a: the chart of `□₀`, the identity (i), and the domain of holomorphy

Proof of `prop:cube-gauge`. The data of the background field at the trivial pair of `□₀` (`cube_chart_data`) are a
chart (`cube_chart_nonempty`). At a representative, the identity `𝐔₀^{blockConst(u)} = W` on the bonds of `□₀`
(`cube_identity_rep`) gives (i): `𝐔₀^w = ((𝐔₀^u)^ĝ)^{w''^{−1}} = W^{w''^{−1}} = e^{ia₀𝔥}` (`CubeChart.gauge_w`,
`CubeChart.W_gauge_inv`; `CubeChart.gauge_eq_of`). For the holomorphy (ii), the set of the `A'` at which `w` and `𝔥`
are holomorphic in `A'` at every site and bond is open (`isOpen_analyticAt`, finitely many sites and bonds), and the
functions are differentiable on it (`CubeChart.holoSet`, `CubeChart.isOpen_holoSet`, `CubeChart.differentiableOn_holoSet`).
* `cube_chart_nonempty`, `CubeChart.gauge_eq_of`, `CubeChart.holoSet`, `CubeChart.isOpen_holoSet`,
  `CubeChart.differentiableOn_holoSet`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **A chart of `□₀` exists.** -/
theorem cube_chart_nonempty (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) : Nonempty (CubeChart Q n hn k) := by
  obtain ⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩ :=
    cube_chart_data G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  exact ⟨⟨hΩ, D, F₀, hmove, hinner, hcont, hcov⟩⟩

variable {S : SeqDom} {hG : G.LieInput}

namespace CubeChart

variable {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
  (c : CubeChart Q n hn k)

/-- **(i) `𝐔₀^w = e^{ia₀𝔥}`** on the bonds of `□₀`, from `𝐔₀^{blockConst(u)} = W` there. -/
theorem gauge_eq_of (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hId : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (ghat Q n hn k q U)) μ x = c.W q μ x) :
    ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (cubeDerived Q n hn k q U).gauge (c.w q U) μ x = expU ((Complex.I * aC S) • c.h q μ x) := by
  intro μ x hx
  rw [c.gauge_w q U]
  have h1 := congrFun (congrFun (c.W_gauge_inv q) μ) x
  have h2 := hId μ x hx
  simp only [Config.gauge] at h1 h2 ⊢
  rw [h2, h1]
  simp only [AverageHolo.moveC, oneC, Pi.smul_apply, smul_smul, mul_one]

/-- The `A'` at which `w` and `𝔥` are holomorphic in `A'` at every site and bond. -/
def holoSet (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) :
    Set (XBonds S (cube0 S n k) → Mat) :=
  {A₀ | (∀ x, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
      ((c.w (cubeMkPair n k A' U J) U x : GLN) : Mat)) A₀) ∧
    ∀ μ y, AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => c.h (cubeMkPair n k A' U J) μ y) A₀}

theorem isOpen_holoSet (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J : XBonds S (cube0 S n k) → Mat) :
    IsOpen (c.holoSet U J) := by
  have e : c.holoSet U J =
      (⋂ x, {A₀ | AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat =>
        ((c.w (cubeMkPair n k A' U J) U x : GLN) : Mat)) A₀}) ∩
      ⋂ μ, ⋂ y, {A₀ | AnalyticAt ℂ (fun A' : XBonds S (cube0 S n k) → Mat => c.h (cubeMkPair n k A' U J) μ y) A₀} := by
    ext A₀
    simp only [holoSet, mem_inter_iff, mem_iInter, mem_setOf_eq]
  rw [e]
  exact (isOpen_iInter_of_finite fun x => isOpen_analyticAt ℂ _).inter
    (isOpen_iInter_of_finite fun μ => isOpen_iInter_of_finite fun y => isOpen_analyticAt ℂ _)

theorem differentiableOn_holoSet (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (J : XBonds S (cube0 S n k) → Mat) :
    (∀ x, DifferentiableOn ℂ (fun A' => ((c.w (cubeMkPair n k A' U J) U x : Matˣ) : Mat)) (c.holoSet U J)) ∧
      ∀ μ y, DifferentiableOn ℂ (fun A' => c.h (cubeMkPair n k A' U J) μ y) (c.holoSet U J) :=
  ⟨fun x _ hA => (hA.1 x).differentiableAt.differentiableWithinAt,
    fun μ y _ hA => (hA.2 μ y).differentiableAt.differentiableWithinAt⟩

end CubeChart

end RetainedSmallField
end CoreLean

end
