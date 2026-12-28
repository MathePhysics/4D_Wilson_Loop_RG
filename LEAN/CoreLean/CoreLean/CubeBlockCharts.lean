module

public import CoreLean.CubeObjects
public import CoreLean.CubeBlockChar

@[expose] public section

/-! # `prop:cube-gauge`, CG9c-2: the charts of the averages of the derived minimiser

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps") at a representative:
by part (i), `(𝐔₀^u)^ĝ = W = Z^{w''}` on the bonds of `□₀`, `Z = e^{ia₀𝔥}`, and `ĝu = ū` is the transformation
constant on the blocks with the value `u(y)` (`blockConst`), so that `𝐔₀ = Z^{ū^{−1}w''}` on the bonds of `□₀`
(`derived_eq_gauge_Z`). A determining block `Δ(p)` of the scale `≥ 1` lies in `Ω_1 ⊆ □₀` (`derived_Ω_subset`), so that
`charts_of_gauge_Z` gives the charts of the averages of `𝐔₀` at its points (`cube_block_charts`).
* `derived_eq_gauge_Z`, `block_subset_cube0`, `cube_block_charts`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

variable {S : SeqDom} {hG : G.LieInput}

/-- **`𝐔₀ = Z^{ū^{−1}w''}` on the bonds of `□₀`**, from part (i). -/
theorem derived_eq_gauge_Z {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hid : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x = c.W q μ x)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    (c.Z q).gauge (fun z => (blockConst (cubeT S Q n hn k) (cubeU S n k q) z)⁻¹ * c.w'' q z) μ x =
      cubeDerived Q n hn k q U μ x := by
  have h := hid μ x hx
  unfold CubeChart.W at h
  simp only [Config.gauge, CubeChart.ghat] at h ⊢
  -- `W(b) = ū(x)u(x)^{−1}u(x)𝐔₀(b)u(x + e)^{−1}u(x + e)ū(x + e)^{−1}`
  have e : c.w'' q x * c.Z q μ x * (c.w'' q (x + unit _ μ))⁻¹ =
      blockConst (cubeT S Q n hn k) (cubeU S n k q) x * cubeDerived Q n hn k q U μ x *
        (blockConst (cubeT S Q n hn k) (cubeU S n k q) (x + unit _ μ))⁻¹ := by
    refine h.symm.trans ?_
    group
    rfl
  calc (blockConst (cubeT S Q n hn k) (cubeU S n k q) x)⁻¹ * c.w'' q x * c.Z q μ x *
        ((blockConst (cubeT S Q n hn k) (cubeU S n k q) (x + unit _ μ))⁻¹ * c.w'' q (x + unit _ μ))⁻¹
      = (blockConst (cubeT S Q n hn k) (cubeU S n k q) x)⁻¹ *
          (c.w'' q x * c.Z q μ x * (c.w'' q (x + unit _ μ))⁻¹) *
          blockConst (cubeT S Q n hn k) (cubeU S n k q) (x + unit _ μ) := by group
    _ = cubeDerived Q n hn k q U μ x := by rw [e]; group

/-- A determining block of the scale `≥ 1` of `T_□` lies in `□₀`. -/
theorem block_subset_cube0 (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (p : BPt (cubeT S Q n hn k)) (hp : 1 ≤ p.val.1) {x : Site (SequenceAverages.N0 S)}
    (hx : (cubeT S Q n hn k).ef x ∈ (cubeT S Q n hn k).Δy p.val) : x ∈ fineSet S (cube0 S n k) :=
  derived_Ω_subset S Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k) p.val.1 hp
    (Δy_subset_Ω_of_det (cubeT S Q n hn k) p hx)

/-- **The charts of the averages of `𝐔₀` at the points of a determining block of the scale `≥ 1`.** -/
theorem cube_block_charts {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hid : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x = c.W q μ x)
    (p : BPt (cubeT S Q n hn k)) (hp : 1 ≤ p.val.1)
    (hGood : ∀ j < p.val.1, ∀ y : Level[cubeT S Q n hn k,j + 1],
      levelPoint (cubeT S Q n hn k) (j + 1) y ∈ (cubeT S Q n hn k).Δy p.val →
      GoodAt (averaged (cubeT S Q n hn k) (c.Z q) j) (embedSite[cubeT S Q n hn k] j y) (hS (cubeT S Q n hn k)))
    (hAd : ∀ x : Site (SequenceAverages.N0 S), (cubeT S Q n hn k).ef x ∈ (cubeT S Q n hn k).Δy p.val →
      ∀ X : Mat, ‖Ad ((blockConst (cubeT S Q n hn k) (cubeU S n k q) x)⁻¹ * c.w'' q x) X‖ ≤ 2 * ‖X‖) :
    BlockCharts (cubeT S Q n hn k) p (cubeDerived (S := S) Q n hn k q U) :=
  charts_of_gauge_Z (cubeT S Q n hn k) p (c.Z q) _ (fun μ x hx hx' =>
    derived_eq_gauge_Z c q U hid ⟨block_subset_cube0 Q hn k p hp hx, block_subset_cube0 Q hn k p hp hx'⟩)
    hGood hAd

end RetainedSmallField
end CoreLean

end
