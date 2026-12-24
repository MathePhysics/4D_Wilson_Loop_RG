module

public import CoreLean.CubeCovChart
public import CoreLean.CubeCovData
public import CoreLean.CubeFactor

@[expose] public section

/-! # `prop:cube-gauge`, CG7d2: the transformation `ū` of the covariance (iii)

Proof of `prop:cube-gauge`, "The covariance (iii)": "Hence `𝔥' = Ad_c𝔥`, `w''' = cw''c^{−1}`, and
`W' = (e^{ia₀Ad_c𝔥})^{cw''c^{−1}} = W^c`. Let `k̄ ≔ ĝ'^{−1}cĝ`. At the points of `𝐁` it equals `(cuk^{−1})^{−1}cu = k`,
and `𝐔₀^{k̄} = ((𝐔₀^{ĝ})^c)^{ĝ'^{−1}} = W'^{ĝ'^{−1}} = 𝐔₀'`. … Finally `w' = w'''^{−1}ĝ' = cw''^{−1}c^{−1}ĝ' =
cw''^{−1}ĝk̄^{−1} = cwk̄^{−1}`." Here `ĝ` of the core is `blockConst(u)`, the product of the chart's `ĝ` and `u`
(`ghat_mul_cubeU`). For two representatives `q` and `q^v`, `c = v(x_□)`:
* `B''(q^v) = Ad_cB''(q)` (`B_gaugePair`), so `𝔥(q^v) = Ad_c𝔥(q)` and `w''(q^v) = cw''(q)c^{−1}` (`CubeChart.h_Ad`,
  `CubeChart.w''_Ad`), hence `W(q^v) = W(q)^c` (`CubeChart.W_gaugePair_of`);
* `ū ≔ blockConst(u_{q^v})^{−1}·c·blockConst(u_q)` on `□₀` and `v` elsewhere (`cubeBar`); at the points of the
  determining set it is `v`, by `u_{q^v} = c u_q v^{−1}` on `□₀` (`cubeU_gaugePair`) and the off-cube definition;
* on the bonds of `□₀`, `𝐔₀(q^v) = 𝐔₀(q)^{ū}`, from the identity `𝐔₀^{blockConst(u)} = W` at both representatives
  (`cube_identity_rep`, taken as a hypothesis here) and `W(q^v) = W(q)^c`;
* on `□₀`, `w(q^v) = c w(q) ū^{−1}`, by group algebra.
* `ghat_mul_cubeU`, `CubeChart.W_gaugePair_of`, `cubeBar`, `CubeChart.cov_exists`. -/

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

variable {S : SeqDom} {hG : G.LieInput}

/-- `ĝu = blockConst(u)`. -/
theorem ghat_mul_cubeU (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (x : Site (SequenceAverages.N0 S)) :
    CubeChart.ghat Q n hn k q U x * cubeU S n k q x = blockConst (cubeT S Q n hn k) (cubeU S n k q) x := by
  simp only [CubeChart.ghat, inv_mul_cancel_right]

/-- The transformation `ū` of the covariance: `blockConst(u_{q'})^{−1}·c·blockConst(u_q)` on `□₀`, `v` elsewhere. -/
def cubeBar (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q q' : PairOn (N := N) S (cube0 S n k)) (g : GLN) (v : Site (SequenceAverages.N0 S) → GLN) :
    Site (SequenceAverages.N0 S) → GLN := by
  classical
  exact fun x => if x ∈ fineSet S (cube0 S n k) then
    (blockConst (cubeT S Q n hn k) (cubeU S n k q') x)⁻¹ * g * blockConst (cubeT S Q n hn k) (cubeU S n k q) x
  else v x

namespace CubeChart

variable {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
  (c : CubeChart Q n hn k)

/-- `W(q') = W(q)^c` when `𝔥(q') = Ad_c𝔥(q)` and `w''(q') = cw''(q)c^{−1}`. -/
theorem W_gaugePair_of (q q' : PairOn (N := N) S (cube0 S n k)) (g : GLN)
    (hH : c.h q' = AdF1 (fun _ => g) (c.h q)) (hw : ∀ x, c.w'' q' x = g * c.w'' q x * g⁻¹) :
    c.W q' = (c.W q).gauge (fun _ => g) := by
  have hZ : c.Z q' = (c.Z q).gauge (fun _ => g) := by
    have e : aC S • AdF1 (fun _ => g) (c.h q) = AdF (fun _ => g) (aC S • c.h q) := by
      funext μ x
      simp only [AdF, AdF1, Pi.smul_apply]
      rw [Ad_smul]
    unfold Z
    rw [hH, e, ← moveC_gauge, oneC_gauge_const]
  unfold W
  rw [hZ, gauge_gauge, gauge_gauge]
  congr 1
  funext x
  rw [hw x]
  group

/-- **The transformation of the covariance (iii)** with its properties on `□₀`. -/
theorem cov_exists (hGc : IsClosed G.mats) (hComplex : G.carrier ≤ G.complexified)
    (hh : 1 ≤ hS (cubeT S Q n hn k)) (hL : 11 ≤ (cubeT S Q n hn k).L)
    (hnl : ∀ l, 4 * hS (cubeT S Q n hn k) + 4 ≤
      nn (hS (cubeT S Q n hn k)) (cubeT S Q n hn k).mT (cubeT S Q n hn k).k l)
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hr : 0 < Q.P.C_d * cubeEps S Q) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (q : PairOn (N := N) S (cube0 S n k)) (U U' : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (v : Site (SequenceAverages.N0 S) → GLN) (hv : ∀ x, v x ∈ G.complexified)
    (hId : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (ghat Q n hn k q U)) μ x = c.W q μ x)
    (hId' : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
      (((cubeDerived Q n hn k (gaugePair S v q) U').gauge (cubeU S n k (gaugePair S v q))).gauge
        (ghat Q n hn k (gaugePair S v q) U')) μ x = c.W (gaugePair S v q) μ x)
    (hBl : ∀ cb, B Q n hn k q cb ∈ G.lieC) (hBn : ‖B Q n hn k q‖ < Q.P.C_d * cubeEps S Q)
    (hBn' : ‖B Q n hn k (gaugePair S v q)‖ < Q.P.C_d * cubeEps S Q) :
    let ub := cubeBar Q n hn k q (gaugePair S v q) (v (baseSite S n k)) v
    (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)),
        ub (crd S 0 y.val.2) = v (crd S 0 y.val.2)) ∧
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k (gaugePair S v q) U' μ x = (cubeDerived Q n hn k q U).gauge ub μ x) ∧
      (∀ x ∈ fineSet S (cube0 S n k),
        c.w (gaugePair S v q) U' x = v (baseSite S n k) * c.w q U x * (ub x)⁻¹) ∧
      ∀ μ y, c.h (gaugePair S v q) μ y = Ad (v (baseSite S n k)) (c.h q μ y) := by
  intro ub
  classical
  set g := v (baseSite S n k) with hgdef
  have hg : g ∈ G.complexified := hv _
  have hBq' : B Q n hn k (gaugePair S v q) = fun d => Ad g (B Q n hn k q d) :=
    funext (B_gaugePair Q hn h10 k q v hcol hRM)
  have hH := c.h_Ad hGc hComplex hh hnl hRM hr q (gaugePair S v q) hg hBq' hBl hBn hBn'
  have hw := c.w''_Ad hGc hComplex hh hL hnl hRM hr q (gaugePair S v q) hg hBq' hBl hBn hBn'
  have hW := c.W_gaugePair_of q (gaugePair S v q) g hH hw
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the points of the determining set
    intro y
    by_cases hz : crd S 0 y.val.2 ∈ fineSet S (cube0 S n k)
    · have hzb : (cubeT S Q n hn k).ef (crd S 0 y.val.2) ∈ (cubeT S Q n hn k).Δy y.val := by
        have hm := determining_centre_mem (cubeT S Q n hn k) y
        rw [levelPoint_crd (cubeT S Q n hn k) y.property.1 y.property.2.1.2] at hm
        show levelPoint (cubeT S Q n hn k) 0 (crd (cubeT S Q n hn k) 0 y.val.2) ∈ _
        rw [levelPoint_crd (cubeT S Q n hn k) (Nat.zero_le _)
          (SFBounds.T_zero_of_mem (cubeT S Q n hn k) y.property.2.1.2)]
        exact hm
      simp only [ub, cubeBar, hz, if_true]
      have hb1 : blockConst (cubeT S Q n hn k) (cubeU S n k q) (crd S 0 y.val.2) = cubeU S n k q (crd S 0 y.val.2) :=
        blockConst_on_block (cubeT S Q n hn k) _ y _ hzb
      have hb2 : blockConst (cubeT S Q n hn k) (cubeU S n k (gaugePair S v q)) (crd S 0 y.val.2) =
          cubeU S n k (gaugePair S v q) (crd S 0 y.val.2) :=
        blockConst_on_block (cubeT S Q n hn k) _ y _ hzb
      rw [hb1, hb2, cubeU_gaugePair hn h10 k q v hz]
      group
    · simp only [ub, cubeBar, hz, if_false]
  · -- the bonds of `□₀`
    intro μ x hx
    have E := hId' μ x hx
    rw [hW] at E
    have E0 := hId μ x hx
    simp only [Config.gauge] at E E0 ⊢
    simp only [ub, cubeBar, hx.1, hx.2, if_true, ← ghat_mul_cubeU Q n hn k q U,
      ← ghat_mul_cubeU Q n hn k (gaugePair S v q) U', ← hgdef]
    rw [← E0] at E
    set D' := cubeDerived Q n hn k (gaugePair S v q) U' μ x
    have key : D' = (ghat Q n hn k (gaugePair S v q) U' x * cubeU S n k (gaugePair S v q) x)⁻¹ *
        (ghat Q n hn k (gaugePair S v q) U' x * (cubeU S n k (gaugePair S v q) x * D' *
          (cubeU S n k (gaugePair S v q) (x + unit _ μ))⁻¹) *
          (ghat Q n hn k (gaugePair S v q) U' (x + unit _ μ))⁻¹) *
        (ghat Q n hn k (gaugePair S v q) U' (x + unit _ μ) *
          cubeU S n k (gaugePair S v q) (x + unit _ μ)) := by group
    rw [key, E]
    group
  · -- `w(q^v) = c w(q) ū^{−1}` on `□₀`
    intro x hx
    simp only [w, ub, cubeBar, hx, if_true, hw x, ← ghat_mul_cubeU Q n hn k q U,
      ← ghat_mul_cubeU Q n hn k (gaugePair S v q) U', ← hgdef]
    group
  · -- `𝔥(q^v) = Ad_c𝔥(q)`
    intro μ y
    rw [hH]
    rfl

end CubeChart

end RetainedSmallField
end CoreLean

end
