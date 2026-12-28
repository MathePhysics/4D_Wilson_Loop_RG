module

public import CoreLean.CubeRealIdentity
public import CoreLean.CubeTreeCov

@[expose] public section

/-! # `prop:cube-gauge`, CG7b: `X` and `B''` of the transformed representative

Proof of `prop:cube-gauge`, "The covariance (iii)": "so that `𝐔'^{u'} = 𝐔^{u'k} = (𝐔^u)^c` and `X' = Ad_cX` [...]. By the
covariance of the averages under the constant transformation `c` [...], `B''' = Ad_cB''`." On a bond of `□₀`, the
transform of `q^k` by its gauge of contours is `c𝐔^u(b)c^{−1}` (`cubeU_gaugePair`), so `X(q^k) = Ad_cX(q)` (`LogM_conj`:
`X_gaugePair`); the configuration `e^{ia₀Ad_cX}` is the transform of `e^{ia₀X}` by the constant `c` (`expU_conj`), the
trivial configuration is invariant, and the deviation of a transformed pair is `devGauge` of the deviation
(`supportDeviation_gauge`), which for a constant transformation is `Ad_c` (`B_gaugePair`).
* `cubeW_gaugePair`, `X_gaugePair`, `supportMove_Ad`, `supportGauge_one`, `B_gaugePair`. -/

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

/-- **`𝐔(q^k)^{u_{q^k}}(b) = c𝐔(q)^{u_q}(b)c^{−1}`** on the bonds of `□₀`, `c = k(x_□)`. -/
theorem cubeW_gaugePair {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) (u : Site (SequenceAverages.N0 S) → GLN)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    (pairConfig S (gaugePair S u q)).gauge (cubeU S n k (gaugePair S u q)) μ x =
      u (baseSite S n k) * (pairConfig S q).gauge (cubeU S n k q) μ x * (u (baseSite S n k))⁻¹ := by
  have hb : pairConfig S (gaugePair S u q) μ x = (pairConfig S q).gauge u μ x :=
    support_config_value_on S (fineSet S (cube0 S n k)) ((pairConfig S q).gauge u) μ x hx
  simp only [Config.gauge]
  rw [hb, cubeU_gaugePair hn h10 k q u hx.1, cubeU_gaugePair hn h10 k q u hx.2]
  simp only [Config.gauge]
  group

/-- **`X(q^k) = Ad_cX(q)`.** -/
theorem X_gaugePair (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) (u : Site (SequenceAverages.N0 S) → GLN)
    (b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) :
    CubeChart.X Q n hn k (gaugePair S u q) b = Ad (u (baseSite S n k)) (CubeChart.X Q n hn k q b) := by
  unfold CubeChart.X
  have e := cubeW_gaugePair hn h10 k q u (μ := b.val.1) (x := b.val.2) b.2
  have e' : (((pairConfig S (gaugePair S u q)).gauge (cubeU S n k (gaugePair S u q)) b.val.1 b.val.2 : GLN) : Mat) =
      Ad (u (baseSite S n k)) (((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat) := by
    rw [e]; simp only [Units.val_mul, Ad]
  rw [e', CoreLean.LogM_Ad, Ad_smul]

/-- `e^{ia₀Ad_cX}·1` is the transform of `e^{ia₀X}·1` by the constant `c`. -/
theorem supportMove_Ad (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (c : GLN)
    (A : supportBondSet T W → Mat) :
    supportMove (restrictSupport T W (fun _ _ => (1 : GLN))) (fun b => Ad c (A b)) =
      supportGauge (supportMove (restrictSupport T W (fun _ _ => (1 : GLN))) A) (fun _ => c) := by
  funext b
  unfold supportGauge
  change expU ((Complex.I * aC T) • Ad c (A b)) * 1 =
    c * supportedConfigValue T W (supportMove (restrictSupport T W (fun _ _ => (1 : GLN))) A) b.val.1 b.val.2 * c⁻¹
  have hval : supportedConfigValue T W (supportMove (restrictSupport T W (fun _ _ => (1 : GLN))) A) b.val.1 b.val.2 =
      supportMove (restrictSupport T W (fun _ _ => (1 : GLN))) A b := by
    unfold supportedConfigValue
    split_ifs with h
    · rfl
    · exact absurd b.2 h
  rw [hval]
  change expU ((Complex.I * aC T) • Ad c (A b)) * 1 = c * (expU ((Complex.I * aC T) • A b) * 1) * c⁻¹
  rw [mul_one, mul_one, expU_conj, Ad_smul]

/-- The trivial configuration is invariant under a constant transformation. -/
theorem supportGauge_one (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T))) (c : GLN) :
    supportGauge (restrictSupport T W (fun _ _ => (1 : GLN))) (fun _ => c) =
      restrictSupport T W (fun _ _ => (1 : GLN)) := by
  rw [supportGauge_restrict]
  congr 1
  funext μ x
  simp only [Config.gauge, mul_one, mul_inv_cancel]

/-- **`B''(q^k) = Ad_cB''(q)`**, `c = k(x_□)`. -/
theorem B_gaugePair (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
    (k : Fin 4 → Fin (stepQ S n)) (q : PairOn (N := N) S (cube0 S n k)) (u : Site (SequenceAverages.N0 S) → GLN)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (cb : LBond (cubeT S Q n hn k)) :
    CubeChart.B Q n hn k (gaugePair S u q) cb = Ad (u (baseSite S n k)) (CubeChart.B Q n hn k q cb) := by
  unfold CubeChart.B
  have hX : CubeChart.X Q n hn k (gaugePair S u q) = fun b => Ad (u (baseSite S n k)) (CubeChart.X Q n hn k q b) :=
    funext (X_gaugePair Q hn h10 k q u)
  have h1 : supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k (gaugePair S u q)) =
      supportGauge (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q)) (fun _ => u (baseSite S n k)) := by
    rw [hX]
    exact supportMove_Ad (cubeT S Q n hn k) _ (u (baseSite S n k)) (CubeChart.X Q n hn k q)
  have h0 : cubeOne S Q n hn k = supportGauge (cubeOne S Q n hn k) (fun _ => u (baseSite S n k)) :=
    (supportGauge_one (cubeT S Q n hn k) _ (u (baseSite S n k))).symm
  have hdev := supportDeviation_gauge (hG := hG) (Q := cubeDQ S Q n hn k) (P := Q.P) (hm := Q.m₁_le)
    (Y := cube0 S n k) hcol hRM (cubeOne S Q n hn k) (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q))
    (fun _ => u (baseSite S n k))
  rw [h1]
  have e := congrFun hdev cb
  rw [← h0] at e
  exact e

end RetainedSmallField
end CoreLean

end
