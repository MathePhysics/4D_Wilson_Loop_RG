module

public import CoreLean.NearTermCompare
public import CoreLean.NearTorusGauge
public import CoreLean.NearFunctionA
public import CoreLean.RelativeAverageReduce

@[expose] public section

/-! # The data map on the layer `j`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "they equal `B` on the bonds of
the layer `j` in `□₀`" — for the data of `U_j(e^{iB})`; the data `𝓑(B)` of `e^{ia₀𝓗(B)}` are those transformed by
`u(B)⁻¹`.

A bond `c` of the layer `j` of the minimal sequence of `□₀` is a bond of the layer `j` of the minimal sequence of `𝕋`
(`torusBond`: the lattices `T^{(j)}` agree, and `Ω_j = 𝕋`, `Ω_{j+1} = ∅` there), retained for the support `𝕋`
(`torus_retained`). On it the data of `e^{ia₀𝓗(B)}` for the two sequences agree; the configuration of the torus chart
transformed by `u(B)` has the data `e^{iB}` (`RetainedSupportMovedMinimiserAt`), and the data of a gauge transform are
the transform of the data (`layerData_gauge`); so for complex `B` near `0`
`u(B)(c₋)e^{i𝓑(B)(c)} = e^{iB(c)}u(B)(c₊)` (`calB_top`).
* `torusBond`, `torus_retained`, `calB_top`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k}

/-- **A bond of the layer `j` of `□₀` is a bond of the layer `j` of `𝕋`.** -/
def torusBond (c : LBond (zoneT S Q (cube0 S n k) j hj)) (hc : c.scale = j) : LBond (zoneT S Q univ j hj) := by
  refine ⟨c.val, ⟨c.property.1, c.property.2.1, Or.inl ?_, ?_, ?_⟩⟩
  · show c.val.2.1 ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc univ c.val.1 else ∅)
    rw [show c.val.1 = j from hc, ite_eq_left_of_eq_true _ _ (eq_true le_rfl), minimalDomain_univ]
    trivial
  · show c.val.2.1 ∉ (if c.val.1 + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc univ (c.val.1 + 1) else ∅)
    rw [show c.val.1 = j from hc, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact Set.notMem_empty _
  · show _ ∉ (if c.val.1 + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc univ (c.val.1 + 1) else ∅)
    rw [show c.val.1 = j from hc, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact Set.notMem_empty _

/-- **Every bond of the layers of `𝕋` is retained for the support `𝕋`**: its ends are fine points. -/
lemma torus_retained (c : LBond (zoneT S Q univ j hj)) :
    c ∈ retainedLayerBonds (zoneT S Q univ j hj)
      ((zoneT S Q univ j hj).ef '' ((zoneT S Q univ j hj).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))))) := by
  refine ⟨⟨bondMinus _ c, trivial, ef_bondMinus _ c⟩, ⟨bondPlus _ c, trivial, ?_⟩⟩
  rw [ef_bondPlus]
  dsimp only [SeqDom.bend]
  congr 1
  funext i
  simp [SequenceIndex.step, Pi.single_apply]
  rfl

/-- **`u(B)(c₋)e^{i𝓑(B)(c)} = e^{iB(c)}u(B)(c₊)`** on the retained bonds of the layer `j` of `□₀`. -/
lemma calB_top (c_u : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (hcol : SupportCollar (zoneT S Q (cube0 S n k) j hj)
      (SeqDom.ef (zoneT S Q (cube0 S n k) j hj) ⁻¹' cube0 S n k))
    (hRM : 2 * (zoneT S Q (cube0 S n k) j hj).L ≤
      (zoneT S Q (cube0 S n k) j hj).R * (zoneT S Q (cube0 S n k) j hj).L ^ (zoneT S Q (cube0 S n k) j hj).mM)
    (hdef : SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
      (cube0 S n k) (zoneOne S Q (cube0 S n k) j hj)
      (supportMove (zoneOne S Q (cube0 S n k) j hj) fun b => zoneH c_u (dataL hG _ B) b.val.1 b.val.2))
    (c : LBond (zoneT S Q (cube0 S n k) j hj)) (hc : c.scale = j)
    (hret : c ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j hj)
      ((zoneT S Q (cube0 S n k) j hj).ef '' ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k))) :
    ((zoneGauge c_u (dataL hG _ B) (bondMinus (zoneT S Q (cube0 S n k) j hj) c) : Matˣ) : Mat) *
        NormedSpace.exp (Complex.I • calB (k := k) c_u B c) =
      NormedSpace.exp (Complex.I • (B (torusBond c hc) : Mat)) *
        ((zoneGauge c_u (dataL hG _ B) (bondPlus (zoneT S Q (cube0 S n k) j hj) c) : Matˣ) : Mat) := by
  classical
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  -- the data of `e^{ia₀𝓗(B)}` on `c`, from the cube's sequence
  have h1 := calB_data (k := k) c_u B hcol hRM hdef c hret
  -- the data of the gauge-fixed configuration on the torus
  obtain ⟨-, -, hAll⟩ := c_u.move
  have hmv : layerData (zoneT S Q univ j hj)
      ((zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge
        (zoneGauge c_u (dataL hG _ B))) (torusBond c hc) =
      retainedBackgroundMovedData (zoneV0 S Q univ j hj) (dataL hG _ B) (torusBond c hc) :=
    (hAll (dataL hG _ B) hBd (fun cb => (B cb).2)).2.2.2.2.2.2.2.1 (torusBond c hc) (torus_retained _)
  have hgi : (((zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge
      (zoneGauge c_u (dataL hG _ B))).gauge fun z => (zoneGauge c_u (dataL hG _ B) z)⁻¹) =
      (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) :=
    RelativeAverage.gauge_gauge_inv _ _
  have hg : layerData (zoneT S Q univ j hj)
      (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) =
      gaugeLayerData (zoneT S Q univ j hj) (layerData (zoneT S Q univ j hj)
        ((zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))).gauge
          (zoneGauge c_u (dataL hG _ B)))) (fun z => (zoneGauge c_u (dataL hG _ B) z)⁻¹) :=
    (congrArg (layerData (zoneT S Q univ j hj)) hgi).symm.trans (layerData_gauge _ _ _)
  have hc' := congrFun hg (torusBond c hc)
  have e1 : layerData (zoneT S Q (cube0 S n k) j hj)
      (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj))) c =
      layerData (zoneT S Q univ j hj)
        (zoneE (S := S) c_u (dataL hG _ B) : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) (torusBond c hc) :=
    rfl
  -- the identity of units
  have key : expU (Complex.I • calB (k := k) c_u B c) =
      (zoneGauge c_u (dataL hG _ B) (bondMinus (zoneT S Q (cube0 S n k) j hj) c))⁻¹ *
        expU (Complex.I • (B (torusBond c hc) : Mat)) *
        zoneGauge c_u (dataL hG _ B) (bondPlus (zoneT S Q (cube0 S n k) j hj) c) := by
    have h2 := (h1.symm.trans e1).trans hc'
    unfold gaugeLayerData at h2
    rw [hmv] at h2
    unfold retainedBackgroundMovedData at h2
    rw [zoneV0_one, zoneV0_one] at h2
    simp only [Pi.one_apply, mul_one, inv_inv] at h2
    exact h2
  generalize zoneGauge c_u (dataL hG _ B) (bondMinus (zoneT S Q (cube0 S n k) j hj) c) = a at key ⊢
  generalize zoneGauge c_u (dataL hG _ B) (bondPlus (zoneT S Q (cube0 S n k) j hj) c) = b at key ⊢
  have h3 : a * expU (Complex.I • calB (k := k) c_u B c) = expU (Complex.I • (B (torusBond c hc) : Mat)) * b := by
    rw [key, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
  have h4 := congrArg (fun W : Matˣ => (W : Mat)) h3
  simp only [Units.val_mul, expU_val] at h4
  exact h4

omit [NeZero N] in
/-- The derivative of `t ↦ e^{ig(t)}` at a zero of `g`. -/
lemma hasDerivAt_exp_smul_I {g : ℂ → Mat} {g' : Mat} (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) :
    HasDerivAt (fun t => NormedSpace.exp (Complex.I • g t)) (Complex.I • g') 0 := by
  have hI : HasDerivAt (fun t => Complex.I • g t) (Complex.I • g') 0 := hg.const_smul Complex.I
  have hE : HasFDerivAt (NormedSpace.exp : Mat → Mat) (1 : Mat →L[ℂ] Mat) (Complex.I • g 0) := by
    rw [hg0, smul_zero]
    exact hasFDerivAt_exp_zero
  exact hE.comp_hasDerivAt (0 : ℂ) hI

omit [NeZero N] in
/-- The derivative of a product of two factors equal to `id` at `0`. -/
lemma hasDerivAt_mul_one {f g : ℂ → Mat} {f' g' : Mat} (hf : HasDerivAt f f' 0) (hg : HasDerivAt g g' 0)
    (hf0 : f 0 = 1) (hg0 : g 0 = 1) : HasDerivAt (fun t => f t * g t) (f' + g') 0 :=
  (hf.mul hg).congr_deriv (by rw [hf0, hg0, mul_one, one_mul])

omit [NeZero N] in
/-- Solving `u'₋ + i d = i b + u'₊` for `d`. -/
lemma solve_top {d b um up : Mat} (h : um + Complex.I • d = Complex.I • b + up) :
    d = b + ((-Complex.I) • up - (-Complex.I) • um) := by
  have hd : Complex.I • d = Complex.I • b + (up - um) := by
    rw [← sub_eq_zero]; rw [← sub_eq_zero] at h
    have e : Complex.I • d - (Complex.I • b + (up - um)) = um + Complex.I • d - (Complex.I • b + up) := by abel
    rw [e]; exact h
  have hd' := congrArg (fun X : Mat => (-Complex.I) • X) hd
  simp only [smul_add, smul_sub, smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg],
    one_smul] at hd'
  rw [hd']

/-- The derivative of `t ↦ u(tB₁)(x)` at `0`. -/
lemma hasDerivAt_gauge_line (c_u : ZoneChart S Q univ j hj) (x : Site (SequenceAverages.N0 S))
    (B₁ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (hAn : AnalyticAt ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0) :
    HasDerivAt (fun t : ℂ => ((zoneGauge c_u (dataL hG _ (t • B₁)) x : Matˣ) : Mat))
      (fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0 B₁) 0 := by
  have hl : HasDerivAt (fun t : ℂ => t • B₁) B₁ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const B₁
  have hF : HasFDerivAt (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat))
      (fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0) ((0 : ℂ) • B₁) := by
    rw [zero_smul]; exact hAn.differentiableAt.hasFDerivAt
  exact hF.comp_hasDerivAt (0 : ℂ) hl

open Classical in
/-- **The derivative of `𝓑` at `0` on the layer `j`**: `𝓑'(0)B₁(c) = B₁(c) + λ(c₊) − λ(c₋)`, `λ(x) = −iu'(0)B₁(x)`. -/
theorem calB_top_deriv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hj : j ≤ S.k)
    (c_u : ZoneChart S Q univ j hj) (c : LBond (zoneT S Q (cube0 S n k) j hj)) (hc : c.scale = j)
    (hret : c ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j hj)
      ((zoneT S Q (cube0 S n k) j hj).ef '' ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)))
    (B₁ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    fderiv ℂ (calB (k := k) c_u) 0 B₁ c = (B₁ (torusBond c hc) : Mat) +
      ((-Complex.I) • fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B')
          (bondPlus (zoneT S Q (cube0 S n k) j hj) c) : Matˣ) : Mat)) 0 B₁ -
        (-Complex.I) • fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B')
          (bondMinus (zoneT S Q (cube0 S n k) j hj) c) : Matˣ) : Mat)) 0 B₁) := by
  classical
  obtain ⟨ρ, M, hρ, hM0, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ρu, Cu, hρu, hCu, hTGD⟩ := torus_gauge_deriv G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨hρC, hBf⟩ := hCB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
  obtain ⟨-, hAnu, -⟩ := hTGD S Q hSL hSame hϱ hM hβd hj1 hj c_u
  have hZc := cube0_isCubeUnion_lower S hn k hj1 (by omega)
  obtain ⟨hcolZ, hRMZ, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj hZc
  -- `u(0) = id`
  have hu0 : ∀ x, ((zoneGauge c_u (dataL hG _ ((0 : ℂ) • B₁)) x : Matˣ) : Mat) = 1 := fun x => by
    have h := congrFun c_u.move.2.1 x
    rw [zero_smul, map_zero]
    exact congrArg Units.val h
  -- the line `t ↦ tB₁` stays in the polydisc near `0`
  have hev : ∀ᶠ t : ℂ in nhds 0, ‖t • B₁‖ < min ρ (Q.P.C_d * cubeEps S Q) := by
    have hc0 : ContinuousAt (fun t : ℂ => t • B₁) 0 := (continuous_id.smul continuous_const).continuousAt
    have : (0 : ℂ) • B₁ ∈ ball (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
        (min ρ (Q.P.C_d * cubeEps S Q)) := by
      rw [zero_smul]; exact mem_ball_self (lt_min hρ (hρ.trans hρC))
    filter_upwards [hc0.preimage_mem_nhds (isOpen_ball.mem_nhds this)] with t ht
    exact mem_ball_zero_iff.1 ht
  have hEq : (fun t : ℂ => ((zoneGauge c_u (dataL hG _ (t • B₁)) (bondMinus (zoneT S Q (cube0 S n k) j hj) c) :
      Matˣ) : Mat) * NormedSpace.exp (Complex.I • calB (k := k) c_u (t • B₁) c)) =ᶠ[nhds 0]
      fun t => NormedSpace.exp (Complex.I • ((t • B₁) (torusBond c hc) : Mat)) *
        ((zoneGauge c_u (dataL hG _ (t • B₁)) (bondPlus (zoneT S Q (cube0 S n k) j hj) c) : Matˣ) : Mat) := by
    filter_upwards [hev] with t ht
    exact calB_top c_u (t • B₁) (ht.trans_le (min_le_right _ _)) hcolZ hRMZ
      (hBf _ (ht.trans_le (min_le_left _ _))).2.2.2 c hc hret
  -- the derivative of `t ↦ 𝓑(tB₁)(c)`
  have hcal : HasDerivAt (fun t : ℂ => calB (k := k) c_u (t • B₁) c) (fderiv ℂ (calB (k := k) c_u) 0 B₁ c) 0 := by
    have hl : HasDerivAt (fun t : ℂ => t • B₁) B₁ 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const B₁
    have hF : HasFDerivAt (calB (k := k) c_u) (fderiv ℂ (calB (k := k) c_u) 0) ((0 : ℂ) • B₁) := by
      rw [zero_smul]; exact (hBf 0 (by rw [norm_zero]; exact hρ)).1.differentiableAt.hasFDerivAt
    have hp : HasFDerivAt (fun F : LBond (zoneT S Q (cube0 S n k) j hj) → Mat => F c)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q (cube0 S n k) j hj) => Mat) c)
        (calB (k := k) c_u ((0 : ℂ) • B₁)) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q (cube0 S n k) j hj) => Mat) c).hasFDerivAt
    exact hp.comp_hasDerivAt (0 : ℂ) (hF.comp_hasDerivAt (0 : ℂ) hl)
  have hcal0 : calB (k := k) c_u ((0 : ℂ) • B₁) c = 0 := by rw [zero_smul, calB_zero]; rfl
  have hL := hasDerivAt_mul_one (hasDerivAt_gauge_line c_u (bondMinus (zoneT S Q (cube0 S n k) j hj) c) B₁
    (hAnu _ 0 (by rw [norm_zero]; exact hρu))) (hasDerivAt_exp_smul_I hcal hcal0) (hu0 _)
    (by show NormedSpace.exp (Complex.I • calB (k := k) c_u ((0 : ℂ) • B₁) c) = 1
        rw [hcal0, smul_zero, NormedSpace.exp_zero])
  -- the derivative of `t ↦ e^{itB₁(c)}u(tB₁)(c₊)`
  have hb : HasDerivAt (fun t : ℂ => ((t • B₁) (torusBond c hc) : Mat)) (B₁ (torusBond c hc) : Mat) 0 := by
    have e : (fun t : ℂ => ((t • B₁) (torusBond c hc) : Mat)) = fun t => t • (B₁ (torusBond c hc) : Mat) := by
      funext t; rfl
    rw [e]
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const (B₁ (torusBond c hc) : Mat)
  have hb0 : (((0 : ℂ) • B₁) (torusBond c hc) : Mat) = 0 := by rw [zero_smul]; rfl
  have hR := hasDerivAt_mul_one (hasDerivAt_exp_smul_I hb hb0)
    (hasDerivAt_gauge_line c_u (bondPlus (zoneT S Q (cube0 S n k) j hj) c) B₁
      (hAnu _ 0 (by rw [norm_zero]; exact hρu)))
    (by show NormedSpace.exp (Complex.I • (((0 : ℂ) • B₁) (torusBond c hc) : Mat)) = 1
        rw [hb0, smul_zero, NormedSpace.exp_zero]) (hu0 _)
  exact solve_top (hL.unique (hR.congr_of_eventuallyEq hEq))

end RetainedSmallField
end CoreLean

end
