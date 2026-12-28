module

public import CoreLean.NearActionBound
public import CoreLean.NestedBoxes1
public import CoreLean.NestedBoxes2

@[expose] public section

/-! # `lem:nested-boxes`(i): the bound of `𝓡(B)` at the lower layers

BALABAN_CORE.tex (`959793639893`), proof of `lem:nested-boxes`(i): "By the covariance of the averages … and by its part
(vi) at the trivial field, `M^i(W)(c) = w_B(c₋)M^i(e^{ia₀𝓗(B)})(c)w_B(c₊)^{−1}` … With `s ≔ (C_{gm} + C'_3)C_𝓗σ(B) ⩽ 1/16`
the three factors are within `s`, `s`, and `2s` of `id`, so that `‖M^i(W)(c) − id‖ ⩽ (1 + 2s)³ − 1 ⩽ 8s ⩽ 1/2`, and
`𝓡(B)(c)` is defined, holomorphic, and of a norm of at most `16s`."

* `zoneW_layer`: `M^i(W) = M^i(e^{ia₀𝓗(B)})^{u(B)}` at every bond of the layers of `Z` (`layerData_gauge`);
* `topBlock`, `topBlock_mem`: a fine site of the top domain `Ω_j` of `Z'` lies in the block `Δ(p)` of the point
  `p = (j, cen_j x)` of the determining set (`ef_mem_Δ_cen`, `mem_iff_cen`);
* `prod3_sub_one_le`, `conj_exp_bound`: `‖u e^{iX} v^{−1} − id‖ ⩽ 8s` if `u` and `v` are within `s ⩽ 1/16` of `id` and
  `‖X‖ ⩽ s` (the exponential within `2s`, `norm_exp_sub_one_le_two`, and `v^{−1}` within `2s`, `norm_inv_le_two`);
* `nestR_le_of`: hence `‖𝓡(B)(c)‖ ⩽ 16s` at such a bond (`norm_LogM_le`, `principalLog_eq_LogM`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet Logarithm Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`M^i(W) = M^i(e^{ia₀𝓗(B)})^{u(B)}`** at the bonds of the layers of `Z`. -/
lemma zoneW_layer (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj : j ≤ S.k)
    (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) (cb : LBond (zoneT S Q Z j hj)) :
    layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
      gaugeLayerData (zoneT S Q Z j hj)
        (layerData (zoneT S Q Z j hj) (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))))
        (zoneGauge c' B : Site (SequenceAverages.N0 S) → Matˣ) cb := by
  have e : (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) =
      Config.gauge (n := SequenceAverages.N0 (zoneT S Q Z j hj))
        (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj)))
        (zoneGauge c' B : Site (SequenceAverages.N0 S) → Matˣ) := rfl
  rw [e]
  exact congrFun (layerData_gauge (zoneT S Q Z j hj) _ _) cb

/-- The point `(j, cen_j x)` of the determining set of a sequence whose domain `Ω_{j+1}` is empty, for a fine site of
`Ω_j`. -/
def topBlock (T : SeqDom) {j : ℕ} (hj : j ≤ T.k) (hT : T.Ω (j + 1) = ∅) (x : Site (SequenceAverages.N0 T))
    (hx : T.ef x ∈ T.Ω j) : BPt T :=
  ⟨(j, T.ef (cen T.L j x)), hj, ⟨⟨(T.mem_iff_cen hj x).1 hx, T.ef_cen_mem_TL j x⟩, by rw [hT]; exact fun h => h⟩⟩

/-- **A fine site of `Ω_j` lies in the block of `topBlock`.** -/
lemma topBlock_mem (T : SeqDom) {j : ℕ} (hj : j ≤ T.k) (hT : T.Ω (j + 1) = ∅) (x : Site (SequenceAverages.N0 T))
    (hx : T.ef x ∈ T.Ω j) : T.ef x ∈ T.Δy (topBlock T hj hT x hx).val := by
  show T.ef x ∈ Δ T.L T.k T.mT j (T.ef (cen T.L j x)) ∩ T.TL (j - j)
  rw [Nat.sub_self]
  exact ⟨T.ef_mem_Δ_cen j x, T.ef_mem_TL0 x⟩

omit [NeZero N] in
/-- `‖(1 + a)(1 + b)(1 + c) − 1‖ ⩽ (1 + ‖a‖)(1 + ‖b‖)(1 + ‖c‖) − 1`. -/
lemma prod3_sub_one_le (a b c : Mat) :
    ‖(1 + a) * (1 + b) * (1 + c) - 1‖ ≤ (1 + ‖a‖) * (1 + ‖b‖) * (1 + ‖c‖) - 1 := by
  have e : (1 + a) * (1 + b) * (1 + c) - 1 = a + b + c + a * b + a * c + b * c + a * b * c := by noncomm_ring
  rw [e]
  have h1 := norm_mul_le a b
  have h2 := norm_mul_le a c
  have h3 := norm_mul_le b c
  have h4 : ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have t1 := norm_add_le (a + b + c + a * b + a * c + b * c) (a * b * c)
  have t2 := norm_add_le (a + b + c + a * b + a * c) (b * c)
  have t3 := norm_add_le (a + b + c + a * b) (a * c)
  have t4 := norm_add_le (a + b + c) (a * b)
  have t5 := norm_add_le (a + b) c
  have t6 := norm_add_le a b
  nlinarith only [t1, t2, t3, t4, t5, t6, h1, h2, h3, h4]

/-- **`‖u e^{iX} v^{−1} − id‖ ⩽ 8s`** for `u`, `v` within `s ⩽ 1/16` of `id` and `‖X‖ ⩽ s`. -/
lemma conj_exp_bound {u v : Matˣ} {X : Mat} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16) (hu : ‖(u : Mat) - 1‖ ≤ s)
    (hv : ‖(v : Mat) - 1‖ ≤ s) (hX : ‖X‖ ≤ s) :
    ‖((u * expU (Complex.I • X) * v⁻¹ : Matˣ) : Mat) - 1‖ ≤ 8 * s := by
  have hIX : ‖Complex.I • X‖ ≤ s := by rw [norm_smul, Complex.norm_I, one_mul]; exact hX
  have hb : ‖NormedSpace.exp (Complex.I • X) - 1‖ ≤ 2 * s :=
    (norm_exp_sub_one_le_two (hIX.trans (by linarith))).trans (by linarith)
  have hv2 : ‖(v : Mat) - 1‖ ≤ 1 / 2 := hv.trans (by linarith)
  have hvi := norm_inv_le_two hv2
  have hc : ‖((v⁻¹ : Matˣ) : Mat) - 1‖ ≤ 2 * s := by
    have e : ((v⁻¹ : Matˣ) : Mat) - 1 = -(((v⁻¹ : Matˣ) : Mat) * ((v : Mat) - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [e, norm_neg]
    have n1 := norm_nonneg ((v : Mat) - 1)
    have n2 : ‖((v⁻¹ : Matˣ) : Mat)‖ * ‖(v : Mat) - 1‖ ≤ 2 * s :=
      mul_le_mul hvi hv n1 (by norm_num)
    exact (norm_mul_le _ _).trans n2
  have e : ((u * expU (Complex.I • X) * v⁻¹ : Matˣ) : Mat) =
      (1 + ((u : Mat) - 1)) * (1 + (NormedSpace.exp (Complex.I • X) - 1)) * (1 + (((v⁻¹ : Matˣ) : Mat) - 1)) := by
    simp only [Units.val_mul, add_sub_cancel]
    rfl
  rw [e]
  refine (prod3_sub_one_le _ _ _).trans ?_
  have ha0 := norm_nonneg ((u : Mat) - 1)
  have hb0 := norm_nonneg (NormedSpace.exp (Complex.I • X) - 1)
  have hc0 := norm_nonneg (((v⁻¹ : Matˣ) : Mat) - 1)
  have k1 : (1 + ‖(u : Mat) - 1‖) * (1 + ‖NormedSpace.exp (Complex.I • X) - 1‖) ≤ (1 + s) * (1 + 2 * s) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have k2 : (1 + ‖(u : Mat) - 1‖) * (1 + ‖NormedSpace.exp (Complex.I • X) - 1‖) *
      (1 + ‖((v⁻¹ : Matˣ) : Mat) - 1‖) ≤ (1 + s) * (1 + 2 * s) * (1 + 2 * s) :=
    mul_le_mul k1 (by linarith) (by linarith) (by positivity)
  have k3 : (1 + s) * (1 + 2 * s) * (1 + 2 * s) - 1 ≤ 8 * s := by
    have q1 : 0 ≤ s * s := mul_nonneg hs0 hs0
    have q2 : s * s ≤ s * (1 / 16) := mul_le_mul_of_nonneg_left hs hs0
    have q3 : s * s * s ≤ s * s * (1 / 16) := mul_le_mul_of_nonneg_left hs q1
    nlinarith only [q1, q2, q3, hs0]
  linarith only [k2, k3]

/-- **`‖𝓡(B)(c)‖ ⩽ 16s`** at a retained bond of `Z` at which the data of `e^{ia₀𝓗(B)}` is `e^{iX}` with `‖X‖ ⩽ s` and
`u(B)` is within `s ⩽ 1/16` of `id` at the two ends. -/
theorem nestR_le_of (Q : PairSetting hG S) {Z Z' : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj : j ≤ S.k)
    (c' : ZoneChart S Q Z' j hj) (B : LBond (zoneT S Q Z' j hj) → Mat) (cb : LBond (zoneT S Q Z j hj))
    {X : Mat} {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 1 / 16)
    (hE : layerData (zoneT S Q Z j hj) (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb =
      expU (Complex.I • X)) (hX : ‖X‖ ≤ s)
    (hu₁ : ‖((zoneGauge c' B (bondMinus (zoneT S Q Z j hj) cb) : Matˣ) : Mat) - 1‖ ≤ s)
    (hu₂ : ‖((zoneGauge c' B (bondPlus (zoneT S Q Z j hj) cb) : Matˣ) : Mat) - 1‖ ≤ s) :
    ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb :
        Matˣ) : Mat) - 1‖ ≤ 8 * s ∧ ‖nestR c' Z B cb‖ ≤ 16 * s := by
  classical
  have hM : ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
      Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ ≤ 8 * s := by
    rw [zoneW_layer Q hj c' B cb]
    show ‖((zoneGauge c' B (bondMinus (zoneT S Q Z j hj) cb) *
      layerData (zoneT S Q Z j hj) (zoneE (S := S) c' B : Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb *
      (zoneGauge c' B (bondPlus (zoneT S Q Z j hj) cb))⁻¹ : Matˣ) : Mat) - 1‖ ≤ 8 * s
    rw [hE]
    exact conj_exp_bound hs0 hs hu₁ hu₂ hX
  refine ⟨hM, ?_⟩
  unfold nestR
  split_ifs
  · have hM1 : ‖((layerData (zoneT S Q Z j hj) (zoneW (S := S) c' B :
        Config N (SequenceAverages.N0 (zoneT S Q Z j hj))) cb : Matˣ) : Mat) - 1‖ < 1 := by linarith
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, principalLog_eq_LogM hM1]
    exact (RegularAverages.norm_LogM_le (hM.trans (by linarith))).trans (by linarith)
  · rw [norm_zero]; positivity

end RetainedSmallField
end CoreLean

end
