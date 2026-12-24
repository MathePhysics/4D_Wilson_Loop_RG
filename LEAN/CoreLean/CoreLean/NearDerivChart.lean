module

public import CoreLean.NearDerivDecay
public import CoreLean.NearDerivComp
public import CoreLean.RAF14

@[expose] public section

/-! # `prop:near-derivatives`: the field of the chart on the `𝔤^c`-valued data

Proof of `prop:near-derivatives`, "The field of the data": "`D𝓗(B)[δB] ∈ 𝒦`, since `RD^*𝓗 = 0` on the polydisc. Since
`𝓗(0) = 0`, we have `𝓗(B) = ∫₀¹D𝓗(tB)[B] dt`. With the direction `B` itself this gives `‖𝓗(B)‖_X ⩽ C_H‖B‖_∞`, and
`𝓗(B) ∈ 𝒦`."

The data and the fields are taken with values in `𝔤^c` (the spaces `𝒟 = (𝔤^c)^{bonds}` and `𝒦 = (𝔤^c)^{bonds}`, the
condition `RD^*𝐀 = 0` not being needed, `NearDerivField`). On the polydisc the field of the chart has its values in `𝔤^c`
(`RetainedSupportMovedMinimiserAt`), so that it is the field `𝓗_𝔤 = P ∘ 𝓗 ∘ ι` (`zoneHK`), `ι` the inclusion of the data
(`dataL`) and `P` a continuous linear projection of the matrices onto `𝔤^c` (`lieCProj`), which is the identity on `𝔤^c`;
`P` serves only to make `𝓗_𝔤` a map between the two spaces of `𝔤^c`-valued functions, and does not enter the bounds. The
derivative of `𝓗_𝔤` is that of `𝓗` (`zoneHK_fderiv_lift`), bounded by `eq:near-field-derivative`
(`zoneHK_deriv_bound`), and in place of the integral the mean-value inequality on the segment `[0, B]` is applied to each
of the linear expressions of `‖·‖_X` (`zoneHK_xNorm_le`).
* `lieCProj`, `lieCProj_coe`, `dataL`, `norm_dataL`, `formProjL`, `zoneHK`, `zoneHK_lift`, `zoneHK_analyticAt`,
  `zoneHK_zero`, `zoneHK_fderiv_lift`, `supportDist_dataL`, `zoneHK_deriv_bound`, `zoneHK_xNorm_le`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A continuous linear projection of the matrices onto `𝔤^c`.** -/
def lieCProj (hG : G.LieInput) : Mat →L[ℂ] G.lieCSubmodule hG :=
  LinearMap.toContinuousLinearMap (Submodule.projectionOnto (G.lieCSubmodule hG)
    (Classical.choose (Submodule.exists_isCompl (G.lieCSubmodule hG)))
    (Classical.choose_spec (Submodule.exists_isCompl (G.lieCSubmodule hG))))

omit [NeZero N] in
theorem lieCProj_coe (hG : G.LieInput) {A : Mat} (hA : A ∈ G.lieC) : ((lieCProj hG A : G.lieCSubmodule hG) : Mat) = A := by
  have h := Submodule.projectionOnto_apply_left (Classical.choose_spec (Submodule.exists_isCompl
    (G.lieCSubmodule hG))) (⟨A, hA⟩ : G.lieCSubmodule hG)
  exact congrArg Subtype.val h

/-- **The inclusion `ι` of the `𝔤^c`-valued data.** -/
def dataL (hG : G.LieInput) (T : SeqDom) : (LBond T → G.lieCSubmodule hG) →L[ℂ] (LBond T → Mat) :=
  ContinuousLinearMap.pi fun cb => (G.lieCSubmodule hG).subtypeL.comp
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond T => G.lieCSubmodule hG) cb)

omit [NeZero N] in
theorem dataL_apply (hG : G.LieInput) (T : SeqDom) (B : LBond T → G.lieCSubmodule hG) (cb : LBond T) :
    dataL hG T B cb = (B cb : Mat) := rfl

omit [NeZero N] in
theorem norm_dataL (hG : G.LieInput) (T : SeqDom) (B : LBond T → G.lieCSubmodule hG) : ‖dataL hG T B‖ = ‖B‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun cb => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun cb => ?_)
  · rw [dataL_apply]; exact norm_le_pi_norm B cb
  · have h := norm_le_pi_norm (dataL hG T B) cb
    rw [dataL_apply] at h
    exact h

variable (S : SeqDom)

/-- **`P` on the forms.** -/
def formProjL (hG : G.LieInput) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :=
  ContinuousLinearMap.pi fun μ => ContinuousLinearMap.pi fun x => (lieCProj hG).comp (evL S μ x)

variable {S}

/-- **`𝓗_𝔤 = P ∘ 𝓗 ∘ ι`**, the field of the chart on the `𝔤^c`-valued data. -/
def zoneHK {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q Z j hj) (B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) :
    Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG :=
  formProjL S hG (zoneH c (dataL hG _ B))

section
variable {hG : G.LieInput} {Q : PairSetting hG S} {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} {hj : j ≤ S.k}
  (c : ZoneChart S Q Z j hj)

theorem zoneH_mem {B : LBond (zoneT S Q Z j hj) → Mat} (hB : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, B cb ∈ G.lieC) : ∀ μ x, zoneH c B μ x ∈ G.lieC := by
  obtain ⟨-, -, hAll⟩ := c.move
  exact (hAll B hB hBl).2.1

theorem zoneH_analyticAt {B : LBond (zoneT S Q Z j hj) → Mat} (hB : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (hBl : ∀ cb, B cb ∈ G.lieC) : AnalyticAt ℂ (zoneH c) B := by
  obtain ⟨-, -, hAll⟩ := c.move
  exact (hAll B hB hBl).1

/-- **`𝓗_𝔤 = 𝓗 ∘ ι` on the polydisc.** -/
theorem zoneHK_lift {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG} (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) :
    liftFormL hG (zoneHK c B) = zoneH c (dataL hG _ B) := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  have hm := zoneH_mem c hBd (fun cb => (B cb).2)
  funext μ x
  exact lieCProj_coe hG (hm μ x)

theorem zoneHK_analyticAt {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) : AnalyticAt ℂ (zoneHK c) B := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  have h1 : AnalyticAt ℂ (fun B' => zoneH c (dataL hG _ B')) B :=
    AnalyticAt.comp (g := zoneH c) (f := dataL hG _) (zoneH_analyticAt c hBd (fun cb => (B cb).2))
      ((dataL hG _).analyticAt B)
  exact AnalyticAt.comp (g := formProjL S hG) (f := fun B' => zoneH c (dataL hG _ B'))
    ((formProjL S hG).analyticAt _) h1

theorem zoneHK_zero : zoneHK c 0 = 0 := by
  have h0 : zoneH c (0 : LBond (zoneT S Q Z j hj) → Mat) = 0 := c.move.1
  unfold zoneHK
  rw [map_zero, h0]
  exact (formProjL S hG).map_zero

/-- **The derivative of `𝓗_𝔤` is that of `𝓗`.** -/
theorem zoneHK_fderiv_lift {B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (u : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) :
    liftFormL hG (fderiv ℂ (zoneHK c) B u) = fderiv ℂ (zoneH c) (dataL hG _ B) (dataL hG _ u) := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  have hev : (fun B' => liftFormL hG (zoneHK c B')) =ᶠ[𝓝 B] fun B' => zoneH c (dataL hG _ B') := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hB)] with B' hB'
    exact zoneHK_lift c (mem_ball_zero_iff.1 hB')
  have h1 : fderiv ℂ (fun B' => liftFormL hG (zoneHK c B')) B = (liftFormL hG).comp (fderiv ℂ (zoneHK c) B) :=
    ((liftFormL hG).hasFDerivAt.comp B (zoneHK_analyticAt c hB).differentiableAt.hasFDerivAt).fderiv
  have h2 : fderiv ℂ (fun B' => zoneH c (dataL hG _ B')) B =
      (fderiv ℂ (zoneH c) (dataL hG _ B)).comp (dataL hG _) :=
    ((zoneH_analyticAt c hBd (fun cb => (B cb).2)).differentiableAt.hasFDerivAt.comp B
      (dataL hG _).hasFDerivAt).fderiv
  have e1 : liftFormL hG (fderiv ℂ (zoneHK c) B u) = fderiv ℂ (fun B' => liftFormL hG (zoneHK c B')) B u := by
    rw [h1]; rfl
  rw [e1, hev.fderiv_eq]
  exact congrArg (fun L => L u) h2

end

omit [NeZero N] in
theorem supportDist_dataL (hG : G.LieInput) (T : SeqDom) (X : Set (Tor (ellT T.L T.mT))) (j : ℕ)
    (u : LBond T → G.lieCSubmodule hG) : supportDist T X j (dataL hG T u) = supportDist T X j u := by
  unfold supportDist
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq, dataL_apply, ne_eq, ZeroMemClass.coe_eq_zero]

section
variable {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
  (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
  (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {n j : ℕ} (hnk : n ≤ S.k)
  (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))}
  (hfar : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) (c : ZoneChart S Q Z j (hjn.trans hnk))

include hP₀ hSL hSame hM hβd hj1 hfar in
/-- **`eq:near-field-derivative` for `𝓗_𝔤`.** -/
theorem zoneHK_deriv_bound {B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (u : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) :
    xNorm hG X j Q.βd (fderiv ℂ (zoneHK c) B u) ≤
      zoneCH S Q * Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j u) * ‖u‖ := by
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hB
  unfold xNorm
  rw [zoneHK_fderiv_lift c hB u]
  have h := zone_field_deriv_decay S R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c (dataL hG _ B)
    (fun cb => (B cb).2) hBd (dataL hG _ u) (fun cb => (u cb).2)
  have e := supportDist_dataL hG (zoneT S Q Z j (hjn.trans hnk)) X j u
  rw [e, norm_dataL] at h
  exact h

include hP₀ hSL hSame hM hβd hj1 hfar in
/-- **`‖𝓗_𝔤(B)‖_X ⩽ C_H‖B‖_∞`** on the polydisc. -/
theorem zoneHK_xNorm_le {B : LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG}
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) : xNorm hG X j Q.βd (zoneHK c B) ≤ zoneCH S Q * ‖B‖ := by
  have hq := xNorm_isSupOf (S := S) hG X j Q.βd
  refine hq.2 _ _ (mul_nonneg (zoneCH_nonneg S Q) (norm_nonneg _)) fun k => ?_
  set Lk := (xNormL S X j Q.βd k).comp (liftFormL hG) with hLk
  have hline : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → ‖(t : ℂ) • B‖ < Q.P.C_d * cubeEps S Q := fun t ht => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖B‖ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖B‖ := one_mul _
      _ < Q.P.C_d * cubeEps S Q := hB
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => Lk (zoneHK c ((t : ℂ) • B)))
      (Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B)) (Icc 0 1) t := fun t ht => by
    have hin : HasDerivAt (fun s : ℝ => (s : ℂ) • B) B t := by
      have h0 := (hasDerivAt_id t).ofReal_comp.smul_const B
      rw [Complex.ofReal_one, one_smul] at h0
      exact h0
    have hout := (Lk.hasFDerivAt.comp ((t : ℂ) • B)
      (zoneHK_analyticAt c (hline t ht)).differentiableAt.hasFDerivAt).restrictScalars ℝ
    exact (hout.comp_hasDerivAt t hin).hasDerivWithinAt
  have hbd : ∀ t ∈ Ico (0 : ℝ) 1, ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B)‖ ≤ zoneCH S Q * ‖B‖ := fun t ht => by
    have h1 := hq.1 (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B) k
    have h2 := zoneHK_deriv_bound R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c (hline t (Ico_subset_Icc_self ht)) B
    have h3 : Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j B) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have := supportDist_nonneg (zoneT S Q Z j (hjn.trans hnk)) X j B
        have := Q.P.δ_pos
        nlinarith)
    have hC := zoneCH_nonneg S Q
    calc ‖Lk (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B)‖ ≤ xNorm hG X j Q.βd (fderiv ℂ (zoneHK c) ((t : ℂ) • B) B) := h1
      _ ≤ _ := h2
      _ ≤ zoneCH S Q * 1 * ‖B‖ := by gcongr
      _ = zoneCH S Q * ‖B‖ := by ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hd hbd 1 (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, sub_zero, mul_one] at hmv
  rw [zoneHK_zero c, map_zero, sub_zero] at hmv
  exact hmv

end

end RetainedSmallField
end CoreLean

end
