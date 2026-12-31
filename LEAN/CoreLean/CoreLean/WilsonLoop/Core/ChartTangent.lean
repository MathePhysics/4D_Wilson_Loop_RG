module

public import CoreLean.ActionCoefficientI
public import CoreLean.WilsonLoop.Core.AveragedPlaquettes
public import CoreLean.WilsonLoop.Core.FluctuationField
public import CoreLean.WilsonLoop.Core.LandauLiftMinimiser
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser

/-!
# The derivative of the minimal configurations at the averages of a critical field

At the trivial pair, Core `thm:background-field` writes the minimal configuration of the data
`e^{iB}` as `e^{i a₀ ℋ(B)}`, up to a gauge transformation; upstream's `zoneHK` is `ℋ` on the data
with values in `𝔤^c`. By Core `lem:action-coefficient`(i) the derivative `ℋ'(0)B` is, up to a
gradient, the field which minimises `⟨∂X, ∂X⟩` under `a_p Q_p X = B`. So for a field `A` with
values in `𝔤` which is critical for this form under its average `Q_p A`,

`ℋ'(0)(a_p Q_p A) = A + Dλ`, `λ` with values in `𝔤^c`.

In the proof of Core `lem:cell-energy` this is used with `A = L̃ − Y`, `L̃` the affine field of a
cell, cut off (`Core/CutAffineField.lean`), and `Y` its fluctuation field
(`Core/FluctuationField.lean`): the unit field `a_p Q_p L̃ = a_p Q_p A` has the fine field `L̃ − Y`,
up to a gradient. The function `λ` is not bounded here: the terms do not see it.

## Main statements

* `CoreLean.WilsonLoop.exists_fderiv_zoneH_eq_add`: the derivatives at `0` of the chart in the
  Landau gauge (`zoneH`) and in the axial gauge (`zoneY`) differ by a gradient.
* `CoreLean.WilsonLoop.curvEnergy_valForm`: upstream's energy of a form with values in `𝔤` is the
  energy `curvatureEnergy` of `a A`.
* `CoreLean.WilsonLoop.DomainSeq.Lseq_valForm_formCast`: the linear constraint of the chart is
  `a_p Q_p`.
* `CoreLean.WilsonLoop.DomainSeq.exists_valForm_eq_fderiv_zoneY`: the derivative of the axial chart
  at data with values in `𝔤` is a critical field with this average.
* `CoreLean.WilsonLoop.DomainSeq.exists_fderiv_zoneHK_zoneField_eq`: the identity above.

## References

* Core `lem:cell-energy` ("The fine field"), `lem:action-coefficient`(i), `thm:background-field`,
  `def:operators`(i).
-/

@[expose] public section

open Set Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge RetainedSmallField
  RelativeAverage _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The linearisation at `1` of `C v = u e^{zH}`. -/
private theorem add_eq_smul_add_of_mul_eq_mul_exp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {C u v H : E → Mat} {C' u' v' H' : E →L[ℂ] Mat} {z : ℂ}
    (hC : HasFDerivAt C C' 0) (hu : HasFDerivAt u u' 0) (hv : HasFDerivAt v v' 0)
    (hH : HasFDerivAt H H' 0) (hC0 : C 0 = 1) (hu0 : u 0 = 1) (hv0 : v 0 = 1) (hH0 : H 0 = 0)
    (h : ∀ B, C B * v B = u B * NormedSpace.exp (z • H B)) (B : E) :
    v' B + C' B = z • H' B + u' B := by
  have hE : HasFDerivAt (fun B ↦ NormedSpace.exp (z • H B)) (z • H') 0 := by
    have h₁ : HasFDerivAt (NormedSpace.exp : Mat → Mat) (1 : Mat →L[ℂ] Mat) (z • H 0) := by
      rw [hH0, smul_zero]
      exact hasFDerivAt_exp_zero
    exact h₁.comp 0 (hH.const_smul z)
  have h₁ := hC.mul' hv
  have h₂ := hu.mul' hE
  have h₃ : C * v = u * fun B ↦ NormedSpace.exp (z • H B) := funext h
  rw [h₃] at h₁
  have h₄ := congrArg (fun L ↦ L B) (h₁.unique h₂)
  simpa [hC0, hu0, hv0, hH0] using h₄

section Chart

variable (S : SeqDom) (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The derivatives of the charts in the Landau and in the axial gauge differ by a gradient**
(Core `thm:background-field`, the proof of `lem:action-coefficient`(i)).  The two configurations are
related by the gauge transformation `u(B)` with `u(0) = 1` (`zoneU`); the function is the derivative
of `(i a₀)⁻¹ u` at `0`. -/
theorem exists_fderiv_zoneH_eq_add (c : ZoneChart S Q univ j hj)
    (B : LBond (zoneT S Q univ j hj) → Mat) :
    ∃ l : Site (SequenceAverages.N0 S) → Mat, ∀ μ x, fderiv ℂ (zoneH c) 0 B μ x =
      fderiv ℂ (zoneY S Q hj c) 0 B μ x + (l (x + unit _ μ) - l x) := by
  have hr := C_d_mul_cubeEps_pos Q
  have h0 : ‖(0 : LBond (zoneT S Q univ j hj) → Mat)‖ < Q.P.C_d * cubeEps S Q := by rwa [norm_zero]
  have hl : ∀ cb, (0 : LBond (zoneT S Q univ j hj) → Mat) cb ∈ G.lieC :=
    fun _ ↦ (G.lieCSubmodule hG).zero_mem
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, hu, -⟩ := hAll 0 h0 hl
  clear hAll
  set a := aC S
  have ha : a ≠ 0 := aC_ne S
  let u (x : Site (SequenceAverages.N0 S)) (B : LBond (zoneT S Q univ j hj) → Mat) : Mat :=
    (zoneU S Q hj c B x : Mat)
  have hu' (x) : HasFDerivAt (u x) (fderiv ℂ (u x) 0) 0 := (hu x).1.differentiableAt.hasFDerivAt
  refine ⟨fun x ↦ (Complex.I * a)⁻¹ • fderiv ℂ (u x) 0 B, fun μ x ↦ ?_⟩
  let p : Form1 N (SequenceAverages.N0 S) →L[ℂ] Mat :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦ Mat) x).comp
      (ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) μ)
  have hp0 : p (zoneH c 0) = 0 := by
    rw [zoneH_zero]
    rfl
  -- the three factors
  let C (B : LBond (zoneT S Q univ j hj) → Mat) : Mat := (zoneC S Q hj c B μ x : Mat)
  have hC : HasFDerivAt C (fderiv ℂ C 0) 0 :=
    (zoneC_analyticAt S Q hj c hr μ x).differentiableAt.hasFDerivAt
  have hC0 : C 0 = 1 := by
    simp only [C, zoneC_zero]
    rfl
  have hu0 (x) : u x 0 = 1 := by
    simp only [u, zoneU_zero]
    rfl
  have hH : HasFDerivAt (fun B ↦ p (zoneH c B)) (p.comp (fderiv ℂ (zoneH c) 0)) 0 :=
    p.hasFDerivAt.comp 0 (zoneH_analyticAt c h0 hl).differentiableAt.hasFDerivAt
  -- the relation of the two configurations
  have hd : fderiv ℂ (u (x + unit _ μ)) 0 B + fderiv ℂ C 0 B =
      (Complex.I * a) • fderiv ℂ (zoneH c) 0 B μ x + fderiv ℂ (u x) 0 B := by
    refine add_eq_smul_add_of_mul_eq_mul_exp hC (hu' x) (hu' (x + unit _ μ)) hH hC0 (hu0 _) (hu0 _)
      hp0 (fun B ↦ ?_) B
    have h₁ : zoneEc c B = expMul (aC (zoneT S Q univ j hj)) (zoneH c B) oneC :=
      RetainedSmallField.zoneE_eq_expMul S Q hj c B
    have h₂ : (zoneC S Q hj c B μ x : Matˣ) * zoneU S Q hj c B (x + unit _ μ) =
        zoneU S Q hj c B x * zoneEc c B μ x := by
      simp only [zoneC, Config.gauge]
      exact inv_mul_cancel_right _ _
    have h₃ := congrArg Units.val h₂
    rw [Units.val_mul, Units.val_mul, h₁] at h₃
    refine h₃.trans (congrArg _ ?_)
    simp only [expMul, oneC, mul_one, expU_val]
    rfl
  have hY : fderiv ℂ (zoneY S Q hj c) 0 B μ x = (Complex.I * a)⁻¹ • fderiv ℂ C 0 B := by
    have hL : HasFDerivAt (LogM (N := N)) (ContinuousLinearMap.id ℂ Mat) (C 0) := by
      rw [hC0]
      exact hasFDerivAt_LogM_one
    have h₁ := ((hL.comp 0 hC).const_smul (1 / Complex.I : ℂ)).const_smul a⁻¹
    have h₂ : HasFDerivAt (fun B ↦ p (zoneY S Q hj c B)) (p.comp (fderiv ℂ (zoneY S Q hj c) 0)) 0 :=
      p.hasFDerivAt.comp 0 (zoneY_hasFDerivAt S Q hj c hr)
    have h₃ := congrArg (fun L ↦ L B) (h₂.unique h₁)
    refine h₃.trans ?_
    simp [smul_smul, mul_comm]
  rw [hY, ← smul_sub, ← smul_add, eq_inv_smul_iff₀ (mul_ne_zero Complex.I_ne_zero ha),
    eq_sub_of_add_eq hd.symm]
  abel

/-- **`zoneField` is injective**: the bonds of the layer are those of the level. -/
theorem zoneField_injective {m : ℕ} (h : MultiscaleAverages.nn (hS S) S.mT S.k j = m) :
    Function.Injective (zoneField S Q hj (hG := hG) h) := fun B B' hB ↦ funext fun b ↦ by
  have h₁ := congrArg Subtype.val (congrFun hB (levelBondEquiv S Q hj h b))
  rw [zoneField_apply, zoneField_apply, Equiv.symm_apply_apply] at h₁
  exact LieSpace.val_injective h₁

end Chart

omit [NeZero N] in
/-- **Upstream's energy `⟨∂X, ∂X⟩` of a form with values in `𝔤`** is the energy of `a A`, summed
over the plaquettes (Core `eq:pairing`; cf. `pair2_D1_oneC_valForm_self`). -/
theorem curvEnergy_valForm {n : ℕ} [NeZero n] (a : ℝ) (A : Fin 4 × Site n → LieSpace hG) :
    curvEnergy (a : ℂ) (valForm hG A) = (curvatureEnergy (a • A) : ℂ) := by
  rw [← pair2_D1_oneC_valForm_self]
  unfold curvEnergy pair2 pair0
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp [sq]
  · simp

/-! ### The tangent at real data -/

namespace DomainSeq

variable {S : Scales} {e' : ℕ} {he' : e' ≤ S.mT} {R' : ℕ} [NeZero R'] {D : DomainSeq S e' he' R'}
  (Q : PairSetting hG D.toSeqDom) {p : ℕ} {hp : p ≤ S.k}

/-- **The linear constraint of the chart at a field with values in `𝔤`** is `a_p Q_p`. -/
theorem Lseq_valForm_formCast (A : Fin 4 × Site S.size → LieSpace hG)
    (cb : LBond (zoneT _ Q univ p hp)) :
    RemainderLink.Lseq (zoneT _ Q univ p hp) (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) oneC cb
        (valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)) =
      dataL hG _ (zoneField _ Q hp (D.cellNum_eq_nn hp).symm
        (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A)) cb := by
  let D₀ := torus S e' he' R' p hp
  have hF : D₀.toSeqDom.IsFull p := isFull_toSeqDom_torus _
  have h₁ := D₀.Qseq_oneC_valForm_formCast A (hp.trans (Nat.le_add_left _ _))
    (hF.scale_eq (zoneTorusBond Q cb))
  have h₂ : cb.ac = S.spacing p := (hF.ac_eq (zoneTorusBond Q cb)).trans (S.sp_eq_spacing p)
  rw [layerRows_zoneTorusBond] at h₁
  rw [RemainderLink.Lseq_apply, h₂, map_smul]
  refine (congrArg _ h₁).trans ?_
  exact Complex.coe_smul _ _

/-- **The derivative of the axial chart at data `B` with values in `𝔤` is the field of the least
energy** (Core `lem:action-coefficient`(i)): it has values in `𝔤`, its average `a_p Q_p W` is `B`,
and `⟨∂W, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`. -/
theorem exists_valForm_eq_fderiv_zoneY (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (haV : 0 < Q.P.aV0) (hp1 : 1 ≤ p)
    (c : ZoneChart _ Q univ p hp) (B : Fin 4 × Site (S.cellNum p) → LieSpace hG) :
    ∃ W : Fin 4 × Site S.size → LieSpace hG,
      fderiv ℂ (zoneY _ Q hp c) 0 (dataL hG _ (zoneField _ Q hp (D.cellNum_eq_nn hp).symm B)) =
        valForm hG (formCast (LieSpace hG) D.size_eq_N0 W) ∧
      S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) W = B ∧
      ∀ δ, S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) δ = 0 →
        curvaturePairing (LieSpace hG) W δ = 0 := by
  have hr := C_d_mul_cubeEps_pos Q
  set b := zoneField _ Q hp (D.cellNum_eq_nn hp).symm B with hb
  have hbr (cb) : (b cb : Mat) ∈ G.lie :=
    LieSpace.val_mem _
  set w := fderiv ℂ (zoneY _ Q hp c) 0 (dataL hG _ b) with hw
  have hwr := zoneY_real _ Q hp hGc c hr b hbr
  obtain ⟨W, hW⟩ := (formCast (LieSpace hG) D.size_eq_N0).surjective (projForm hG w)
  have hwW : w = valForm hG (formCast (LieSpace hG) D.size_eq_N0 W) := by
    rw [hW]
    exact (valForm_projForm_of_mem hwr).symm
  -- the constraint
  have hQW : S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) W =
      B := by
    refine zoneField_injective _ Q hp (D.cellNum_eq_nn hp).symm
      (funext fun cb ↦ Subtype.ext ?_)
    refine (Lseq_valForm_formCast Q W cb).symm.trans ?_
    exact (congrArg _ hwW.symm).trans (zoneY_constraint _ Q hp c hr hp1 b cb)
  refine ⟨W, hwW, hQW, (isMinOn_curvatureEnergy_iff _ W).1 fun A hA ↦ ?_⟩
  -- the minimality
  have hc (cb) : RemainderLink.Lseq (zoneT _ Q univ p hp) (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
      oneC cb (valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)) = (b cb : Mat) := by
    refine (Lseq_valForm_formCast Q A cb).trans ?_
    rw [show S.levelAverage (LieSpace hG) p _ A = _ from hA, hQW]
    rfl
  have he (A : Fin 4 × Site S.size → LieSpace hG) :
      curvEnergy (aC D.toSeqDom) (valForm hG (formCast (LieSpace hG) D.size_eq_N0 A)) =
        ((a0 D.toSeqDom ^ 2 * curvatureEnergy A : ℝ) : ℂ) := by
    have h := curvEnergy_valForm (a0 D.toSeqDom) (formCast (LieSpace hG) D.size_eq_N0 A)
    rwa [curvatureEnergy_smul, ← curvaturePairing_self, curvaturePairing_formCast,
      curvaturePairing_self] at h
  have hmin := (action_coefficient_i _ Q hp hGc hconn haV hr hp1 c b hbr).1.2
    ⟨_, valForm_mem_lie _, hc, he A⟩
  rw [zoneY_energy _ Q hp c hr b, ← hw, hwW] at hmin
  exact le_of_mul_le_mul_left (((Complex.ofReal_re _).symm.trans
    (congrArg Complex.re (he W)).symm).trans_le hmin) (pow_pos (a0_pos D.toSeqDom) 2)

/-- The transport of a gradient is a gradient. -/
private theorem exists_formCast_add_bondGradient {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n n' : ℕ} (h : n = n') (A : Fin 4 × Site n → E) (l : Site n → E) :
    ∃ l' : Site n' → E, ∀ μ x, formCast E h (A + bondGradient E l) (μ, x) =
      formCast E h A (μ, x) + (l' (x + unit _ μ) - l' x) := by
  subst h
  exact ⟨l, fun μ x ↦ rfl⟩

/-- **The derivative of the chart at the averages of a critical field is the field, up to a
gradient** (Core `lem:cell-energy`, "The fine field"; `lem:action-coefficient`(i)).  Let `A` be a
field with values in `𝔤` with `⟨∂A, ∂δ⟩ = 0` for every `δ` with `Q_p δ = 0`.  Then
`ℋ'(0)(a_p Q_p A) = A + Dλ` for a function `λ` with values in `𝔤^c`: both fields, `A` and the
derivative in the axial gauge, are critical with the same average, so they have the same curvature
and the same sums, and differ by a gradient (`exists_eq_add_bondGradient_of_bondCurvature_eq`). -/
theorem exists_fderiv_zoneHK_zoneField_eq (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (haV : 0 < Q.P.aV0) (hp1 : 1 ≤ p)
    (c : ZoneChart _ Q univ p hp) {A : Fin 4 × Site S.size → LieSpace hG}
    (hA : ∀ δ, S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) δ = 0 →
      curvaturePairing (LieSpace hG) A δ = 0) :
    ∃ l : Site (SequenceAverages.N0 D.toSeqDom) → G.lieCSubmodule hG, ∀ μ x,
      fderiv ℂ (zoneHK c) 0 (zoneField _ Q hp (D.cellNum_eq_nn hp).symm
        (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A)) μ x =
      LieSpace.toLieC hG (A (μ, x.cast D.size_eq_N0.symm)) + (l (x + unit _ μ) - l x) := by
  obtain ⟨W, hW, hQ, hcrit⟩ := exists_valForm_eq_fderiv_zoneY Q hGc hconn haV hp1 c
    (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A)
  have hQ' := smul_right_injective _ (S.spacing_pos p).ne' hQ
  have : FiniteDimensional ℝ (LieSpace hG) := inferInstance
  obtain ⟨l₁, hl₁⟩ := exists_eq_add_bondGradient_of_bondCurvature_eq (A := A) (A' := W)
    (bondCurvature_eq_of_forall_curvaturePairing_eq_zero _ hQ' hcrit hA) fun μ ↦ by
      have := S.sum_eq_zero_of_levelAverage_eq_zero (hp.trans (Nat.le_add_left _ _)) (A := W - A)
        (by rw [map_sub, sub_eq_zero]; exact hQ') μ
      simpa only [Pi.sub_apply, Finset.sum_sub_distrib, sub_eq_zero] using this
  obtain ⟨l₂, hl₂⟩ := exists_formCast_add_bondGradient D.size_eq_N0 A l₁
  obtain ⟨l₃, hl₃⟩ := exists_fderiv_zoneH_eq_add _ Q hp c
    (dataL hG _ (zoneField _ Q hp (D.cellNum_eq_nn hp).symm
      (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A)))
  refine ⟨fun x ↦ LieSpace.toLieC hG (l₂ x) + lieCProj hG (l₃ x), fun μ x ↦ ?_⟩
  have h₁ := congrFun (congrFun (zoneHK_fderiv_lift c (B := 0)
    (by rw [norm_zero]; exact C_d_mul_cubeEps_pos Q)
    (zoneField _ Q hp (D.cellNum_eq_nn hp).symm
      (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A))) μ) x
  have h₅ : fderiv ℂ (zoneY _ Q hp c) 0 (dataL hG _ (zoneField _ Q hp (D.cellNum_eq_nn hp).symm
      (S.spacing p • S.levelAverage (LieSpace hG) p (hp.trans (Nat.le_add_left _ _)) A))) μ x =
      LieSpace.val (formCast (LieSpace hG) D.size_eq_N0 A (μ, x) + (l₂ (x + unit _ μ) - l₂ x)) := by
    rw [← hl₂, ← hl₁, hW]
    rfl
  have h₂ := congrArg (lieCProj hG)
    (h₁.trans ((congrArg (fun z ↦ fderiv ℂ (zoneH c) z _ μ x) (map_zero _)).trans
      ((hl₃ μ x).trans (congrArg (· + _) h₅))))
  have h₃ (z : G.lieCSubmodule hG) : lieCProj hG (z : Mat) = z := Subtype.ext (lieCProj_coe hG z.2)
  have h₄ (z : LieSpace hG) : lieCProj hG (LieSpace.val z) = LieSpace.toLieC hG z :=
    h₃ (LieSpace.toLieC hG z)
  simp only [map_add, map_sub, h₄] at h₂
  refine (h₃ _).symm.trans (h₂.trans ?_)
  rw [formCast_apply, add_assoc, sub_add_sub_comm]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
