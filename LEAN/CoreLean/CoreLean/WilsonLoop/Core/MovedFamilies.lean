module

public import CoreLean.WilsonLoop.Core.ProductDefectPsi
public import CoreLean.WilsonLoop.Core.RegularFamilies
public import CoreLean.WilsonLoop.Core.SpaceStability
public import CoreLean.WilsonLoop.Core.StraightLiftBounds
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
import CoreLean.DT4c
import CoreLean.FieldBoundsCongr
import CoreLean.NearDataPoint
import CoreLean.WilsonLoop.Core.CovariantLinearMaps
import CoreLean.WilsonLoop.Core.TrivialPairMembership
import CoreLean.WilsonLoop.Lattice.CurrentAnalytic

/-!
# Moved pairs of regular families

## Main definitions

* `RealFieldNumbersOn`: a form with values in `𝔤` on a domain and its first two numbers, the
  hypothesis on the forms of Supplement `lem:moved-image`.
* `BaseForms.curvatureMove` is the product field and the curvature forms of Supplement
  `eq:moved-forms`. The latter differ from the forms of Core `prop:space-stability` by a
  divergence which cancels in the second entry.
* `IsLocalShift.torusLiftT` specialises the pull-back to the transpose of the torus lift.

## Main statements

* `fieldBounds_productDefect` applies Supplement `lem:product-field` on a set of bonds.
* `IsRegularFamily.moved_pair` proves the identity and the `2ρ` bound on run B.
* `movedFamilyRadius_bounds` gives the smallness of the radius of Supplement
  `lem:moved-families`; the lemma itself is `moved_families` (in `MovedFamiliesTheorem`).

## Implementation notes

The fields are extended to the torus as in `IsLocalShift.IsRegularFamily`. All assumptions on
the move are local to `X'⁺`. The shared scale `j` has index `j + 1` on the fine lattice.

## References

Supplement `lem:product-field`, `def:regular-families`, `lem:moved-families`, `eq:moved-forms`.
Core `eq:current-expansion`, `eq:moved-pair`, `prop:space-stability`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-- On a bond of `X`, the value of a form in the units `a₀` is at most its number
`a_j‖Z‖_∞` on `X`. -/
theorem a0_mul_norm_le_of_sup1On_le {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
    {Z : Form1 N (SequenceAverages.N0 S)} {e : ℝ} (h : sp S.L S.k j * sup1On S X Z ≤ e)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) μ) :
    a0 S * ‖Z μ x‖ ≤ e :=
  (mul_le_mul (a0_le_sp j) (norm_le_sup1On S Z hx) (norm_nonneg _)
    (Lattices.sp_pos S.Lpos j).le).trans h

/-- **A real form with its first two numbers**: `Z` has its values in `𝔤` on the bonds of `X`, and
the numbers `a_j‖Z‖_∞` and `a_j²‖∇_UZ‖_∞` on `X` are at most `ρ`. These are the conditions on the
forms `A_ϑ` and `A^m_ϑ` at the real parameters in Supplement `lem:moved-image`, without the Hölder
number of `FieldBounds`. -/
structure RealFieldNumbersOn (G : GaugeGroup N) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT)))
    (j : ℕ) (U : Config N (SequenceAverages.N0 S)) (ρ : ℝ)
    (Z : Form1 N (SequenceAverages.N0 S)) : Prop where
  mem : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Z μ x ∈ G.lie
  sup : sp S.L S.k j * sup1On S X Z ≤ ρ
  grad : sp S.L S.k j ^ 2 * supGradOn S X U Z ≤ ρ

namespace RealFieldNumbersOn

variable {S : SeqDom} {X X' : Set (Tor (ellT S.L S.mT))} {j : ℕ}
  {U : Config N (SequenceAverages.N0 S)} {ρ ρ' : ℝ} {Z : Form1 N (SequenceAverages.N0 S)}

/-- The bound of the two numbers is not negative. -/
theorem nonneg (h : RealFieldNumbersOn G S X j U ρ Z) : 0 ≤ ρ :=
  (mul_nonneg (Lattices.sp_pos S.Lpos j).le (supOn_nonneg fun _ ↦ norm_nonneg _)).trans h.sup

/-- The conditions hold on a smaller set with a larger bound. -/
theorem mono [NeZero N] (h : RealFieldNumbersOn G S X j U ρ Z) (hX : X' ⊆ X) (hρ : ρ ≤ ρ') :
    RealFieldNumbersOn G S X' j U ρ' Z where
  mem μ x hx := h.mem μ x ⟨hX hx.1, hX hx.2⟩
  sup := ((mul_le_mul_of_nonneg_left (sup1On_restrict S hX fun _ _ _ ↦ rfl)
    (Lattices.sp_pos S.Lpos j).le).trans h.sup).trans hρ
  grad := ((mul_le_mul_of_nonneg_left (supGradOn_restrict S hX (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl)
    (sq_nonneg _)).trans h.grad).trans hρ

end RealFieldNumbersOn

section Move

variable {S : SeqDom} (hG : G.LieInput) (F : BaseForms N S)
  (U : Config N (SequenceAverages.N0 S)) (B : Form1 N (SequenceAverages.N0 S))

/-- The forms of Supplement `eq:moved-forms`. In the last component we collect the two
currents and the divergence at the fixed real base `U`. -/
def BaseForms.curvatureMove : BaseForms N S :=
  let V := F.cfg U
  let W := expMul (aC S) B V
  let K := curv (aC S) hG W - curv (aC S) hG V
  { A := RetainedSmallField.movedForm S B F.A
    K := F.K + K
    ψ := F.ψ
    p := F.p + (current (aC S) hG W - current (aC S) hG V) - Ds2 (aC S) U K }

/-- The divergence at the real base cancels in `eq:moved-forms`. -/
theorem BaseForms.second_curvatureMove :
    (F.curvatureMove hG U B).second U = F.second U +
      (current (aC S) hG (expMul (aC S) B (F.cfg U)) - current (aC S) hG (F.cfg U)) := by
  have he (K K' : Form2 N (SequenceAverages.N0 S)) :
      Ds2 (aC S) U (K + K') = Ds2 (aC S) U K + Ds2 (aC S) U K' :=
    map_add (Ds2LinearMap (aC S) U) K K'
  funext μ x
  simp only [second, curvatureMove, he, Pi.add_apply, Pi.sub_apply]
  abel

/-- The second entry in the form of Core `eq:current-expansion` with `ψ' = 0`. -/
theorem BaseForms.second_curvatureMove_eq_add_remainder :
    (F.curvatureMove hG U B).second U = F.second U +
      Ds2 (aC S) (F.cfg U) (D1 (aC S) (F.cfg U) B) + currentRemainder (aC S) hG (F.cfg U) B := by
  rw [second_curvatureMove, current_expMul]
  abel

/-- The correction to the last component of the move in Core `prop:space-stability` is
`−D*_U Θ`, with `Θ` the nonlinear curvature increment of Supplement `lem:moved-families`. -/
theorem BaseForms.curvatureMove_p_eq :
    (F.curvatureMove hG U B).p = (F.move hG (F.cfg U) U B 0).p -
      Ds2 (aC S) U (curv (aC S) hG (expMul (aC S) B (F.cfg U)) -
        curv (aC S) hG (F.cfg U) - D1 (aC S) (F.cfg U) B) := by
  have he (K K' : Form2 N (SequenceAverages.N0 S)) :
      Ds2 (aC S) U (K - K') = Ds2 (aC S) U K - Ds2 (aC S) U K' :=
    map_sub (Ds2LinearMap (aC S) U) K K'
  funext μ x
  simp only [curvatureMove, move, pMoved, he, Fcur, D0_zero, Pi.zero_apply, Pi.add_apply,
    Pi.sub_apply]
  abel

variable {U B} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ} {β ρ σ : ℝ}

/-- The pair of `eq:moved-forms` equals the restriction of Core `eq:moved-pair`.
Restrict after moving, so the current is computed with the original neighbouring bonds. -/
theorem BaseForms.pairOn_curvatureMove
    (hB : sp S.L S.k j * sup1On S X B ≤ 1 / 8)
    (hF : sp S.L S.k j * sup1On S X F.A ≤ 1 / 8) :
    (F.curvatureMove hG U B).pairOn X U = restrictPair S X (expMul (aC S) B (F.cfg U))
      (movedSecond S hG (F.cfg U) (F.second U) B 0) := by
  have ha := a0_pos S
  have small {Z : Form1 N (SequenceAverages.N0 S)}
      (hz : sp S.L S.k j * sup1On S X Z ≤ 1 / 8) (b : XBonds S X) :
      a0 S * ‖Z b.1.1 b.1.2‖ < 1 / 4 :=
    (a0_mul_norm_le_of_sup1On_le hz b.2).trans_lt (by norm_num)
  refine Prod.ext ?_ ?_
  · funext b
    change expU ((Complex.I * aC S) • psiField (a0 S) (B b.1.1) (F.A b.1.1) b.1.2) *
      U b.1.1 b.1.2 = _
    rw [expU_psiField ha (small hB b) (small hF b), mul_assoc]
    rfl
  · funext b
    change (F.curvatureMove hG U B).second U b.1.1 b.1.2 = movedSecond S _ _ _ _ _ _ _
    rw [second_curvatureMove, movedSecond_zero]
    rfl

/-- The three bounds for the defect in Supplement `lem:moved-families`, from
`lem:product-field` on the bonds and gradient cells of `X`. -/
theorem fieldBounds_productDefect {Z : Form1 N (SequenceAverages.N0 S)}
    (hj₀ : 1 ≤ j) (hj : j ≤ S.k) (hβ : β ∈ Icc (0 : ℝ) 1)
    (hU : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, IsU (U μ x))
    (hρ : ρ ∈ Icc (0 : ℝ) (1 / 8)) (hσ : σ ∈ Icc (0 : ℝ) (1 / 8))
    (hB : sp S.L S.k j * sup1On S X B ≤ ρ)
    (hdB : sp S.L S.k j ^ 2 * supGradOn S X U B ≤ ρ)
    (hZ : sp S.L S.k j * sup1On S X Z ≤ σ)
    (hdZ : sp S.L S.k j ^ 2 * supGradOn S X U Z ≤ σ) :
    FieldBounds S X j U β (208 * (ρ * σ)) (RetainedSmallField.movedForm S B Z - B - Z) := by
  classical
  have ha := a0_pos S
  have hc := Lattices.sp_pos (k := S.k) S.Lpos j
  have hac : a0 S ≤ sp S.L S.k j := a0_le_sp j
  have hr := (div_le_one hc).2 hac
  have hr₀ := div_nonneg ha.le hc.le
  have hp := mul_nonneg hρ.1 hσ.1
  have hM : 0 ≤ 208 * (ρ * σ) := by positivity
  let D := {p : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) //
    PlaqIn (fineSet S X) p.1 p.2.1 p.2.2}
  let src : D → XBonds S X := fun p ↦ ⟨(p.1.2.1, p.1.2.2), p.2.1, p.2.2.2.1⟩
  let tgt : D → XBonds S X := fun p ↦
    ⟨(p.1.2.1, p.1.2.2 + unit _ p.1.1), p.2.2.1, p.2.2.2.2⟩
  let W := fun p : D ↦ U p.1.1 p.1.2.2
  have hw (p : D) : IsU (W p) := hU _ _ ⟨p.2.1, p.2.2.1⟩
  have sup {A : Form1 N (SequenceAverages.N0 S)} {r : ℝ}
      (h : sp S.L S.k j * sup1On S X A ≤ r) (b : XBonds S X) :
      sp S.L S.k j * ‖restrictForm S X A b‖ ≤ r :=
    (mul_le_mul_of_nonneg_left (norm_le_sup1On S A b.2) hc.le).trans h
  have grad {A : Form1 N (SequenceAverages.N0 S)} {r : ℝ}
      (h : sp S.L S.k j ^ 2 * supGradOn S X U A ≤ r) (p : D) :
      sp S.L S.k j ^ 2 * ‖LinearIsometry.bondDiff (fun q ↦ (hw q).adLinearIsometry)
        (a0 S : ℂ) src tgt (restrictForm S X A) p‖ ≤ r := by
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact le_supOn (P := fun q : Fin 4 × Fin 4 × _ ↦ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q ↦ ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖) (a := p.1) p.2
  have hc₂ := pow_pos hc 2
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_div_iff₀' hc]
    refine (supOn_le_iff (div_nonneg hM hc.le)).2 fun q hq ↦ ?_
    rw [le_div_iff₀' hc]
    exact (scale_mul_norm_psiField_sub_sub_le ha hac hρ.2 hσ.2 (sup hB) (sup hZ)
      ⟨q, hq⟩).trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp)
  · rw [← le_div_iff₀' hc₂]
    refine (supOn_le_iff (div_nonneg hM hc₂.le)).2 fun q hq ↦ ?_
    rw [le_div_iff₀' hc₂]
    exact (scale_sq_mul_norm_bondDiff_psiField_sub_sub_le hw ha hac hρ.2 hσ.2
      (sup hB) (sup hZ) (grad hdB) (grad hdZ) ⟨q, hq⟩).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hr]) hp)
  · rw [← le_div_iff₀' hc₂]
    refine (holderNormOn_le_iff (div_nonneg hM hc₂.le)).2 fun q x y γ hbox hne hd hγ ↦ ?_
    have hd1 : 1 ≤ (Blocks.d1 x y : ℝ) := by exact_mod_cast Transports.d1_pos hne
    have hN := fourD1_lt S hj hd
    have hd2 : 2 * (Blocks.d1 x y + 2) < SequenceAverages.N0 S := by
      have hbig : 2 * 3 ^ 2 ≤ SequenceAverages.N0 S := by
        rw [SequenceAverages.N0_eq]
        have := S.one_le_mT
        exact Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left S.three_le_L 2).trans
          (Nat.pow_le_pow_right S.Lpos (by omega)))
      omega
    obtain ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩ := pair_bonds_of_box S hbox hd2
    let p : D := ⟨(q.1, q.2, x), hx.1, hx'.1, hx.2, hx'.2⟩
    let p' : D := ⟨(q.1, q.2, y), hy.1, hy'.1, hy.2, hy'.2⟩
    have hu : IsU (U.hol γ) := by
      let V : Config N (SequenceAverages.N0 S) :=
        fun μ x ↦ if x ∈ bondsOf (fineSet S X) μ then U μ x else 1
      rw [hol_of_pairBox S _ (by simp [squareOffsets]) hγ hN hbox
        (V' := V) (fun μ z hz ↦ (ite_eq_left hz).symm)]
      refine hol_isU ?_ γ
      intro μ z
      dsimp [V]
      split
      · exact hU _ _ ‹_›
      · exact IsU.one
    have hb := scale_sq_mul_norm_bondDiff_psiField_sub_sub_sub_le hw ha hac hρ.2 hσ.2
      (sup hB) (sup hZ) (grad hdB) (grad hdZ) hβ.1 (le_mul_of_one_le_right ha.le hd1)
      hu.adLinearIsometry p p'
    have e : a0 S * Blocks.d1 x y / sp S.L S.k j =
        (Blocks.d1 x y : ℝ) / (S.L : ℝ) ^ j := by
      rw [WalkFamilies.sp_eq_a0]
      field_simp
    rw [e] at hb
    have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
    have hd₀ : 0 < (Blocks.d1 x y : ℝ) / (S.L : ℝ) ^ j :=
      div_pos (by linarith) (by positivity)
    rw [le_div_iff₀' hc₂, mul_left_comm, Real.rpow_neg hd₀.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hd₀ _), mul_comm _ (208 * (ρ * σ))]
    refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hd₀.le _))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one hr₀ hr (sub_nonneg.2 hβ.2))) hp

/-- Holomorphy in the single moving form of Supplement `lem:moved-families`.
Only the product logarithm requires a smallness condition, at each bond used. -/
theorem BaseForms.analyticAt_curvatureMove [NeZero N]
    (hB : sp S.L S.k j * sup1On S X B ≤ 1 / 32)
    (hF : sp S.L S.k j * sup1On S X F.A ≤ 1 / 32) :
    AnalyticAt ℂ (fun H ↦ restrictForm S X (F.curvatureMove hG U H).A) B ∧
      AnalyticAt ℂ (fun H ↦ (F.curvatureMove hG U H).K) B ∧
      AnalyticAt ℂ (fun H ↦ (F.curvatureMove hG U H).ψ) B ∧
      AnalyticAt ℂ (fun H ↦ (F.curvatureMove hG U H).p) B := by
  have ev (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦ H μ x) B :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (analyticAt_id (𝕜 := ℂ) (z := B)) μ) x
  have hw := expMul_family_analyticAt (aC S) (fun _ ↦ F.cfg U) (fun H ↦ H)
    (fun _ _ ↦ analyticAt_const) ev
  have hk := (analyticAt_curv (aC S) hG hw).sub
    (analyticAt_const (v := curv (aC S) hG (F.cfg U)))
  have hp := (analyticAt_current (aC S) hG hw).sub
    (analyticAt_const (v := current (aC S) hG (F.cfg U)))
  refine ⟨?_, analyticAt_const.add hk, analyticAt_const,
    (analyticAt_const.add hp).sub
      (((Ds2LinearMap (aC S) U).toContinuousLinearMap.analyticAt _).comp hk)⟩
  apply analyticAt_pi_iff.mpr
  intro b
  have small {Z : Form1 N (SequenceAverages.N0 S)}
      (hz : sp S.L S.k j * sup1On S X Z ≤ 1 / 32) :
      ‖aC S • Z b.1.1 b.1.2‖ ≤ 1 / 32 := by
    rw [norm_aC_smul]
    exact a0_mul_norm_le_of_sup1On_le hz b.2
  exact (analyticAt_psi_comp ((ev b.1.1 b.1.2).fun_const_smul (c := aC S))
    (analyticAt_const (v := aC S • F.A b.1.1 b.1.2))
    (by linarith only [small hB, small hF])).fun_const_smul

end Move
end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} (s : A.IsLocalShift)

/-- The transpose `𝓛(U)ᵀ` in Supplement `eq:pull-back`, transported to the indices of run A. -/
def torusLiftT (U : Config N (SequenceAverages.N0 s.fine)) :
    Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A) :=
  (Form1.castₗ (nn_succ_succ (hS A) A.mT A.k 0)).toLinearMap ∘ₗ
    straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) U (Nat.succ_pos A.k) ⊤

/-- The transposed torus lift at a bond, on the lattice of the index `1` of run B. -/
theorem torusLiftT_apply_cast (U : Config N (SequenceAverages.N0 s.fine))
    (p : Form1 N (SequenceAverages.N0 s.fine)) (μ : Fin 4)
    (y : Site (nn (hS A) A.mT (A.k + 1) 1)) :
    s.torusLiftT U p μ (y.cast (nn_succ_succ (hS A) A.mT A.k 0)) =
      straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) U (Nat.succ_pos A.k) ⊤ p μ y :=
  Form1.cast_apply_cast (nn_succ_succ (hS A) A.mT A.k 0)
    (straightLiftT (h := hS A) (m := A.mT) (k := A.k + 1) (j := 0) U (Nat.succ_pos A.k) ⊤ p) μ y

variable [NeZero N] {s} {QA : PairSetting hG A} {QB : PairSetting hG s.fine}
  {Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A)}
  {j n : ℕ} {X X' : Set (Tor (ellT A.L A.mT))} {α₀ α₁ α₀' α₁' αr ρ : ℝ}
  {U : Config N (SequenceAverages.N0 s.fine)} {F : ℂ → BaseForms N s.fine}
  {B : Form1 N (SequenceAverages.N0 s.fine)}

/-- Property (ii) of Supplement `def:regular-families` at one parameter, as required in
the single-form assertion of `lem:moved-families`. -/
structure IsRegularPoint (s : A.IsLocalShift) (QA : PairSetting hG A) (QB : PairSetting hG s.fine)
    (Lt : Form1 N (SequenceAverages.N0 s.fine) →ₗ[ℂ] Form1 N (SequenceAverages.N0 A))
    (j : ℕ) (X : Set (Tor (ellT A.L A.mT))) (α₀ α₁ : ℝ)
    (U : Config N (SequenceAverages.N0 s.fine)) (P : BaseForms N s.fine) : Prop where
  form_mem : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, P.A μ x ∈ G.lieC
  rep : PairSpaceRep QB (j + 1) X α₀ α₁ α₀ (P.pairOn X U)
    (restrictSupport s.fine (fineSet s.fine X) U) (restrictForm s.fine X P.A)
  form_sup : sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X) P.A ≤ α₁
  form_grad : sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X) U P.A ≤ α₁
  forms : DivergenceFormsOn s.fine hG QB.βd (plusDomain A X) U (j + 1) (α₀ / 2)
    (P.second U) P.K P.ψ P.p
  pullBack_rep : PairSpaceRep QA j X α₀ α₁ α₀ ((s.pullForms U Lt P).pairOn X (s.twoRunAverage U))
    (restrictSupport A (fineSet A X) (s.twoRunAverage U)) (restrictForm A X (s.pullForms U Lt P).A)
  pullBack_forms : DivergenceFormsOn A hG QA.βd X (s.twoRunAverage U) j α₀
    ((s.pullForms U Lt P).second (s.twoRunAverage U)) (s.pullForms U Lt P).K
    (s.pullForms U Lt P).ψ (s.pullForms U Lt P).p

/-- Every point of a regular family has property (ii) of `def:regular-families`. -/
theorem IsRegularFamily.point (h : s.IsRegularFamily QA QB Lt j X α₀ α₁ αr U F)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) : s.IsRegularPoint QA QB Lt j X α₀ α₁ U (F z) :=
  ⟨h.form_mem z hz, h.rep z hz, h.form_sup z hz, h.form_grad z hz, h.forms z hz,
    h.pullBack_rep z hz, h.pullBack_forms z hz⟩

/-- Scale change in Supplement `lem:moved-families`: the two numbers of the original
field on `X'⁺` cost one and two powers of the ratio of the shared spacings. -/
theorem IsRegularPoint.restrict_bounds {P : BaseForms N s.fine}
    (h : s.IsRegularPoint QA QB Lt n X α₀ α₁ U P) (hX : X' ⊆ X) (j : ℕ) :
    sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') P.A ≤
      sp A.L A.k j / sp A.L A.k n * α₁ ∧
    sp s.fine.L s.fine.k (j + 1) ^ 2 * supGradOn s.fine (plusDomain A X') U P.A ≤
      (sp A.L A.k j / sp A.L A.k n) ^ 2 * α₁ := by
  have hp : plusDomain A X' ⊆ plusDomain A X := cthickening_subset_of_subset _ hX
  have hj := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have hn := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (n + 1)
  have e (k : ℕ) : sp s.fine.L s.fine.k (k + 1) = sp A.L A.k k := sp_shift A k
  rw [← e j, ← e n]
  constructor
  · simpa only [pow_one, sup1On] using scaled_le 1 hj hn (supOn_nonneg fun _ ↦ norm_nonneg _)
      (sup1On_restrict s.fine hp (A := P.A) (A' := P.A) fun _ _ _ ↦ rfl)
      (by rw [pow_one]; exact h.form_sup : sp s.fine.L s.fine.k (n + 1) ^ 1 *
        sup1On s.fine (plusDomain A X) P.A ≤ α₁)
  · exact scaled_le 2 hj hn (supOn_nonneg fun _ ↦ norm_nonneg _)
      (supGradOn_restrict s.fine hp (fun _ _ _ ↦ rfl) fun _ _ _ ↦ rfl) h.form_grad

/-- The base on `X'⁺`, with the sharper factor `λ²` of Supplement `lem:moved-families`. -/
theorem IsRegularFamily.plaq_restrict (h : s.IsRegularFamily QA QB Lt n X α₀ α₁ αr U F)
    (hX : X' ⊆ X) (j : ℕ) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hne : μ ≠ ν) (hx : PlaqIn (fineSet s.fine (plusDomain A X')) μ ν x) :
    hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤ (sp A.L A.k j / sp A.L A.k n) ^ 2 * αr *
      (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2 := by
  have hp : plusDomain A X' ⊆ plusDomain A X := cthickening_subset_of_subset _ hX
  refine (h.plaq μ ν x hne (hx.mono (preimage_mono hp))).trans (plaq_unit_le s.fine ?_)
  simp only [sp_shift, le_refl]

/-- Run B in Supplement `lem:moved-families`: the moved pair, its complex logarithm and
the three numbers of the change of the logarithm. The assertion also applies at the
real exponent when the moving form satisfies the stronger bound. -/
theorem IsRegularFamily.moved_pair (h : s.IsRegularFamily QA QB Lt (n + 1) X α₀' α₁' αr U F)
    (hX : X' ⊆ X) (hj : j ≤ n) (hn : n + 1 ≤ A.k) (hα : 0 ≤ α₁')
    (hs : 14 * (sp A.L A.k j / sp A.L A.k (n + 1)) * α₁' ≤ α₁)
    (ha : α₁ ≤ spaceStabilityC13 N) (hρ : 0 ≤ ρ) (hr : 14 * ρ ≤ α₁)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 4) {β : ℝ} (hβ : β ∈ Icc (0 : ℝ) 1)
    (hm : ∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ, B μ x ∈ G.lieC)
    (hB : FieldBounds s.fine (plusDomain A X') (j + 1) U β ρ B) :
    ((F z).curvatureMove hG U B).pairOn X' U =
      restrictPair s.fine X' (expMul (aC s.fine) B ((F z).cfg U))
        (movedSecond s.fine hG ((F z).cfg U) ((F z).second U) B 0) ∧
    (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X')) μ,
      ((F z).curvatureMove hG U B).A μ x ∈ G.lieC) ∧
    FieldBounds s.fine (plusDomain A X') (j + 1) U β (2 * ρ)
      (((F z).curvatureMove hG U B).A - (F z).A) := by
  set r := sp A.L A.k j / sp A.L A.k (n + 1)
  have hr₀ : 0 ≤ r := (div_pos (Lattices.sp_pos A.Lpos _) (Lattices.sp_pos A.Lpos _)).le
  have hr₁ : r ≤ 1 := by
    rw [show r = _ from sp_ratio A.L A.k j (n + 1) A.Lpos,
      div_le_one (pow_pos (by exact_mod_cast A.Lpos) _)]
    exact pow_le_pow_right₀ (by exact_mod_cast A.Lpos) (by omega)
  have hs₀ := mul_nonneg hr₀ hα
  have ha' := ha.trans spaceStabilityC13_le
  have hσ : r * α₁' ≤ 1 / 512 := by linarith only [hs, ha']
  have hρ' : ρ ≤ 1 / 8 := by linarith only [hr, ha']
  have hp : plusDomain A X' ⊆ plusDomain A X := cthickening_subset_of_subset _ hX
  have hf := preimage_mono (f := s.fine.ef) hp
  obtain ⟨hz₁, hz₂⟩ := (h.point hz).restrict_bounds hX j
  have haⱼ := Lattices.sp_pos (k := s.fine.k) s.fine.Lpos (j + 1)
  have hz' := hz₁.trans (hσ.trans (by norm_num : (1 : ℝ) / 512 ≤ 1 / 8))
  have hb' := hB.sup.trans hρ'
  refine ⟨BaseForms.pairOn_curvatureMove (j := j + 1) hG _ ?_ ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (sup1On_restrict s.fine (subset_plusDomain A X')
      fun _ _ _ ↦ rfl) haⱼ.le).trans hb'
  · exact (mul_le_mul_of_nonneg_left (sup1On_restrict s.fine (subset_plusDomain A X')
      fun _ _ _ ↦ rfl) haⱼ.le).trans hz'
  · intro μ x hx
    have small {Z : Form1 N (SequenceAverages.N0 s.fine)}
        (hZ : sp s.fine.L s.fine.k (j + 1) * sup1On s.fine (plusDomain A X') Z ≤ 1 / 8) :
        a0 s.fine * ‖Z μ x‖ < 1 / 4 :=
      (a0_mul_norm_le_of_sup1On_le hZ hx).trans_lt (by norm_num)
    exact psiField_mem_lieC (A₁ := B μ) (A₂ := (F z).A μ) hG (a0_pos s.fine).le
      (hm μ x hx) (h.form_mem z hz μ x ⟨hf hx.1, hf hx.2⟩) (small hb') (small hz')
  · have hd := fieldBounds_productDefect (Nat.succ_pos j) (by rw [fine_k]; omega) hβ
      (fun μ x hx ↦ G.unitary _ (h.real_mem μ x ⟨hf hx.1, hf hx.2⟩))
      ⟨hρ, hρ'⟩ ⟨hs₀, hσ.trans (by norm_num)⟩ hB.sup hB.grad hz₁
      (hz₂.trans (mul_le_mul_of_nonneg_right (sq_le hr₀ hr₁) hα))
    have hle : 208 * (ρ * (r * α₁')) ≤ ρ := by
      linarith only [mul_le_mul_of_nonneg_left hσ hρ, hρ]
    have hd' : FieldBounds s.fine (plusDomain A X') (j + 1) U β ρ
        (RetainedSmallField.movedForm s.fine B (F z).A - B - (F z).A) :=
      ⟨hd.sup.trans hle, hd.grad.trans hle, hd.holder.trans hle⟩
    rw [two_mul]
    convert hB.add hd' using 1
    change RetainedSmallField.movedForm s.fine B (F z).A - (F z).A = _
    abel

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- The constant `C'₂₂` of Supplement `lem:moved-families`, including the nonlinear curvature
increment in `eq:moved-forms`. -/
def movedFormsConstant (N : ℕ) : ℝ := spaceStabilityC22 N + 2 ^ 9 * Real.sqrt N

/-- The radius factor `c_mf` in the proof of Supplement `lem:moved-families`. -/
def movedFamilyRadius (N : ℕ) (C c₁₅ : ℝ) : ℝ :=
  min (c₁₅ / (28 * C)) (min (1 / (4 * C * movedFormsConstant N)) (1 / (14 * C)))

/-- The three smallness bounds in the first step of Supplement `lem:moved-families`. -/
theorem movedFamilyRadius_bounds {C c₁₅ : ℝ} (hC : 1 ≤ C) (hc : 0 < c₁₅) (N : ℕ) :
    movedFamilyRadius N C c₁₅ ∈ Ioc (0 : ℝ) (1 / 14) ∧
    ∀ {α₀ α₁ ρ : ℝ}, 0 ≤ min α₀ α₁ → ρ ≤ movedFamilyRadius N C c₁₅ * min α₀ α₁ →
      14 * C * ρ ≤ min (c₁₅ * min α₀ α₁ / 2) α₁ ∧
      2 * C * movedFormsConstant N * ρ ≤ α₀ / 2 := by
  have hC' : 0 < C := zero_lt_one.trans_le hC
  have hD : 0 < movedFormsConstant N := add_pos_of_pos_of_nonneg spaceStabilityC22_pos
    (by positivity)
  unfold movedFamilyRadius
  have h₁ := min_le_left (c₁₅ / (28 * C))
    (min (1 / (4 * C * movedFormsConstant N)) (1 / (14 * C)))
  have h₂ := min_le_right (c₁₅ / (28 * C))
    (min (1 / (4 * C * movedFormsConstant N)) (1 / (14 * C)))
  have h₃ := h₂.trans (min_le_right _ _)
  refine ⟨⟨by positivity, h₃.trans (one_div_le_one_div_of_le (by norm_num) ?_)⟩, ?_⟩
  · linarith
  intro α₀ α₁ ρ h hρ
  have a := hρ.trans (mul_le_mul_of_nonneg_right h₁ h)
  have b := hρ.trans (mul_le_mul_of_nonneg_right (h₂.trans (min_le_left _ _)) h)
  have d := hρ.trans (mul_le_mul_of_nonneg_right h₃ h)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at a b d
  exact ⟨le_min (by linarith only [a]) (by linarith only [d, min_le_right α₀ α₁]),
    by linarith only [b, min_le_left α₀ α₁]⟩

/-- The five numbers of the increment in Supplement `eq:moved-forms`. The second entry
is subtracted at the fixed real base, as are the three forms. -/
def BaseForms.HasCurvatureMoveBound {S : SeqDom} (hG : G.LieInput)
    (X : Set (Tor (ellT S.L S.mT))) (j : ℕ) (U : Config N (SequenceAverages.N0 S))
    (β ρ : ℝ) (F : BaseForms N S) (B : Form1 N (SequenceAverages.N0 S)) : Prop :=
  let M := F.curvatureMove hG U B
  DivergenceFormsOn S hG β X U j (movedFormsConstant N * ρ)
    (M.second U - F.second U) (M.K - F.K) (M.ψ - F.ψ) (M.p - F.p)

end WilsonLoop

end CoreLean
