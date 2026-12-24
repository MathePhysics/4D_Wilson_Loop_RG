module

public import CoreLean.RetainedBackgroundConstraintTransport
public import CoreLean.PrincipalMatrixLogarithmAnalytic

@[expose] public section

/-! The principal constraint of the moved layer data on its uniform chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  LatticePaths RelativeAverage MultiscaleAverages BlockPaths NormedSpace RegularAverages BlockHolonomies
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows[" S "]" => (LBond S → Mat)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

omit [NeZero N] in
private theorem background_principal_factor_local (V V' V₀ V₀' : LBond S → Matˣ)
    (c : LBond S) (p : Torus[S]) (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2)
    (hData : ∀ b, criticalRegularConstraintUses S c b → V b = V' b)
    (hBase : ∀ b, criticalRegularConstraintUses S c b → V₀ b = V₀' b) :
    principalConstraintFactor S V₀ V c.scale p = principalConstraintFactor S V₀' V' c.scale p := by
  classical
  cases hc : c.scale with
  | zero => rfl
  | succ n =>
    by_cases hpIn : p ∈ S.Ω (n + 1)
    · simp only [principalConstraintFactor, ite_eq_left hpIn]
    · let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      let F (D D₀ : LBond S → Matˣ) (x : Pts (hS S)) :=
        Logarithm.principalLog ((trans (layerConfig S D n) z (hS S) x *
          (trans (layerConfig S D₀ n) z (hS S) x)⁻¹ : Matˣ) : Mat)
      have he : (∑ x, F V V₀ x) = ∑ x, F V' V₀' x := by
        apply Finset.sum_congr rfl
        intro x _
        have hV := critical_regular_constraint_local_transport S V V' c hData n hc p hp hpIn x
        have hV₀ := critical_regular_constraint_local_transport S V₀ V₀' c hBase n hc p hp hpIn x
        dsimp only [F, z]
        dsimp only at hV hV₀
        rw [hV, hV₀]
      simpa only [principalConstraintFactor, ite_eq_right hpIn, blockTransport, F, z] using
        congrArg (fun A : Mat => expU (((S.L : ℂ)^4)⁻¹ • A)) he

omit [NeZero N] in
/-- The principal constraint depends only on the rows read from its data
and from its base data. -/
theorem retained_principal_constraint_local (V V' V₀ V₀' : LBond S → Matˣ) (c : LBond S)
    (hData : ∀ b, criticalRegularConstraintUses S c b → V b = V' b)
    (hBase : ∀ b, criticalRegularConstraintUses S c b → V₀ b = V₀' b) :
    principalConstraintField S V V₀ c = principalConstraintField S V' V₀' c := by
  unfold principalConstraintField constraintQuotientWithFactor
  have hLeft := background_principal_factor_local V V' V₀ V₀' c c.val.2.1 (Or.inl rfl) hData hBase
  have hRight := background_principal_factor_local V V' V₀ V₀' c
    (S.bend c.scale c.val.2.1 c.val.2.2) (Or.inr rfl) hData hBase
  rw [hLeft, hRight, hData c (Or.inl rfl), hBase c (Or.inl rfl)]

omit [NeZero N] in
/-- The principal constraint uses exactly the same physical rows as
the series constraint, on any pair of data. -/
theorem retained_background_constraint_local (V₀ : LBond S → Matˣ)
    (B B' : Rows[S]) (c : LBond S) (h : ∀ b, criticalRegularConstraintUses S c b → B b = B' b) :
    retainedBackgroundConstraint V₀ B c = retainedBackgroundConstraint V₀ B' c := by
  apply retained_principal_constraint_local _ _ _ _ c ?_ (fun _ _ => rfl)
  intro b hb
  change expU (Complex.I • B b) * V₀ b = expU (Complex.I • B' b) * V₀ b
  rw [h b hb]

private theorem background_exp_near (A : Mat) (hA : ‖A‖ ≤ 1) :
    ‖(expU A : Mat) - 1‖ ≤ 2 * ‖A‖ := by
  rw [expU_val]
  exact (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ A).trans
    (exp_sub_one_le_two_mul' (norm_nonneg A) hA)

private theorem background_factor_certificate (V₀ : LBond S → Matˣ) (B : Rows[S])
    (c : LBond S) (p : Torus[S]) (hSmall : 384 * (S.L : ℝ) * ‖B‖ ≤ 1)
    (hTransport : ∀ n, c.scale = n + 1 → p ∉ S.Ω (n + 1) →
      let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      ∀ x : Pts (hS S),
        let Q (D : Rows[S]) := trans (layerConfig S (retainedBackgroundMovedData V₀ D) n) z (hS S) x *
          (trans (layerConfig S V₀ n) z (hS S) x)⁻¹
        ‖(Q B : Mat) - 1‖ ≤ 192 * (S.L : ℝ) * ‖B‖ ∧ AnalyticAt ℂ (fun D => (Q D : Mat)) B) :
    let M (D : Rows[S]) := principalConstraintFactor S V₀ (retainedBackgroundMovedData V₀ D) c.scale p
    ‖(M B : Mat) - 1‖ ≤ 768 * (S.L : ℝ) * ‖B‖ ∧
      ‖(((M B)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 768 * (S.L : ℝ) * ‖B‖ ∧
      AnalyticAt ℂ (fun D => (M D : Mat)) B := by
  intro M
  classical
  have h0 : 0 ≤ 768 * (S.L : ℝ) * ‖B‖ := by positivity
  cases hc : c.scale with
  | zero =>
    simp only [M, hc, principalConstraintFactor, _root_.inv_one, Units.val_one, sub_self, norm_zero]
    exact ⟨h0, h0, analyticAt_const⟩
  | succ n =>
    by_cases hp : p ∈ S.Ω (n + 1)
    · simp only [M, hc, principalConstraintFactor, ite_eq_left hp, _root_.inv_one,
        Units.val_one, sub_self, norm_zero]
      exact ⟨h0, h0, analyticAt_const⟩
    · let z := up (hS S) S.mT S.k n (crd S (n + 1) p)
      let Q (x : Pts (hS S)) (D : Rows[S]) := trans (layerConfig S (retainedBackgroundMovedData V₀ D) n)
        z (hS S) x * (trans (layerConfig S V₀ n) z (hS S) x)⁻¹
      let F (D : Rows[S]) := (((S.L : ℂ)^4)⁻¹) • ∑ x : Pts (hS S),
        Logarithm.principalLog (Q x D : Mat)
      have hM (D : Rows[S]) : M D = expU (F D) := by
        simp only [M, F, hc, principalConstraintFactor, ite_eq_right hp, blockTransport, Q, z]
      have hQ (x : Pts (hS S)) : ‖(Q x B : Mat) - 1‖ ≤ 1 / 2 :=
        (hTransport n hc hp x).1.trans (by linarith only [hSmall])
      have hQ' (x : Pts (hS S)) : ‖(Q x B : Mat) - 1‖ < 1 := (hQ x).trans_lt (by norm_num)
      have hLn (x : Pts (hS S)) :
          ‖Logarithm.principalLog (Q x B : Mat)‖ ≤ 384 * (S.L : ℝ) * ‖B‖ := by
        rw [Logarithm.principalLog_eq_LogM (hQ' x)]
        exact (norm_LogM_le (hQ x)).trans
          ((mul_le_mul_of_nonneg_left (hTransport n hc hp x).1 (by norm_num)).trans_eq (by ring))
      have hCard : (Fintype.card (Pts (hS S)) : ℝ) = (S.L : ℝ)^4 := by
        rw [card_pts, ← L_eq S]
        push_cast
        rfl
      have hSum : ‖∑ x : Pts (hS S), Logarithm.principalLog (Q x B : Mat)‖ ≤
          (S.L : ℝ)^4 * (384 * (S.L : ℝ) * ‖B‖) := by
        calc
          _ ≤ ∑ x : Pts (hS S), ‖Logarithm.principalLog (Q x B : Mat)‖ := norm_sum_le _ _
          _ ≤ ∑ _ : Pts (hS S), 384 * (S.L : ℝ) * ‖B‖ := Finset.sum_le_sum fun x _ => hLn x
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hCard]
      have hSPos : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
      have hweight : ‖((S.L : ℂ)^4)⁻¹‖ = ((S.L : ℝ)^4)⁻¹ := by
        simp only [norm_inv, norm_pow, Complex.norm_natCast]
      have hF : ‖F B‖ ≤ 384 * (S.L : ℝ) * ‖B‖ := by
        dsimp only [F]
        rw [norm_smul, hweight]
        refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
        rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hSPos.ne'), one_mul]
      have hLog (x : Pts (hS S)) : AnalyticAt ℂ (fun D => Logarithm.principalLog (Q x D : Mat)) B :=
        (Logarithm.principalLog_analyticAt (Logarithm.principalLog_domain_of_norm_lt_one (hQ' x))).comp_of_eq
          (hTransport n hc hp x).2 rfl
      have hAnal : AnalyticAt ℂ F B :=
        (Finset.analyticAt_fun_sum _ fun x _ => hLog x).fun_const_smul (c := ((S.L : ℂ)^4)⁻¹)
      have hF₁ : ‖F B‖ ≤ 1 := hF.trans hSmall
      refine ⟨?_, ?_, ?_⟩
      · rw [hM]
        exact (background_exp_near _ hF₁).trans
          ((mul_le_mul_of_nonneg_left hF (by norm_num)).trans_eq (by ring))
      · rw [hM, expU_inv']
        exact (background_exp_near _ (by rwa [norm_neg])).trans
          (by rw [norm_neg]; exact (mul_le_mul_of_nonneg_left hF (by norm_num)).trans_eq (by ring))
      · simp only [hM, expU_val]
        exact (exp_analytic _).comp_of_eq hAnal rfl

private theorem background_near_mul (X Y : Mat) (hX : ‖X - 1‖ ≤ 1) :
    ‖X * Y - 1‖ ≤ ‖X - 1‖ + 2 * ‖Y - 1‖ := by
  have he : X * Y - 1 = (X - 1) + X * (Y - 1) := by noncomm_ring
  have hx : ‖X‖ ≤ 2 := by
    have h := norm_add_le (X - 1) (1 : Mat)
    rw [sub_add_cancel] at h
    rw [norm_one] at h
    exact h.trans (by linarith only [hX])
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add_right
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) _)

private theorem background_outer_quotient (V₀ : LBond S → Matˣ) (B : Rows[S])
    (c : LBond S) (hV₀ : IsU (V₀ c))
    (hCut : (5 * (768 * (S.L : ℝ)) + 4) * ‖B‖ ≤ 1 / 4)
    (hFactors : ∀ p : Torus[S], (p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) →
      let M (D : Rows[S]) := principalConstraintFactor S V₀ (retainedBackgroundMovedData V₀ D) c.scale p
      ‖(M B : Mat) - 1‖ ≤ 768 * (S.L : ℝ) * ‖B‖ ∧
        ‖(((M B)⁻¹ : Matˣ) : Mat) - 1‖ ≤ 768 * (S.L : ℝ) * ‖B‖ ∧
        AnalyticAt ℂ (fun D => (M D : Mat)) B) :
    let Q (D : Rows[S]) := constraintQuotientWithFactor S (principalConstraintFactor S V₀)
      (retainedBackgroundMovedData V₀ D) V₀ c
    ‖(Q B : Mat) - 1‖ ≤ (5 * (768 * (S.L : ℝ)) + 4) * ‖B‖ ∧
      AnalyticAt ℂ (fun D => (Q D : Mat)) B := by
  intro Q
  let left := fun D => principalConstraintFactor S V₀ (retainedBackgroundMovedData V₀ D) c.scale c.val.2.1
  let right := fun D => principalConstraintFactor S V₀ (retainedBackgroundMovedData V₀ D) c.scale
    (S.bend c.scale c.val.2.1 c.val.2.2)
  let r := ‖B‖
  let k := 768 * (S.L : ℝ) * r
  obtain ⟨_, hLeft, aLeft⟩ := hFactors c.val.2.1 (Or.inl rfl)
  obtain ⟨hRight, _, aRight⟩ := hFactors _ (Or.inr rfl)
  have hr : 0 ≤ r := norm_nonneg _
  have hk : 0 ≤ k := by unfold k; positivity
  have hCut' : 5 * k + 4 * r ≤ 1 / 4 := by convert hCut using 1; unfold k r; ring
  have hk₁ : k ≤ 1 := by linarith only [hCut', hr, hk]
  have hr₁ : r ≤ 1 / 2 := by linarith only [hCut', hr, hk]
  have hBc := (pi_norm_le_iff_of_nonneg hr).1 (show ‖B‖ ≤ r from le_rfl) c
  have hI : ‖Complex.I • B c‖ ≤ r := by
    rwa [norm_smul, Complex.norm_I, one_mul]
  let X : Matˣ := expU (Complex.I • B c)
  let Y : Matˣ := V₀ c * right B * (V₀ c)⁻¹
  have hX : ‖(X : Mat) - 1‖ ≤ 2 * r :=
    (background_exp_near _ (hI.trans (hr₁.trans (by norm_num)))).trans
      (mul_le_mul_of_nonneg_left hI (by norm_num))
  have hY : ‖(Y : Mat) - 1‖ ≤ k := (norm_conj_sub_one' hV₀).trans_le hRight
  have hEq : Q B = (left B)⁻¹ * (X * Y) := by
    change (left B)⁻¹ * (X * V₀ c) * right B * (V₀ c)⁻¹ = _
    unfold Y
    group
  have hXY : ‖((X * Y : Matˣ) : Mat) - 1‖ ≤ 2 * r + 2 * k := by
    rw [Units.val_mul]
    exact (background_near_mul _ _ (hX.trans (by linarith only [hr₁]))).trans
      (add_le_add hX (mul_le_mul_of_nonneg_left hY (by norm_num)))
  refine ⟨?_, ?_⟩
  · rw [hEq, Units.val_mul]
    have hLeft' : ‖(((left B)⁻¹ : Matˣ) : Mat) - 1‖ ≤ k := hLeft
    have h := (background_near_mul _ _ (hLeft'.trans hk₁)).trans
      (add_le_add hLeft' (mul_le_mul_of_nonneg_left hXY (by norm_num)))
    have he : k + 2 * (2 * r + 2 * k) = (5 * (768 * (S.L : ℝ)) + 4) * ‖B‖ := by
      unfold k r
      ring
    exact h.trans_eq he
  · have hL := RelativeAverage.inv_analyticAt aLeft
    have hV := retained_background_moved_data_analyticAt V₀ B c
    have hConst : AnalyticAt ℂ (fun _ : Rows[S] => (((V₀ c)⁻¹ : Matˣ) : Mat)) B := analyticAt_const
    have hA := ((hL.fun_mul hV).fun_mul aRight).fun_mul hConst
    simpa only [Q, constraintQuotientWithFactor, Units.val_mul] using hA

/-- The uniform principal constraint chart on actual complex moved data
of a wide support, using only its preceding-layer plaquettes. -/
theorem retained_background_constraint_on (G : GaugeGroup N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ ε₀ r Ccf : ℝ, 0 < ε₀ ∧ 0 < r ∧ 0 < Ccf ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (W : Set (Torus[S])), S.IsWide W →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → RegularDataOn S W V₀ ε →
      (∀ c, V₀ c ∈ G.carrier) →
      RetainedBackgroundConstraintAt V₀ r Ccf ∧
      ∀ B : Rows[S], ‖B‖ ≤ r →
        retainedBackgroundConstraint V₀ B = constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀ := by
  obtain ⟨ε₀, rTrans, hε₀, hrTrans, hTransport⟩ := retained_background_exterior_transport_on (N := N) G L hL₀
  let C := 5 * (768 * (L : ℝ)) + 4
  have hC : 0 < C := by unfold C; positivity
  let r := min rTrans ((1 / 4) / C)
  have hr : 0 < r := lt_min hrTrans (div_pos (by norm_num) hC)
  refine ⟨ε₀, r, 2 * C, hε₀, hr, mul_pos (by norm_num) hC, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hData hG₀
  have hBounds (B : Rows[S]) (hB : ‖B‖ ≤ r) :
      RetainedBackgroundConstraintDomain V₀ (retainedBackgroundMovedData V₀ B) ∧
      (∀ c : LBond S, c.ac * ‖retainedBackgroundConstraint V₀ B c‖ ≤ (2 * C) * ‖B‖) ∧
      AnalyticAt ℂ (retainedBackgroundConstraint V₀) B ∧
      retainedBackgroundConstraint V₀ B = constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀ := by
    let VB := retainedBackgroundMovedData V₀ B
    have hCut : C * ‖B‖ ≤ 1 / 4 := by
      rw [mul_comm]
      exact (le_div_iff₀ hC).1 (hB.trans (min_le_right _ _))
    have hSBound : (5 * (768 * (S.L : ℝ)) + 4) * ‖B‖ ≤ 1 / 4 := by
      rw [hSL]
      exact hCut
    have hSmall : 384 * (S.L : ℝ) * ‖B‖ ≤ 1 := by
      have hProd : 0 ≤ (S.L : ℝ) * ‖B‖ := by positivity
      nlinarith only [hSBound, hProd, norm_nonneg B]
    have hT c n hc p hp hout :=
      hTransport S hSL hRM W hW V₀ ε hε hε' hData hG₀ B (hB.trans (min_le_left _ _)) c n hc p hp hout
    have hT' c (p : Torus[S]) hp n hc hout (x : Pts (hS S)) := by
      have hh := hT c n hc p hp hout x
      rw [← hSL] at hh
      exact hh
    have hQ c := background_outer_quotient V₀ B c (G.unitary _ (hG₀ c)) hSBound
      (fun p hp => background_factor_certificate V₀ B c p hSmall (fun n hc hout x => hT' c p hp n hc hout x))
    have hNear (c : LBond S) :
        ‖(constraintQuotientWithFactor S (principalConstraintFactor S V₀) VB V₀ c : Mat) - 1‖ < 1 :=
      ((hQ c).1.trans hSBound).trans_lt (by norm_num)
    have hLog (c : LBond S) :=
      Logarithm.principalLog_domain_of_norm_lt_one (hNear c)
    refine ⟨⟨hLog, ?_⟩, ?_, ?_, ?_⟩
    · intro c n hc p hp hout z x
      have hx := (hT' c p hp n hc hout x).1
      have hHalf : 192 * (S.L : ℝ) * ‖B‖ ≤ 1 / 2 := by linarith only [hSmall]
      exact Logarithm.principalLog_domain_of_norm_lt_one ((hx.trans hHalf).trans_lt (by norm_num))
    · intro c
      let Q := constraintQuotientWithFactor S (principalConstraintFactor S V₀) VB V₀ c
      have hQlog : ‖LogM (Q : Mat)‖ ≤ 2 * C * ‖B‖ := by
        have hQNear : ‖(Q : Mat) - 1‖ ≤ 1 / 2 :=
          ((hQ c).1.trans hSBound).trans (by norm_num)
        refine (norm_LogM_le hQNear).trans ?_
        have h := (hQ c).1
        rw [hSL] at h
        exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by unfold C; ring)
      change c.ac * ‖(Complex.I * (c.ac : ℂ))⁻¹ • Logarithm.principalLog (Q : Mat)‖ ≤ _
      rw [Logarithm.principalLog_eq_LogM (hNear c), norm_smul, norm_inv, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le,
        ← mul_assoc, mul_inv_cancel₀ c.ac_pos.ne', one_mul]
      exact hQlog
    · apply analyticAt_pi_iff.2
      intro c
      exact ((Logarithm.principalLog_analyticAt (hLog c)).comp_of_eq (hQ c).2 rfl).fun_const_smul
    · funext c
      have hFactor (p : Torus[S])
          (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
          principalConstraintFactor S V₀ VB c.scale p = constraintFactor S .mean VB V₀ c.scale p := by
        cases hc : c.scale with
        | zero => rfl
        | succ n =>
          by_cases hIn : p ∈ S.Ω (n + 1)
          · simp only [principalConstraintFactor, constraintFactor, ite_eq_left hIn]
          · apply principalConstraintFactor_eq_of_ratios S VB V₀ n p
            intro z x
            have hx := (hT' c p hp n hc hIn x).1
            exact (hx.trans (by linarith only [hSmall] : 192 * (S.L : ℝ) * ‖B‖ ≤ 1 / 2)).trans_lt (by norm_num)
      refine principalConstraintField_eq_on_chart S VB V₀ c
        (hFactor _ (Or.inl rfl)) (hFactor _ (Or.inr rfl)) ?_
      have he : constraintQuotientWithFactor S (principalConstraintFactor S V₀) VB V₀ c =
          constraintQuotientWithFactor S (fun D => constraintFactor S .mean D V₀) VB V₀ c := by
        unfold constraintQuotientWithFactor
        rw [hFactor _ (Or.inl rfl), hFactor _ (Or.inr rfl)]
      rw [← he]
      exact hNear c
  have hZero : retainedBackgroundConstraint V₀ 0 = 0 := by
    funext c
    have h := (hBounds 0 (by simpa only [norm_zero] using hr.le)).2.1 c
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.mp ((nonpos_of_mul_nonpos_right h c.ac_pos))
  refine ⟨⟨hZero, ?_, retained_background_constraint_local V₀⟩, fun B hB => (hBounds B hB).2.2.2⟩
  intro B hB
  obtain ⟨hDomain, hNorm, hAnal, _⟩ := hBounds B hB
  exact ⟨hDomain, hAnal, hNorm⟩

/-- The whole-torus principal constraint chart. -/
theorem retained_background_constraint (G : GaugeGroup N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ ε₀ r Ccf : ℝ, 0 < ε₀ ∧ 0 < r ∧ 0 < Ccf ∧
    ∀ (S : SeqDom), S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (V₀ : LBond S → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → RegularData S V₀ ε →
      (∀ c, V₀ c ∈ G.carrier) →
      RetainedBackgroundConstraintAt V₀ r Ccf ∧
      ∀ B : Rows[S], ‖B‖ ≤ r →
        retainedBackgroundConstraint V₀ B = constraintField S .mean (retainedBackgroundMovedData V₀ B) V₀ := by
  obtain ⟨ε₀,r,Ccf,hε₀,hr,hCcf,hOn⟩ := retained_background_constraint_on G L hL₀
  exact ⟨ε₀,r,Ccf,hε₀,hr,hCcf,fun S hSL hRM V₀ ε hε hεr hReg hV₀ =>
    hOn S hSL hRM Set.univ (Or.inl rfl) V₀ ε hε hεr ((regularDataOn_univ_iff S V₀ ε).2 hReg) hV₀⟩

end

end CoreLean.RetainedVariational
