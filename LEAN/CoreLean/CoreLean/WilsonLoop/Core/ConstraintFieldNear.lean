module

public import CoreLean.CauchyBanach
public import CoreLean.RetainedAdmissiblePrincipalLog
public import CoreLean.WilsonLoop.Core.ConstraintFieldDerivative
public import CoreLean.WilsonLoop.Core.ConstraintFieldPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.UnitsConj

/-!
# The constraint field of two nearby data

Let `V₀` be regular data with values in the gauge group.  For small complex rows `B'` and `B` the
constraint field of `e^{iB'}V₀` against `e^{iB}V₀` is holomorphic in `(B', B)`, and its product with the
spacing of the bond is at most `1`.  By Cauchy's estimate its derivative in the first entry is bounded at
each bond by the inverse spacing times the supremum of the direction on the bonds which the constraint
field reads there (Core, `eq:constraint-field`, `lem:collar-flow`, `eq:linear-maps`).

## Main statements

* `CoreLean.RetainedVariational.exists_analyticAt_constraintField_near`: holomorphy and the bound.
* `CoreLean.RetainedVariational.exists_norm_dataDeriv_le`: the bound of the derivative.

## References

* Core `eq:constraint-field`, `lem:collar-flow`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages RetainedGauge LatticePaths
  MultiscaleAverages BlockPaths BlockHolonomies Metric
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponential of the mean logarithm of units within `η ≤ 1/4` of `1` is holomorphic in them and
within `4η` of `1`. -/
theorem analyticAt_expMeanLog_near {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {W : E → Pts (hS S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {e : E} {η : ℝ}
    (hW : ∀ x, AnalyticAt ℂ (fun e' ↦ (W e' x : Matrix (Fin N) (Fin N) ℂ)) e)
    (hη : ∀ x, ‖(W e x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ η) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / 4) :
    AnalyticAt ℂ (fun e' ↦ (expMeanLog S (W e') : Matrix (Fin N) (Fin N) ℂ)) e ∧
      ‖(expMeanLog S (W e) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * η := by
  have hlog (x : Pts (hS S)) : ‖LogM (W e x : Mat)‖ ≤ 2 * η :=
    (RegularAverages.norm_LogM_le (W := (W e x : Mat))
      ((hη x).trans (by linarith only [hη₁]))).trans
        (mul_le_mul_of_nonneg_left (hη x) zero_le_two)
  have hL : (0 : ℝ) < (S.L : ℝ) ^ 4 := pow_pos (by exact_mod_cast S.Lpos) 4
  have hcard : (Fintype.card (Pts (hS S)) : ℝ) = (S.L : ℝ) ^ 4 := by
    rw [BlockPaths.card_pts, ← L_eq S]; push_cast; rfl
  have hsum : ‖((S.L : ℂ) ^ 4)⁻¹ • ∑ x, LogM (W e x : Mat)‖ ≤ 2 * η := by
    have h₁ : ‖∑ x, LogM (W e x : Mat)‖ ≤ (S.L : ℝ) ^ 4 * (2 * η) := by
      refine (norm_sum_le_of_le Finset.univ fun x _ ↦ hlog x).trans_eq ?_
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard]
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL]
    exact h₁
  constructor
  · simp only [expMeanLog, expU_val]
    refine (NormedSpace.exp_analytic _).comp_of_eq
      (AnalyticAt.fun_const_smul (Finset.analyticAt_fun_sum _ fun x _ ↦ ?_)) rfl
    exact (analyticOnNhd_LogM (W e x : Mat) ((hη x).trans_lt (by linarith only [hη₁]))).comp_of_eq
      (hW x) rfl
  · simp only [expMeanLog, expU_val]
    exact (RetainedSmallField.norm_exp_sub_one_le_two (hsum.trans (by linarith only [hη₁]))).trans
      (by linarith only [hsum])

/-- **The constraint field of two nearby data is holomorphic and bounded** (Core, `eq:constraint-field`).
For regular data `V₀` with values in `G` and complex rows `B'`, `B` of at most `r`, the field
`𝖻(e^{iB'}V₀, e^{iB}V₀)` is holomorphic in `(B', B)`, and `b(c)|𝖻(c)| ≤ 1` at every bond `c`. -/
theorem exists_analyticAt_constraintField_near (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B' B : LBond S → Matrix (Fin N) (Fin N) ℂ, ‖B'‖ ≤ r → ‖B‖ ≤ r → ∀ c : LBond S,
        AnalyticAt ℂ (fun q : (LBond S → Matrix (Fin N) (Fin N) ℂ) ×
            (LBond S → Matrix (Fin N) (Fin N) ℂ) ↦
          constraintField S .mean (retainedBackgroundMovedData V₀ q.1)
            (retainedBackgroundMovedData V₀ q.2) c) (B', B) ∧
        ‖(c.ac : ℂ) • constraintField S .mean (retainedBackgroundMovedData V₀ B')
          (retainedBackgroundMovedData V₀ B) c‖ ≤ 1 := by
  obtain ⟨ε₀, r₀, hε₀, hr₀, htrans⟩ := retained_background_exterior_transport_on (N := N) G L hL
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  refine ⟨ε₀, min r₀ (1 / (50000 * L)), hε₀, by positivity, ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r₀ (1 / (50000 * L)) := ⟨_, rfl⟩
  have hr₁ : r ≤ r₀ := hr ▸ min_le_left _ _
  have hrp : 0 < r := by rw [hr]; positivity
  have hrL : 50000 * (L * r) ≤ 1 := by
    have h₁ : r ≤ 1 / (50000 * L) := hr ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  have hr₂ : 50000 * r ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hL₁ hrp.le
    linarith only [this, hrL]
  rw [← hr]
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B' B hB' hB c
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 192 * (L : ℝ) * r := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  have hκ₁ : 250 * κ ≤ 1 := by rw [hκ]; linarith only [hrL]
  have hDan (D : LBond S → Mat) : AnalyticAt ℂ
      (fun D' : LBond S → Mat ↦ (retainedBackgroundMovedData V₀ D' c : Mat)) D :=
    retained_background_moved_data_analyticAt V₀ D c
  have hfst : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ q.1) (B', B) := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ q.2) (B', B) := analyticAt_snd
  -- products of matrices near `1`
  have hmul {X Y : Mat} {a b : ℝ} (hX : ‖X - 1‖ ≤ a) (ha : a ≤ 1) (hY : ‖Y - 1‖ ≤ b) :
      ‖X * Y - 1‖ ≤ a + 2 * b := by
    have he : X * Y - 1 = (X - 1) + X * (Y - 1) := by noncomm_ring
    have hx : ‖X‖ ≤ 2 := by
      have h := norm_add_le (X - 1) (1 : Mat)
      rw [sub_add_cancel, norm_one] at h
      linarith only [h, hX, ha]
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hX ((norm_mul_le _ _).trans
      (mul_le_mul hx hY (norm_nonneg _) zero_le_two)))
  -- the factor at an end of the bond
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦
        (constraintFactor S .mean (retainedBackgroundMovedData V₀ q.1)
          (retainedBackgroundMovedData V₀ q.2) c.scale p : Mat)) (B', B) ∧
      ‖(constraintFactor S .mean (retainedBackgroundMovedData V₀ B')
        (retainedBackgroundMovedData V₀ B) c.scale p : Mat) - 1‖ ≤ 20 * κ := by
    cases hc : c.scale with
    | zero =>
      refine ⟨analyticAt_const, ?_⟩
      simp only [constraintFactor, Units.val_one, sub_self, norm_zero]
      positivity
    | succ n =>
      by_cases hin : p ∈ S.Ω (n + 1)
      · simp only [constraintFactor, ite_eq_left hin, Units.val_one, sub_self, norm_zero]
        exact ⟨analyticAt_const, by positivity⟩
      · simp only [constraintFactor, ite_eq_right hin]
        obtain ⟨K, hK⟩ : ∃ K : (LBond S → Mat) → Pts (hS S) → (Mat)ˣ, K = fun D x ↦
            blockTransport .mean (layerConfig S (retainedBackgroundMovedData V₀ D) n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
            (blockTransport .mean (layerConfig S V₀ n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ := ⟨_, rfl⟩
        have hKb (D : LBond S → Mat) (hD : ‖D‖ ≤ r) (x : Pts (hS S)) :
            ‖(K D x : Mat) - 1‖ ≤ κ ∧ AnalyticAt ℂ (fun D' ↦ (K D' x : Mat)) D := by
          have h₁ := htrans S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ D (hD.trans hr₁) c n hc p hp hin x
          rw [hK]
          refine ⟨h₁.1.trans ?_, h₁.2⟩
          rw [hκ]
          exact mul_le_mul_of_nonneg_left hD (by positivity)
        have hratio (D' D : LBond S → Mat) (x : Pts (hS S)) :
            blockTransport .mean (layerConfig S (retainedBackgroundMovedData V₀ D') n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
            (blockTransport .mean (layerConfig S (retainedBackgroundMovedData V₀ D) n)
              (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ = K D' x * (K D x)⁻¹ := by
          rw [hK]; group
        simp only [hratio]
        have h₂ := analyticAt_expMeanLog_near (S := S) (e := (B', B)) (η := 5 * κ)
          (W := fun (q : (LBond S → Mat) × (LBond S → Mat)) x ↦ K q.1 x * (K q.2 x)⁻¹)
          (fun x ↦ by
            simp only [Units.val_mul]
            exact ((hKb B' hB' x).2.comp_of_eq hfst rfl).fun_mul
              ((RelativeAverage.inv_analyticAt (hKb B hB x).2).comp_of_eq hsnd rfl))
          (fun x ↦ by
            have h₃ := Units.norm_inv_sub_one_le_two_mul (K B x) (hKb B hB x).1
              (by linarith only [hκ₁, hκ₀])
            have h₄ := hmul (hKb B' hB' x).1 (by linarith only [hκ₁, hκ₀]) h₃
            rw [Units.val_mul]
            exact h₄.trans_eq (by ring))
          (by positivity) (by linarith only [hκ₁, hκ₀])
        exact ⟨h₂.1, h₂.2.trans_eq (by ring)⟩
  have hl := hfactor _ (Or.inl rfl)
  have hr' := hfactor _ (Or.inr rfl)
  -- the quotient whose logarithm is the constraint
  have hquot : ‖(((constraintFactor S .mean (retainedBackgroundMovedData V₀ B')
      (retainedBackgroundMovedData V₀ B) c.scale c.val.2.1)⁻¹ * retainedBackgroundMovedData V₀ B' c *
      constraintFactor S .mean (retainedBackgroundMovedData V₀ B') (retainedBackgroundMovedData V₀ B)
        c.scale (S.bend c.scale c.val.2.1 c.val.2.2) *
        (retainedBackgroundMovedData V₀ B c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 1 / 2 := by
    obtain ⟨F₁, hF₁⟩ : ∃ F₁ : (Mat)ˣ, F₁ = constraintFactor S .mean (retainedBackgroundMovedData V₀ B')
      (retainedBackgroundMovedData V₀ B) c.scale c.val.2.1 := ⟨_, rfl⟩
    obtain ⟨F₂, hF₂⟩ : ∃ F₂ : (Mat)ˣ, F₂ = constraintFactor S .mean (retainedBackgroundMovedData V₀ B')
      (retainedBackgroundMovedData V₀ B) c.scale (S.bend c.scale c.val.2.1 c.val.2.2) := ⟨_, rfl⟩
    have h₁ : ‖(F₁ : Mat) - 1‖ ≤ 20 * κ := by rw [hF₁]; exact hl.2
    have h₂ : ‖(F₂ : Mat) - 1‖ ≤ 20 * κ := by rw [hF₂]; exact hr'.2
    rw [← hF₁, ← hF₂]
    have hexp (X : Mat) (hX : ‖X‖ ≤ r) : ‖((expU (Complex.I • X) : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * r := by
      have h₃ : ‖Complex.I • X‖ ≤ r := by rwa [norm_smul, Complex.norm_I, one_mul]
      exact (RetainedSmallField.norm_exp_sub_one_le_two
        (h₃.trans (by linarith only [hr₂, hrp]))).trans (mul_le_mul_of_nonneg_left h₃ zero_le_two)
    have hU : IsU (V₀ c) := G.unitary _ (hV₀ c)
    have hconj : ‖((V₀ c * F₂ * (V₀ c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 20 * κ :=
      (norm_conj_sub_one' hU).trans_le h₂
    have he : F₁⁻¹ * retainedBackgroundMovedData V₀ B' c * F₂ * (retainedBackgroundMovedData V₀ B c)⁻¹ =
        F₁⁻¹ * (expU (Complex.I • B' c) * ((V₀ c * F₂ * (V₀ c)⁻¹) * expU (Complex.I • (-B c)))) := by
      simp only [retainedBackgroundMovedData, smul_neg, mul_inv_rev, expU_inv']
      group
    rw [he, Units.val_mul, Units.val_mul, Units.val_mul]
    have k₁ := hmul hconj (by linarith only [hκ₁, hκ₀])
      (hexp (-B c) (by rw [norm_neg]; exact (norm_le_pi_norm B c).trans hB))
    have k₂ := hmul (hexp (B' c) ((norm_le_pi_norm B' c).trans hB')) (by linarith only [hr₂, hrp]) k₁
    have k₃ := hmul (Units.norm_inv_sub_one_le_two_mul F₁ h₁ (by linarith only [hκ₁, hκ₀]))
      (by linarith only [hκ₁, hκ₀]) k₂
    refine k₃.trans ?_
    linarith only [hκ₁, hκ₀, hr₂, hrp]
  constructor
  · simp only [constraintField]
    refine AnalyticAt.fun_const_smul
      ((analyticOnNhd_LogM _ (hquot.trans_lt (by norm_num))).comp_of_eq ?_ rfl)
    simp only [Units.val_mul]
    exact (((RelativeAverage.inv_analyticAt hl.1).fun_mul ((hDan B').comp_of_eq hfst rfl)).fun_mul
      hr'.1).fun_mul ((RelativeAverage.inv_analyticAt (hDan B)).comp_of_eq hsnd rfl)
  · have hc : (c.ac : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c.ac_pos.ne'
    have h₁ := RegularAverages.norm_LogM_le hquot
    rw [constraintField, smul_smul, mul_inv, mul_left_comm, mul_inv_cancel₀ hc, mul_one, norm_smul,
      norm_inv, Complex.norm_I, inv_one, one_mul]
    linarith only [h₁, hquot]

/-- **The constraint field at a bond reads the data on the bonds of `criticalRegularConstraintUses`**
(Core, `eq:constraint-field`), in its first entry. -/
theorem constraintField_congr_of_uses {S : SeqDom} {V V' : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) {c : LBond S}
    (hV : ∀ b, criticalRegularConstraintUses S c b → V b = V' b) :
    constraintField S .mean V V₀ c = constraintField S .mean V' V₀ c := by
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean V V₀ c.scale p = constraintFactor S .mean V' V₀ c.scale p := by
    obtain ⟨j, hj⟩ : ∃ j, j = c.scale := ⟨_, rfl⟩
    rw [← hj]
    rcases j with _ | n
    · rfl
    by_cases hin : p ∈ S.Ω (n + 1)
    · simp only [constraintFactor, ite_eq_left hin]
    · have h₁ := critical_regular_constraint_local_transport S V V' c hV n hj.symm p hp hin
      dsimp only at h₁
      simp only [constraintFactor, ite_eq_right hin, blockTransport]
      exact congrArg (expMeanLog S) (funext fun x ↦ by rw [h₁ x])
  simp only [constraintField]
  rw [hfactor _ (Or.inl rfl), hfactor _ (Or.inr rfl), hV c (Or.inl rfl)]

/-- **The derivative of the constraint field in its first entry is bounded at each bond** (Core,
`lem:collar-flow`, `eq:linear-maps`): `|𝔏(δ)(c)| ≤ C b(c)⁻¹ m` if `|δ| ≤ m` on the bonds which the constraint
field reads at `c`. -/
theorem exists_norm_dataDeriv_le (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r C : ℝ, 0 < ε₀ ∧ 0 < r ∧ 0 < C ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ W : Set (Tor (ellT S.L S.mT)), S.IsWide W →
      ∀ (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S W V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ B : LBond S → Matrix (Fin N) (Fin N) ℂ, ‖B‖ ≤ r → ∀ c : LBond S,
        ∀ (δ : LBond S → Matrix (Fin N) (Fin N) ℂ) (m : ℝ), 0 ≤ m →
          (∀ b, criticalRegularConstraintUses S c b → ‖δ b‖ ≤ m) →
          ‖dataDeriv V₀ δ B c‖ ≤ C * (c.ac⁻¹ * m) := by
  obtain ⟨ε₀, r, hε₀, hr, hnear⟩ := exists_analyticAt_constraintField_near (N := N) G hL
  refine ⟨ε₀, r / 2, 2 / r, hε₀, by positivity, by positivity, ?_⟩
  intro S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B hB c δ m hm hδ
  have hBr : ‖B‖ ≤ r := hB.trans (by linarith only [hr])
  obtain ⟨F, hF⟩ : ∃ F : (LBond S → Mat) → Mat, F = fun B' ↦ constraintField S .mean
    (retainedBackgroundMovedData V₀ B') (retainedBackgroundMovedData V₀ B) c := ⟨_, rfl⟩
  have hpair : AnalyticAt ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ constraintField S .mean
      (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2)) (B, B) :=
    analyticAt_pi_iff.2 fun b ↦
      (hnear S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B B hBr hBr b).1
  have hFan (B' : LBond S → Mat) (hB' : ‖B'‖ ≤ r) : AnalyticAt ℂ F B' := by
    rw [hF]
    exact AnalyticAt.comp_of_eq
      (g := fun q : (LBond S → Mat) × (LBond S → Mat) ↦ constraintField S .mean
        (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2) c)
      (f := fun B' : LBond S → Mat ↦ (B', B))
      (hnear S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B' B hB' hBr c).1
      (analyticAt_id.prod analyticAt_const) rfl
  have hac := c.ac_pos
  have hFb (B' : LBond S → Mat) (hB' : ‖B'‖ ≤ r) : ‖F B'‖ ≤ c.ac⁻¹ := by
    have h₁ := (hnear S hSL hRM W hW V₀ ε hε hε' hV₀r hV₀ B' B hB' hBr c).2
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hac.le] at h₁
    rw [hF, ← one_div, le_div_iff₀ hac, mul_comm]
    exact h₁
  -- the derivative of the field with two entries
  have hderiv (η : LBond S → Mat) : HasDerivAt (fun σ : ℂ ↦ F (B + σ • η)) (dataDeriv V₀ η B c) 0 := by
    have hline : HasDerivAt (fun σ : ℂ ↦ (B + σ • η, B)) (η, (0 : LBond S → Mat)) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const (0 : ℂ) B)
      have h₁ := ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add B
      rw [one_smul] at h₁
      exact h₁
    have h₂ := hasDerivAt_pi.1 (hpair.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hline
      (by rw [zero_smul, add_zero])) c
    rw [hF]
    exact h₂
  have hfd (η : LBond S → Mat) : dataDeriv V₀ η B c = fderiv ℂ F B η := by
    have hline : HasDerivAt (fun σ : ℂ ↦ B + σ • η) η 0 := by
      have h₁ := ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add B
      rw [one_smul] at h₁
      exact h₁
    exact (hderiv η).unique ((hFan B hBr).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
      hline (by rw [zero_smul, add_zero]))
  -- the direction may be replaced by zero on the bonds which are not read
  obtain ⟨δ', hδ'⟩ : ∃ δ' : LBond S → Mat, ∀ b, (criticalRegularConstraintUses S c b → δ' b = δ b) ∧
      (¬ criticalRegularConstraintUses S c b → δ' b = 0) := by
    classical
    exact ⟨fun b ↦ if criticalRegularConstraintUses S c b then δ b else 0,
      fun b ↦ ⟨fun h ↦ ite_eq_left h, fun h ↦ ite_eq_right h⟩⟩
  have heq : dataDeriv V₀ δ B c = dataDeriv V₀ δ' B c := by
    refine (hderiv δ).unique ((hderiv δ').congr_of_eventuallyEq (.of_forall fun σ ↦ ?_))
    rw [hF]
    refine constraintField_congr_of_uses (retainedBackgroundMovedData V₀ B) fun b hb ↦ ?_
    simp only [retainedBackgroundMovedData, Pi.add_apply, Pi.smul_apply, (hδ' b).1 hb]
  have hδ'm : ‖δ'‖ ≤ m := (pi_norm_le_iff_of_nonneg hm).2 fun b ↦ by
    by_cases hb : criticalRegularConstraintUses S c b
    · rw [(hδ' b).1 hb]; exact hδ b hb
    · rw [(hδ' b).2 hb, norm_zero]; exact hm
  have hC := CauchyBanach.norm_fderiv_le (F := F) (R := r) (M := c.ac⁻¹) hr
    (fun B' hB' ↦ (hFan B' (mem_ball_zero_iff.1 hB').le).differentiableAt.differentiableWithinAt)
    (fun B' hB' ↦ hFb B' (mem_ball_zero_iff.1 hB').le) (X := B) hB
  rw [heq, hfd]
  refine (ContinuousLinearMap.le_of_opNorm_le_of_le _ hC hδ'm).trans_eq ?_
  ring

end CoreLean.RetainedVariational
