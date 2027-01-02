module

public import CoreLean.WilsonLoop.Core.AxialSmallnessBetweenOp
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.Core.StraightLiftBounds
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary
public import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# The corrected straight lift near the trivial configuration

The lift of Supplement `lem:form-lift`(iv) at a gauge field near `1` is a small perturbation of
the lift at `1`, and it is Lipschitz in the gauge field. The same holds for its transpose.

## Main definitions

* `NearPair T T' K ε`: two linear maps bounded by `K` whose difference is bounded by `K ε`.

## Main statements

* `exists_nearPair_straightLift`: the lifts at two gauge fields near `1`, with any cut.
* `straightLift_apply_eq_zero`: the lift has a finite range.
* `exists_norm_straightLiftT_sub_le`: the transposes at two gauge fields near `1`.
* `straightLiftT_one_const`: at the trivial configuration the weights of the transpose sum to `1`.
* `exists_norm_straightLiftT_sub_const_le`: the transpose on a form which is nearly constant.

## Implementation notes

The bounds of the transpose follow from those of the lift, tested against forms carried by
one coarse bond. The number of fine bonds which such a form reaches is a number of `L`.

## References

Supplement `lem:form-lift`(iv), `lem:change-of-base`(iii) (the operators),
`lem:two-lattice-current` (the weights at the trivial configuration).
Core `prop:relative-average`(vii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage BlockPaths LatticePaths AxialReference ConcretePairing AverageHolo
  RegularAverages RetainedUnit BlockHolonomies LatticeKappa Blocks

/-! ### Pairs of nearby bounded maps -/

section NearPair

variable {E F H : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] [SeminormedAddCommGroup F]
  [NormedSpace ℂ F] [SeminormedAddCommGroup H] [NormedSpace ℂ H]

/-- Two linear maps which are bounded by `K` and differ by at most `K ε`. -/
structure NearPair (T T' : E →ₗ[ℂ] F) (K ε : ℝ) : Prop where
  left_le (x : E) : ‖T x‖ ≤ K * ‖x‖
  right_le (x : E) : ‖T' x‖ ≤ K * ‖x‖
  sub_le (x : E) : ‖T x - T' x‖ ≤ K * ε * ‖x‖

namespace NearPair

variable {T T' : E →ₗ[ℂ] F} {S S' : F →ₗ[ℂ] H} {R R' : E →ₗ[ℂ] F} {K K₁ K₂ ε : ℝ}

/-- Nearby maps compose to nearby maps. -/
theorem comp (hS : NearPair S S' K₂ ε) (hT : NearPair T T' K₁ ε) (h₁ : 0 ≤ K₁) (h₂ : 0 ≤ K₂)
    (hε : 0 ≤ ε) : NearPair (S ∘ₗ T) (S' ∘ₗ T') (2 * (K₂ * K₁)) ε := by
  have h (x : E) : 0 ≤ K₂ * K₁ * ‖x‖ := by positivity
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := (hS.left_le (T x)).trans (mul_le_mul_of_nonneg_left (hT.left_le x) h₂)
    rw [LinearMap.comp_apply]
    linarith [h x]
  · have := (hS.right_le (T' x)).trans (mul_le_mul_of_nonneg_left (hT.right_le x) h₂)
    rw [LinearMap.comp_apply]
    linarith [h x]
  · have e : (S ∘ₗ T) x - (S' ∘ₗ T') x = S (T x - T' x) + (S (T' x) - S' (T' x)) := by
      rw [map_sub, sub_add_sub_cancel, LinearMap.comp_apply, LinearMap.comp_apply]
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add
      ((hS.left_le _).trans (mul_le_mul_of_nonneg_left (hT.sub_le x) h₂))
      ((hS.sub_le _).trans
        (mul_le_mul_of_nonneg_left (hT.right_le x) (by positivity)))).trans_eq ?_)
    ring

/-- The differences of nearby maps are nearby. -/
theorem sub (hT : NearPair T T' K₁ ε) (hR : NearPair R R' K₂ ε) :
    NearPair (T - R) (T' - R') (K₁ + K₂) ε := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · exact (norm_sub_le _ _).trans ((add_le_add (hT.left_le x) (hR.left_le x)).trans_eq (by ring))
  · exact (norm_sub_le _ _).trans ((add_le_add (hT.right_le x) (hR.right_le x)).trans_eq (by ring))
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans ((add_le_add (hT.sub_le x) (hR.sub_le x)).trans_eq (by ring))

/-- A bounded map is near itself. -/
theorem refl (hT : ∀ x, ‖T x‖ ≤ K * ‖x‖) (hK : 0 ≤ K) (hε : 0 ≤ ε) : NearPair T T K ε :=
  ⟨hT, hT, fun x ↦ by rw [sub_self, norm_zero]; positivity⟩

end NearPair

end NearPair

variable {N h m k j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "Lc" => ((2 * h + 1 : ℕ) : ℂ)

/-! ### The factors of the lift -/

/-- Two gauge fields which are within `ε` on the positive bonds of a set are within `ε` on every
oriented bond with both ends in it (Core `def:configurations`(i)). -/
theorem _root_.CoreLean.Config.norm_val_sub_val_le {n : ℕ} [NeZero n] {V V' : Config N n}
    (hV : V.IsGaugeField) (hV' : V'.IsGaugeField) {R : Set (Site n)} {ε : ℝ}
    (hε : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → ‖(V ρ z : Mat) - V' ρ z‖ ≤ ε) {b : Bond n}
    (h₀ : b.site ∈ R) (h₁ : b.plus ∈ R) : ‖(V.val b : Mat) - V'.val b‖ ≤ ε := by
  obtain ⟨z, ρ, p⟩ := b
  cases p
  · simp only [Config.val, Bool.false_eq_true, ite_false]
    rw [WilsonLoop.norm_inv_sub_inv_of_isU (hV _ _) (hV' _ _)]
    exact hε ρ _ h₁ (by simpa using h₀)
  · exact hε ρ z h₀ h₁

section Factors

variable {n : ℕ} [NeZero n] [NeZero N] {V V' : Config N n} {ε : ℝ}

/-- The holonomies of two nearby gauge fields differ by at most `ε` per bond. -/
theorem norm_hol_sub_hol_le_of_isGaugeField (hV : V.IsGaugeField) (hV' : V'.IsGaugeField)
    (h : ∀ ν z, ‖(V ν z : Mat) - V' ν z‖ ≤ ε) (γ : List (Bond n)) :
    ‖(V.hol γ : Mat) - V'.hol γ‖ ≤ γ.length * ε :=
  Config.norm_hol_sub_hol_le (fun b _ ↦ (val_isU hV' b).norm_le_one)
    (fun b _ ↦ (val_isU hV b).norm_le_one) fun b _ ↦
      Config.norm_val_sub_val_le hV hV' (R := Set.univ) (fun ν z _ _ ↦ h ν z)
        (Set.mem_univ b.site) (Set.mem_univ b.plus)

/-- The transports of two nearby gauge fields act alike on a matrix. -/
theorem norm_Ad_hol_sub_le (hV : V.IsGaugeField) (hV' : V'.IsGaugeField)
    (h : ∀ ν z, ‖(V ν z : Mat) - V' ν z‖ ≤ ε) (γ : List (Bond n)) (W : Mat) :
    ‖Ad (V.hol γ) W - Ad (V'.hol γ) W‖ ≤ 2 * (γ.length * ε) * ‖W‖ := by
  refine (norm_Ad_sub_Ad_le (hol_isU hV _) (hol_isU hV' _) W).trans ?_
  gcongr
  exact norm_hol_sub_hol_le_of_isGaugeField hV hV' h γ

/-- The inverse transports of two nearby gauge fields act alike on a matrix. -/
theorem norm_Ad_hol_inv_sub_le (hV : V.IsGaugeField) (hV' : V'.IsGaugeField)
    (h : ∀ ν z, ‖(V ν z : Mat) - V' ν z‖ ≤ ε) (γ : List (Bond n)) (W : Mat) :
    ‖Ad (V.hol γ)⁻¹ W - Ad (V'.hol γ)⁻¹ W‖ ≤ 2 * (γ.length * ε) * ‖W‖ := by
  refine (norm_Ad_sub_Ad_le (hol_isU hV _).inv (hol_isU hV' _).inv W).trans ?_
  rw [WilsonLoop.norm_inv_sub_inv_of_isU (hol_isU hV _) (hol_isU hV' _)]
  gcongr
  exact norm_hol_sub_hol_le_of_isGaugeField hV hV' h γ

end Factors

/-- A bound of all values bounds the supremum norm of a form. -/
theorem _root_.CoreLean.Form1.norm_le_of_forall {n : ℕ} [NeZero n] {B : Form1 N n} {M : ℝ}
    (hM : 0 ≤ M) (hB : ∀ ν z, ‖B ν z‖ ≤ M) : ‖B‖ ≤ M := by
  rw [← Form1.supNormOn_top, Form1.supNormOn_le_iff hM]
  exact fun b _ ↦ hB b.1 b.2

/-- Two gauge fields within `a` of the trivial configuration which differ by at most `ε` on
every bond (Supplement `lem:change-of-base`(iii), the operators in the local gauge). -/
structure IsNearOnePair {n : ℕ} (W W' : Config N n) (a ε : ℝ) : Prop where
  gauge : W.IsGaugeField
  gauge' : W'.IsGaugeField
  near (ν z) : ‖(W ν z : Mat) - 1‖ ≤ a
  near' (ν z) : ‖(W' ν z : Mat) - 1‖ ≤ a
  sub_le (ν z) : ‖(W ν z : Mat) - W' ν z‖ ≤ ε

namespace IsNearOnePair

variable {n : ℕ} {W W' : Config N n} {a ε : ℝ}

/-- The distance to the trivial configuration is nonnegative. -/
theorem nonneg (h : IsNearOnePair W W' a ε) : 0 ≤ a := (norm_nonneg _).trans (h.near 0 0)

/-- The distance of the two gauge fields is nonnegative. -/
theorem nonneg' (h : IsNearOnePair W W' a ε) : 0 ≤ ε := (norm_nonneg _).trans (h.sub_le 0 0)

/-- Every gauge field near `1` is paired with the trivial configuration. -/
theorem of_one (hW : W.IsGaugeField) (hWa : ∀ ν z, ‖(W ν z : Mat) - 1‖ ≤ a) :
    IsNearOnePair W 1 a a where
  gauge := hW
  gauge' _ _ := IsU.one
  near := hWa
  near' _ _ := by simpa using (norm_nonneg _).trans (hWa 0 0)
  sub_le := hWa

theorem symm (h : IsNearOnePair W W' a ε) : IsNearOnePair W' W a ε where
  gauge := h.gauge'
  gauge' := h.gauge
  near := h.near'
  near' := h.near
  sub_le ν z := by rw [norm_sub_rev]; exact h.sub_le ν z

end IsNearOnePair

variable [NeZero N] {V V' : Config N (nn h m k j)} {ε a : ℝ}

/-- The straight transposes at two nearby gauge fields (Supplement `lem:change-of-base`(iii)):
their transports run along paths of at most `4L` bonds. -/
theorem IsNearOnePair.straightStepT (hV : IsNearOnePair V V' a ε) (hj : j < k) :
    NearPair (straightStepT V) (straightStepT V') (8 * Lr h) ε := by
  have hε := hV.nonneg'
  have hL : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hbd {U : Config N Fine} (hU : U.IsGaugeField) (Z : Form1 N Coarse) :
      ‖MultiscaleAverages.straightStepT U Z‖ ≤ 8 * Lr h * ‖Z‖ := by
    refine Form1.norm_le_of_forall (by positivity) fun μ s ↦ ?_
    refine le_trans ?_ (le_mul_of_one_le_left (norm_nonneg Z) (by linarith))
    rw [straightStepT_apply U μ hj]
    refine norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t _ ↦ ?_
    obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ μ)
    rw [hx, lineBack_ofs]
    refine norm_inv_smul_sum_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
    rw [SupportCont.opNorm_Ad_unitary (hol_isU hU _).inv]
    exact Form1.norm_apply_le Z _ _
  refine ⟨hbd hV.gauge, hbd hV.gauge', fun Z ↦ Form1.norm_le_of_forall (by positivity) fun μ s ↦ ?_⟩
  rw [Pi.sub_apply, Pi.sub_apply, straightStepT_apply V μ hj, straightStepT_apply V' μ hj,
    ← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (Nat.succ_pos _) (card_range _) fun t ht ↦ ?_
  obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj (s - t • unit _ μ)
  rw [hx, lineBack_ofs, lineBack_ofs, ← smul_sub, ← sum_sub_distrib]
  refine norm_inv_smul_sum_le (card_ords_pos _) card_univ fun Γ _ ↦ ?_
  refine (norm_Ad_hol_inv_sub_le hV.gauge hV.gauge' hV.sub_le _ _).trans ?_
  have hlen : ((pathGb (up h m k j (blockIndex hj (s - t • unit _ μ))) μ h x Γ t).length : ℝ) ≤
      4 * Lr h := by
    have h₁ := length_stairG h (up h m k j (blockIndex hj (s - t • unit _ μ))) x Γ
    have h₂ := mem_range.1 ht
    have h₃ : (pathGb (up h m k j (blockIndex hj (s - t • unit _ μ))) μ h x Γ t).length ≤
        4 * (2 * h + 1) := by
      rw [pathGb, List.length_append, length_seg]
      omega
    exact_mod_cast h₃
  calc _ ≤ 2 * (4 * Lr h * ε) * ‖Z‖ := by
        gcongr
        exact Form1.norm_apply_le Z _ _
    _ = _ := by ring

omit [NeZero N] in
/-- The mask is bounded by `1`. -/
theorem nearPair_crossMask (hj : j < k) (hε : 0 ≤ ε) :
    NearPair (crossMask (N := N) (h := h) (m := m) hj) (crossMask hj) 1 ε :=
  .refl (fun B ↦ by
    rw [one_mul]
    exact Form1.norm_cutOff_le (norm_nonneg B) fun ν z _ ↦ Form1.norm_apply_le B ν z)
    zero_le_one hε

omit [NeZero N] in
/-- The cut to the bonds of a set is bounded by `1` (Supplement `lem:form-lift`(ii)). -/
theorem nearPair_restrictOn {n : ℕ} [NeZero n] (D : Site n → Prop) (hε : 0 ≤ ε) :
    NearPair (Form1.restrictOn (N := N) D).toLinearMap (Form1.restrictOn D).toLinearMap 1 ε :=
  .refl (fun B ↦ by
    rw [one_mul, ContinuousLinearMap.coe_coe, Form1.restrictOn_eq_cutOff]
    exact Form1.norm_cutOff_le (norm_nonneg B) fun ν z _ ↦ Form1.norm_apply_le B ν z)
    zero_le_one hε

/-- The linear averages at two gauge fields near `1` (Core `prop:relative-average`(vii)). -/
theorem exists_nearPair_Qstep (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} {a ε : ℝ}, IsNearOnePair W W' a ε → a ≤ c →
      NearPair (Qstep h m k j W) (Qstep h m k j W') K ε := by
  classical
  obtain ⟨c, C, hc, hC, H⟩ := relative_average_vii_box_uniform (N := N) h
  refine ⟨min (c / 2) (1 / 2), 1 + 12 * C, by positivity, by positivity, ?_⟩
  intro m k j hn W W' a ε hWW hac
  have ha₁ : 2 * a ≤ c := by linarith [hac.trans (min_le_left _ _)]
  have ha₂ : a ≤ 1 / 2 := hac.trans (min_le_right _ _)
  have hlip {U U' : Config N (nn h m k j)} {δ : ℝ} (hU : IsNearOnePair U U' a δ)
      (B : Form1 N (nn h m k j)) :
      ‖Qstep h m k j U B - Qstep h m k j U' B‖ ≤ 12 * C * δ * ‖B‖ := by
    have ha := hU.nonneg
    have hδ := hU.nonneg'
    refine Form1.norm_le_of_forall (by positivity) fun κ y ↦ ?_
    have e {P P' : Config N (nn h m k j)} {δ : ℝ} (hP : IsNearOnePair P P' a δ) :
        moveC oneC (fun ρ z ↦ Apos P ρ z) = P := by
      funext ρ z
      simp only [moveC, oneC, mul_one]
      exact (eq_expU_Apos_and_norm_le (hP.near ρ z) ha₂).1.symm
    have hA : ‖(fun ρ z ↦ Apos U ρ z) - fun ρ z ↦ Apos U' ρ z‖ ≤ 12 * δ := by
      refine Form1.norm_le_of_forall (by positivity) fun ρ z ↦ ?_
      simp only [Pi.sub_apply, Apos]
      rw [← smul_sub, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
      exact (LogM_lip ((hU.near ρ z).trans ha₂) ((hU.near' ρ z).trans ha₂)).trans
        (mul_le_mul_of_nonneg_left (hU.sub_le ρ z) (by norm_num))
    have h₁ := H κ (oneC : Config N (nn h m k j)) (fun _ _ ↦ by simp [oneC]) hn
      (up h m k j y) (2 * a) (2 * a) (by positivity) (by positivity) ha₁ ha₁
      (fun μ' ν' z _ ↦ by simp [plaq, hol_oneC, hs, hs2, ntr, ha])
      (fun ρ z ↦ Apos U ρ z) (fun ρ z ↦ Apos U' ρ z)
      (fun ρ z _ ↦ (eq_expU_Apos_and_norm_le (hU.near ρ z) ha₂).2)
      (fun ρ z _ ↦ (eq_expU_Apos_and_norm_le (hU.near' ρ z) ha₂).2) B
    rw [e hU, e hU.symm, ← smul_sub, norm_smul, Complex.norm_natCast] at h₁
    refine (le_mul_of_one_le_left (norm_nonneg _)
      (by exact_mod_cast Nat.succ_pos (2 * h))).trans (h₁.trans ?_)
    calc _ ≤ C * (12 * δ) * ‖B‖ := by
          gcongr
          · exact (norm_restrictF_le _ _).trans hA
          · exact norm_restrictF_le _ _
      _ = _ := by ring
  have hbd {U U' : Config N (nn h m k j)} {δ : ℝ} (hU : IsNearOnePair U U' a δ)
      (B : Form1 N (nn h m k j)) : ‖Qstep h m k j U B‖ ≤ (1 + 12 * C) * ‖B‖ := by
    have h₁ : ‖Qstep h m k j 1 B‖ ≤ ‖B‖ :=
      Form1.norm_le_of_forall (norm_nonneg B) (norm_Qstep_one_apply_le (Form1.norm_apply_le B))
    have h₂ := hlip (.of_one hU.gauge hU.near) B
    have h₃ := norm_le_norm_add_norm_sub' (Qstep h m k j U B) (Qstep h m k j 1 B)
    have h₄ : 12 * C * a * ‖B‖ ≤ 12 * C * 1 * ‖B‖ := by gcongr; linarith
    linarith
  exact ⟨hbd hWW, hbd hWW.symm, fun B ↦ (hlip hWW B).trans
    (by have := hWW.nonneg'; gcongr; linarith)⟩

/-! ### The inverse blocks and the lift -/

/-- The inverse blocks `N⁻¹` as one operator of the coarse forms
(Supplement `lem:form-lift`(i)). -/
def faceInvForm (V : Config N Fine) (hj : j < k) : Form1 N Coarse →ₗ[ℂ] Form1 N Coarse :=
  LinearMap.pi fun ν ↦ LinearMap.pi fun z ↦
    (faceInv V ν z hj).toLinearMap ∘ₗ (evalL ν z).toLinearMap

omit [NeZero N] in
theorem faceInvForm_apply (V : Config N Fine) (hj : j < k) (Z : Form1 N Coarse) (μ : Fin 4)
    (y : Site Coarse) : faceInvForm V hj Z μ y = faceInv V μ y hj (Z μ y) := rfl

omit [NeZero N] in
/-- The lift `𝒯 - 1_F 𝒯 N⁻¹ χ (Q₁ 𝒯 - 1)` with the cut `χ` to the bonds of `D`, as a composition
(Supplement `lem:form-lift`(ii)). -/
theorem straightLift_eq_comp (V : Config N Fine) (hj : j < k) (D : Site Coarse → Prop) :
    straightLift V hj D = straightStepT V - crossMask hj ∘ₗ straightStepT V ∘ₗ
      faceInvForm V hj ∘ₗ (Form1.restrictOn D).toLinearMap ∘ₗ
        (Qstep h m k j V ∘ₗ straightStepT V - LinearMap.id) := rfl

omit [NeZero N] in
/-- The torus lift `𝒯 - 1_F 𝒯 N⁻¹ (Q₁ 𝒯 - 1)` of Supplement `lem:form-lift`(iv). -/
theorem straightLift_top (V : Config N Fine) (hj : j < k) :
    straightLift V hj ⊤ = straightStepT V - crossMask hj ∘ₗ straightStepT V ∘ₗ
      faceInvForm V hj ∘ₗ (Qstep h m k j V ∘ₗ straightStepT V - LinearMap.id) := by
  refine LinearMap.ext fun X ↦ ?_
  simp only [straightLift_eq_comp, LinearMap.sub_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, Form1.restrictOn_top]
  rfl

omit [NeZero N] in
/-- The diagonal block as a value of the masked product (Supplement `lem:form-lift`(i)). -/
theorem faceN_apply_eq_comp (V : Config N Fine) (μ : Fin 4) (y : Site Coarse) (hj : j < k)
    (X : Mat) : faceN V μ y hj X =
      (Qstep h m k j V ∘ₗ crossMask hj ∘ₗ straightStepT V) (fun _ _ ↦ X) μ y := rfl

/-- The diagonal blocks at two gauge fields near `1` (Supplement `lem:change-of-base`(iii)). -/
theorem exists_norm_faceN_sub_faceN_le (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} {a ε : ℝ}, IsNearOnePair W W' a ε → a ≤ c →
      ∀ μ y (X : Matrix (Fin N) (Fin N) ℂ),
        ‖faceN W μ y hj X - faceN W' μ y hj X‖ ≤ K * ε * ‖X‖ ∧
        ‖(((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj) X - X‖ ≤ 1 / 8 * ‖X‖ := by
  obtain ⟨c, Q, hc, hQ, H⟩ := exists_nearPair_Qstep N h
  have hL := Lr_pos h
  set P : ℝ := 2 * (Q * (2 * (1 * (8 * Lr h))))
  have hP₀ : 0 ≤ P := by positivity
  refine ⟨min c (1 / (8 * (Lr h * P + 1))), P, by positivity, hP₀, ?_⟩
  intro m k j hj hn W W' a ε hWW ha μ y X
  have hface {U' : Config N (nn h m k j)} {δ : ℝ} (hU : IsNearOnePair W U' a δ) :
      ‖faceN W μ y hj X - faceN U' μ y hj X‖ ≤ P * δ * ‖X‖ := by
    have hδ := hU.nonneg'
    have h₁ := ((H hn hU (ha.trans (min_le_left _ _))).comp ((nearPair_crossMask hj hδ).comp
      (hU.straightStepT hj) (by positivity) zero_le_one hδ) (by positivity) hQ hδ).sub_le
        fun _ _ ↦ X
    rw [faceN_apply_eq_comp, faceN_apply_eq_comp, ← Pi.sub_apply, ← Pi.sub_apply]
    refine (Form1.norm_apply_le _ μ y).trans (h₁.trans ?_)
    gcongr
    exact Form1.norm_le_of_forall (norm_nonneg X) fun _ _ ↦ le_rfl
  refine ⟨hface hWW, ?_⟩
  have ha₂ : Lr h * P * a ≤ 1 / 8 := by
    have h₁ := (le_div_iff₀ (by positivity)).1 (ha.trans (min_le_right _ _))
    nlinarith [hWW.nonneg]
  have e : (((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj) X - X =
      ((2 * h + 1 : ℕ) : ℂ) • (faceN W μ y hj X - faceN 1 μ y hj X) := by
    rw [smul_sub, faceN_one μ y hj hn X, _root_.smul_apply]
  rw [e, norm_smul, Complex.norm_natCast]
  calc _ ≤ Lr h * (P * a * ‖X‖) :=
        mul_le_mul_of_nonneg_left (hface (.of_one hWW.gauge hWW.near)) hL.le
    _ = Lr h * P * a * ‖X‖ := by ring
    _ ≤ _ := by gcongr

/-- The inverse blocks at two gauge fields near `1` (Supplement `lem:change-of-base`(iii)). -/
theorem exists_nearPair_faceInvForm (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} {a ε : ℝ}, IsNearOnePair W W' a ε → a ≤ c →
      (∀ μ y, ‖((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj - 1‖ ≤ 1 / 8) ∧
      NearPair (faceInvForm W hj) (faceInvForm W' hj) K ε := by
  obtain ⟨c, P, hc, hP, H⟩ := exists_norm_faceN_sub_faceN_le N h
  have hL := Lr_pos h
  refine ⟨c, 2 * Lr h + 2 * Lr h ^ 2 * P, hc, by positivity, ?_⟩
  intro m k j hj hn W W' a ε hWW ha
  have hε := hWW.nonneg'
  have hblock {U U' : Config N (nn h m k j)} (hU : IsNearOnePair U U' a ε) (μ y) :
      ‖((2 * h + 1 : ℕ) : ℂ) • faceN U μ y hj - 1‖ ≤ 1 / 8 :=
    ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun X ↦ (H hj hn hU ha μ y X).2
  have hbd {U U' : Config N (nn h m k j)} (hU : IsNearOnePair U U' a ε)
      (X : Form1 N (nn h m k (j + 1))) :
      ‖faceInvForm U hj X‖ ≤ (2 * Lr h + 2 * Lr h ^ 2 * P) * ‖X‖ := by
    refine Form1.norm_le_of_forall (by positivity) fun μ y ↦ ?_
    refine (norm_faceInv_le U μ y (hblock hU μ y) (X μ y)).trans ?_
    gcongr
    · exact le_add_of_nonneg_right (by positivity)
    · exact Form1.norm_apply_le X μ y
  refine ⟨hblock hWW, hbd hWW, hbd hWW.symm, fun X ↦
    Form1.norm_le_of_forall (by positivity) fun μ y ↦ ?_⟩
  have h₁ := ContinuousLinearMap.sq_mul_norm_ringInverse_sub_ringInverse_apply_le
    (S := ((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj) (T := ((2 * h + 1 : ℕ) : ℂ) • faceN W' μ y hj)
    (δ := Lr h * (P * ε)) (by norm_num) (fun Z ↦ (H hj hn hWW ha μ y Z).2)
    (fun Z ↦ (H hj hn hWW.symm ha μ y Z).2) (by positivity)
    (fun Z ↦ by
      rw [_root_.smul_apply, _root_.smul_apply, ← smul_sub, norm_smul, Complex.norm_natCast,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (H hj hn hWW ha μ y Z).1 hL.le) (X μ y)
  set J := (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ) (X μ y)
  set J' := (Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • faceN W' μ y hj) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ) (X μ y)
  change ‖((2 * h + 1 : ℕ) : ℂ) • J - ((2 * h + 1 : ℕ) : ℂ) • J'‖ ≤ _
  rw [← smul_sub, norm_smul, Complex.norm_natCast]
  have h₂ := mul_le_mul_of_nonneg_left (Form1.norm_apply_le X μ y)
    (show 0 ≤ Lr h * (P * ε) by positivity)
  have h₃ : ‖J - J'‖ ≤ 2 * (Lr h * (P * ε) * ‖X‖) := by nlinarith [norm_nonneg (J - J')]
  calc _ ≤ Lr h * (2 * (Lr h * (P * ε) * ‖X‖)) := mul_le_mul_of_nonneg_left h₃ hL.le
    _ = 2 * Lr h ^ 2 * P * ε * ‖X‖ := by ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_left (by positivity)

/-- **The lifts at two gauge fields near `1`** (Supplement `lem:change-of-base`(iii), the
operators): the lift, with the cut to the bonds of any set `D`, is bounded and Lipschitz in the
gauge field, and its face blocks satisfy `‖L N_c - 1‖ ≤ 1/8`. -/
theorem exists_nearPair_straightLift (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} {a ε : ℝ}, IsNearOnePair W W' a ε → a ≤ c →
      ∀ {D : Site (nn h m k (j + 1)) → Prop},
      (∀ μ y, ‖((2 * h + 1 : ℕ) : ℂ) • faceN W μ y hj - 1‖ ≤ 1 / 8) ∧
      NearPair (straightLift W hj D) (straightLift W' hj D) K ε := by
  obtain ⟨c, Q, hc, hQ, H⟩ := exists_nearPair_Qstep N h
  obtain ⟨c', I, hc', hI, H'⟩ := exists_nearPair_faceInvForm N h
  have hL := Lr_pos h
  have hD : 0 ≤ 2 * (Q * (8 * Lr h)) + 1 := by positivity
  refine ⟨min c c', 8 * Lr h +
    2 * (1 * (2 * (8 * Lr h * (2 * (I * (2 * (1 * (2 * (Q * (8 * Lr h)) + 1)))))))),
    lt_min hc hc', by positivity, ?_⟩
  intro m k j hj hn W W' a ε hWW ha D
  have hε := hWW.nonneg'
  obtain ⟨hblock, hinv⟩ := H' hj hn hWW (ha.trans (min_le_right _ _))
  refine ⟨hblock, ?_⟩
  have hT := hWW.straightStepT hj
  have hid : NearPair (LinearMap.id : Form1 N (nn h m k (j + 1)) →ₗ[ℂ] _) LinearMap.id 1 ε :=
    .refl (fun X ↦ (one_mul ‖X‖).ge) zero_le_one hε
  have hdefect := ((H hn hWW (ha.trans (min_le_left _ _))).comp hT (by positivity) hQ hε).sub hid
  have hcut := (nearPair_restrictOn D hε).comp hdefect hD zero_le_one hε
  have hmid := hT.comp (hinv.comp hcut (by positivity) hI hε) (by positivity) (by positivity) hε
  rw [straightLift_eq_comp, straightLift_eq_comp]
  exact hT.sub ((nearPair_crossMask hj hε).comp hmid (by positivity) zero_le_one hε)

/-! ### The range of the lift -/

omit [NeZero N] in
/-- The straight transpose at a fine bond reads the coarse bonds whose boxes contain it. -/
theorem straightStepT_apply_eq_zero (V : Config N Fine) (hj : j < k) {X : Form1 N Coarse}
    {μ : Fin 4} {s : Site Fine} (hX : ∀ y, BoxBond (up h m k j y) h μ μ s → X μ y = 0) :
    straightStepT V X μ s = 0 := by
  rw [straightStepT_apply V μ hj, sum_eq_zero, smul_zero]
  intro t ht
  rw [hX _ (boxBond_blockIndex_sub hj μ s (mem_range.1 ht)), map_zero]

omit [NeZero N] in
/-- A site of the box of a coarse bond is within `3h + 1` of its first end. -/
theorem dinf_le_of_inBoxB_up {κ : Fin 4} {y : Site Coarse} {s : Site Fine}
    (hs : Bm (up h m k j y) h s ∨ Bp (up h m k j y) h κ s) :
    dinf s (up h m k j y) ≤ 3 * h + 1 := by
  have hv := inBox_of_bmp hs
  refine dinf_le_iff.2 fun i ↦ ?_
  rw [show s i - up h m k j y i = ((rep (up h m k j y) h s i : ℤ) : ZMod Fine) by
    conv_lhs => rw [← StraightExtension.ofs_rep (up h m k j y) h s]
    simp [ofs]]
  refine (cd_intCast_le _).trans ?_
  obtain ⟨h₁, h₂⟩ := hv i
  simp only [loD, hiD] at h₁ h₂
  split_ifs at h₂ <;> omega

omit [NeZero N] in
/-- **The range of the lift** (Supplement `lem:form-lift`(ii), (iv)): its value at a fine bond
reads the coarse bonds within the distance `9h + 3` only, for every cut `D`. -/
theorem straightLift_apply_eq_zero (V : Config N Fine) (hj : j < k) {D : Site Coarse → Prop}
    {X : Form1 N Coarse} {μ : Fin 4} {s : Site Fine}
    (hX : ∀ ν y, dinf s (up h m k j y) ≤ 9 * h + 3 → X ν y = 0) :
    straightLift V hj D X μ s = 0 := by
  have h₁ : straightStepT V X μ s = 0 := straightStepT_apply_eq_zero V hj fun y hy ↦
    hX μ y ((dinf_le_of_inBoxB_up hy.1).trans (by omega))
  rw [straightLift_eq_comp, LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, h₁, zero_sub,
    neg_eq_zero, LinearMap.comp_apply, crossMask_apply]
  by_cases hs : CrossesBlock hj μ s
  swap
  · exact Form1.cutOff_apply_of_notMem hs
  rw [Form1.cutOff_apply_of_mem hs]
  refine straightStepT_apply_eq_zero V hj fun y hy ↦ ?_
  have hy' := dinf_le_of_inBoxB_up hy.1
  have hQ : Qstep h m k j V (straightStepT V X) μ y = 0 :=
    Qstep_apply_eq_zero hj V fun ν z hz ↦ straightStepT_apply_eq_zero V hj fun y' hz' ↦
      hX ν y' (by
        have h₂ := dinf_triangle s (up h m k j y) (up h m k j y')
        have h₃ := dinf_triangle (up h m k j y) z (up h m k j y')
        have h₄ := dinf_le_of_inBoxB_up hz.1
        have h₅ := dinf_le_of_inBoxB_up hz'.1
        rw [dinf_comm] at h₄
        omega)
  change faceInv V μ y hj (Form1.restrictOn D (Qstep h m k j V (straightStepT V X) - X) μ y) = 0
  by_cases hb : (μ, y) ∈ Form1.bondsIn D
  · rw [Form1.restrictOn_apply_of_mem _ hb, Pi.sub_apply, Pi.sub_apply, hQ,
      hX μ y (hy'.trans (by omega)), sub_zero, map_zero]
  · rw [Form1.restrictOn_apply_of_notMem _ hb, map_zero]

/-! ### The transpose -/

section Transpose

variable {n n' : ℕ} [NeZero n] [NeZero n'] (r : ℂ) (T T' : Form1 N n →ₗ[ℂ] Form1 N n')

omit [NeZero N] in
theorem stepTranspose_sub (Z : Form1 N n') :
    stepTranspose r (T - T') Z = stepTranspose r T Z - stepTranspose r T' Z := by
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate one_pos).1
  intro B
  rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, pairForm1_stepTranspose,
    pairForm1_stepTranspose, pairForm1_stepTranspose, LinearMap.sub_apply, map_sub, sub_self]

variable {r T}

omit [NeZero N] in
/-- **The transpose of an operator of finite range**: if the images of the forms carried by the
bond `(s, μ)` are at most `K` and vanish off the sites of `S`, the value of the transpose at
this bond is at most `4 N |r|⁴ #S K` times the supremum over the bonds based in `S`. -/
theorem norm_stepTranspose_apply_le {μ : Fin 4} {s : Site n} {S : Finset (Site n')} {K M : ℝ}
    (hK : 0 ≤ K) (hT : ∀ X κ y, ‖T (single1 μ s X) κ y‖ ≤ K * ‖X‖)
    (h₀ : ∀ X κ y, y ∉ S → T (single1 μ s X) κ y = 0) {Z : Form1 N n'}
    (hZ : ∀ κ, ∀ y ∈ S, ‖Z κ y‖ ≤ M) :
    ‖stepTranspose r T Z μ s‖ ≤ N * (‖r‖ ^ 4 * (4 * (#S * (K * M)))) := by
  refine norm_le_of_forall_norm_ntr_mul_le fun X ↦ ?_
  rw [ntr_mul_stepTranspose, norm_mul, norm_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hκ (κ : Fin 4) : ‖∑ y, ntr (T (single1 μ s X) κ y * Z κ y)‖ ≤ #S * (K * ‖X‖ * M) := by
    rw [← sum_subset (subset_univ S) fun y _ hy ↦ by rw [h₀ X κ y hy, zero_mul]; simp [ntr],
      ← nsmul_eq_mul]
    exact norm_sum_le_of_le _ (fun y hy ↦ (RetainedNear.norm_ntr_mul_op _ _).trans
      (mul_le_mul (hT X κ y) (hZ κ y hy) (norm_nonneg _) (by positivity))) |>.trans_eq
        (by rw [sum_const])
  refine (norm_sum_le_of_le _ fun κ _ ↦ hκ κ).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end Transpose

/-- **The transposed lifts at two gauge fields near `1`** (Supplement `lem:change-of-base`(iii),
the operators), for every cut `D`: the value at a coarse bond is bounded by the supremum of the
form within the distance `9h + 3 < 5L`, and it is Lipschitz in the gauge field. -/
theorem exists_norm_straightLiftT_sub_le (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W W' : Config N (nn h m k j)} {a ε : ℝ}, IsNearOnePair W W' a ε → a ≤ c →
      ∀ {D : Site (nn h m k (j + 1)) → Prop} (μ : Fin 4) (y : Site (nn h m k (j + 1)))
        {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → ‖g κ b‖ ≤ M) →
      ‖straightLiftT W hj D g μ y‖ ≤ K * M ∧
      ‖straightLiftT W hj D g μ y - straightLiftT W' hj D g μ y‖ ≤ K * ε * M := by
  classical
  obtain ⟨c, K, hc, hK, H⟩ := exists_nearPair_straightLift N h
  have hL := Lr_pos h
  refine ⟨c, N * (4 * (9 ^ 4 * K)), hc, by positivity, ?_⟩
  intro m k j hj hn W W' a ε hWW ha D μ y g M hM hg
  have hε := hWW.nonneg'
  have hLW := (H hj hn hWW ha (D := D)).2
  set S := WilsonLoop.Cubes.enlargeIter (9 * h + 3) {up h m k j y}
  have hS {b : Site (nn h m k j)} : b ∈ S ↔ dinf b (up h m k j y) ≤ 9 * h + 3 := by
    rw [WilsonLoop.Cubes.mem_enlargeIter]
    simp only [mem_singleton, exists_eq_left]
    exact WilsonLoop.Cubes.near_comm
  have hcard : (#S : ℝ) ≤ (9 * Lr h) ^ 4 := by
    have h₁ : #S ≤ (9 * (2 * h + 1)) ^ 4 :=
      (WilsonLoop.Cubes.card_enlargeIter_le_two_mul_add_one _ _).trans (by
        rw [card_singleton, mul_one]
        exact Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast h₁
  have hzero (U : Config N (nn h m k j)) (X : Matrix (Fin N) (Fin N) ℂ) (κ) (b) (hb : b ∉ S) :
      straightLift U hj D (single1 μ y X) κ b = 0 :=
    straightLift_apply_eq_zero U hj fun ν z hz ↦ by
      rw [single1_apply]
      refine ite_eq_right ?_
      rintro ⟨-, rfl⟩
      exact hb (hS.2 hz)
  have hsingle (X : Matrix (Fin N) (Fin N) ℂ) : ‖single1 μ y X‖ ≤ ‖X‖ :=
    Form1.norm_le_of_forall (norm_nonneg X) (norm_single1_apply_le μ y X)
  have hr : ‖(((2 * h + 1 : ℕ) : ℂ))⁻¹‖ = (Lr h)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  have hfin {q : ℝ} (hq : 0 ≤ q) : N * ((Lr h)⁻¹ ^ 4 * (4 * (#S * (q * M)))) ≤
      N * (4 * (9 ^ 4 * q)) * M := by
    calc _ ≤ N * ((Lr h)⁻¹ ^ 4 * (4 * ((9 * Lr h) ^ 4 * (q * M)))) := by gcongr
      _ = _ := by field_simp
  constructor
  · have h₁ := norm_stepTranspose_apply_le (r := (((2 * h + 1 : ℕ) : ℂ))⁻¹) hK
      (fun X κ b ↦ (Form1.norm_apply_le _ κ b).trans ((hLW.left_le _).trans
        (mul_le_mul_of_nonneg_left (hsingle X) hK))) (hzero W) fun κ b hb ↦ hg κ b (hS.1 hb)
    rw [hr] at h₁
    exact h₁.trans (hfin hK)
  · have h₁ := norm_stepTranspose_apply_le (r := (((2 * h + 1 : ℕ) : ℂ))⁻¹)
      (T := straightLift W hj D - straightLift W' hj D) (by positivity : 0 ≤ K * ε)
      (fun X κ b ↦ (Form1.norm_apply_le _ κ b).trans ((hLW.sub_le _).trans
        (mul_le_mul_of_nonneg_left (hsingle X) (by positivity))))
      (fun X κ b hb ↦ by
        rw [LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, hzero W X κ b hb, hzero W' X κ b hb,
          sub_zero]) fun κ b hb ↦ hg κ b (hS.1 hb)
    rw [hr, stepTranspose_sub] at h₁
    exact (h₁.trans (hfin (by positivity))).trans_eq (by ring)

/-! ### The weights at the trivial configuration -/

omit [NeZero N] in
/-- The sum of the averages at the trivial configuration (Supplement `lem:two-lattice-current`). -/
theorem sum_Qstep_one (hj : j < k) (B : Form1 N Fine) (μ : Fin 4) :
    Lc ^ 4 • ∑ y, Qstep h m k j 1 B μ y = ∑ s, B μ s := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hshift (t : ℕ) : ∑ y, ∑ x : Pts h, B μ (ofs (up h m k j y) (offP h x) + t • unit _ μ) =
      ∑ s, B μ s := by
    rw [← Fintype.sum_prod_type' fun (y : Site Coarse) (x : Pts h) ↦
      B μ (ofs (up h m k j y) (offP h x) + t • unit _ μ),
      (blockDec_bijective h m k j hj).sum_comp fun z ↦ B μ (z + t • unit _ μ)]
    exact Fintype.sum_equiv (Equiv.addRight (t • unit _ μ)) _ _ fun _ ↦ rfl
  simp only [Qstep_one_apply_sum, ← smul_sum, sum_product]
  rw [sum_congr rfl fun y _ ↦ sum_comm, sum_comm, sum_congr rfl fun t _ ↦ hshift t, sum_const,
    card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, smul_smul]
  convert one_smul ℂ _ using 2
  push_cast at hL ⊢
  field_simp

omit [NeZero N] in
/-- **The weights of the transpose at the trivial configuration sum to `1`** (Supplement, the
proof of `lem:two-lattice-current`): it preserves the forms which are constant in each
direction. -/
theorem straightLiftT_one_const (hj : j < k) (hn : 4 * h + 4 ≤ Fine) (Z : Fin 4 → Mat)
    (μ : Fin 4) (y : Site Coarse) :
    straightLiftT (1 : Config N Fine) hj ⊤ (fun κ _ ↦ Z κ) μ y = Z μ := by
  have hL : Lc ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hN (ν z) : ‖Lc • faceN (1 : Config N Fine) ν z hj - 1‖ ≤ 1 / 8 := by
    have e : Lc • faceN (1 : Config N Fine) ν z hj = 1 :=
      ContinuousLinearMap.ext fun X ↦ faceN_one ν z hj hn X
    rw [e, sub_self, norm_zero]
    norm_num
  refine sub_eq_zero.1 (ntr_star_mul_self_eq_zero_iff.1 ?_)
  rw [mul_sub, ntr_sub, sub_eq_zero]
  generalize star (_ : Mat) = X
  rw [straightLiftT, ntr_mul_stepTranspose]
  have hκ (κ : Fin 4) : ∑ s, ntr (straightLift (1 : Config N Fine) hj ⊤ (single1 μ y X) κ s * Z κ) =
      Lc ^ 4 * ∑ z, ntr (single1 μ y X κ z * Z κ) := by
    rw [← ntr_sum, ← sum_mul, ← sum_Qstep_one hj, Qstep_straightLift_top 1 hj hn hN, smul_mul_assoc,
      ntr_smul, sum_mul, ntr_sum]
  simp only [hκ, ← mul_sum]
  rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hL, one_pow, one_mul,
    sum_eq_single_of_mem μ (mem_univ μ), sum_eq_single_of_mem y (mem_univ y)]
  · simp [single1]
  · intro z _ hz
    simp [single1, hz, ntr]
  · intro κ _ hκ
    simp [single1, hκ, ntr]

/-- **The transposed lift on a nearly constant form** (Supplement `lem:change-of-base`, the
form `p_Δ`): at a gauge field within `a` of `1`, if the form is within `η` of `Z κ` on the
bonds of the direction `κ` near the coarse bond, and `‖Z κ‖ ≤ M`, the value is within
`K (η + a M)` of `Z μ`. -/
theorem exists_norm_straightLiftT_sub_const_le (N h : ℕ) [NeZero N] :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {W : Config N (nn h m k j)} {a : ℝ}, W.IsGaugeField →
      (∀ ν z, ‖(W ν z : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ a) → a ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn h m k (j + 1))) {g : Form1 N (nn h m k j)}
        {Z : Fin 4 → Matrix (Fin N) (Fin N) ℂ} {η M : ℝ}, 0 ≤ η → (∀ κ, ‖Z κ‖ ≤ M) →
      (∀ κ b, dinf b (up h m k j y) ≤ 9 * h + 3 → ‖g κ b - Z κ‖ ≤ η) →
      ‖straightLiftT W hj ⊤ g μ y - Z μ‖ ≤ K * (η + a * M) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_norm_straightLiftT_sub_le N h
  refine ⟨c, K, hc, hK, ?_⟩
  intro m k j hj hn W a hW hWa ha μ y g Z η M hη hZ hg
  have hpair := IsNearOnePair.of_one hW hWa
  set G : Form1 N (nn h m k j) := fun κ _ ↦ Z κ
  have h₁ : ‖straightLiftT W hj ⊤ (g - G) μ y‖ ≤ K * η :=
    (H hj hn hpair ha μ y hη fun κ b hb ↦ hg κ b hb).1
  have h₂ : ‖straightLiftT W hj ⊤ G μ y - straightLiftT 1 hj ⊤ G μ y‖ ≤ K * a * M :=
    (H hj hn hpair ha μ y ((norm_nonneg _).trans (hZ 0)) fun κ _ _ ↦ hZ κ).2
  rw [straightLiftT_one_const hj hn] at h₂
  rw [map_sub, Pi.sub_apply, Pi.sub_apply] at h₁
  calc _ ≤ K * η + K * a * M :=
        (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
    _ = _ := by ring

end CoreLean.MultiscaleAverages
