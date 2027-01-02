module

public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
public import CoreLean.WilsonLoop.Lattice.Form1CutOff
public import CoreLean.WilsonLoop.Lattice.PlaqIn

/-!
# Curl sources in the defect of the one-form operator

## Main statements

* `curlPart_eq` separates the two interior curl pairings, the transposed remainder
  and the contribution of the plaquettes meeting the boundary.
* `norm_curlSources_le` estimates the first two sources on the fine lattice.

## References

Supplement `prop:form-defect`, `lem:curl-average`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open ConcretePairing PairConcrete Transports WilsonLoop LatticePaths

variable {N n : ℕ}

namespace MultiscaleAverages

/-- The interior plaquettes in Supplement `prop:form-defect`. -/
def interiorPlaq (D : Set (Site n)) (Z : Form2 N n) : Form2 N n :=
  fun μ ν ↦ {x | PlaqIn D μ ν x}.indicator (Z μ ν)

/-- The cut of Supplement `prop:form-defect` keeps the values at the interior plaquettes. -/
theorem interiorPlaq_apply_of_plaqIn {D : Set (Site n)} (Z : Form2 N n) {μ ν : Fin 4} {x : Site n}
    (hx : PlaqIn D μ ν x) : interiorPlaq D Z μ ν x = Z μ ν x :=
  Set.indicator_of_mem (s := {x | PlaqIn D μ ν x}) hx _

/-- The cut of Supplement `prop:form-defect` vanishes at the other plaquettes. -/
theorem interiorPlaq_apply_of_not_plaqIn {D : Set (Site n)} (Z : Form2 N n) {μ ν : Fin 4}
    {x : Site n} (hx : ¬PlaqIn D μ ν x) : interiorPlaq D Z μ ν x = 0 :=
  Set.indicator_of_notMem (s := {x | PlaqIn D μ ν x}) hx _

/-- The cut to the interior plaquettes keeps a `2`-form antisymmetric
(Supplement `prop:form-defect`). -/
theorem interiorPlaq_swap (D : Set (Site n)) {Z : Form2 N n} {μ ν : Fin 4}
    (hZ : Z ν μ = fun x ↦ -Z μ ν x) :
    interiorPlaq D Z ν μ = fun x ↦ -interiorPlaq D Z μ ν x := by
  funext x
  by_cases hx : PlaqIn D μ ν x
  · rw [interiorPlaq_apply_of_plaqIn _ hx, interiorPlaq_apply_of_plaqIn _ hx.swap, hZ]
  · rw [interiorPlaq_apply_of_not_plaqIn _ hx,
      interiorPlaq_apply_of_not_plaqIn _ (plaqIn_comm.not.1 hx), neg_zero]

/-- The curl at an interior plaquette does not see the restriction of the form to the bonds of `D`
(Supplement `prop:form-defect`, the curl part). -/
theorem interiorPlaq_D1_restrictOn (b : ℂ) (W : Config N n) (D : Set (Site n)) (A : Form1 N n) :
    interiorPlaq D (D1 b W (Form1.restrictOn (· ∈ D) A)) =
      interiorPlaq D (D1 b W A) := by
  classical
  funext μ ν x
  by_cases hx : PlaqIn D μ ν x
  · have h₁ : (μ, x) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.1, hx.2.1⟩
    have h₂ : (ν, x) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.1, hx.2.2.1⟩
    have h₃ : (ν, x + unit n μ) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.2.1, hx.2.2.2⟩
    have h₄ : (μ, x + unit n ν) ∈ Form1.bondsIn (· ∈ D) := ⟨hx.2.2.1, hx.swap.2.2.2⟩
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hx, ↓reduceIte, D1,
      Dfw, Form1.restrictOn_apply_of_mem _ h₁, Form1.restrictOn_apply_of_mem _ h₂,
      Form1.restrictOn_apply_of_mem _ h₃, Form1.restrictOn_apply_of_mem _ h₄]
  · simp [interiorPlaq, hx]

/-- The cut to the interior plaquettes is symmetric (Supplement `prop:form-defect`). -/
theorem pair2_interiorPlaq [NeZero n] (b : ℂ) (D : Set (Site n)) (X Y : Form2 N n) :
    pair2 b X (interiorPlaq D Y) = pair2 b (interiorPlaq D X) Y := by
  classical
  simp only [pair2, pair0, interiorPlaq, Set.indicator_apply, mul_ite, ite_mul,
    mul_zero, zero_mul]

/-- The cut to any set of bonds is symmetric (Supplement `prop:form-defect`). -/
theorem pairForm1_cutOff [NeZero n] (a : ℂ) (P : Fin 4 → Site n → Prop)
    (X Y : Form1 N n) :
    pairForm1 a (Form1.cutOff P X) Y = pairForm1 a X (Form1.cutOff P Y) := by
  classical
  simp only [pairForm1_apply', wpair_apply, Form1.cutOff, mul_ite, ite_mul, mul_zero, zero_mul]

/-- The cut to the bonds of `D` is symmetric (Supplement `prop:form-defect`). -/
theorem pairForm1_restrict [NeZero n] (b : ℂ) (D : Set (Site n)) (X Y : Form1 N n) :
    pairForm1 b (Form1.restrictOn (· ∈ D) X) Y =
      pairForm1 b X (Form1.restrictOn (· ∈ D) Y) := by
  rw [Form1.restrictOn_eq_cutOff, Form1.restrictOn_eq_cutOff, pairForm1_cutOff]

variable {h m k j : ℕ} (hj : j < k) (a : ℂ) (U : Config N (nn h m k j))
  (W : Config N (nn h m k (j + 1))) (D : Set (Site (nn h m k (j + 1))))
  (F A : Form1 N (nn h m k j))

local notation "b" => a * (2 * h + 1 : ℕ)
local notation "Q" => Qstep h m k j U
local notation "P" => Q2step h m k j U
local notation "Z" => interiorPlaq D (D1 b W (Q A))

/-- The boundary contribution in Supplement `prop:form-defect` as a coarse bond source.
The difference under `Ds2` vanishes on interior plaquettes. -/
def curlBoundary : Form1 N (nn h m k (j + 1)) :=
  Form1.restrictOn (· ∈ D)
    (Ds2 b W (D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z))

/-- Supplement `prop:form-defect`, the four terms of the curl part at any step.
The last two terms are paired with the test field after transposition. -/
theorem curlPart_eq :
    pair2 b (D1 b W (Form1.restrictOn (· ∈ D) (Q F)))
        (D1 b W (Form1.restrictOn (· ∈ D) (Q A))) -
      pair2 a (D1 a U F) (D1 a U A) =
    pair2 a (D1 a U F) (Q2stepT hj U (interiorPlaq D (P (D1 a U A))) - D1 a U A) +
    pair2 a (D1 a U F) (Q2stepT hj U (interiorPlaq D (D1 b W (Q A) - P (D1 a U A)))) +
    pairForm1 a F (QstepT h m k j U (Ds2 b W Z) - Ds2 a U (Q2stepT hj U Z)) +
    pairForm1 a F (QstepT h m k j U (curlBoundary a U W D A)) := by
  classical
  have hZ (μ ν : Fin 4) : Z ν μ = fun x ↦ -Z μ ν x :=
    interiorPlaq_swap D (D1_antisymm b W (Q A) μ ν)
  have hb (μ ν : Fin 4) (_ : μ ≠ ν) :
      (D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z) ν μ =
        fun x ↦ -(D1 b W (Form1.restrictOn (· ∈ D) (Q A)) - Z) μ ν x := by
    funext x
    simp only [Pi.sub_apply, D1_antisymm b W _ μ ν, hZ μ ν, neg_sub_neg, neg_sub]
  have hcut : pair2 b (D1 b W (Form1.restrictOn (· ∈ D) (Q F))) Z =
      pair2 b (D1 b W (Q F)) Z := by
    rw [pair2_interiorPlaq, interiorPlaq_D1_restrictOn, ← pair2_interiorPlaq]
  have hsub : interiorPlaq D (D1 b W (Q A) - P (D1 a U A)) =
      Z - interiorPlaq D (P (D1 a U A)) := by
    funext μ ν x
    simp only [interiorPlaq, Set.indicator_apply, Pi.sub_apply]
    split <;> simp
  rw [pair2_sub_right, pair2_comm a _ (Q2stepT _ _ _), pair2_Q2stepT,
    pair2_comm a _ (Q2stepT _ _ _), pair2_Q2stepT, hsub, pair2_sub_left,
    pairForm1_symm a F, pairForm1_curlRemainderT hj U W a (fun μ ν _ ↦ hZ μ ν),
    pairForm1_symm a F, pairForm1_QstepT, pairForm1_symm, curlBoundary,
    ← pairForm1_restrict, pairForm1_apply, ← pair2_D1 _ _ _ _ hb, pair2_sub_right, hcut,
    pair2_comm _ (D1 _ W (Q F))]
  have hr := pair2_sub_right b Z (D1 b W (Q F)) (P (D1 a U F))
  rw [show (fun μ ν y ↦ D1 b W (Q F) μ ν y - P (D1 a U F) μ ν y) =
    D1 b W (Q F) - P (D1 a U F) from rfl, hr]
  abel

/-- The spacing factor in the remainder estimate of Supplement `prop:form-defect`,
with the powers already divided by the reference spacing. -/
theorem curl_spacing_le {L : ℝ} (hL : 1 ≤ L) {i t : ℤ} (hi : i ≤ t + 1) :
    L ^ (-(t + 1)) * L ^ (i - t) ≤ L * L ^ (-i) := by
  have h₀ := (zero_lt_one.trans_le hL).ne'
  conv_rhs => lhs; rw [← zpow_one L]
  rw [← zpow_add₀ h₀, ← zpow_add₀ h₀]
  exact zpow_le_zpow_right₀ hL (by omega)

open BlockHolonomies AverageHolo RegularAverages RelativeAverage BlockPaths in
/-- Supplement `prop:form-defect`: the first source on the boundary shells and the
second source on all shells. Only the interior coarse plaquettes reading `x` enter. -/
theorem norm_curlSources_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)}, U.IsGaugeField → ∀ {W : Config N (nn h m k (j + 1))}
        (D : Set (Site (nn h m k (j + 1)))) {A : Form1 N (nn h m k j)} {μ ν : Fin 4}
        (x : Site (nn h m k j)) (a : ℂ) {ω M H : ℝ},
      μ ≠ ν → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ H → (∀ q, ‖gradU a U A q x‖ ≤ H) →
      (∀ y, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν x → PlaqIn D μ ν y →
        PlaqBoundHS U (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω ∧
        W μ y = avgM U (up h m k j y) μ h ∧ W ν y = avgM U (up h m k j y) ν h ∧
        (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
          z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖A ρ z‖ ≤ M) ∧
        ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
          ∀ q, ‖gradU a U A q z‖ ≤ H) →
      ‖(Q2stepT hj U (interiorPlaq D (Q2step h m k j U (D1 a U A))) - D1 a U A) μ ν x‖ ≤
        4 * H ∧
      ‖Q2stepT hj U (interiorPlaq D (D1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j U A) -
        Q2step h m k j U (D1 a U A))) μ ν x‖ ≤ C * ω * ‖a‖⁻¹ * M := by
  classical
  obtain ⟨c, C, hc, hC, hR⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U hU W D A μ ν x a ω M H hne hω hωc hM hH hx hbox
  have hd z (hz : ∀ q, ‖gradU a U A q z‖ ≤ H) : ‖D1 a U A μ ν z‖ ≤ 2 * H := by
    rw [D1_eq_gradU_sub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hz _) (hz _))
  constructor
  · refine (norm_sub_le _ _).trans ((add_le_add (show _ ≤ 2 * H from ?_) (hd x hx)).trans_eq
      (by ring))
    refine norm_Q2stepT_apply_le hj hU hne fun y hy ↦ ?_
    by_cases hi : PlaqIn D μ ν y
    · simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte]
      obtain ⟨_, _, _, _, hg⟩ := hbox y hy hi
      exact norm_Q2step_apply_le hU hne (by positivity) fun z hz ↦ hd z (hg z hz)
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, norm_zero]
    positivity
  · refine norm_Q2stepT_apply_le hj hU hne fun y hy ↦ ?_
    by_cases hi : PlaqIn D μ ν y
    · obtain ⟨hp, hμ, hν, hA, _⟩ := hbox y hy hi
      simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, Pi.sub_apply]
      exact hR hj hn hU a hne hω hωc hM hp hμ hν hA
    simp only [interiorPlaq, Set.indicator_apply, Set.mem_ofPred_eq, hi, ↓reduceIte, norm_zero]
    positivity

end MultiscaleAverages

end CoreLean
