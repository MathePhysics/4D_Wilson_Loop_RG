module

public import CoreLean.WilsonLoop.Core.CurlAverageTranspose
import CoreLean.LAGridExtend
import CoreLean.CriticalRegularArith
import CoreLean.RelativeAverageLevels
import CoreLean.WilsonLoop.Core.MultiscaleBridge

/-!
# The real plaquette term in the defect of the one-form operator

## Main definitions

* `hessBilCommPart` is the commutator summand of the polarised Hessian.
* `hessRealZ` is the two-form multiplying the curl of the test field in Core
  `eq:hessian-form`, after polarisation.
* `realSource1` and `realSource0` are the sources on the fine lattice.

## Main statements

* `hessBil_eq_realPart_add` separates the real term from the six commutators.
* `hessBil_realPart_defect_eq` gives the difference on two lattices for every test field.
* `hessBil_realPart_defect_on_eq` gives the gradient pairing for tests in the enlarged cube.
* `exists_realSourceOn_shell_bound` bounds the two sources down to the extra shell.

## Implementation notes

The pairings are complex bilinear. Only the estimates need unitary plaquettes.
The real part is taken on the plaquette matrix before multiplying by the curls.
For supported tests we set each source to zero wherever the corresponding test or
curl must vanish. This avoids imposing any smallness outside the enlarged cube.

## References

Core `def:hessian`, `eq:hessian-form`. Supplement `def:two-local-sequences`,
`lem:curl-average`, `lem:curvature-term`, `prop:form-defect`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths RegularAverages BlockHolonomies RelativeAverage AverageHolo
  ConcretePairing WilsonLoop Transports

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ## Polarisation on one lattice -/

/-- The real plaquette summand of the polarised Core `eq:hessian-form`. -/
def hessBilRealPart (a : ℂ) (U : Config N n) (F A : Form1 N n) : ℂ :=
  ∑ x, ∑ μ, ∑ ν, if μ < ν then
    a ^ 4 * ntr ((2 : ℂ)⁻¹ • (D1 a U F μ ν x * D1 a U A μ ν x +
      D1 a U A μ ν x * D1 a U F μ ν x) * (reW (plaq U μ ν x) - 1)) else 0

/-- The six commutators of Core `eq:hessian-form`, polarised before taking the trace. -/
def hessBilCommPart (a : ℂ) (U : Config N n) (F A : Form1 N n) : ℂ :=
  ∑ x, ∑ μ, ∑ ν, if μ < ν then Complex.I * a ^ 2 *
    ntr (commPBil (pexp F U μ ν x) (pexp A U μ ν x) * imW (plaq U μ ν x)) else 0

/-- The coefficient of the curl of the test field in Supplement `lem:curvature-term`.
The same formula works in both orientations since the real plaquette is invariant. -/
def hessRealZ (a : ℂ) (U : Config N n) (A : Form1 N n) : Form2 N n := fun μ ν x ↦
  (2 : ℂ)⁻¹ • (D1 a U A μ ν x * (reW (plaq U μ ν x) - 1) +
    (reW (plaq U μ ν x) - 1) * D1 a U A μ ν x)

variable (a : ℂ) (U : Config N n) (F A : Form1 N n)

/-- Reversing the plaquette negates the two-form of Supplement `lem:curvature-term`. -/
theorem hessRealZ_swap (μ ν : Fin 4) :
    hessRealZ a U A ν μ = fun x ↦ -hessRealZ a U A μ ν x := by
  funext x
  rw [hessRealZ, hessRealZ, plaq_swap, reW_inv, D1_antisymm a U A μ ν]
  simp only [neg_mul, mul_neg, ← neg_add, smul_neg]

omit [NeZero n] in
/-- The curl is the difference of the two forward gradient entries (Core `def:differences`). -/
theorem D1_eq_gradU_sub (μ ν : Fin 4) (x : Site n) :
    D1 a U A μ ν x = gradU a U A (μ, ν) x - gradU a U A (ν, μ) x := by
  rfl

omit [NeZero n] in
/-- The real plaquette coefficient has zero diagonal because the curl does. -/
@[simp] theorem hessRealZ_diag (μ : Fin 4) (x : Site n) : hessRealZ a U A μ μ x = 0 := by
  simp [hessRealZ, D1_eq_gradU_sub]

/-- Core `eq:hessian-form` for general matrix fields, keeping the imaginary term unprojected. -/
theorem hessBil_eq_realPart_add :
    hessBil a F A U = hessBilRealPart a U F A + hessBilCommPart a U F A := by
  simp only [hessBil, hessTermBil, hessBilRealPart, hessBilCommPart, ← sum_add_distrib]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs <;> simp

/-- Cyclicity in Supplement `lem:curvature-term`. Each plane occurs once in `pair2`. -/
theorem hessBilRealPart_eq_pair2 :
    hessBilRealPart a U F A = pair2 a (hessRealZ a U A) (D1 a U F) := by
  have cyc (X Y R : Mat) :
      ntr ((2 : ℂ)⁻¹ • (X * Y + Y * X) * R) = ntr ((2 : ℂ)⁻¹ • (Y * R + R * Y) * X) := by
    simp only [smul_mul_assoc, ntr_smul, add_mul, ntr_add']
    rw [mul_assoc X Y, ntr_mul_comm X, ntr_mul_comm (Y * X), mul_assoc R]
  rw [hessBilRealPart, sum_comm, pair2]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · simp only [pair0, hessRealZ, cyc]
  · simp

/-- At the identity configuration the real plaquette term vanishes for every pair of fields. -/
@[simp] theorem hessBilRealPart_one : hessBilRealPart a 1 F A = 0 := by
  have e : reW (1 : GLN) = 1 := by
    rw [reW, _root_.inv_one, Units.val_one]
    module
  simp [hessBilRealPart, plaq_one, e, ntr]

/-- The gradient pairing of Supplement `lem:curvature-term` for an antisymmetric source.
The two orders of the indices supply the two forward differences in the curl. -/
theorem pair2_eq_sum_gradU {Z : Form2 N n} (hZ : ∀ μ ν, Z ν μ = fun x ↦ -Z μ ν x) :
    pair2 a Z (D1 a U F) = ∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (Z μ ν) := by
  let f (μ ν : Fin 4) := pair0 a (gradU a U F (μ, ν)) (Z μ ν)
  have split (μ ν : Fin 4) : f μ ν = (if μ < ν then f μ ν else 0) +
      (if ν < μ then f μ ν else 0) := by
    rcases lt_trichotomy μ ν with h | rfl | h
    · simp [h, h.asymm]
    · have hd : f μ μ = 0 := by
        apply neg_eq_self.mp
        unfold f
        rw [← pair0_neg_right, ← hZ μ μ]
      simp [hd]
    · simp [h, h.asymm]
  change _ = ∑ μ, ∑ ν, f μ ν
  rw [pair2_comm, pair2]
  conv_rhs => enter [2, μ, 2, ν]; rw [split]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun μ ν ↦ if ν < μ then f μ ν else 0)]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [funext (D1_eq_gradU_sub a U F μ ν), pair0_sub_left]
    simp only [f, hZ μ ν, pair0_neg_right, sub_eq_add_neg]
  · rw [add_zero]

/-- The quadratic cancellation of Supplement `lem:curvature-term` before taking the trace. -/
theorem one_sub_reW_eq_half_smul {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    1 - reW W = (1 / 2 : ℂ) • (((W : Mat) - 1)ᴴ * ((W : Mat) - 1)) := by
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, ← inv_coe_unitary hW, sub_mul,
    mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, one_mul, reW]
  module

/-- The real plaquette gains two powers of the plaquette bound (Supplement
`lem:curvature-term`). Here the input bound is in the normalised Hilbert–Schmidt norm. -/
theorem norm_hessRealZ_le (hU : U.IsGaugeField) {μ ν : Fin 4} {x : Site n} {ω : ℝ}
    (hP : hs ((plaq U μ ν x : Mat) - 1) ≤ ω) :
    ‖hessRealZ a U A μ ν x‖ ≤ (Real.sqrt N * ω) ^ 2 / 2 * ‖D1 a U A μ ν x‖ := by
  have h : ‖(plaq U μ ν x : Mat) - 1‖ ≤ Real.sqrt N * ω :=
    (opNorm_le_sqrt_mul_hs _).trans (by gcongr)
  have hR : ‖reW (plaq U μ ν x) - 1‖ ≤ (Real.sqrt N * ω) ^ 2 / 2 := by
    rw [norm_sub_rev, one_sub_reW_eq_half_smul (plaq_mem_unitary hU μ ν x), norm_smul,
      show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose, ← sq, one_div, inv_mul_eq_div]
    gcongr
  rw [hessRealZ, norm_smul, norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))) (by positivity : (0 : ℝ) ≤ 2⁻¹)).trans ?_
  rw [mul_comm ‖D1 a U A μ ν x‖, ← two_mul, inv_mul_cancel_left₀ two_ne_zero]
  gcongr

namespace MultiscaleAverages

variable {h m k j : ℕ} (hj : j < k) (V : Config N (nn h m k j))
  (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))

/-- The first-order source of the real term in Supplement `lem:curvature-term`. -/
def realSource1 (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) : Form2 N (nn h m k j) :=
  Q2stepT hj V (hessRealZ (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B)) - hessRealZ a V B

/-- The zeroth-order source in Supplement `lem:curvature-term`, the transposed curl remainder. -/
def realSource0 (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) : Form1 N (nn h m k j) :=
  QstepT h m k j V (Ds2 (a * (2 * h + 1 : ℕ)) V'
    (hessRealZ (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B))) -
  Ds2 a V (Q2stepT hj V (hessRealZ (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B)))

/-- Both terms in the curl source of Supplement `lem:curvature-term` are antisymmetric. -/
theorem realSource1_swap (μ ν : Fin 4) :
    realSource1 hj a V V' B ν μ = fun x ↦ -realSource1 hj a V V' B μ ν x := by
  funext x
  simp only [realSource1, Pi.sub_apply, Q2stepT_swap hj V (hessRealZ_swap _ _ _ μ ν),
    hessRealZ_swap a V B μ ν, neg_sub_neg, neg_sub]

/-- The transposed average and the fine coefficient both vanish on the diagonal. -/
@[simp] theorem realSource1_diag (μ : Fin 4) (x : Site (nn h m k j)) :
    realSource1 hj a V V' B μ μ x = 0 := by
  simp [realSource1, Q2stepT, Ad]

/-- **Supplement `lem:curvature-term`, real summand.** The sources depend only on `B`.
No gauge, support or Lie-algebra assumption enters the identity. -/
theorem hessBil_realPart_defect_eq (T : Form1 N (nn h m k j)) :
    hessBilRealPart (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V T) (Qstep h m k j V B) -
      hessBilRealPart a V T B =
    pair2 a (realSource1 hj a V V' B) (D1 a V T) + pair1 a (realSource0 hj a V V' B) T := by
  rw [hessBilRealPart_eq_pair2, hessBilRealPart_eq_pair2, realSource1, pair2_sub_left,
    pair2_Q2stepT, realSource0, ← pairForm1_apply, pairForm1_curlRemainderT hj V V' a
      (fun μ ν _ ↦ hessRealZ_swap _ _ _ μ ν)]
  change _ = _ + pair2 _ _ (D1 _ V' (Qstep h m k j V T) - Q2step h m k j V (D1 a V T))
  rw [pair2_sub_right]
  abel

/-! ## Restriction to the enlarged cube -/

/-- Every coarse plaquette box with property `P` lies in `Ω` (Supplement `lem:curvature-term`).
We use containment of a bond for the test and containment of a plaquette for its curl. -/
def PlaqBoxesIn (h m k j : ℕ) (Ω : Set (Site (nn h m k j)))
    (P : Set (Site (nn h m k j)) → Prop) : Prop :=
  ∀ κ ν y, κ ≠ ν → P (boxR (up h m k j y) (loD h) (hiD h κ ν)) →
    boxR (up h m k j y) (loD h) (hiD h κ ν) ⊆ Ω

variable (Ω : Set (Site (nn h m k j)))

open scoped Classical in
/-- The curl source on the plaquettes visible to tests supported as in
Supplement `lem:curvature-term`, extended by zero. -/
def realSource1On (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) : Form2 N (nn h m k j) := fun μ ν s ↦
  if PlaqBoxesIn h m k j Ω (fun R ↦ PlaqIn R μ ν s) then realSource1 hj a V V' B μ ν s else 0

open scoped Classical in
/-- The zeroth-order source restricted to the test bonds of Supplement `lem:curvature-term`. -/
def realSource0On (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) : Form1 N (nn h m k j) := fun μ s ↦
  if PlaqBoxesIn h m k j Ω (fun R ↦ s ∈ R ∧ s + unit _ μ ∈ R) then
    realSource0 hj a V V' B μ s else 0

/-- The plaquette restriction in Supplement `lem:curvature-term` preserves antisymmetry. -/
theorem realSource1On_swap (μ ν : Fin 4) :
    realSource1On hj a V V' B Ω ν μ = fun x ↦ -realSource1On hj a V V' B Ω μ ν x := by
  funext x
  have e : (fun R ↦ PlaqIn R ν μ x) = (fun R ↦ PlaqIn R μ ν x) :=
    funext fun _ ↦ propext plaqIn_comm
  unfold realSource1On
  rw [e, realSource1_swap a hj V V' B μ ν]
  split <;> simp

/-- **Supplement `lem:curvature-term`, real summand in gradient form.** The same two
sources work for every test supported on bonds whose boxes lie in the enlarged cube `Ω`.
The input `B` may be arbitrary. -/
theorem hessBil_realPart_defect_on_eq (T : Form1 N (nn h m k j))
    (hT : ∀ μ s, T μ s ≠ 0 → PlaqBoxesIn h m k j Ω (fun R ↦ s ∈ R ∧ s + unit _ μ ∈ R)) :
    hessBilRealPart (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V T) (Qstep h m k j V B) -
      hessBilRealPart a V T B =
    (∑ μ, ∑ ν, pair0 a (gradU a V T (μ, ν)) (realSource1On hj a V V' B Ω μ ν)) +
      pair1 a T (realSource0On hj a V V' B Ω) := by
  have hD (μ ν s) (hd : D1 a V T μ ν s ≠ 0) :
      PlaqBoxesIn h m k j Ω (fun R ↦ PlaqIn R μ ν s) := by
    intro κ τ y hκ hp
    by_contra hout
    have hz (ρ z) (hz : z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ))
        (hz' : z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ τ)) : T ρ z = 0 :=
      Classical.byContradiction fun ht ↦ hout (hT ρ z ht κ τ y hκ ⟨hz, hz'⟩)
    exact hd (D1_eq_zero_of_plaqIn a V hp hz)
  rw [hessBil_realPart_defect_eq a hj,
    ← pair2_eq_sum_gradU a V T (realSource1On_swap a hj V V' B Ω),
    ← pairForm1_apply, pairForm1_symm, pairForm1_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold pair2 pair0
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · refine sum_congr rfl fun s _ ↦ ?_
      by_cases h : D1 a V T μ ν s = 0
      · simp [h]
      · simp only [realSource1On, ite_eq_left (hD μ ν s h)]
    · rfl
  · unfold pair1 pair0
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun s _ ↦ ?_
    by_cases h : T μ s = 0
    · simp [h]
    · simp only [realSource0On, ite_eq_left (hT μ s h)]

/-! ## Component estimates -/

/-- The average in Supplement `eq:two-form-average` does not increase the local supremum. -/
theorem norm_Q2step_apply_le {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    {Z : Form2 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))} {M : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z → ‖Z μ ν z‖ ≤ M) :
    ‖Q2step h m k j V Z μ ν y‖ ≤ M := by
  rw [Q2step_apply, norm_smul, norm_inv, norm_pow, Complex.norm_natCast,
    inv_mul_le_iff₀ (by positivity)]
  exact norm_meanTransport_le (G := RetainedUnit.unitaryGauge) hV hμν (offP_inM h) hM hZ

/-- Two sites in one plaquette box are within `2L - 1` fine steps (Supplement `prop:form-defect`,
`lem:curvature-term`). -/
theorem dinf_le_four_mul_add_one_of_mem_plaqBox {y z s : Site n} {μ ν : Fin 4}
    (hz : z ∈ boxR y (loD h) (hiD h μ ν)) (hs : s ∈ boxR y (loD h) (hiD h μ ν)) :
    Blocks.dinf z s ≤ 4 * h + 1 := by
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨w, hw, rfl⟩ := hs
  refine GridMaps.dinf_ofs_le' _ fun σ ↦ ?_
  have := inD_range hv σ
  have := inD_range hw σ
  rw [abs_le]
  omega

/-- Two sites in one plaquette box are within `2a₀` in Supplement `lem:curvature-term`. -/
theorem dinf_le_of_mem_plaqBox {y z s : Site n} {μ ν : Fin 4}
    (hz : z ∈ boxR y (loD h) (hiD h μ ν)) (hs : s ∈ boxR y (loD h) (hiD h μ ν)) :
    Blocks.dinf z s ≤ 2 * (2 * h + 1) :=
  (dinf_le_four_mul_add_one_of_mem_plaqBox hz hs).trans (by omega)

omit [NeZero n] in
private theorem norm_curl_le {U : Config N n} {A : Form1 N n} {x : Site n} {P : ℝ}
    (hA : ∀ q, ‖gradU a U A q x‖ ≤ P) (μ ν : Fin 4) : ‖D1 a U A μ ν x‖ ≤ 2 * P := by
  rw [D1_eq_gradU_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hA (μ, ν)) (hA (ν, μ)))

/-- The coarse real coefficient of Supplement `lem:curvature-term` on one box.
`M` bounds the bond values and `P` bounds the gradient at the first corners. -/
theorem exists_norm_hessRealZ_Qstep_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)}, V.IsGaugeField → ∀ {V' : Config N (nn h m k (j + 1))},
      V'.IsGaugeField → ∀ {B : Form1 N (nn h m k j)} {μ ν : Fin 4}
        {y : Site (nn h m k (j + 1))} (a : ℂ) {ω ω' M P : ℝ},
      μ ≠ ν → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ P →
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω →
      V' μ y = avgM V (up h m k j y) μ h → V' ν y = avgM V (up h m k j y) ν h →
      hs ((plaq V' μ ν y).val - 1) ≤ ω' →
      (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖B ρ z‖ ≤ M) →
      (∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h μ ν)) μ ν z →
        ∀ q, ‖gradU a V B q z‖ ≤ P) →
      ‖hessRealZ (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B) μ ν y‖ ≤
        (Real.sqrt N * ω') ^ 2 / 2 * (C * ω * ‖a‖⁻¹ * M + 2 * P) := by
  obtain ⟨c, C, hc, hC, hR⟩ := exists_norm_D1_Qstep_sub_Q2step_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn V hV V' hV' B μ ν y a ω ω' M P hμν hω hωc hM hP hp eμ eν hp' hB hd
  refine (norm_hessRealZ_le _ _ _ hV' hp').trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (norm_le_norm_sub_add _ (Q2step h m k j V (D1 a V B) μ ν y)).trans (add_le_add
    (hR hj hn hV a hμν hω hωc hM hp eμ eν hB) ?_)
  exact norm_Q2step_apply_le hV hμν (by positivity) fun z hz ↦ norm_curl_le a (hd z hz) μ ν

/-- The local inputs of Supplement `lem:curvature-term` at a fine site `s`. In each plane
only the at most four readers of `s` matter. The two coarse bonds at the first corner
must agree with the average, and the coarse plaquette must have size at most `ω'`.
For Supplement `def:two-local-sequences`(iii), Core `prop:regular-averages` gives
`ω' = 2L²ω` by `regular_averages_i` (see `exists_realPlaquetteBounds_of_Mcfg`). -/
def RealPlaquetteBounds (s : Site (nn h m k j)) (ω' : ℝ) : Prop :=
  ∀ κ ν y, κ ≠ ν → y ∈ plaqReaders hj s κ ν →
    s ∈ boxR (up h m k j y) (loD h) (hiD h κ ν) →
    boxR (up h m k j y) (loD h) (hiD h κ ν) ⊆ Ω →
    V' κ y = avgM V (up h m k j y) κ h ∧ V' ν y = avgM V (up h m k j y) ν h ∧
      hs ((plaq V' κ ν y).val - 1) ≤ ω'

/-- **The coarse plaquette is the plaquette of the average** (Core `prop:regular-averages`, in the
setting of Supplement `def:two-local-sequences`(iii)): if the coarse bonds agree with the average
where both endpoint blocks lie in `Ω`, then at a coarse plaquette whose box lies in `Ω` the two
bonds at its first corner are the averages and the plaquette is `plaqAvg`, the plaquette of the
chart average. The threshold depends only on `N, L`. -/
theorem exists_plaq_eq_plaqAvg_of_Mcfg (N h : ℕ) [NeZero N] :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))}, V.IsGaugeField →
    ∀ {ω : ℝ} {Ω : Set (Site (nn h m k j))}, 0 ≤ ω → ω ≤ c → PlaqBoundHS V Ω ω →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    ∀ μ ν y, μ ≠ ν → boxR (up h m k j y) (loD h) (hiD h μ ν) ⊆ Ω →
      V' μ y = avgM V (up h m k j y) μ h ∧ V' ν y = avgM V (up h m k j y) ν h ∧
      plaq V' μ ν y = plaqAvg RetainedUnit.unitaryGauge V (up h m k j y) μ ν (2 * h + 1) (offP h)
        (ordG h) := by
  let G := RetainedUnit.unitaryGauge (N := N)
  have hG : IsClosed G.mats := RetainedUnit.unitaryGauge_isClosed
  choose d hd hchart using fun ρ : Fin 4 ↦ avgM_eq_avgB G hG h ρ
  refine ⟨univ.inf' univ_nonempty d, (lt_inf'_iff _).2 fun ρ _ ↦ hd ρ, ?_⟩
  intro m k j hj hn V V' hV ω Ω hω hdω hP hM μ ν y hμν hbox
  have edge (ρ z) (h₀ : RegB (up h m k j z) h ⊆ Ω)
      (h₁ : RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω) :
      V' ρ z = avgM V (up h m k j z) ρ h ∧
      V' ρ z = avgB G V (up h m k j z) ρ (2 * h + 1) (offP h) (ordG h) := by
    have e : V' ρ z = avgM V (up h m k j z) ρ h := by
      rw [hM ρ z h₀ h₁, Mcfg, avgM_eq_avgG]
      push_cast
      rfl
    refine ⟨e, e.trans (hchart ρ V hV hn _ ω hω (hdω.trans (inf'_le _ (mem_univ ρ))) ?_)⟩
    intro κ τ x hx
    rw [← cPlus_up hj] at h₁
    exact hP κ τ x (hx.mono fun _ hz ↦ mem_of_inBox h₀ h₁
      (bm_or_bp_of_mem_boxR (by omega) hz))
  obtain ⟨h₀, hμ, hν, hμν'⟩ := regB_corners_subset_boxR hj hμν y
  have eμ := edge μ y (h₀.trans hbox) (hμ.trans hbox)
  have eν := edge ν y (h₀.trans hbox) (hν.trans hbox)
  refine ⟨eμ.1, eν.1, ?_⟩
  rw [plaq_eq, eμ.2, eν.2, (edge ν _ (hμ.trans hbox) (hμν'.trans hbox)).2,
    (edge μ _ (hν.trans hbox) (by rw [add_right_comm]; exact hμν'.trans hbox)).2,
    ← cPlus_up hj, ← cPlus_up hj]
  rfl

/-- **Core `prop:regular-averages`(i) on the readers of a site.** In the setting of
Supplement `def:two-local-sequences`(iii) it suffices that the coarse bonds agree with
the average where both endpoint blocks lie in `Ω`. The threshold depends only on `N, L`. -/
theorem exists_realPlaquetteBounds_of_Mcfg (N h : ℕ) [NeZero N] :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))}, V.IsGaugeField →
    ∀ {ω : ℝ} {Ω : Set (Site (nn h m k j))}, 0 ≤ ω → ω ≤ c → PlaqBoundHS V Ω ω →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    ∀ s, RealPlaquetteBounds hj V V' Ω s (2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 * ω) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  let G := RetainedUnit.unitaryGauge (N := N)
  have hG : IsClosed G.mats := RetainedUnit.unitaryGauge_isClosed
  obtain ⟨c, hc, hreg⟩ := regular_averages_i_G G hG (NeZero.pos N)
  obtain ⟨d, hd, hplaq⟩ := exists_plaq_eq_plaqAvg_of_Mcfg N h
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨min d (min (c / L ^ 2) (1 / (2 ^ 27 * N * L ^ 2))), by positivity, ?_⟩
  intro m k j hj hn V V' hV ω Ω hω hsmall hP hM s μ ν y hμν _ _ hbox
  simp only [le_min_iff] at hsmall
  obtain ⟨hdω, hcω, hq⟩ := hsmall
  obtain ⟨eμ, eν, ep⟩ := hplaq hj hn hV hω hdω hP hM μ ν y hμν hbox
  refine ⟨eμ, eν, ?_⟩
  rw [ep]
  obtain ⟨ha, hb⟩ := hreg V hV h hn _ μ ν hμν ω hω ((le_div_iff₀ (by positivity)).1 hcω)
    fun ρ σ z hz ↦ hP ρ σ z (hz.mono hbox)
  rw [mul_assoc]
  exact (ha.trans (add_le_add hb le_rfl)).trans (CriticalRegularArith.average_plaquettes
    hω ((le_div_iff₀' (by positivity)).1 hq))

/-- The two component estimates before collecting constants in Supplement `lem:curvature-term`.
Both transpose bounds read only boxes containing the queried site. The forward
estimate reads the same box, so a radius of `2L - 1` fine steps suffices here. -/
theorem exists_norm_realSourceOn_le (N h : ℕ) :
    ∃ c C D : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ D ∧
    ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a : ℂ} {ω ω' M P : ℝ} {Ω : Set (Site (nn h m k j))} {s : Site (nn h m k j)}
      {B : Form1 N (nn h m k j)}, a ≠ 0 → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ P →
    PlaqBoundHS V Ω ω → RealPlaquetteBounds hj V V' Ω s ω' →
    (∀ ρ z, Blocks.dinf z s ≤ 4 * h + 1 → ‖B ρ z‖ ≤ M) →
    (∀ q z, Blocks.dinf z s ≤ 4 * h + 1 → ‖gradU a V B q z‖ ≤ P) →
    ∀ μ ν, ‖realSource1On hj a V V' B Ω μ ν s‖ ≤
        (Real.sqrt N * ω') ^ 2 / 2 * (C * ω * ‖a‖⁻¹ * M + 2 * P) +
        (Real.sqrt N * ω) ^ 2 / 2 * (2 * P) ∧
      ‖realSource0On hj a V V' B Ω ν s‖ ≤ D * ω * ‖a‖⁻¹ *
        ((Real.sqrt N * ω') ^ 2 / 2 * (C * ω * ‖a‖⁻¹ * M + 2 * P)) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_hessRealZ_Qstep_le N h
  obtain ⟨d, D, hd, hD, R⟩ := exists_norm_QstepT_Ds2_sub_Ds2_Q2stepT_le N h
  refine ⟨min c d, C, 24 * N * (2 * h + 1 : ℕ) ^ 4 * D, lt_min hc hd, hC, by positivity, ?_⟩
  intro m k j hj hn V V' hV hV' a ω ω' M P Ω s B ha hω hsmall hM hP hp hb hB hg μ ν
  obtain ⟨hωc, hωd⟩ := le_min_iff.mp hsmall
  let Z := hessRealZ (a * (2 * h + 1 : ℕ)) V' (Qstep h m k j V B)
  let E := (Real.sqrt N * ω') ^ 2 / 2 * (C * ω * ‖a‖⁻¹ * M + 2 * P)
  have hE : 0 ≤ E := by unfold E; positivity
  have key (κ τ y) (hne : κ ≠ τ) (hs : s ∈ boxR (up h m k j y) (loD h) (hiD h κ τ))
      (hsub : boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω) :
      PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ τ)) ω ∧
      V' κ y = avgM V (up h m k j y) κ h ∧ V' τ y = avgM V (up h m k j y) τ h ∧
      ‖Z κ τ y‖ ≤ E := by
    obtain ⟨eκ, eτ, hq⟩ := hb κ τ y hne (mem_plaqReaders hj hne hs) hs hsub
    have hf : PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ τ)) ω :=
      fun ρ σ z hz ↦ hp ρ σ z (hz.mono hsub)
    exact ⟨hf, eκ, eτ, H hj hn hV hV' a hne hω hωc hM hP hf eκ eτ hq
      (fun ρ z hz _ ↦ hB ρ z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hs))
      (fun z hz q ↦ hg q z (dinf_le_four_mul_add_one_of_mem_plaqBox hz.1 hs))⟩
  constructor
  · unfold realSource1On
    split_ifs with hin
    · rcases eq_or_ne μ ν with rfl | hne
      · rw [realSource1_diag, norm_zero]
        positivity
      obtain ⟨x, hx⟩ := exists_eq_ofs_blockIndex hj s
      have hbox := plaqIn_translate (y₀ := up h m k j (blockIndex hj s)) hne (offP_inM h x)
        (Nat.succ_pos _) (Nat.succ_pos _)
      simp only [zero_smul, add_zero, ← hx] at hbox
      have hΩ := hbox.mono (hin μ ν _ hne hbox)
      refine (norm_sub_le (Q2stepT hj V Z μ ν s) (hessRealZ a V B μ ν s)).trans (add_le_add
        (norm_Q2stepT_apply_le hj hV hne fun y hy ↦
          (key μ ν y hne hy.1 (hin μ ν y hne hy)).2.2.2) ?_)
      refine (norm_hessRealZ_le _ _ _ hV (hp μ ν s hΩ)).trans
        (mul_le_mul_of_nonneg_left (norm_curl_le a (fun q ↦ hg q s ?_) μ ν) (by positivity))
      rw [RetainedUnit.dinf_self_zero]
      exact Nat.zero_le _
    · rw [norm_zero]
      positivity
  · unfold realSource0On
    split_ifs with hin
    · exact R hj hn hV (V' := V') (Z := Z) ha hω hωd hE
        (fun κ τ _ ↦ hessRealZ_swap _ _ _ κ τ) fun κ τ y hlt hs ht ↦
          key κ τ y hlt.ne hs (hin κ τ y hlt.ne ⟨hs, ht⟩)
    · rw [norm_zero]
      positivity

/-! ## Collection at the shell spacing -/

private theorem collect_real_bounds {r K C D L ω a ℓ M P t u x : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hL : 0 ≤ L) (hω : 0 ≤ ω) (ha : 0 < a)
    (hℓ : 0 < ℓ) (hM : 0 ≤ M) (hP : 0 ≤ P) (hx : 0 ≤ x)
    (hscale : ω ^ 2 ≤ 6 * x) (hsmall : ℓ * (ω * a⁻¹) ≤ 6 * L)
    (ht : t ≤ (r * (K * ω)) ^ 2 / 2 * (C * ω * a⁻¹ * M + 2 * P) + (r * ω) ^ 2 / 2 * (2 * P))
    (hu : u ≤ D * ω * a⁻¹ * ((r * (K * ω)) ^ 2 / 2 * (C * ω * a⁻¹ * M + 2 * P))) :
    t + ℓ * u ≤ ((1 + D * (6 * L)) * (3 * (r * K) ^ 2 * (C * (6 * L) + 2)) + 6 * r ^ 2) *
      x * (P + ℓ⁻¹ * M) := by
  let G := P + ℓ⁻¹ * M
  have hG : 0 ≤ G := by unfold G; positivity
  have hPG : P ≤ G := le_add_of_nonneg_right (by positivity)
  have hb : C * ω * a⁻¹ * M + 2 * P ≤ (C * (6 * L) + 2) * G := by
    rw [add_mul]
    refine add_le_add ?_ (by gcongr)
    calc
      _ = C * (ℓ * (ω * a⁻¹)) * (ℓ⁻¹ * M) := by field_simp
      _ ≤ C * (6 * L) * G := by gcongr; exact le_add_of_nonneg_left hP
  have he : (r * (K * ω)) ^ 2 / 2 * (C * ω * a⁻¹ * M + 2 * P) ≤
      3 * (r * K) ^ 2 * (C * (6 * L) + 2) * x * G := by
    rw [← mul_assoc r, mul_pow]
    refine (mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hscale (sq_nonneg (r * K))) (by norm_num : (0 : ℝ) ≤ 2))
        hb (by positivity) (by positivity)).trans_eq ?_
    ring
  have hf : (r * ω) ^ 2 / 2 * (2 * P) ≤ 6 * r ^ 2 * x * G := by
    rw [mul_pow]
    calc
      _ ≤ (r ^ 2 * (6 * x)) / 2 * (2 * G) := by gcongr
      _ = _ := by ring
  have hd : ℓ * (D * ω * a⁻¹) ≤ D * (6 * L) := by
    rw [mul_assoc D, mul_left_comm]
    gcongr
  have hu' := mul_le_mul_of_nonneg_left hu hℓ.le
  rw [← mul_assoc] at hu'
  refine (add_le_add (ht.trans (add_le_add he hf))
    (hu'.trans (mul_le_mul hd he (by positivity) (by positivity)))).trans_eq ?_
  change _ = _ * x * G
  ring

private theorem shell_size (hh : 1 ≤ h) (hm : 2 ≤ m + (k - j)) : 4 * h + 4 ≤ nn h m k j := by
  exact le_trans (show 4 * h + 4 ≤ 2 * (2 * h + 1) ^ 2 by nlinarith)
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) hm))

/-- **Supplement `lem:curvature-term`, the real part at a bond.** For a fixed coarse
plaquette factor `K` (of order `L²` in the proof), the threshold and constant depend only
on `N, L, K`. The variable `J` is the shared spacing `a_j`, and `a` is the extra fine
spacing. The local upper bounds `M, P` may be taken to be the suprema within `2L - 1`
fine steps, less than the radius `4a₀` of the source.
The shell range includes `ℓ = a`. -/
theorem exists_realSourceOn_shell_bound_of_bounds (N h : ℕ) (K : ℝ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 2 ≤ m + (k - j) →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a J ℓ α M P : ℝ} {Ω : Set (Site (nn h m k j))} {s : Site (nn h m k j)}
      {B : Form1 N (nn h m k j)}, 0 < a → a ≤ J → a ≤ ℓ → ℓ ≤ (2 * h + 1 : ℕ) * J →
    0 ≤ α → α ≤ c → 0 ≤ M → 0 ≤ P →
    PlaqBoundHS V Ω (6 * α * (a / J) ^ 2) →
    RealPlaquetteBounds hj V V' Ω s (K * (6 * α * (a / J) ^ 2)) →
    (∀ ρ z, Blocks.dinf z s ≤ 4 * h + 1 → ‖B ρ z‖ ≤ M) →
    (∀ q z, Blocks.dinf z s ≤ 4 * h + 1 → ‖gradU a V B q z‖ ≤ P) →
    ∀ μ ν, ‖realSource1On hj a V V' B Ω μ ν s‖ + ℓ * ‖realSource0On hj a V V' B Ω ν s‖ ≤
      C * (α * ((2 * h + 1 : ℕ) * a * ℓ / J ^ 2)) * (P + ℓ⁻¹ * M) := by
  obtain ⟨c, C, D, hc, hC, hD, H⟩ := exists_norm_realSourceOn_le N h
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 1 ≤ L := by unfold L; exact_mod_cast Nat.succ_pos (2 * h)
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  refine ⟨min c 1 / 6, (1 + D * (6 * L)) * (3 * (Real.sqrt N * K) ^ 2 *
    (C * (6 * L) + 2)) + 6 * Real.sqrt N ^ 2, by positivity, by positivity, ?_⟩
  intro m k j hj hm V V' hV hV' a J ℓ α M P Ω s B ha haJ haℓ hℓJ hα hαc hM hP hp hb hB hg μ ν
  have hn := shell_size hh hm
  have hJ := ha.trans_le haJ
  have hℓ := ha.trans_le haℓ
  let ω := 6 * α * (a / J) ^ 2
  have hω : 0 ≤ ω := by unfold ω; positivity
  have hωc : ω ≤ min c 1 := by
    refine (mul_le_of_le_one_right (by positivity : 0 ≤ 6 * α)
      (pow_le_one₀ (by positivity) ((div_le_one hJ).2 haJ))).trans ?_
    linarith
  have hscale : ω ^ 2 ≤ 6 * (α * (L * a * ℓ / J ^ 2)) := by
    rw [sq]
    refine (mul_le_of_le_one_right hω (hωc.trans (min_le_right _ _))).trans ?_
    calc
      ω = 6 * (α * (1 * a * a / J ^ 2)) := by unfold ω; rw [div_pow]; ring
      _ ≤ _ := by gcongr
  have hsmall : ℓ * (ω * a⁻¹) ≤ 6 * L := by
    calc
      _ = 6 * α * (ℓ / J) * (a / J) := by unfold ω; field_simp
      _ ≤ 6 * 1 * L * 1 := by
        have hα₁ : α ≤ 1 := by linarith [min_le_right c (1 : ℝ)]
        gcongr
        · exact (div_le_iff₀ hJ).2 hℓJ
        · exact (div_le_one hJ).2 haJ
      _ = _ := by ring
  have bounds := H hj hn hV hV' (a := a) (B := B) (by exact_mod_cast ha.ne') hω
    (hωc.trans (min_le_left _ _)) hM hP hp hb
    hB hg μ ν
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le] at bounds
  exact collect_real_bounds hC hD hL₀ hω ha hℓ hM hP (by positivity) hscale hsmall
    bounds.1 bounds.2

/-- **Supplement `lem:curvature-term`, real part including the extra shell `ℓ = a`.**
Core `prop:regular-averages` supplies the coarse plaquette bound, so the threshold
and constant depend only on `N, L`. The upper bounds `M, P` are local to a radius
of `2L - 1` fine steps, less than the `4a₀` of the source. -/
theorem exists_realSourceOn_shell_bound (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 2 ≤ m + (k - j) →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a J ℓ α M P : ℝ} {Ω : Set (Site (nn h m k j))} {s : Site (nn h m k j)}
      {B : Form1 N (nn h m k j)}, 0 < a → a ≤ J → a ≤ ℓ → ℓ ≤ (2 * h + 1 : ℕ) * J →
    0 ≤ α → α ≤ c → 0 ≤ M → 0 ≤ P →
    PlaqBoundHS V Ω (6 * α * (a / J) ^ 2) →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    (∀ ρ z, Blocks.dinf z s ≤ 4 * h + 1 → ‖B ρ z‖ ≤ M) →
    (∀ q z, Blocks.dinf z s ≤ 4 * h + 1 → ‖gradU a V B q z‖ ≤ P) →
    ∀ μ ν, ‖realSource1On hj a V V' B Ω μ ν s‖ + ℓ * ‖realSource0On hj a V V' B Ω ν s‖ ≤
      C * (α * ((2 * h + 1 : ℕ) * a * ℓ / J ^ 2)) * (P + ℓ⁻¹ * M) := by
  obtain ⟨d, hd, hreg⟩ := exists_realPlaquetteBounds_of_Mcfg N h
  obtain ⟨c, C, hc, hC, H⟩ :=
    exists_realSourceOn_shell_bound_of_bounds N h (2 * ((2 * h + 1 : ℕ) : ℝ) ^ 2) hh
  refine ⟨min c (d / 6), C, by positivity, hC, ?_⟩
  intro m k j hj hm V V' hV hV' a J ℓ α M P Ω s B ha haJ haℓ hℓJ hα hαc hM hP hp he
  obtain ⟨hcα, hdα⟩ := le_min_iff.mp hαc
  have hJ := ha.trans_le haJ
  have hω : 6 * α * (a / J) ^ 2 ≤ d :=
    (mul_le_of_le_one_right (by positivity : 0 ≤ 6 * α)
      (pow_le_one₀ (by positivity) ((div_le_one hJ).2 haJ))).trans
        ((le_div_iff₀' (by norm_num)).1 hdα)
  exact H hj hm hV hV' ha haJ haℓ hℓJ hα hcα hM hP hp
    (hreg hj (shell_size hh hm) hV (by positivity) hω hp he s)

end MultiscaleAverages

end CoreLean
