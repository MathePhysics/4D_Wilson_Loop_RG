module

public import CoreLean.WilsonLoop.Core.BackgroundFieldAnalytic
public import CoreLean.WilsonLoop.Core.FieldComplexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormDual
public import CoreLean.WilsonLoop.GaugeGroup.LieComplexification

/-!
# Variations of a field in Euclidean coordinates on a set of bonds

In Core `prop:free-data` the variation of the field is `x + y`, where `x` has values in `𝔤ᶜ` on the
bonds of `𝖻_Λ` which are not in `𝗀_Λ` and is measured in the `ℓ²` norm, and `y` has values in `𝔤ᶜ`
on the outer bonds and is measured in the supremum norm. This file defines this sum for two
disjoint finite sets of bonds.

## Main definitions

* `GaugeGroup.LieSpace.bondForm hG S`: the `𝔤`-valued `ℓ²` functions on `S`, as a real form of the
  `𝔤ᶜ`-valued functions.
* `GaugeGroup.LieSpace.glueLieC hG S T`: the map `(x, y) ↦ x + y`, a continuous linear map.

## Main statements

* `GaugeGroup.LieSpace.sum_sq_norm_ofInner_le`: `∑ ‖x(b)‖² ≤ 2N ‖x‖²` for the operator norms.
* `GaugeGroup.LieSpace.norm_glueLieC_le`: `‖x + y‖_∞ ≤ √(2N) ‖(x, y)‖`.

## References

Core, `prop:free-data`, "The gradient", "The second derivative".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.GaugeGroup.LieSpace

open WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {β : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The `𝔤`-valued `ℓ²` functions on a finite set of bonds**, as a real form of the `𝔤ᶜ`-valued
functions. -/
abbrev bondForm (S : Finset β) : RealForm (L2 hG S) (S → G.lieCSubmodule hG) :=
  RealForm.piLp (fun _ ↦ realForm hG) 2

variable {hG} {S T : Finset β}

/-- The value of a function of the real form at a bond. -/
@[simp]
theorem coe_ofInner_inclₗᵢ_apply (a : L2 hG S) (b : S) :
    (((bondForm hG S).inclₗᵢ a).ofInner b : Mat) = val (a b) := by
  change (((bondForm hG S).incl a) b : Mat) = _
  rw [RealForm.piLp_incl_apply, coe_realForm_incl_apply]

/-- **The operator norms of the values of `x`** are square summable, `∑ ‖x(b)‖² ≤ 2N ‖x‖²`. -/
theorem sum_sq_norm_ofInner_le (x : (bondForm hG S).WithInner) :
    ∑ b, ‖(x.ofInner b : Mat)‖ ^ 2 ≤ 2 * N * ‖x‖ ^ 2 := by
  obtain ⟨a, c, rfl⟩ := (bondForm hG S).exists_inclₗᵢ_add_I_smul x
  have hx : ‖(bondForm hG S).inclₗᵢ a + Complex.I • (bondForm hG S).inclₗᵢ c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    have h := (bondForm hG S).norm_toWithInner_sq ((bondForm hG S).equiv (a, c))
    rw [RealForm.reHom_equiv, RealForm.imHom_equiv, RealForm.equiv_apply] at h
    exact h
  rw [hx, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hb : ‖(((bondForm hG S).inclₗᵢ a + Complex.I • (bondForm hG S).inclₗᵢ c).ofInner b : Mat)‖ ≤
      Real.sqrt N * (‖a b‖ + ‖c b‖) := by
    change ‖(((bondForm hG S).inclₗᵢ a).ofInner b : Mat) +
      Complex.I • (((bondForm hG S).inclₗᵢ c).ofInner b : Mat)‖ ≤ _
    rw [coe_ofInner_inclₗᵢ_apply, coe_ofInner_inclₗᵢ_apply, mul_add]
    refine (norm_add_le _ _).trans (add_le_add (norm_val_le _) ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_val_le _
  have hN : Real.sqrt N ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg N)
  calc _ ≤ (Real.sqrt N * (‖a b‖ + ‖c b‖)) ^ 2 := by gcongr
    _ = N * (‖a b‖ + ‖c b‖) ^ 2 := by rw [mul_pow, hN]
    _ ≤ N * (2 * (‖a b‖ ^ 2 + ‖c b‖ ^ 2)) := by gcongr; exact add_sq_le
    _ = _ := by ring

/-- The operator norm of a value of `x` is at most `√(2N) ‖x‖`. -/
theorem norm_ofInner_apply_le (x : (bondForm hG S).WithInner) (b : S) :
    ‖(x.ofInner b : Mat)‖ ≤ Real.sqrt (2 * N) * ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact (Finset.single_le_sum (f := fun b ↦ ‖(x.ofInner b : Mat)‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans (sum_sq_norm_ofInner_le x)

open scoped Classical in
variable (hG S T) in
/-- **The variation `x + y`** of a field, for `x` on `S` in `ℓ²` coordinates and `y` on `T`
(Core `prop:free-data`): it is `x` on `S`, `y` on the bonds of `T` off `S`, and `0` elsewhere. -/
def glueLieC : (bondForm hG S).WithInner × (T → G.lieCSubmodule hG) →L[ℂ] (β → Mat) :=
  .pi fun b ↦
    if h : b ∈ S then
      (G.lieCSubmodule hG).subtypeL ∘L (.proj ⟨b, h⟩ ∘L
        (bondForm hG S).toWithInner.symm.toLinearMap.toContinuousLinearMap) ∘L .fst ℂ _ _
    else if h : b ∈ T then (G.lieCSubmodule hG).subtypeL ∘L .proj ⟨b, h⟩ ∘L .snd ℂ _ _
    else 0

variable {x : (bondForm hG S).WithInner} {y : T → G.lieCSubmodule hG} {b : β}

/-- `x + y` on `S`. -/
theorem glueLieC_of_mem (h : b ∈ S) : glueLieC hG S T (x, y) b = x.ofInner ⟨b, h⟩ := by
  simp [glueLieC, h]

/-- `x + y` on `T`. -/
theorem glueLieC_of_mem_right (h : b ∉ S) (h' : b ∈ T) :
    glueLieC hG S T (x, y) b = y ⟨b, h'⟩ := by
  simp [glueLieC, h, h']

/-- `x + y` vanishes elsewhere. -/
theorem glueLieC_of_notMem (h : b ∉ S) (h' : b ∉ T) : glueLieC hG S T (x, y) b = 0 := by
  simp [glueLieC, h, h']

/-- `x + y` has values in `𝔤ᶜ`. -/
theorem glueLieC_mem_lieC (p) (b : β) : glueLieC hG S T p b ∈ G.lieC := by
  obtain ⟨x, y⟩ := p
  by_cases h : b ∈ S
  · rw [glueLieC_of_mem h]
    exact (x.ofInner _).2
  by_cases h' : b ∈ T
  · rw [glueLieC_of_mem_right h h']
    exact (y _).2
  · rw [glueLieC_of_notMem h h']
    exact Submodule.zero_mem (G.lieCSubmodule hG)

/-- `x + y` has values in `𝔤` for `x` in the real form and `y` with values in `𝔤`. -/
theorem glueLieC_mem_lie (a : L2 hG S) (hy : ∀ c, (y c : Mat) ∈ G.lie) (b : β) :
    glueLieC hG S T ((bondForm hG S).inclₗᵢ a, y) b ∈ G.lie := by
  by_cases h : b ∈ S
  · rw [glueLieC_of_mem h, coe_ofInner_inclₗᵢ_apply]
    exact val_mem _
  by_cases h' : b ∈ T
  · rw [glueLieC_of_mem_right h h']
    exact hy _
  · rw [glueLieC_of_notMem h h']
    exact G.zero_mem_lie

/-- **The size of the variation**: `‖x + y‖_∞ ≤ √(2N) ‖(x, y)‖`. -/
theorem norm_glueLieC_le [NeZero N] [Fintype β] (p) :
    ‖glueLieC hG S T p‖ ≤ Real.sqrt (2 * N) * ‖p‖ := by
  obtain ⟨x, y⟩ := p
  have hN : 1 ≤ Real.sqrt (2 * N) := Real.one_le_sqrt.2 (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
  by_cases h : b ∈ S
  · rw [glueLieC_of_mem h]
    exact (norm_ofInner_apply_le x _).trans (by gcongr; exact norm_fst_le (x, y))
  by_cases h' : b ∈ T
  · rw [glueLieC_of_mem_right h h']
    exact ((norm_le_pi_norm y ⟨b, h'⟩).trans (norm_snd_le (x, y))).trans
      (le_mul_of_one_le_left (norm_nonneg _) hN)
  · rw [glueLieC_of_notMem h h', norm_zero]
    positivity

/-- The variation in the first coordinates alone: `x` on `S`, and `0` elsewhere. -/
theorem glueLieC_inclₗᵢ_zero (a : L2 hG S) :
    glueLieC hG S T ((bondForm hG S).inclₗᵢ a, 0) =
      fun b ↦ val (Function.extend Subtype.val a 0 b : LieSpace hG) := by
  funext b
  by_cases h : b ∈ S
  · rw [glueLieC_of_mem h, coe_ofInner_inclₗᵢ_apply]
    exact congrArg val (Subtype.val_injective.extend_apply a 0 ⟨b, h⟩).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨c, hc⟩ ↦ h (hc ▸ c.2), Pi.zero_apply, map_zero]
    by_cases h' : b ∈ T
    · rw [glueLieC_of_mem_right h h']
      rfl
    · exact glueLieC_of_notMem h h'

end CoreLean.GaugeGroup.LieSpace
