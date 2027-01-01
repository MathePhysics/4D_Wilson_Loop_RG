module

public import CoreLean.WilsonLoop.Core.FormMass
public import CoreLean.WilsonLoop.Core.TwoRunStep
public import CoreLean.WilsonLoop.Core.AdStableCurves
import CoreLean.WilsonLoop.Core.AverageSquare
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.WilsonLoop.Core.SourceMapNorm
import CoreLean.WilsonLoop.Core.StraightLiftComplement
import CoreLean.WilsonLoop.Core.StraightLiftLocality
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.TwoRunQuadraticPairing

/-!
# The torus lift of a form at one bond — right inverse, mass and values

The lift `𝓛` of Supplement `lem:form-lift` at a form `δ` which is carried by one bond of the coarse
lattice: for plaquettes which are small near that bond, `Q₁ 𝓛 δ = δ`, the sum of the norms of `𝓛 δ`
is at most a constant times `‖δ‖`, and `𝓛 δ` has its values in every subspace of matrices which is
stable under the adjoint action of the links and contains the value of `δ`.

## Main statements

* `firstFormLift_single1_apply_eq_zero`: the support of the lift.
* `exists_firstQ_firstFormLift_single1`: the right inverse.
* `exists_mass_firstFormLift_single1_le`: the sum of the norms.
* `exists_firstFormLift_single1_mem`: the stable subspaces.

## Implementation notes

The curvature is used within `9L` fine steps of the bond only, so that the statements hold for a
configuration which is not regular on the whole torus.

## References

Supplement `lem:form-lift`(ii), (iv), `def:two-local-sequences`, `prop:two-run-gradients`.
-/

public section

open scoped Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.MultiscaleAverages

open RelativeAverage LatticePaths ConcretePairing Blocks BlockHolonomies WilsonLoop

variable {N h m k : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "toA" => nn_succ_succ h m k 0

/-- A form at one bond, read on the same lattice as one of run A. -/
theorem castₗ_single1 (μ : Fin 4) (y : Site (nn h m (k + 1) 1)) (Z : Mat) :
    Form1.castₗ toA (single1 μ y Z) = single1 μ (y.cast toA) Z := by
  funext ν x
  obtain ⟨z, rfl⟩ := Site.cast_surjective toA x
  rw [Form1.castₗ_apply, Form1.cast_apply_cast, single1_apply, single1_apply]
  exact if_congr (and_congr_right fun _ ↦ (Site.cast_injective toA).eq_iff.symm) rfl rfl

/-- The lift of a form at one bond, on the lattice `T^{(1)}` of run B. -/
theorem firstFormLift_single1 (U : Config N (nn h m (k + 1) 0)) (μ : Fin 4)
    (y : Site (nn h m (k + 1) 1)) (Z : Mat) :
    firstFormLift U (single1 μ (y.cast toA) Z) =
      straightLift U (Nat.succ_pos k) ⊤ (single1 μ y Z) := by
  rw [← castₗ_single1, firstFormLift, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

/-- **The support of the lift of a form at one bond** (Supplement `lem:form-lift`(ii)). -/
theorem firstFormLift_single1_apply_eq_zero (U : Config N (nn h m (k + 1) 0)) (μ : Fin 4)
    (y : Site (nn h m (k + 1) 1)) (Z : Mat) (ν : Fin 4) {s : Site (nn h m (k + 1) 0)}
    (hs : 9 * h + 3 < dinf s (up h m (k + 1) 0 y)) :
    firstFormLift U (single1 μ (y.cast toA) Z) ν s = 0 := by
  rw [firstFormLift_single1]
  refine straightLift_apply_eq_zero U _ fun κ z hz ↦ ?_
  rw [single1_apply]
  exact ite_eq_right fun e ↦ absurd (e.2 ▸ hz) (by omega)

/-- **The lift is a right inverse of `Q₁` at a form at one bond** (Supplement `lem:form-lift`(iv)),
for plaquettes which are small within `9L` of the bond. -/
theorem exists_firstQ_firstFormLift_single1 (N h : ℕ) :
    ∃ c > 0, ∀ {m k : ℕ}, 4 * h + 4 ≤ nn h m (k + 1) 0 →
      ∀ (U : Config N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)), U.IsGaugeField →
      PlaqBoundHS U {s | dinf s (up h m (k + 1) 0 y) ≤ 9 * (2 * h + 1)} c →
      ∀ (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ),
        firstQ U (firstFormLift U (single1 μ (y.cast (nn_succ_succ h m k 0)) Z)) =
          single1 μ (y.cast (nn_succ_succ h m k 0)) Z := by
  obtain ⟨c, hc, H⟩ := exists_norm_faceN_sub_le_of_plaqBoundHS N h
  refine ⟨c, hc, fun {m k} hn U y hU hP μ Z ↦ ?_⟩
  have hj : 0 < k + 1 := Nat.succ_pos k
  let D (z : Site (nn h m (k + 1) 1)) : Prop := dinf z y ≤ 6
  have hup (z z' : Site (nn h m (k + 1) 1)) := dinf_up_up hj z z'
  -- On the bonds of `D` the local right inverse applies.
  have hX : Form1.restrictOn D (single1 μ y Z) = single1 μ y Z := by
    refine Form1.restrictOn_eq_self fun ν z hz ↦ ?_
    rw [single1_apply]
    refine ite_eq_right fun e ↦ hz ⟨?_, ?_⟩
    · simp [D, e.2]
    · exact e.2 ▸ (dinf_add_unit y ν).trans (by norm_num)
  have hlift : straightLift U hj D (single1 μ y Z) = straightLift U hj ⊤ (single1 μ y Z) := by
    refine straightLift_eq_top_of_support U hj D fun ν w hw z hz ↦ ?_
    obtain rfl : w = y := by
      by_contra hne
      exact hw ((single1_apply ..).trans (ite_eq_right fun e ↦ hne e.2))
    exact hz.trans (by norm_num)
  have hQ := Qstep_straightLift_eq U hj hn D (fun ν z hz ↦ H hj hn U ν z hU
    (hP.mono (fun s hs ↦ ?_) le_rfl)) (single1 μ y Z) hX
  swap
  · have h₁ : dinf s (up h m (k + 1) 0 z) ≤ 3 * h + 1 := by
      rcases bm_or_bp_of_mem_boxR (by omega) hs with h | h
      · exact dinf_le_of_inBoxB_up (κ := ν) (.inl h)
      · exact dinf_le_of_inBoxB_up (.inr h)
    have h₂ : dinf z y ≤ 6 := hz.1
    have h₃ := dinf_triangle s (up h m (k + 1) 0 z) (up h m (k + 1) 0 y)
    rw [hup] at h₃
    have h₄ := Nat.mul_le_mul_left (2 * h + 1) h₂
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hlift] at hQ
  refine funext₂ fun ν x ↦ ?_
  obtain ⟨z, rfl⟩ := Site.cast_surjective (nn_succ_succ h m k 0) x
  rw [firstQ_apply, firstFormLift_single1, ← castₗ_single1, Form1.castₗ_apply, Form1.castₗ_apply,
    Form1.cast_apply_cast, Form1.cast_apply_cast]
  by_cases hz : (ν, z) ∈ Form1.bondsIn D
  · exact (Form1.restrictOn_apply_of_mem _ hz).symm.trans (congrFun₂ hQ ν z)
  -- Away from the bond both sides vanish.
  have hfar : 6 ≤ dinf z y := by
    by_contra! hlt
    refine hz ⟨hlt.le, (dinf_triangle _ z y).trans ?_⟩
    exact (Nat.add_le_add_right (dinf_add_unit z ν) _).trans (by omega)
  rw [show single1 μ y Z ν z = 0 from (single1_apply ..).trans (ite_eq_right fun e ↦ by
    rw [e.2, dinf_self] at hfar; omega)]
  refine Qstep_apply_eq_zero hj U fun ρ s hs ↦ ?_
  rw [← firstFormLift_single1]
  refine firstFormLift_single1_apply_eq_zero U μ y Z ρ ?_
  have h₁ : dinf s (up h m (k + 1) 0 z) ≤ 3 * h + 1 := dinf_le_of_inBoxB_up hs.1
  have h₃ := dinf_triangle (up h m (k + 1) 0 z) s (up h m (k + 1) 0 y)
  rw [hup, dinf_comm (up h m (k + 1) 0 z) s] at h₃
  have h₄ := Nat.mul_le_mul_left (2 * h + 1) hfar
  omega

/-- **The sum of the norms of the lift of a form at one bond** (Supplement `lem:form-lift`(ii)), for
plaquettes which are small within `9L` of the bond. -/
theorem exists_mass_firstFormLift_single1_le (N h : ℕ) [NeZero N] :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ {m k : ℕ}, 4 * h + 4 ≤ nn h m (k + 1) 0 →
      ∀ (U : Config N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)), U.IsGaugeField →
      PlaqBoundHS U {s | dinf s (up h m (k + 1) 0 y) ≤ 9 * (2 * h + 1)} c →
      ∀ (μ : Fin 4) (Z : Matrix (Fin N) (Fin N) ℂ),
        Form1.mass (firstFormLift U (single1 μ (y.cast (nn_succ_succ h m k 0)) Z)) ≤ C * ‖Z‖ := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_firstFormLiftT_le N h
  refine ⟨c, hc, N * (((2 * h + 1 : ℕ) : ℝ) ^ 4 * C), by positivity,
    fun {m k} hn U y hU hP μ Z ↦ ?_⟩
  obtain ⟨g, hg, hle⟩ := Form1.exists_mass_le_pairForm1 zero_le_one
    (firstFormLift U (single1 μ (y.cast (nn_succ_succ h m k 0)) Z))
  have hT := H hn U g μ y hU (hP.mono (fun s (hs : dinf _ _ ≤ _) ↦ hs.trans (by omega)) le_rfl)
    fun ν s _ ↦ hg ν s
  have hpair : pairForm1 ((1 : ℝ) : ℂ)
      (firstFormLift U (single1 μ (y.cast (nn_succ_succ h m k 0)) Z)) g =
      (((2 * h + 1 : ℕ) : ℝ) : ℂ) ^ 4 *
        ntr (Z * firstFormLiftT U g μ (y.cast (nn_succ_succ h m k 0))) := by
    rw [Complex.ofReal_one, pairForm1_symm, ← pairForm1_firstFormLiftT, one_mul, pairForm1_symm,
      pairForm1_single1, Complex.ofReal_natCast]
  rw [one_pow, one_mul, hpair, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at hle
  refine hle.trans ?_
  rw [mul_assoc (N : ℝ), mul_assoc _ C]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (Nat.cast_nonneg _)
  refine (RetainedUnit.norm_ntr_le_mul _ _).trans ?_
  rw [mul_comm C]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hT) (norm_nonneg _)

/-- **The lift of a form at one bond has its values in the stable subspaces** (Supplement
`lem:form-lift`(iv)), for plaquettes which are small within `9L` of the bond. -/
theorem exists_firstFormLift_single1_mem (N h : ℕ) :
    ∃ c > 0, ∀ {m k : ℕ} {W : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)}
      (U : Config N (nn h m (k + 1) 0)) (y : Site (nn h m (k + 1) 1)), U.IsGaugeField →
      (∀ ν z, U ν z ∈ W.adStabilizer) →
      PlaqBoundHS U {s | dinf s (up h m (k + 1) 0 y) ≤ 9 * (2 * h + 1)} c →
      ∀ (μ : Fin 4), ∀ Z ∈ W, ∀ ν s,
        firstFormLift U (single1 μ (y.cast (nn_succ_succ h m k 0)) Z) ν s ∈ W := by
  obtain ⟨c, hc, H⟩ := exists_straightLift_mem_of_adStabilizer N h
  refine ⟨c, hc, fun {m k _} U y hU hV hP μ Z hZ ν s ↦ ?_⟩
  rw [firstFormLift_single1]
  have hsub : boxR (up h m (k + 1) 0 y) (fun _ ↦ -(5 * ((2 * h + 1 : ℕ) : ℤ)))
      (fun _ ↦ 5 * ((2 * h + 1 : ℕ) : ℤ)) ⊆
        {s | dinf s (up h m (k + 1) 0 y) ≤ 9 * (2 * h + 1)} := fun s hs ↦
    dinf_le_of_mem_boxR_of_bounds hs fun _ ↦ by push_cast; constructor <;> linarith
  exact H (m := m) (k := k + 1) (j := 0) (Nat.succ_pos k) hU hV y (hP.mono hsub le_rfl) μ Z hZ ν s

end CoreLean.MultiscaleAverages
