module

public import CoreLean.CubicGradient
public import CoreLean.CurrentExpansion
public import CoreLean.RetainedUnitForm
public import CoreLean.WalkCommutators
public import CoreLean.WilsonLoop.Core.HessianContinuous
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne

/-!
# The Hessian at and near the trivial configuration: the harmonic `1`-forms are constant

Supplement `S-sec:symbols`, "Cosets": "On a nonzero fibre at `U = 1`, … `h` is positive on
`(ran D)^⊥`, since its kernel there consists of harmonic `1`-forms, which are constant."

At the trivial configuration the curvature part `Δ'(1)` of the Hessian vanishes
(`RetainedUnit.hessLin_oneC`), so `𝐇(1) = D^*D` and `⟪A, 𝐇(1) A⟫ = ⟨DA, DA⟩ ≥ 0`
(`WilsonLoop.isPositive_levelHessian_one`).  The covariant differences of the trivial
configuration commute (`Kop_one`), so the Hodge Laplacian `D^*D + DD^*` of the `1`-forms is the
Laplacian of their components, and `⟨A, D^*DA⟩ + ⟨A, DD^*A⟩ = Σ_{μ,ν} ⟨∂_ν A_μ, ∂_ν A_μ⟩` (the
Weitzenböck identity `pair1_Ds2_D1_one_add_pair1_D0_Ds1_one`).  A `𝔤`-valued `1`-form killed by
`𝐇(1)` and orthogonal to the range of `D(1)` is therefore harmonic, all the differences of its
components vanish, and it is fixed by every translation
(`WilsonLoop.ker_levelHessian_one_inf_ker_adjoint_le_invariants`).  With the continuity of the
Hessian in the configuration (`WilsonLoop.tendsto_levelHessian_apply`, from
`Core/HessianContinuous.lean`), this carries the positivity of the gauge invariant Hessian on the
cosets `𝒪 ≠ ℤp` to the configurations near `1`
(`eventually_inner_chainGaugeInvariantHessian_pos_chainLandauConfig`,
`Core/LevelLinearSetting.lean`).

## Main statements

* `CoreLean.Kop_one`: `D^*D + DD^* - Δ = 0` at the trivial configuration.
* `CoreLean.pair1_Ds2_D1_add_pair1_D0_Ds1`: **the Weitzenböck identity**
  `⟨A, D^*DA⟩ + ⟨A, DD^*A⟩ = Σ_{μ,ν} ⟨D_ν A_μ, D_ν A_μ⟩ + ⟨A, 𝖪(U)A⟩`, and its case
  `CoreLean.pair1_Ds2_D1_one_add_pair1_D0_Ds1_one` at `U = 1`.
* `CoreLean.WilsonLoop.tendsto_levelHessian_apply`: `𝐇(V)` is continuous in `V`.
* `CoreLean.WilsonLoop.inner_levelHessian_one`, `CoreLean.WilsonLoop.isPositive_levelHessian_one`:
  `⟪f, 𝐇(1) f⟫ = ⟨DA, DA⟩`, and `𝐇(1)` is positive.
* `CoreLean.WilsonLoop.ker_levelHessian_one_inf_ker_adjoint_le_invariants`: **the harmonic
  `1`-forms are constant.**

## References

* Supplement `S-sec:symbols` ("Cosets").
* Core `def:hessian`, `def:differences`, `lem:covariance`(i), `lem:current-expansion`(ii).
-/

@[expose] public section

open Filter
open scoped Topology Matrix

noncomputable section

namespace CoreLean

variable {N n : ℕ}

/-! ### The trivial configuration -/

section Trivial

variable (a : ℂ)

/-- At the trivial configuration the forward difference is the plain difference. -/
@[simp]
theorem Dfw_one (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dfw a 1 μ l x = a⁻¹ • (l (x + unit n μ) - l x) := by
  simp [Dfw]

variable [NeZero n]

/-- **At the trivial configuration the covariant differences commute**: the operator
`𝖪(1) = D^*D + DD^* - Δ` of Core `lem:current-expansion`(ii) vanishes, both transports of
`comm_eq` being trivial. -/
theorem Kop_one (A : Form1 N n) : Kop a 1 A = 0 := by
  funext μ x
  rw [Kop_eq]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  rw [comm_eq]
  simp [Config.val]

/-- **The Weitzenböck identity** (Core `lem:current-expansion`(ii), with the adjunction of
`lem:covariance`(i)): the Hodge Laplacian `D^*D + DD^*` of the `1`-forms is the covariant
Laplacian of the components plus the commutator term `𝖪(U)`, so
`⟨A, D^*DA⟩ + ⟨A, DD^*A⟩ = Σ_{μ,ν} ⟨D_ν A_μ, D_ν A_μ⟩ + ⟨A, 𝖪(U)A⟩`. -/
theorem pair1_Ds2_D1_add_pair1_D0_Ds1 (U : Config N n) (A : Form1 N n) :
    pair1 a A (Ds2 a U (D1 a U A)) + pair1 a A (D0 a U (Ds1 a U A)) =
      ∑ μ, ∑ ν, pair0 a (Dfw a U ν (A μ)) (Dfw a U ν (A μ)) + pair1 a A (Kop a U A) := by
  have hL : Ds2 a U (D1 a U A) + D0 a U (Ds1 a U A) = (fun μ ↦ Lap a U (A μ)) + Kop a U A := by
    funext μ x
    simp only [Pi.add_apply, Kop, D0]
    abel
  rw [← pair1_add_right, hL, pair1_add_right, pair1]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  change pair0 a (A μ) (fun x ↦ ∑ ν, Dbw a U ν (Dfw a U ν (A μ)) x) = _
  rw [pair0_sum_right]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [← pair0_Dfw, WalkCommutators.pair0_comm]

/-- **The Weitzenböck identity at the trivial configuration**: there the commutator term
vanishes (`Kop_one`), so `⟨A, D^*DA⟩ + ⟨A, DD^*A⟩ = Σ_{μ,ν} ⟨∂_ν A_μ, ∂_ν A_μ⟩`. -/
theorem pair1_Ds2_D1_one_add_pair1_D0_Ds1_one (A : Form1 N n) :
    pair1 a A (Ds2 a 1 (D1 a 1 A)) + pair1 a A (D0 a 1 (Ds1 a 1 A)) =
      ∑ μ, ∑ ν, pair0 a (Dfw a 1 ν (A μ)) (Dfw a 1 ν (A μ)) := by
  rw [pair1_Ds2_D1_add_pair1_D0_Ds1, Kop_one, add_eq_left]
  simp [pair1, pair0, ntr]

/-- `D^*_U D_U` is the pairing of the curvatures: `⟨A, D^*DA⟩ = ⟨DA, DA⟩` (Core
`lem:covariance`(i), `pair2_D1`, the curvature `DA` being antisymmetric). -/
theorem pair1_Ds2_D1 (U : Config N n) (A : Form1 N n) :
    pair1 a A (Ds2 a U (D1 a U A)) = pair2 a (D1 a U A) (D1 a U A) :=
  (pair2_D1 a U A _ fun μ ν _ ↦ funext fun x ↦ by simp only [D1]; abel).symm

/-- **The pairing of a Hermitian `0`-form with itself at the spacing `1`** is the sum of the
squared Hilbert–Schmidt norms of its values. -/
theorem re_pair0_one_self {l : Form0 N n} (hl : ∀ x, (l x)ᴴ = l x) :
    (pair0 1 l l).re = ∑ x, hs2 (l x) := by
  simp only [pair0, one_pow, one_mul, Complex.re_sum, hs2]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [hl]

end Trivial

namespace WilsonLoop

open GaugeGroup SequenceOperators LinearMap
open scoped LieSpace RealInnerProductSpace

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) [NeZero n]

/-- **The Hessian `𝐇 = Δ(V)` is continuous in the configuration** on the `𝔤`-valued
`1`-forms: along a family `V i → V₀`, `𝐇(V i) f → 𝐇(V₀) f` (`continuous_hessOp`). -/
theorem tendsto_levelHessian_apply {ι : Type*} {l : Filter ι} {V : ι → Config N n}
    {V₀ : Config N n} (hV : Tendsto V l (𝓝 V₀)) (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    Tendsto (fun i ↦ levelHessian hG (V i) f) l (𝓝 (levelHessian hG V₀ f)) :=
  ((LieSpace.projForm1L2 hG n).continuous_of_finiteDimensional.tendsto _).comp
    (((continuous_hessOp 1 hG continuous_id _).tendsto V₀).comp hV)

/-- **The form of the Hessian at the trivial configuration is the energy of the curvature**
(Core `lem:hessian`(ii), `eq:hessian-form`, where `Δ'(1) = 0`; `RetainedUnit.hessLin_oneC`):
`⟪f, 𝐇(1) f⟫ = ⟨DA, DA⟩` for the `1`-form `A` of the values of `f`. -/
theorem inner_levelHessian_one (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    ⟪f, levelHessian hG (1 : Config N n) f⟫ =
      (pair2 1 (D1 1 1 (LieSpace.valForm1L2 hG n f)) (D1 1 1 (LieSpace.valForm1L2 hG n f))).re := by
  rw [levelHessian, LieSpace.compressForm1L2, comp_apply, comp_apply, LieSpace.inner_projForm1L2,
    restrictScalars_apply, show (1 : Config N n) = RelativeAverage.oneC from rfl,
    RetainedUnit.hessLin_oneC hG one_ne_zero, pair1_Ds2_D1]

/-- **The Hessian at the trivial configuration is positive** (Core `def:hessian`): its form
`⟨DA, DA⟩` is the sum of the squared norms of the components of the curvature, which are
Hermitian. -/
theorem isPositive_levelHessian_one : (levelHessian hG (1 : Config N n)).IsPositive := by
  refine ⟨isSymmetric_levelHessian hG 1, fun f ↦ ?_⟩
  rw [RCLike.re_to_real, real_inner_comm, inner_levelHessian_one, pair2, Complex.re_sum]
  refine Finset.sum_nonneg fun μ _ ↦ ?_
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun ν _ ↦ ?_
  split_ifs
  · rw [re_pair0_one_self fun x ↦ ?_]
    · exact Finset.sum_nonneg fun x _ ↦ hs2_nonneg _
    simp only [D1, Dfw_one, inv_one, one_smul, Matrix.conjTranspose_sub,
      (LieSpace.valForm1L2_apply_mem f _ _).1]
  · exact le_rfl

/-- **The harmonic `1`-forms are constant** (Supplement `S-sec:symbols`, "Cosets": "the kernel
of `h` on `(ran D)^⊥` consists of harmonic `1`-forms, which are constant"): a `𝔤`-valued
`1`-form killed by the Hessian `𝐇(1)` and orthogonal to the range of the covariant derivative
`D(1)` at the trivial configuration is fixed by every translation.  By the Weitzenböck identity
(`pair1_Ds2_D1_one_add_pair1_D0_Ds1_one`), `⟨A, 𝐇(1) A⟩ + ‖D(1)^* A‖² = Σ_{μ,ν} ‖∂_ν A_μ‖²`,
so all the differences of the components of `A` vanish. -/
theorem ker_levelHessian_one_inf_ker_adjoint_le_invariants {H : Type*} [AddCommGroup H]
    (φ : H →+ Site n) :
    ker (levelHessian hG (1 : Config N n)) ⊓
        ker (LieSpace.compressForm01L2 hG ((D0L 1 (1 : Config N n)).restrictScalars ℝ)).adjoint ≤
      (bondTranslationRep φ hG).invariants := by
  rintro f ⟨hH, hD⟩
  set A := LieSpace.valForm1L2 hG n f
  have hA : ∀ μ y, (A μ y)ᴴ = A μ y := fun μ y ↦ (LieSpace.valForm1L2_apply_mem f μ y).1
  -- `⟨A, D^*DA⟩ = 0`
  have h1 : (pair1 1 A (Ds2 1 1 (D1 1 1 A))).re = 0 := by
    rw [pair1_Ds2_D1, ← inner_levelHessian_one, mem_ker.1 hH, inner_zero_right]
  -- `⟨A, DD^*A⟩ = 0`, testing `D^* f = 0` against the `𝔤`-valued `0`-form `D^*A`
  have hmem : ∀ y, Ds1 1 1 A y ∈ G.lie := fun y ↦ hG.sum_mem _ fun μ _ ↦ by
    simpa [Dbw, Config.val, A] using hG.sub_mem (LieSpace.valForm1L2_apply_mem f μ _)
      (LieSpace.valForm1L2_apply_mem f μ y)
  have h2 : (pair1 1 A (D0 1 1 (Ds1 1 1 A))).re = 0 := by
    have e := adjoint_inner_right (LieSpace.compressForm01L2 hG
      ((D0L 1 (1 : Config N n)).restrictScalars ℝ)) (LieSpace.projL2 hG (Site n) (Ds1 1 1 A)) f
    rw [mem_ker.1 hD, inner_zero_right, real_inner_comm, LieSpace.compressForm01L2, comp_apply,
      comp_apply, LieSpace.valL2_projL2_of_mem hmem, LieSpace.inner_projForm1L2] at e
    exact e.symm
  -- so all the differences of `A` vanish
  have h := congrArg Complex.re (pair1_Ds2_D1_one_add_pair1_D0_Ds1_one 1 A)
  rw [Complex.add_re, h1, h2, add_zero, Complex.re_sum] at h
  have hherm : ∀ μ ν y, (Dfw 1 1 ν (A μ) y)ᴴ = Dfw 1 1 ν (A μ) y := fun μ ν y ↦ by
    simp only [Dfw_one, inv_one, one_smul, Matrix.conjTranspose_sub, hA]
  simp_rw [Complex.re_sum, re_pair0_one_self (hherm _ _)] at h
  have hper : ∀ μ ν, Function.Periodic (A μ) (unit n ν) := fun μ ν y ↦ by
    have hy := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ hs2_nonneg _).1
      ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ Finset.sum_nonneg fun y _ ↦ hs2_nonneg _).1
        ((Finset.sum_eq_zero_iff_of_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦
          Finset.sum_nonneg fun y _ ↦ hs2_nonneg _).1 h.symm μ (Finset.mem_univ _))
        ν (Finset.mem_univ _)) y (Finset.mem_univ _)
    have h0 := traceForm_self_eq_zero (N := N) hy
    rwa [Dfw_one, inv_one, one_smul, sub_eq_zero] at h0
  refine (Representation.mem_invariants _ _).2 fun g ↦ WithLp.ofLp_injective 2 <| funext fun b ↦ ?_
  rw [ofLp_bondTranslationRep_apply, add_comm]
  exact LieSpace.val_injective (periodic_of_periodic_unit (hper b.1) _ b.2)

end WilsonLoop

end CoreLean
