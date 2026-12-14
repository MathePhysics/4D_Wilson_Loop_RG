import CoreLean.Norms
import CoreLean.WilsonLoop.Core.HessianNearOne
import CoreLean.WilsonLoop.Core.StepOperators

/-!
# The gauge parameter at the trivial configuration

Supplement `S-sec:symbols`, "Cosets": at `U = 1` the kernel of `D` consists of the constant
`0`-forms, so that `φ = (D^T D)⁻¹ D^T` is defined on the cosets `𝒪 ≠ ℤp` only, where it is the
singular factor `φ = (∂^T ∂)⁻¹ ∂^T` of `S-prop:current-terms`(d).  The gauge parameter of the
concrete layer (`PairConcrete.Data.gaugeParameter`, with the Drazin inverse of the compressed
`D^T D`) is that operator on all the non-constant modes at once: at `U = 1` and `Ω_D` the whole
torus, `φ_A` is the unique `𝔤^c`-valued `0`-form of mean zero which solves the normal equations
`D^T D φ_A = π D^T A` (`PairConcrete.Data.eq_gaugeParameter_iff_of_U_eq_one`).  On a Bloch fibre
of nonzero quasi-momentum (with `Ω_D` the torus) the mean vanishes and `∂^T ∂` is invertible, so
that `φ` is the source's `(∂^T ∂)⁻¹ ∂^T` there.

The input is the kernel of the Laplacian of the torus: a `0`-form with `Δ λ = 0` at a spacing
`a ≠ 0` is constant, since `⟨λ^*, Δ λ⟩ = ⟨(Dλ)^*, Dλ⟩ = Σ |Dλ|²`
(`CoreLean.periodic_of_Lap_one_eq_zero`), and the divergences have mean zero
(`CoreLean.sum_Ds1_one`).

## Main statements

* `CoreLean.D0_one_eq_zero_of_Lap_one_eq_zero`, `CoreLean.periodic_of_Lap_one_eq_zero`: a
  `0`-form killed by the Laplacian of the torus at a spacing `a ≠ 0` is killed by `D`, and is
  invariant under the unit translations.
* `CoreLean.sum_Ds1_one`: `Σ_x D^* A (x) = 0` at `U = 1`.
* `CoreLean.eq_zero_of_Lap_one_eq_zero`: a `0`-form of mean zero killed by the Laplacian of the
  torus vanishes.
* `CoreLean.PairConcrete.Data.gaugeParameter_of_U_eq_one`: at `U = 1`, `φ_A` is `𝔤^c`-valued,
  `D^T D φ_A = π D^T A` and `Σ_x φ_A(x) = 0`;
  `CoreLean.PairConcrete.Data.eq_gaugeParameter_iff_of_U_eq_one`: these characterise `φ_A`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:hessian-difference`, `S-prop:current-terms`(d).
* Core `def:differences`, `lem:covariance`(i).
-/

open Matrix

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The differences of the trivial configuration -/

section Trivial

variable (a : ℂ)

/-- At the trivial configuration the backward difference is the plain difference.  It belongs
beside `Dfw_one` (`HessianNearOne.lean`). -/
@[simp]
theorem Dbw_one (μ : Fin 4) (l : Form0 N n) (x : Site n) :
    Dbw a 1 μ l x = a⁻¹ • (l (x - unit n μ) - l x) := by
  simp [Dbw, Config.val]

/-- **A pointwise linear map commutes with the Laplacian of the trivial configuration.** -/
theorem Lap_one_comp (p : Mat →ₗ[ℂ] Mat) (l : Form0 N n) :
    Lap a 1 (fun x ↦ p (l x)) = fun x ↦ p (Lap a 1 l x) := by
  funext x
  simp [Lap, Dbw_one, Dfw_one, map_sum, map_smul, map_sub]

/-- **The Laplacian of the trivial configuration at the spacing `a` is `a⁻²` times the one at the
spacing `1`.** -/
theorem Lap_one_eq_smul (l : Form0 N n) : Lap a 1 l = (a ^ 2)⁻¹ • Lap 1 1 l := by
  funext x
  simp only [Lap, Dbw_one, Dfw_one, Finset.smul_sum, smul_smul, smul_sub, inv_one, one_smul,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  simp [pow_two]

variable [NeZero n]

/-- **The divergences have mean zero**: `Σ_x D^*_1 A (x) = 0` on the torus. -/
theorem sum_Ds1_one (A : Form1 N n) : ∑ x, Ds1 a 1 A x = 0 := by
  simp only [Ds1, Dbw_one]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  rw [← Finset.smul_sum, Finset.sum_sub_distrib,
    Fintype.sum_equiv (Equiv.subRight (unit n μ)) (fun x ↦ A μ (x - unit n μ)) (A μ) fun _ ↦ rfl,
    sub_self, smul_zero]

/-- **The kernel of the Laplacian of the torus is that of `D`**: a `0`-form with `Δ_1 λ = 0` at a
spacing `a ≠ 0` is killed by `D_1`, since the Laplacian at the spacing `a` is `a⁻²` times the
one at the spacing `1` (`Lap_scale'`) and `⟨λ^*, Δ_1 λ⟩ = Σ_{μ, x} |D_μ λ(x)|²` there
(`pair1_D0`). -/
theorem D0_one_eq_zero_of_Lap_one_eq_zero {a : ℂ} (ha : a ≠ 0) {l : Form0 N n}
    (h : Lap a 1 l = 0) : D0 1 1 l = 0 := by
  have h1 : Lap 1 1 l = 0 := by
    rwa [Lap_one_eq_smul, smul_eq_zero, or_iff_right (inv_ne_zero (pow_ne_zero 2 ha))] at h
  set B := D0 (1 : ℂ) 1 l
  have hstar : D0 (1 : ℂ) 1 (fun x ↦ (l x)ᴴ) = fun ν x ↦ (B ν x)ᴴ := by
    funext ν x
    simp [B, D0, Dfw_one, conjTranspose_sub]
  have h0 : pair1 (1 : ℂ) (fun ν x ↦ (B ν x)ᴴ) B = 0 := by
    rw [← hstar, pair1_D0]
    change pair0 _ _ (Lap (1 : ℂ) 1 l) = 0
    simp [h1, pair0, ntr]
  have hre : ∑ ν, ∑ x, hs2 (B ν x) = 0 := by
    have e := congrArg Complex.re h0
    simp only [pair1, pair0, Complex.re_sum, Complex.zero_re] at e
    rw [← e]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    simp [hs2]
  funext μ x
  refine traceForm_self_eq_zero ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hs2_nonneg _).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦ Finset.sum_nonneg fun x _ ↦ hs2_nonneg _).1 hre
      μ (Finset.mem_univ _)) x (Finset.mem_univ _))

/-- **The kernel of the Laplacian of the torus**: a `0`-form with `Δ_1 λ = 0` at a spacing `a ≠ 0`
is invariant under the unit translations (`D0_one_eq_zero_of_Lap_one_eq_zero`,
`periodic_of_D0_one_eq_zero`). -/
theorem periodic_of_Lap_one_eq_zero {a : ℂ} (ha : a ≠ 0) {l : Form0 N n} (h : Lap a 1 l = 0)
    (μ : Fin 4) : Function.Periodic l (unit n μ) :=
  periodic_of_D0_one_eq_zero one_ne_zero (D0_one_eq_zero_of_Lap_one_eq_zero ha h) μ

/-- **A `0`-form of mean zero killed by the Laplacian of the torus vanishes**, at a spacing
`a ≠ 0`: it is invariant under the unit translations (`periodic_of_Lap_one_eq_zero`), hence
constant (`periodic_of_periodic_unit`). -/
theorem eq_zero_of_Lap_one_eq_zero {a : ℂ} (ha : a ≠ 0) {l : Form0 N n}
    (h : Lap a 1 l = 0) (hl : ∑ x, l x = 0) : l = 0 := by
  have hc (x : Site n) : l x = l 0 := by
    simpa using periodic_of_periodic_unit (periodic_of_Lap_one_eq_zero ha h) x 0
  have h0 : l 0 = 0 := by
    simp_rw [hc, Finset.sum_const, Finset.card_univ] at hl
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hl
    exact (smul_eq_zero.1 hl).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  exact funext fun x ↦ (hc x).trans h0

end Trivial

/-! ### The gauge parameter at the trivial configuration -/

namespace PairConcrete.Data

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse

variable {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput) {d : Data S N}

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **The gauge parameter at the trivial configuration** (Supplement `S-sec:symbols`, "Cosets"):
at `U = 1`, with `Ω_D` the whole torus, `φ_A` is `𝔤^c`-valued, solves the normal equations
`D^T D φ_A = π D^T A`, and has mean zero. -/
theorem gaugeParameter_of_U_eq_one (hU : d.U = 1) (hΩ : d.ΩD = Set.univ) (A : F1) :
    (∀ x, piProj hG (d.gaugeParameter hG A x) = d.gaugeParameter hG A x) ∧
      Lap (aC S) 1 (d.gaugeParameter hG A) = (fun x ↦ piProj hG (Ds1 (aC S) 1 A x)) ∧
      ∑ x, d.gaugeParameter hG A x = 0 := by
  set P : Module.End ℂ F0 := piF0 hG Set.univ
  set T : Module.End ℂ F0 := Ds1L (aC S) 1 ∘ₗ D0L (aC S) 1
  set p : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    ⟨⟨piProj hG, proj_add hG⟩, proj_smul hG⟩
  set M0 : Submodule ℂ F0 := LinearMap.ker (∑ x, LinearMap.proj x)
  have hP (l : F0) : P l = fun x ↦ p (l x) := by
    funext x
    simp [P, p, piF0]
  have hPP (l : F0) : P (P l) = P l := by
    simp only [hP]
    exact funext fun x ↦ piProj_idem hG _
  have hTP (l : F0) : T (P l) = P (T l) := by
    rw [hP, hP]
    exact Lap_one_comp _ p l
  have hM0 {l : F0} : l ∈ M0 ↔ ∑ x, l x = 0 := by
    simp [M0, LinearMap.sum_apply]
  have hPM {l : F0} (hl : l ∈ M0) : P l ∈ M0 := by
    rw [hM0] at hl ⊢
    rw [hP, ← map_sum, hl, map_zero]
  have hTM (l : F0) : T l ∈ M0 := hM0.2 (sum_Ds1_one _ _)
  set K := ckern P T
  have hK (l : F0) : K l = P (T (P l)) + (l - P l) := ckern_apply l
  have hPK (l : F0) : P (K l) = P (T (P l)) := by
    rw [hK, map_add, map_sub, hPP, hPP, sub_self, add_zero]
  have hKM : ∀ l ∈ M0, K l ∈ M0 := fun l hl ↦
    hK l ▸ M0.add_mem (hPM (hTM _)) (M0.sub_mem hl (hPM hl))
  have hinj : Disjoint M0 (LinearMap.ker K) := by
    refine Submodule.disjoint_def.2 fun l hl hKl ↦ ?_
    rw [LinearMap.mem_ker] at hKl
    have h1 : P (T (P l)) = 0 := by rw [← hPK, hKl, map_zero]
    have h2 : P l = l := by
      have := hK l
      rw [hKl, h1, zero_add] at this
      exact (sub_eq_zero.1 this.symm).symm
    have h3 : Lap (aC S) 1 l = 0 := by
      change T l = 0
      rw [← h2, hTP, ← hPP (T l), ← hTP, h1]
    exact eq_zero_of_Lap_one_eq_zero (aC_ne S) h3 (hM0.1 hl)
  have hy : Ds1L (aC S) 1 A ∈ M0 := hM0.2 (sum_Ds1_one (aC S) A)
  have hsM := K.drazinInverse_apply_mem_of_mem hKM hinj hy
  have hKs := K.apply_drazinInverse_apply_of_mem hKM hinj hy
  set s := K.drazinInverse (Ds1L (aC S) 1 A)
  have hφ : d.gaugeParameter hG A = P s := by
    simp only [gaugeParameter, hU, hΩ]
    rfl
  have hTs : T (P s) = P (Ds1L (aC S) 1 A) := by
    rw [← hKs, hPK, hTP, hPP]
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have h := congrFun (hPP s) x
    rwa [hP (P s), ← hφ] at h
  · rw [hφ]
    exact hTs.trans (hP _)
  · rw [hφ]
    exact hM0.1 (hPM hsM)

/-- **`φ_A` is the `𝔤^c`-valued `0`-form of mean zero which solves the normal equations** at the
trivial configuration (Supplement `S-sec:symbols`, "Cosets", `S-prop:current-terms`(d):
`φ = (∂^T ∂)⁻¹ ∂^T` on the non-constant modes): at `U = 1`, with `Ω_D` the whole torus, a
`0`-form `λ` is `φ_A` if and only if it is `𝔤^c`-valued, `D^T D λ = π D^T A`, and
`Σ_x λ(x) = 0`. -/
theorem eq_gaugeParameter_iff_of_U_eq_one (hU : d.U = 1) (hΩ : d.ΩD = Set.univ) (A : F1)
    {l : F0} :
    l = d.gaugeParameter hG A ↔
      (∀ x, piProj hG (l x) = l x) ∧
        Lap (aC S) 1 l = (fun x ↦ piProj hG (Ds1 (aC S) 1 A x)) ∧ ∑ x, l x = 0 := by
  obtain ⟨h1, h2, h3⟩ := gaugeParameter_of_U_eq_one hG hU hΩ A
  refine ⟨fun h ↦ h ▸ ⟨h1, h2, h3⟩, fun ⟨_, hl2, hl3⟩ ↦ ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_Lap_one_eq_zero (aC_ne S) ?_ ?_
  · change (Ds1L (aC S) 1 ∘ₗ D0L (aC S) 1) (l - d.gaugeParameter hG A) = 0
    rw [map_sub]
    change Lap (aC S) 1 l - Lap (aC S) 1 (d.gaugeParameter hG A) = 0
    rw [hl2, h2, sub_self]
  · simp [Finset.sum_sub_distrib, hl3, h3]

end PairConcrete.Data

end CoreLean
