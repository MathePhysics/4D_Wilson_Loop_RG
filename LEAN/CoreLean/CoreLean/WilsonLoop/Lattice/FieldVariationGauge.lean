module

public import CoreLean.WilsonLoop.Lattice.FieldVariation

/-!
# The variations of a gauge field and the gauge action

A gauge transformation `u` carries the variation `e^{itB} V` of a gauge field on a set `T` of bonds
(`GField.vary`) to the variation `e^{it Ad_u B} V^u` of its transform, where `Ad_u B` is the adjoint
action at the first end of the bond, `(Ad_u B)(b) = u(b₋) B(b) u(b₋)⁻¹`.  So the critical points of
a gauge invariant function for the variations on `T` (`GField.IsCriticalOn`) are carried to
critical points.

## Main statements

* `CoreLean.GaugeGroup.oneParam_Ad`: `e^{it Ad_u A} = u e^{itA} u⁻¹` in `G`.
* `CoreLean.WilsonLoop.GField.smul_vary`: `(e^{itB} V)^u = e^{it Ad_u B} V^u`.
* `CoreLean.WilsonLoop.GField.isCriticalOn_smul_iff`: for a function `F` with `F(V^u) = F(V)`, the
  field `V^u` is a critical point of `F` iff `V` is.

## References

* Core, `def:group`(i), `eq:gauge-transformation`, `prop:free-data`, `lem:norms`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The one-parameter subgroup of `Ad_u A` is conjugated**: `e^{it Ad_u A} = u e^{itA} u⁻¹` for
`u ∈ G`, `A ∈ 𝔤`. -/
theorem _root_.CoreLean.GaugeGroup.oneParam_Ad (u : G.carrier) {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A ∈ G.lie) (t : ℝ) :
    G.oneParam (GaugeGroup.Ad_mem_lie u.2 hA) t = u * G.oneParam hA t * u⁻¹ := by
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, GaugeGroup.coe_oneParam,
    GaugeGroup.coe_oneParam, expU_conj, Ad_smul]

namespace GField

variable {m : ℕ} {T : Finset (Fin 4 × Site m)}

/-- **A gauge transformation carries variations to variations**: `(e^{itB} V)^u = e^{it Ad_u B} V^u`
on the bonds of `T`, with `(Ad_u B)(b) = u(b₋) B(b) u(b₋)⁻¹`. -/
theorem smul_vary (u : GaugeTransform G.carrier m) (B : T → G.lie) (t : ℝ) (V : GField G m) :
    u • vary T B t V =
      vary T (fun b ↦ ⟨_, GaugeGroup.Ad_mem_lie (u b.1.2).2 (B b).2⟩) t (u • V) := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [vary_of_mem _ _ _ h, GaugeTransform.smul_apply, vary_of_mem _ _ _ h,
      GaugeTransform.smul_apply, GaugeGroup.oneParam_Ad _ (B ⟨(μ, x), h⟩).2]
    group
  · rw [vary_of_notMem _ _ _ h, GaugeTransform.smul_apply, vary_of_notMem _ _ _ h,
      GaugeTransform.smul_apply]

/-- **The critical points of a function invariant under `u` are carried to critical points by
`u`**, for the variations on every set `T` of bonds. -/
theorem IsCriticalOn.smul {F : GField G m → ℝ} {u : GaugeTransform G.carrier m}
    (hF : ∀ W, F (u • W) = F W) {V : GField G m} (hV : IsCriticalOn T F V) :
    IsCriticalOn T F (u • V) := fun B ↦ by
  refine (hV fun b ↦ ⟨_, GaugeGroup.Ad_mem_lie (u⁻¹ b.1.2).2 (B b).2⟩).congr_of_eventuallyEq
    (.of_forall fun t ↦ ?_)
  have e := smul_vary u⁻¹ B t (u • V)
  rw [inv_smul_smul] at e
  calc F (vary T B t (u • V)) = F (u • u⁻¹ • vary T B t (u • V)) := by rw [smul_inv_smul]
    _ = F (u⁻¹ • vary T B t (u • V)) := hF _
    _ = _ := congrArg F e

/-- **`V^u` is a critical point of a function invariant under `u` iff `V` is.** -/
theorem isCriticalOn_smul_iff {F : GField G m → ℝ} {u : GaugeTransform G.carrier m}
    (hF : ∀ W, F (u • W) = F W) {V : GField G m} :
    IsCriticalOn T F (u • V) ↔ IsCriticalOn T F V := by
  refine ⟨fun h ↦ ?_, .smul hF⟩
  have h' := h.smul (u := u⁻¹) fun W ↦ by rw [← hF, smul_inv_smul]
  rwa [inv_smul_smul] at h'

end GField

end WilsonLoop

end CoreLean

end
