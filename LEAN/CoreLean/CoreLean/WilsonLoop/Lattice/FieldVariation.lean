module

public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# Variations of a gauge field on a set of bonds and their critical points

For a set `T` of positive bonds and a function `B` on `T` with values in the Lie algebra `𝔤`,
the variation `e^{itB} V` of a gauge field `V` multiplies `V(b)` by `e^{itB(b)}` on the bonds `b`
of `T` and leaves the other bonds alone.  A field is a *critical point* of a function `F` of the
field for the variations on `T` if `t ↦ F(e^{itB} V)` has the derivative `0` at `t = 0` for
every `B` (Core, `prop:free-data`(i), `def:group`(i)).

## Main definitions

* `CoreLean.WilsonLoop.GField.vary T B t V`: the variation `e^{itB} V` on the bonds of `T`.
* `CoreLean.WilsonLoop.GField.IsCriticalOn T F V`: `V` is a critical point of `F` for the
  variations on `T`.

## Main statements

* `GField.vary_zero`, `GField.vary_add`: `t ↦ e^{itB}` is an action of `ℝ` on the fields.
* `GField.vary_zero_left`: the variation by `B = 0` is the identity.
* `GField.vary_mem_extensions`: the variation is an extension of the field into `T`.
* `GField.continuous_vary`: the variation is continuous in `t` and the field.

## References

* Core, `def:group`(i), `prop:free-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} (T : Finset (Fin 4 × Site m))

/-- **The variation `e^{itB} V` of a gauge field on the bonds of `T`** (Core, `def:group`(i),
`prop:free-data`), for `B` on `T` with values in `𝔤`: `V(b)` is multiplied by `e^{itB(b)}` on
the bonds `b` of `T`, and the field is not changed off `T`. -/
def vary (B : T → G.lie) (t : ℝ) (V : GField G m) : GField G m :=
  glue T (fun c ↦ G.oneParam (B c).2 t * V c.1.1 c.1.2) V

/-- **A critical point for the variations on `T`** (Core, `prop:free-data`(i)): for every `B` on
the bonds of `T` with values in `𝔤`, the function `t ↦ F(e^{itB} V)` has the derivative `0` at
`t = 0`. -/
def IsCriticalOn (F : GField G m → ℝ) (V : GField G m) : Prop :=
  ∀ B : T → G.lie, HasDerivAt (fun t ↦ F (vary T B t V)) 0 0

variable {T}

/-- On a bond `b` of `T`, the variation is `e^{itB(b)} V(b)`. -/
theorem vary_of_mem (B : T → G.lie) (t : ℝ) (V : GField G m) {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∈ T) : vary T B t V μ x = G.oneParam (B ⟨(μ, x), h⟩).2 t * V μ x :=
  glue_of_mem h

/-- The variation does not change the field off `T`. -/
theorem vary_of_notMem (B : T → G.lie) (t : ℝ) (V : GField G m) {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∉ T) : vary T B t V μ x = V μ x :=
  glue_of_notMem h

@[simp]
theorem vary_zero (B : T → G.lie) (V : GField G m) : vary T B 0 V = V := by
  simp only [vary, GaugeGroup.oneParam_zero, one_mul]
  exact glue_restrict V

/-- The variation by `0` does not change the field. -/
theorem vary_zero_left (t : ℝ) (V : GField G m) :
    vary T (fun _ ↦ ⟨0, G.zero_mem_lie⟩) t V = V := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [vary_of_mem _ _ _ h]
    refine (congrArg (· * V μ x) (Subtype.ext ?_)).trans (one_mul _)
    rw [GaugeGroup.coe_oneParam, smul_zero]
    exact Units.ext (by simp)
  · exact vary_of_notMem _ _ _ h

/-- `e^{i(s + t)B} V = e^{isB} e^{itB} V`. -/
theorem vary_add (B : T → G.lie) (s t : ℝ) (V : GField G m) :
    vary T B (s + t) V = vary T B s (vary T B t V) := by
  funext μ x
  by_cases h : (μ, x) ∈ T
  · rw [vary_of_mem _ _ _ h, vary_of_mem _ _ _ h, vary_of_mem _ _ _ h, GaugeGroup.oneParam_add,
      mul_assoc]
  · rw [vary_of_notMem _ _ _ h, vary_of_notMem _ _ _ h, vary_of_notMem _ _ _ h]

/-- The variation is an extension of the field into `T`. -/
theorem vary_mem_extensions (B : T → G.lie) (t : ℝ) (V : GField G m) :
    vary T B t V ∈ extensions T V :=
  glue_mem_extensions T _ V

/-- The variation is continuous in `t` and in the field. -/
theorem continuous_vary (B : T → G.lie) :
    Continuous fun p : ℝ × GField G m ↦ vary T B p.1 p.2 := by
  refine (continuous_glue T).comp (Continuous.prodMk (continuous_pi fun c ↦ ?_) continuous_snd)
  exact ((GaugeGroup.continuous_oneParam (B c).2).comp continuous_fst).mul
    ((_root_.continuous_apply c.1.2).comp ((_root_.continuous_apply c.1.1).comp continuous_snd))

end GField

end WilsonLoop

end CoreLean

end
