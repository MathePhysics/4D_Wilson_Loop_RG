module

public import CoreLean.AverageHolo

@[expose] public section

/-!
# The exponent of a configuration relative to a reference configuration

Near a configuration `V₀`, every configuration `V` is `e^{iL(V)} V₀` (`AverageHolo.moveC`), with
`L(V) = (1/i) Log(V V₀⁻¹)` the exponent of `V` relative to `V₀` (`logRel`), which depends
continuously on `V` at `V₀` and vanishes there.  A map of the configurations is therefore
continuous at `V₀` as soon as its composite with `p ↦ e^{ip} V₀` is continuous at `p = 0`, which is
how the continuity in the configuration of the averages and of the maps built on them is obtained
from their analyticity along `p ↦ e^{ip} V₀`.

## Main definitions

* `CoreLean.RetainedUnit.logRel`: the exponent `L(V) = (1/i) Log(V V₀⁻¹)`.

## Main statements

* `CoreLean.RetainedUnit.continuousAt_logRel`, `logRel_self`: `L` is continuous at `V₀`, where it
  vanishes.
* `CoreLean.RetainedUnit.moveC_logRel`, `eventually_near_one`: `e^{iL(V)} V₀ = V` for `V` near `V₀`.
* `CoreLean.RetainedUnit.continuous_val`, `continuous_hol`, `continuous_expU`, `continuous_moveC`:
  the values and holonomies of a configuration, the exponential and `(V, B) ↦ e^{iB} V` are
  continuous.
* `CoreLean.AverageHolo.continuousAt_comp_moveC_iff`, `continuousAt_comp_moveC_prod_iff`: a map
  of the configurations (with a parameter) is continuous at `V₀` if and only if its composite with
  `p ↦ e^{ip} V₀` is continuous at `p = 0`.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open AxialReference AverageHolo LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section ConfigContinuity

variable {n : ℕ}

/-- `V ↦ V(b) V₀(b)⁻¹` is continuous, as a matrix, at every bond `b = (ν, z)`. -/
lemma continuous_relBond (V₀ : Config N n) (ν : Fin 4) (z : Site n) :
    Continuous fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) :=
  Units.continuous_val.comp (Continuous.mul (f := fun V : Config N n => V ν z)
    (g := fun _ => (V₀ ν z)⁻¹) (by fun_prop) continuous_const)

/-- `L(V) = (1/i)Log(V V₀⁻¹)`, the exponent of `V` relative to `V₀`. -/
def logRel (V₀ V : Config N n) : Form1 N n := fun ν z =>
  (1 / Complex.I : ℂ) • LogM (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat)

/-- The exponent of `V₀` relative to itself vanishes. -/
lemma logRel_self (V₀ : Config N n) : logRel V₀ V₀ = 0 := funext fun ν => funext fun z => by
  simp only [logRel, mul_inv_cancel, Units.val_one, CoreLean.LogM_one, smul_zero,
    Pi.zero_apply]

/-- The exponent relative to `V₀` is continuous at `V₀`. -/
lemma continuousAt_logRel (V₀ : Config N n) : ContinuousAt (logRel V₀) V₀ := by
  have h1 : ContinuousOn (LogM (N := N)) {W | ‖W - 1‖ < 1} := analyticOnNhd_LogM.continuousOn
  refine continuousAt_pi.2 fun ν => continuousAt_pi.2 fun z => ?_
  have h2 := continuous_relBond V₀ ν z
  have h3 : ContinuousAt (LogM (N := N)) (((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) := by
    refine h1.continuousAt (IsOpen.mem_nhds ?_ ?_)
    · exact isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
    · change ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
      rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact (ContinuousAt.comp (g := LogM (N := N))
    (f := fun V : Config N n => (((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat))
    (x := V₀) h3 h2.continuousAt).const_smul (1 / Complex.I : ℂ)

/-- `e^{iL(V)}V₀ = V` when every `V V₀⁻¹` lies within `1` of `id`. -/
lemma moveC_logRel {V₀ V : Config N n}
    (hV : ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1) :
    moveC V₀ (logRel V₀ V) = V := funext fun ν => funext fun z => by
  apply Units.ext
  have hV' : ‖((V ν z : GLN) : Mat) * (((V₀ ν z)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    have := hV ν z; rwa [Units.val_mul] at this
  simp only [moveC, logRel, Units.val_mul, expU_val, smul_smul]
  rw [show Complex.I * (1 / Complex.I) = 1 by field_simp, one_smul, exp_LogM hV', mul_assoc,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- Near `V₀`, every `V V₀⁻¹` lies within `1` of `id`, so that `e^{iL(V)}V₀ = V`
(`moveC_logRel`). -/
lemma eventually_near_one [NeZero n] (V₀ : Config N n) :
    ∀ᶠ V in 𝓝 V₀, ∀ ν z, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := by
  have : ∀ ν z, ∀ᶠ V in 𝓝 V₀, ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1 := fun ν z => by
    have hc : Continuous fun V : Config N n => ‖(((V ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ :=
      ((continuous_relBond V₀ ν z).sub continuous_const).norm
    refine hc.continuousAt.eventually (gt_mem_nhds ?_)
    change ‖(((V₀ ν z * (V₀ ν z)⁻¹ : GLN)) : Mat) - 1‖ < 1
    rw [mul_inv_cancel, Units.val_one, sub_self, norm_zero]; exact one_pos
  exact Filter.eventually_all.2 fun ν => Filter.eventually_all.2 fun z => this ν z

/-- The value `V(t)` of a configuration on an oriented bond `t` is continuous in `V`. -/
lemma continuous_val (t : Bond n) : Continuous fun V : Config N n => V.val t := by
  have h1 : ∀ (μ : Fin 4) (z : Site n), Continuous fun V : Config N n => V μ z := fun μ z =>
    (continuous_apply z).comp (continuous_apply μ)
  unfold Config.val
  split_ifs
  · exact h1 _ _
  · exact (h1 _ _).inv

/-- The holonomy `V(γ)` of a configuration along a path `γ` is continuous in `V`. -/
lemma continuous_hol [NeZero n] : ∀ γ : List (Bond n), Continuous fun V : Config N n => V.hol γ
  | [] => by simp only [Config.hol, List.map_nil, List.prod_nil]; exact continuous_const
  | t :: γ => by
    have e : (fun V : Config N n => V.hol (t :: γ)) = fun V => V.val t * V.hol γ :=
      funext fun V => hol_cons (U := V) t γ
    rw [e]
    exact (continuous_val t).mul (continuous_hol γ)

/-- The matrix exponential is continuous. -/
lemma continuous_exp_mat : Continuous (NormedSpace.exp : Mat → Mat) :=
  continuous_iff_continuousAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℂ) x).continuousAt

/-- `X ↦ e^X`, as an invertible matrix, is continuous. -/
lemma continuous_expU : Continuous fun X : Mat => expU X := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · have e : (Units.val ∘ fun X : Mat => expU X) = NormedSpace.exp := funext fun X => expU_val X
    rw [e]; exact continuous_exp_mat
  · have e : (fun X : Mat => (((expU X)⁻¹ : GLN) : Mat)) = fun X => NormedSpace.exp (-X) :=
      funext fun X => by rw [expU_inv, expU_val]
    rw [e]; exact continuous_exp_mat.comp continuous_neg

/-- `(V, B) ↦ e^{iB}V` is continuous. -/
lemma continuous_moveC : Continuous fun q : Config N n × Form1 N n => moveC q.1 q.2 := by
  refine continuous_pi fun ρ => continuous_pi fun z => ?_
  have h2 : Continuous fun q : Config N n × Form1 N n => q.2 ρ z :=
    (continuous_apply z).comp ((continuous_apply ρ).comp continuous_snd)
  have h1 : Continuous fun q : Config N n × Form1 N n => q.1 ρ z :=
    (continuous_apply z).comp ((continuous_apply ρ).comp continuous_fst)
  exact Continuous.mul (f := fun q : Config N n × Form1 N n => expU (Complex.I • q.2 ρ z))
    (g := fun q : Config N n × Form1 N n => q.1 ρ z)
    (continuous_expU.comp (h2.const_smul Complex.I)) h1

end ConfigContinuity

end RetainedUnit

/-! ### Continuity in the configuration from continuity along `p ↦ e^{ip} V₀` -/

namespace AverageHolo

/-- `e^{i0} U = U`: the moved configuration at `B = 0` is the configuration.  The same as
upstream's `CoreLean.RelativeAverage.moveC_zero` (`RelativeAverageLinear.lean`), which this file
does not import. -/
@[simp]
theorem moveC_zero {n : ℕ} (U : Config N n) : moveC U 0 = U := by
  funext ρ z
  ext : 1
  simp [moveC, expU]

variable {n : ℕ} [NeZero n] {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- **Continuity in the configuration, with a parameter, is continuity along `p ↦ e^{ip} V₀`**:
`f` is continuous at `(V₀, e₀)` if and only if `(p, e) ↦ f(e^{ip} V₀, e)` is continuous at
`(0, e₀)`.  Near `V₀` every configuration is `e^{ip} V₀` with `p = (1/i) log(V V₀⁻¹)` continuous in
`V` and `0` at `V₀` (`RetainedUnit.logRel`); conversely `(V, B) ↦ e^{iB} V` is continuous
(`RetainedUnit.continuous_moveC`). -/
theorem continuousAt_comp_moveC_prod_iff {f : Config N n × E → X} {V₀ : Config N n} {e₀ : E} :
    ContinuousAt (fun q : Form1 N n × E ↦ f (moveC V₀ q.1, q.2)) (0, e₀) ↔
      ContinuousAt f (V₀, e₀) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp : ContinuousAt (fun q : Config N n × E ↦ (RetainedUnit.logRel V₀ q.1, q.2)) (V₀, e₀) :=
      ((RetainedUnit.continuousAt_logRel V₀).comp_of_eq continuousAt_fst rfl).prodMk
        continuousAt_snd
    refine (h.comp_of_eq hp (by simp [RetainedUnit.logRel_self])).congr ?_
    filter_upwards [continuousAt_fst.eventually (RetainedUnit.eventually_near_one V₀)] with q hq
    simp only [Function.comp_apply, RetainedUnit.moveC_logRel hq]
  · have hm : ContinuousAt (fun q : Form1 N n × E ↦ (moveC V₀ q.1, q.2)) (0, e₀) :=
      ((RetainedUnit.continuous_moveC.comp (continuous_const.prodMk continuous_fst)).prodMk
        continuous_snd).continuousAt
    exact h.comp_of_eq hm (by simp)

/-- **Continuity in the configuration is continuity along `p ↦ e^{ip} V₀`**: `f` is continuous at
`V₀` if and only if `p ↦ f(e^{ip} V₀)` is continuous at `0`. -/
theorem continuousAt_comp_moveC_iff {f : Config N n → X} {V₀ : Config N n} :
    ContinuousAt (fun p ↦ f (moveC V₀ p)) 0 ↔ ContinuousAt f V₀ :=
  ⟨fun h ↦ (continuousAt_comp_moveC_prod_iff (E := Unit) (f := fun q ↦ f q.1) (e₀ := ())).1
      (h.comp_of_eq continuousAt_fst rfl) |>.comp_of_eq
        (continuousAt_id.prodMk continuousAt_const) rfl,
    fun h ↦ h.comp_of_eq (RetainedUnit.continuous_moveC.comp
      (continuous_const.prodMk continuous_id)).continuousAt (moveC_zero V₀)⟩

end AverageHolo
end CoreLean
