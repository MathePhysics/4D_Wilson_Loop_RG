module

public import CoreLean.WilsonLoop.Core.AverageLatticeSymmComplex
public import CoreLean.WilsonLoop.Core.WalkTermFamily
public import CoreLean.WilsonLoop.ForMathlib.Analysis.LocallyConvex.FiniteDimensional

/-!
# Continuous block seminorms and linear gauge actions — `def:block-bounds`

The kinds of objects of the walk expansions (upstream's `WalkFamilies.ObjKind`: sources, fields and
data) carry block norms `[f]_y` at the points `y` of `𝐁`, a restriction `1_X` to a set of sites, and
the adjoint action of gauge transformations.  In the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:block-bounds`) the block norms are maxima of
norms and of Hölder moduli of the values on a
block and its neighbourhood, on finite-dimensional spaces, and `1_X` sets the values off `X` to
zero.  Upstream's `ObjKind.IsBlockNorm` records three properties of the block norms (nonnegative,
homogeneous, dominating the norm); `ObjKind.IsBlockSeminorm` (`Core/WalkTermFamily.lean`) adds the
triangle inequality.  This file adds the remaining properties which the bounds of series of walk
terms use, each as its own predicate, so that every statement takes only what it uses.

## Main definitions

* `WalkFamilies.ObjKind.IsBlockSeminorm.seminorm`: the block norm at a point as a Mathlib
  `Seminorm`.
* `WalkFamilies.ObjKind.IsContinuousBlockSeminorm`: block seminorms bounded by a multiple of the
  norm at each point, hence continuous.
* `WalkFamilies.ObjKind.RestCompat`: `1_X 1_Y = 1_X` for `X ⊆ Y`.
* `WalkFamilies.ObjKind.IsLocallyUniform`: block norms whose constants `[f]_y ≤ C‖f‖` and
  `‖f‖ ≤ CΣ_y[f]_y` are locally uniform in the configuration.
* `WalkFamilies.ObjKind.IsUniformlyDominating`: `‖f‖ ≤ CΣ_y[f]_y` with one `C` for all the
  configurations.
* `WalkFamilies.ObjKind.IsPointwise`: objects which are families of matrices at sites, restricted
  and acted on position by position.
* `WalkFamilies.ObjKind.IsLinearAction`, `WalkFamilies.ObjKind.IsLinearAction.actCLM`: gauge
  transformations acting by continuous linear maps.
* `WalkFamilies.ObjKind.IsMulAction`: gauge transformations acting by a group action;
  `WalkFamilies.ObjKind.IsLinearAction.actCLE`: a linear group action as continuous linear
  equivalences.
* `WalkFamilies.ObjKind.IsPointwise.actLinearMap`, `WalkFamilies.ObjKind.IsPointwise.actCLE`: the
  gauge action on families of matrices at sites, as a linear map and as a continuous linear
  equivalence.

## Main statements

* `WalkFamilies.ObjKind.IsBlockNorm.isBlockSeminorm_of_isSeminormKind`,
  `WalkFamilies.ObjKind.IsSeminormKind.isLinearAction` extract the block seminorm and
  linear action from upstream's hypotheses in `lem:real-walk-families`(ii).

* `WalkFamilies.ObjKind.IsContinuousBlockSeminorm.blk_tsum_le`: `[Σ_ι f_ι]_y ≤ Σ_ι [f_ι]_y`.
* `WalkFamilies.ObjKind.IsBlockNorm.summable_of_summable_blk`: a series converges if the series of
  its block norms converge, in a complete space.
* `WalkFamilies.ObjKind.IsBlockSeminorm.isContinuousBlockSeminorm`: on finite-dimensional spaces
  block seminorms are continuous.
* `WalkFamilies.ObjKind.IsContinuousBlockSeminorm.isLocallyUniform`: block norms which do not
  depend on the configuration have locally uniform constants.
* `WalkFamilies.ObjKind.IsBlockSeminorm.isLocallyUniform_of_continuous`: block seminorms on a
  finite-dimensional space which are continuous in the configuration and uniformly dominating
  have locally uniform constants.
* `WalkFamilies.ObjKind.IsLocallyUniform.isContinuousBlockSeminorm`: block seminorms with locally
  uniform constants are continuous.
* `WalkFamilies.ObjKind.IsPointwise.restCompat`, `IsPointwise.isLinearAction`,
  `IsPointwise.isUniformlyDominating`: for families of matrices at finitely many positions, the
  restrictions are compatible with the inclusions, the gauge actions are continuous and linear,
  and a bound of each value by a block norm makes the block norms uniformly dominating.
* `WalkFamilies.ObjKind.IsLinearAction.map_tsum_of_isMulAction`: a linear group action commutes
  with every `tsum`, convergent or not.
* `WalkFamilies.ObjKind.IsPointwise.isMulAction`: on families of matrices at sites the gauge
  transformations act by a group action.

## References

* Core, `def:block-bounds`, `lem:walk-expansion-parameters`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies.ObjKind

open Lattices SeqDom SequenceAverages

variable {N : ℕ} {S : SeqDom} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {κ : ObjKind (N := N) (S := S) E}

/-- The block norm at a point as a seminorm. -/
def IsBlockSeminorm.seminorm (h : κ.IsBlockSeminorm) (U : Config N (SequenceAverages.N0 S))
    (y : WalkLocal.Bp S) : Seminorm ℂ E :=
  Seminorm.of (fun f ↦ κ.blk U f y) (fun f g ↦ h.add_le U f g y) (fun c f ↦ h.smul U c f y)

@[simp]
theorem IsBlockSeminorm.seminorm_apply (h : κ.IsBlockSeminorm)
    (U : Config N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) (f : E) :
    h.seminorm U y f = κ.blk U f y :=
  rfl

/-- **Block norms which are continuous seminorms** (Core, `def:block-bounds`: maxima of norms of the
values on a block and its neighbourhood, on finite-dimensional spaces): seminorms
(`ObjKind.IsBlockSeminorm`) which are bounded by a multiple of the norm at each point, hence
continuous (`IsContinuousBlockSeminorm.continuous_blk`). -/
structure IsContinuousBlockSeminorm (κ : ObjKind (N := N) (S := S) E) : Prop
    extends κ.IsBlockSeminorm where
  /-- `[f]_y ≤ C‖f‖`. -/
  le_norm : ∀ U y, ∃ C : ℝ, ∀ f, κ.blk U f y ≤ C * ‖f‖

/-- **The restrictions are compatible with the inclusions**: `1_X(1_Y f) = 1_X f` for `X ⊆ Y` (Core,
`def:block-bounds`: `1_X` sets the values off `X` to zero). -/
def RestCompat (κ : ObjKind (N := N) (S := S) E) : Prop :=
  ∀ X Y f, X ⊆ Y → κ.rest X (κ.rest Y f) = κ.rest X f

namespace IsContinuousBlockSeminorm

variable (h : κ.IsContinuousBlockSeminorm) (U : Config N (SequenceAverages.N0 S))
  (y : WalkLocal.Bp S)
include h

/-- **The block norm at a point is continuous.** -/
theorem continuous_blk : Continuous fun f ↦ κ.blk U f y :=
  let ⟨_, hC⟩ := h.le_norm U y
  (h.toIsBlockSeminorm.seminorm U y).continuous_of_le_mul_norm hC

/-- **The block norm of a series is at most the series of the block norms**
(`[Σ_ι f_ι]_y ≤ Σ_ι [f_ι]_y`); if the series does not converge, its sum is `0`. -/
theorem blk_tsum_le {ι : Type*} {t : ι → E} (ht : Summable fun i ↦ κ.blk U (t i) y) :
    κ.blk U (∑' i, t i) y ≤ ∑' i, κ.blk U (t i) y := by
  have h0 : κ.blk U 0 y = 0 := map_zero (h.toIsBlockSeminorm.seminorm U y)
  by_cases hs : Summable t
  · refine le_of_tendsto ((h.continuous_blk U y).continuousAt.tendsto.comp hs.hasSum)
      (Filter.Eventually.of_forall fun u ↦ ?_)
    calc κ.blk U (∑ i ∈ u, t i) y ≤ ∑ i ∈ u, κ.blk U (t i) y :=
          Finset.le_sum_of_subadditive (fun f ↦ κ.blk U f y) h0.le
            (fun f g ↦ h.add_le U f g y) u t
      _ ≤ ∑' i, κ.blk U (t i) y := ht.sum_le_tsum u fun i _ ↦ h.nonneg U (t i) y
  · rw [tsum_eq_zero_of_not_summable hs, h0]
    exact tsum_nonneg fun i ↦ h.nonneg U (t i) y

/-- **One constant for all the points**: `[f]_y ≤ C‖f‖` for every `y ∈ 𝐁`, `𝐁` being finite. -/
theorem exists_le_mul_norm : ∃ C : ℝ, ∀ f y, κ.blk U f y ≤ C * ‖f‖ := by
  choose C hC using h.le_norm U
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  exact ⟨M, fun f y ↦ (hC y f).trans (mul_le_mul_of_nonneg_right (hM ⟨y, rfl⟩) (norm_nonneg f))⟩

end IsContinuousBlockSeminorm

/-- **On a finite-dimensional space, block seminorms are continuous** (Core, `def:block-bounds`:
the objects are functions on finite sets with values in `M_N(ℂ)`). -/
theorem IsBlockSeminorm.isContinuousBlockSeminorm [FiniteDimensional ℂ E]
    (h : κ.IsBlockSeminorm) : κ.IsContinuousBlockSeminorm where
  toIsBlockSeminorm := h
  le_norm U y := (h.seminorm U y).exists_le_mul_norm_of_finiteDimensional

/-- **A series converges if the series of its block norms converge** (in a complete space), the
block norms dominating the norm. -/
theorem IsBlockNorm.summable_of_summable_blk [CompleteSpace E] (h : κ.IsBlockNorm)
    (U : Config N (SequenceAverages.N0 S)) {ι : Type*} {t : ι → E}
    (ht : ∀ y, Summable fun i ↦ κ.blk U (t i) y) : Summable t := by
  obtain ⟨C, hC⟩ := h.dominates U
  exact Summable.of_norm_bounded ((summable_sum fun y _ ↦ ht y).mul_left C) fun i ↦ hC (t i)

/-! ### Constants which are locally uniform in the configuration -/

open Filter Topology in
/-- **Block norms with constants which are locally uniform in the configuration** (Core,
`def:block-bounds`: the block norms of the fields are formed with the transports and the covariant
differences of the configuration, which are continuous in it; those of the sources and the data do
not depend on it): near every configuration `U₀` there are constants with `[f]_y ≤ C‖f‖` and
`‖f‖ ≤ C Σ_y [f]_y`.  The holomorphy of an operator with parameters in the moved field `A'`
(`lem:walk-expansion-parameters`(ii)) bounds its terms in the norm through the block norms at the
moved configurations `e^{ia₀A'}U`, which needs these bounds uniformly near the configuration. -/
structure IsLocallyUniform (κ : ObjKind (N := N) (S := S) E) : Prop where
  /-- `[f]_y ≤ C‖f‖` near `U₀`. -/
  le_norm : ∀ U₀ : Config N (SequenceAverages.N0 S), ∃ C : ℝ, ∀ᶠ U in 𝓝 U₀, ∀ f y,
    κ.blk U f y ≤ C * ‖f‖
  /-- `‖f‖ ≤ C Σ_y [f]_y` near `U₀`. -/
  dominates : ∀ U₀ : Config N (SequenceAverages.N0 S), ∃ C : ℝ, ∀ᶠ U in 𝓝 U₀, ∀ f,
    ‖f‖ ≤ C * ∑ y, κ.blk U f y

/-- **One constant for all the points at a configuration**: `[f]_y ≤ C‖f‖` for every `y ∈ 𝐁`. -/
theorem IsLocallyUniform.exists_le_mul_norm (hu : κ.IsLocallyUniform)
    (U : Config N (SequenceAverages.N0 S)) : ∃ C : ℝ, ∀ f y, κ.blk U f y ≤ C * ‖f‖ :=
  (hu.le_norm U).imp fun _ hC ↦ hC.self_of_nhds

/-- **Block seminorms with locally uniform constants are continuous.** -/
theorem IsLocallyUniform.isContinuousBlockSeminorm (hu : κ.IsLocallyUniform)
    (h : κ.IsBlockSeminorm) : κ.IsContinuousBlockSeminorm where
  toIsBlockSeminorm := h
  le_norm U y := (hu.exists_le_mul_norm U).imp fun _ hC f ↦ hC f y

/-- **A dominating constant which does not depend on the configuration**: `‖f‖ ≤ C Σ_y [f]_y` with
one `C` for all the configurations (Core, `def:block-bounds`: the norm of a source or a field at a
site is bounded by its block norm at the point of `𝐁` whose block contains the site, times the
spacing there). -/
def IsUniformlyDominating (κ : ObjKind (N := N) (S := S) E) : Prop :=
  ∃ C, ∀ U f, ‖f‖ ≤ C * ∑ y, κ.blk U f y

/-- A dominating constant for all the configurations is one at each configuration. -/
theorem IsUniformlyDominating.dominates (h : κ.IsUniformlyDominating)
    (U : Config N (SequenceAverages.N0 S)) : ∃ C, ∀ f, ‖f‖ ≤ C * ∑ y, κ.blk U f y :=
  h.imp fun _ hC ↦ hC U

open Filter Topology in
/-- **Block seminorms which are continuous in the configuration** (the fields of
`def:block-bounds`(ii), formed with the transports and the covariant differences of the
configuration), on a finite-dimensional space and with a dominating constant which does not depend
on the configuration, have locally uniform constants: `[f]_y ≤ C‖f‖` near a configuration follows
from the continuity at the vectors of a basis (`Seminorm.exists_eventually_le_mul_norm`). -/
theorem IsBlockSeminorm.isLocallyUniform_of_continuous [FiniteDimensional ℂ E]
    (h : κ.IsBlockSeminorm) (hc : ∀ f y, Continuous fun U ↦ κ.blk U f y)
    (hd : κ.IsUniformlyDominating) : κ.IsLocallyUniform where
  le_norm U₀ := by
    choose C hC using fun y ↦ Seminorm.exists_eventually_le_mul_norm (l := 𝓝 U₀)
      (fun U ↦ h.seminorm U y) fun f ↦ ⟨κ.blk U₀ f y + 1,
        ((hc f y).continuousAt.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ ↦ le_of_lt⟩
    obtain ⟨M, hM⟩ := Finite.bddAbove_range C
    exact ⟨M, (eventually_all.2 hC).mono fun U hU f y ↦
      (hU y f).trans (mul_le_mul_of_nonneg_right (hM ⟨y, rfl⟩) (norm_nonneg f))⟩
  dominates _ := hd.imp fun _ hC ↦ Eventually.of_forall hC

/-- **Continuous block seminorms which do not depend on the configuration** (the sources and the
data of `def:block-bounds`) have locally uniform constants. -/
theorem IsContinuousBlockSeminorm.isLocallyUniform (h : κ.IsContinuousBlockSeminorm)
    (hU : ∀ U U' f y, κ.blk U f y = κ.blk U' f y) : κ.IsLocallyUniform where
  le_norm U₀ := (h.exists_le_mul_norm U₀).imp fun _ hC ↦
    Filter.Eventually.of_forall fun U f y ↦ hU U U₀ f y ▸ hC f y
  dominates U₀ := (h.dominates U₀).imp fun _ hC ↦
    Filter.Eventually.of_forall fun U f ↦ by simpa only [hU U U₀] using hC f

/-! ### Gauge transformations acting linearly -/

/-- **The gauge transformations act by continuous linear maps** (Core, `def:walk-expansion` (W2):
the adjoint action `f ↦ Ad_u f` at the sites of the lattices concerned).  The covariance of an
operator with parameters (`lem:walk-expansion-parameters`(ii)) carries the covariance of its terms
through the series, which needs the action to be linear and continuous.  The action as a
continuous linear map is `IsLinearAction.actCLM`. -/
structure IsLinearAction (κ : ObjKind (N := N) (S := S) E) : Prop where
  /-- The action of a gauge transformation is linear. -/
  isLinearMap : ∀ u, IsLinearMap ℂ (κ.act u)
  /-- The action of a gauge transformation is continuous. -/
  continuous : ∀ u, Continuous (κ.act u)

namespace IsLinearAction

variable (h : κ.IsLinearAction) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The action of a gauge transformation as a continuous linear map.** -/
def actCLM : E →L[ℂ] E :=
  ⟨(h.isLinearMap u).mk', h.continuous u⟩

@[simp]
theorem coe_actCLM : ⇑(h.actCLM u) = κ.act u :=
  rfl

theorem actCLM_apply (f : E) : h.actCLM u f = κ.act u f :=
  rfl

/-- Gauge actions given by continuous linear maps are linear actions. -/
theorem of_continuousLinearMap (L : (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) →
    E →L[ℂ] E) (hL : ∀ u, ⇑(L u) = κ.act u) : κ.IsLinearAction where
  isLinearMap u := hL u ▸ (L u).toLinearMap.isLinear
  continuous u := hL u ▸ (L u).continuous

include h

theorem map_add (f g : E) : κ.act u (f + g) = κ.act u f + κ.act u g :=
  (h.actCLM u).map_add f g

theorem map_smul (c : ℂ) (f : E) : κ.act u (c • f) = c • κ.act u f :=
  (h.actCLM u).map_smul c f

theorem map_zero : κ.act u 0 = 0 :=
  (h.actCLM u).map_zero

/-- **A gauge transformation acts on a series termwise**, the series converging. -/
theorem map_tsum {ι : Type*} {f : ι → E} (hf : Summable f) :
    κ.act u (∑' i, f i) = ∑' i, κ.act u (f i) :=
  (h.actCLM u).map_tsum hf

end IsLinearAction

/-- **The block seminorm in `lem:real-walk-families`(ii)**. The triangle inequality is
the only further property of the block norms needed for the mean in (W1). -/
theorem IsBlockNorm.isBlockSeminorm_of_isSeminormKind (h : κ.IsBlockNorm)
    (hs : κ.IsSeminormKind) : κ.IsBlockSeminorm where
  toIsBlockNorm := h
  add_le := hs.add_le

/-- **The linear action in `lem:real-walk-families`(ii)**, supplied by upstream's
`IsSeminormKind.act_clm`. -/
theorem IsSeminormKind.isLinearAction (h : κ.IsSeminormKind) : κ.IsLinearAction := by
  choose L hL using h.act_clm
  exact IsLinearAction.of_continuousLinearMap L fun u ↦ (funext (hL u)).symm

/-! ### Gauge transformations acting by a group action -/

/-- **The gauge transformations act by a group action** (Core, `def:walk-expansion`: the adjoint
action of (W2), `Ad_1 = 1` and `Ad_{uv} = Ad_u Ad_v` at every site): the trivial gauge
transformation acts trivially, and a product acts as the composition.  Every gauge transformation
then acts bijectively, with inverse the action of `u⁻¹` (`IsMulAction.act_inv_act`); together
with `IsLinearAction` the action is a continuous linear equivalence (`IsLinearAction.actCLE`).
This carries a covariance through a series which need not converge. -/
structure IsMulAction (κ : ObjKind (N := N) (S := S) E) : Prop where
  /-- The trivial gauge transformation acts trivially. -/
  act_one : ∀ f, κ.act 1 f = f
  /-- A product of gauge transformations acts as the composition of their actions. -/
  act_mul : ∀ u v f, κ.act (u * v) f = κ.act u (κ.act v f)

namespace IsMulAction

variable (h : κ.IsMulAction) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
include h

theorem act_inv_act (f : E) : κ.act u⁻¹ (κ.act u f) = f := by
  rw [← h.act_mul, inv_mul_cancel, h.act_one]

theorem act_act_inv (f : E) : κ.act u (κ.act u⁻¹ f) = f := by
  rw [← h.act_mul, mul_inv_cancel, h.act_one]

theorem act_bijective : Function.Bijective (κ.act u) :=
  ⟨Function.LeftInverse.injective (h.act_inv_act u),
    Function.RightInverse.surjective (h.act_act_inv u)⟩

end IsMulAction

namespace IsLinearAction

variable (h : κ.IsLinearAction) (hm : κ.IsMulAction)
  (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The action of a gauge transformation as a continuous linear equivalence**, for a linear
group action, with inverse the action of `u⁻¹`. -/
def actCLE : E ≃L[ℂ] E where
  __ := h.actCLM u
  invFun := κ.act u⁻¹
  left_inv := hm.act_inv_act u
  right_inv := hm.act_act_inv u
  continuous_toFun := h.continuous u
  continuous_invFun := h.continuous u⁻¹

@[simp]
theorem coe_actCLE : ⇑(h.actCLE hm u) = κ.act u :=
  rfl

@[simp]
theorem coe_actCLE_symm : ⇑(h.actCLE hm u).symm = κ.act u⁻¹ :=
  rfl

theorem actCLE_apply (f : E) : h.actCLE hm u f = κ.act u f :=
  rfl

@[simp]
theorem toContinuousLinearMap_actCLE : (h.actCLE hm u : E →L[ℂ] E) = h.actCLM u :=
  rfl

include h hm in
/-- **A gauge transformation acts on every series termwise** for a linear group action, whether
the series converges or not (a divergent series and its transform, which diverges too, both have
the `tsum` `0`). -/
theorem map_tsum_of_isMulAction {ι : Type*} (f : ι → E) :
    κ.act u (∑' i, f i) = ∑' i, κ.act u (f i) :=
  (h.actCLE hm u).map_tsum

end IsLinearAction

/-! ### Objects which are families of matrices at sites -/

/-- **Objects which are families of matrices at sites** (Core, `def:block-bounds`: the sources, the
fields and the data are functions on sites or on bonds with values in `M_N(ℂ)`; `1_X` sets the
values off `X` to zero, and a gauge transformation `u` acts by `Ad_{u(x)}` at the site `x`): an
injective linear map `e : E → (ι → M_N(ℂ))` to the values at positions `c ∈ ι` lying at the sites
`π c`, through which the restrictions and the gauge actions act position by position. -/
structure IsPointwise (κ : ObjKind (N := N) (S := S) E) {ι : Type*}
    (π : ι → Site (SequenceAverages.N0 S)) (e : E →ₗ[ℂ] ι → Matrix (Fin N) (Fin N) ℂ) : Prop where
  injective : Function.Injective e
  rest_apply : ∀ X f, e (κ.rest X f) = (π ⁻¹' X).indicator (e f)
  act_apply : ∀ u f c, e (κ.act u f) c = Ad (u (π c)) (e f c)

namespace IsPointwise

variable {ι : Type*} {π : ι → Site (SequenceAverages.N0 S)}
  {e : E →ₗ[ℂ] ι → Matrix (Fin N) (Fin N) ℂ} (h : κ.IsPointwise π e)
include h

/-- The restrictions of families of matrices at sites are compatible with the inclusions. -/
theorem restCompat : κ.RestCompat := fun X Y f hXY ↦ h.injective <| by
  rw [h.rest_apply, h.rest_apply, h.rest_apply, Set.indicator_indicator,
    Set.inter_eq_left.2 (Set.preimage_mono hXY)]

/-- Families of matrices at finitely many positions form a finite-dimensional space. -/
theorem finiteDimensional [Finite ι] : FiniteDimensional ℂ E :=
  Module.Finite.of_injective e h.injective

/-- **The gauge action on families of matrices at sites, as a linear map**: `Ad_{u(π c)}` at
every position `c`. -/
def actLinearMap (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    E →ₗ[ℂ] E where
  toFun := κ.act u
  map_add' f g := h.injective <| funext fun c ↦ by
    simp only [map_add, Pi.add_apply, h.act_apply, Ad_add]
  map_smul' a f := h.injective <| funext fun c ↦ by
    simp only [map_smul, Pi.smul_apply, h.act_apply, Ad_smul, RingHom.id_apply]

@[simp]
theorem coe_actLinearMap (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ⇑(h.actLinearMap u) = κ.act u :=
  rfl

/-- Gauge transformations act on families of matrices at finitely many positions by continuous
linear maps. -/
theorem isLinearAction [Finite ι] : κ.IsLinearAction :=
  have := h.finiteDimensional
  .of_continuousLinearMap (fun u ↦ (h.actLinearMap u).toContinuousLinearMap) fun _ ↦ rfl

/-- **The gauge action on families of matrices at sites is a group action**: `Ad_1 = 1` and
`Ad_{uv} = Ad_u Ad_v` at every position. -/
theorem isMulAction : κ.IsMulAction where
  act_one f := h.injective <| funext fun c ↦ by rw [h.act_apply, Pi.one_apply, Ad_one]
  act_mul u v f := h.injective <| funext fun c ↦ by
    rw [h.act_apply, h.act_apply, h.act_apply, Pi.mul_apply, Ad_mul]

/-- **The gauge action on families of matrices at finitely many positions, as a continuous linear
equivalence**, with inverse the action of `u⁻¹`. -/
def actCLE [Finite ι] (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    E ≃L[ℂ] E :=
  h.isLinearAction.actCLE h.isMulAction u

@[simp]
theorem coe_actCLE [Finite ι] (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ⇑(h.actCLE u) = κ.act u :=
  rfl

@[simp]
theorem coe_actCLE_symm [Finite ι]
    (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    ⇑(h.actCLE u).symm = κ.act u⁻¹ :=
  rfl

/-- **A dominating constant which does not depend on the configuration**: if at every
configuration each value `e f c` is at most `C_y [f]_y` at some point `y` of `𝐁`, then
`‖f‖ ≤ C' Σ_y [f]_y` with one constant `C'`. -/
theorem isUniformlyDominating [Finite ι] (hnn : ∀ U f y, 0 ≤ κ.blk U f y)
    (C : WalkLocal.Bp S → ℝ) (hC : ∀ U f c, ∃ y, ‖e f c‖ ≤ C y * κ.blk U f y) :
    κ.IsUniformlyDominating := by
  have := h.finiteDimensional
  have := Fintype.ofFinite ι
  obtain ⟨K, -, hK⟩ := e.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 h.injective)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range C
  refine ⟨K * max M 0, fun U f ↦ (hK.le_mul_norm (map_zero e) f).trans ?_⟩
  have hs : 0 ≤ ∑ y, κ.blk U f y := Finset.sum_nonneg fun y _ ↦ hnn U f y
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg
    (mul_nonneg (le_max_right _ _) hs)).2 fun c ↦ ?_) K.coe_nonneg
  obtain ⟨y, hy⟩ := hC U f c
  calc ‖e f c‖ ≤ C y * κ.blk U f y := hy
    _ ≤ max M 0 * κ.blk U f y :=
      mul_le_mul_of_nonneg_right ((hM ⟨y, rfl⟩).trans (le_max_left _ _)) (hnn U f y)
    _ ≤ max M 0 * ∑ y, κ.blk U f y := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun y _ ↦ hnn U f y) (Finset.mem_univ y)) (le_max_right _ _)

end IsPointwise

end CoreLean.WalkFamilies.ObjKind
