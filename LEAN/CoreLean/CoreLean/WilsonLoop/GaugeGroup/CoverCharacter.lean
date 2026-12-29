module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Group.Connected
public import CoreLean.WilsonLoop.GaugeGroup.AdSchur
public import CoreLean.WilsonLoop.GaugeGroup.ExpChartIdentity
public import CoreLean.WilsonLoop.GaugeGroup.LieProduct
public import CoreLean.WilsonLoop.GaugeGroup.PsiDeriv
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Real characters of connected covering groups

## Main statement

`CoreLean.GaugeGroup.IsSimple.hom_real_eq_one_of_isCoveringMap`: every continuous real
character of a connected cover of a compact gauge group with simple Lie algebra vanishes.

## Implementation notes

Lift the exponential chart through the identity. On each line the lift is a one-parameter
group. A real character evaluated on the lift is therefore homogeneous. The derivative
of the product in the chart (Core `lem:product`) gives additivity by rescaling. The resulting
linear form is invariant under conjugation, so simplicity kills it. By Core
`lem:logarithm`(ii) the lifted exponentials contain a neighbourhood of the identity.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, Ch. IV, for the classical argument
  for Weyl finiteness. Here the lifted chart gives the linear form directly.
* [FV] `sec:flux` uses the finiteness of the central kernel of the universal cover.
-/

@[expose] public section

open Filter Set Topology Multiplicative
open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

namespace LieSpace

/-- The first-order term of the exponential product along two rays is their sum
(Core `lem:product`, `eq:product-lipschitz`). -/
theorem hasDerivAt_psi_smul (X Y : LieSpace hG) :
    HasDerivAt (fun t : ℝ ↦ psi hG (t • X) (t • Y)) (X + Y) 0 := by
  have hD := differentiableAt_uncurry_psi (N := N) (q := (0, 0))
    (by simp [Real.log_pos])
  have he := norm_fderiv_psi_apply_sub_le (x := 0) (y := 0) (by simp) (by simp) (val X) (val Y)
  simp only [norm_zero, zero_mul, add_zero, mul_zero] at he
  have heq := norm_eq_zero.mp (le_antisymm he (norm_nonneg _))
  rw [sub_sub, sub_eq_zero] at heq
  have hline : HasDerivAt (fun t : ℝ ↦ (t • val X, t • val Y)) (val X, val Y) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (val X, val Y)
  have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [heq] at h
  have h' := (projL hG).hasFDerivAt.comp_hasDerivAt 0 h
  simpa only [psi, map_smul, Function.comp_def, Function.uncurry_apply_pair, coe_projL,
    map_add, proj_val] using h'

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G.carrier} {L : C(LieSpace hG, E)}

/-- A real character evaluated on a based lift of the exponential is homogeneous.
Uniqueness of lifts gives the group law along each line, the one-parameter subgroup
step of the classical argument (Knapp, Ch. IV). -/
private theorem hom_lift_expChart_smul (hp : IsCoveringMap p) (h₀ : L 0 = 1)
    (hl : ∀ X, p (L X) = expChart X) (F : E →* Multiplicative ℝ) (hF : Continuous F)
    (t : ℝ) (X : LieSpace hG) : (F (L (t • X))).toAdd = t • (F (L X)).toAdd := by
  have hadd (s : ℝ) : (fun r : ℝ ↦ L ((s + r) • X)) = fun r ↦ L (s • X) * L (r • X) := by
    refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp [h₀])
    ext r
    simp only [Function.comp_apply, map_mul, hl, expChart_add_smul]
  let f : ℝ →+ ℝ := AddMonoidHom.mk' (fun r : ℝ ↦ (F (L (r • X))).toAdd) fun s r ↦ by
    rw [congrFun (hadd s) r, map_mul, toAdd_mul]
  have hf : Continuous f := continuous_toAdd.comp (hF.comp
    (L.continuous.comp (continuous_id.smul continuous_const)))
  simpa [f] using map_real_smul f hf t 1

/-- Near zero, a based lift of the exponential carries the chart product to multiplication.
Both sides stay in one injectivity neighbourhood (the local product step of the classical
argument, Knapp, Ch. IV, using Core `lem:product`). -/
private theorem eventually_lift_expChart_psi (hp : IsCoveringMap p) (h₀ : L 0 = 1)
    (hl : ∀ X, p (L X) = expChart X) (X Y : LieSpace hG) :
    ∀ᶠ t : ℝ in 𝓝 0, L (psi hG (t • X) (t • Y)) = L (t • X) * L (t • Y) := by
  obtain ⟨U, ho, hu, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective 1
  have hleft := L.continuous.continuousAt.comp (hasDerivAt_psi_smul X Y).continuousAt
  have hright : ContinuousAt (fun t : ℝ ↦ L (t • X) * L (t • Y)) 0 := by fun_prop
  have hn : ContinuousAt (fun t : ℝ ↦ ‖val (t • X)‖ + ‖val (t • Y)‖) 0 := by fun_prop
  have hzero : psi hG 0 0 = 0 := psi_zero_left (by simp)
  filter_upwards [hleft.preimage_mem_nhds (ho.mem_nhds (by simpa [hzero, h₀] using hu)),
    hright.preimage_mem_nhds (ho.mem_nhds (by simpa [h₀] using hu)),
    hn.eventually_lt continuousAt_const (show _ < (1 / 10 : ℝ) by simp)] with t ht ht' h
  exact hi ht ht' (by rw [Function.comp_apply, map_mul, hl, hl, hl, expChart_psi h])

/-- Evaluating a continuous real character on the lifted exponential gives a linear form.
Rescaling the product by the inverse parameter gives additivity, the infinitesimal
character step of the classical argument (Knapp, Ch. IV). -/
theorem exists_linearMap_lift_expChart (hp : IsCoveringMap p) (h₀ : L 0 = 1)
    (hl : ∀ X, p (L X) = expChart X) (F : E →* Multiplicative ℝ) (hF : Continuous F) :
    ∃ ℓ : LieSpace hG →ₗ[ℝ] ℝ, ∀ X, ℓ X = (F (L X)).toAdd := by
  have hs := hom_lift_expChart_smul hp h₀ hl F hF
  refine ⟨{ toFun := fun X ↦ (F (L X)).toAdd
            map_add' := ?_
            map_smul' := hs }, fun _ ↦ rfl⟩
  intro X Y
  have h := (hasDerivAt_psi_smul X Y).tendsto_slope_zero
  have hzero : psi hG 0 0 = 0 := psi_zero_left (by simp)
  simp only [zero_add, zero_smul, hzero, sub_zero] at h
  have hc := continuous_toAdd.comp (hF.comp L.continuous)
  refine tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp h)
    tendsto_const_nhds ?_
  filter_upwards [(eventually_lift_expChart_psi hp h₀ hl X Y).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ht₀
  simp only [Function.comp_apply, hs, ht, map_mul, toAdd_mul, ← smul_add]
  exact inv_smul_smul₀ (show t ≠ 0 from ht₀) _

omit [IsTopologicalGroup E] in
/-- Based lifts of the exponential cover a neighbourhood of the identity, by local
injectivity and Core `lem:logarithm`(ii). -/
theorem range_lift_expChart_mem_nhds_one [CompactSpace G.carrier] (hp : IsCoveringMap p)
    (h₀ : L 0 = 1) (hl : ∀ X, p (L X) = expChart X) : range L ∈ 𝓝 (1 : E) := by
  obtain ⟨U, ho, hu, hi⟩ := hp.isLocalHomeomorph.isLocallyInjective 1
  have h : expChart '' (L ⁻¹' U) ∈ 𝓝 (1 : G.carrier) := by
    rw [← map_expChart_nhds_zero (hG := hG)]
    exact image_mem_map (L.continuous.continuousAt.preimage_mem_nhds
      (ho.mem_nhds (h₀.symm ▸ hu)))
  have h' := hp.continuous.continuousAt (x := 1)
  rw [← map_one p] at h
  refine mem_of_superset (inter_mem (ho.mem_nhds hu) (h'.preimage_mem_nhds h)) ?_
  rintro x ⟨hx, X, hX, he⟩
  exact ⟨X, hi hX hx ((hl X).trans he)⟩

end LieSpace

open LieSpace

/-- On a connected covering group of a compact gauge group with simple Lie algebra, every
continuous homomorphism to the additive reals is trivial. In the classical proof of Weyl
finiteness (Knapp, Ch. IV), the linear form on the Lie algebra is invariant under `Ad`. -/
theorem IsSimple.hom_real_eq_one_of_isCoveringMap [CompactSpace G.carrier]
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [ConnectedSpace E]
    {p : E →* G.carrier} (hsimple : G.IsSimple) (hp : IsCoveringMap p)
    (hs : Function.Surjective p) (F : E →* Multiplicative ℝ) (hF : Continuous F) : F = 1 := by
  let hG := G.lieInput_of_compactSpace
  obtain ⟨L, ⟨h₀, hcomp⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    (⟨expChart, continuous_expChart⟩ : C(LieSpace hG, G.carrier)) 0 1
    ((map_one p).trans expChart_zero.symm)
  have hl (X : LieSpace hG) : p (L X) = expChart X := congrFun hcomp X
  obtain ⟨ℓ, hℓ⟩ := exists_linearMap_lift_expChart hp h₀ hl F hF
  have hz : ℓ = 0 := by
    apply hsimple.eq_zero_of_adInvariant
    intro w X
    obtain ⟨g, rfl⟩ := hs w
    have hconj : (fun Y ↦ L (adHom hG (p g) Y)) = fun Y ↦ g * L Y * g⁻¹ := by
      refine hp.eq_of_comp_eq (by fun_prop) (by fun_prop) ?_ 0 (by simp [h₀])
      funext Y
      simp only [Function.comp_apply, hl, expChart_adHom, map_mul, map_inv]
    rw [hℓ, hℓ, congrFun hconj X]
    simp [mul_comm]
  apply MonoidHom.ker_eq_top_iff.mp
  apply Subgroup.eq_top_of_mem_nhds_one
  refine mem_of_superset (range_lift_expChart_mem_nhds_one hp h₀ hl) ?_
  rintro _ ⟨X, rfl⟩
  exact MonoidHom.mem_ker.mpr (toAdd.injective (by rw [← hℓ, hz]; rfl))

end CoreLean.GaugeGroup
