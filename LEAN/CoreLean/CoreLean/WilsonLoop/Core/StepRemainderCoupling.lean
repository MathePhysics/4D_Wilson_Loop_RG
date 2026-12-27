module

public import CoreLean.WilsonLoop.Core.TorusOldActionAnalytic

/-!
# The torus remainder in the physical field

In the proof of Core `prop:coupling-continuity`, the physical fluctuation is `a = g • A`.
At fixed `a`, the reference field and the coordinates of the fluctuation are independent
of the coupling. The remainder in `eq:fluctuation-weight` is affine in the inverse square
of the coupling. Its constant term is the logarithm of the Jacobian ratio.

## Main statements

* `smul_mem_fluctDomain_iff` gives the effect of scaling on the closed fluctuation
  domain. In particular `inv_smul_mem_fluctDomain_iff` identifies the domains of
  physical fields for different positive couplings.
* `torusMovedField_inv_smul`, `torusGaugeFixing_inv_smul` and `torusJacobianRatio_inv_smul`
  reduce the geometric quantities at `(g, g⁻¹ • a)` to those at `(1, a)`.
* `torusRemainder_inv_smul` separates the Jacobian term from the terms carrying the weight
  `g⁻²`. The resulting interpolation formula is `torusRemainder_inv_smul_eq_interpolate`.
* `IsOldActionAnalyticChain.analyticAt_torusRemainder_coupling` gives joint real analyticity
  in the parameter of the coupling and data and in the physical fluctuation, from the chains
  for the two constant couplings one and two.

## Implementation notes

Write `R_g(a) = torusRemainder … g W (g⁻¹ • a)`. For each datum and physical field,
`R_g = J + g⁻² D`. The chain at coupling one gives analyticity of `J + D`, and that at two
gives analyticity of `J + D/4` after composing with `a ↦ a/2`. Thus the two chains give
analyticity of the coefficient `D = (4/3)(R₁ - R₂)` without any further estimates on the
Jacobian. Both chains use the same thresholds and sets of regular configurations and data,
as in `ZeroCouplingSetting.eventually_isOldActionAnalyticChain_chainRegularData`.

## References

* Core `eq:fluctuation-coordinates`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `prop:coupling-continuity` (real points and physical variables).
* [WL] `prop:coefficients`(ii).
-/

@[expose] public section

universe u

open Filter
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

/-! ### Physical fields -/

/-- Scaling a fluctuation by `c` multiplies the coupling in the closed domain of Core
`prop:coupling-continuity` by `|c|`, as in `fluctCutoff_smul` for the cut-off itself. -/
theorem smul_mem_fluctDomain_iff {hG : G.LieInput} {ι : Type*} {g t c : ℝ}
    {a : ι → LieSpace hG} :
    c • a ∈ fluctDomain hG g t ↔ a ∈ fluctDomain hG (g * |c|) t := by
  simp only [mem_fluctDomain, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]

/-- The physical domain in Core `prop:coupling-continuity` is common to all positive couplings.
In particular the boundary of the domain at the threshold `t` is included at each coupling. -/
theorem inv_smul_mem_fluctDomain_iff {hG : G.LieInput} {ι : Type*} {g t : ℝ} (hg : 0 < g)
    {a : ι → LieSpace hG} :
    g⁻¹ • a ∈ fluctDomain hG g t ↔ a ∈ fluctDomain hG 1 t := by
  rw [smul_mem_fluctDomain_iff, abs_of_pos (inv_pos.mpr hg), mul_inv_cancel₀ hg.ne']

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {a₀v a₁v : ℝ}

section Step

variable {j : ℕ} {hj : j + 1 ≤ S.k}

/-- In the physical variable the field of Core `eq:fluctuation-coordinates` is the field at
coupling one. The coordinate map reads the product `g • A` only. -/
theorem torusMovedField_inv_smul {g : ℝ} (hg : g ≠ 0)
    (W : GField G (S.cellNum (j + 1))) (a : TorusFluct hG S e he R j hj) :
    torusMovedField hr hG S e he R a₀v a₁v j hj g W (g⁻¹ • a) =
      torusMovedField hr hG S e he R a₀v a₁v j hj 1 W a := by
  rw [torusMovedField, torusMovedField, smul_inv_smul₀ hg, one_smul]

/-- The gauge fixing of Core `eq:fluctuation-weight` is independent of the coupling at a
fixed physical field since it is evaluated on the moved field. -/
theorem torusGaugeFixing_inv_smul {g : ℝ} (hg : g ≠ 0)
    (W : GField G (S.cellNum (j + 1))) (a : TorusFluct hG S e he R j hj) :
    torusGaugeFixing hr hG S e he R a₀v a₁v j hj g W (g⁻¹ • a) =
      torusGaugeFixing hr hG S e he R a₀v a₁v j hj 1 W a := by
  rw [torusGaugeFixing, torusGaugeFixing, torusMovedField_inv_smul hg]

/-- The Jacobian ratio in Core `eq:fluctuation-weight` at a physical field is the ratio
at coupling one. Both Jacobians are taken in the coordinates of `eq:jacobian`. -/
theorem torusJacobianRatio_inv_smul {g : ℝ} (hg : g ≠ 0)
    (W : GField G (S.cellNum (j + 1))) (a : TorusFluct hG S e he R j hj) :
    torusJacobianRatio hr hG S e he R a₀v a₁v j hj g W (g⁻¹ • a) =
      torusJacobianRatio hr hG S e he R a₀v a₁v j hj 1 W a := by
  rw [torusJacobianRatio, torusJacobianRatio, smul_inv_smul₀ hg, one_smul]

/-! ### Affine dependence on the inverse square -/

variable [NeZero N] [NeZero R]

/-- The remainder of Core `eq:fluctuation-weight` at a fixed physical field. The action
difference and the gauge fixing carry the factor `g⁻²`, and the quadratic correction acquires
the same factor by homogeneity. The logarithm of the Jacobian ratio is unchanged. -/
theorem torusRemainder_inv_smul {g : ℝ} (hg : g ≠ 0)
    (W : GField G (S.cellNum (j + 1))) (a : TorusFluct hG S e he R j hj) :
    torusRemainder hr hG S e he R a₀v a₁v j hj g W (g⁻¹ • a) =
      Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v j hj 1 W a) +
        (g ^ 2)⁻¹ * (torusRemainder hr hG S e he R a₀v a₁v j hj 1 W a -
          Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v j hj 1 W a)) := by
  rw [torusRemainder_eq, torusRemainder_eq, torusMovedField_inv_smul hg,
    torusGaugeFixing_inv_smul hg, torusJacobianRatio_inv_smul hg, QuadraticMap.map_smul,
    smul_eq_mul, ← sq, inv_pow]
  ring

/-- Interpolate the torus remainder in the physical variable of Core
`prop:coupling-continuity`. The inverse squares at one and two differ by `3/4`, so
`(4/3)(R₁ - R₂)` is the coefficient of the inverse square in `eq:fluctuation-weight`. -/
theorem torusRemainder_inv_smul_eq_interpolate {g : ℝ} (hg : g ≠ 0)
    (W : GField G (S.cellNum (j + 1))) (a : TorusFluct hG S e he R j hj) :
    torusRemainder hr hG S e he R a₀v a₁v j hj g W (g⁻¹ • a) =
      torusRemainder hr hG S e he R a₀v a₁v j hj 1 W a +
        4 / 3 * ((g ^ 2)⁻¹ - 1) * (torusRemainder hr hG S e he R a₀v a₁v j hj 1 W a -
          torusRemainder hr hG S e he R a₀v a₁v j hj 2 W ((2 : ℝ)⁻¹ • a)) := by
  rw [torusRemainder_inv_smul hg, torusRemainder_inv_smul two_ne_zero]
  ring

/-- Analyticity of the remainder along a family of couplings, data and physical fields
follows from analyticity along the same data and fields at couplings one and two.

This interpolation is an analytic tool for the proof of Core `prop:coupling-continuity`,
which asserts continuity over a metric space of systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
Interpolation in `g⁻²` gives analyticity
in the finite parameter `(g₀,…,gₙ, β₁,…,βₙ)` before composition with the continuous
map from histories. -/
theorem analyticAt_torusRemainder_inv_smul_of_one_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E} {g : E → ℝ}
    {W : E → GField G (S.cellNum (j + 1))} {a : E → TorusFluct hG S e he R j hj}
    (hg : AnalyticAt ℝ g p₀) (hg₀ : g p₀ ≠ 0)
    (h₁ : AnalyticAt ℝ (fun p ↦
      torusRemainder hr hG S e he R a₀v a₁v j hj 1 (W p) (a p)) p₀)
    (h₂ : AnalyticAt ℝ (fun p ↦
      torusRemainder hr hG S e he R a₀v a₁v j hj 2 (W p) ((2 : ℝ)⁻¹ • a p)) p₀) :
    AnalyticAt ℝ (fun p ↦
      torusRemainder hr hG S e he R a₀v a₁v j hj (g p) (W p) ((g p)⁻¹ • a p)) p₀ := by
  have hweight : AnalyticAt ℝ (fun p ↦ 4 / 3 * ((g p ^ 2)⁻¹ - 1)) p₀ :=
    analyticAt_const.mul (((hg.pow 2).inv (pow_ne_zero 2 hg₀)).sub analyticAt_const)
  refine (h₁.add (hweight.mul (h₁.sub h₂))).congr ?_
  filter_upwards [hg.continuousAt.eventually_ne hg₀] with p hp
  exact (torusRemainder_inv_smul_eq_interpolate hp (W p) (a p)).symm

end Step

/-! ### The remainder along a chain of data -/

namespace IsOldActionAnalyticChain

variable [NeZero N] [NeZero R] {n : ℕ} {hnk : n ≤ S.k} {t : ℕ → ℝ}
  {𝒰 : ℕ → Set (GField G S.size)} {𝒲 : (i : ℕ) → Set (GField G (S.cellNum i))}

/-- At a fixed positive coupling the chain gives joint analyticity in the parameter of
the data and the physical field (Core `eq:fluctuation-weight`). We scale the second
coordinate by the inverse coupling before applying the chain's remainder theorem.

This is an analytic tool for Core `prop:coupling-continuity`, which asserts
continuity over a metric space of systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
We use it at the two fixed couplings
to obtain analyticity in `(g₀,…,gₙ, β₁,…,βₙ)`, then compose with the continuous map
from histories to this finite list. -/
theorem analyticAt_torusRemainder_inv_smul {c : ℕ → ℝ}
    (hC : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk c t 𝒰 𝒲)
    {j : ℕ} (hj : j + 1 ≤ n) (hc : 0 < c j)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    {a : TorusFluct hG S e he R j (hj.trans hnk)} (ha : a ∈ fluctDomain hG 1 (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusRemainder hr hG S e he R a₀v a₁v j (hj.trans hnk) (c j) (W q.1)
        ((c j)⁻¹ • q.2)) (p₀, a) := by
  have ha' : (c j)⁻¹ • a ∈ fluctDomain hG (c j) (t j) :=
    (inv_smul_mem_fluctDomain_iff hc).2 ha
  have h := hC.analyticAt_torusRemainder hj hW hW₀ ha'
  have hscale : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      (q.1, (c j)⁻¹ • q.2)) (p₀, a) :=
    analyticAt_fst.prod (analyticAt_snd.const_smul (c := (c j)⁻¹))
  exact (h.comp_of_eq hscale rfl).congr (.of_forall fun _ ↦ by simp only [Function.comp_apply])

/-- The remainder of the fluctuation is jointly analytic in the parameter of the coupling
and the datum, and in the physical field. The two fixed-coupling chains have common
thresholds, so interpolation holds throughout the same closed domain of physical fields.
Only positivity at the base point is needed.

This analytic tool for the proof of Core `prop:coupling-continuity` applies to the finite
parameter `(g₀,…,gₙ, β₁,…,βₙ)`. The proposition asserts continuity over a metric space of
systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
The passage to histories is by composition with their continuous map to the parameter. -/
theorem analyticAt_torusRemainder_coupling
    (h₁ : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk (fun _ ↦ 1) t 𝒰 𝒲)
    (h₂ : IsOldActionAnalyticChain.{u} hr hG S e he R a₀v a₁v n hnk (fun _ ↦ 2) t 𝒰 𝒲)
    {j : ℕ} (hj : j + 1 ≤ n) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {W : E → GField G (S.cellNum (j + 1))} {p₀ : E}
    (hg : AnalyticAt ℝ g p₀) (hg₀ : 0 < g p₀)
    (hW : GField.AnalyticFamilyAt W p₀) (hW₀ : W p₀ ∈ 𝒲 (j + 1))
    {a : TorusFluct hG S e he R j (hj.trans hnk)} (ha : a ∈ fluctDomain hG 1 (t j)) :
    AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      torusRemainder hr hG S e he R a₀v a₁v j (hj.trans hnk) (g q.1) (W q.1)
        ((g q.1)⁻¹ • q.2)) (p₀, a) := by
  have hR₁ := h₁.analyticAt_torusRemainder hj hW hW₀ ha
  have hR₂ := h₂.analyticAt_torusRemainder_inv_smul hj two_pos hW hW₀ ha
  have hg' : AnalyticAt ℝ (fun q : E × TorusFluct hG S e he R j (hj.trans hnk) ↦
      g q.1) (p₀, a) := hg.comp_of_eq analyticAt_fst rfl
  have h := analyticAt_torusRemainder_inv_smul_of_one_two
    (E := E × TorusFluct hG S e he R j (hj.trans hnk)) (p₀ := (p₀, a))
    (g := fun q ↦ g q.1)
    (hj := hj.trans hnk) (hr := hr) (a₀v := a₀v) (a₁v := a₁v)
    (W := fun q ↦ W q.1) (a := Prod.snd) hg' hg₀.ne' hR₁ hR₂
  exact h.congr (.of_forall fun _ ↦ rfl)

end IsOldActionAnalyticChain

end CoreLean.WilsonLoop
