module

public import CoreLean.WilsonLoop.Core.BoundaryBondDerivative
public import CoreLean.WilsonLoop.Core.BoundaryBondDiffeo
public import CoreLean.WilsonLoop.Core.FluctuationDomain

/-!
# The domains of the change of variables near the boundary — `prop:boundary-change`(ii)

The change of variables `Ψ_{n+1}` of `def:boundary-field`(iv) (`boundaryChange`,
`Core/BoundaryChange.lean`) is a diffeomorphism between two open sets of functions with values in
`𝔤` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:boundary-change`(ii)):

* `𝒜` is the set of the functions `A` with `g ‖A(b)‖ < 1/160` at every bond;
* `𝒜'` is the preimage of `𝒜` under `Ψ_{n+1}` in the set of the `A'` with `g ‖A'(b)‖ < 1/64` at
  every bond.

This file defines them for functions on any set `β` of bonds, states (ii) for them, and gives
their elementary properties.

## Main definitions

* `CoreLean.WilsonLoop.boundaryDomain g`: `𝒜`.
* `CoreLean.WilsonLoop.boundaryPreDomain g ϑ 𝖲 𝖳 H`: `𝒜'`.

## Main statements

* `CoreLean.WilsonLoop.isOpen_boundaryDomain`: `𝒜` is open, on a finite set of bonds.
* `fluctDomain_subset_boundaryDomain` places the closed domain of `Core/FluctuationDomain.lean`
  inside `𝒜` for thresholds below `1/160`.
* `CoreLean.WilsonLoop.mapsTo_boundaryChange`: `Ψ_{n+1}` maps `𝒜'` to `𝒜`.
* `CoreLean.WilsonLoop.mem_boundaryDomain_of_forall_le`: `𝒜` contains the functions with
  `g ‖A‖_∞ ≤ t` for `t < 1/160`.
* `CoreLean.WilsonLoop.exists_isDiffeomorphOn_boundaryChange`: `prop:boundary-change`(ii), with
  an absolute constant `K` in the smallness condition `K h ≤ ϑ` on the boundary field.

## Implementation notes

* **The constant of (ii).**  The Core's proof of (ii) asks `‖𝐇(b)‖ ≤ h` with `h ≤ ϑ/C₁₃`,
  `C₁₃ ≥ 2 C_Ψ + 5 ‖φ₁'‖_∞` and `ϑ ≤ 1/64`: the derivative of `ψ_b` differs from the identity by at
  most `(C_Ψ + 11 ‖φ₁'‖_∞/(5 ϑ)) h ≤ 1/2`.  The numbers `C_Ψ` (`eq:product-lipschitz`) and
  `‖φ₁'‖_∞` (`boundaryCutoff`) are absolute, so the statement here has an absolute constant `K`
  with `K h ≤ ϑ`.  Upstream's `C_Ψ` is `256` (`CoreLean.psi_lipschitz`; the Core has `64`, ledger
  #508).  With `ϑ ≤ 1/64`, `C_Ψ h ≤ (C_Ψ/64) h/ϑ`, so that the derivative bound reads
  `(4 + (11/2) ‖φ₁'‖_∞) h/ϑ ≤ 1/2`, that is `(8 + 11 ‖φ₁'‖_∞) h ≤ ϑ`; the radii of the surjectivity
  ask `h < 1/640`, which follows from `K h ≤ ϑ ≤ 1/64` once `K > 10`.  The proof takes
  `K = 18 + 11 ‖φ₁'‖_∞` (`isDiffeomorphOn_boundaryBondMap`).
* **The open sets.**  `𝒜'` is open as the intersection of an open ball with the preimage of an
  open set under the map `Ψ_{n+1}`, which is continuous on the ball; this is part of (ii)
  (`IsDiffeomorphOn.isOpen`).

## References

* Core, `prop:boundary-change`(ii) and its proof, `def:boundary-field`(iv), `lem:product`.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace CoreLean

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

universe u

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*}

/-- **The set `𝒜`** of `prop:boundary-change` (Core): the functions `A` on a set `β` of bonds
with values in `𝔤` and `g ‖A(b)‖ < 1/160` at every bond, the operator norm. -/
def boundaryDomain (g : ℝ) : Set (β → LieSpace hG) :=
  {A | ∀ b, g * ‖val (A b)‖ < 1 / 160}

/-- **The set `𝒜'`** of `prop:boundary-change` (Core): the preimage of `𝒜` under the change of
variables `Ψ_{n+1}` (`boundaryChange`) in the set of the functions `A'` with `g ‖A'(b)‖ < 1/64` at
every bond. -/
def boundaryPreDomain (g ϑ : ℝ) (Sb Tb : Set β) (H : β → LieSpace hG) : Set (β → LieSpace hG) :=
  {A' | ∀ b, g * ‖val (A' b)‖ < 1 / 64} ∩ boundaryChange g ϑ Sb Tb H ⁻¹' boundaryDomain g

variable {g ϑ : ℝ} {Sb Tb : Set β} {H A : β → LieSpace hG}

theorem mem_boundaryDomain : A ∈ boundaryDomain g ↔ ∀ b, g * ‖val (A b)‖ < 1 / 160 :=
  Iff.rfl

theorem mem_boundaryPreDomain :
    A ∈ boundaryPreDomain g ϑ Sb Tb H ↔
      (∀ b, g * ‖val (A b)‖ < 1 / 64) ∧ boundaryChange g ϑ Sb Tb H A ∈ boundaryDomain g :=
  Iff.rfl

/-- On `𝒜'`, `g ‖A'(b)‖ ≤ 1/64` at every bond: the hypothesis of the dichotomy of
`prop:boundary-change`(iii) (`boundaryChange_apply_eq_or`). -/
theorem mul_norm_le_of_mem_boundaryPreDomain (hA : A ∈ boundaryPreDomain g ϑ Sb Tb H) (b : β) :
    g * ‖val (A b)‖ ≤ 1 / 64 :=
  (hA.1 b).le

/-- **`Ψ_{n+1}` maps `𝒜'` to `𝒜`.** -/
theorem mapsTo_boundaryChange :
    MapsTo (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H) (boundaryDomain g) :=
  fun _ hA ↦ hA.2

/-- **`𝒜` contains the functions with `g ‖A‖_∞ ≤ t`**, for `t < 1/160` (Core, the end of the
proof of `prop:boundary-change`(ii), with `t = (π/2) C₁₂ ε_n`). -/
theorem mem_boundaryDomain_of_forall_le {t : ℝ} (ht : t < 1 / 160)
    (hA : ∀ b, g * ‖val (A b)‖ ≤ t) : A ∈ boundaryDomain g :=
  fun b ↦ (hA b).trans_lt ht

/-- The set `𝒜` contains `A = 0`. -/
theorem zero_mem_boundaryDomain (g : ℝ) : (0 : β → LieSpace hG) ∈ boundaryDomain g :=
  fun _ ↦ by simp

/-- **`𝒜` contains the fluctuations with `g ‖A‖_∞ ≤ a`**, for `a < 1/160`. -/
theorem fluctDomain_subset_boundaryDomain {a : ℝ} (ha : a < 1 / 160) :
    fluctDomain hG (β := β) g a ⊆ boundaryDomain g :=
  fun _ hA ↦ mem_boundaryDomain_of_forall_le ha hA

/-- `𝒜` is open, on a finite set of bonds. -/
theorem isOpen_boundaryDomain [Finite β] (g : ℝ) :
    IsOpen (boundaryDomain (β := β) (hG := hG) g) := by
  have h : boundaryDomain (β := β) (hG := hG) g =
      ⋂ b, (fun A : β → LieSpace hG ↦ g * ‖val (A b)‖) ⁻¹' Iio (1 / 160) := by
    ext A
    simp [boundaryDomain]
  rw [h]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_Iio.preimage
    (continuous_const.mul (continuous_norm_val_apply b))

/-- **`prop:boundary-change`(ii)** (Core): there is an absolute constant `K` such that, if the
boundary field is small on `𝖲`, `‖H(b)‖ ≤ h` with `K h ≤ ϑ`, and `0 < ϑ ≤ 1/64`, then for every
`g > 0` the change of variables `Ψ_{n+1}` (`boundaryChange`) is a `C^∞` diffeomorphism of the
open set `𝒜'` onto `𝒜`, on any finite set `β` of bonds.

The Core's proof, bond by bond (`Ψ_{n+1}` is the product `Pi.map` of the maps `ψ_b`): on the
ball `D_b` of the `A'` with `g ‖A'‖ < 1/64`, `ψ_b(A') = g⁻¹ Ψ(g A', -ω_b(A') H(b))` is `C^∞`
(`contDiff_boundaryCutoff`, `contDiffAt_boundaryRho`, the analyticity of `Ψ`); by
`eq:product-lipschitz` and `|Dω_b(A')δ| ≤ (11/10) ‖φ₁'‖_∞ g ‖δ‖/ϑ`,
`‖Dψ_b(A')δ - δ‖ ≤ (C_Ψ + 11 ‖φ₁'‖_∞/(5 ϑ)) h ‖δ‖ ≤ ‖δ‖/2`, so that `ψ_b` is injective on the
convex set `D_b` with an invertible derivative, and its image contains the ball of the radius
`1/(128 g)` about `ψ_b(0)`, a point of norm at most `h/g`, hence the ball `g ‖A‖ < 1/160`.

Here `K = 18 + 11 M` for a bound `M` of `|φ₁'|`, and each `ψ_b` is a `C^∞` diffeomorphism of
`{g ‖A'‖ < 1/64} ∩ ψ_b⁻¹{g ‖A‖ < 1/160}` onto `{g ‖A‖ < 1/160}` (`isDiffeomorphOn_boundaryBondMap`;
off `𝖲` it is the identity); `Ψ_{n+1}` is their product (`IsDiffeomorphOn.piMap`). -/
theorem exists_isDiffeomorphOn_boundaryChange :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 →
      (∀ b ∈ Sb, ‖val (H b)‖ ≤ h) → K * h ≤ ϑ →
      IsDiffeomorphOn ℝ ∞ (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H)
        (boundaryDomain g) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_deriv_boundaryCutoff_le
  refine ⟨18 + 11 * M, by positivity, fun {N G hG β _ g ϑ h Sb Tb H} hg hϑ hϑ' hH hK ↦ ?_⟩
  have hb b : IsDiffeomorphOn ℝ ∞ (boundaryBondMap g ϑ Sb Tb H b)
      ({X | g * ‖val X‖ < 1 / 64} ∩ boundaryBondMap g ϑ Sb Tb H b ⁻¹' {X | g * ‖val X‖ < 1 / 160})
      {X | g * ‖val X‖ < 1 / 160} :=
    isDiffeomorphOn_boundaryBondMap hM hg hϑ hϑ' fun hb ↦
      (mul_le_mul_of_nonneg_left (hH b hb) (by positivity)).trans hK
  convert IsDiffeomorphOn.piMap hb using 1
  · rfl
  · ext A
    simp [mem_boundaryPreDomain, mem_boundaryDomain, forall_and]
  · ext A
    simp [mem_boundaryDomain]

end WilsonLoop

end CoreLean
