module

public import CoreLean.WilsonLoop.Core.BoundaryChange
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.DiffeomorphOn

@[expose] public section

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
* `CoreLean.WilsonLoop.fluctDomain hG g a`: the fluctuations with `g ‖A‖_∞ ≤ a`, the domain of the
  integral over `A` in `eq:step-identity`.

## Main statements

* `CoreLean.WilsonLoop.isOpen_boundaryDomain`: `𝒜` is open, on a finite set of bonds.
* `CoreLean.WilsonLoop.isCompact_fluctDomain`: the domain of the integral over `A` is compact.
* `CoreLean.WilsonLoop.mapsTo_boundaryChange`: `Ψ_{n+1}` maps `𝒜'` to `𝒜`.
* `CoreLean.WilsonLoop.mem_boundaryDomain_of_forall_le`: `𝒜` contains the functions with
  `g ‖A‖_∞ ≤ t` for `t < 1/160`.
* `CoreLean.WilsonLoop.exists_isDiffeomorphOn_boundaryChange`: `prop:boundary-change`(ii), with
  an absolute constant `K` in the smallness condition `K h ≤ ϑ` on the boundary field (`sorry`).

## Implementation notes

* **The constant of (ii).**  The Core's proof of (ii) asks `‖𝐇(b)‖ ≤ h` with `h ≤ ϑ/C₁₃`,
  `C₁₃ ≥ 2 C_Ψ + 5 ‖φ₁'‖_∞` and `ϑ ≤ 1/64`: the derivative of `ψ_b` differs from the identity by at
  most `(C_Ψ + 11 ‖φ₁'‖_∞/(5 ϑ)) h ≤ 1/2`.  The numbers `C_Ψ` (`eq:product-lipschitz`) and
  `‖φ₁'‖_∞` (`boundaryCutoff`) are absolute, so the statement here has an absolute constant `K`
  with `K h ≤ ϑ`.  Upstream's `C_Ψ` is `256` (`CoreLean.psi_lipschitz`; the Core has `64`), so
  that `K` is at least `512` (ledger #508).
* **The open sets.**  `𝒜'` is open as the intersection of an open ball with the preimage of an
  open set under the map `Ψ_{n+1}`, which is continuous on the ball; this is part of (ii)
  (`IsDiffeomorphOn.isOpen`).

## References

* Core, `prop:boundary-change`(ii) and its proof, `def:boundary-field`(iv), `lem:product`.
-/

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

/-! ### The fluctuations of a given size -/

variable (hG) in
/-- **The fluctuations `A` with `g ‖A‖_∞ ≤ a`** (Core, `thm:step-identity`): the functions on `β`
with values in `𝔤` with `g ‖A(b)‖ ≤ a` at every `b`, the norm being the operator norm of the
matrix `A(b)`.  The integral over `A` in `eq:step-identity` is over this set at
`a = (π/2) C₁₂ ε_n`; it is the closed, variable-radius sibling of `𝒜` (`boundaryDomain`). -/
def fluctDomain (g a : ℝ) : Set (β → LieSpace hG) :=
  {A | ∀ b, g * ‖val (A b)‖ ≤ a}

theorem mem_fluctDomain {a : ℝ} : A ∈ fluctDomain hG g a ↔ ∀ b, g * ‖val (A b)‖ ≤ a :=
  Iff.rfl

theorem isClosed_fluctDomain (g a : ℝ) : IsClosed (fluctDomain hG (β := β) g a) := by
  simp only [fluctDomain, Set.ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_le
    (continuous_const.mul ((continuous_val.comp (continuous_apply b)).norm)) continuous_const

theorem measurableSet_fluctDomain [Finite β] (g a : ℝ) :
    MeasurableSet (fluctDomain hG (β := β) g a) :=
  (isClosed_fluctDomain g a).measurableSet

/-- **The domain of the integral over `A` is compact**: the functions `A` with `g ‖A(b)‖ ≤ a` at
every bond, for `g > 0` (on any set of bonds: `𝔤` is finite-dimensional, and the set is a product
of closed balls). -/
theorem isCompact_fluctDomain {g : ℝ} (hg : 0 < g) (a : ℝ) :
    IsCompact (fluctDomain hG (β := β) g a) := by
  have hK : IsCompact (val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g)) :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 val_injective))
      |>.isCompact_preimage (isCompact_closedBall _ _)
  have e : fluctDomain hG (β := β) g a =
      Set.univ.pi fun _ ↦ val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g) := by
    ext A
    simp [mem_fluctDomain, le_div_iff₀ hg, mul_comm]
  rw [e]
  exact isCompact_univ_pi fun _ ↦ hK

/-- The set `𝒜` contains `A = 0`. -/
theorem zero_mem_boundaryDomain (g : ℝ) : (0 : β → LieSpace hG) ∈ boundaryDomain g :=
  fun _ ↦ by simp

/-- The domain contains `A = 0` for `a ≥ 0`. -/
theorem zero_mem_fluctDomain {a : ℝ} (ha : 0 ≤ a) : (0 : β → LieSpace hG) ∈ fluctDomain hG g a :=
  fun _ ↦ by simpa using ha

/-- The domain grows with `a`. -/
theorem fluctDomain_mono {a a' : ℝ} (h : a ≤ a') :
    fluctDomain hG (β := β) g a ⊆ fluctDomain hG g a' :=
  fun _ hA b ↦ (hA b).trans h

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
`1/(128 g)` about `ψ_b(0)`, a point of norm at most `h/g`, hence the ball `g ‖A‖ < 1/160`.  The
derivatives of `Ψ` in its two arguments are not in the library: upstream has the derivative in
the second argument (`CoreLean.RetainedUnit.hasFDerivAt_psiL2`) and the bound `C_Ψ = 256`
(`CoreLean.psi_lipschitz`), with no bound on the derivatives. -/
theorem exists_isDiffeomorphOn_boundaryChange :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 →
      (∀ b ∈ Sb, ‖val (H b)‖ ≤ h) → K * h ≤ ϑ →
      IsDiffeomorphOn ℝ ∞ (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H)
        (boundaryDomain g) := by
  sorry

end WilsonLoop

end CoreLean
