module

public import CoreLean.WilsonLoop.Core.BoundaryBondDerivative
public import CoreLean.WilsonLoop.GaugeGroup.LieL2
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
  an absolute constant `K` in the smallness condition `K h ≤ ϑ` on the boundary field.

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
convex set `D_b` with an invertible derivative.  The image of `D_b` contains the ball `g ‖A‖ < 1/160`:
`X ↦ A - (ψ_b(X) - X)` contracts the closed ball `g ‖X‖ ≤ 1/80` in the operator norm
(`exists_boundaryBondMap_eq`; the Core uses the ball of the radius `1/(128 g)` about `ψ_b(0)`). -/
theorem exists_isDiffeomorphOn_boundaryChange :
    ∃ K : ℝ, 0 < K ∧ ∀ {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type u} [Fintype β]
      {g ϑ h : ℝ} {Sb Tb : Set β} {H : β → LieSpace hG}, 0 < g → 0 < ϑ → ϑ ≤ 1 / 64 →
      (∀ b ∈ Sb, ‖val (H b)‖ ≤ h) → K * h ≤ ϑ →
      IsDiffeomorphOn ℝ ∞ (boundaryChange g ϑ Sb Tb H) (boundaryPreDomain g ϑ Sb Tb H)
        (boundaryDomain g) := by
  obtain ⟨C, hC, hder⟩ := exists_norm_val_fderiv_boundaryShift_weight_sub_le.{u}
  refine ⟨2 * C + 20, by positivity, fun {N G hG β _ g ϑ h Sb Tb H} hg hϑ hϑ' hH hK => ?_⟩
  -- the boundary field at a bond
  have hHK : ∀ b ∈ Sb, (2 * C + 20) * ‖val (H b)‖ ≤ ϑ := fun b hb =>
    (mul_le_mul_of_nonneg_left (hH b hb) (by positivity)).trans hK
  have hH1 : ∀ b, b ∈ Sb → ‖val (H b)‖ ≤ 1 / 1280 := fun b hb => by
    have h1 := hHK b hb
    have h2 := mul_nonneg hC.le (norm_nonneg (val (H b)))
    linarith only [h1, h2, hϑ']
  have hH2 : ∀ b, b ∈ Sb → ‖val (H b)‖ ≤ 1 / 64 := fun b hb => (hH1 b hb).trans (by norm_num)
  have hD : ∀ b, ∀ X : LieSpace hG, g * ‖val X‖ < 1 / 64 → ∀ Y,
      ‖val (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) X Y - Y)‖ ≤ 1 / 2 * ‖val Y‖ := fun b X hX Y => by
    by_cases hb : b ∈ Sb
    · have h1 := hHK b hb
      have h2 := norm_nonneg (val (H b))
      have h3 := mul_nonneg hC.le h2
      rw [show boundaryBondMap g ϑ Sb Tb H b = fun X => boundaryShift hG g (boundaryWeight g ϑ Tb b X) (H b) X from
        funext fun X => boundaryBondMap_of_mem hb X]
      refine (hder hg hϑ hϑ' (by linarith only [h1, h2, h3]) hX Y).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [div_le_iff₀ hϑ]
      linarith only [h1, h2]
    · rw [show boundaryBondMap g ϑ Sb Tb H b = fun X => X from funext fun X => boundaryBondMap_of_notMem hb X, fderiv_id']
      simp
  -- the derivative of the product
  have hF : ∀ A : β → LieSpace hG, (∀ b, g * ‖val (A b)‖ < 1 / 64) → ContDiffAt ℝ ∞ (boundaryChange g ϑ Sb Tb H) A := fun A hA =>
    contDiffAt_pi.2 fun b => (contDiffAt_boundaryBondMap hg (hH2 b) (hA b) (k := ⊤)).comp A (contDiff_apply ℝ _ b).contDiffAt
  have hopen : IsOpen {A : β → LieSpace hG | ∀ b, g * ‖val (A b)‖ < 1 / 64} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun b => isOpen_Iio.preimage (continuous_const.mul (continuous_norm_val_apply b))
  refine ⟨?_, fun A hA => (hF A hA.1).contDiffWithinAt, ?_, ?_, fun A hA => ?_⟩
  · exact ContinuousOn.isOpen_inter_preimage (fun A hA => (hF A hA).continuousAt.continuousWithinAt) hopen (isOpen_boundaryDomain g)
  · intro A hA A' hA' hAA
    exact funext fun b => injOn_boundaryBondMap hg (hH2 b) (hD b) (hA.1 b) (hA'.1 b) (congrFun hAA b)
  · refine Set.Subset.antisymm (Set.image_subset_iff.2 fun A hA => hA.2) fun A hA => ?_
    choose X hX hXA using fun b => exists_boundaryBondMap_eq (H := H) (Tb := Tb) (ϑ := ϑ) hg (hH2 b) (hD b) (hH1 b) (hA b)
    have h1 : boundaryChange g ϑ Sb Tb H X = A := funext hXA
    exact ⟨X, ⟨hX, by rw [Set.mem_preimage, h1]; exact hA⟩, h1⟩
  · set D := fderiv ℝ (boundaryChange g ϑ Sb Tb H) A
    have h0 : ∀ b, HasFDerivAt (boundaryBondMap g ϑ Sb Tb H b) (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)) (A b) := fun b =>
      ((contDiffAt_boundaryBondMap hg (hH2 b) (hA.1 b) (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
    have hb : ∀ b, HasFDerivAt (fun A : β → LieSpace hG => boundaryBondMap g ϑ Sb Tb H b (A b))
        ((fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).comp (ContinuousLinearMap.proj b)) A := fun b =>
      HasFDerivAt.comp (g := boundaryBondMap g ϑ Sb Tb H b) (f := fun A : β → LieSpace hG => A b) A (h0 b)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : β => LieSpace hG) b).hasFDerivAt
    have hDb : ∀ Y b, D Y b = fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b) (Y b) := fun Y b => by
      open scoped LieSpace in
      have h1 : HasFDerivAt (boundaryChange g ϑ Sb Tb H) (ContinuousLinearMap.pi fun b =>
        (fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b)).comp (ContinuousLinearMap.proj b)) A := hasFDerivAt_pi.2 hb
      exact congrFun (DFunLike.congr_fun h1.fderiv Y) b
    have hinj : Function.Injective D := (injective_iff_map_eq_zero D).2 fun Y hY => funext fun b => by
      have h2 := hD b (A b) (hA.1 b) (Y b)
      have h3 : fderiv ℝ (boundaryBondMap g ϑ Sb Tb H b) (A b) (Y b) = 0 := (hDb Y b).symm.trans (congrFun hY b)
      rw [h3, zero_sub, map_neg, norm_neg] at h2
      have h4 : ‖val (Y b)‖ = 0 := le_antisymm (by linarith only [h2]) (norm_nonneg _)
      exact val_injective ((norm_eq_zero.1 h4).trans (map_zero _).symm)
    refine ⟨(LinearEquiv.ofInjectiveEndo (D : (β → LieSpace hG) →ₗ[ℝ] (β → LieSpace hG)) hinj).toContinuousLinearEquiv, ?_⟩
    ext Y : 1
    rfl

end WilsonLoop

end CoreLean
