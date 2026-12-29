module

public import CoreLean.CubicNorms
public import CoreLean.WideClassCover

/-!
# The regularity to the second order on the cubes of the class

A gauge field is *regular* on a set for a sequence of domains (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:regular-pairs`(ii), `eq:regular`) if on every cube of the class in
the set it has, after a gauge transformation, a small potential with small differences to the second
order.  This file defines the condition on one cube, and the regularity on the cubes of the class.

## Main definitions

* `CoreLean.Blocks.RegOnCube`: the gauge of `def:regular-pairs`(ii) on one cube of the covering
  space, the condition common to `Blocks.DomSeq.RegWide` (`Blocks.DomSeq.regWide_iff`) and
  `RegClass`.
* `CoreLean.Blocks.DomSeq.RegClass`: the regularity to the second order on the cubes of the class,
  for the cubes in a set.

## Main statements

* `Blocks.DomSeq.regWide_iff`: upstream's regularity on the wide class through `RegOnCube`;
  `Blocks.DomSeq.RegWide.regClass`: to the second order it implies `RegClass`.
* `RegOnCube.mono`, `RegClass.mono`, `RegClass.mono_set`: monotonicity in the constant and the set.
* `RegOnCube.of_eq_gauge`, `RegClass.of_eq_gauge`, `RegClass.congr`: the conditions read the field
  on the bonds of the cube, or of the set, only, and they are covariant.

`Core/ReferenceFieldLemmas.lean` compares them with upstream's regularity on the class of
`cor:minimiser-regular` (`Blocks.regOnCube_iff_retained`,
`Blocks.DomSeq.regClass_univ_iff_retainedMinimiserRegularOnClass`).

## Implementation notes

* **The bonds of the second-order bound** are upstream's (`Blocks.DomSeq.RegWide` to the second
  order, `RetainedVariational.RetainedMinimiserRegularOnCube`): the bound of `D^*D A` at the bonds
  `(μ, z)` for which every site within the `ℓ^∞`-distance one of `z` lies in the cube.
* **Units.**  The conditions are in upstream's units `a₀ = 1`.

## References

* Core `def:regular-pairs`(i), (ii), `eq:regular`, `cor:minimiser-regular`.
-/

@[expose] public section

open Finset Matrix Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Blocks

open DomSeq

/-- **`U` has the gauge of `def:regular-pairs`(ii) on the cube `□` with the corner `c` and the side
`s` of the covering space, at the scale `j`, with the constant `α`** (Core, `eq:regular`), in the
units `a₀ = 1`, `a_j = L^j`: there are a gauge transformation `u` with values in `G` and a `1`-form
`A` with values in `𝔤` such that `U^u = e^{iA}` on the bonds of `□` and `‖A‖ ≤ (s/a_j) α a_j⁻¹`,
`‖∇_{id} A‖ ≤ (s/a_j) α a_j⁻²`, and for `two = true` also the second order,
`‖D^*_{id} D_{id} A‖ ≤ (s/a_j) α a_j⁻³`.

It is the condition on one cube in upstream's `Blocks.DomSeq.RegWide` (`regWide_iff`) and, with
`two = true`, `RetainedVariational.RetainedMinimiserRegularOnCube` (`regOnCube_iff_retained` in
`Core/ReferenceFieldLemmas.lean`). -/
def RegOnCube (G : GaugeGroup N) (L : ℕ) (U : Config N n) (j : ℕ) (c : Zp) (s : ℕ) (α : ℝ)
    (two : Bool := true) : Prop :=
  ∃ (u : Zp → GLN) (A : Fin 4 → Zp → Mat),
    (∀ z ∈ Box c s, u z ∈ G.carrier) ∧
    (∀ μ z, z ∈ Box c s → z + ez μ ∈ Box c s →
      A μ z ∈ G.lie ∧ u z * U μ (proj z) * (u (z + ez μ))⁻¹ = expU (I • A μ z) ∧
        ‖A μ z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ j) ∧
    (∀ μ ν z, z ∈ Box c s → z + ez μ ∈ Box c s → z + ez ν ∈ Box c s →
      z + ez μ + ez ν ∈ Box c s →
      ‖A ν (z + ez μ) - A ν z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ (2 * j)) ∧
    (two = true → ∀ μ z, (∀ w, supZ w z ≤ 1 → w ∈ Box c s) →
      ‖DsDA A μ z‖ ≤ ((s : ℝ) / (L : ℝ) ^ j) * α / (L : ℝ) ^ (3 * j))

namespace RegOnCube

variable {G : GaugeGroup N} {L j s : ℕ} {U U' : Config N n} {c : Zp} {α α' : ℝ} {two : Bool}

/-- The condition weakens with the constant. -/
theorem mono (h : RegOnCube G L U j c s α two) (hα : α ≤ α') : RegOnCube G L U j c s α' two :=
  let ⟨u, A, hu, hA, hdA, hddA⟩ := h
  ⟨u, A, hu, fun μ z hz hz' ↦ ⟨(hA μ z hz hz').1, (hA μ z hz hz').2.1,
    (hA μ z hz hz').2.2.trans (by gcongr)⟩,
    fun μ ν z h₀ h₁ h₂ h₃ ↦ (hdA μ ν z h₀ h₁ h₂ h₃).trans (by gcongr),
    fun h2 μ z hz ↦ (hddA h2 μ z hz).trans (by gcongr)⟩

/-- The trivial field has the gauge `u = 1`, `A = 0`, with every constant `α ≥ 0`. -/
theorem one (hα : 0 ≤ α) : RegOnCube G L (1 : Config N n) j c s α two :=
  ⟨1, 0, fun _ _ ↦ G.carrier.one_mem,
    fun μ z _ _ ↦ ⟨G.zero_mem_lie, by ext1; simp, by
      simp only [Pi.zero_apply, norm_zero]; positivity⟩,
    fun μ ν z _ _ _ _ ↦ by simp only [Pi.zero_apply, sub_self, norm_zero]; positivity,
    fun _ μ z _ ↦ by
      simp only [DsDA, DA, Pi.zero_apply, sub_self, sum_const_zero, norm_zero]; positivity⟩

variable [NeZero n]

/-- **The condition reads the field on the bonds of the cube only, and it is covariant**: if
`U' = U^v` there with `v` with values in `G`, then `U'` has the gauge `u v⁻¹` with the same form. -/
theorem of_eq_gauge (h : RegOnCube G L U j c s α two) {v : Site n → GLN}
    (hv : ∀ z ∈ Box c s, v (proj z) ∈ G.carrier)
    (hU : ∀ μ z, z ∈ Box c s → z + ez μ ∈ Box c s → U' μ (proj z) = U.gauge v μ (proj z)) :
    RegOnCube G L U' j c s α two :=
  let ⟨u, A, hu, hA, hdA, hddA⟩ := h
  ⟨fun z ↦ u z * (v (proj z))⁻¹, A,
    fun z hz ↦ G.carrier.mul_mem (hu z hz) (G.carrier.inv_mem (hv z hz)),
    fun μ z hz hz' ↦ by
      refine ⟨(hA μ z hz hz').1, ?_, (hA μ z hz hz').2.2⟩
      rw [← (hA μ z hz hz').2.1, hU μ z hz hz', Config.gauge]
      simp only [proj_add_ez]
      group,
    hdA, hddA⟩

end RegOnCube

end Blocks

namespace Blocks.DomSeq

variable (S : DomSeq n)

/-- **`U` is regular to the second order with the constant `α` on the cubes of the class in `Y`**
(Core, `def:regular-pairs`(i), (ii), `eq:regular`), for the block size `L^m`, the cubes being taken
in the covering space and in the units `a₀ = 1`: `U` has the gauge `RegOnCube` on every cube of the
class of an index `j`, with sides `10 M a_j ≤ s ≤ 20 M a_j`, whose projection lies in `Y`.
Upstream's `RegWide` asks it for the cubes of the wide class. -/
def RegClass (G : GaugeGroup N) (m : ℕ) (U : Config N n) (α : ℝ) (Y : Set (Pt n)) : Prop :=
  ∀ j ≤ S.k, ∀ (c : Zp) (s : ℕ), S.LiftCube m j (20 * S.L ^ m * S.L ^ j) c s →
    (∀ z ∈ Box c s, proj z ∈ Y) → RegOnCube G S.L U j c s α

variable {S} {G : GaugeGroup N} {m : ℕ} {U U' : Config N n} {α α' : ℝ} {Y Y' : Set (Pt n)}

/-- Upstream's regularity on the wide class is the condition `RegOnCube` on its cubes. -/
theorem regWide_iff {two : Bool} : S.RegWide G m U α Y two ↔
    ∀ j ≤ S.k, ∀ (c : Zp) (s : ℕ), S.LiftCube m j (20 * S.L * S.L ^ m * S.L ^ j) c s →
      (∀ z ∈ Box c s, proj z ∈ Y) → RegOnCube G S.L U j c s α two := Iff.rfl

/-- The regularity on the wide class to the second order implies that on the class. -/
theorem RegWide.regClass (h : S.RegWide G m U α Y true) : S.RegClass G m U α Y :=
  fun j hj c s ⟨h₁, h₂, h₃, h₄, h₅⟩ hY ↦
    have hle : 20 * S.L ^ m * S.L ^ j ≤ 20 * S.L * S.L ^ m * S.L ^ j :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by
        have := S.three_le_L; omega)))
    regWide_iff.1 h j hj c s ⟨h₁, h₂, h₃, h₄.trans hle, h₅⟩ hY

/-- The regularity weakens with the constant. -/
theorem RegClass.mono (h : S.RegClass G m U α Y) (hα : α ≤ α') : S.RegClass G m U α' Y :=
  fun j hj c s hc hY ↦ (h j hj c s hc hY).mono hα

/-- The regularity holds on smaller sets. -/
theorem RegClass.mono_set (h : S.RegClass G m U α Y) (hY : Y' ⊆ Y) : S.RegClass G m U α Y' :=
  fun j hj c s hc hY' ↦ h j hj c s hc fun z hz ↦ hY (hY' z hz)

/-- The trivial field is regular with every constant `α ≥ 0`. -/
theorem regClass_one (hα : 0 ≤ α) : S.RegClass G m (1 : Config N n) α Y :=
  fun _ _ _ _ _ _ ↦ .one hα

variable [NeZero n]

/-- **The regularity in `Y` reads the field on the bonds of `Y` only, and it is covariant**: if
`U' = U^v` on the bonds of `Y` with `v` with values in `G`, then `U'` is regular if `U` is. -/
theorem RegClass.of_eq_gauge (h : S.RegClass G m U α Y) {v : Site n → GLN}
    (hv : ∀ x ∈ Y, v x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ Y → x + unit n μ ∈ Y → U' μ x = U.gauge v μ x) :
    S.RegClass G m U' α Y := fun j hj c s hc hY ↦
  (h j hj c s hc hY).of_eq_gauge (fun z hz ↦ hv _ (hY z hz)) fun μ z hz hz' ↦
    hU μ _ (hY z hz) (proj_add_ez (N := n) z μ ▸ hY _ hz')

/-- The regularity in `Y` reads the field on the bonds of `Y` only. -/
theorem RegClass.congr (h : S.RegClass G m U α Y)
    (hU : ∀ μ x, x ∈ Y → x + unit n μ ∈ Y → U' μ x = U μ x) : S.RegClass G m U' α Y :=
  h.of_eq_gauge (v := 1) (fun _ _ ↦ G.carrier.one_mem) fun μ x hx hx' ↦ by
    simp [hU μ x hx hx', Config.gauge]

end Blocks.DomSeq

end CoreLean

end
