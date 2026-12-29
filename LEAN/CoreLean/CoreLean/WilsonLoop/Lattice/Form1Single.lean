module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import CoreLean.Differences
public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Forms carried by one bond — `Form1.single`, `Form1.eval`

A `1`-form on the lattice `T` with `n` sites per side is upstream's `CoreLean.Form1 N n`, a
function `Fin 4 → Site n → M_N(ℂ)` of the positive bonds `(μ, x)`.  This file gives the form
`δ_b Z` with the value `Z` at one positive bond `b` and `0` on the others, and the value of a form
at one bond, as continuous linear maps, with their API.  The Core uses them to write the maps of
`def:unit-average` (`q_c`, `h`) and the fixed point problem of `lem:unit-average-bond`(iii).

## Main definitions

* `CoreLean.Form1.single b`: `Z ↦ δ_b Z`, as a continuous linear map `M_N(ℂ) →L[ℂ] Form1 N n`.
* `CoreLean.Form1.eval b`: `B ↦ B(b)`, as a continuous linear map `Form1 N n →L[ℂ] M_N(ℂ)`.

## Main statements

* `CoreLean.Form1.single_apply_eq_piSingle`: `δ_b Z` is `Pi.single μ (Pi.single x Z)`, which is
  upstream's `CoreLean.single1 μ x Z` (`HessianOperator.lean`).
* `CoreLean.Form1.single_apply`, `single_apply_self`, `single_apply_of_ne`, `eval_single`,
  `eval_single_of_ne`.
* `CoreLean.Form1.cast_single`: the transport of `δ_b Z` along an equality of sizes is `δ_{b'} Z`,
  `b'` the transported bond.

## Implementation notes

The bonds are pairs `(μ, x) : Fin 4 × Site n`, the indexing of the bond sets of the Core
(`bondsMeeting`) and of the central bonds (`unitCentralBond`).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace Form1

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form `δ_b Z`** with the value `Z` at the positive bond `b` and `0` on the other bonds,
as a continuous linear map of `Z`. -/
def single (b : Fin 4 × Site n) : Mat →L[ℂ] Form1 N n :=
  ContinuousLinearMap.single ℂ (fun _ : Fin 4 ↦ Site n → Mat) b.1 ∘L
    ContinuousLinearMap.single ℂ (fun _ : Site n ↦ Mat) b.2

/-- **The value `B(b)`** of a form at the positive bond `b`, as a continuous linear map of `B`. -/
def eval (b : Fin 4 × Site n) : Form1 N n →L[ℂ] Mat :=
  ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) b.2 ∘L
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) b.1

/-- `δ_b Z` is `Pi.single μ (Pi.single x Z)` for `b = (μ, x)`: upstream's `CoreLean.single1`. -/
theorem single_apply_eq_piSingle (b : Fin 4 × Site n) (Z : Mat) :
    single b Z = Pi.single b.1 (Pi.single b.2 Z) := rfl

@[simp]
theorem eval_apply (b : Fin 4 × Site n) (B : Form1 N n) : eval b B = B b.1 b.2 := rfl

theorem single_apply (b : Fin 4 × Site n) (Z : Mat) (σ : Fin 4) (w : Site n) :
    single b Z σ w = if (σ, w) = b then Z else 0 := by
  obtain ⟨μ, x⟩ := b
  rw [single_apply_eq_piSingle]
  by_cases hσ : σ = μ
  · subst hσ
    by_cases hw : w = x
    · subst hw
      simp
    · simp [hw]
  · simp [hσ]

@[simp]
theorem single_apply_self (b : Fin 4 × Site n) (Z : Mat) : single b Z b.1 b.2 = Z := by
  simp [single_apply]

@[simp]
theorem single_apply_of_ne {b : Fin 4 × Site n} (Z : Mat) {σ : Fin 4} {w : Site n}
    (h : (σ, w) ≠ b) : single b Z σ w = 0 := by
  simp [single_apply, h]

@[simp]
theorem eval_single (b : Fin 4 × Site n) (Z : Mat) : eval b (single b Z) = Z :=
  single_apply_self b Z

theorem eval_single_of_ne {b b' : Fin 4 × Site n} (h : b' ≠ b) (Z : Mat) :
    eval b' (single b Z) = 0 :=
  single_apply_of_ne Z h

/-- The transport of a form carried by one bond is carried by the transported bond. -/
theorem cast_single {n' : ℕ} (e : n = n') (b : Fin 4 × Site n) (Z : Mat) :
    Form1.cast e (single b Z) = single (b.1, b.2.cast e) Z := by
  subst e
  rfl

end Form1

end CoreLean
