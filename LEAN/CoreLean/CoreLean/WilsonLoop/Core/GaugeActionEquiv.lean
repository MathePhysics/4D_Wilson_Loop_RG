module

public import CoreLean.SFCovariance

/-!
# The adjoint action of a gauge transformation as linear equivalences

Upstream's `SFCovariance.lean` writes the action `Ad_u` of a gauge transformation `u` on the
`0`-forms, the `1`-forms, the functions on `𝐁` and the functions on the bonds of the layers as
endomorphisms (`SFCov.AdL0`, `SFCov.AdL1`, `SFCov.AdLB`, `SFCov.AdLFun`), together with their
inverses `Ad_{u⁻¹}`.  This file packages them as linear equivalences, the form taken by the
transports of the operators of a pair (`PairConcrete.Data.Transport`,
`Core/PairOperatorsTransport.lean`; Core, `thm:propagators`(iii)).

## Main definitions

* `CoreLean.SFCov.AdLFunLE v`: the pointwise action `μ ↦ (i ↦ Ad_{v(i)} μ(i))` of the functions on a
  type, with the inverse `Ad_{v⁻¹}`.
* `CoreLean.SFCov.AdL1LE S u`: `Ad_u` on the `1`-forms, with the inverse `Ad_{u⁻¹}`.

## Implementation notes

The equivalences apply definitionally as upstream's maps (`fun i ↦ Ad (v i) (μ i)`, `AdF1 u`), so
statements written in upstream's conventions are instances of statements about the equivalences.

## References

* Core, `thm:propagators`(iii), the proof of `thm:unit-lattice`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace SFCov

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The pointwise action on the functions on a type -/

section Fun

variable {ι : Type*}

/-- **`Ad_v` pointwise as a linear equivalence** of the functions on a type (`AdLFun`), with the
inverse `Ad_{v⁻¹}`: the action of the values of a gauge transformation on the `0`-forms, on the
functions on `𝐁` and on the functions on the bonds of the layers. -/
def AdLFunLE (v : ι → GLN) : (ι → Mat) ≃ₗ[ℂ] (ι → Mat) :=
  LinearEquiv.ofLinearMap (AdLFun v) (AdLFun fun i ↦ (v i)⁻¹) (AdLFun_mul_inv v)
    (AdLFun_inv_mul v)

@[simp]
theorem coe_AdLFunLE (v : ι → GLN) : ⇑(AdLFunLE v) = ⇑(AdLFun v) :=
  rfl

theorem AdLFunLE_apply (v : ι → GLN) (μ : ι → Mat) (i : ι) :
    AdLFunLE v μ i = Ad (v i) (μ i) :=
  rfl

theorem AdLFunLE_symm (v : ι → GLN) : (AdLFunLE v).symm = AdLFunLE fun i ↦ (v i)⁻¹ :=
  rfl

@[simp]
theorem AdLFunLE_symm_apply (v : ι → GLN) (μ : ι → Mat) (i : ι) :
    (AdLFunLE v).symm μ i = Ad (v i)⁻¹ (μ i) :=
  rfl

end Fun

/-! ### The action on the `1`-forms -/

variable (S : Lattices.SeqDom)

/-- **`Ad_u` on the `1`-forms as a linear equivalence** (`AdL1`), with the inverse `Ad_{u⁻¹}`. -/
def AdL1LE (u : Site (SequenceAverages.N0 S) → GLN) :
    Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearEquiv.ofLinearMap (AdL1 S u) (AdL1 S fun x ↦ (u x)⁻¹) (AdL1_mul_inv S u)
    (AdL1_inv_mul S u)

@[simp]
theorem coe_AdL1LE (u : Site (SequenceAverages.N0 S) → GLN) : ⇑(AdL1LE S u) = ⇑(AdL1 S u) :=
  rfl

theorem AdL1LE_apply (u : Site (SequenceAverages.N0 S) → GLN)
    (A : Form1 N (SequenceAverages.N0 S)) :
    AdL1LE S u A = AdF1 u A :=
  rfl

theorem AdL1LE_symm (u : Site (SequenceAverages.N0 S) → GLN) :
    (AdL1LE S u).symm = AdL1LE S fun x ↦ (u x)⁻¹ :=
  rfl

@[simp]
theorem AdL1LE_symm_apply (u : Site (SequenceAverages.N0 S) → GLN)
    (A : Form1 N (SequenceAverages.N0 S)) :
    (AdL1LE S u).symm A = AdF1 (fun x ↦ (u x)⁻¹) A :=
  rfl

end SFCov

end CoreLean
