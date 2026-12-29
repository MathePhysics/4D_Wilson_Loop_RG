module

public import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Module.SignedPerm

/-!
# Signed permutations of the labels of the momenta of a torus

A signed permutation `R = (σ, ε)` of the axes acts on the labels `q : ι → ZMod N` of the momenta
of the torus `(ℤ/N)^ι` and on its sites by `(R q)_{σ i} = ε_i q_i`
(`SignedPerm.piLinearEquiv`).  It preserves the pairing of the labels and the sites, so the plane
waves are covariant, `ψ_{Rq}(Rx) = ψ_q(x)` (`planeWave_piLinearEquiv`), and it acts on the momenta
as on `ℝ^ι` modulo `2π ℤ^ι`: `p_{Rq} ≡ R p_q` (`torusMomentum_piLinearEquiv_sub_mem_cubicLattice`;
the momenta are taken with the representatives in `(-π, π]`, which `R` does not preserve).

Every momentum of the torus is the momentum of a label modulo `2π ℤ^ι`
(`exists_sub_torusMomentum_mem_cubicLattice`).

## Main statements

* `planeWave_piLinearEquiv`: `ψ_{Rq}(Rx) = ψ_q(x)`.
* `torusMomentum_piLinearEquiv_sub_mem_cubicLattice`: `p_{Rq} - R p_q ∈ 2π ℤ^ι`.
* `exists_sub_torusMomentum_mem_cubicLattice`: a momentum of the torus is `p_q` modulo `2π ℤ^ι`.
-/

@[expose] public section

open EuclideanSpace
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]

/-- **The plane waves are covariant under the signed permutations**: `ψ_{Rq}(Rx) = ψ_q(x)`, as `R`
preserves the dot product. -/
@[simp]
theorem planeWave_piLinearEquiv {d : ℕ} (R : SignedPerm (Fin d)) (q x : Fin d → ZMod N) :
    planeWave (R.piLinearEquiv (ZMod N) (ZMod N) q) (R.piLinearEquiv (ZMod N) (ZMod N) x) =
      planeWave q x := by
  simp

/-- `ψ_{Rq}(x) = ψ_q(R⁻¹ x)`. -/
theorem planeWave_piLinearEquiv_left {d : ℕ} (R : SignedPerm (Fin d)) (q x : Fin d → ZMod N) :
    planeWave (R.piLinearEquiv (ZMod N) (ZMod N) q) x =
      planeWave q ((R.piLinearEquiv (ZMod N) (ZMod N)).symm x) := by
  conv_lhs => rw [← (R.piLinearEquiv (ZMod N) (ZMod N)).apply_symm_apply x]
  exact planeWave_piLinearEquiv R q _

/-- **The signed permutations act on the momenta of the labels modulo `2π ℤ^ι`**:
`p_{Rq} - R p_q ∈ 2π ℤ^ι`, both being `2π ṽ / N` for representatives `ṽ` of `R q`
(`toLp_sub_torusMomentum_mem_cubicLattice`). -/
theorem torusMomentum_piLinearEquiv_sub_mem_cubicLattice (R : SignedPerm ι) (q : ι → ZMod N) :
    torusMomentum (R.piLinearEquiv (ZMod N) (ZMod N) q) -
      R.linearIsometryEquiv 2 ℝ ℝ (torusMomentum q) ∈ cubicLattice ι π := by
  have h := toLp_sub_torusMomentum_mem_cubicLattice
    (q := R.piLinearEquiv (ZMod N) (ZMod N) q)
    (v := fun j ↦ (R.sign (R.perm.symm j) : ℤ) * (q (R.perm.symm j)).valMinAbs) fun j ↦ by
      simp [SignedPerm.piLinearEquiv_apply]
  rw [← neg_mem_iff, neg_sub]
  convert h using 2
  ext j
  simp only [SignedPerm.linearIsometryEquiv_apply, torusMomentum_apply, Int.cast_mul,
    zsmul_eq_mul]
  ring

omit [Fintype ι] in
/-- **Every momentum of the torus is the momentum of a label modulo `2π ℤ^ι`**: for
`ξ ∈ (2π/N) ℤ^ι` there is a label `q` with `ξ - p_q ∈ 2π ℤ^ι`. -/
theorem exists_sub_torusMomentum_mem_cubicLattice {ξ : EuclideanSpace ℝ ι}
    (hξ : ξ ∈ torusMomenta ι N) : ∃ q : ι → ZMod N, ξ - torusMomentum q ∈ cubicLattice ι π := by
  choose m hm using mem_cubicLattice.1 hξ
  refine ⟨fun i ↦ m i, ?_⟩
  have h := toLp_sub_torusMomentum_mem_cubicLattice (N := N) (q := fun i ↦ (m i : ZMod N)) (v := m)
    fun i ↦ rfl
  convert h using 2
  ext i
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [← hm i]
  field_simp

end CoreLean.WilsonLoop
