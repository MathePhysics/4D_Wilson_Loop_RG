module

public import CoreLean.WilsonLoop.Proof.ConstructionSystem

/-!
# The covers of a tube setting: the tori of the chain `𝔗_∞`

[WL] `sec:flow-coefficients` defines the coefficients of the steps in infinite volume, as limits
along the chain `𝔗_∞` of the tori of the periods `2 L^m u`, each of which covers the ones before
(`eq:beta-definition`).  For a tube setting `S` (a tube, a cutoff `K`, an order `k` and a torus of
side `2 L^{m_𝕋}`), its cover `S.cover c` is the tube setting of the same tube, cutoff and order on
the torus of side `2 L^{m_𝕋 + c}`, which covers that of `S` `L^c` times per side.  The covers of `S`
are the tori of the chain which contain the torus of `S`.

## Main definitions

* `ParameterConstants.TubeSetting.cover`: the tube setting on the torus `L^c 𝕋`.

## Main statements

* `ParameterConstants.TubeSetting.cellNum_cover`, `size_cover`: the sides of the levels of `L^c 𝕋`
  are `L^c` times those of `𝕋`.
* `ParameterConstants.TubeSetting.Admits.cover`: the covers of a torus which admits the step `k`
  admit it ([WL] `sec:flow-coefficients`: the larger tori of the chain admit the steps of the
  smaller ones).
* `ParameterConstants.TubeSetting.tendsto_size_cover`: the sides of the covers tend to infinity.

## References

* [WL] `sec:flow-coefficients`, `eq:beta-definition`, `lem:infinite-volume`.
-/

@[expose] public section

open Filter

namespace CoreLean.WilsonLoop

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- **The cover `L^c 𝕋` of the torus of a tube setting** ([WL] `sec:flow-coefficients`, the chain
`𝔗_∞`): the tube setting of the same tube, cutoff and order on the torus of side `2 L^{m_𝕋 + c}`,
into which the grids fit as they fit into the smaller torus. -/
@[simps]
def cover (c : ℕ) : PC.TubeSetting where
  tube := S.tube
  K := S.K
  k := S.k
  mT := S.mT + c
  le_cutoff := S.le_cutoff
  one_le_mT := le_add_right S.one_le_mT
  fits j hj := (S.fits j hj).trans (by omega)

@[simp]
theorem cover_zero : S.cover 0 = S := rfl

@[simp]
theorem cover_cover (a b : ℕ) : (S.cover a).cover b = S.cover (a + b) := by
  simp only [cover, Nat.add_assoc]

/-- The cube systems of the covers have the scales, the block sizes and the cube sizes of `S`; only
the torus grows. -/
@[simp]
theorem cubeSystem_cover_eR (c j : ℕ) : (S.cover c).cubeSystem.eR j = S.cubeSystem.eR j := rfl

@[simp]
theorem cubeSystem_cover_M (c : ℕ) : (S.cover c).cubeSystem.M = S.cubeSystem.M := rfl

/-- **The levels of `L^c 𝕋` have `L^c` times the sides of those of `𝕋`.** -/
theorem cellNum_cover (c : ℕ) {j : ℕ} (hj : j ≤ S.mT + S.k) :
    (S.cover c).cubeSystem.cellNum j = L ^ c * S.cubeSystem.cellNum j := by
  change 2 * L ^ (S.mT + c + S.k - j) = L ^ c * (2 * L ^ (S.mT + S.k - j))
  rw [show S.mT + c + S.k - j = c + (S.mT + S.k - j) by omega, pow_add]
  ring

/-- **The side of `L^c 𝕋` is `L^c ℓ_𝕋`.** -/
theorem size_cover (c : ℕ) : (S.cover c).cubeSystem.size = L ^ c * S.cubeSystem.size := by
  change 2 * L ^ (S.mT + c + S.k) = L ^ c * (2 * L ^ (S.mT + S.k))
  rw [show S.mT + c + S.k = c + (S.mT + S.k) by omega, pow_add]
  ring

variable {S} in
/-- **The covers of a torus which admits the step `k` admit it** ([WL] `sec:flow-coefficients`). -/
theorem Admits.cover (h : S.Admits) (c : ℕ) : (S.cover c).Admits :=
  (S.cover c).admits_iff.2 ((S.admits_iff.1 h).trans (Nat.le_add_right _ _))

/-- **The sides of the covers tend to infinity.** -/
theorem tendsto_size_cover :
    Tendsto (fun c ↦ ((S.cover c).cubeSystem.size : ℝ)) atTop atTop := by
  have hL := PC.one_lt_cast_L
  have hS : (0 : ℝ) < S.cubeSystem.size := by
    exact_mod_cast Nat.mul_pos two_pos (pow_pos S.cubeSystem.L_pos _)
  simp_rw [size_cover, Nat.cast_mul, Nat.cast_pow]
  exact (tendsto_pow_atTop_atTop_of_one_lt hL).atTop_mul_const hS

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
