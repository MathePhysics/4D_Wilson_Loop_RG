module

public import CoreLean.WilsonLoop.Core.ActivityIntegrand
public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.StepFluctuationGeometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MulExpNeg

/-!
# Sums of local quadratic forms — `eq:remainder-local-bounds` with `eq:domain-sum`

A remainder made a sum of local terms (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:remainder-local`) is a sum `Σ_Y ½ ⟨A, 𝒬(Y) A⟩` over the domains `Y ∈ 𝐃_n`, the connected
unions of cubes of the grid `π_n`, of quadratic forms in the field on the bonds in `Y`, with
kernels bounded by `‖𝒬(Y)(b, b')‖ ≤ q e^{-κ' #(Y)}` (`eq:remainder-local-bounds`).  Since a
domain of `#(Y)` cubes carries at most `8M⁴#(Y)` bonds, and the sum of `e^{-κ d_n(Y)}` over the
domains through a cube is at most `c_dom` (`eq:domain-sum`), such a sum is at most
`8 M⁴ c_dom q Σ_b |A(b)|²` for `κ' ≥ κ + 1`: a bound by the square of the field with a constant
which does not depend on the volume.  This is how the Core bounds the remainder in the proof of
`lem:deviation-test-action` ("each term `Y` is at most `½ √N q_Y · 8 M⁴ #(Y) Σ_{b ∈ Y} |B̃(b)|²`,
and the sum over `Y` is bounded by `eq:domain-sum`").

## Main statements

* `CoreLean.WilsonLoop.FluctuationGeometry.IsCoreGeometry.norm_sum_quadratic_le`: in a geometry of
  the Core's estimates (`IsCoreGeometry M κ C`) whose sizes are at most the numbers of cubes, a sum
  over the domains of double sums over their bonds of terms bounded by
  `q e^{-κ' #(Y)} x_b x_{b'}`, `κ' ≥ κ + 1`, is at most `8 M⁴ C q Σ_b x_b²`.
* `CoreLean.WilsonLoop.Scales.size_stepGeometry_le_card`: the linear size of a domain of the
  geometry of a step is at most its number of cubes (`lem:pair-terms`, `d(Y) ≤ #(Y) - 1`).

## Main definitions

* `CoreLean.WilsonLoop.FluctuationGeometry.comapBonds`: a cube geometry pulled back along a map of
  the bonds, with `IsCoreGeometry.comapBonds` along an injective map (the bonds of a step carried by
  another lattice, `DomainSeq.stepFluctGeometry`).

## References

* Core, `lem:remainder-local`(iii), `eq:remainder-local-bounds`, `lem:cube-count`,
  `eq:domain-sum`, the proof of `lem:deviation-test-action` ("The action and the gauge fixing").
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

namespace FluctuationGeometry

variable {T T' ι 𝔊 Q : Type*} (K : FluctuationGeometry T ι 𝔊 Q)

/-! ### The geometry on other bonds -/

/-- **The geometry pulled back along a map of the bonds** `f : T' → T`: the same domains and
marked sets, the cubes of a bond `b` of `T'` being those of `f b`. -/
@[simps]
def comapBonds (f : T' → T) : FluctuationGeometry T' ι 𝔊 Q where
  domainCubes := K.domainCubes
  size := K.size
  markedCubes := K.markedCubes
  endCubes := K.endCubes ∘ f

variable {K}

@[simp]
theorem mem_bondsIn_comapBonds [Fintype T'] [DecidableEq Q] (f : T' → T) {X : Finset Q}
    {b : T'} : b ∈ (K.comapBonds f).bondsIn X ↔ K.endCubes (f b) ⊆ X := by
  simp

/-- A proper geometry is proper on the bonds of `T'`. -/
theorem IsProper.comapBonds (h : K.IsProper) (f : T' → T) : (K.comapBonds f).IsProper :=
  ⟨h.domainCubes_nonempty, h.markedCubes_nonempty, fun b ↦ h.endCubes_nonempty (f b)⟩

variable [Fintype T] [Fintype T'] [DecidableEq Q]

/-- The bonds of `T'` in `X` are mapped into those of `T` in `X`. -/
theorem mapsTo_bondsIn_comapBonds (f : T' → T) (X : Finset Q) :
    Set.MapsTo f ((K.comapBonds f).bondsIn X) (K.bondsIn X) :=
  fun _ hb ↦ mem_bondsIn.2 ((mem_bondsIn_comapBonds f).1 hb)

/-- Along an injective map, a union of `k` cubes carries at most `8M⁴k` bonds of `T'` if it
carries at most `8M⁴k` bonds of `T`. -/
theorem IsBondBounded.comapBonds {M : ℝ} (h : K.IsBondBounded M) {f : T' → T}
    (hf : Function.Injective f) : (K.comapBonds f).IsBondBounded M := fun X ↦ by
  have hc := card_le_card_of_injOn f (mapsTo_bondsIn_comapBonds (K := K) f X) hf.injOn
  exact le_trans (by exact_mod_cast hc) (h X)

/-- **The geometry of the Core's estimates on the bonds of `T'`**, along an injective map. -/
theorem IsCoreGeometry.comapBonds [Fintype ι] {M κ C : ℝ} (h : K.IsCoreGeometry M κ C)
    {f : T' → T} (hf : Function.Injective f) : (K.comapBonds f).IsCoreGeometry M κ C :=
  ⟨h.nonnegSize, h.isBondBounded.comapBonds hf, h.isDomainSummable⟩

/-! ### The sum of local quadratic forms -/

/-- **The sum of local quadratic forms** (Core, the proof of `lem:deviation-test-action`, from
`eq:remainder-local-bounds` and `eq:domain-sum`): in a geometry of the Core's estimates
(`IsCoreGeometry M κ C`, `κ ≥ 0`) whose sizes `d(Y)` are at most the numbers of cubes `#(Y)`, if the
terms `k(Y; b, b')` of the domain `Y` at its bonds are bounded by `q e^{-κ' #(Y)} x_b x_{b'}` with
`κ' ≥ κ + 1` and `q ≥ 0`, then the sum over the domains of the double sums over their bonds is at
most `8 M⁴ C q Σ_b x_b²`.  For `x_b = ‖A(b)‖` and the terms `𝒬(Y; A)(b, b')(A(b), A(b'))` of the
forms `⟨A, 𝒬(Y; A) A⟩`, the bound by the square of the field with a constant independent of the
volume: a domain carries at most `8M⁴#(Y)` bonds, `#(Y) e^{-κ' #(Y)} ≤ e^{-κ d(Y)}`
(`Real.mul_exp_neg_mul_le_exp_neg_mul`), and `eq:domain-sum` sums over the domains through a cube
of the ends of a bond (`IsCoreGeometry.sum_exp_mul_sum_bondsIn_le`). -/
theorem IsCoreGeometry.norm_sum_quadratic_le [Fintype ι] [Finite Q] {M κ C : ℝ}
    (h : K.IsCoreGeometry M κ C) (hκ : 0 ≤ κ) (hsize : ∀ y, K.size y ≤ #(K.domainCubes y))
    {κ' q : ℝ} (hκ' : κ + 1 ≤ κ') (hq : 0 ≤ q) {E : Type*} [SeminormedAddCommGroup E]
    {k : ι → T → T → E} {x : T → ℝ}
    (hk : ∀ y, ∀ b ∈ K.bondsIn (K.domainCubes y), ∀ b' ∈ K.bondsIn (K.domainCubes y),
      ‖k y b b'‖ ≤ q * Real.exp (-(κ' * #(K.domainCubes y))) * x b * x b') :
    ‖∑ y, ∑ b ∈ K.bondsIn (K.domainCubes y), ∑ b' ∈ K.bondsIn (K.domainCubes y), k y b b'‖ ≤
      8 * M ^ 4 * C * q * ∑ b, x b ^ 2 := by
  have := Fintype.ofFinite Q
  have hM : 0 ≤ 8 * M ^ 4 * q := by positivity
  calc _ ≤ ∑ y, q * Real.exp (-(κ' * #(K.domainCubes y))) *
        (#(K.bondsIn (K.domainCubes y)) * ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2) :=
        (norm_sum_le _ _).trans <| sum_le_sum fun y _ ↦
          norm_sum_sum_le_card_mul_sum_sq _ (by positivity) (hk y)
    _ ≤ ∑ y, 8 * M ^ 4 * q * (Real.exp (-(κ * K.size y)) *
          ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2) := sum_le_sum fun y _ ↦ by
        have hb := h.isBondBounded (K.domainCubes y)
        have hs : 0 ≤ ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2 := by positivity
        have he :=
          Real.mul_exp_neg_mul_le_exp_neg_mul (Nat.cast_nonneg _) hκ hκ' (hsize y)
        calc q * Real.exp (-(κ' * #(K.domainCubes y))) *
              (#(K.bondsIn (K.domainCubes y)) * ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2)
            ≤ q * Real.exp (-(κ' * #(K.domainCubes y))) *
              (8 * M ^ 4 * #(K.domainCubes y) * ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2) := by
              gcongr
          _ = 8 * M ^ 4 * q * ((#(K.domainCubes y) * Real.exp (-(κ' * #(K.domainCubes y)))) *
              ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2) := by ring
          _ ≤ _ := by gcongr
    _ = 8 * M ^ 4 * q * ∑ y, Real.exp (-(κ * K.size y)) *
          ∑ b ∈ K.bondsIn (K.domainCubes y), x b ^ 2 := (mul_sum ..).symm
    _ ≤ 8 * M ^ 4 * q * (C * ∑ b ∈ K.bondsIn univ, x b ^ 2) :=
        mul_le_mul_of_nonneg_left (h.sum_exp_mul_sum_bondsIn_le (𝒟 := univ)
          (fun y _ ↦ subset_univ _) fun b ↦ sq_nonneg (x b)) hM
    _ = 8 * M ^ 4 * C * q * ∑ b, x b ^ 2 := by
        rw [show K.bondsIn univ = univ from eq_univ_of_forall fun b ↦ mem_bondsIn.2
          (subset_univ _)]
        ring

end FluctuationGeometry

/-! ### The domains of a step -/

namespace Scales

variable {S : Scales} {j : ℕ} {hj : j ≤ S.k} {g : CubeGrid S.size}
  {B₀ : Finset (Fin 4 × Site (S.cellNum j))} {𝔊 : Type*} {markedCubes : 𝔊 → Finset g.Idx}

/-- **The linear size of a domain of a step is at most its number of cubes** (Core, the first
step of the proof of `lem:pair-terms`: `d(Y) ≤ #(Y) - 1` for a connected union of cubes). -/
theorem size_stepGeometry_le_card (Y : Cubes.domains g.num) :
    (S.stepGeometry j hj g B₀ markedCubes).size Y ≤
      #((S.stepGeometry j hj g B₀ markedCubes).domainCubes Y) := by
  rw [stepGeometry_size, stepGeometry_domainCubes]
  linarith [CubeGrid.linSize_le_card_sub_one (Cubes.mem_domains.1 Y.2)]

end Scales

end CoreLean.WilsonLoop
