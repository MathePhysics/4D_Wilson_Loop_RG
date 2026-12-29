module

public import CoreLean.WilsonLoop.Core.StepIdentity

/-!
# The tests at the points where the weights of a step do not vanish
-/


@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Terms

variable (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) (W : Finset (Site C.size))
  (V : Data G C.toScales)


/-! ### Bounds of the weights -/

variable {H ℓ hLR Ω W V} in
/-- **`χ_{n+1}(Ω_{n+1})` is a factor of `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}`**: where the product does
not vanish, neither does the test function of `Ω_{n+1}` at the field `(W, M(V^{out}_n))`. -/
theorem regionTest_ne_zero_of_stepOuterWeight_ne_zero {g : ℝ}
    {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}
    (h : H.stepOuterWeight ℓ hLR Ω W V g w Vo ≠ 0) :
    H.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (H.stepNewField ℓ hLR Ω w Vo) ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul h)

variable {H ℓ} in
/-- **`ζ(Ω^c_{n+1})` is a factor of `ζ χ_n e^{-g_n^{-2} 𝐆}`**: where the product does not vanish,
neither does `ζ(Ω^c_{n+1})`. -/
theorem stepZeta_ne_zero_of_stepFieldWeight_ne_zero {Ω : Finset (C.r (n + 1) hk).Idx} {g : ℝ}
    {Vn : GField G (C.cellNum n)} {Vn' : GField G (C.cellNum (n + 1))}
    (h : H.stepFieldWeight ℓ Ω g Vn Vn' ≠ 0) : H.stepZeta ℓ hk g Ω Vn Vn' ≠ 0 :=
  left_ne_zero_of_mul (left_ne_zero_of_mul h)


end Terms


section Measurability

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)
include hS

variable {ℓ} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk} {V : Data G C.toScales}
  (F : GField G (C.cellNum n)) {heM₁ : K.eM₁ ≤ C.mT + C.k}
  (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) {ε : ℝ}
  (hfam : ∀ Vout : ℓ.stepOutBonds Ω → G.carrier,
    H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε (GField.glue (ℓ.stepOutBonds Ω) Vout F))
include hfam

variable {a₈ : ℝ} (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤
    unitFixedRadius H.cubeTest.r C.L) {g a : ℝ} (hg : 0 ≤ g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈)
include ha₈ hg ha haa₈

end Measurability

/-! ### The hypotheses and the setting -/

variable {r : ℝ} {L : ℕ}

namespace StepIdentitySetting

variable {H} [NeZero N] {O : OldTestsConstants} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {ℓ} {hk : n < C.k}
  (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)


end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
