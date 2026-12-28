module

public import CoreLean.WilsonLoop.Core.ZetaLocal

@[expose] public section

/-!
# The weight `ζ(Ω^c_{n+1})` as a product over the components

The factors of the gauge fixing are products over the points of `T^{(n+1)}` (`HistoryTests.gaugeFactor`), so that the weight `ζ(Ω^c_{n+1})` is a
product over the components of the complement of a union `Λ ⊆ Ω_{n+1}` of cubes (`HistoryTests.stepZeta_eq_prod`, Core, `lem:step-weight-components`).
The factor of a component reads the two tests at the cubes of the component outside `Ω_{n+1}` and the transports in the blocks there
(`Label.zetaPart_congr`).
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

namespace TransportRule

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The cutoff of the axial gauge is a product over the points. -/
theorem axialCutoff_eq_prod (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) :
    𝔱.axialCutoff n hn ε P V = ∏ y ∈ P, 𝔱.axialCutoff n hn ε {y} V := by
  simp only [axialCutoff]
  rw [← prod_fiberwise_of_maps_to (t := P) (g := fun z => parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) fun z hz =>
    (Scales.mem_offCentrePoints.1 hz).1]
  refine prod_congr rfl fun y hy => prod_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, Scales.mem_offCentrePoints, mem_singleton]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ hy, h.2⟩, h.1⟩⟩

/-- The function of the gauge fixing is a sum over the points. -/
theorem gaugeFixingFunction_eq_sum (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingFunction n hn P V = ∑ y ∈ P, 𝔱.gaugeFixingFunction n hn {y} V := by
  simp only [gaugeFixingFunction]
  rw [← sum_fiberwise_of_maps_to (t := P) (g := fun z => parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) fun z hz =>
    (Scales.mem_offCentrePoints.1 hz).1]
  refine sum_congr rfl fun y hy => sum_congr ?_ fun _ _ => rfl
  ext z
  simp only [mem_filter, Scales.mem_offCentrePoints, mem_singleton]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1 ▸ hy, h.2⟩, h.1⟩⟩

end TransportRule

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {Ω X : Finset (C.r (n + 1) hk).Idx} {P Q : Finset (C.s (n + 1) hk).Idx} {κs : ℝ}
  {t t' : ℝ≥0∞} {f₁ f₂ f₁' f₂' : (C.s (n + 1) hk).Idx → ℝ≥0∞} {θ₁ θ₂ : (C.cells (n + 1) hk).Idx → ℝ}

/-- **The factors of a component read the tests of its cubes outside `Ω_{n+1}` and the factors of its points outside `Ω_{n+1}` only.** -/
theorem zetaPart_congr (h : ∀ c, sCube hk c ∈ X → sCube hk c ∉ Ω → f₁ c = f₂ c) (h' : ∀ c, sCube hk c ∈ X → sCube hk c ∉ Ω → f₁' c = f₂' c)
    (hθ : ∀ y, cellCube hk y ∈ X → cellCube hk y ∉ Ω → θ₁ y = θ₂ y) :
    ℓ.zetaPart hk Ω κs t t' f₁ f₁' θ₁ X P Q = ℓ.zetaPart hk Ω κs t t' f₂ f₂' θ₂ X P Q := by
  have key : ∀ (T T' : Finset (C.s (n + 1) hk).Idx), ∀ c ∈ (T \ refine _ _ Ω).filter (sCube hk · ∈ X) ∪ (T' \ refine _ _ Ω).filter (sCube hk · ∈ X),
      sCube hk c ∈ X ∧ sCube hk c ∉ Ω := fun T T' c hc => by
    rcases mem_union.1 hc with hc | hc <;>
      exact ⟨(mem_filter.1 hc).2, fun h1 => (mem_sdiff.1 (mem_filter.1 hc).1).2 (mem_refine.2 h1)⟩
  rw [zetaPart, zetaPart, softTerm_congr fun c hc => h c (key _ _ c hc).1 (key _ _ c hc).2,
    softTerm_congr fun c hc => h' c (key _ _ c hc).1 (key _ _ c hc).2]
  refine congrArg _ (prod_congr rfl fun y hy => hθ y (mem_filter.1 hy).2 fun h1 => ?_)
  exact (mem_filter.1 (mem_filter.1 hy).1).2 (mem_unionSites.2 h1)

end Label

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ)

/-- **The factor of the gauge fixing at a point `y` of `T^{(n+1)}`**: `z_n^{-(L⁴-1)} χ_Ax({y}, V_n) exp(-g_n^{-2} 𝐆({y}, V_n))`. -/
def gaugeFactor (V : GField G (C.cellNum n)) (y : (C.cells (n + 1) hk).Idx) : ℝ :=
  (gaugeNormalisation G g (H.ε n).toReal ^ (C.L ^ 4 - 1))⁻¹ * H.𝔱.axialCutoff n hk (H.ε n).toReal {y} V *
    Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk {y} V)

theorem prod_gaugeFactor (V : GField G (C.cellNum n)) (P : Finset (C.cells (n + 1) hk).Idx) : ∏ y ∈ P, H.gaugeFactor hk g V y =
    (gaugeNormalisation G g (H.ε n).toReal ^ ((C.L ^ 4 - 1) * #P))⁻¹ * H.𝔱.axialCutoff n hk (H.ε n).toReal P V *
      Real.exp (-(1 / g ^ 2) * H.𝔱.gaugeFixingFunction n hk P V) := by
  simp only [gaugeFactor]
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, ← TransportRule.axialCutoff_eq_prod, ← Real.exp_sum, ← mul_sum,
    ← TransportRule.gaugeFixingFunction_eq_sum, inv_pow, ← pow_mul]

theorem gaugeFactor_nonneg (V : GField G (C.cellNum n)) (y : (C.cells (n + 1) hk).Idx) : 0 ≤ H.gaugeFactor hk g V y :=
  mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G g _) _)) (H.𝔱.axialCutoff_nonneg ..)) (Real.exp_pos _).le

/-- The term of a pair in `ζ(Ω^c_{n+1})` as the product of its factors. -/
theorem zetaTerm_eq_zetaPart (Ω : Finset (C.r (n + 1) hk).Idx) (P Q : Finset (C.s (n + 1) hk).Idx) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : H.zetaTerm ℓ hk g Ω P Q V W =
      ℓ.zetaPart hk Ω H.κs (H.ε (n + 1)) (2 * H.ϑ n) (fun c => H.cubeTest.test (n + 1) hk c W) (fun c => H.deviation n hk c V) (H.gaugeFactor hk g V)
        univ P Q := by
  simp only [Label.zetaPart, mem_univ, filter_true, zetaTerm]
  rw [prod_gaugeFactor]
  ring

/-- **`lem:step-weight-components`** (Core): the weight `ζ(Ω^c_{n+1})` is the product over the components of the complement of a union `Λ ⊆ Ω_{n+1}` of
cubes of `𝗋_{n+1}` of the sums over the pairs of the components of the products of their factors. -/
theorem stepZeta_eq_prod {Λ Ω : Finset (C.r (n + 1) hk).Idx} (hΛ : Λ ⊆ Ω) (hΩ : Ω ∈ ℓ.newRegions hk) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) : H.stepZeta ℓ hk g Ω V W = ∏ X : touchComponents Λᶜ, ∑ p ∈ ℓ.zetaPairs hk Ω X.1,
      ℓ.zetaPart hk Ω H.κs (H.ε (n + 1)) (2 * H.ϑ n) (fun c => H.cubeTest.test (n + 1) hk c W) (fun c => H.deviation n hk c V) (H.gaugeFactor hk g V)
        X.1 p.1 p.2 := by
  simp only [stepZeta, H.zetaTerm_eq_zetaPart]
  exact Label.sum_zetaPart_eq_prod hΛ hΩ

end HistoryTests

end WilsonLoop

end CoreLean

end
