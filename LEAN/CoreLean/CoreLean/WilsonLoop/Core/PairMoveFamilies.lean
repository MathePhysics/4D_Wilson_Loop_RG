module

public import CoreLean.WilsonLoop.Core.EvaluationFamilies
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.WilsonLoop.Lattice.GFieldLie

/-!
# Restrictions and moves of families of pairs

The formations of the pairs of the constructions (Core `def:evaluation-pairs`) restrict pairs to
smaller sets and move them by fields and functions (`eq:moved-pair`).  Along a formation
(`Core/EvaluationFamilies.lean`, Core "Continuation along a formation") both operations take
families to families: the restriction is linear in the pair, and the moved pair
`(e^{ia𝐀}𝐔, 𝐉 + (J(e^{ia𝐀}𝐔) - J(𝐔)) + D_𝐔ψ')` is a rational function of the values of `𝐔`, of
the exponentials of the field and of the function (`PairOn.move_J_eq_current`); at a real spacing
the move of a real pair by a field and a function with values in `𝔤` is real.

## Main statements

* `CoreLean.WilsonLoop.PairOn.IsFormationFamily.restrict`: the restrictions of a family.
* `CoreLean.WilsonLoop.PairOn.IsReal.move`: the moved pair of a real pair by a field and a
  function with values in `𝔤`, at a real spacing, is real.
* `CoreLean.WilsonLoop.PairOn.analyticAt_toAmbient_move`: the moved pairs of analytic families of
  pairs, fields and functions are analytic.
* `CoreLean.WilsonLoop.PairOn.IsFormationFamily.move`: the moved pairs of a family by holomorphic
  families of fields and functions with values in `𝔤` at the real parameters are a family.

## References

* Core `eq:moved-pair`, `def:evaluation-pairs`, "Continuation along a formation" after
  `def:derived-terms`, `def:current`.
-/

@[expose] public section

open Set Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

namespace PairOn

variable [NeZero n] {G : GaugeGroup N} {X Y : Finset (Site n)}

/-! ### Restriction -/

/-- The restriction of the pairs to the bonds of `Y ⊆ X`, on the ambient spaces:
`PairOn.toAmbient (q.restrict h) = restrictAmbient h q.toAmbient`. -/
def restrictAmbient (h : Y ⊆ X) : Ambient N X → Ambient N Y := fun a ↦
  (fun b ↦ a.1 ⟨b, bondsIn_mono h b.2⟩, fun b ↦ a.2 ⟨b, bondsIn_mono h b.2⟩)

theorem toAmbient_restrict (h : Y ⊆ X) (q : PairOn N X) :
    (q.restrict h).toAmbient = restrictAmbient h q.toAmbient :=
  rfl

theorem differentiable_restrictAmbient (h : Y ⊆ X) :
    Differentiable ℂ (restrictAmbient (N := N) h) := by
  unfold restrictAmbient
  fun_prop

/-- **The restrictions of a family along a formation are a family.** -/
theorem IsFormationFamily.restrict {ι : Type*} [Finite ι] {F : FormationDomain ι}
    {φ : (ι → ℂ) → PairOn N X} (hφ : IsFormationFamily G F φ) (h : Y ⊆ X) :
    IsFormationFamily G F fun z ↦ (φ z).restrict h :=
  hφ.map (g := PairOn.restrict h) (differentiable_restrictAmbient h) (toAmbient_restrict h)
    fun _ hq ↦ IsReal.restrict hq h

/-! ### The moved pairs of real pairs -/

/-- **The configuration of a real pair has its values in `G`**, as it is continued by `1`. -/
theorem IsReal.isGField_toConfig {q : PairOn N X} (hq : q.IsReal G) :
    LatticeKappa.IsGField G q.toConfig := fun μ x ↦ by
  unfold toConfig
  split_ifs
  exacts [(hq _).1, G.carrier.one_mem]

/-- **The moved pair of a real pair is real** (Core `eq:moved-pair`): at a real spacing, by a
field and a function with values in `𝔤`, the first entry `e^{ia𝐀}𝐔` has its values in `G` and the
second entry `𝐉 + (J(e^{ia𝐀}𝐔) - J(𝐔)) + D_𝐔ψ'` in `𝔤`. -/
theorem IsReal.move (hG : G.LieInput) {a : ℝ} {q : PairOn N X} (hq : q.IsReal G)
    {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) {ψ : Form0 N n} (hψ : ∀ x, ψ x ∈ G.lie) :
    (q.move (a : ℂ) hG A ψ).IsReal G := fun b ↦ by
  have hU := hq.isGField_toConfig
  refine ⟨G.carrier.mul_mem ((hA _ _).2 a) (hq b).1, ?_⟩
  rw [move_J_eq_current]
  have ha : ((a : ℂ)).im = 0 := Complex.ofReal_im a
  exact hG.add_mem _ (hG.add_mem _ (hq b).2 _ (hG.sub_mem
    (current_mem_lie_of_isGField hG ha (hU.expMul a hA) _ _)
    (current_mem_lie_of_isGField hG ha hU _ _))) _ (hU.D0_mem_lie hG a hψ _ _)

/-! ### The moved pairs of analytic families -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {q : E → PairOn N X} {e₀ : E}

/-- The first entries of an analytic family of pairs are analytic. -/
theorem analyticAt_U (hq : AnalyticAt ℂ (fun e ↦ (q e).toAmbient) e₀) (b : bondsIn X) :
    AnalyticAt ℂ (fun e ↦ ((q e).U b : Mat)) e₀ :=
  analyticAt_pi_iff.1 (analyticAt_fst.comp hq) b

/-- The second entries of an analytic family of pairs are analytic. -/
theorem analyticAt_J (hq : AnalyticAt ℂ (fun e ↦ (q e).toAmbient) e₀) (b : bondsIn X) :
    AnalyticAt ℂ (fun e ↦ (q e).J b) e₀ :=
  analyticAt_pi_iff.1 (analyticAt_snd.comp hq) b

/-- **The configurations of an analytic family of pairs are analytic**, as they are continued by
the constant `1`. -/
theorem analyticAt_toConfig (hq : AnalyticAt ℂ (fun e ↦ (q e).toAmbient) e₀) (μ : Fin 4)
    (x : Site n) : AnalyticAt ℂ (fun e ↦ ((q e).toConfig μ x : Mat)) e₀ := by
  by_cases h : (μ, x) ∈ bondsIn X
  · simp only [toConfig, h, ↓reduceDIte]
    exact analyticAt_U hq ⟨(μ, x), h⟩
  · simp only [toConfig, h, ↓reduceDIte]
    exact analyticAt_const

variable (a : ℂ) (hG : G.LieInput)

/-- **The moved pairs of analytic families of pairs, fields and functions are analytic** (Core
`eq:moved-pair`, through `PairOn.move_J_eq_current` and `analyticAt_current`). -/
theorem analyticAt_toAmbient_move (hq : AnalyticAt ℂ (fun e ↦ (q e).toAmbient) e₀)
    {A : E → Form1 N n} (hA : ∀ μ x, AnalyticAt ℂ (fun e ↦ A e μ x) e₀) {ψ : E → Form0 N n}
    (hψ : ∀ x, AnalyticAt ℂ (fun e ↦ ψ e x) e₀) :
    AnalyticAt ℂ (fun e ↦ ((q e).move a hG (A e) (ψ e)).toAmbient) e₀ := by
  have hU := analyticAt_toConfig hq
  have hJ₁ := analyticAt_pi_iff.1 <| analyticAt_current a hG (U := fun e ↦
    expMul a (A e) (q e).toConfig) fun μ x ↦ analyticAt_expMul (hA μ x) (hU μ x)
  have hJ₀ := analyticAt_pi_iff.1 <| analyticAt_current a hG hU
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun b ↦ ?_) (analyticAt_pi_iff.2 fun b ↦ ?_)
  · exact (analyticAt_expU (hA _ _) _).fun_mul (analyticAt_U hq b)
  · simp only [move_J_eq_current]
    exact ((analyticAt_J hq b).add ((analyticAt_pi_iff.1 (hJ₁ b.1.1) b.1.2).sub
      (analyticAt_pi_iff.1 (hJ₀ b.1.1) b.1.2))).add (analyticAt_D0 (hU _ _) hψ)

end Analytic

/-- **The moved pairs of a family along a formation are a family** (Core "Continuation along a
formation", `def:evaluation-pairs`(iii)): at a real spacing, by holomorphic families of fields and
functions with values in `𝔤` at the real parameters. -/
theorem IsFormationFamily.move {ι : Type*} [Finite ι] {F : FormationDomain ι}
    {q : (ι → ℂ) → PairOn N X} (hq : IsFormationFamily G F q) (hG : G.LieInput) (a : ℝ)
    {A : (ι → ℂ) → Form1 N n} (hA : DifferentiableOn ℂ A F)
    (hAr : ∀ z ∈ F, star z = z → ∀ μ x, A z μ x ∈ G.lie) {ψ : (ι → ℂ) → Form0 N n}
    (hψ : DifferentiableOn ℂ ψ F) (hψr : ∀ z ∈ F, star z = z → ∀ x, ψ z x ∈ G.lie) :
    IsFormationFamily G F fun z ↦ (q z).move (a : ℂ) hG (A z) (ψ z) := by
  have := Fintype.ofFinite ι
  refine ⟨fun z hz ↦ ?_, fun z hz hzr ↦ (hq.mem_of_star_eq z hz hzr).move hG (hAr z hz hzr)
    (hψr z hz hzr)⟩
  have hqa := hq.analyticOnNhd z hz
  have hAa := hA.analyticOnNhd_of_finiteDimensional F.isOpen z hz
  have hψa := hψ.analyticOnNhd_of_finiteDimensional F.isOpen z hz
  exact (analyticAt_toAmbient_move (a : ℂ) hG hqa
    (fun μ x ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hAa μ) x)
    (analyticAt_pi_iff.1 hψa)).differentiableAt.differentiableWithinAt

end PairOn

end WilsonLoop

end CoreLean
