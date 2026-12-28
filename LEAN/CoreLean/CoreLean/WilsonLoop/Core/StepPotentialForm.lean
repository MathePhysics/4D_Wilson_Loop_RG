module

public import CoreLean.WilsonLoop.Core.StepPotential
public import CoreLean.WilsonLoop.Core.LayerArgPotentials
public import CoreLean.WilsonLoop.Core.ArgPotentials

@[expose] public section

/-!
# The potential of a step in the form of the inner integral

Core, `prop:inner-pairs`: as a function of the inner field the potential of a step (`stepArgPot`) has the form and the bounds of `def:fluctuation-data`(ii). Its quadratic
part is that of the localised action, with the constant `ε°_V` of `lem:outer-potentials`; the potentials of the old `𝐑`-terms, of the weight, and of
the old boundary and relic terms are bounded only, and they are a part of the remainder of this form. A new boundary term with the domain `X` reads the potentials of the
domains `Y` in `X` only, and the arguments have the bounds of a step near `X` only; the potentials of the other domains are therefore replaced by zero.

* `isPot_stepArgPot`: the form and the bounds of `stepArgPot`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

variable {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

/-- **The potential of a step has the form and the bounds of `def:fluctuation-data`(ii)** as a function of the inner field (Core, `prop:inner-pairs`), for the domains which
meet a set `Λ` of cubes in `Λ₀`: the form has the bound `ε` of the localised action, plus the common bound `ε₁` of the other three parts divided by `E₁`. The potentials are formed
for the domains with a property `Q` and are zero for the others. -/
theorem isPot_stepArgPot {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
    {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    (hbs : 𝒢.bs = bStarO 𝒢.S n) (hle : G.carrier ≤ G.complexified) (hM : 1 ≤ 𝒢.S.mM)
    (hM6 : 6 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM) (hκ : 1 ≤ κ) (hE₁ : 1 ≤ E₀) {t n' γ₀ : ℝ} (ht : 0 < t) (hn : 0 < n') (hγ : 0 < γ₀) (hs : t + n' + γ₀ ≤ 𝔫.cly)
    (hC₁₀ : 0 < 𝔫.C₁₀) (hεf : 0 < 𝔫.εf) {Λ Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hΛ₀ : gset 𝒢.S (n + 1) Λ₀ = 𝒢.Λ) (hΛ : Λ ⊆ Λ₀) {Sb : Set (Bd 𝒢.S n)} (hSb : Sb ⊆ 𝒢.bs)
    {t₁ tout : ℝ} (ht₁ : 0 < t₁) (htout : 0 < tout) {a : Finset (scaleGrid 𝒢.S n).Idx → RepArgs N (SequenceAverages.N0 𝒢.S) j → 𝒢.Fld}
    {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
    {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {ι : Type*} {Tb : Finset ι}
    {τ : RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
    {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {An : Finset (Site (SequenceAverages.N0 𝒢.S))}
    {fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)}
    {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop} (h : ∀ Y, Meets Λ Y → Q Y → IsLayerArg (𝒢 := 𝒢) (gset 𝒢.S n Y) t n' γ₀ 𝒞.g 𝔫.εf Y₀ D₀ Rb An fl 𝒟 (a Y) (S₀ 𝒢.S n Sb Y) t₁)
    (hT₀ : ∀ Y, Meets Λ Y → Q Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) 𝒟)
    (ha0 : ∀ Y, ∀ x ∈ 𝒟, ∀ μ y, (μ, y) ∉ S₀ 𝒢.S n 𝒢.bs Y → a Y x μ y = 0) (hat : ∀ Y, ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ μ y, ‖a Y x μ y‖ ≤ tout)
    {b₃ b₄ b₅ : Finset (scaleGrid 𝒢.S n).Idx → ℝ} {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h₃ : ∀ Y, Meets Λ Y → Q Y → IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) T
        (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
        (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) (b₃ Y))
    (h₄ : ∀ Y, Meets Λ Y → Q Y → IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) w Y) (b₄ Y))
    (h₅ : ∀ Y, Meets Λ Y → Q Y → IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + a Y x) Tb (τ x) Y) (b₅ Y))
    (hb : ∀ Y, Meets Λ Y → Q Y → b₃ Y + b₄ Y + b₅ Y ≤ ε₁ * Real.exp (-(4 / 5) * κ * dn Y))
    {x₀ : RepArgs N (SequenceAverages.N0 𝒢.S) j} (h₀ : x₀.IsBase G) {𝒪 : Set (RepCoords hG (SequenceAverages.N0 𝒢.S) j)} (hO : IsOpen 𝒪) (hz : ∀ z ∈ 𝒪, x₀.ofCoords z ∈ 𝒟)
    {E₁ ε : ℝ} (hE₁' : 1 ≤ E₁) (hε : 𝔫.C₁₀ * 𝔫.εf * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ 𝔫.q ≤ ε) (hEε : E₀ * outerPotentialConst 𝔫 ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) t₁ tout ≤ E₁ * ε) :
    IsPot G Λ Sb 𝒪 κ E₁ (ε + ε₁ / E₁) t₁
      (fun Y z B => if Q Y then stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ (x₀.ofCoords z) Y B else 0) := by
  have hsub : gset 𝒢.S (n + 1) Λ ⊆ gset 𝒢.S (n + 1) Λ₀ := (gset_subset_iff 𝒢.step.lt_k).2 hΛ
  have hV : ∀ Y, Meets Λ Y → IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁
      (fun x B => if Q Y then stepArgPot 𝒱 𝒞 O Λ₀ a T f hT w Tb τ x Y B - layerArgPot 𝒱 𝒞 (gset 𝒢.S n Y) (a Y) x B else 0) (ε₁ * Real.exp (-(4 / 5) * κ * dn Y)) := fun Y hY => by
    by_cases hQ : Q Y
    · have hm : Meets Λ₀ Y := ⟨hY.1, hY.2.mono (Set.inter_subset_inter_right _ hsub)⟩
      refine Eq.mp (congrArg (fun V => IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁ V (ε₁ * Real.exp (-(4 / 5) * κ * dn Y))) (funext fun x => funext fun B => ?_))
        ((((h₃ Y hY hQ).add (h₄ Y hY hQ)).add (h₅ Y hY hQ)).mono subset_rfl (hb Y hY hQ))
      refine Eq.trans ?_ (ite_eq_left hQ).symm
      unfold stepArgPot
      rw [ite_eq_left hm, add_sub_cancel_left]
    · refine Eq.mp (congrArg (fun V => IsArgPotential hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁ V (ε₁ * Real.exp (-(4 / 5) * κ * dn Y)))
        (funext fun x => funext fun B => (ite_eq_right hQ).symm)) ((IsArgPotential.zero hG Y₀ D₀ Rb An fl 𝒟 (S₀ 𝒢.S n Sb Y) t₁).mono subset_rfl (mul_nonneg hε₁ (Real.exp_nonneg _)))
  refine Eq.mp (congrArg (IsPot G Λ Sb 𝒪 κ E₁ (ε + ε₁ / E₁) t₁) (funext fun Y => funext fun z => funext fun B => ?_))
    (isPot_add_argPotential hO h₀ hz hE₁' hε₁ (isPot_layerArgPot (𝒱 := 𝒱) hbs hle hM hM6 hκ hE₁ ht hn hγ hs hC₁₀ hεf (hsub.trans hΛ₀.subset) hSb ht₁ htout h hT₀ ha0 hat hO h₀ hz (zero_le_one.trans hE₁') hε hEε) hV)
  by_cases hQ : Q Y
  · rw [ite_eq_left hQ, ite_eq_left hQ, ite_eq_left hQ, add_sub_cancel]
  · rw [ite_eq_right hQ, ite_eq_right hQ, ite_eq_right hQ, add_zero]

end CoreLean.WilsonLoop

end
