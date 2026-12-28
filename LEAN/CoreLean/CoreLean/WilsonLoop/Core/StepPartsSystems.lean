module

public import CoreLean.WilsonLoop.Core.StepParts
public import CoreLean.WilsonLoop.Core.ArgsAtBackground

@[expose] public section

/-!
# Parts from systems and their values at the background

Core, the proof of `thm:step-density`: a summand of `P(X)` is given by a function which is holomorphic in the parameters of the representatives of a system. At the
background `U ω` the representative `(U ω, 0, 0, 0, J(U ω))` belongs to a system, and the number is the value there.

* `HasPart.of_systems`: the constructor.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n j : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {P : Type*} {Y W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)} {a : ℂ} {hG : G.LieInput}
  {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop} {e : ∀ F p x₀ O, 𝒮 F p x₀ O → RepCoords hG n j → ℂ}

omit [NeZero N] in
/-- The sets and the values of a part from systems depend on the pending variables through the systems and their functions only. -/
theorem sysPart_congr {F : ScaleForms N n} {p p' : P} (h1 : ∀ x₀ O, 𝒮 F p x₀ O ↔ 𝒮 F p' x₀ O) (h2 : ∀ x₀ O (h : 𝒮 F p x₀ O) (h' : 𝒮 F p' x₀ O), e F p x₀ O h = e F p' x₀ O h') :
    sysDat G Y W 𝒮 a F p = sysDat G Y W 𝒮 a F p' ∧ sysPart G Y W 𝒮 a e F p = sysPart G Y W 𝒮 a e F p' := by
  let Q := Σ' S : RepArgs N n j → Set (RepCoords hG n j) → Prop, ∀ x₀ O, S x₀ O → RepCoords hG n j → ℂ
  have h3 : (⟨𝒮 F p, e F p⟩ : Q) = ⟨𝒮 F p', e F p'⟩ := by
    have key : ∀ (S S' : RepArgs N n j → Set (RepCoords hG n j) → Prop) (f : ∀ x₀ O, S x₀ O → RepCoords hG n j → ℂ) (f' : ∀ x₀ O, S' x₀ O → RepCoords hG n j → ℂ),
        S = S' → (∀ x₀ O h h', f x₀ O h = f' x₀ O h') → (⟨S, f⟩ : Q) = ⟨S', f'⟩ := by
      rintro S _ f f' rfl hf
      exact congrArg (PSigma.mk S) (funext fun x₀ => funext fun O => funext fun h => hf x₀ O h h)
    exact key _ _ _ _ (funext fun x₀ => funext fun O => propext (h1 x₀ O)) h2
  exact ⟨congrArg (fun q : Q => sysDat G Y W (fun (_ : ScaleForms N n) (_ : P) => q.1) a F p) h3,
    congrArg (fun q : Q => sysPart G Y W (fun (_ : ScaleForms N n) (_ : P) => q.1) a (fun _ _ => q.2) F p) h3⟩

/-- **A number with a system at the background has a part.** -/
theorem HasPart.of_systems {b : ℝ} (hP : IsReadPart G W Rb A (sysDat G Y W 𝒮 a) (sysPart G Y W 𝒮 a e) b ∧ HasSystemValues G Y W 𝒮 a e)
    {𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y)} (h𝒜 : ∀ F p, 𝒜 F p ⊆ sysDat G Y W 𝒮 a F p) (hle : G.carrier ≤ G.complexified) {Ω : Type*} {F : Ω → ScaleForms N n}
    {p : Ω → P} {U : Ω → Config N n} (hU : ∀ ω μ z, U ω μ z ∈ G.carrier) {h : Ω → Fin j → Form1 N n} (hh : ∀ ω i μ z, h ω i μ z ∈ G.lieC) {free : Prop}
    (hfree : free → ∀ F p p', (∀ x₀ O, 𝒮 F p x₀ O ↔ 𝒮 F p' x₀ O) ∧ ∀ x₀ O (h : 𝒮 F p x₀ O) (h' : 𝒮 F p' x₀ O), e F p x₀ O h = e F p' x₀ O h') {z : Ω → ℂ}
    (hz : ∀ ω, ∃ O, ∃ hS : 𝒮 (F ω) (p ω) (RepArgs.ofBackground hG a (U ω) (h ω)) O, IsOpen O ∧ (RepArgs.ofBackground hG a (U ω) (h ω)).coords hG ∈ O ∧
      e (F ω) (p ω) _ O hS ((RepArgs.ofBackground hG a (U ω) (h ω)).coords hG) = z ω) :
    HasPart G W Rb A 𝒜 F p (fun ω => (PairOn.ofCurrent a hG Y (U ω), 1, h ω)) free z b := by
  refine ⟨_, _, hP.1, h𝒜, fun ω => ?_, fun hf F p p' => sysPart_congr (hfree hf F p p').1 (hfree hf F p p').2⟩
  obtain ⟨O, hS, hO, hc, hv⟩ := hz ω
  exact (hP.2.at_background (hU ω) hle (hh ω) hS hO hc).2.trans hv

end CoreLean.WilsonLoop

end
