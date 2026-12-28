module

public import CoreLean.WilsonLoop.Core.OuterFieldLink
public import CoreLean.WilsonLoop.Core.InnerVanishing

@[expose] public section

/-!
# The terms of the inner integral at the background

Core, the proof of `thm:step-density`: the function `𝖤^ã(X; q, σ)` of a boundary term is formed with the polymer `X` and with potentials which are functions of the
arguments; the exponent of the step is formed with all the polymers at once. At arguments with the same quadruple, the same outer field near `X`, and the same
potentials of the domains in `X`, the two values agree (`prop:inner-pairs`(iii)).

* `innerSysE_eq_innerE`.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies
  WalkFamilies.ActStep

variable {N j : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD}

/-- **The value of a term of the inner integral in a system of a part is that of every other system** with the same quadruple, the same outer field near `X`, and the
same potentials of the domains in `X`. -/
theorem innerSysE_eq_innerE {P : Type*} {Sb : Set (Bd S n)} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j} {X : Finset (scaleGrid S (n + 1)).Idx}
    {r CA t T₂ η κ E₀ ε εV' : ℝ} {Λ : Finset (scaleGrid S (n + 1)).Idx}
    {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)}
    (hle : G.carrier ≤ G.complexified) (hRX : 32 * S.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (ht : 0 < t)
    -- the system of the part
    {f : ScaleForms N (SequenceAverages.N0 (TT))} {p : P} {x₀ : RepArgs N (SequenceAverages.N0 (TT)) j} {O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j)}
    (h : InnerSys A Sb g ϑ Sc Tc Bo i X r CA t T₂ η κ E₀ ε εV' Λ V₀ 𝒟 ht f p x₀ O) (hb : x₀.IsBase G) {z : RepCoords hG (SequenceAverages.N0 (TT)) j} (hz : z ∈ O)
    -- the other system
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {X₂ : Finset (scaleGrid S (n + 1)).Idx} {T₂' η' : ℝ}
    {U₂ : Config N (SequenceAverages.N0 (TT))} {w₂ : Pr → QuadCoord hG (S := TT)} {f₂ : Pr → LBond (TT) → Mat}
    (h₂ : A.IsInnerSystem Sb r X₂ 𝓛 CA t T₂' η' U₂ w₂ f₂) (hX : X ⊆ X₂) {V₂ : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ}
    (hP₂ : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₂ U₂ w₂ f₂ V₂)) {l : Pr} (hl : l ∈ 𝓛)
    -- the same data
    (hq : CoreLean.WalkFamilies.pt hG U₂ (w₂ l) = (x₀.ofCoords z).quad)
    (hf : ∀ c, WalkFamilies.cm (S := TT) c ∈ A.nearX Sb r X → f₂ l c = A.lif ((x₀.ofCoords z).outerFd hG hmw hC g ϑ Sc Tc Bo i f) c)
    (hV : ∀ Y, CoreLean.WalkFamilies.Meets Λ Y → coarseSet S hj Y ⊆ X → ∀ B ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t), V₂ Y l B = V₀ f p (x₀.ofCoords z) Y B) :
    innerSysE ht f p x₀ O h z = A.innerE Sb r X₂ U₂ w₂ f₂ ht hP₂ l X := by
  have hl' := RepArgs.lieForms_ofCoords (x₀ := x₀) z
  have e : CoreLean.WalkFamilies.pt hG x₀.U ((x₀.ofCoords z).quadCoord hG) = (x₀.ofCoords z).quad := RepArgs.pt_quadCoord hG hle (hb.ofCoords z) hl'
  have hO : VOk G (x₀.ofCoords z).quad := RepArgs.vOk_quad hG hle (hb.ofCoords z) hl'
  have e1 : (CoreLean.WalkFamilies.pt hG x₀.U ((x₀.ofCoords z).quadCoord hG)).gauge (fun _ => 1) = (x₀.ofCoords z).quad := (CoreLean.WalkFamilies.Quad.gauge_one _).trans e
  have hAd : ∀ B : Fd N S n, RelativeAverage.AdF ((fun _ => 1) ∘ SFCov.ups (hS S) S.mT S.k n) B = B := fun B => funext fun μ => funext fun y => Ad_one (B μ y)
  refine (innerE_pair hRX hγr hSb hle hCA h₂ h.inner hX subset_rfl ht hP₂ h.pot (u := fun _ => 1) (fun _ => G.carrier.one_mem) hl hz (hq ▸ hO) (e1 ▸ hO) ?_ ?_ ?_ ?_).symm
  · intro μ x _ _
    rw [e1, hq]
  · intro μ x _
    rw [e1, hq]
  · intro c hc
    rw [hf c hc.1, Ad_one]
  · intro Y hY hYX B hB
    exact (congrArg (V₂ Y l) (hAd B)).trans (hV Y hY hYX B hB)

end CoreLean.WilsonLoop

end
