module

public import CoreLean.SRWeight
public import CoreLean.LGCon
public import CoreLean.SecondEntry16

@[expose] public section

/-! # `lem:second-entry`, SE21: `lem:square-root-walks` and `lem:logarithm-walks`

The operation (5) of the proof of the lemma: the integrals of the terms of families with parameters (`SEProper.integral`:
the integrands are equal at the two quadruples for every value of the parameter). The family of `(1_S + sΓ)^{-1}`
(`lfK`: `1_□`, the series of `-sΓ_ι`, and their products with the chains of `-sΓ'_κ𝒦⁰(s)_j`) is proper for every `s`
when `(Γ_ι)` and `(Γ'_κ)` are (`seProper_lfK`), and so are the families of `lem:square-root-walks` (`seProper_sqrtFam`)
and `lem:logarithm-walks` (`seProper_logFam`), formed from it and from a proper family with parameters by integrals,
multiples, unions, and the restriction to `S`.
-/

open Set MeasureTheory
open scoped Matrix.Norms.L2Operator Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge GridMaps

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
  {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {Ok : Quad S N → Prop}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "E" => (LBond S → Mat)

omit [NeZero N] in
/-- **The integrals of the terms of a family with parameters which is proper for every value.** -/
theorem SEProper.integral {μ : Measure ℝ} {I : Type} {ω : I → RWalk hD RW} {K : ℝ → I → Quad S N → E →L[ℂ] E}
    (c : ℝ → ℂ) (h : ∀ x, SEProper 𝔔 Ok ω (K x)) :
    SEProper 𝔔 Ok ω (fun ι Φ => ∫ x, c x • K x ι Φ ∂μ) := by
  intro ι Φ Φ' hO hO' hΦ hΦ' hU hJ
  have e : (fun x => c x • K x ι Φ') = (fun x => c x • K x ι Φ) := funext fun x => by
    rw [h x ι Φ Φ' hO hO' hΦ hΦ' hU hJ]
  dsimp only
  rw [e]

/-- **The family of `(1_S + sΓ⁰)^{-1}`** is proper when `(Γ_ι)` is. -/
theorem seProper_lfFN (Sset : Set (LBond S)) {I : Type} {ω : I → RWalk hD RW} {Γf : I → Quad S N → E →L[ℂ] E}
    (hΓ : SEProper 𝔔 Ok ω Γf) (s : ℝ) : SEProper 𝔔 Ok (lfN hD ω) (lfFN hD Sset ω Γf s) :=
  (SEProper.of_U _ _ fun _ _ _ _ => rfl).sumElim (SEProper.serK (SEProper.smul hΓ _))

/-- **The family of `(1_S + s(Γ⁰ + Γ^J))^{-1}`** is proper when `(Γ_ι)` and `(Γ'_κ)` are. -/
theorem seProper_lfK (Sset : Set (LBond S)) {I I' : Type} {ω : I → RWalk hD RW} {Γf : I → Quad S N → E →L[ℂ] E}
    {ω' : I' → RWalk hD RW} {Γ'f : I' → Quad S N → E →L[ℂ] E} (hΓ : SEProper 𝔔 Ok ω Γf)
    (hΓ' : SEProper 𝔔 Ok ω' Γ'f) (s : ℝ) : SEProper 𝔔 Ok (lfW hD ω ω') (lfK hD Sset ω Γf ω' Γ'f s) :=
  (seProper_lfFN Sset hΓ s).sumElim (SEProper.prodK (seProper_lfFN Sset hΓ s)
    (SEProper.serK (SEProper.prodK (SEProper.neg (SEProper.smul hΓ' _)) (seProper_lfFN Sset hΓ s))))

/-- **The family of `lem:square-root-walks`** is proper. -/
theorem seProper_sqrtFam (Sset : Set (LBond S)) (γr : ℝ) {I I' J₁ : Type} {ω : I → RWalk hD RW}
    {Γf : I → Quad S N → E →L[ℂ] E} {ν : I' → RWalk hD RW} {Γ'f : I' → Quad S N → E →L[ℂ] E}
    {ω₁ : J₁ → RWalk hD RW} {K₁ : ℝ → J₁ → Quad S N → E →L[ℂ] E} (hΓ : SEProper 𝔔 Ok ω Γf)
    (hΓ' : SEProper 𝔔 Ok ν Γ'f) (h₁ : ∀ x, SEProper 𝔔 Ok ω₁ (K₁ x)) :
    SEProper 𝔔 Ok (Sum.elim ω₁ (lfW hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK hD Sset ω Γf ν Γ'f x j Φ) l Φ).comp
          (restrBonds Sset))) :=
  SEProper.comp_left (SEProper.comp_right ((SEProper.integral _ h₁).sumElim
    (SEProper.integral _ fun x => seProper_lfK Sset hΓ hΓ' x)) _) _

/-- **The terms of the family of `lem:logarithm-walks` at `t`** are proper. -/
theorem seProper_lgT0 (Sset : Set (LBond S)) {I I' : Type} {ω : I → RWalk hD RW} {Γf : I → Quad S N → E →L[ℂ] E}
    {ν : I' → RWalk hD RW} {Γ'f : I' → Quad S N → E →L[ℂ] E} (hΓ : SEProper 𝔔 Ok ω Γf)
    (hΓ' : SEProper 𝔔 Ok ν Γ'f) (t : ℝ) : SEProper 𝔔 Ok (lgL hD ω ν) (lgT0 hD Sset ω Γf ν Γ'f t) :=
  (SEProper.serK (SEProper.smul hΓ _)).sumElim (SEProper.prodK (seProper_lfFN Sset hΓ t)
    (SEProper.serK (SEProper.prodK (SEProper.smul hΓ' _) (seProper_lfFN Sset hΓ t))))

/-- **The family of `lem:logarithm-walks`** is proper. -/
theorem seProper_logFam (Sset : Set (LBond S)) (γr : ℝ) {I I' J₁ : Type} {ω : I → RWalk hD RW}
    {Γf : I → Quad S N → E →L[ℂ] E} {ν : I' → RWalk hD RW} {Γ'f : I' → Quad S N → E →L[ℂ] E}
    {ω₁ : J₁ → RWalk hD RW} {K₁ : ℝ → J₁ → Quad S N → E →L[ℂ] E} (hΓ : SEProper 𝔔 Ok ω Γf)
    (hΓ' : SEProper 𝔔 Ok ν Γ'f) (h₁ : ∀ x, SEProper 𝔔 Ok ω₁ (K₁ x)) :
    SEProper 𝔔 Ok (Sum.elim ω₁ (lgL hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE hD ω ν l : ℝ) : ℂ) • lgT0 hD Sset ω Γf ν Γ'f (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset))) := by
  have hI : SEProper 𝔔 Ok ω₁ (fun j Φ => ∫ x in Ioc 0 γr, K₁ x j Φ) := fun j Φ Φ' hO hO' hΦ hΦ' hU hJ => by
    have e : (fun x => K₁ x j Φ') = (fun x => K₁ x j Φ) := funext fun x => h₁ x j Φ Φ' hO hO' hΦ hΦ' hU hJ
    dsimp only
    rw [e]
  exact SEProper.comp_left (SEProper.comp_right ((SEProper.neg hI).sumElim
    (SEProper.neg (SEProper.smul (seProper_lgT0 Sset hΓ hΓ' (1 / γr)) _))) _) _

end WalkFamilies
end CoreLean
