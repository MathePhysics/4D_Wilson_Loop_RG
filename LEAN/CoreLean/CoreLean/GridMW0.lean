module

public import CoreLean.LB1
public import CoreLean.MW4c2a
public import CoreLean.GridFam
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # Three operations on transported families

A family transported for the walks of the radii up to `R` is transported for the same walks read with the radii up to
`R' ≥ R` (`FamTransport.lift`); a family transported for a family of local domains is transported for a smaller one
(`FamTransport.mono_dom`); and the reset `(𝐔, 0, 0, 0)` of a quadruple of `𝔔_X` lies in `𝔔_X` (`QXT_reset`), so the
families evaluated at the reset quadruple are transported on `𝔔_X` (with `famTransport_reset`).
* `FamTransport.lift`, `FamTransport.mono_dom`, `QY_reset`, `QXT_reset`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge

variable {N : ℕ}

section Ops

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))} {ΩD : Set (Tor (ellT T.L T.mT))}
  {ΩD' : Set (Tor (ellT T'.L T'.mT))} {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂']
  [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}

/-- **A transported family read with larger radii is transported.** -/
theorem FamTransport.lift {R R' : ℕ} (hRR : R ≤ R') {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    {I I' : Type*} {ω : I → RWalk hD R} {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' R}
    {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) (fun ι => (ω ι).lift hRR) K
      (fun ι => (ω' ι).lift hRR) K' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f => (he ι).2 Φ Φ' (Admissible.down hRR hΦ) hE f⟩⟩

/-- **A family transported for local domains is transported for smaller ones.** -/
theorem FamTransport.mono_dom {RW : ℕ} {𝔔 𝔔₀ : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r, 𝔔₀ q r ⊆ 𝔔 q r) {I I' : Type*} {ω : I → RWalk hD RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 (fun w => w.X) (fun w => w.X) ω K ω' K') :
    FamTransport τ hk T₁ T₂ 𝔔₀ (fun w => w.X) (fun w => w.X) ω K ω' K' := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun ι => ⟨(he ι).1, fun Φ Φ' hΦ hE f =>
    (he ι).2 Φ Φ' (fun q r hq hr hX => h𝔔 q r (hΦ q r hq hr hX)) hE f⟩⟩

end Ops

section Reset

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {G : GaugeGroup N}

/-- `𝔔_Y` reads the configuration only, so it contains the resets of its quadruples. -/
lemma QY_reset (ccube cE : ℝ) (RX : ℕ) (q : Cube S hM hR) (r : ℕ) (Φ : Quad S N)
    (hΦ : Φ ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r) :
    Φ.reset ∈ QY (hM := hM) (hR := hR) (N := N) G ccube cE RX q r := by
  unfold QY QSmall at hΦ ⊢
  split_ifs at hΦ ⊢ <;> exact hΦ

/-- **The reset of a quadruple of `𝔔_X` lies in `𝔔_X`.** -/
lemma QXT_reset [NeZero N] (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) (hγ : 0 < γ) (q : Cube S hM hR) (r : ℕ)
    (Φ : Quad S N) (hΦ : Φ ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r) :
    Φ.reset ∈ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r :=
  ⟨QY_reset ccube cE RX q r Φ hΦ.1, QvT_reset ccube γ β hγ q r Φ hΦ.2⟩

end Reset

end GridMaps
end CoreLean
