module

public import CoreLean.GridX0
public import CoreLean.GridLG

@[expose] public section

/-! # The integrals over `x`: integrability from continuity

The families of `lem:square-root-walks` and `lem:logarithm-walks` are integrals over `x` of terms which the lemmata
assume, or prove, continuous in `x` on the closed interval (`hc₁` of `square_root_walks_perS` and of the logarithm
statement; the continuity of the family of `(1_S + sΓ)^{-1}` in `large_family`). A function continuous on `[0, a]`
is bounded there, so that it is integrable on `(0, a]`, and so is its product with the weight `π^{-1}x^{-1/2}`
(`integrable_weighted`, `integrable_of_continuousOn`); the integrability hypotheses of the transports are thereby
discharged (`famTransport_sqrtc`, `famTransport_logc`).
* `integrable_of_continuousOn`, `integrable_weighted`, `WGrid.famTransport_sqrtc`, `WGrid.famTransport_logc`. -/

open scoped Matrix.Norms.L2Operator
open MeasureTheory Set

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

section Integrals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A function continuous on `[0, a]` is integrable on `(0, a]`.** -/
lemma integrable_of_continuousOn {a : ℝ} {g : ℝ → E} (hc : ContinuousOn g (Icc 0 a)) :
    Integrable g (volume.restrict (Ioc 0 a)) :=
  (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self

/-- **The product of the weight `π^{-1}x^{-1/2}` with a function continuous on `[0, a]` is integrable on `(0, a]`**:
the function is bounded on the compact interval and the weight is integrable. -/
lemma integrable_weighted {a : ℝ} (ha : 0 ≤ a) {g : ℝ → E} (hc : ContinuousOn g (Icc 0 a)) :
    Integrable (fun x => ((sqWeight x : ℝ) : ℂ) • g x) (volume.restrict (Ioc 0 a)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hw := integrableOn_sqWeight ha
  refine Integrable.mono' (g := fun x => sqWeight x * C) (hw.mul_const C) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    exact ((Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_sqWeight.mono fun x (hx : x ∈ Ioc (0 : ℝ) a) => hx.1))).smul (hc.mono Ioc_subset_Icc_self)
  · filter_upwards [ae_restrict_mem (s := Ioc (0 : ℝ) a) measurableSet_Ioc] with x hx
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sqWeight_nonneg hx.1.le)]
    exact mul_le_mul_of_nonneg_left (hC x (Ioc_subset_Icc_self hx)) (sqWeight_nonneg hx.1.le)

end Integrals

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid) {RW : ℕ} {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`lem:walk-locality` for `lem:square-root-walks`**: the integrals of the families of `(x + Γ_S)^{-1}` (continuous
in `x` on `[0, γ_r]`) and of `(1_S + sΓ)^{-1}` (continuous in `s` on `[0, 1/γ_r]`), restricted to `S`, carried when
the integrands and the families of `Γ_S(𝐔, 0)` and `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` are, on the bonds of `S` with the first
end in `X` corresponding, `γ_r > 0`. -/
theorem famTransport_sqrtc {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset) {γr : ℝ}
    (hγ : 0 < γr) {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW} {ω₁ : J₁ → RWalk G.hD RW} {ω₁' : J₁' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂)
    (h₁ : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hc₁' : ∀ j Φ, ContinuousOn (fun x => K₁' x j Φ) (Icc 0 γr))
    (hc₂ : ∀ j Φ, ContinuousOn (fun s => lfK G.hD Sset ω Γf ν Γ'f s j Φ) (Icc 0 (1 / γr)))
    (hc₂' : ∀ j Φ, ContinuousOn (fun s => lfK G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ s j Φ) (Icc 0 (1 / γr))) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₁ (lfW G.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁ x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.hD Sset ω Γf ν Γ'f x j Φ) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lfW G.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim
        (fun j Φ => ∫ x in Ioc 0 γr, ((sqWeight x : ℝ) : ℂ) • K₁' x j Φ)
        (fun j Φ => ∫ x in Ioc 0 (1 / γr), ((sqWeight x : ℝ) : ℂ) • lfK G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ x j Φ) l Φ).comp
          (restrBonds Sset'))) :=
  G.famTransport_sqrt hSs γr hΓ hΓ' h₁ (fun j Φ => integrable_weighted hγ.le (hc₁ j Φ))
    (fun j Φ => integrable_weighted hγ.le (hc₁' j Φ)) (fun j Φ => integrable_weighted (by positivity) (hc₂ j Φ))
    (fun j Φ => integrable_weighted (by positivity) (hc₂' j Φ))

/-- **`lem:walk-locality` for `lem:logarithm-walks`**: the integral over `x` of the family of `(x + Γ_S)^{-1}`
(continuous on `[0, γ_r]`) and the terms of `log Γ_S` at `1/γ_r`, restricted to `S`, carried when the integrand and
the families of `Γ_S(𝐔, 0)` and `Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)` are, on the bonds of `S` with the first end in `X`
corresponding, `γ_r > 0`. -/
theorem famTransport_logc {Sset : Set (LBond G.T)} {Sset' : Set (LBond G.T')}
    (hSs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sset' ↔ c ∈ Sset) {γr : ℝ}
    (hγ : 0 < γr) {I I' J J' J₁ J₁' : Type} {ω : I → RWalk G.hD RW} {ω₂ : I' → RWalk G.hD' RW}
    {ν : J → RWalk G.hD RW} {ν₂ : J' → RWalk G.hD' RW} {ω₁ : J₁ → RWalk G.hD RW} {ω₁' : J₁' → RWalk G.hD' RW}
    {Γf : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γf₂ : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f : J → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {Γ'f₂ : J' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    {K₁ : ℝ → J₁ → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K₁' : ℝ → J₁' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hΓ : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω Γf ω₂ Γf₂)
    (hΓ' : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ν Γ'f ν₂ Γ'f₂)
    (h₁ : FamTransportP G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω₁ K₁ ω₁' K₁')
    (hc₁ : ∀ j Φ, ContinuousOn (fun x => K₁ x j Φ) (Icc 0 γr))
    (hc₁' : ∀ j Φ, ContinuousOn (fun x => K₁' x j Φ) (Icc 0 γr)) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ω₁ (lgL G.hD ω ν))
      (fun l Φ => (restrBonds Sset).comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁ x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.hD ω ν l : ℝ) : ℂ) • lgT0 G.hD Sset ω Γf ν Γ'f (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset)))
      (Sum.elim ω₁' (lgL G.hD' ω₂ ν₂))
      (fun l Φ => (restrBonds Sset').comp ((Sum.elim (fun j Φ => -∫ x in Ioc 0 γr, K₁' x j Φ)
        (fun l Φ => -((((1 : ℝ) / lgE G.hD' ω₂ ν₂ l : ℝ) : ℂ) • lgT0 G.hD' Sset' ω₂ Γf₂ ν₂ Γ'f₂ (1 / γr) l Φ)) l Φ).comp
          (restrBonds Sset'))) :=
  G.famTransport_log hSs hγ hΓ hΓ' h₁ (fun j Φ => integrable_of_continuousOn (hc₁ j Φ))
    (fun j Φ => integrable_of_continuousOn (hc₁' j Φ))

end WGrid

end GridMaps
end CoreLean
