module

public import CoreLean.WilsonLoop.Core.NewBoundaryTerm
public import CoreLean.WilsonLoop.Core.StepMissingRegion

@[expose] public section

/-!
# The new boundary terms vanish away from their domains

Core, the proof of `thm:step-density`: the terms `𝐁^{(n+1)}(X)` of `eq:new-boundary-term` vanish unless `X` meets `Ω_{n+1}` and `Z_{n+1}^∼`.

* `newBoundaryTerm_eq_zero`: for numbers `P(X)` which vanish at the polymers outside `Ω_{n+1}` and are the sum of the new regular terms and the new `𝐑`-term at the
  polymers in `Λ_{n+1}^{∼-1}`.
* `IsExponentPart.normalise`: the potentials of a part of the exponent which vanishes at the field `0` may be chosen to vanish there.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid WalkFamilies

variable {N : ℕ}

open Classical in
/-- **The new boundary terms vanish away from their domains** (Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`"). -/
theorem newBoundaryTerm_eq_zero {C : CubeSystem} {n : ℕ} {hk : n < C.k} {ℓ : Label C n} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))
    {Λ : Finset (C.r (n + 1) hk).Idx} (hnew : σ.newΛ = Λ) {Pt : Finset (C.pi (n + 1) hk).Idx → ℂ} {E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk)}
    {Rn : RTermFamily N (C.pi (n + 1) hk)} {a : ℂ} {G : GaugeGroup N} {hG : G.LieInput} {U : Config N C.size}
    (hout : ∀ X, IsConn X → Disjoint ((C.pi (n + 1) hk).unionSites X) ((C.r (n + 1) hk).unionSites (σ.region : Finset _)) → Pt X = 0)
    (hin : ∀ X, IsConn X → (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ) →
      Pt X = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X), E X (PairOn.ofCurrent a hG _ U) z + Rn X (PairOn.ofCurrent a hG _ U))
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ domains (C.pi (n + 1) hk).num) (hXb : X ∉ (ℓ.step σ hLR).boundaryDomains (Fin.last n)) :
    newBoundaryTerm Pt E Rn a hG ((ℓ.step σ hLR).Λ (n + 1)) ((ℓ.step σ hLR).innerΛ (n + 1) hk) U X = 0 := by
  have hc : IsConn X := mem_domains.1 hX
  have hΛ : (ℓ.step σ hLR).Λ (n + 1) = (C.r (n + 1) hk).unionSites Λ := (ℓ.step_Λ_succ σ hLR).trans (congrArg _ hnew)
  have hΛi : (ℓ.step σ hLR).innerΛ (n + 1) hk = (C.r (n + 1) hk).unionSites (shrink 1 Λ) := by
    unfold Label.innerΛ CubeGrid.shrinkSites
    rw [hΛ, inner_unionSites]
  have hsub : (C.r (n + 1) hk).unionSites (shrink 1 Λ) ⊆ (C.r (n + 1) hk).unionSites Λ := unionSites_mono (shrink_subset 1 Λ)
  unfold newBoundaryTerm
  by_cases h1 : Disjoint ((C.pi (n + 1) hk).unionSites X) ((ℓ.step σ hLR).Ω (n + 1))
  · -- the polymer does not meet the new region
    have h2 : ¬ (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).Λ (n + 1) := fun h => by
      obtain ⟨x, hx⟩ := unionSites_nonempty.2 hc.nonempty
      exact Finset.disjoint_left.1 h1 hx ((ℓ.step σ hLR).Λ_subset_Ω _ (h hx))
    have h3 : ¬ (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk := fun h => h2 (h.trans (by rw [hΛ, hΛi]; exact hsub))
    rw [hout X hc ((ℓ.step_Ω_succ σ hLR) ▸ h1), ite_eq_right h2, ite_eq_right h3, sub_zero, sub_zero]
  · -- the polymer lies in the inner region
    have h2 : (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).innerΛ (n + 1) hk := by
      by_contra h3
      exact hXb (mem_filter.2 ⟨hX, h1, fun h => h3 (Label.subset_innerΛ_of_disjoint _ h)⟩)
    have h3 : (C.pi (n + 1) hk).unionSites X ⊆ (ℓ.step σ hLR).Λ (n + 1) := h2.trans (by rw [hΛ, hΛi]; exact hsub)
    rw [ite_eq_left h2, ite_eq_left h3, inter_eq_left.2 h2, hin X hc (hΛi ▸ h2)]
    ring

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedUnit RetainedGauge RetainedSmallField ActStep in
/-- **Potentials which vanish at the field `0`**: they exist for a part of the exponent which vanishes there. -/
theorem IsExponentPart.normalise {S : SeqDom} {n : ℕ} {𝒜 : Set (Form1 N (nn (hS S) S.mT S.k n))} {κ ε : ℝ} {E : Form1 N (nn (hS S) S.mT S.k n) → ℂ}
    {V : Finset (scaleGrid S n).Idx → Form1 N (nn (hS S) S.mT S.k n) → ℂ} (h : IsExponentPart 𝒜 κ ε E V) (h0 : (0 : Form1 N (nn (hS S) S.mT S.k n)) ∈ 𝒜)
    (hE : E 0 = 0) : IsExponentPart 𝒜 κ (2 * ε) E fun Y A => V Y A - V Y 0 where
  sum A hA := by rw [sum_sub_distrib, h.sum A hA, h.sum 0 h0, hE, sub_zero]
  bound Y hY A hA := (norm_sub_le _ _).trans ((add_le_add (h.bound Y hY A hA) (h.bound Y hY 0 h0)).trans_eq (by ring))
  cont Y hY := (h.cont Y hY).sub continuousOn_const
  congr Y hY A₁ hA₁ A₂ hA₂ he := by rw [h.congr Y hY A₁ hA₁ A₂ hA₂ he]

end WilsonLoop

end CoreLean

end
