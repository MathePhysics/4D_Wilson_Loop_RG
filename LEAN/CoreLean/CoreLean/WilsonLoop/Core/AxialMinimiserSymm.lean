module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.MeanTransportSymm

@[expose] public section

/-!
# The minimiser in the axial gauge of the image of a problem

Core (`BALABAN_CORE.tex`), `lem:problem-covariance` with `lem:axial-representative`: for a problem and its image under a symmetry `h` of `T^{(p)}`
(`DomainSeq.IsImageProblem`), the image `ĥU` of the minimal field in the axial gauge of the mean transports is minimal for the second problem and in the axial
gauge there, and is therefore its minimiser (`DomainSeq.IsImageProblem.axialMinimiser_eq`).
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq.IsImageProblem

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ} {hp : p ≤ S.k}
  {h : LatticeSymm (S.cellNum p)} {D D' : DomainSeq S e he R} {W W' : Finset (Site S.size)} {V V' : Data G S} (H : IsImageProblem hp h D W V D' W' V')
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}
include H

/-- **The minimiser in the axial gauge of the image is the image of the minimiser.** -/
theorem axialMinimiser_eq (hD : D.MinimiserHyp hr W hG a₀v a₁v B₃) (hD' : D'.MinimiserHyp hr W' hG a₀v a₁v B₃) :
    axialMinimiser hr D' W' hG (TransportRule.mean S hr hG) a₀v a₁v V' =
      (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V).pull (S.fineSymm hp h) W' := by
  by_cases hV : IsRegularData hr D W V a₁v
  · obtain ⟨h1, h2⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := TransportRule.mean S hr hG) hD.two_mul_L_le hD.containsLayerBlocks hD.containsΩOneBonds
      hD.minimalOrbit hD.a₁v_nonneg hV
    refine (hD'.eq_axialMinimiser _ (H.isRegularData hr hV) (H.isMinimal_pull hr h1) ?_).symm
    have hW : ∀ i, 1 ≤ i → D.Ω i ⊆ W := fun i hi x hx => (mem_bondsIn.1 (hD.containsΩOneBonds (0, x) (Or.inl (D.Ω_anti hi hx)))).1
    have h3 := H.isAxialGauge hr hG hD.a₀v_nonneg hD.a₀v_le (fun i hi hik => HasSmallPlaquettes.of_mem_regularFields hG hD.a₀v_nonneg h1.1.1 V.background hik (hW i hi)) h2
    unfold IsAxialGaugeOn
    rw [H.background hr, pull_extend _ H.sites]
    exact h3
  · rw [axialMinimiser_of_not_isRegularData hV, axialMinimiser_of_not_isRegularData (mt (H.isRegularData_iff hr).1 hV)]
    funext b
    refine Eq.symm ?_
    change (S.fineSymm hp h).pullback (SupportField.extend 1 (1 : SupportField G W)) _ _ = 1
    rw [extend_one_one, LatticeSymm.pullback_apply_eq]
    change (if _ then (1 : G.carrier) else 1⁻¹) = 1
    rw [inv_one, ite_self]

/-- **The continued minimiser of the image** is the image of the continued minimiser. -/
theorem axialMinimiser_extend (hD : D.MinimiserHyp hr W hG a₀v a₁v B₃) (hD' : D'.MinimiserHyp hr W' hG a₀v a₁v B₃) :
    (axialMinimiser hr D' W' hG (TransportRule.mean S hr hG) a₀v a₁v V').extend V'.background =
      (S.fineSymm hp h).pullback ((axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V).extend V.background) := by
  rw [H.axialMinimiser_eq hD hD', H.background hr, pull_extend _ H.sites]

/-- The minimiser of the image, continued by `1`. -/
theorem axialMinimiser_extend_one (hD : D.MinimiserHyp hr W hG a₀v a₁v B₃) (hD' : D'.MinimiserHyp hr W' hG a₀v a₁v B₃) :
    (axialMinimiser hr D' W' hG (TransportRule.mean S hr hG) a₀v a₁v V').extend 1 =
      (S.fineSymm hp h).pullback ((axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V).extend 1) := by
  rw [H.axialMinimiser_eq hD hD', pull_extend_one _ H.sites]

end CoreLean.WilsonLoop.DomainSeq.IsImageProblem
