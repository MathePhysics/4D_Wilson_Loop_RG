module

public import CoreLean.WilsonLoop.Core.ComplexComparison
public import CoreLean.WilsonLoop.Core.MinimiserSecondCentre

/-!
# The minimiser does not depend on the continuation of its centre

The minimiser at complex data is built on a field `U₀` of the fine lattice, which continues the
minimal configuration of the regular data off the support (Core, `lem:support-continuation`).  At data
with values in `G` it is the minimal configuration in the axial gauge, on the bonds of the support,
for each continuation.  So by the identity theorem it does not depend on the continuation at complex
data either (Core, the remark after `def:chain-pair`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_eq_of_restrict`.

## References

* Core `def:chain-pair`(ii), `lem:support-continuation`, `lem:complex-minimisers`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open SequenceIndex RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
  {W : Finset (Site S.size)} {a₀v a₁v B₃ ρ ρ' B₆ B₆' : ℝ} {V₀ : Data G S} {U₀ U₁ : GField G S.size}

/-- **The minimiser at small complex rows does not depend on the continuation of its centre** (Core,
the remark after `def:chain-pair`): for two fields `U₀`, `U₁` which continue the minimal configuration
of the regular data `V₀` off the support, the minimisers at the data `e^{iB}V₀` are equal on the bonds
of the support, for the complex rows `B` of a polydisc on which both are defined. -/
theorem complexAxialMinimiser_eq_of_restrict {r : ℝ} {hr : G.IsLogRadius r}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    (hU₁ : SupportField.restrict W U₁ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    {s : ℝ} (hs : s ≤ 1 / 4)
    (hreg : ∀ B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ, (∀ c, B c ∈ G.lie) → ‖B‖ ≤ s →
      ∀ V : Data G S, V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B →
        IsRegularData hr D W V a₁v)
    (hdef₀ : ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) s, D.IsComplexAxialMinimiserDefined hG W a₀v
      V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) B))
    (hdef₁ : ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) s, D.IsComplexAxialMinimiserDefined hG W a₀v
      V₀ U₁ ρ' B₆' (retainedBackgroundMovedData (V₀.toLayer D) B))
    {B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) s) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (retainedBackgroundMovedData (V₀.toLayer D) B) b.1 b.2 =
      D.complexAxialMinimiser hG W V₀ U₁ ρ' B₆'
        (retainedBackgroundMovedData (V₀.toLayer D) B) b.1 b.2 := by
  have hmoved (B : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (c : LBond D.toSeqDom) :
      AnalyticAt ℂ (fun B ↦ (retainedBackgroundMovedData (V₀.toLayer D) B c :
        Matrix (Fin N) (Fin N) ℂ)) B :=
    retained_background_moved_data_analyticAt (V₀.toLayer D) B c
  refine Units.ext (complexAxialMinimiser_eqOn_rowPolydiscC (r := r) (hr := hr) (B₃ := B₃) H hW hV₀
    hU₀ (V := retainedBackgroundMovedData (V₀.toLayer D)) hdef₀ (fun B _ ↦ hmoved B) hb
    (F := fun B ↦ (D.complexAxialMinimiser hG W V₀ U₁ ρ' B₆'
      (retainedBackgroundMovedData (V₀.toLayer D) B) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ))
    (fun B hB ↦ (hdef₁ B hB).analyticAt hW.Ω_one_subset (hmoved B) hb) (fun B hB ↦ ?_) hB)
  -- the real rows
  obtain ⟨V, hV⟩ : ∃ V : Data G S, V.toLayer D = retainedBackgroundMovedData (V₀.toLayer D) B :=
    Data.exists_toLayer_eq (retainedBackgroundMovedData_mem_carrier (V₀.toLayer_mem D) hB.1)
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hVr := hreg B hB.1 hB.2 V hV
  have hdef := hdef₁ B (rowPolydisc_subset_rowPolydiscC hB)
  have hrow : D.dataRows V V₀ = B := by
    rw [← layerRows_toLayer, hV, layerRows_retainedBackgroundMovedData
      ((hB.2.trans hs).trans_lt hlog)]
  have hρ : ‖B‖ ≤ ρ' := by
    have h := hdef.layerRows_mem.2
    rwa [layerRows_retainedBackgroundMovedData ((hB.2.trans hs).trans_lt hlog)] at h
  refine ⟨V, hV.symm, hVr, ?_⟩
  rw [← complexAxialMinimiser_toLayer H hW hdef.isSupportBackgroundBase hV₀ hU₁ hVr
    (by rw [hrow]; exact ⟨hB.1, hρ⟩) (by rw [hV]; exact hdef.norm_mul_inv_sub_one_lt) hb, hV]

end CoreLean.WilsonLoop.DomainSeq
