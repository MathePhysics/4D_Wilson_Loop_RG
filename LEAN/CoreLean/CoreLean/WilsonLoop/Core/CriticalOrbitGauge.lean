module

public import CoreLean.WilsonLoop.Core.DeterminingSetBridge
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# Identifying a critical configuration up to gauge

## Main statements

* `MinimalOrbit.exists_gauge_of_criticalField` compares the solution in a real
  gauge with any selected minimiser for the same regular data.

## References

* Core `thm:minimiser`(ii), `thm:background-field`(iii), `eq:moved-minimiser`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open Lattices SequenceIndex RetainedGauge RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R}
  {a₀ a₁ B : ℝ} {V : Data G S} {U X : GField G S.size}

/-- A critical field at these data, up to a real gauge, is gauge equivalent
to the minimal configuration (Core `thm:minimiser`(ii)). The first gauge need
not fix the determining set. -/
theorem MinimalOrbit.exists_gauge_of_criticalField (H : MinimalOrbit hr D Finset.univ hG a₀ a₁ B)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (h₀ : 0 ≤ a₀) (hc : a₀ ≤ regAvgSmallConst G r S.L)
    (h₁ : 0 ≤ a₁) (hV : IsRegularData hr D Finset.univ V a₁)
    (hU : IsMinimal hr D Finset.univ hG a₀ V (restrict Finset.univ U))
    {u : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier)
    (hx : let Y := (X.toConfig.cast D.size_eq_N0).gauge u
          CriticalField D.toSeqDom hG Y ∧ Y ∈ DataFibre D.toSeqDom G (V.toLayer D) ∧
            RegularField D.toSeqDom hG Y a₀) :
    ∃ v : GaugeTransform G.carrier S.size, X = v • U := by
  let w := D.gaugeOfFine u hu
  have hcrit : IsCritical hr D Finset.univ hG a₀ V (restrict Finset.univ (w • X)) := by
    apply (isCritical_restrict_univ_iff hr hRM hG h₀ hc _).2
    simp only [GField.toConfig_smul_eq_gauge, Config.cast_gauge, w, DomainSeq.coe_gaugeOfFine_cast]
    exact ⟨hx.2.1, hx.2.2, hx.1⟩
  obtain ⟨v, -, hv⟩ := DomainSeq.restrict_univ_mem_orbit_detGauges_iff.1
    ((H.isCritical_iff_mem_orbit h₁ le_rfl hV hU _).1 hcrit)
  exact ⟨w⁻¹ * v, by rw [mul_smul, ← hv, inv_smul_smul]⟩

end CoreLean.WilsonLoop
