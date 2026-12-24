module

public import CoreLean.RetainedLandauGaugeData

@[expose] public section

/-! Regularity of the field is preserved by the real transformations in the induction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg" => Config N (SequenceAverages.N0 S)

/-- The physical current is covariant under the real gauge transformation
(`CoreLean.current_gauge`). -/
theorem gauge_current_covariance {G : GaugeGroup N} (hG : G.LieInput)
    (hComplex : G.carrier ≤ G.complexified) (a : ℂ) (U : Cfg)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    current a hG (U.gauge u) = AdF1 u (current a hG U) :=
  current_gauge a hG U fun x => hComplex (hu x)

/-- Both the plaquette and current parts of the regularity bound survive
the real gauge transformation of the induction. -/
theorem RegularField.gauge {G : GaugeGroup N} {hG : G.LieInput} {U : Cfg} {α : ℝ}
    (h : RegularField S hG U α) (hComplex : G.carrier ≤ G.complexified)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    RegularField S hG (U.gauge u) α := by
  refine ⟨fun μ x => G.carrier.mul_mem (G.carrier.mul_mem (hu x) (h.1 μ x))
    (G.carrier.inv_mem (hu _)), ?_⟩
  intro j hj
  refine ⟨?_, ?_⟩
  · intro μ ν x hμν hx
    rw [plaq_gauge]
    change hs (Ad (u x) (plaq U μ ν x : Mat) - 1) ≤ _
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hu x)]
    exact (h.2 j hj).1 μ ν x hμν hx
  · intro μ x hx hy
    rw [gauge_current_covariance hG hComplex (aC S) U u hu]
    change ‖Ad (u x) (current (aC S) hG U μ x)‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hu x)]
    exact (h.2 j hj).2 μ x hx hy

end

end CoreLean.RetainedGauge
