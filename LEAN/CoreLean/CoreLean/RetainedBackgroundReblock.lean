module

public import CoreLean.RetainedBackgroundFieldStatement
public import CoreLean.RetainedBasePairSetting

@[expose] public section

/-! The original minimal orbit on a smaller block description of the
same physical domain sequence. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  PairConcrete SFBounds SequenceOperators RetainedAxialRepresentative
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- The minimal orbit supplies the same physical minimiser on the
original domains after restricting to a smaller regularity radius. -/
theorem retained_background_reblocked_minimal_orbit {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hG : G.LieInput) (V : LBond S → Matˣ)
    {R : ℕ} {aV0 aV1 B₃ ε a : ℝ} {CI : ℝ → ℝ} (ha : a ≤ aV0) (hSmall : B₃ * ε ≤ a)
    (hAt : RetainedMinimalOrbitAt hG (retainedBaseReblock S m hm (retained_base_cells hm))
      S.L m R aV0 aV1 B₃ ε V CI) :
    ∃ U : Cfg[S], MinimalField S hG a V U ∧
      ∀ W : Cfg[S], W ∈ DataFibre S G V → RegularField S hG W a → CriticalField S hG W →
        ∃ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) ∧ FixesDetermining S u ∧ W = U.gauge u := by
  let T := retainedBaseReblock S m hm (retained_base_cells hm)
  obtain ⟨U,hSmallU,hMin,hOrbit,_⟩ := hAt
  have hU : RegularField S hG U a :=
    retained_regularField_mono hG S U hSmall hSmallU
  refine ⟨U,⟨hMin.1,hU,?_⟩,?_⟩
  · intro W hF hR
    exact hMin.2.2 W hF (retained_regularField_mono hG T W ha hR)
  · intro W hF hR hCritical
    exact (hOrbit W).1 ⟨hF, retained_regularField_mono hG T W ha hR, hCritical⟩

end

end CoreLean.RetainedVariational
