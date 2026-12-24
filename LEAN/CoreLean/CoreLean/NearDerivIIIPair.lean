module

public import CoreLean.NearDerivIV
public import CoreLean.DD2
public import CoreLean.DT4a
public import CoreLean.Hessian

@[expose] public section

/-! # `prop:near-derivatives`(iii): gauge-related configurations give gauge-related pairs

Proof of `prop:near-derivatives`(iii): "The two pairs on `X`, with their currents, are therefore transforms of each other by
a gauge transformation with values in `G`, and `𝐄̃(V^g) = 𝐄̃(V)` by Definition `def:regular-terms`(ii) and
`eq:current-covariance`."

If two configurations agree, up to a gauge transformation `w`, on the bonds of a set `W` of fine sites, and every bond of
`X` is an interior bond of `W`, then their pairs on `X` are related by `w`: the first entries read the configurations at
the bonds of `X`, and the second entries are the currents there, which read the configurations at the bonds of the
plaquettes containing the bond (`current_local`, `nbhd_mem`), where the configurations agree up to `w`, and
`J(U^w) = Ad_wJ(U)` (`current_gauge`). By the invariance of the regular terms the terms at the two pairs agree.
* `pairConfig_restrictPair_bond`, `pair_gauge_of_bonds`, `term_gauge_of_bonds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **Configurations which agree up to `w` at the bonds of `W` have pairs on `X` related by `w`**, if the bonds of `X`
are interior bonds of `W`. -/
theorem pair_gauge_of_bonds (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    {Wf : Set (Site (SequenceAverages.N0 S))} (Y₁ Y₂ : Config N (SequenceAverages.N0 S))
    (w : Site (SequenceAverages.N0 S) → Matˣ) (hw : ∀ x, w x ∈ G.complexified)
    (hYW : ∀ b ∈ supportBondSet S Wf, Y₂ b.1 b.2 = (Y₁.gauge w) b.1 b.2)
    (hX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → IsInteriorBond S Wf μ x) :
    restrictPair S X Y₂ (current (aC S) hG Y₂) = gaugePair S w (restrictPair S X Y₁ (current (aC S) hG Y₁)) := by
  have hpc : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
      pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁)) μ x = Y₁ μ x := fun μ x hb => by
    show supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) Y₁) μ x = Y₁ μ x
    unfold supportedConfigValue
    rw [dif_pos (show (μ, x) ∈ supportBondSet S (fineSet S X) from hb)]
    rfl
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show Y₂ μ x = ((pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁))).gauge w) μ x
    have h1 := hYW (μ, x) (hX μ x hb).1
    rw [h1]
    show w x * Y₁ μ x * (w (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
      w x * (pairConfig S (restrictPair S X Y₁ (current (aC S) hG Y₁))) μ x *
        (w (x + unit (SequenceAverages.N0 S) μ))⁻¹
    rw [hpc μ x hb]
  · obtain ⟨⟨μ, x⟩, hb⟩ := b
    show current (aC S) hG Y₂ μ x = AdF1 w (formValue S X (restrictForm S X (current (aC S) hG Y₁))) μ x
    have hloc : current (aC S) hG Y₂ μ x = current (aC S) hG (Y₁.gauge w) μ x :=
      current_local S hG Y₂ (Y₁.gauge w) μ x fun c hc => hYW c (nbhd_mem S (hX μ x hb) hc)
    rw [hloc, current_gauge (aC S) hG Y₁ hw]
    show Ad (w x) (current (aC S) hG Y₁ μ x) = Ad (w x) (formValue S X (restrictForm S X (current (aC S) hG Y₁)) μ x)
    rw [formValue_on S _ hb]
    rfl

/-- **The terms at gauge-related pairs agree.** -/
theorem term_gauge_of_bonds {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) {X : Set (Tor (ellT S.L S.mT))} (hXl : IsLocDomain S j X)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ S.TL j ∩ X) {Wf : Set (Site (SequenceAverages.N0 S))}
    (Y₁ Y₂ : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Matˣ) (hwG : ∀ x, w x ∈ G.carrier)
    (hComplex : G.carrier ≤ G.complexified)
    (hYW : ∀ b ∈ supportBondSet S Wf, Y₂ b.1 b.2 = (Y₁.gauge w) b.1 b.2)
    (hX : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → IsInteriorBond S Wf μ x)
    (h₁ : restrictPair S X Y₁ (current (aC S) hG Y₁) ∈ pairSpace₂ Q j X α₀ α₁) :
    T.E X (restrictPair S X Y₂ (current (aC S) hG Y₂)) z = T.E X (restrictPair S X Y₁ (current (aC S) hG Y₁)) z := by
  rw [pair_gauge_of_bonds S hG Y₁ Y₂ w (fun x => hComplex (hwG x)) hYW hX]
  exact T.gauge_inv X hXl z hz _ h₁ w hwG

end RetainedSmallField
end CoreLean

end
