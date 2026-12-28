module

public import CoreLean.LR5
public import CoreLean.RegularOn
public import CoreLean.WalkSupportSet

@[expose] public section

/-! # Pairs which agree on the support of the step

BALABAN_CORE.tex, `prop:localised-action`(vi). The support `W` of a step is in general not the whole torus, and a set
`Y` of the layers may contain bonds outside `W`. The potential of `Y` reads the pair on `Y ∩ W` only. We state this
agreement as follows. Two pairs agree on `Y` in the support `W` (`AgreeOnSupport`) if their first entries are equal at
the bonds with both ends in `Y ∩ W`, and their second entries at the bonds with both ends in `Y` which are interior
bonds of `W`: the currents are formed from the plaquettes at a bond, which need not lie in `W` otherwise. In the same
way a pair is real on `Y` in the support (`RealOnSupport`) if its entries at these bonds lie in `G` and in `𝔤`.
* `AgreeOnSupport`, `AgreeOnSupport.of_eq`, `AgreeOnSupport.symm`, `AgreeOnSupport.mono`, `AgreeOnSupport.interior`,
  `AgreeOnSupport.restrict`, `RealOnSupport`, `RealOnSupport.of_real`, `RealOnSupport.mono`, `RealOnSupport.restrict`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages RetainedGauge RetainedVariational PairConcrete WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N]

/-- **The pairs `q` on `Z` and `q'` on `Z'` agree on `Y` in the support `W`** (see the module documentation). -/
structure AgreeOnSupport (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S))) (Y : Set (Tor (ellT S.L S.mT)))
    {Z Z' : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (q' : RetainedSmallField.PairOn (N := N) S Z') : Prop where
  fst : ∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y → x ∈ W → x + unit _ μ ∈ W →
    RetainedSmallField.pairConfig S q μ x = RetainedSmallField.pairConfig S q' μ x
  snd : ∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y → RetainedSmallField.IsInteriorBond S W μ x →
    RetainedSmallField.formValue S Z q.2 μ x = RetainedSmallField.formValue S Z' q'.2 μ x

namespace AgreeOnSupport

variable {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} {Y Y' Z Z' : Set (Tor (ellT S.L S.mT))}
  {q : RetainedSmallField.PairOn (N := N) S Z} {q' : RetainedSmallField.PairOn (N := N) S Z'}

omit [NeZero N] in
theorem of_eq {q q' : RetainedSmallField.PairOn (N := N) S Z} (h : q = q') : AgreeOnSupport S W Y q q' :=
  h ▸ ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

omit [NeZero N] in
theorem symm (h : AgreeOnSupport S W Y q q') : AgreeOnSupport S W Y q' q :=
  ⟨fun μ x h1 h2 h3 h4 => (h.fst μ x h1 h2 h3 h4).symm, fun μ x h1 h2 h3 => (h.snd μ x h1 h2 h3).symm⟩

omit [NeZero N] in
theorem mono (h : AgreeOnSupport S W Y q q') (hY : Y' ⊆ Y) : AgreeOnSupport S W Y' q q' :=
  ⟨fun μ x h1 h2 => h.fst μ x (hY h1) (hY h2), fun μ x h1 h2 => h.snd μ x (hY h1) (hY h2)⟩

omit [NeZero N] in
/-- The second entries agree at the interior bonds of `Y ∩ W`. -/
theorem interior (h : AgreeOnSupport S W Y q q') {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) μ x) :
    RetainedSmallField.formValue S Z q.2 μ x = RetainedSmallField.formValue S Z' q'.2 μ x :=
  h.snd μ x hx.1.1.1 hx.1.2.1 (RetainedSmallField.interior_mono S
    (show RetainedSmallField.fineSet S (Y ∩ latSupport S W) ⊆ W from fun _ hy => ef_mem_latSupport.1 hy.2) hx)

omit [NeZero N] in
/-- The restrictions of two such pairs to sets which contain `Y` agree on `Y` in `W`. -/
theorem restrict {X X' : Set (Tor (ellT S.L S.mT))} (h : AgreeOnSupport S W Y q q') (hX : Y ⊆ X) (hX' : Y ⊆ X') :
    AgreeOnSupport S W Y (RetainedSmallField.restrictPairTo S Z X q) (RetainedSmallField.restrictPairTo S Z' X' q') := by
  have e1 : ∀ {Z₁ X₁ : Set (Tor (ellT S.L S.mT))} (r : RetainedSmallField.PairOn (N := N) S Z₁) μ x, S.ef x ∈ X₁ →
      S.ef (x + unit _ μ) ∈ X₁ → RetainedSmallField.pairConfig S (RetainedSmallField.restrictPairTo S Z₁ X₁ r) μ x =
        RetainedSmallField.pairConfig S r μ x := fun r _ _ h1 h2 => RetainedSmallField.configValue_on S _ ⟨h1, h2⟩
  have e2 : ∀ {Z₁ X₁ : Set (Tor (ellT S.L S.mT))} (r : RetainedSmallField.PairOn (N := N) S Z₁) μ x, S.ef x ∈ X₁ →
      S.ef (x + unit _ μ) ∈ X₁ → RetainedSmallField.formValue S X₁ (RetainedSmallField.restrictPairTo S Z₁ X₁ r).2 μ x =
        RetainedSmallField.formValue S Z₁ r.2 μ x := fun r _ _ h1 h2 => RetainedSmallField.formValue_on S _ ⟨h1, h2⟩
  exact ⟨fun μ x h1 h2 h3 h4 => (e1 q μ x (hX h1) (hX h2)).trans ((h.fst μ x h1 h2 h3 h4).trans
      (e1 q' μ x (hX' h1) (hX' h2)).symm),
    fun μ x h1 h2 h3 => (e2 q μ x (hX h1) (hX h2)).trans ((h.snd μ x h1 h2 h3).trans
      (e2 q' μ x (hX' h1) (hX' h2)).symm)⟩

end AgreeOnSupport

/-- **The pair `q` on `Z` is real on `Y` in the support `W`** (see the module documentation). -/
structure RealOnSupport (G : GaugeGroup N) (S : SeqDom) (W : Set (Site (SequenceAverages.N0 S))) (Y : Set (Tor (ellT S.L S.mT)))
    {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z) : Prop where
  fst : ∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y → x ∈ W → x + unit _ μ ∈ W → RetainedSmallField.pairConfig S q μ x ∈ G.carrier
  snd : ∀ μ x, S.ef x ∈ Y → S.ef (x + unit _ μ) ∈ Y → RetainedSmallField.IsInteriorBond S W μ x →
    RetainedSmallField.formValue S Z q.2 μ x ∈ G.lie

namespace RealOnSupport

variable {G : GaugeGroup N} {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))} {Y Y' Z : Set (Tor (ellT S.L S.mT))}
  {q : RetainedSmallField.PairOn (N := N) S Z}

omit [NeZero N] in
theorem of_real (h1 : ∀ b, q.1 b ∈ G.carrier) (h2 : ∀ b, q.2 b ∈ G.lie) : RealOnSupport G S W Y q := by
  refine ⟨fun μ x _ _ _ _ => ?_, fun μ x _ _ _ => ?_⟩
  · unfold RetainedSmallField.pairConfig supportedConfigValue
    split_ifs
    · exact h1 _
    · exact G.carrier.one_mem
  · unfold RetainedSmallField.formValue
    split_ifs
    · exact h2 _
    · exact G.zero_mem_lie

omit [NeZero N] in
theorem mono (h : RealOnSupport G S W Y q) (hY : Y' ⊆ Y) : RealOnSupport G S W Y' q :=
  ⟨fun μ x h1 h2 => h.fst μ x (hY h1) (hY h2), fun μ x h1 h2 => h.snd μ x (hY h1) (hY h2)⟩

omit [NeZero N] in
/-- The restriction of such a pair to a set which contains `Y` is real on `Y` in `W`. -/
theorem restrict {X : Set (Tor (ellT S.L S.mT))} (h : RealOnSupport G S W Y q) (hX : Y ⊆ X) :
    RealOnSupport G S W Y (RetainedSmallField.restrictPairTo S Z X q) := by
  refine ⟨fun μ x h1 h2 h3 h4 => ?_, fun μ x h1 h2 h3 => ?_⟩
  · have e : RetainedSmallField.pairConfig S (RetainedSmallField.restrictPairTo S Z X q) μ x =
        RetainedSmallField.pairConfig S q μ x := RetainedSmallField.configValue_on S _ ⟨hX h1, hX h2⟩
    exact e ▸ h.fst μ x h1 h2 h3 h4
  · have e : RetainedSmallField.formValue S X (RetainedSmallField.restrictPairTo S Z X q).2 μ x =
        RetainedSmallField.formValue S Z q.2 μ x := RetainedSmallField.formValue_on S _ ⟨hX h1, hX h2⟩
    exact e ▸ h.snd μ x h1 h2 h3

end RealOnSupport

end RetainedUnit
end CoreLean
