module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.ROperationLift

@[expose] public section

/-!
# The histories of the terms of `𝐑ϱ` — `def:history`(iii), `def:density`(iv)

The lift of `𝐑ϱ` (`Core/ROperationLift.lean`) gives each part `ρ` of the operation on a term `τ_t`
the new label, data and background, the formation `Formation.operation` of the new label, and the
history set of the fields whose base point lies in the history set of `τ_t` with `χ_n(Ω_n) ≠ 0`
there.  This file proves for the new terms the two clauses of `def:density`(iv) on the histories
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`), from those of `τ_t`:

* `IsDensityTerm.hasHistory_of_mem`: the data of the new term at a field of its history set have a
  history for the new formation (`def:history`(iii)): the data `W` of the old label with the block
  field `V_n` of `τ_t` at the base point have a history (a), with `χ_n(Ω_n) ≠ 0` there, and the new
  data equal `W` off the bonds with an end in `𝒵^{∼-2}`, which contain the bonds with an end in the
  boxes (b);
* `IsDensityTerm.ae_history`: almost every field of the part at which the new `χ_n(Ω'_n)` does not
  vanish lies in the history set.  By `lem:box-tests` the new test function does not vanish only
  where the old one does not at the base point (`HistoryTests.labelTest_ne_zero_of_rLabel`), and
  the projection to the base point is quasi measure preserving
  (`CoreTerm.quasiMeasurePreserving_rOperationBase`, `Core/ROperationLift.lean`), so the clause of
  `τ_t` lifts.

## Main statements

* `CoreTerm.testFunction_ne_zero_of_rOperationCoreTerm` (`lem:box-tests`): where the test function
  of a new term does not vanish, that of `τ_t` does not vanish at the base point.
* `CoreTerm.hasHistory_of_mem_rOperationCoreTerm`, `CoreTerm.ae_history_rOperationCoreTerm`, and
  the forms `CoreTerm.IsDensityTerm.hasHistory_of_mem_rOperationCoreTerm`,
  `CoreTerm.IsDensityTerm.ae_history_rOperationCoreTerm`,
  `Density.IsDensity.hasHistory_of_mem_rOperationDensity`,
  `Density.IsDensity.ae_history_rOperationDensity`: the clauses `IsDensityTerm.hasHistory_of_mem`
  and `IsDensityTerm.ae_history` for the new terms.

## Implementation notes

* **The clause (iii)(c)** of `def:history` (the cut-off `χ_{n,Λ}` and the weight `w^r_Y` of the
  relic regions `(Y, n)` of the second class) is not part of `Label.Formation.HasHistory` (ledger
  #253), so it is neither imposed on the history set of the lift nor proved here.
* **Components of the second class which wrap around the torus.**  `ae_history` asks that they lie
  in short boxes (`Label.RChoice.SecondClassInShortBox`, an assumption recorded as ledger #481;
  at the level of a density it follows from `100 M R_n a_n` being shorter than the torus,
  `Label.RChoice.secondClassInShortBox_of_size`): the new test function omits the cubes of
  `𝗌_n` in `Y^{∼-6}`, which miss `Ω_n` only for such a component
  (`Label.IsSmallOld.disjoint_shrinkSites_Ω`).  Otherwise a factor of `χ_n(Ω_n)` could vanish at
  the base point where the new test function does not, and the history set, which asks
  `χ_n(Ω_n) ≠ 0` at the base point, would miss such fields.
* `hasHistory_of_mem` needs no such hypothesis; both need that the choice treat small and old
  components, which `Density.rOperationDensity` carries (`Label.SmallOldChoice`).

## References

* Core, `def:history`(iii), `def:density`(iv), `lem:box-tests`, `thm:r-operation`(i), the new
  label after `lem:r-integrals`.
-/

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} (t : CoreTerm C G n)
  (P : ROperationParams) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

variable [NeZero N] (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)
  {ρ : t.label.RChoice}

/-! ### The test functions -/

variable {t P hL 𝔫 r s c 𝔱} in
/-- **Where the test function of a new term does not vanish, that of `τ_t` does not vanish at the
base point** (Core, `lem:box-tests`): the cubes of `χ_n(Ω_n)` are cubes of the new `χ_n(Ω'_n)`,
and their plaquette tests read the block field off the boxes, where the operation does not change
it (`HistoryTests.labelTest_ne_zero_of_rLabel`, `toBlock_rOperationTerm_of_forall_notMem`).  For a
choice which treats small and old components, those of the second class lying in short boxes
(ledger #481). -/
theorem testFunction_ne_zero_of_rOperationCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : ρ.SecondClassInShortBox)
    {x : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).Field}
    (h : (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c x ≠ 0) :
    t.testFunction c (t.rOperationBase P hL 𝔫 r s ρ x) ≠ 0 := by
  rw [testFunction, label_rOperationCoreTerm] at h
  refine c.historyTests.labelTest_ne_zero_of_rLabel hρ hS _ (fun b hb ↦ ?_) h
  refine toBlock_rOperationTerm_of_forall_notMem x fun X hX hbX ↦ hb ?_
  exact Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) hbX

/-! ### The histories -/

variable {t P hL 𝔫 r s c 𝔱}

/-- **The data of a new term at a field of its history set have a history** (Core,
`def:history`(iii), (a) and (b), `def:density`(iv)), for a choice which treats small and old
components and a term `τ_t` whose data have a history on its history set and whose datum `V_n` on
the bonds with an end in `Ω_n` is its block field.  The data `W` of the old label are those of
`τ_t` at the base point with its block field `V_n` on the layer `n`: they agree with the data of
`τ_t` on the layers of the old label, so they have a history (`hasHistory_congr`), and
`χ_n(Ω_n) ≠ 0` at `W` is the condition of the history set; off the bonds with an end in `𝒵^{∼-2}`,
which contain those with an end in the boxes (`IsSmallOld.treatedBox_subset_shrunkRegion`), the
new data are `W`. -/
theorem hasHistory_of_mem_rOperationCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hhist : ∀ y ∈ t.history, t.formation.HasHistory c.historyTests (t.data y))
    (hdata : ∀ y, ∀ b ∈ t.innerBonds, t.data y n b.1 b.2 = t.toBlock y b.1 b.2) :
    ∀ x ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).formation.HasHistory c.historyTests
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x) := by
  intro x hx
  set y := t.rOperationBase P hL 𝔫 r s ρ x
  obtain ⟨hy, hyχ⟩ := mem_history_rOperationCoreTerm.1 hx
  -- off the bonds with an end in `𝒵^{∼-2}` the block field of the part is that of `τ_t` at `y`
  have hblock : ∀ b ∉ C.bondsMeeting n t.label.ord_le ρ.shrunkRegion,
      (t.rOperationTerm P hL 𝔫 r s ρ).toBlock x b.1 b.2 = t.toBlock y b.1 b.2 :=
    fun b hb ↦ toBlock_rOperationTerm_of_forall_notMem x fun X hX hbX ↦
      hb (Scales.bondsMeeting_mono ((hρ X hX).treatedBox_subset_shrunkRegion hX) hbX)
  rw [formation_rOperationCoreTerm, data_rOperationCoreTerm, toBlock_rOperationCoreTerm]
  refine (Label.Formation.hasHistory_operation ..).2
    ⟨Function.update (t.data y) n (t.toBlock y), ?_, ?_, ?_⟩
  · -- (a) the data `W` agree with those of `τ_t` on the layers of the old label
    refine (Label.Formation.hasHistory_congr _ fun j hj b hb ↦ ?_).2 (hhist y hy)
    rcases eq_or_ne j n with rfl | hjn
    · rw [Function.update_self]
      refine (hdata y b ?_).symm
      rw [DomainSeq.layerBonds_eq_sdiff] at hb
      exact (mem_sdiff.1 hb).1
    · rw [Function.update_of_ne hjn]
  · -- (a) `χ_n(Ω_n) ≠ 0` at `W`
    rwa [Function.update_self]
  · -- (b) the new data are `W` off the bonds with an end in `𝒵^{∼-2}`
    intro j hj b hb
    obtain ⟨hb, hbZ⟩ := mem_sdiff.1 hb
    rcases eq_or_ne j n with rfl | hjn
    · rw [Function.update_self, ← hblock b hbZ]
      by_cases hbR : b ∈ C.bondsMeeting j t.label.ord_le ρ.region
      · exact Label.RChoice.newData_self_of_mem hbR
      · rw [Label.RChoice.newData_self_of_notMem hbR, hblock b hbZ]
        refine hdata y b ?_
        rw [DomainSeq.layerBonds_eq_sdiff] at hb
        have hb' : b ∈ (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)).innerBonds :=
          (mem_sdiff.1 hb).1
        rw [Label.rLabel_innerBonds] at hb'
        exact (mem_union.1 hb').resolve_right hbR
    · rw [Label.RChoice.newData_of_ne hjn, Function.update_of_ne hjn]

/-- **Almost every field of a new term at which its test function does not vanish lies in its
history set** (Core, `def:density`(iv), the last sentence, for the terms of `𝐑ϱ`), for a choice
which treats small and old components, those of the second class lying in short boxes (ledger
#481), and a term `τ_t` with this property: where the new `χ_n(Ω'_n)` does not vanish, the old
`χ_n(Ω_n)` does not vanish at the base point (`testFunction_ne_zero_of_rOperationCoreTerm`), and
the base point of almost every field of the part is a field of `τ_t` at which the property holds
(`quasiMeasurePreserving_rOperationBase`). -/
theorem ae_history_rOperationCoreTerm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : ρ.SecondClassInShortBox)
    (hae : ∀ᵐ y ∂t.measure, t.testFunction c y ≠ 0 → y ∈ t.history) :
    ∀ᵐ x ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c x ≠ 0 →
        x ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history :=
  ((t.quasiMeasurePreserving_rOperationBase P hL 𝔫 r s ρ).ae hae).mono fun _ hx h ↦
    have h' := testFunction_ne_zero_of_rOperationCoreTerm hρ hS h
    mem_history_rOperationCoreTerm.2 ⟨hx h', h'⟩

/-- **`def:density`(iv) on the histories for the terms of `𝐑ϱ`, from a term of a density**: the
clause `IsDensityTerm.hasHistory_of_mem` of the new terms
(`hasHistory_of_mem_rOperationCoreTerm`). -/
theorem IsDensityTerm.hasHistory_of_mem_rOperationCoreTerm {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    ∀ x ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).formation.HasHistory c.historyTests
        ((t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).data x) :=
  CoreTerm.hasHistory_of_mem_rOperationCoreTerm hρ ht.hasHistory_of_mem ht.data_eq_toBlock

/-- **`def:density`(iv), the last sentence, for the terms of `𝐑ϱ`, from a term of a density**: the
clause `IsDensityTerm.ae_history` of the new terms, the components of the second class lying in
short boxes (`ae_history_rOperationCoreTerm`). -/
theorem IsDensityTerm.ae_history_rOperationCoreTerm {D : DensityCouplings N C}
    {S : DensitySpaces N C} (ht : t.IsDensityTerm c D S)
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hS : ρ.SecondClassInShortBox) :
    ∀ᵐ x ∂(t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).measure,
      (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).testFunction c x ≠ 0 →
        x ∈ (t.rOperationCoreTerm P hL 𝔫 r s c 𝔱 ρ).history :=
  CoreTerm.ae_history_rOperationCoreTerm hρ hS ht.ae_history

end CoreTerm

/-! ### The lift of `𝐑ϱ` -/

namespace Density

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : (i : ϱ.Index) → Finset (C.pi n (ϱ.term i).label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {S : DensitySpaces N C}

/-- **The data of the terms of the lift of `𝐑ϱ` have a history on their history sets** (Core,
`def:history`(iii)(a), (b), `def:density`(iv), `thm:r-operation`(i)), for a density `ϱ`. -/
theorem IsDensity.hasHistory_of_mem_rOperationDensity (hϱ : ϱ.IsDensity c S)
    (p : (ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).Index) :
    ∀ x ∈ ((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).history,
      ((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).formation.HasHistory c.historyTests
        (((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).data x) :=
  (hϱ.term p.1).hasHistory_of_mem_rOperationCoreTerm p.2.treatsSmallOld

/-- **Almost every field of a term of the lift of `𝐑ϱ` at which its test function does not vanish
lies in its history set** (Core, `def:density`(iv), `thm:r-operation`(i)), for a density `ϱ` on a
torus longer than `100 M R_n a_n`, so that the components of the second class lie in short boxes
(`Label.RChoice.secondClassInShortBox_of_size`, ledger #481). -/
theorem IsDensity.ae_history_rOperationDensity (hϱ : ϱ.IsDensity c S)
    (hsize : 100 * (C.M * C.R n * C.L ^ n) < C.size)
    (p : (ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).Index) :
    ∀ᵐ x ∂((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).measure,
      ((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).testFunction c x ≠ 0 →
        x ∈ ((ϱ.rOperationDensity P hL 𝔫 r s c 𝔱).term p).history :=
  (hϱ.term p.1).ae_history_rOperationCoreTerm p.2.treatsSmallOld
    (p.2.choice.secondClassInShortBox_of_size hsize)

end Density

end WilsonLoop

end CoreLean
