module

public import CoreLean.WilsonLoop.Core.SecondClassDensitySmall
public import CoreLean.WilsonLoop.Proof.ConstructionFirstRegularCost
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.LocalRegularValues
public import CoreLean.WilsonLoop.Proof.RegularCellBackground

/-!
# Regular values and the cost of the first family on a Core run

## Main statements

* `Density.IsDensity.isCovariantFamily` reads the covariance of the first family from the
  sum in Core `def:regular-terms`(iv).
* `ZeroCouplingSetting.WLConstruction.dataRegular_of_historyNumbers_eq` gives the regularity of
  the data of a term with the history numbers of the run data.
* `exists_eventually_hasRegularValues_and_firstRegularCost_of_isDensity` gives the local
  estimates, the first bound of [WL] `eq:balaban-theorem-two` and its sum with the cutoffs
  of the term, for a density with the given history and minimiser numbers.
* `exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun` applies
  these estimates at every order of a selected run of [WL] `thm:densities`.

## Implementation notes

Only the numbers used by Core `prop:history-regular` and `thm:minimiser` are transported.
The terms, their tests, the two families and their coefficients belong to the density
itself. The cost of the cutoff outside the enlarged interior is paid by the cells omitted
from the diagonal sum, with the same constant as in Core `eq:theorem-two`.

## References

* Core `thm:inductive`(iii), `sec:regular-values`, `cor:totals`.
* [WL] `thm:densities`(iii), `eq:regular-part`, `prop:large-field-weight`, `eq:term-majorant`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Density

variable {C : CubeSystem} {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G}

/-- The sum of the first family is covariant at the minimal configurations of the torus
(Core `def:regular-terms`(iv), `lem:cell-energy`), directly from the density. -/
theorem Density.IsDensity.isCovariantFamily [ConnectedSpace G.carrier]
    {Pp : PairSpaceParams N C G} {ĝ : ℕ → ℝ} {der rel}
    (h : ϱ.IsDensity c (DensitySpaces.core Pp ĝ der rel))
    {P₀ : DerivedConstants G.lieInput_of_compactSpace C.L} (hP₀ : P₀.Good)
    {βd Br : ℝ} {mc : ℕ} (hp : Pp.HasNumbers P₀ βd Br mc) (hβ : βd ≤ P₀.βb)
    (hL : 28 ≤ C.L) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (h₀ : 0 < c.ᾱ₀) (h₁ : 0 < c.ᾱ₁) {j : ℕ} (hj : j + 1 ≤ C.k) (hjn : j + 1 ≤ n) :
    c.IsCovariantFamily hj (ϱ.couplings.E (j + 1) hj) :=
  (h.regular_sum (j + 1) hj j.succ_pos hjn).isCovariantFamily hP₀ hp.sameNumbers
    (hp.βd_eq.trans_le hβ) hL hK h₀ h₁ (h.regular (j + 1) hj j.succ_pos hjn)

/-- Add the far domains to the local cell estimates and sum the cells and boundary
action (Core `sec:regular-values`, “The sum”). This uses the first family of any density
with the stated decay and local estimates. -/
theorem Density.IsDensity.hasRegularValues_of_hasLocalRegularValues
    {Sp : DensitySpaces N C} (h : ϱ.IsDensity c Sp) {i : ϱ.Index}
    (hs : (ϱ.term i).label.Separated) (hκ : kappaC < c.κ) (h₀ : 0 ≤ c.E₀)
    {B β' : ℝ} (hB : 0 ≤ B) (hβ : β' ≤ 1)
    (hl : (ϱ.term i).HasLocalRegularValues c ϱ.couplings B β') :
    (ϱ.term i).HasRegularValues c ϱ.couplings (regularTailBound C.L c.E₀ c.κ + B + B) β' := by
  intro y hy hχ
  obtain ⟨hr, hcell⟩ := hl y hy hχ
  have ht := regularTailBound_nonneg C.L h₀ hκ
  refine DensityCouplings.hasRegularValues_of_cellSum hs hβ (add_nonneg ht hB) hB hr ?_
  intro j hj hj₁ l hjl hln b hb
  have hjn := hjl.trans hln
  have he := Label.cellLayer_eq_of_mem_inner hln hb
  have hnear := (hcell j hj hj₁ hjn b
    (CubeGrid.inner_mono (layerOf_subset _ _ _ _) hb)).norm_localCellSum_le
  rw [he] at hnear
  refine (h.regular j hj hj₁ hjn).norm_cellSum_sub_le hκ h₀ ?_ hβ he hnear
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj₁
  intro X hX hΛ V hV
  exact (((h.term i).backgroundIn y hy hχ).regular ⟨j, hjn⟩ X hX hΛ V hV).1

/-- Equality of the numbers in Core `def:history` and of the minimiser constants preserves
the block size, the mean transports and the numbers of `thm:minimiser`. -/
theorem DensityConstants.HasPreCouplingNumbers.of_historyNumbers_eq
    {d : DensityConstants C G} {r : ℝ} {K : MinimiserConstants G r C.L} {mc : ℕ}
    (h : d.HasPreCouplingNumbers K mc) (hh : c.historyNumbers = d.historyNumbers)
    (hm : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨d.r, d.minimiser⟩) :
    c.HasPreCouplingNumbers K mc := by
  have he : c.historyTests = d.historyTests := congrArg HistoryNumbers.toHistoryTests hh
  refine ⟨hm.trans h.minimiser_eq, ?_, he.symm ▸ h.usesMeanTransports⟩
  exact (congrArg (fun t ↦ t.cubeTest.eMc) he).trans h.eMc_eq

end Density

variable {L : ℕ} [NeZero L]

/-- The data of a term whose history numbers agree with the run data are regular on `W⁺` with the
constant `δ̄_n` of the cascade at the reference couplings (Core `prop:history-regular`(i)), at a
positive order, at the fields of the history set where the tests pass. -/
theorem ZeroCouplingSetting.WLConstruction.dataRegular_of_historyNumbers_eq
    {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
    {S : w.PC.TubeSetting} {c : DensityConstants S.cubeSystem G}
    (hh : c.historyNumbers = (w.runFamily.runData S).c.historyNumbers)
    {n : ℕ} {t : CoreTerm S.cubeSystem G n} {f : t.ComponentForm} (hf : f.StateLocal)
    (ht : t.HasHistories c) (hn : 1 ≤ n) :
    t.DataRegular c (w.PC.admissibleConstants.cascadeThreshold L S.ref n) := by
  have hR := w.runFamily.isRunData S
  have hreg := w.isWLConstruction.isWLRun.hasRegularHistories S
  have hd := hreg.historyRegular hR
  rw [← hh] at hd
  rw [← hR.δ_eq]
  exact CoreTerm.dataRegular_of_hasHistory hf ht hd hn fun _ hj ↦ hreg.δ_le hR hj

/-- Background estimates of Core `prop:history-regular`(i),(ii) and `thm:minimiser`(i) for
a term whose history numbers agree with the run data. At positive order, where the tests
pass on the history set, the background is regular on the support with its collar and has
the layer plaquette bounds of the construction. -/
theorem ZeroCouplingSetting.WLConstruction.background_bounds_of_historyNumbers_eq
    {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
    {S : w.PC.TubeSetting} {c : DensityConstants S.cubeSystem G}
    (hh : c.historyNumbers = (w.runFamily.runData S).c.historyNumbers)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG)
    {n : ℕ} {t : CoreTerm S.cubeSystem G n} {f : t.ComponentForm} (hf : f.StateLocal)
    (ht : t.HasHistories c) (hax : t.HasAxialBackground c c.𝔱) (hn : 1 ≤ n)
    (hδ : w.PC.admissibleConstants.cascadeThreshold L S.ref n ≤ c.a₁v)
    {y : t.Field} (hy : y ∈ t.history) (hχ : t.testFunction c y ≠ 0) :
    t.background y ∈ regularFields t.label.toDomainSeq t.label.supportPlus c.hG
        (c.minimiser.B₃ * w.PC.admissibleConstants.cascadeThreshold L S.ref n) ∧
      t.label.LayerPlaquettesLE (t.backgroundField y) (fun j ↦ w.Hc.Kb P.K.B₃ *
        w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j) := by
  have hR := w.runFamily.isRunData S
  have hdata := w.dataRegular_of_historyNumbers_eq hh hf ht hn
  have hpl := (w.hasPlaquetteHistories S).historyLayerPlaquettes hR
  rw [← hh] at hpl
  rw [(w.hasPreCouplingNumbers S).B₃_eq] at hpl
  refine ⟨?_, CoreTerm.layerPlaquettesLE_backgroundField hf ht hax hpl hn hy hχ⟩
  rw [← hR.δ_eq] at hδ hdata ⊢
  exact hax.background_mem_regularFields hK hn (hR.δ_pos n).le hδ hdata hy hχ

/-- The first family of a general density with Core spaces and reference coefficients of
length half the side ([WL] `thm:densities`(iii), `eq:balaban-theorem-two`). For every choice
of the pair-space numbers, the local constant `B` and the constant `E ≥ 1` are fixed before
the coupling, uniformly in the admitted torus, density and term. We assume the numbers
of the histories and minimiser agree with those of the construction. The term needs the
local state, axial background and separation of Core `def:density`, `lem:labels-separated`.
The same `E` pays the first family of [WL] `eq:regular-part` with the actual cutoffs in the
upper bound of `prop:large-field-weight`. -/
theorem exists_eventually_hasRegularValues_and_firstRegularCost_of_isDensity
    (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
      ∀ βd Br : ℝ, βd ≤ P₀.βb → ∀ mc : ℕ,
      ∃ B E : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧ (∀ β', 1 ≤ E β') ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T, w.HasConstants C eMc O Hc γ →
      ∀ S : w.PC.TubeSetting, S.Admits →
      ∀ {c : DensityConstants S.cubeSystem G}, c.IsConstructionConstants K S.ref →
        c.historyNumbers = (w.runFamily.runData S).c.historyNumbers →
        (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r S.cubeSystem.L) =
          ⟨(w.runFamily.runData S).c.r, (w.runFamily.runData S).c.minimiser⟩ →
      ∀ {Pp : PairSpaceParams N S.cubeSystem G} {ref : ℕ → ℝ} {der rel},
        Pp.HasNumbers P₀ βd Br mc →
      ∀ {n : ℕ} {ϱ : Density S.cubeSystem G n},
        ϱ.IsDensity c (DensitySpaces.core Pp ref der rel) →
        ϱ.couplings.HasReferenceCoefficients c K.refCoeff (S.cubeSystem.size / 2) n →
      ∀ i, (ϱ.term i).label.Separated → ∀ {f : (ϱ.term i).ComponentForm}, f.StateLocal →
        (ϱ.term i).HasAxialBackground c c.𝔱 →
      ∀ β' ∈ Set.Ioc 0 βd,
        (ϱ.term i).HasLocalRegularValues c ϱ.couplings (B β') β' ∧
        (ϱ.term i).HasRegularValues c ϱ.couplings (E β') β' ∧
        (ϱ.term i).HasFirstRegularCost c ϱ.couplings (E β') β' := by
  by_cases hL : 49 ≤ L
  swap
  · exact ⟨default, .of_forall fun P ↦ absurd P.fortyNine_le_L hL⟩
  obtain ⟨m₀, hlocal⟩ := exists_hasLocalRegularValues_of_isDensity hsimple hL
  refine ⟨default, ?_⟩
  filter_upwards [ZeroCouplingSetting.eventually_le_blockExp fun _ ↦ m₀]
    with P hm₀ T C _ eMc O Hc K hc _ P₀ hP₀ βd Br hd mc
  obtain ⟨η, B, hη, hB, hlocal⟩ := hlocal hP₀ hd Br mc hm₀ K hc.polarisationKappa_le_κ
  obtain ⟨b, -, hb⟩ := exists_forall_abs_firstCoeff_le P.twentyEight_le_L hP₀ hd Br mc P.e K
    hc.polarisationKappa_le_κ
  have hκ : kappaC < K.κ := lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2))
    hc.two_pow_nine_mul_add_two_le_κ
  set E := fun β' ↦ max 1 (regularTailBound L K.terms.E₀ K.κ + B β' + B β')
  have hE (β') : 1 ≤ E β' := le_max_left _ _
  refine ⟨B, E, hB, hE, ?_⟩
  filter_upwards [C.eventually_cascadeThreshold_ref ((eventually_le_nhds P.K.a₁v_pos).and
      (eventually_const_mul_le_nhds_zero P.K.B₃ hη)),
    C.eventually_norm_firstRegularPart_le_of_layerPlaquettesLE P Hc b one_pos]
    with γ hδ hcost w hw
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  specialize hδ hγ
  specialize hcost hγ
  rw [← hPC] at hδ hcost
  intro S hS c hcK hh hm Pp ref der rel hp n ϱ hϱ href i hs f hf hax β' hβ'
  have he : S.cubeSystem.eM = P.e := by
    rw [S.cubeSystem_eM, w.isWLConstruction.e_eq]
  have hpre := (w.hasPreCouplingNumbers S).toHasPreCouplingNumbers.of_historyNumbers_eq hh hm
  have hK := MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr c.hG)
    hpre.minimiser_eq P.isMinimalOrbit c.hr
  have ha : w.PC.admissibleConstants.cascadeThreshold L S.ref n ≤ c.a₁v :=
    (hδ S n).1.trans_eq hpre.a₁v_eq.symm
  have hbg := fun hn y hy hχ ↦ w.background_bounds_of_historyNumbers_eq hh hK hf
    (hϱ.term i).hasHistories hax hn ha (y := y) hy hχ
  -- Bound the local part and add the far domains.
  have hl := hlocal S hS he hcK hK hp hϱ href i hs (fun hn y hy hχ ↦
    regularFields_mono (by rw [hpre.B₃_eq]; exact (hδ S n).2) (hbg hn y hy hχ).1) β' hβ'
  have hv := hϱ.hasRegularValues_of_hasLocalRegularValues hs (hcK.κ_eq ▸ hκ)
    (hcK.E₀_eq ▸ K.terms.E₀_pos.le) (hB β') (hβ'.2.trans (hd.trans P₀.βb_lt_one.le)) hl
  rw [hcK.E₀_eq, hcK.κ_eq] at hv
  have hval := hv.mono (le_max_right 1 _)
  refine ⟨hl, hval, ?_⟩
  -- Pay the cutoff correction with the same constant.
  intro y hy hχ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [TermAction.firstRegularPart]
  have hβ := hb S.cubeSystem rfl he c S.ref hcK hK Pp ref der rel hp ϱ _ (by positivity)
    (ϱ.term i).label.ord_le hϱ href
  have hU := (hbg hn y hy hχ).2
  rw [hw.Hc_eq] at hU
  exact hcost S (hE β') hβ'.1 (ϱ.term i).formation.isNested (hϱ.term i).cutoff hβ hU
    (hval y hy hχ)

/-- On every selected Core run the first family satisfies the local estimates, the first
bound of [WL] `eq:balaban-theorem-two` and the summed estimate for `eq:term-majorant`.
The constants depend only on the construction and the numbers of the pair spaces. In
particular they are chosen before the component estimates use `F.E₁` and `F.β'`. Existence
of the run is assumed here (expected from [WL] `thm:densities`(ii)). -/
theorem exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun
    (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
      ∀ βd Br : ℝ, βd ≤ P₀.βb →
      ∃ B E : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧ (∀ β', 1 ≤ E β') ∧
      ∀ F : CoreRunNumbers G L, F.P₀ = P₀ → F.βd = βd → F.Br = Br →
      ∀ Q, P.ForallWLConstructionsBelow T C eMc O Hc Q fun w ↦
        ∀ S : w.PC.TubeSetting, S.Admits →
        ∀ {β₁ βc x} {R : S.HistoryRun G},
          S.IsHistoryCoreRun (w.runFamily.runData S) K F β₁ βc x R →
        ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 F.βd,
          ((R.density n hn).density.term i).HasLocalRegularValues R.Φ.c
            (R.density n hn).density.couplings (B β') β' ∧
          ((R.density n hn).density.term i).HasRegularValues R.Φ.c
            (R.density n hn).density.couplings (E β') β' ∧
          ((R.density n hn).density.term i).HasFirstRegularCost R.Φ.c
            (R.density n hn).density.couplings (E β') β' := by
  refine (exists_eventually_hasRegularValues_and_firstRegularCost_of_isDensity G hsimple L).mono ?_
  intro P T C eMc O Hc K _ h P₀ hP₀ βd Br hd
  obtain ⟨B, E, hB, hE, h⟩ := h P₀ hP₀ βd Br hd eMc
  refine ⟨B, E, hB, hE, ?_⟩
  rintro F rfl rfl rfl Q
  refine ⟨.const 1 one_pos, ?_⟩
  filter_upwards [h] with γ hγ w hw _ _ S hS β₁ βc x R hR n hn i
  have hp := hR.hasNumbers
  rw [(w.hasPreCouplingNumbers S).eMc_eq, hw.eMc_eq] at hp
  have hD := R.isConstructed n hn
  exact hγ w hw S hS hR.isConstructionConstants hR.hasNumbersOf.historyNumbers_eq
    hR.hasNumbersOf.minimiser_eq hp (hR.isDensity n hn) (hR.hasReferenceCoefficients n hn)
    i (R.run.separated_after n hn i) (hD.stateLocal i) (hD.isStepDensity.axial i)

end CoreLean.WilsonLoop
