module

public import CoreLean.WilsonLoop.Core.RegularValues
public import CoreLean.WilsonLoop.Core.SmoothPair
public import CoreLean.WilsonLoop.Proof.CellSmooth
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.RegularCellDomains
public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.RunLabels

/-!
# The values of the regular sums of the densities of a construction — Core `eq:theorem-two`

Core `thm:inductive`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`, proved in
`sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`) bounds the sums of the
first family of regular terms of the densities, less the counterterm, by the numbers of the points
of the layers (`Core/RegularValues.lean`).  This file states it for the densities of the histories
of a construction of [WL], from the property that they are densities
(`ParameterConstants.TubeSetting.IsHistoryDensities`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasRegularValues`: the bound for all densities of the
  histories of a construction, with given numbers of the spaces of pairs.

## Main statements

* `exists_eventually_hasRegularValues`: **Core `eq:theorem-two`** for the constructions with given
  constants, with a number `E₁(β')` uniform in the torus. Reduced to the local estimates
  `exists_eventually_hasLocalRegularValues`.

## Implementation notes

* **The numbers of the spaces of pairs.**  The regular terms are holomorphic on the spaces
  `𝔘^c_j`, which read the constants of the derived configurations, `β_d`, `B_r` and `M_c`.  They
  are constants of the construction in the Core, so `E₁` may depend on them, and they are fixed
  before it (`PairSpaceParams.HasNumbers`).  The property `WLConstruction.HasDensities` gives the
  spaces for each tube setting separately, without a relation between their numbers and without
  `DerivedConstants.Good`; so the bound with a uniform `E₁` applies to the densities of
  `HasDensities` only once these numbers are fixed there (ledger #89).

## References

* Core `thm:inductive`(iii), `eq:theorem-two`, `sec:regular-values`; [WL] `thm:densities`(iii),
  `eq:balaban-theorem-two`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

variable {N : ℕ}

/-- **The densities of the histories of a construction have the bound `eq:theorem-two`** (Core
`thm:inductive`(iii); [WL] `eq:balaban-theorem-two`), with the constants `K`, the numbers `P₀`,
`β_d`, `B_r`, `M_c = L^{mc}` of the spaces of pairs and the function `E₁`: on every tube setting on
a torus which admits the steps, for all spaces of the Core with these numbers, every history of the
tube and all shared data with which its densities `ϱ_n`, `n ≤ k`, are densities, with the reference
length of half the side (`TubeSetting.IsHistoryDensities`), every term of every `ϱ_n` has the bound
(`CoreTerm.HasRegularValues`) with the number `E₁(β')` for every exponent `β' ∈ (0, β_d]`. -/
def ZeroCouplingSetting.WLConstruction.HasRegularValues {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {L : ℕ} [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (K : DensityConstructionConstants) {hG : G.LieInput}
    (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) (E₁ : ℝ → ℝ) : Prop :=
  ∀ S : w.PC.TubeSetting, S.Admits → ∀ (Pp : PairSpaceParams N S.cubeSystem G)
    (derived : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → PairSets N (S.cubeSystem.pi j hj))
    (families : (j : ℕ) → (hj : j ≤ S.cubeSystem.k) → (X : Finset (S.cubeSystem.pi j hj).Idx) →
      Set (PolydiscFamily (PairOn N ((S.cubeSystem.pi j hj).unionSites X))))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site S.cubeSystem.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site S.cubeSystem.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N S.cubeSystem.size)))),
    Pp.HasNumbers P₀ βd Br mc →
    ∀ (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities (w.runFamily.runData S)
        (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
        (S.cubeSystem.size / 2) β₁ βc x D →
      ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
        ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i).HasRegularValues
          (w.runFamily.runData S).c D (E₁ β') β'

/-- The two local estimates for a cell (Core `sec:regular-values`): at the first two layers
bound its base point actions. At subsequent layers use the gauge and the reading of
`lem:cell-smooth` with the same bound `R`. -/
def RegularFamily.HasLocalCellBound {C : CubeSystem} {n j : ℕ} {hj : j ≤ C.k} {G : GaugeGroup N}
    (E : RegularFamily N (C.pi j hj) (C.cells j hj)) (a : ℝ) (hG : G.LieInput) (β : ℝ)
    (ℓ : Label C n) (b : (C.pi j hj).Idx) (U : Config N C.size) (R : ℝ) : Prop :=
  (ℓ.cellLayer hj b < j + 2 →
    ‖(β : ℂ) * ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites b),
      weightedAction ((C.cells j hj).hat z) U‖ ≤ R) ∧
  (j + 2 ≤ ℓ.cellLayer hj b → ∃ u : Site C.size → G.carrier,
    (∀ X ∈ Cubes.domains (C.pi j hj).num, ∀ hX : (C.pi j hj).unionSites X ⊆ ℓ.cellCube hj b,
      ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X),
        E X (((PairOn.ofCurrent a hG (ℓ.cellCube hj b) U).gauge fun x ↦ u x).interiorPart.restrict
          hX) z = E X (PairOn.ofCurrent a hG _ U) z) ∧
    ‖E.nearCellSum β b (ℓ.cellReach hj b) (PairOn.ofCurrent a hG (ℓ.cellCube hj b) U) u‖ ≤ R)

/-- Both readings bound the local part of the cell sum (Core `eq:cell-smooth`). -/
theorem RegularFamily.HasLocalCellBound.norm_localCellSum_le {C : CubeSystem} {n j : ℕ}
    {hj : j ≤ C.k} {G : GaugeGroup N} {E : RegularFamily N (C.pi j hj) (C.cells j hj)}
    {a β R : ℝ} {hG : G.LieInput} {ℓ : Label C n} {b : (C.pi j hj).Idx} {U : Config N C.size}
    (h : E.HasLocalCellBound a hG β ℓ b U R) : ‖E.localCellSum a hG β ℓ b U‖ ≤ R := by
  rcases lt_or_ge (ℓ.cellLayer hj b) (j + 2) with hb | hb
  · rw [localCellSum_of_lt hb, norm_neg]
    exact h.1 hb
  · obtain ⟨u, he, hu⟩ := h.2 hb
    rwa [localCellSum_eq_nearCellSum hb u he]

/-- The estimates still needed at the backgrounds of a term (Core `eq:theorem-two`):
the boundary action and each local sum, before adding the far domains. -/
def CoreTerm.HasLocalRegularValues {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] (t : CoreTerm C G n) (c : DensityConstants C G)
    (D : DensityCouplings N C) (B β' : ℝ) : Prop :=
  ∀ x ∈ t.history, t.testFunction c x ≠ 0 →
    D.HasBoundaryActionBound t.label (t.backgroundConfig x) B ∧
      ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → ∀ b ∈ (C.pi j hj).inner (t.label.innerΛ j hj),
        (D.E j hj).HasLocalCellBound (C.spacing 0) c.hG (D.β j) t.label b (t.backgroundConfig x)
          (B * (C.M : ℝ) ^ 4 * ((C.L : ℝ) ^ (t.label.cellLayer hj b - j))⁻¹ ^ (4 + β'))

/-- **The local bounds in Core `sec:regular-values`**, uniform over the same histories and
spaces as `eq:theorem-two`. This requires the plaquette and coefficient estimates for the
boundary and the first two layers, and the smooth gauge and covariance for the near sum
(`prop:history-regular`(ii), `thm:minimiser`(iv), `def:regular-terms`(iv), `lem:cell-smooth`).
The extra factor `M⁴` of `lem:cell-smooth` is absorbed in `B`, chosen after the block size. -/
theorem exists_eventually_hasLocalRegularValues (G : GaugeGroup N) [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ B : ℝ → ℝ, (∀ β', 0 ≤ B β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (fun w ↦ ∀ S : w.PC.TubeSetting, S.Admits →
              ∀ (Pp : PairSpaceParams N S.cubeSystem G) derived families relicFamilies,
              Pp.HasNumbers P₀ βd Br eMc →
              ∀ β₁ βc x, S.tube.IsHistory S.K S.k x → ∀ D : DensityCouplings N S.cubeSystem,
                S.IsHistoryDensities (w.runFamily.runData S)
                  (DensitySpaces.core Pp S.ref derived families relicFamilies) K.refCoeff
                  (S.cubeSystem.size / 2) β₁ βc x D →
                ∀ n (hn : n ≤ S.k) i, ∀ β' ∈ Set.Ioc 0 βd,
                  CoreTerm.HasLocalRegularValues
                    ((S.historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn).term i)
                    (w.runFamily.runData S).c D (B β') β') := by
  -- Apply the near sum to the smooth gauge of the background with covariance from the step.
  have _ := @exists_norm_nearCellSum_le
  have _ := @Density.IsStepFamilies.isCovariantFamily
  have _ := @isSmoothPair_ofCurrent
  sorry

/-- **Core `eq:theorem-two`: the values of the regular sums** (Core `thm:inductive`(iii) for the
first family, `sec:regular-values`; [WL] `thm:densities`(iii), `eq:balaban-theorem-two`).  For a
simple group there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it and all numbers of the spaces of pairs, with the block size `M_c = L^{eMc}` of the
construction, with good constants of the derived configurations (upstream's `DerivedConstants.Good`)
and `β_d ≤ β_b` for the exponent `β_b` of `thm:background-field` (the Core has `β_b = ½(1 + β_d)`),
there is a function `E₁ ≥ 0` of the exponent `β'` such that for all small `γ` the densities of the
histories of every construction with these constants have the bound
`ZeroCouplingSetting.WLConstruction.HasRegularValues`.  The numbers `E₁(β')` depend on the constants
and on `β'` only, not on `γ`, the torus, the tube, the history, the order or the term.

*The proof of the Core.*  The background of a term is regular in the layers with small constants
(`prop:history-regular`(ii)), so in a cube of the scale of a layer `i > j` it is, in a gauge, the
exponential of a small field with a Hölder bound of its gradient (`thm:minimiser`(iv)).  In the
unit `a_j` this field is small like `L^{−(i−j)}`, and the terms of the small domains, which are
holomorphic on the spaces `𝔘^c_j`, have at it the second-order expansion of `lem:cell-smooth`,
whose quadratic part is cancelled by the counterterm `β_j A` (`lem:cell-energy`; `β_j` is a
coefficient of the family with the reference length `ℓ_r`).  The remainder is
`O(L^{−(4+β')(i−j)})` for each of the `L^{4(i−j)}` points of `T^{(j)}` in a cell of the layer `i`.
The large domains are exponentially small in `L^{i−j}`.

*What it uses of the hypotheses.*  Of the property that the densities are densities: that the first
family is one of regular terms, its coefficients, and that the backgrounds are minimal; the
regularity of the data comes from the run (`WLConstruction.hasPlaquetteHistories`).  The step
`lem:cell-energy` needs also the covariance of the sum of the family under the isometries of
`T^{(j)}` (`def:regular-terms`(iv)), which `IsRegular` does not contain (ledger #85).  At the
minimal configurations of the torus it is to come from `Density.IsStepFamilies.torusTotal_eq` and
the covariance of the step functional, which is proved for the functionals of order zero
(`levelFunction_comp_latticeSymm`) and not yet for `torusLevelFunctional`. -/
theorem exists_eventually_hasRegularValues (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good →
        ∀ βd Br : ℝ, βd ≤ P₀.βb → ∃ E₁ : ℝ → ℝ, (∀ β', 0 ≤ E₁ β') ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ ∀ S, (w.runFamily.runData S).c.IsConstructionConstants K S.ref)
            (·.HasRegularValues K P₀ βd Br eMc E₁) := by
  have := hsimple.neZero
  refine (exists_eventually_hasLocalRegularValues G hsimple L).mono ?_
  intro P T C eMc O Hc K hc h P₀ hP₀ βd Br hd
  obtain ⟨B, hB, hlocal⟩ := h P₀ hP₀ βd Br hd
  have hκ : kappaC < K.κ := lt_of_lt_of_le (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < 2))
    hc.two_pow_nine_mul_add_two_le_κ
  have ht := regularTailBound_nonneg L K.terms.E₀_pos.le hκ
  refine ⟨fun β' ↦ regularTailBound L K.terms.E₀ K.κ + B β' + B β',
    fun β' ↦ add_nonneg (add_nonneg ht (hB β')) (hB β'), hlocal.mono ?_⟩
  intro w hw hw' S hS Pp derived families relicFamilies hp β₁ βc x hx D hD n hn i β' hβ y hy hχ
  obtain ⟨hr, hl⟩ := hw' S hS Pp derived families relicFamilies hp β₁ βc x hx D hD n hn i β' hβ
    y hy hχ
  have hs := (S.isSpaced_label_historyDensity (w.runFamily.runData S) (β₁ + βc) x n hn i).separated
  have hβ' := hβ.2.trans (hp.βd_eq ▸ Pp.βd_lt_one.le)
  refine DensityCouplings.hasRegularValues_of_cellSum hs hβ' (add_nonneg ht (hB β')) (hB β') hr ?_
  intro j hj hj₁ l hjl hln b hb
  have hjn := hjl.trans hln
  have hreg := (hD.isDensity n hn).regular j hj hj₁ hjn
  rw [(hw S).E₀_eq, (hw S).κ_eq] at hreg
  have he := Label.cellLayer_eq_of_mem_inner hln hb
  have hcell := (hl j hj hj₁ hjn b
    (CubeGrid.inner_mono (layerOf_subset _ _ _ _) hb)).norm_localCellSum_le
  rw [he] at hcell
  refine hreg.norm_cellSum_sub_le hκ K.terms.E₀_pos.le ?_ hβ' he hcell
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj₁)
  intro X hX hΛ V hV
  exact (((hD.isDensity n hn).term i).backgroundIn y hy hχ |>.regular
    ⟨j, hjn⟩ X hX hΛ V hV).1

end WilsonLoop

end CoreLean
