module

public import CoreLean.WilsonLoop.Core.BareDensity
public import CoreLean.WilsonLoop.Core.ComponentMassLocal
public import CoreLean.WilsonLoop.Core.LumpedTermParts
public import CoreLean.WilsonLoop.Core.StepComponentAction
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical

/-!
# The action and the relic terms of a term of a density — Core `def:component-factor`

At a field of a term of a density at which the integrand does not vanish, the density of the
measure of the term times the exponential of minus the action and of the relic terms is at most the
product over the components `X` of `Z_n` of the functions under the integrals `𝔗_n(X)`. This is the
pointwise form of the remark after Core `def:component-factor`, which [WL] uses in the upper bound
of `prop:large-field-weight`.

## Main statements

* `CoreTerm.HasAxialBackground.backgroundField_mem_componentConfigs`: the background of a term
  belongs to the set `𝒦_X` of each component `X` (Core `lem:component-factor-monotone`(i), for the
  label of the term itself).
* `Label.sum_regionAction_largeComponents_le`: the actions of the plaquettes of the components add
  up to at most the action of the torus.
* `Label.sum_relics_largeComponents`: every relic region lies in exactly one component.
* `CoreTerm.IsDensityTerm.exp_re_relicPart_le_prod`: the exponential of the relic terms is at most
  the product of their numbers `e^Ĉ` over the components.
* `CoreTerm.IsDensityTerm.weightAt_mul_exp_le_prod_massDensity`: the bound of the title.

## Implementation notes

The sequence of domains of a label has the separation `27` and the block size `M ≥ M_c`, and `W⁺` is
a support of it with the numbers of the minimiser. So the label and `W⁺` themselves serve as the
sequence and the support in the definition of `𝒦_X`, and no localisation is needed. The data are
asked to be regular with two constants: `a`, that of `𝒦_X` (the `2a_⋆` of the Core), and `a^v_1`, at
which `thm:minimiser` applies. So nothing relates `a` to `a^v_1`. Both are asked at the orders
`n ≥ 1` only: a term of the order `0` has no components.

## References

* Core `def:component-factor` and the remark after it, `lem:component-factor-monotone`(i),
  `def:density`, `prop:history-regular`(i), `thm:minimiser`.
* [WL] `prop:large-field-weight`, `eq:term-majorant`.
-/

@[expose] public section

open Finset

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

namespace Label

variable (ℓ : Label C n)

/-- **Every relic region lies in exactly one component of `Z_n`** (Core `def:label`): a sum over the
relic regions of a label is the sum over the components of the sums over the relic regions in
them. -/
theorem sum_relics_largeComponents {M : Type*} [AddCommMonoid M] (F : ℓ.relics → M) :
    ∑ r, F r = ∑ X : ℓ.largeComponents,
      ∑ r with r.1.2 ⊆ (C.pi n ℓ.ord_le).unionSites X.1, F r := by
  classical
  have hne (r : ℓ.relics) : r.1.2.Nonempty := (ℓ.relic_box r.1 r.2).nonempty
  rw [← sum_biUnion]
  · refine sum_congr (Finset.ext fun r ↦ ⟨fun _ ↦ ?_, fun _ ↦ mem_univ _⟩) fun _ _ ↦ rfl
    obtain ⟨x, hx⟩ := hne r
    have hZ : r.1.2 ⊆ ℓ.Z n := (ℓ.relic_subset_Z r.2).trans (ℓ.Z_mono (ℓ.relic_scale r.1 r.2).2)
    refine mem_biUnion.2 ⟨⟨_, compAt_mem_largeComponents (hZ hx)⟩, mem_univ _,
      mem_filter.2 ⟨mem_univ _, fun y hy ↦ ?_⟩⟩
    have hc := compAt_eq_of_isDinfPreconnected (ℓ.relic_box r.1 r.2).isDinfPreconnected hZ hx hy
    have hy' := mem_unionSites_compAt (hZ hy)
    rwa [hc] at hy'
  · refine fun X _ Y _ hXY ↦ disjoint_left.2 fun r hr hr' ↦ ?_
    obtain ⟨x, hx⟩ := hne r
    exact hXY (Subtype.ext (eq_of_mem_unionSites_of_mem_largeComponents X.2 Y.2
      ((mem_filter.1 hr).2 hx) ((mem_filter.1 hr').2 hx)))

variable [NeZero N]

/-- **The actions of the components add up to at most the action** (Core, the remark after
`def:component-factor`: "the action is nonnegative"), for a nonnegative coupling function: the sets
of the plaquettes of different components of `Z_n` are disjoint. -/
theorem sum_regionAction_largeComponents_le {w : Site C.size → ℝ} (hw : ∀ x, 0 ≤ w x)
    {U : Config N C.size} (hU : U.IsGaugeField) :
    ∑ X : ℓ.largeComponents, regionAction w (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X.1)) U ≤
      (weightedAction w U).re := by
  classical
  rw [← regionAction_plaquettesIn_univ, ← regionAction_biUnion]
  · exact regionAction_le_of_subset (biUnion_subset.2 fun X _ ↦ plaquettesIn_mono (subset_univ _))
      (fun p _ ↦ hw p.1) hU
  · refine fun X _ Y _ hXY ↦ disjoint_left.2 fun p hp hp' ↦ hXY (Subtype.ext ?_)
    exact eq_of_mem_unionSites_of_mem_largeComponents X.2 Y.2
      ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self p.1 p.2.1 p.2.2))
      ((mem_plaquettesIn.1 hp').2 (mem_plaqCorners_self p.1 p.2.1 p.2.2))

end Label

variable [NeZero N] [CompactSpace G.carrier]

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {Sp : DensitySpaces N C}

/-- **The background of a term belongs to the set `𝒦_X` of each of its components** (Core
`lem:component-factor-monotone`(i), for the label of the term itself): where `thm:minimiser` holds
at the numbers of the density and the data are regular on `W⁺` with the constants `a` and `a^v_1`,
at the fields of the history set at which `χ_n(Ω_n)` does not vanish. The sequence is that of the
label and the support is `W⁺`. -/
theorem HasAxialBackground.backgroundField_mem_componentConfigs (h : t.HasAxialBackground c c.𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) {a : ℝ}
    (hreg : 1 ≤ n → t.DataRegular c a) (hreg₁ : 1 ≤ n → t.DataRegular c c.a₁v)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents) :
    t.backgroundField x ∈ t.label.componentConfigs X c heM₁ a (t.data x) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [t.label.largeComponents_eq_empty_of_Z_eq_empty t.label.Z_zero] at hX
      exact absurd hX (notMem_empty _)
    · exact hn
  obtain ⟨W, hW⟩ := c.isOfMinimiser_boundaryParams.exists_support_toDomainSeq_eq_supportPlus t.label
  have H := c.isOfMinimiser_boundaryParams.minimiserHyp hK c.boundaryParams.eMc_le_eM
    t.label.toDomainSeq W
  rw [hW] at H
  have hdata := hreg hn x hx hχ
  have hmin := (h.minimalOrbit_and_isMinimal_background hK hn (hreg₁ hn) hx hχ).2
  have hax : t.label.toDomainSeq.IsAxialGaugeOn t.label.supportPlus c.𝔱 c.hr (t.data x)
      (t.background x) := by
    rw [h.background_eq_axialMinimiser H.containsLayerBlocks H.minimalOrbit hn x]
    exact H.toMinimiserUniquenessHyp.isAxialGaugeOn_axialMinimiser c.𝔱
      (hreg₁ hn x hx hχ)
  rw [t.backgroundField_eq]
  generalize t.background x = U at hmin hax
  revert U
  rw [← hW] at hdata ⊢
  exact fun U hmin hax ↦ Label.mem_componentConfigs c.boundaryParams.eMc_le_eM W
    (hW ▸ inter_subset_right) (.refl _ _) hdata (fun _ _ _ _ ↦ rfl) hmin hax

/-- **The relic terms of a term of a density are at most the numbers `Ĉ` of its components** (Core
`def:component-factor`): at a field of the history set at which `χ_n(Ω_n)` does not vanish, the
arguments of the relic terms at the background are real and lie in their domains (`def:density`(v)),
and every relic region lies in one component. -/
theorem IsDensityTerm.exp_re_relicPart_le_prod (ht : t.IsDensityTerm c D Sp)
    (f : t.ComponentForm) {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    ENNReal.ofReal (Real.exp (t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
        (t.fluct x) (t.pending x) (t.boundaryField x)).re) ≤
      ∏ X : t.label.largeComponents, ∏ r ∈ t.relicsIn X.1,
        t.relicSup Sp f X r ((f.split x).2 X) := by
  classical
  have hsum : t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x)
      (t.fluct x) (t.pending x) (t.boundaryField x) =
      ∑ X : t.label.largeComponents, t.action.relicPartIn t.label (C.spacing 0) c.hG
        ((C.pi n t.label.ord_le).unionSites X.1) (t.backgroundConfig x) (t.fluct x) (t.pending x)
        (t.boundaryField x) :=
    t.label.sum_relics_largeComponents _
  rw [hsum, Complex.re_sum, Real.exp_sum,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  refine prod_le_prod fun X _ ↦ exp_re_relicPartIn_le X hx fun r hr _ ↦ ?_
  exact ⟨(ht.backgroundIn x hx hχ).relic r hr, rfl, .inl
    ⟨PairOn.isReal_ofCurrent c.hG (Complex.ofReal_im _) (t.isGField_backgroundConfig x),
      ht.fluct_mem x hx, fun _ ↦ G.carrier.one_mem, fun _ ↦ ht.boundaryField_mem x hx _⟩⟩

/-- **The action and the relic terms with the densities of the components** (Core, the remark after
`def:component-factor`; [WL] the upper bound of `prop:large-field-weight`): at a field of the
history set of a term of a density at which `χ_n(Ω_n)` does not vanish, the density of the measure
of the term times `exp(-A(g_n(·)⁻², U_n) + Re 𝖢)` is at most the product over the components `X` of
the functions under the integrals `𝔗_n(X)`. The data are regular with the constant `a` of the sets
`𝒦_X` and with `a^v_1`. For a term without large fields the product is `1`. -/
theorem IsDensityTerm.weightAt_mul_exp_le_prod_massDensity (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c c.𝔱) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG)
    (f : t.ComponentForm) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) {a : ℝ}
    (hreg : 1 ≤ n → t.DataRegular c a) (hreg₁ : 1 ≤ n → t.DataRegular c c.a₁v)
    (g : ℕ → ℝ) {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    (f.weightAt x : ℝ≥0∞) * ENNReal.ofReal (Real.exp
        (-(weightedAction (invCouplingSq g t.action.cutoff n) (t.backgroundConfig x)).re +
          (t.action.relicPart t.label (C.spacing 0) c.hG (t.backgroundConfig x) (t.fluct x)
            (t.pending x) (t.boundaryField x)).re)) ≤
      ∏ X : t.label.largeComponents,
        t.massDensity c Sp f heM₁ a g X x ((f.split x).2 X) := by
  have hw (z : Site C.size) : 0 ≤ invCouplingSq g t.action.cutoff n z :=
    t.formation.isNested.invCouplingSq_nonneg ht.cutoff g z le_rfl
  have hact := t.label.sum_regionAction_largeComponents_le hw
    (GField.isGaugeField_toConfig (t.backgroundField x))
  -- The tests near every component do not vanish.
  have htest (X : t.label.largeComponents) : c.historyTests.regionTest n t.label.ord_le
      (t.label.densityTestRegion ∩ t.label.testNbhd X.1) (t.toBlock x) ≠ 0 :=
    c.historyTests.regionTest_ne_zero_of_inner_subset (CubeGrid.inner_mono inter_subset_left)
      (fun _ _ _ _ ↦ rfl) hχ
  -- The number `a_X` is at most the action of the plaquettes of `X` at the background.
  have hexp (X : t.label.largeComponents) : ENNReal.ofReal (Real.exp
      (-regionAction (invCouplingSq g t.action.cutoff n)
        (plaquettesIn ((C.pi n t.label.ord_le).unionSites X.1)) (t.backgroundField x).toConfig)) ≤
      EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent X.1 c heM₁ a
        (invCouplingSq g t.action.cutoff n) (t.data x)))) := by
    have hX := Label.componentFactorExponent_le (w := invCouplingSq g t.action.cutoff n)
      (hax.backgroundField_mem_componentConfigs hK heM₁ hreg hreg₁ hx hχ X.2)
    rw [← EReal.exp_coe, EReal.coe_neg]
    refine EReal.exp_monotone (EReal.neg_le_neg_iff.2
      ((EReal.coe_ennreal_le_coe_ennreal_iff.2 hX).trans_eq ?_))
    rw [EReal.coe_ennreal_ofReal, max_eq_left]
    exact regionAction_nonneg (fun p _ ↦ hw p.1) (GField.isGaugeField_toConfig _)
  have hprod (X : t.label.largeComponents) : t.massDensity c Sp f heM₁ a g X x ((f.split x).2 X) =
      EReal.exp (-(ENNReal.toEReal (t.label.componentFactorExponent X.1 c heM₁ a
        (invCouplingSq g t.action.cutoff n) (t.data x)))) *
      (f.weight X (t.toBlock x) ((f.split x).2 X) *
        ∏ r ∈ t.relicsIn X.1, t.relicSup Sp f X r ((f.split x).2 X)) := by
    rw [massDensity_eq, bareDensity_split, testedWeight, f.replace_self, ite_eq_right (htest X)]
  simp_rw [hprod, prod_mul_distrib]
  rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_left_comm]
  refine mul_le_mul' ?_ (mul_le_mul' (le_of_eq ?_) (ht.exp_re_relicPart_le_prod f hx hχ))
  · refine le_trans ?_ (prod_le_prod fun X _ ↦ hexp X)
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← Real.exp_sum,
      sum_neg_distrib]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg hact))
  · exact map_prod ENNReal.ofNNRealHom _ _

end CoreTerm

end CoreLean.WilsonLoop

end

end
