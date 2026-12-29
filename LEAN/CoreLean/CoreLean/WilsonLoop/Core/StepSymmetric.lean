module

public import CoreLean.WilsonLoop.Core.TrivialReads
public import CoreLean.WilsonLoop.Core.TrivialSumInvariance

@[expose] public section

/-!
# Densities which are invariant under the isometries of the grids

Core (`BALABAN_CORE.tex`), `lem:collected-terms`(iii), and the isometry argument in the proof of `thm:r-operation`. A density of the class of `thm:step-density` is *invariant* if it has a term
without large-field regions, the measures of these terms are invariant under the isometries of the torus which preserve the grid `𝗋_n`, and the sums of the `𝐑`-terms of every scale are invariant
under the isometries which preserve the grid of the scale, at the minimal configurations for small data.

* `StepFrame.IsSymmetric`: the invariant densities.
* `isSymmetric_initial`: the density `ϱ₀` is invariant.
* `StepFrame.IsSymmetric.collectedCovariant`: the sums of the collected terms at the next scale are invariant under all isometries of its lattice.
* `StepWorld.isSymmetricSum_last`: **the induction**: if the measures and the earlier sums are invariant, so is the sum of the last scale.
* `StepFrame.HasStepWith`, `StepFrame.HasStep`: the conclusion of the step, for invariant densities, with given new families, and with some.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal PairConcrete RetainedSmallField SequenceOperators
open Cubes CubeGrid Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace RTermFamily

/-- **The sum of the `𝐑`-terms of a family** over the domains, at a configuration. -/
def total {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) (hG : G.LieInput) (U : Config N C.size) : ℂ :=
  ∑ X ∈ domains (C.pi j hj).num, R X (PairOn.ofCurrent (C.spacing 0) hG (R.sites X) U)

end RTermFamily

namespace StepFrame

/-- **The sum of the `𝐑`-terms of the scale `j` is invariant** under the isometries of the torus which preserve the grid `𝗋_j`, at the minimal configurations for small data. -/
def IsSymmetricSum (Φ : StepFrame C G) {j : ℕ} (hj : j ≤ C.k) (R : RTermFamily N (C.pi j hj)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (r : TorusIsometry C.seqDom j) (U U' : Config N C.size), IsGridIsometry hj r →
    IsSmallMinimal C.seqDom Φ.c.hG j hj Φ.c.a₀v ε (U.cast C.size_eq_N0) → U'.cast C.size_eq_N0 = isometryConfig C.seqDom r (U.cast C.size_eq_N0) →
      R.total Φ.c.hG U' = R.total Φ.c.hG U

/-- **The invariant densities** (see the module documentation). -/
structure IsSymmetric (Φ : StepFrame C G) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n) : Prop where
  exists_trivial : ∃ ℓ, (ϱ.term ℓ).label.NoLargeFields
  measure : ∀ ℓ, (ϱ.term ℓ).label.NoLargeFields → (ϱ.term ℓ).IsSymmetric
  sums : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsSymmetricSum hj (Rf j hj)

end StepFrame

/-- **The initial density is invariant.** -/
theorem isSymmetric_initial (Φ : StepFrame C G) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Φ.IsSymmetric Rf (Density.initial (C := C) (G := G) Φ.s.g) where
  exists_trivial := ⟨PUnit.unit, rfl⟩
  measure := fun _ _ g _ => by
    have hg := g.measurePreserving_pullback (G := G)
    have hw : ∀ V, Density.initialWeight (C := C) (G := G) (Φ.s.g 0) (g.pullback V) = Density.initialWeight (Φ.s.g 0) V := fun V => by
      have h1 : ∀ V : GField G (C.cellNum 0), weightedAction (fun _ => (Φ.s.g 0 ^ 2)⁻¹) (V.cast C.cellNum_zero).toConfig = ((Φ.s.g 0 ^ 2)⁻¹ : ℝ) * action (V.cast C.cellNum_zero).toConfig := fun V => by
        rw [show (fun _ => (Φ.s.g 0 ^ 2)⁻¹ : Site C.size → ℝ) = (Φ.s.g 0 ^ 2)⁻¹ • (1 : Site C.size → ℝ) from funext fun _ => (mul_one _).symm, weightedAction_smul, weightedAction_one]
      rw [Density.initialWeight, Density.initialWeight, h1, h1, LatticeSymm.cast_pullback, LatticeSymm.action_pullback]
    refine MeasureTheory.Measure.ext fun s hs => ?_
    rw [MeasureTheory.Measure.map_apply hg.measurable hs, ExpansionTerm.toMeasure_apply _ (hg.measurable hs), ExpansionTerm.toMeasure_apply _ hs]
    refine Eq.trans (MeasureTheory.lintegral_congr fun V => ?_) (hg.setLIntegral_comp_preimage hs ((ExpansionTerm.measurable_posPart _).coe_nnreal_ennreal))
    exact congrArg (fun z : ℂ => ((z.re.toNNReal : NNReal) : ENNReal)) (hw V).symm
  sums := fun _ _ h1 h0 => absurd (h1.trans h0) (by norm_num)

omit [NeZero N] [CompactSpace G.carrier] in
/-- The pairs of a configuration lie in the domains of the terms if they lie in the domains of the collected family. -/
theorem RTermFamily.mem_domain_of_fullPairs {j : ℕ} {hj : j ≤ C.k} (R : RTermFamily N (C.pi j hj)) {m D : ℕ} (hw : R.width = 0 ∨ R.width ≤ 3 ∧ 2 ≤ D) (h : j + D = m) (hm : m ≤ C.k) {a : ℂ} {hG : G.LieInput}
    {V : Config N C.size} (hV : ∀ X ∈ domains (C.pi m hm).num, PairOn.ofCurrent a hG ((C.pi m hm).unionSites X) V ∈ R.fullPairs ((C.pi m hm).unionSites X)) :
    ∀ X ∈ domains (C.pi j hj).num, PairOn.ofCurrent a hG (R.sites X) V ∈ R.domain X := fun X hX => by
  subst h
  have h1 := hV _ (mem_domains.2 (CubeSystem.IsConn.contractIter hm (mem_domains.1 hX))) X (mem_domains.1 hX) (C.unionSites_enlargeIter_subset_contractIter hw hm X)
  rwa [PairOn.restrict_ofCurrent] at h1

/-- **The sums of the collected terms are invariant** under all isometries of the lattice of the scale at which they are collected (Core, `lem:collected-terms`(iii)): these isometries preserve the
grid `𝗋_j`, because the side of its cubes divides the spacing of the lattice. -/
theorem StepFrame.IsSymmetric.collectedCovariant {ϱ : Density C G n} (𝒲 : StepWorld Φ) (h : Φ.IsStepDensity Rf ϱ) (hs : Φ.IsSymmetric Rf ϱ) {hk : n < C.k} : Φ.CollectedCovariant hk Rf := by
  intro j hj hjD h1
  have hD := Φ.c.collection.two_le_depth (C := C) j
  have hR := h.rFamilies j hj h1 (by omega)
  obtain ⟨ε, hε, H⟩ := hs.sums j hj h1 (by omega)
  have hP := 𝒲.numbers.P_eq
  have h2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have h3 : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  have h4 : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
    rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
    exact 𝒲.βd_le
  have hjn : j ≤ n + 1 := by omega
  obtain ⟨ε', hε', H'⟩ := IsSmallMinimal.exists_earlier G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good C.seqDom Φ.Pd.setting.pair 𝒲.L_eq hP h2 h3 h4 h1 hjn hj hk
    Φ.c.minimiser.a₀v_pos hε
  refine ⟨ε', hε', fun r U U' hU hU' hm hm' => ?_⟩
  rw [RTermFamily.sum_collectedInto _ (hR.bounded.width_eq.imp_right fun h => ⟨h.le, hD⟩), RTermFamily.sum_collectedInto _ (hR.bounded.width_eq.imp_right fun h => ⟨h.le, hD⟩)]
  -- the pairs lie in the domains
  have hmem : ∀ {V : Config N C.size}, (∀ X ∈ domains (C.pi (n + 1) hk).num, PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((C.pi (n + 1) hk).unionSites X) V ∈ (Rf j hj).fullPairs ((C.pi (n + 1) hk).unionSites X)) →
      ∀ X ∈ domains (C.pi j hj).num, PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((Rf j hj).sites X) V ∈ (Rf j hj).domain X := fun {V} hV =>
    (Rf j hj).mem_domain_of_fullPairs (hR.bounded.width_eq.imp_right fun h => ⟨h.le, hD⟩) hjD hk hV
  -- a minimal configuration of the scale `j`
  obtain ⟨U₀, u, hu, hU₀, hUu⟩ := H' _ hU
  obtain ⟨F, hF⟩ : ∃ F : Config N C.size, F.cast C.size_eq_N0 = U₀ := ⟨U₀.cast C.size_eq_N0.symm, Config.cast_cast C.size_eq_N0.symm C.size_eq_N0 U₀⟩
  obtain ⟨u₁, hu₁, hUF⟩ : ∃ u₁ : Site C.size → GLN, (∀ x, u₁ x ∈ G.carrier) ∧ U = F.gauge u₁ := by
    refine ⟨fun x => u (x.cast C.size_eq_N0), fun x => hu _, ?_⟩
    have h4 := config_eq_gauge_of_cast C.size_eq_N0 hUu
    rw [← hF, show (F.cast C.size_eq_N0).cast C.size_eq_N0.symm = F from Config.cast_cast C.size_eq_N0 C.size_eq_N0.symm F] at h4
    exact h4
  obtain ⟨F', u₂, hu₂, hF', hUF'⟩ := exists_isometryConfig_gauge (G := G) hk r hu₁ hUF hU'
  have hG : ∀ {V V₀ : Config N C.size} {w : Site C.size → GLN}, (∀ x, w x ∈ G.carrier) → V = V₀.gauge w → LatticeKappa.IsGField G V₀ →
      (∀ X ∈ domains (C.pi j hj).num, PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((Rf j hj).sites X) V ∈ (Rf j hj).domain X) →
        (Rf j hj).total Φ.c.hG V = (Rf j hj).total Φ.c.hG V₀ := fun {V V₀ w} hw hV hV₀ hm => by
    refine Finset.sum_congr rfl fun X hX => ?_
    have e : PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((Rf j hj).sites X) V = (PairOn.ofCurrent (C.spacing 0) Φ.c.hG ((Rf j hj).sites X) V₀).gauge w := by
      rw [hV, PairOn.ofCurrent_gauge_of_mem_carrier _ Φ.c.hG _ hw]
    have h5 := hR.bounded.gauge_mem X hX _ (hm X hX) w⁻¹ fun x => G.carrier.inv_mem (hw x)
    rw [e] at h5 ⊢
    rw [PairOn.gauge_gauge, inv_mul_cancel, PairOn.gauge_one] at h5
    exact hR.bounded.gauge_invariant X hX _ h5 (PairOn.isReal_ofCurrent Φ.c.hG (Complex.ofReal_im _) hV₀) w hw
  rw [← hF] at hU₀
  have hGF : LatticeKappa.IsGField G F := (LatticeKappa.isGField_cast _).1 hU₀.choose_spec.2.2.1.1
  have hGF' : LatticeKappa.IsGField G F' := by
    obtain ⟨g, F₁, -, hF₁, -⟩ := exists_pullback_of_isometry (G := G) hk r hGF hF'
    rw [hF₁]
    exact GField.isGField_toConfig _
  have hcells : (C.r j hj).side ∣ (C.cells (n + 1) hk).side := by
    have h5 := Φ.c.collection.eM_add_eR_le_depth (C := C) j
    exact Scales.grid_side_dvd _ _ (by omega)
  have h6 := H (r.earlier hjn) F F' (isGridIsometry_earlier_of_dvd hjn hk hcells r) hU₀ hF'
  exact (hG hu₂ hUF' hGF' (hmem hm')).trans (h6.trans (hG hu₁ hUF hGF (hmem hm)).symm)

/-- **The induction on the order** (Core, proof of `lem:collected-terms`(iii)): for a density of the class with a term without large fields, whose measures are invariant, the sum of the `𝐑`-terms of
the last scale is invariant if the sums of the earlier scales are. -/
theorem StepWorld.isSymmetricSum_last (𝒲 : StepWorld Φ) {ϱ : Density C G (n + 1)} (hk : n + 1 ≤ C.k) (hε : 0 < Φ.c.ε (n + 1)) (h : Φ.IsStepDensity Rf ϱ) (h1 : ∃ ℓ, (ϱ.term ℓ).label.NoLargeFields)
    (h2 : ∀ ℓ, (ϱ.term ℓ).label.NoLargeFields → (ϱ.term ℓ).IsSymmetric) (h3 : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsSymmetricSum hj (Rf j hj)) :
    Φ.IsSymmetricSum hk (Rf (n + 1) hk) := by
  obtain ⟨ℓ, hℓ⟩ := h1
  have ht := h.isDensity.term ℓ
  have hP := 𝒲.numbers.P_eq
  have k2 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have k3 : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  have k4 : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
    rw [hP.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
    exact 𝒲.βd_le
  obtain ⟨ch⟩ := zone_chart_univ Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.P₀ 𝒲.good C.seqDom Φ.Pd.setting.pair 𝒲.L_eq hP k2 k3 (Nat.le_add_left 1 n) hk
  obtain ⟨ρ, hρ, hread⟩ := 𝒲.exists_readsFamily h ℓ ch
  have hsec : ϱ.SecondOn Φ.c fun j hj => torusOver Φ.D₀ hj (Φ.openOver Rf j) :=
    { regular := h.second
      sum := fun j hj hj1 hjn => by
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        exact h.second_sum j hj hjn }
  have e : ∀ (j : Fin (n + 1)) (U : Config N C.size), (ϱ.term ℓ).rSum Φ.c j U = (Rf (j + 1) (((ϱ.term ℓ).label.succ_le_k j))).total Φ.c.hG U := fun j U =>
    congrArg (fun R => RTermFamily.total R Φ.c.hG U) (h.rTerms_eq ℓ (j + 1) _ (Nat.succ_pos _) j.isLt)
  obtain ⟨ε, hε', H⟩ := CoreTerm.exists_rSum_isometry (c := Φ.c) hℓ h.isDensity hsec ht
      (h.weight_one ℓ) 𝒲.setting.isMinimalOrbit 𝒲.setting.eMc_le_eM₂
      (𝒲.split n hk).hyp.numbers.κs_pos hε G.isClosed_mats 𝒲.connected 𝒲.good
    (Q := Φ.Pd.setting.pair) 𝒲.L_eq hP k2 k3 k4 ch hρ hread (h2 ℓ hℓ) fun j hj _ => by
      obtain ⟨ε, hε, H⟩ := h3 (j + 1) ((ϱ.term ℓ).label.succ_le_k j) (Nat.succ_pos _) hj
      exact ⟨ε, hε, fun r U U' hr hU hU' => by rw [e, e]; exact H r U U' hr hU hU'⟩
  refine ⟨ε, hε', fun r U U' hr hU hU' => ?_⟩
  have h5 := H r U U' hr hU hU'
  rw [e, e] at h5
  exact h5

/-- **The conclusion of the step on an invariant density with given new families**: as `StepHoldsWith`, and the new density is invariant. -/
def StepFrame.HasStepWith (Φ : StepFrame C G) (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n)
    (E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)) (Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) : Prop :=
  ∃ hk₀ : n + 1 ≤ Φ.D₀.toSeqDom.k,
    (∀ j hj, j ≤ n → Rf' j hj = Rf j hj) ∧ (∃ β, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀) ∧
    (∃ βc, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀) ∧
    ∀ β βc : ℝ, Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).E Φ.c.E₀ β (n + 1) hk₀ → Φ.IsCoefficient (ϱ.couplings.extend n 0 0 E Ec).Ec (Φ.c.Ec (n + 1)) βc (n + 1) hk₀ →
      ∃ ϱ' : Density C G (n + 1), ϱ'.couplings = ϱ.couplings.extend n β βc E Ec ∧ Φ.IsStepDensity Rf' ϱ' ∧ Φ.IsFresh hk Rf' ϱ' ∧
        ϱ.IsStepOf hk Φ.c.hr ((Φ.s.g n ^ 2)⁻¹ - (Φ.s.g (n + 1) ^ 2)⁻¹ - β - βc) ϱ' ∧ Φ.IsSymmetric Rf' ϱ'

/-- **The conclusion of the step on an invariant density**: there are new families with this property. -/
def StepFrame.HasStep (Φ : StepFrame C G) (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (ϱ : Density C G n) : Prop :=
  ∃ E Ec Rf', Φ.HasStepWith hk Rf ϱ E Ec Rf'

variable {E Ec : (hj : n + 1 ≤ C.k) → RegularFamily N (C.pi (n + 1) hj) (C.cells (n + 1) hj)} {Rf' : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- The step on an invariant density gives an invariant density. -/
theorem StepWorld.hasStep (𝒲 : StepWorld Φ) {ϱ : Density C G n} (hs : Φ.IsSymmetric Rf ϱ) {hk : n < C.k} (hε : 0 < Φ.c.ε (n + 1)) (H : Φ.StepHoldsWith hk Rf ϱ E Ec Rf') :
    Φ.HasStepWith hk Rf ϱ E Ec Rf' := by
  obtain ⟨hk₀, hRf, hβ, hβc, H⟩ := H
  refine ⟨hk₀, hRf, hβ, hβc, fun β βc hb hbc => ?_⟩
  obtain ⟨ϱ', e, h1, h2, h3, h4, h5⟩ := H β βc hb hbc
  have k3 : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsSymmetricSum hj (Rf' j hj) := fun j hj h1 hjn => by rw [hRf j hj hjn]; exact hs.sums j hj h1 hjn
  refine ⟨ϱ', e, h1, h2, h3, h4 hs.exists_trivial, h5 hs.measure, fun j hj h6 hjn => ?_⟩
  obtain hjn | rfl := Nat.lt_or_eq_of_le hjn
  · exact k3 j hj h6 (Nat.lt_succ_iff.1 hjn)
  · exact 𝒲.isSymmetricSum_last hj hε h1 (h4 hs.exists_trivial) (h5 hs.measure) k3

/-- The conclusion of the step does not depend on the domains of the reference sequence. -/
theorem StepFrame.HasStepWith.of_withSeq {D : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁} {hk : n < C.k} {ϱ : Density C G n} (hD : Φ.SeqAgree D) (h : (Φ.withSeq D).HasStepWith hk Rf ϱ E Ec Rf') :
    Φ.HasStepWith hk Rf ϱ E Ec Rf' := by
  obtain ⟨hk₀, h1, ⟨β, hβ⟩, ⟨βc, hβc⟩, H⟩ := h
  refine ⟨hk₀, h1, ⟨β, hβ.withSeq hD.symm⟩, ⟨βc, hβc.withSeq hD.symm⟩, fun β βc hb hbc => ?_⟩
  obtain ⟨ϱ', h2, h3, h4, h5, h6⟩ := H β βc (hb.withSeq hD) (hbc.withSeq hD)
  exact ⟨ϱ', h2, h3.withSeq hD.symm, { h4 with }, h5, { h6 with }⟩

end CoreLean.WilsonLoop
