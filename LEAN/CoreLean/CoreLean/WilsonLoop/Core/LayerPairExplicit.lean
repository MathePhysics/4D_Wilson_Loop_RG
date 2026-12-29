module

public import CoreLean.WilsonLoop.Core.StepArgEdge
public import CoreLean.WilsonLoop.Core.PairSpaceEquality
public import CoreLean.WilsonLoop.Core.EvaluationPairs
public import CoreLean.WilsonLoop.Core.LayerPairSpace

@[expose] public section

/-!
# The explicit conditions and the space of pairs of several scales

Core, the proof of `prop:chain-membership`(ii): "the explicit conditions (E1), (E3), (E4) with the radii `ρ⁺` are the conditions (i) and (iii) of `def:pair-space-layers`, and
(E2) is its condition (ii)". The explicit conditions are stated on the lattice of a sequence of domains, and the space on that of the cube system.

* `ExplicitConditions.isLayerPairRep`: a pair with the explicit conditions, with the factors and the radii of the space, has a representative of `def:pair-space-layers`.
-/

open Finset

open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete Transports SupportCont

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The values and the differences of forms transported back along an equality of the sizes. -/
private theorem cast_symm_apply {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (K : Form2 N m) (ψ : Form0 N m) (p A : Form1 N m) :
    (∀ μ ν x, (SecondEntryForms.cast e.symm ⟨K, ψ, p⟩).K μ ν x = K μ ν (x.cast e)) ∧ (∀ x, (SecondEntryForms.cast e.symm ⟨K, ψ, p⟩).ψ x = ψ (x.cast e)) ∧
      (∀ μ x, (SecondEntryForms.cast e.symm ⟨K, ψ, p⟩).p μ x = p μ (x.cast e)) ∧
      (∀ (a : ℂ) (U : Config N n) μ x, Ds2 a U (SecondEntryForms.cast e.symm ⟨K, ψ, p⟩).K μ x = Ds2 a (U.cast e) K μ (x.cast e)) ∧
      (∀ (a : ℂ) (U : Config N n) μ x, D0 a U (SecondEntryForms.cast e.symm ⟨K, ψ, p⟩).ψ μ x = D0 a (U.cast e) ψ μ (x.cast e)) ∧ (∀ μ x, Form1.cast e.symm A μ x = A μ (x.cast e)) ∧
      ∀ (a : ℂ) (U : Config N n) μ ν x, Dfw a U μ (Form1.cast e.symm A ν) x = Dfw a (U.cast e) μ (A ν) (x.cast e) := by
  subst e
  exact ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- A bound of the differences of a `0`-form along the shortest paths is transported to the other lattice. -/
private theorem holder_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (V : Config N n) (f : Form0 N m) {s : ℕ} {σ β c : ℝ} {P : Site m → Site m → Prop}
    (h : ∀ y y' (γ : List (Bond m)), P y y' → y ≠ y' → Blocks.d1 y y' ≤ s → IsShortest y y' γ →
      ((Blocks.d1 y y' : ℝ) / σ) ^ (-β) * ‖Ad ((V.cast e).hol γ) (f y') - f y‖ ≤ c) :
    ∀ (x x' : Site n) (γ : List (Bond n)), P (x.cast e) (x'.cast e) → x ≠ x' → Blocks.d1 x x' ≤ s → IsShortest x x' γ →
      ((Blocks.d1 x x' : ℝ) / σ) ^ (-β) * ‖Ad (V.hol γ) (f (x'.cast e)) - f (x.cast e)‖ ≤ c := by
  subst e
  exact h

private theorem ofs_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) (z : Fin 4 → ℤ) : (ofs (0 : Site n) z).cast e = ofs (0 : Site m) z := by
  subst e
  rfl

private theorem hasGaugeOn_cast {n m : ℕ} [NeZero n] [NeZero m] (e : n = m) {a s r : ℝ} {V : Config N n} {B : Set (Fin 4 → ℤ)} (h : HasGaugeOn G a (V.cast e) B s r) :
    HasGaugeOn G a V B s r := by
  subst e
  exact h

variable {C' : CubeSystem} {he : C'.eM ≤ C'.mT} {R : ℕ} [NeZero R] (D : DomainSeq C'.toScales C'.eM he R) {Z : Finset (Site C'.size)} {j : ℕ}
  {Ωt : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} {Ωs : ℕ → Finset (Site C'.size)} {βd Br β : ℝ} {α₀ α₁ : ℕ → ℝ}
  {Ub U : Config N (SequenceAverages.N0 D.toSeqDom)} {J A p : Form1 N (SequenceAverages.N0 D.toSeqDom)} {K : Form2 N (SequenceAverages.N0 D.toSeqDom)}
  {ψ : Form0 N (SequenceAverages.N0 D.toSeqDom)}

/-- The gauge field on the bonds of `Z`, as a field with values in `G`. -/
def layerField (Z : Finset (Site C'.size)) (hU : ∀ μ x, U μ x ∈ G.carrier) : SupportField G Z := fun b => ⟨U b.1.1 (b.1.2.cast D.size_eq_N0), hU _ _⟩

omit [NeZero N] in
/-- Continued by `1` and transported, it is the field which is trivial off `Z`. -/
theorem layerField_extend (hU : ∀ μ x, U μ x ∈ G.carrier) :
    ((layerField D Z hU).extend 1).toConfig.cast D.size_eq_N0 = edgeU D.toSeqDom (C'.toTorus Z) U := by
  have hX := D.ef_preimage_toTorus Z
  funext μ y
  obtain ⟨x, rfl⟩ : ∃ x : Site C'.size, x.cast D.size_eq_N0 = y := ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
  rw [Config.cast_apply_cast]
  have hm : (x.cast D.size_eq_N0 ∈ bondsOf (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) μ) ↔ (μ, x) ∈ bondsIn Z := by
    rw [mem_bondsIn]
    refine and_congr ((Set.ext_iff.1 hX _).trans Site.cast_mem_image_cast) ?_
    rw [← Site.cast_add_unit]
    exact (Set.ext_iff.1 hX _).trans Site.cast_mem_image_cast
  by_cases h : (μ, x) ∈ bondsIn Z
  · rw [edgeU_of_mem (hm.2 h)]
    exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (SupportField.extend_of_mem 1 (layerField D Z hU) h)
  · rw [show edgeU D.toSeqDom (C'.toTorus Z) U μ (x.cast D.size_eq_N0) = 1 from ite_eq_right fun h' => h (hm.1 h')]
    exact congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (SupportField.extend_of_notMem 1 (layerField D Z hU) h)

/-- **`prop:chain-membership`(ii), the space of several scales**: a pair on `Z` which satisfies the explicit conditions with the factors `c_{j,i}` and the radii `α₀`, `α₁`, and
the condition (E2) with the radii `α₀`, satisfies the conditions of `def:pair-space-layers` with these radii
(the bounds `LayerBounds.ofRadii β j α₀ α₁`). -/
theorem ExplicitConditions.isLayerPairRep (hG : G.LieInput) (hj : j ≤ D.toSeqDom.k) (hΩ : ∀ i x, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ Ωt i ↔ x ∈ Ωs i)
    (h : ExplicitConditions D.toSeqDom G βd Ωt j (C'.toTorus Z) (layerFactor β j) α₀ α₁ 1 Ub J U A K ψ p)
    (hg : LayerGauges D.toSeqDom G Br Ωt j (C'.toTorus Z) α₀ U) (hα : ∀ i ≤ j, 0 ≤ layerFactor β j i * α₀ i) {q : PairOn N Z}
    (hqU : ∀ b, q.U b = Ub b.1.1 (b.1.2.cast D.size_eq_N0)) (hqJ : ∀ b, b.1 ∈ innerBondsIn Z → q.J b = J b.1.1 (b.1.2.cast D.size_eq_N0)) (hJ : ∀ b, q.J b ∈ G.lieC) :
    IsLayerPairRep C' G βd Br Ωs j (LayerBounds.ofRadii β j α₀ α₁) q (layerField D Z h.real_mem) (Form1.cast D.size_eq_N0.symm (edgeA D.toSeqDom (C'.toTorus Z) A))
      (SecondEntryForms.cast D.size_eq_N0.symm ⟨restrK D.toSeqDom (C'.toTorus Z) K, restrψ D.toSeqDom (C'.toTorus Z) ψ, edgeP D.toSeqDom (C'.toTorus Z) p⟩) := by
  have hX := D.ef_preimage_toTorus Z
  have hE := h.edge hj (fun _ _ hx => edgeU_of_mem hx) (edgeU_mem h.real_mem)
  have hV := layerField_extend D (Z := Z) h.real_mem
  obtain ⟨eK, eψ, ep, eD, e0, eA, eDf⟩ := cast_symm_apply D.size_eq_N0
    (restrK D.toSeqDom (C'.toTorus Z) K) (restrψ D.toSeqDom (C'.toTorus Z) ψ) (edgeP D.toSeqDom (C'.toTorus Z) p)
    (edgeA D.toSeqDom (C'.toTorus Z) A)
  have hsite : ∀ x, x.cast D.size_eq_N0 ∈ RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z) ↔ x ∈ Z := fun x => (Set.ext_iff.1 hX _).trans Site.cast_mem_image_cast
  have hbond : ∀ b ∈ bondsIn Z, b.2.cast D.size_eq_N0 ∈ bondsOf (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) b.1 := fun b hb =>
    ⟨(hsite _).2 (mem_bondsIn.1 hb).1, by rw [← Site.cast_add_unit]; exact (hsite _).2 (mem_bondsIn.1 hb).2⟩
  have hplaq : ∀ {x μ ν}, plaqCorners x μ ν ⊆ Z → PlaqIn (RetainedSmallField.fineSet D.toSeqDom (C'.toTorus Z)) μ ν (x.cast D.size_eq_N0) := fun hx => (plaqIn_fineSet_cast_iff hX).2 hx
  have hsp : ∀ i, sp D.toSeqDom.L D.toSeqDom.k i = C'.spacing i := D.sp_toSeqDom
  have hs : ∀ i, 0 < C'.spacing i := fun i => C'.spacing_pos i
  have hlay : ∀ i ≤ j, ∀ x ∈ layerOf Ωs j Z i, InLayer D.toSeqDom Ωt j i (x.cast D.size_eq_N0) := fun i hi x hx => by
    refine ⟨hi, (hΩ _ _).2 (mem_inter.1 (layerOf_subset_inter Ωs Z hi hx)).2, fun hlt h' => ?_⟩
    rw [layerOf_of_lt Ωs Z hlt] at hx
    exact (mem_sdiff.1 (mem_inter.1 hx).2).2 ((hΩ _ _).1 h')
  have hdiag : ∀ x μ, (restrK D.toSeqDom (C'.toTorus Z) K) μ μ x = 0 := fun x μ => ite_eq_right fun h' => h'.1 rfl
  have hc1 : ∀ i, layerFactor β j i * (α₀ i / 1) = layerFactor β j i * α₀ i := fun i => by rw [div_one]
  have hqcast : ∀ x μ ν, plaqCorners x μ ν ⊆ Z → plaq q.toConfig μ ν x = plaq Ub μ ν (x.cast D.size_eq_N0) := fun x μ ν hx => by
    rw [← plaq_cast D.size_eq_N0]
    refine plaq_congr_in (fun κ y hy => ?_) (hplaq hx)
    obtain ⟨y, rfl⟩ : ∃ x : Site C'.size, x.cast D.size_eq_N0 = y := ⟨y.cast D.size_eq_N0.symm, Site.cast_cast_symm _ y⟩
    have hb : (κ, y) ∈ bondsIn Z := mem_bondsIn.2 ⟨(hsite _).1 hy.1, (hsite _).1 (by rw [Site.cast_add_unit]; exact hy.2)⟩
    rw [Config.cast_apply_cast, PairOn.toConfig_of_mem q hb]
    exact hqU ⟨_, hb⟩
  -- the cubes
  have hof : ∀ l z, ofs (0 : Site (SequenceAverages.N0 D.toSeqDom)) z ∈ sitesOf D.toSeqDom (Ωt l) ↔ ofs (0 : Site C'.size) z ∈ Ωs l := fun l z => by
    rw [← ofs_cast D.size_eq_N0]
    exact (mem_filter.trans (and_iff_right (mem_univ _))).trans (hΩ l _)
  have hgauge : ∀ {B : CoverBox} {s r : ℝ}, HasGaugeOn G (a0 D.toSeqDom) U {z | z ∈ B.sites ∧ D.toSeqDom.ef (ofs 0 z) ∈ C'.toTorus Z} s r →
      HasGaugeOn G (a0 D.toSeqDom) ((layerField D Z h.real_mem).extend 1).toConfig {z | z ∈ B.sites ∧ ofs 0 z ∈ Z} s r := fun {B s r} k => by
    have hz : ∀ z, D.toSeqDom.ef (ofs 0 z) ∈ C'.toTorus Z ↔ ofs (0 : Site C'.size) z ∈ Z := fun z => by
      rw [← ofs_cast D.size_eq_N0]
      exact hsite _
    refine hasGaugeOn_cast D.size_eq_N0 ?_
    rw [hV]
    refine HasGaugeOn.congr (fun μ z h1 h2 => (edgeU_of_mem ⟨(hz z).2 h1.2, ?_⟩).symm) (k.mono fun z h1 => ⟨h1.1, (hz z).2 h1.2⟩)
    have k2 := (hz _).2 h2.2
    rw [ofs_add_single, one_smul] at k2
    exact k2
  refine ⟨⟨?box_class, ?box_top⟩, ?eq, ?forms, hJ, ?plaq_le, ?plaq_pair_le, ?size, ?form_mem,
    ?form_le, ?grad_le⟩
  case eq => -- the representation
    intro b
    rw [hqU, hE.rep _ _ (hbond _ b.2), eA, ← D.a0_toSeqDom, edgeU_of_mem (hbond _ b.2)]
    rfl
  case forms => -- the forms of the second entry
    refine ⟨fun x μ ν hp => ?_, fun x μ ν hp => ?_, fun x hx => ?_, fun b hb => ?_, fun b hb => ?_⟩
    · rw [eK]
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [hdiag]
        exact (G.lieCSubmodule hG).zero_mem
      · exact hE.K_mem μ ν _ hμ (hplaq hp)
    · rw [eK, eK]
      rcases eq_or_ne μ ν with rfl | hμ
      · exact (hdiag _ _).trans ((congrArg Neg.neg (hdiag _ _)).trans neg_zero).symm
      · exact hE.K_skew μ ν _ hμ (hplaq hp)
    · rw [eψ]
      exact hE.ψ_mem _ ((hsite _).2 hx)
    · rw [ep]
      exact hE.p_mem _ _ (isInteriorBond_fineSet_cast hX hb)
    · rw [hqJ _ hb, eD, e0, ep, hV, ← D.a0_toSeqDom]
      exact hE.second _ _ (isInteriorBond_fineSet_cast hX hb)
  case plaq_le => -- the plaquettes of the gauge field
    intro i hi x μ ν hμ hc hx
    have k := hE.plaq_real i _ (hlay i hi _ hx) μ ν hμ (hplaq hc)
    rw [← hV, plaq_cast, D.a0_toSeqDom, hsp] at k
    exact k
  case plaq_pair_le => -- the plaquettes of the pair
    intro i hi x μ ν hμ hc hx
    have k := hE.plaq_pair i _ (hlay i hi _ hx) μ ν hμ (hplaq hc)
    rw [D.a0_toSeqDom, hsp] at k
    rw [hqcast x μ ν hc]
    exact k
  case size => -- the five numbers
    intro i hi
    rw [LayerBounds.ofRadii_size]
    have hs2 := pow_pos (hs i) 2
    refine ⟨fun x hx μ ν hp => ?_, fun q x x' γ hx hx' hγ hpos hd hb => ?_, fun x hx hx' => ?_, fun _ x x' γ hx hx' hγ hpos hd hb => ?_, fun b hb hx => ?_⟩
    · rw [eK]
      rcases eq_or_ne μ ν with rfl | hμ
      · rw [hdiag, norm_zero, mul_zero]
        exact hα i hi
      · have k := hE.K_sup i _ (hlay i hi _ hx) μ ν hμ (hplaq hp)
        rw [hc1, hsp] at k
        exact k
    · have hne : x ≠ x' := by
        rintro rfl
        exact absurd hpos (by simp [Blocks.d1, Blocks.cd])
      simp only [eK]
      rcases eq_or_ne q.1 q.2 with hq | hq
      · rw [hq, hdiag, hdiag, BlockAverageTransports.Ad_zero, sub_zero, norm_zero]
        exact mul_nonneg (div_nonneg (hα i hi) hs2.le) (Real.rpow_nonneg (by positivity) _)
      · have hcell : plaqCell q.1 q.2 = ((squareOffsets q.1 q.2 : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
          ext z
          simp [plaqCell, squareOffsets]
        have k := holder_cast D.size_eq_N0 ((layerField D Z h.real_mem).extend 1).toConfig (restrK D.toSeqDom (C'.toTorus Z) K q.1 q.2) (s := C'.L ^ i) (σ := (C'.L : ℝ) ^ i) (β := βd)
          (c := layerFactor β j i * α₀ i / C'.spacing i ^ 2)
          (P := fun y y' => InLayer D.toSeqDom Ωt j i y ∧ pairBox D.toSeqDom (squareOffsets q.1 q.2) (squareOffsets_nonempty _ _) y y' ⊆ C'.toTorus Z)
          (fun y y' γ hP hy hd' hγ' => (le_div_iff₀' hs2).2 (by
            have k1 := hE.K_holder i y hP.1 q.1 q.2 y' γ hq hP.2 hy hd' hγ'
            rw [hc1, hsp] at k1
            rw [hV]
            exact k1)) x x' γ ⟨hlay i hi _ hx, pairBox_subset_toTorus D (squareOffsets_nonempty _ _) (hcell ▸ hb)⟩ hne hd hγ
        rw [term_le_iff hne C'.L_pos] at k
        push_cast
        rwa [mul_comm] at k
    · rw [eψ]
      have k := hE.ψ_sup i _ (hlay i hi _ hx) ((hsite _).2 hx')
      rw [hc1, hsp] at k
      exact k
    · have hne : x ≠ x' := by
        rintro rfl
        exact absurd hpos (by simp [Blocks.d1, Blocks.cd])
      have hcell : siteCell = ((siteOffsets : Finset (Fin 4 → ℤ)) : Set (Fin 4 → ℤ)) := by
        ext z
        simp [siteCell, siteOffsets]
      have k := holder_cast D.size_eq_N0 ((layerField D Z h.real_mem).extend 1).toConfig (restrψ D.toSeqDom (C'.toTorus Z) ψ) (s := C'.L ^ i) (σ := (C'.L : ℝ) ^ i) (β := βd)
        (c := layerFactor β j i * α₀ i / C'.spacing i ^ 2)
        (P := fun y y' => InLayer D.toSeqDom Ωt j i y ∧ pairBox D.toSeqDom siteOffsets siteOffsets_nonempty y y' ⊆ C'.toTorus Z)
        (fun y y' γ hP hy hd' hγ' => (le_div_iff₀' hs2).2 (by
          have k1 := hE.ψ_holder i y hP.1 y' γ hP.2 hy hd' hγ'
          rw [hc1, hsp] at k1
          rw [hV]
          exact k1)) x x' γ ⟨hlay i hi _ hx, pairBox_subset_toTorus D siteOffsets_nonempty (hcell ▸ hb)⟩ hne hd hγ
      rw [term_le_iff hne C'.L_pos] at k
      simp only [eψ]
      push_cast
      rwa [mul_comm] at k
    · rw [ep]
      exact hc1 i ▸ hsp i ▸ hE.p_sup i _ (hlay i hi _ hx) _ (isInteriorBond_fineSet_cast hX hb)
  case box_class => -- the cubes of the classes
    intro i hi B hB
    have hB' : B.IsClassCube (D.toSeqDom.L ^ (D.toSeqDom.mM + i)) (fun l => sitesOf D.toSeqDom (Ωt l)) i := by
      refine ⟨hB.1, fun z hz => ?_, ?_⟩
      · have k := mem_sdiff.1 (hB.2.1 z hz)
        exact mem_sdiff.2 ⟨(hof i z).2 k.1, fun h' => k.2 ((hof _ z).1 h')⟩
      · obtain ⟨z, hz, k⟩ := hB.2.2
        exact ⟨z, hz, mem_sdiff.2 ⟨(hof i z).2 (mem_sdiff.1 k).1, fun h' => (mem_sdiff.1 k).2 ((hof _ z).1 h')⟩⟩
    have k := hgauge (hg.box_class i hi B hB')
    rw [D.a0_toSeqDom, hsp] at k
    exact k
  case box_top => -- the cubes of the last scale
    intro B hB hB'
    have k := hgauge (hg.box_top B hB fun z hz => (mem_filter.1 ((hof j z).2 (hB' z hz))).2)
    rw [D.a0_toSeqDom, hsp] at k
    exact k
  case form_mem =>
    intro b hb
    rw [eA]
    exact hE.form_mem _ _ (hbond _ hb)
  case form_le =>
    intro i hi b hb hx
    rw [eA]
    exact hsp i ▸ hE.form_sup i _ (hlay i hi _ hx) _ (hbond _ hb)
  case grad_le =>
    intro i hi x hx μ ν hc
    rw [eDf, hV, ← D.a0_toSeqDom]
    exact hsp i ▸ hE.form_grad i _ (hlay i hi _ hx) μ ν (hplaq hc)

end CoreLean.WilsonLoop

end
