module

public import CoreLean.PolarisationChart
public import CoreLean.RetainedRegularTerms
public import CoreLean.RetainedSupportOrbit

@[expose] public section

/-! # The minimal sequence of `𝕋` and the sequence `fullSeq`

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:regular-terms`(iv): "Let the sequence of domains be the one with
`Ω₁ = ⋯ = Ω_j = 𝕋` … if `U` is a minimal configuration of this sequence for the data `e^{iB}`". The definition of the
regular terms reads this sequence as `fullSeq S j` (the block size and the separation of `S`), the polarisation as the
minimal sequence of `𝕋` (`zoneT S Q univ j`, the block size `M₁`, the separation `27`). They have the same lattices,
the same domains (`zone_univ_Ω_eq`), hence the same bonds of the layers (`zoneFullBond`) and the same layer data
(`layerData_zoneFull`); on the support of all the fine sites a minimal configuration of the supported problem of the
first is a minimal configuration of the second (`minimalField_full_of_zone`: the data fibres, the regularity classes and
the actions agree, `PlaqIn` and the six plaquettes of a bond being automatic on the support of all sites).
* `zone_univ_Ω_eq`, `isLayerBond_zone_iff`, `zoneFullBond`, `layerData_zoneFull`, `ef_mem_range`,
  `retainedLayerBonds_univ`, `supportedConfigValue_univ`, `supportAction_univ`, `minimalField_full_of_zone`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational WalkLocal LatticePaths RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **The domains of the two sequences agree.** -/
theorem zone_univ_Ω_eq (i : ℕ) : (zoneT S Q univ j hj).Ω i = (fullSeq S j hj).Ω i := by
  by_cases h : i ≤ j
  · rw [show (zoneT S Q univ j hj).Ω i = (minimalSeq S Q.P.m₁ Q.mc univ j hj Q.mc_le).Ω i from rfl,
      minimalSeq_univ_Ω S Q.P.m₁ Q.mc hj Q.mc_le h]
    show univ = if i ≤ j then univ else ∅
    simp [h]
  · rw [show (zoneT S Q univ j hj).Ω i = (minimalSeq S Q.P.m₁ Q.mc univ j hj Q.mc_le).Ω i from rfl,
      minimalSeq_Ω_of_lt (m₁ := Q.P.m₁) (X := univ) hj Q.mc_le (not_le.1 h)]
    show ∅ = if i ≤ j then univ else ∅
    simp [h]

theorem isLayerBond_zone_iff (q : ℕ × Tor (ellT S.L S.mT) × Fin 4) :
    SequenceIndex.IsLayerBond (zoneT S Q univ j hj) q ↔ SequenceIndex.IsLayerBond (fullSeq S j hj) q := by
  unfold SequenceIndex.IsLayerBond
  rw [zone_univ_Ω_eq S Q hj, zone_univ_Ω_eq S Q hj]
  rfl

/-- **The bonds of the layers of the two sequences.** -/
def zoneFullBond : LBond (zoneT S Q univ j hj) ≃ LBond (fullSeq S j hj) :=
  Equiv.subtypeEquivRight fun q => isLayerBond_zone_iff S Q hj q

theorem zoneFullBond_val (c : LBond (zoneT S Q univ j hj)) : (zoneFullBond S Q hj c).val = c.val := rfl

theorem layerData_zoneFull (U : Config N (SequenceAverages.N0 S)) (c : LBond (zoneT S Q univ j hj)) :
    layerData (fullSeq S j hj) U (zoneFullBond S Q hj c) = layerData (zoneT S Q univ j hj) U c := rfl

variable {S}

/-- The points of the lattices are images of fine sites. -/
theorem ef_mem_range (T : SeqDom) {i : ℕ} {y : Tor (ellT T.L T.mT)} (hy : y ∈ T.TL i) : y ∈ range T.ef :=
  ⟨_, BlockFormDirichlet.LayerBump.ef_crd0 T (SFBounds.T_zero_of_mem T hy)⟩

/-- On the support of all the fine sites every bond of the layers is retained. -/
theorem retainedLayerBonds_univ (T : SeqDom) (c : LBond T) :
    c ∈ BlockFormDirichlet.retainedLayerBonds T (T.ef '' (T.ef ⁻¹' univ)) := by
  rw [preimage_univ, image_univ]
  refine ⟨ef_mem_range T c.property.2.1, ?_⟩
  exact ef_mem_range T (Lattices.SeqDom.bend_mem T c.property.2.1 c.val.2.2)

omit [NeZero N] in
theorem supportedConfigValue_univ (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    supportedConfigValue T (T.ef ⁻¹' univ) (restrictSupport T (T.ef ⁻¹' univ) U) = U := by
  funext μ x
  have hx : (μ, x) ∈ supportBondSet T (T.ef ⁻¹' univ) := ⟨mem_univ _, mem_univ _⟩
  unfold supportedConfigValue
  simp only [hx, ↓reduceDIte]
  rfl

omit [NeZero N] in
theorem supportAction_univ (T : SeqDom) (U : Config N (SequenceAverages.N0 T)) :
    supportAction T (T.ef ⁻¹' univ) (restrictSupport T (T.ef ⁻¹' univ) U) = (action U).re := by
  unfold supportAction action
  rw [supportedConfigValue_univ]
  simp only [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  have hP : PlaqIn (T.ef ⁻¹' univ) μ ν x := ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
  by_cases h : μ < ν
  · simp only [show μ < ν ∧ PlaqIn (T.ef ⁻¹' univ) μ ν x from ⟨h, hP⟩, and_self, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte, Complex.zero_re]

variable (S) in
/-- The regularity class of the supported problem on all the fine sites is that of `fullSeq`. -/
theorem baseBounds_iff_regular {α : ℝ} (hα : 0 ≤ α) (U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    RetainedBaseFieldBounds hG ((zoneT S Q univ j hj).ef ⁻¹' univ) U α ↔
      ∀ i ≤ (fullSeq S j hj).k,
        (∀ μ ν x, μ ≠ ν → PlaqIn ((fullSeq S j hj).ef ⁻¹' (fullSeq S j hj).Ω i) μ ν x →
          hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
            α * (a0 (fullSeq S j hj) / sp (fullSeq S j hj).L (fullSeq S j hj).k i) ^ 2) ∧
        (∀ μ x, (fullSeq S j hj).ef x ∈ (fullSeq S j hj).Ω i →
          (fullSeq S j hj).ef (x + unit (SequenceAverages.N0 (fullSeq S j hj)) μ) ∈ (fullSeq S j hj).Ω i →
          ‖current (PairConcrete.aC (fullSeq S j hj)) hG U μ x‖ ≤
            α / (sp (fullSeq S j hj).L (fullSeq S j hj).k i) ^ 3) := by
  have hΩ : ∀ i x, x ∈ (zoneT S Q univ j hj).ef ⁻¹' univ ∩ (zoneT S Q univ j hj).toDomSeq.Ω i ↔
      (fullSeq S j hj).ef x ∈ (fullSeq S j hj).Ω i := fun i x => by
    show (True ∧ (zoneT S Q univ j hj).ef x ∈ (zoneT S Q univ j hj).Ω i) ↔ _
    rw [zone_univ_Ω_eq S Q hj, true_and]
    rfl
  constructor
  · intro h i hi
    obtain ⟨h1, h2⟩ := h i hi
    refine ⟨fun μ ν x _ hP => h1 μ ν x ?_, fun μ x hx hx' => ?_⟩
    · obtain ⟨p1, p2, p3, p4⟩ := hP
      exact ⟨(hΩ i _).2 p1, (hΩ i _).2 p2, (hΩ i _).2 p3, (hΩ i _).2 p4⟩
    · exact h2 μ x ((hΩ i _).2 hx) ((hΩ i _).2 hx') fun ν _ =>
        ⟨⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩, ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩⟩
  · intro h i hi
    obtain ⟨h1, h2⟩ := h i hi
    refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' _ => h2 μ x ((hΩ i _).1 hx) ((hΩ i _).1 hx')⟩
    by_cases hμν : μ = ν
    · subst hμν
      have hp : plaq U μ μ x = 1 := LatticePaths.plaq_self μ x
      rw [hp, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · obtain ⟨p1, p2, p3, p4⟩ := hP
      exact h1 μ ν x hμν ⟨(hΩ i _).1 p1, (hΩ i _).1 p2, (hΩ i _).1 p3, (hΩ i _).1 p4⟩

variable (S) in
/-- **A minimal configuration of the supported problem on all the fine sites is a minimal configuration of
`fullSeq`.** -/
theorem minimalField_full_of_zone {α : ℝ} (hα : 0 ≤ α) {V : LBond (zoneT S Q univ j hj) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {U : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))}
    (h : SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) α V
      (restrictSupport (zoneT S Q univ j hj) _ U)) :
    MinimalField (fullSeq S j hj) hG α (fun c' => V ((zoneFullBond S Q hj).symm c')) U := by
  obtain ⟨hfib, ⟨hregG, hregB⟩, hmin⟩ := h
  rw [supportedConfigValue_univ] at hregB
  have hG' : LatticeKappa.IsGField G U := fun μ x => hregG ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩
  have hfib' : ∀ c, layerData (zoneT S Q univ j hj) U c = V c := fun c => by
    have := hfib c (retainedLayerBonds_univ _ c)
    rwa [supportedConfigValue_univ] at this
  refine ⟨⟨hG', funext fun c' => ?_⟩, ⟨hG', (baseBounds_iff_regular S Q hj hα U).1 hregB⟩, fun U' hU' hR' => ?_⟩
  · exact hfib' ((zoneFullBond S Q hj).symm c')
  · obtain ⟨hU'G, hU'd⟩ := hU'
    set U'z : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)) := U' with hU'z
    have hd : ∀ c, layerData (zoneT S Q univ j hj) U'z c = V c := fun c => by
      have := congrFun hU'd (zoneFullBond S Q hj c)
      simp only [Equiv.symm_apply_apply] at this
      exact this
    have e1 := supportedConfigValue_univ (zoneT S Q univ j hj) U'z
    have hm := hmin (restrictSupport (zoneT S Q univ j hj) _ U'z)
      (fun c _ => by rw [e1]; exact hd c)
      ⟨fun b => hU'G b.val.1 b.val.2, by rw [e1]; exact (baseBounds_iff_regular S Q hj hα U'z).2 hR'.2⟩
    rw [supportAction_univ, supportAction_univ] at hm
    exact hm

end RetainedSmallField
end CoreLean

end
