module

public import CoreLean.RetainedSupportRestrictionProof
public import CoreLean.RetainedVariationalAveraging
public import CoreLean.SFConstraintBound

@[expose] public section

/-! # A field which is regular on a support

BALABAN_CORE.tex, "The support of the step": the bounds `eq:plaquette-regular` of a configuration are given on a support
`W` which contains the points within `2a₁` of `Ω₁` (`SupportCollar`), or within `3a₁`. The layers `Ω_j` with `j ≥ 1` lie in
`W` with their plaquettes, so that the bounds on them are those of a field which is regular on the torus.
* `SupportCollar.mem`, `layer_of_support`: the layers `j ≥ 1` lie in `W`, and the bounds there.
* `rowPlaquettes_of_support`: the plaquettes of the rows of the constraint.
* `regularField_baseBounds`: a field which is regular on the torus is regular on the support `𝕋`.
* `parentChart_of_support`: the averages on the bonds with an end in `Ω_j` have their values in `G`, and the plaquettes of the
  averages on their blocks are small (`ParentAveragingChart`); `ParentAveragingChart.layerData_mem`: the data of the layers
  have values in `G`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths PairConcrete WalkLocal RetainedGauge
  SequenceOperators SupportCont RetainedStraddlingRegularity BlockFormDirichlet.LayerBump
  RetainedInteriorStraddling

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The layers `j ≥ 1` lie in a support. -/
theorem SupportCollar.mem {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W) {j : ℕ} (hj : 1 ≤ j)
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ S.Ω j) : x ∈ W :=
  hW x (S.ef x) (S.Ω_anti hj hx) (by
    rw [dist_self]
    exact mul_nonneg zero_le_two (Lattices.sp_pos S.Lpos 1).le)

/-- **The bounds of a field which is regular on a support, on a layer `j ≥ 1`.** -/
theorem layer_of_support {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hB : RetainedBaseFieldBounds (S := S) hG W U α) {j : ℕ} (hj : 1 ≤ j)
    (hjk : j ≤ S.k) :
    (∀ μ ν x, PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j) ^ 2) ∧
    ∀ μ x, S.ef x ∈ S.Ω j → S.ef (x + unit _ μ) ∈ S.Ω j →
      ‖current (aC S) hG U μ x‖ ≤ α / sp S.L S.k j ^ 3 := by
  obtain ⟨h1, h2⟩ := hB j hjk
  refine ⟨fun μ ν x hP => h1 μ ν x ⟨⟨hW.mem hj hP.1, hP.1⟩, ⟨hW.mem hj hP.2.1, hP.2.1⟩,
    ⟨hW.mem hj hP.2.2.1, hP.2.2.1⟩, ⟨hW.mem hj hP.2.2.2, hP.2.2.2⟩⟩, fun μ x hx hx' => ?_⟩
  -- the sites within `2a₀` of `x` lie in the support
  have ha0 : 0 < a0 S := a0_pos S
  have ha1 : a0 S ≤ sp S.L S.k 1 := by
    have h := S.sp_mono (Nat.zero_le 1)
    simpa only [sp, pow_zero, one_mul] using h
  have hnear : ∀ y, dist (S.ef y) (S.ef x) ≤ 2 * a0 S → y ∈ W := fun y hy =>
    hW y (S.ef x) (S.Ω_anti hj hx) (hy.trans (mul_le_mul_of_nonneg_left ha1 zero_le_two))
  have hadd : ∀ z ν, dist (S.ef (z + unit _ ν)) (S.ef z) ≤ a0 S := fun z ν => by
    rw [SFBounds.ef_add_unit S z ν, dist_comm]
    refine (S.dist_bend 0 (S.ef z) ν).trans (le_of_eq ?_)
    simp only [sp, pow_zero, one_mul]
  have hsub : ∀ ν, dist (S.ef (x - unit _ ν)) (S.ef x) ≤ a0 S := fun ν => by
    have h := hadd (x - unit _ ν) ν
    rwa [sub_add_cancel, dist_comm] at h
  refine h2 μ x ⟨hW.mem hj hx, hx⟩ ⟨hW.mem hj hx', hx'⟩ fun ν _ => ⟨⟨hW.mem hj hx, hnear _ ?_, hW.mem hj hx', hnear _ ?_⟩,
    hnear _ ?_, by rw [sub_add_cancel]; exact hW.mem hj hx, hnear _ ?_, by rw [sub_add_cancel]; exact hW.mem hj hx'⟩
  · linarith only [ha0, hadd x ν]
  · linarith only [hadd x ν, hadd (x + unit _ ν) μ, dist_triangle (S.ef (x + unit _ ν + unit _ μ)) (S.ef (x + unit _ ν)) (S.ef x)]
  · linarith only [ha0, hsub ν]
  · linarith only [hsub ν, hadd (x - unit _ ν) μ,
      dist_triangle (S.ef (x - unit _ ν + unit _ μ)) (S.ef (x - unit _ ν)) (S.ef x)]

/-- **The plaquettes of the rows of the constraint** are small for a field which is regular on a support: the blocks of a
bond of a layer `j ≥ 1` lie within `2a_j` of its end in `Ω_j`. -/
theorem rowPlaquettes_of_support {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hB : RetainedBaseFieldBounds (S := S) hG W U α) :
    LayerConstraintRowPlaquettes S U α := by
  intro c hc μ ν x _ hP
  have hcW : ∀ z, z ∈ (S.ef ⁻¹' S.Ω (c.scale - 1)) ∩ (SFBounds.Xc S c.scale (initialFine S c) c.val.2.2 : Set _) → z ∈ W := by
    rintro z ⟨hz, hzX⟩
    rcases Nat.lt_or_ge c.scale 2 with h1 | h2
    · have e : c.scale = 1 := by omega
      obtain ⟨d1, d2⟩ := SFBounds.dinf_Xc S hzX
      have hd : ∀ y, Blocks.dinf z y ≤ 2 * S.L ^ c.scale → dist (S.ef z) (S.ef y) ≤ 2 * sp S.L S.k 1 := fun y hy => by
        have h3 : dist (S.ef z) (S.ef y) = (Blocks.dinf z y : ℝ) * eta S.L S.k := by
          rw [dist_eq_norm]
          show ‖emb S.L S.k S.mT z - emb S.L S.k S.mT y‖ = _
          rw [norm_emb_sub S.Lpos (N0_eq S)]
        have h4 : (Blocks.dinf z y : ℝ) ≤ 2 * (S.L : ℝ) ^ 1 := by
          rw [e] at hy
          exact_mod_cast hy
        rw [h3]
        refine (mul_le_mul_of_nonneg_right h4 (eta_pos S.Lpos).le).trans (le_of_eq ?_)
        simp only [sp]; ring
      obtain ⟨-, -, hend, -⟩ := c.property
      change c.1.2.1 ∈ S.Ω c.scale ∨ c.1.2.1 + step S c.scale c.1.2.2 ∈ S.Ω c.scale at hend
      rw [e] at hend
      rcases hend with h | h
      · refine hW z _ h ?_
        rw [← ef_initialFine S c]
        exact hd _ d1
      · refine hW z _ h ?_
        have e2 : c.1.2.1 + step S 1 c.1.2.2 = S.ef (SFBounds.ynext S c.scale (initialFine S c) c.val.2.2) := by
          rw [SFBounds.ef_ynext, ef_initialFine, e]
          congr 1
          funext ν
          simp [SequenceIndex.step, SeqDom.shj, Pi.single_apply]
        rw [e2]
        exact hd _ d2
    · exact hW.mem (by omega) hz
  exact (hB (c.scale - 1) ((Nat.sub_le _ _).trans c.property.1)).1 μ ν x
    ⟨⟨hcW _ hP.1, hP.1.1⟩, ⟨hcW _ hP.2.1, hP.2.1.1⟩, ⟨hcW _ hP.2.2.1, hP.2.2.1.1⟩, ⟨hcW _ hP.2.2.2, hP.2.2.2.1⟩⟩

/-- **The averages near the layers** for a field which is regular on a support which contains the points within `3a₁` of
`Ω₁`. -/
theorem parentChart_of_support [NeZero N] (hG : G.LieInput) {W : Set (Site (SequenceAverages.N0 S))}
    (hW : ∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) {U : Config N (SequenceAverages.N0 S)} {ε α : ℝ}
    (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε) (hU : LatticeKappa.IsGField G U)
    (hB : RetainedBaseFieldBounds (S := S) hG W U α) (hα : 0 ≤ α) (hαε : (S.L : ℝ) ^ 2 * α ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) : ParentAveragingChart S G U α := by
  refine ⟨hU, fun {j e} hje he y μ v hv hvd => ?_⟩
  have hj : j < S.k := lt_of_lt_of_le (Nat.lt_of_succ_le hje) he
  have hdist : ∀ x, RelativeAverage.Rg (hS S) (j + 1) μ 0 x →
      dist (S.ef (parentRegionSite S j y x)) v ≤ 3 * sp S.L S.k e := fun x hx => by
    have h1 := (parentRegionSite_distance S hj μ y x hx).trans (mul_le_mul_of_nonneg_left (S.sp_mono hje) (by norm_num))
    linarith only [h1, hvd, dist_triangle (S.ef (parentRegionSite S j y x)) (levelPoint S (j + 1) y) v]
  refine retained_parent_region_regular_at_scale_of_local_plaquettes S hG U hRegional hU hα hαε hj y μ
    (by omega : j ≤ e - 1) (W ∩ (S.ef ⁻¹' S.Ω (e - 1))) (fun x hx => ⟨?_, S.layer_bonds_i_four hRM he hv (hdist x hx)⟩)
    fun ν κ x _ hP => (hB (e - 1) ((Nat.sub_le _ _).trans he)).1 ν κ x hP
  rcases Nat.lt_or_ge e 2 with h1 | h2
  · obtain rfl : e = 1 := by omega
    exact hW _ v hv (hdist x hx)
  · refine hW _ _ (S.Ω_anti (by omega) (S.layer_bonds_i_four hRM he hv (hdist x hx))) ?_
    rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos 1).le

/-- The layers' data of such a field have values in `G`. -/
theorem _root_.CoreLean.RetainedStraddlingRegularity.ParentAveragingChart.layerData_mem [NeZero N]
    {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (H : ParentAveragingChart S G U α) (c : LBond S) :
    layerData S U c ∈ G.carrier := by
  have hj : c.scale ≤ S.k := c.property.1
  have hx : levelPoint S c.scale (crd S c.scale c.val.2.1) = c.val.2.1 := levelPoint_crd S hj c.property.2.1
  refine H.bond hj (crd S c.scale c.val.2.1) c.val.2.2 ?_
  rw [levelPoint_step S hj, hx]
  exact c.property.2.2.1

/-- A support which contains the points within `3a₁` of `Ω₁` contains those within `2a₁`. -/
theorem supportCollar_of_three {W : Set (Site (SequenceAverages.N0 S))}
    (hW : ∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) : SupportCollar S W := fun x y hy h =>
  hW x y hy (h.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 1).le))

end CoreLean.RetainedVariational

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages PairConcrete WalkLocal RetainedGauge SequenceOperators LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

/-- `RegularField` gives the bounds of `RetainedBaseFieldBounds` on `𝕋`. -/
theorem regularField_baseBounds {hG : G.LieInput} (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) {α : ℝ} (hα : 0 ≤ α)
    (hU : RegularField S hG U α) : RetainedBaseFieldBounds (S := S) hG Set.univ U α := by
  intro j hj
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' _ => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    · exact (hU.2 j hj).1 μ ν x hμν ⟨hP.1.2, hP.2.1.2, hP.2.2.1.2, hP.2.2.2.2⟩
  · exact (hU.2 j hj).2 μ x hx.2 hx'.2

end CoreLean.RetainedSmallField
