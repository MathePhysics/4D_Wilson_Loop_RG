module

public import CoreLean.SupportContinuation
public import CoreLean.CurrentPlaquettes
public import CoreLean.RetainedSupportStencils
public import CoreLean.RetainedSupportGeometry
public import CoreLean.RetainedSupportAxialLocality
public import CoreLean.RetainedPlaquetteFieldsUniform

@[expose] public section

/-!
# Two fields glued along the boundary of a domain

Core `lem:component-weight`, proof of (iv), "the minimal configuration of the averages of the gauge field": on a support the criticality theorems are applied at
the continuation of the gauge field, and the field which is compared with it has to agree with it outside the inner domain `Ω`. The minimal configuration of
data which differ from those of `U` in the layer `0` is close to `U` there but not equal to it. `glueField Ω X U` is `X` on the bonds of `Ω` and `U` elsewhere.
A plaquette or a star which meets both sets of bonds lies outside `Ω_1`, where the unit is `a₀`; so the bounds of the glued field follow from those of
the two fields and from `‖X(b)U(b)⁻¹ - 1‖ ≤ δ` on the bonds outside `Ω_1`.

* `glueField_bounds`: the bounds of the plaquettes and of the current.
* `glueField_layerData`, `glueField_axial`: the data on the bonds of `Ω` and the axial gauge are those of `X`.
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal SupportCont LatticePaths PairConcrete BlockHolonomies MultiscaleAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump SFBounds

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)

open Classical in
/-- The field which is `X` on the bonds of `Ω` and `U` elsewhere. -/
def glueField (Ω : Set (Tor (ellT S.L S.mT))) (X U : Cfg) : Cfg := fun μ x => if x ∈ bondsOf (S.ef ⁻¹' Ω) μ then X μ x else U μ x

theorem glueField_of_mem {Ω : Set (Tor (ellT S.L S.mT))} (X U : Cfg) {μ : Fin 4} {x : Fine} (h : x ∈ bondsOf (S.ef ⁻¹' Ω) μ) :
    glueField Ω X U μ x = X μ x := ite_eq_left h

theorem glueField_of_notMem {Ω : Set (Tor (ellT S.L S.mT))} (X U : Cfg) {μ : Fin 4} {x : Fine} (h : x ∉ bondsOf (S.ef ⁻¹' Ω) μ) :
    glueField Ω X U μ x = U μ x := ite_eq_right h

theorem restrictSupport_glueField (Ω : Set (Tor (ellT S.L S.mT))) (X U : Cfg) :
    restrictSupport S (S.ef ⁻¹' Ω) (glueField Ω X U) = restrictSupport S (S.ef ⁻¹' Ω) X :=
  funext fun b => glueField_of_mem X U b.property

/-- **The data of the glued field on the layer bonds of `Ω`** are those of `X`. -/
theorem glueField_layerData {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (X U : Cfg) {c : LBond S}
    (hc : c ∈ retainedLayerBonds S Ω) : layerData S (glueField Ω X U) c = layerData S X c := by
  have hcol : SupportCollar S (S.ef ⁻¹' Ω) := fun _ y hy hx => retained_nested_wide_margin Ω hΩ y hy _ hx
  have hc' : c ∈ retainedLayerBonds S (S.ef '' (S.ef ⁻¹' Ω)) := by
    have hEnd : S.ef (ynext S c.scale (initialFine S c) c.val.2.2) = S.bend c.scale c.val.2.1 c.val.2.2 := by rw [ef_ynext, ef_initialFine]; rfl
    refine ⟨⟨initialFine S c, ?_, ef_initialFine S c⟩, ⟨_, ?_, hEnd⟩⟩
    · change S.ef (initialFine S c) ∈ Ω
      rw [ef_initialFine]; exact hc.1
    · change S.ef _ ∈ Ω
      rw [hEnd]; exact hc.2
  have h := supportSetting_restricted_data S (S.ef ⁻¹' Ω) hcol hRM (glueField Ω X U) c hc'
  rw [restrictSupport_glueField] at h
  exact h.symm.trans (supportSetting_restricted_data S (S.ef ⁻¹' Ω) hcol hRM X c hc')

/-- **The axial gauge of the glued field** relative to `U` is that of `X`. -/
theorem glueField_axial {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {X U : Cfg}
    (h : InAxialGauge S .mean U X) : InAxialGauge S .mean U (glueField Ω X U) :=
  retained_support_axial_congr (S.ef ⁻¹' Ω) (fun _ y hy hx => retained_nested_wide_margin Ω hΩ y hy _ hx) hRM U U X _ rfl
    (restrictSupport_glueField Ω X U).symm h

/-- A site within `4a₀` of an end of a bond outside a wide domain `Ω` lies outside `Ω_1`. -/
theorem notMem_of_near_exterior {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω) {i : Fin 4} {y : Fine} (hy : y ∉ bondsOf (S.ef ⁻¹' Ω) i) {z : Fine}
    (hz : dist (S.ef z) (S.ef y) ≤ 4 * a0 S) : z ∉ S.toDomSeq.Ω 1 := by
  intro h
  have h1 : S.ef z ∈ S.Ω 1 := S.mem_toDomSeq_Ω.1 h
  have ha0 : a0 S = sp S.L S.k 0 := by simp only [sp, a0, pow_zero, one_mul]
  have h3 := S.sp_ge_three 1 le_rfl
  rw [← ha0] at h3
  have hp := a0_pos S
  rcases hΩ with rfl | hΩ
  · exact hy ⟨mem_univ _, mem_univ _⟩
  · refine hy ⟨hΩ _ ⟨_, h1, ?_⟩, hΩ _ ⟨_, h1, ?_⟩⟩
    · rw [dist_comm]; linarith only [hz, h3, hp]
    · have h4 := support_neighbor_dist (S := S) y i
      have h5 := dist_triangle (S.ef (y + unit _ i)) (S.ef y) (S.ef z)
      rw [dist_comm (S.ef y)] at h5
      linarith only [h4, h5, hz, h3, hp]

/-- **The bounds of the glued field** (see the module documentation). -/
theorem glueField_bounds {G : GaugeGroup N} (hG : G.LieInput) {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω) {Z : Set Fine} {X U : Cfg}
    (hX : LatticeKappa.IsGField G X) (hU : LatticeKappa.IsGField G U) {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 ≤ δ)
    (hXb : RetainedBaseFieldBounds hG Z X α) (hUb : RetainedBaseFieldBounds hG Z U α)
    (hXU : ∀ i y, y ∈ bondsOf Z i → y ∉ S.toDomSeq.Ω 1 → y + unit _ i ∉ S.toDomSeq.Ω 1 → ‖((X i y * (U i y)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ δ) :
    LatticeKappa.IsGField G (glueField Ω X U) ∧ RetainedBaseFieldBounds hG Z (glueField Ω X U) (24 * N * (α + δ)) := by
  classical
  set F := glueField Ω X U with hF
  have hFg : LatticeKappa.IsGField G F := fun i y => by
    by_cases h : y ∈ bondsOf (S.ef ⁻¹' Ω) i
    · rw [hF, glueField_of_mem X U h]; exact hX i y
    · rw [hF, glueField_of_notMem X U h]; exact hU i y
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hsN : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact le_mul_of_one_le_left (by positivity) hN⟩
  have hsN0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hC1 : α + 4 * δ ≤ 24 * N * (α + δ) := by
    have h1 : 24 * (α + δ) ≤ 24 * N * (α + δ) := mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)
    linarith only [h1, hα, hδ]
  have hC2 : 6 * Real.sqrt N * (α + 4 * δ) ≤ 24 * N * (α + δ) := by
    have h1 : 6 * Real.sqrt N * (α + 4 * δ) ≤ 6 * N * (α + 4 * δ) := mul_le_mul_of_nonneg_right (by linarith only [hsN]) (by positivity)
    have h2 : 0 ≤ (N : ℝ) * α := by positivity
    linarith only [h1, h2]
  have hαC : α ≤ 24 * N * (α + δ) := le_trans (by linarith only [hδ]) hC1
  have hlk : ∀ i y, y ∈ bondsOf Z i → y ∉ S.toDomSeq.Ω 1 → y + unit _ i ∉ S.toDomSeq.Ω 1 → hs ((F i y : Mat) - (U i y : Mat)) ≤ δ := fun i y hy h1 h2 => by
    by_cases h : y ∈ bondsOf (S.ef ⁻¹' Ω) i
    · rw [hF, glueField_of_mem X U h]
      have e : (X i y : Mat) - (U i y : Mat) = (((X i y * (U i y)⁻¹ : (Mat)ˣ) : Mat) - 1) * (U i y : Mat) := by
        rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right]
      have h3 := hs_unitary_mul 1 (U i y : Mat) (((X i y * (U i y)⁻¹ : (Mat)ˣ) : Mat) - 1) (one_mem _) (G.unitary _ (hU i y))
      rw [one_mul] at h3
      rw [e, h3]
      exact (hs_le_opNorm (NeZero.pos N) _).trans (hXU i y hy h1 h2)
    · rw [hF, glueField_of_notMem X U h, sub_self, hs_zero]
      exact hδ
  have hu : ∀ V : Cfg, LatticeKappa.IsGField G V → ∀ i k y, ∀ W ∈ [V i y, V k (y + unit _ i), V i (y + unit _ k), V k y],
      ((W : (Mat)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    intro V hV i k y W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact G.unitary _ (hV _ _)
  have hm0 : ∀ y : Fine, y ∈ S.toDomSeq.Ω 0 := fun y => (S.toDomSeq.mem_iff y 0).2 (Nat.zero_le _)
  have hj0 : ∀ {j : ℕ} {y : Fine}, y ∈ S.toDomSeq.Ω j → y ∉ S.toDomSeq.Ω 1 → j = 0 := fun {j y} h h1 => by
    have h2 := (S.toDomSeq.mem_iff y j).1 h
    have h3 : ¬ 1 ≤ S.toDomSeq.sc y := fun h4 => h1 ((S.toDomSeq.mem_iff y 1).2 h4)
    omega
  have hap := a0_pos S
  have hnb : ∀ (y : Fine) i, dist (S.ef (y + unit _ i)) (S.ef y) ≤ a0 S := fun y i => support_neighbor_dist (S := S) y i
  -- the links of a plaquette start within `a₀` of its first corner, and its corners lie within `2a₀`
  have hstart : ∀ i k y, ∀ b ∈ supportPlaquetteLinks S i k y, dist (S.ef y) (S.ef b.2) ≤ a0 S := fun i k y b hb => by
    simp only [supportPlaquetteLinks, Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · rw [dist_self]; exact hap.le
    · rw [dist_comm]; exact hnb y i
    · rw [dist_comm]; exact hnb y k
    · rw [dist_self]; exact hap.le
  have hpl : ∀ j ≤ S.k, ∀ i k y, PlaqIn (Z ∩ S.toDomSeq.Ω j) i k y → hs ((plaq F i k y : Mat) - 1) ≤ (α + 4 * δ) * (a0 S / sp S.L S.k j) ^ 2 := by
    intro j hj i k y hp
    by_cases hin : ∀ b ∈ supportPlaquetteLinks S i k y, b.2 ∈ bondsOf (S.ef ⁻¹' Ω) b.1
    · rw [support_plaq_local S F X i k y fun b hb => glueField_of_mem X U (hin b hb)]
      exact ((hXb j hj).1 i k y hp).trans (mul_le_mul_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _))
    · push Not at hin
      obtain ⟨b, hb, hbn⟩ := hin
      have hd := hstart i k y b hb
      have hz : ∀ z : Fine, dist (S.ef z) (S.ef y) ≤ 2 * a0 S → z ∉ S.toDomSeq.Ω 1 := fun z hz =>
        notMem_of_near_exterior hΩ hbn ((dist_triangle _ (S.ef y) _).trans (by linarith only [hz, hd, hap]))
      have h1 := hz y (by rw [dist_self]; linarith only [hap])
      have h2 := hz (y + unit _ i) ((hnb y i).trans (by linarith only [hap]))
      have h3 := hz (y + unit _ k) ((hnb y k).trans (by linarith only [hap]))
      have h4 := hz (y + unit _ i + unit _ k) ((dist_triangle _ (S.ef (y + unit _ i)) _).trans (by linarith only [hnb y i, hnb (y + unit _ i) k]))
      have h4' : y + unit _ k + unit _ i ∉ S.toDomSeq.Ω 1 := by rwa [add_right_comm]
      obtain rfl := hj0 hp.1.2 h1
      have hpp : PlaqIn Z i k y := ⟨hp.1.1, hp.2.1.1, hp.2.2.1.1, hp.2.2.2.1⟩
      have h5 := hs_plaq_sub_le F U i k y (hu F hFg i k y) (hu U hU i k y)
      have h6 := (hUb 0 hj).1 i k y hp
      have e0 : a0 S / sp S.L S.k 0 = 1 := by
        rw [show sp S.L S.k 0 = a0 S by simp only [sp, a0, pow_zero, one_mul]]; exact div_self hap.ne'
      rw [e0, one_pow, mul_one] at h6 ⊢
      have l1 := hlk i y ⟨hpp.1, hpp.2.1⟩ h1 h2
      have l2 := hlk k (y + unit _ i) ⟨hpp.2.1, hpp.2.2.2⟩ h2 h4
      have l3 := hlk i (y + unit _ k) ⟨hpp.2.2.1, by rw [add_right_comm]; exact hpp.2.2.2⟩ h3 h4'
      have l4 := hlk k y ⟨hpp.1, hpp.2.2.1⟩ h1 h3
      have h7 := CoreLean.hs_add_le ((plaq F i k y : Mat) - (plaq U i k y : Mat)) ((plaq U i k y : Mat) - 1)
      rw [sub_add_sub_cancel] at h7
      linarith only [h5, h6, h7, l1, l2, l3, l4]
  refine ⟨hFg, fun j hj => ⟨fun i k y hp => (hpl j hj i k y hp).trans (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)), fun i y hy hy' hst => ?_⟩⟩
  by_cases hin : ∀ b ∈ supportCurrentLinks S i y, b.2 ∈ bondsOf (S.ef ⁻¹' Ω) b.1
  · rw [support_current_local S hG F X i y fun b hb => glueField_of_mem X U (hin b hb)]
    exact ((hXb j hj).2 i y hy hy' hst).trans (div_le_div_of_nonneg_right hαC (pow_nonneg (Lattices.sp_pos S.Lpos j).le _))
  · push Not at hin
    obtain ⟨b, hb, hbn⟩ := hin
    have hd : dist (S.ef y) (S.ef b.2) ≤ 2 * a0 S := by
      simp only [supportCurrentLinks, Finset.mem_biUnion, Finset.mem_univ, true_and] at hb
      obtain ⟨κ, hκ⟩ := hb
      split_ifs at hκ with hne
      · rcases Finset.mem_union.1 hκ with h | h
        · linarith only [hstart κ i y b h, hap]
        · have h1 := hnb (y - unit _ κ) κ
          rw [sub_add_cancel] at h1
          linarith only [dist_triangle (S.ef y) (S.ef (y - unit _ κ)) (S.ef b.2), hstart κ i _ b h, h1]
      · exact absurd hκ (Finset.notMem_empty b)
    obtain rfl := hj0 hy.2 (notMem_of_near_exterior hΩ hbn (hd.trans (by linarith only [hap])))
    have e0 : sp S.L S.k 0 = a0 S := by simp only [sp, a0, pow_zero, one_mul]
    have h1 := current_plaquettes (a := aC S) hG hFg.gauge i y (ε := α + 4 * δ) fun κ hκ y' hy' => by
      have h2 : PlaqIn Z κ i y' := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy'
        rcases hy' with rfl | rfl
        · exact (hst κ hκ).1
        · exact (hst κ hκ).2
      have h3 := hpl 0 hj κ i y' ⟨⟨h2.1, hm0 _⟩, ⟨h2.2.1, hm0 _⟩, ⟨h2.2.2.1, hm0 _⟩, ⟨h2.2.2.2, hm0 _⟩⟩
      rwa [e0, div_self hap.ne', one_pow, mul_one] at h3
    refine h1.trans ?_
    rw [aC, Complex.norm_real, Real.norm_of_nonneg hap.le, e0, inv_pow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hC2 (pow_nonneg hap.le _)

end CoreLean.RetainedVariational

end
