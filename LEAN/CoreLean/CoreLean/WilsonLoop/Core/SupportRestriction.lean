module

public import CoreLean.WilsonLoop.Core.MinimiserSplit
public import CoreLean.WilsonLoop.Core.StepOldBackground
public import CoreLean.WilsonLoop.Core.StepRemainderSum

@[expose] public section

/-! # The minimiser on two supports

Core, `lem:support` for two supports `W₁ ⊂ W₂` of one sequence (the paragraph after its proof): a field with the data `V` equals the datum `V₀` on the bonds
with no end in `Ω₁`, and a plaquette of `W₂` which is not a plaquette of `W₁` has no corner in `Ω₁`. So the restriction of the axial minimiser on `W₂` to `W₁`
is the axial minimiser on `W₁`, and the two minimisers, continued by the datum `V₀`, are the same field.

* `DomainSeq.extend_eq_background`: the values off `Ω₁`.
* `DomainSeq.restrict_extend_mem_constraintSet`: a field on `W₁`, continued to `W₂`.
* `DomainSeq.extend_axialMinimiser_eq`: the two minimisers.
* `Label.supportPlus_support`, `Label.extend_axialMinimiser_supportPlus`: the set `W⁺` of a label is a support, and the statement for it. -/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- The corners of a plaquette are at a distance of at most `2` from its first corner. -/
theorem dinf_le_two_of_mem_plaqCorners {n : ℕ} [NeZero n] {x y : Site n} {μ ν : Fin 4} (hy : y ∈ plaqCorners x μ ν) : Blocks.dinf y x ≤ 2 := by
  have h : plaqCorners x μ ν ⊆ univ.filter fun z => Blocks.dinf z x ≤ 2 := by
    have h1 := dinf_add_unit x μ
    have h2 := dinf_add_unit x ν
    have h3 := dinf_add_unit (x + unit n μ) ν
    have h4 := Blocks.dinf_triangle (x + unit n μ + unit n ν) (x + unit n μ) x
    refine plaqCorners_subset_iff.2 ⟨?_, ?_, ?_, ?_⟩ <;> refine mem_filter.2 ⟨mem_univ _, ?_⟩
    · rw [Blocks.dinf_self]; omega
    all_goals omega
  exact (mem_filter.1 (h hy)).2

namespace DomainSeq

variable [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W W₁ W₂ : Finset (Site S.size)}
  {𝔱 : TransportRule G S} {hr : G.IsLogRadius r} {hG : G.LieInput} {α : ℝ} {V : Data G S}

/-- **A field with the data `V` equals the datum `V₀` on the bonds with no end in `Ω₁`** (Core, the proof of `lem:support`: `M⁰` is the identity). -/
theorem extend_eq_background {U : SupportField G W} (hU : U ∈ fieldsWithData hr D W V) {μ : Fin 4} {x : Site S.size} (h1 : x ∉ D.Ω 1)
    (h2 : x + unit _ μ ∉ D.Ω 1) : U.extend V.background μ x = V.background μ x := by
  by_cases hb : (μ, x) ∈ bondsIn W
  swap
  · exact SupportField.extend_of_notMem _ _ hb
  have hbW := mem_bondsIn.1 hb
  have e₁ := S.centre_cells_zero_cast x
  have e₂ := S.centre_cells_zero_cast_add_unit x μ
  have hL : (μ, x.cast S.cellNum_zero.symm) ∈ D.layerBonds 0 (Nat.zero_le _) := D.mem_layerBonds.2
    ⟨Or.inl (by rw [D.Ω_zero]; exact mem_univ _), fun h => h1 (e₁ ▸ h), fun h => h2 (e₂ ▸ h)⟩
  have h := hU 0 (Nat.zero_le _) _ hL ((congrArg (· ∈ W) e₁).mpr hbW.1) ((congrArg (· ∈ W) e₂).mpr hbW.2)
  rw [Scales.fieldAverage_zero_apply S hr (Nat.zero_le _) S.cellNum_zero, Site.cast_cast_symm] at h
  have h3 : V.background μ ((x.cast S.cellNum_zero.symm).cast S.cellNum_zero) = V 0 μ (x.cast S.cellNum_zero.symm) := GField.cast_apply_cast ..
  rw [Site.cast_cast_symm] at h3
  exact h.trans h3.symm

/-- A field which is the datum `V₀` on the bonds with no end in `Ω₁` is the continuation of its restriction. -/
theorem extend_restrict_background (hW : D.ContainsΩOneBonds W) {F : GField G S.size}
    (hF : ∀ μ x, x ∉ D.Ω 1 → x + unit _ μ ∉ D.Ω 1 → F μ x = V.background μ x) : (SupportField.restrict W F).extend V.background = F := by
  funext μ x
  by_cases hb : (μ, x) ∈ bondsIn W
  · rw [SupportField.extend_of_mem _ _ hb]; rfl
  · rw [SupportField.extend_of_notMem _ _ hb]
    exact (hF μ x (fun h => hb (hW (μ, x) (Or.inl h))) fun h => hb (hW (μ, x) (Or.inr h))).symm

section Two

variable (hRM : 2 * S.L ≤ R * S.L ^ e) (hWW : W₁ ⊆ W₂) (hnear : ∀ x y, y ∈ D.Ω 1 → Blocks.dinf x y ≤ 8 * S.L → x ∈ W₁)
include hRM hWW hnear

omit hRM hWW in
/-- A set which contains the sites near `Ω₁` contains the bonds with an end in `Ω₁`. -/
theorem containsΩOneBonds_of_near : D.ContainsΩOneBonds W₁ := by
  have hL := S.L_pos
  rintro ⟨μ, x⟩ (h | h)
  · exact mem_bondsIn.2 ⟨hnear x x h (by rw [Blocks.dinf_self]; omega), hnear _ x h ((dinf_add_unit x μ).trans (by omega))⟩
  · exact mem_bondsIn.2 ⟨hnear x _ h (((Blocks.dinf_comm _ _).trans_le (dinf_add_unit x μ)).trans (by omega)), hnear _ _ h (by rw [Blocks.dinf_self]; omega)⟩

/-- **A field on `W₁` continued to `W₂`** (Core, the proof of `lem:support`, the surjectivity): if there is a field `F₀` in `𝔘_{W₂}(α) ∩ 𝔙_{W₂}(V)`, a field of
`𝔘_{W₁}(α) ∩ 𝔙_{W₁}(V)`, continued by `V₀`, lies in it, and the difference of the two actions is that of `F₀` and its restriction. -/
theorem restrict_extend_mem_constraintSet {F₀ : SupportField G W₂} (hF₀ : F₀ ∈ constraintSet hr D W₂ hG α V) {Z : SupportField G W₁}
    (hZ : Z ∈ constraintSet hr D W₁ hG α V) :
    SupportField.restrict W₂ (Z.extend V.background) ∈ constraintSet hr D W₂ hG α V ∧
      (SupportField.restrict W₂ (Z.extend V.background)).action - Z.action =
        F₀.action - (SupportField.restrict W₁ (F₀.extend V.background)).action := by
  have hL := S.L_pos
  have hW₁ : D.ContainsΩOneBonds W₁ := containsΩOneBonds_of_near hnear
  have hW₂ : D.ContainsΩOneBonds W₂ := fun b hb => bondsIn_mono hWW (hW₁ b hb)
  set F := Z.extend V.background with hF
  set H := F₀.extend V.background with hH
  have aF : ∀ μ x, x ∉ D.Ω 1 → x + unit _ μ ∉ D.Ω 1 → F μ x = V.background μ x := fun μ x h1 h2 => extend_eq_background hZ.2 h1 h2
  have aH : ∀ μ x, x ∉ D.Ω 1 → x + unit _ μ ∉ D.Ω 1 → H μ x = V.background μ x := fun μ x h1 h2 => extend_eq_background hF₀.2 h1 h2
  have eF : (SupportField.restrict W₂ F).extend V.background = F := extend_restrict_background hW₂ aF
  have eH : (SupportField.restrict W₁ H).extend V.background = H := extend_restrict_background hW₁ aH
  -- the two fields agree on the bonds of a set without points of `Ω₁`
  have hFH : ∀ A : Finset (Site S.size), (∀ x ∈ A, x ∉ D.Ω 1) → EqOnBondsIn A F.toConfig H.toConfig := fun A hA b hb =>
    congrArg (fun g : G.carrier => (g : (Matrix (Fin N) (Fin N) ℂ)ˣ))
      ((aF _ _ (hA _ (mem_bondsIn.1 hb).1) (hA _ (mem_bondsIn.1 hb).2)).trans (aH _ _ (hA _ (mem_bondsIn.1 hb).1) (hA _ (mem_bondsIn.1 hb).2)).symm)
  -- a plaquette which is not contained in `W₁` has no corner in `Ω₁`
  have hcor : ∀ {x : Site S.size} {μ ν : Fin 4}, ¬ plaqCorners x μ ν ⊆ W₁ → ∀ y ∈ plaqCorners x μ ν, y ∉ D.Ω 1 := fun {x μ ν} h y hy hyΩ => h fun z hz => by
    have h1 := dinf_le_two_of_mem_plaqCorners hz
    have h2 := (Blocks.dinf_comm x y).trans_le (dinf_le_two_of_mem_plaqCorners hy)
    exact hnear z y hyΩ ((Blocks.dinf_triangle z x y).trans (by omega))
  refine ⟨⟨⟨fun j hj p hp => ?_, fun j hj b hb hbj => ?_⟩, fun j hj b hb h1 h2 => ?_⟩, ?_⟩
  · -- the plaquettes
    have hp2 : p ∈ plaquettesIn W₂ := plaquettesIn_mono inter_subset_left hp
    rw [SupportField.plaqDev_extend_congr 1 V.background _ hp2, eF]
    by_cases h : plaqCorners p.1 p.2.1 p.2.2 ⊆ W₁
    · have hp1 : p ∈ plaquettesIn (W₁ ∩ D.Ω j) :=
        mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1, subset_inter h ((mem_plaquettesIn.1 hp).2.trans inter_subset_right)⟩
      have h1 := hZ.1.1 j hj p hp1
      rwa [SupportField.plaqDev_extend_congr 1 V.background _ (plaquettesIn_mono inter_subset_left hp1)] at h1
    · have h1 := hF₀.1.1 j hj p hp
      rw [SupportField.plaqDev_extend_congr 1 V.background _ hp2] at h1
      rwa [plaqDev_congr (hFH _ (hcor h))]
  · -- the currents
    rw [SupportField.current_extend_congr _ hG 1 V.background _ hb, eF]
    by_cases h : b ∈ innerBondsIn W₁
    · have h1 := hZ.1.2 j hj b h hbj
      rwa [SupportField.current_extend_congr _ hG 1 V.background _ h] at h1
    · have h1 := hF₀.1.2 j hj b hb hbj
      rw [SupportField.current_extend_congr _ hG 1 V.background _ hb] at h1
      have hc : ∀ ν, ν ≠ b.1 → ∀ z, z ∈ plaqCorners b.2 ν b.1 ∨ z ∈ plaqCorners (b.2 - unit _ ν) ν b.1 → Blocks.dinf z b.2 ≤ 4 := fun ν _ z hz => by
        rcases hz with hz | hz
        · exact (dinf_le_two_of_mem_plaqCorners hz).trans (by norm_num)
        · have h3 := dinf_le_two_of_mem_plaqCorners hz
          have h4 := dinf_add_unit (b.2 - unit _ ν) ν
          rw [sub_add_cancel, Blocks.dinf_comm] at h4
          exact (Blocks.dinf_triangle z (b.2 - unit _ ν) b.2).trans (by omega)
      have hno : ∀ ν, ν ≠ b.1 → ∀ z, z ∈ plaqCorners b.2 ν b.1 ∨ z ∈ plaqCorners (b.2 - unit _ ν) ν b.1 → z ∉ D.Ω 1 := fun ν hν z hz hzΩ =>
        h (mem_innerBondsIn.2 fun ν' hν' => by
          have h5 : ∀ y, y ∈ plaqCorners b.2 ν' b.1 ∨ y ∈ plaqCorners (b.2 - unit _ ν') ν' b.1 → y ∈ W₁ := fun y hy =>
            hnear y z hzΩ ((Blocks.dinf_triangle y b.2 z).trans (by
              have h6 := hc ν' hν' y hy
              have h7 := (Blocks.dinf_comm b.2 z).trans_le (hc ν hν z hz)
              omega))
          exact ⟨fun y hy => h5 y (Or.inl hy), fun y hy => h5 y (Or.inr hy)⟩)
      have hbA : b ∈ innerBondsIn (univ.filter fun z => z ∉ D.Ω 1) := mem_innerBondsIn.2 fun ν hν =>
        ⟨fun z hz => mem_filter.2 ⟨mem_univ _, hno ν hν z (Or.inl hz)⟩, fun z hz => mem_filter.2 ⟨mem_univ _, hno ν hν z (Or.inr hz)⟩⟩
      rwa [current_congr_of_eqOnBondsIn _ hG (hFH _ fun x hx => (mem_filter.1 hx).2) hbA]
  · -- the data
    rw [eF]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · rw [← hF₀.2 0 hj b hb h1 h2]
      obtain ⟨μ, y⟩ := b
      have hy : (y.cast S.cellNum_zero).cast S.cellNum_zero.symm = y := Site.cast_symm_cast S.cellNum_zero.symm y
      have e₁ : (S.cells 0 (Nat.zero_le _)).centre y = y.cast S.cellNum_zero :=
        (congrArg (fun z : Site (S.cellNum 0) => (S.cells 0 (Nat.zero_le _)).centre z) hy).symm.trans (S.centre_cells_zero_cast _)
      have e₂ : (S.cells 0 (Nat.zero_le _)).centre (y + unit (S.cellNum 0) μ) = y.cast S.cellNum_zero + unit _ μ :=
        (congrArg (fun z : Site (S.cellNum 0) => (S.cells 0 (Nat.zero_le _)).centre (z + unit (S.cellNum 0) μ)) hy).symm.trans
          (S.centre_cells_zero_cast_add_unit _ μ)
      obtain ⟨-, h3, h4⟩ := D.mem_layerBonds.1 hb
      have h3' : y.cast S.cellNum_zero ∉ D.Ω 1 := fun h => h3 (e₁.symm ▸ h)
      have h4' : y.cast S.cellNum_zero + unit _ μ ∉ D.Ω 1 := fun h => h4 (e₂.symm ▸ h)
      rw [Scales.fieldAverage_zero_apply S hr hj S.cellNum_zero, Scales.fieldAverage_zero_apply S hr hj S.cellNum_zero]
      exact (aF μ _ h3' h4').trans (aH μ _ h3' h4').symm
    · have hcells : S.bondCells hj b ⊆ W₁ := D.bondCells_subset_of_mem_of_dinf_le hRM (fun x y hy h => hnear x y hy (h.trans (by omega))) hj hj1 le_rfl
        (Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1)
      exact hZ.2 j hj b hb (hcells (S.centre_mem_bondCells_left hj b)) (hcells (S.centre_mem_bondCells_right hj b))
  · -- the actions
    have hsub : plaquettesIn W₁ ⊆ plaquettesIn W₂ := plaquettesIn_mono hWW
    have hsum : ∀ K : GField G S.size, ∑ p ∈ plaquettesIn W₂, (actionTerm K.toConfig p.2.1 p.2.2 p.1).re =
        ∑ p ∈ plaquettesIn W₂ \ plaquettesIn W₁, (actionTerm K.toConfig p.2.1 p.2.2 p.1).re +
          ∑ p ∈ plaquettesIn W₁, (actionTerm K.toConfig p.2.1 p.2.2 p.1).re := fun K => (sum_sdiff hsub).symm
    rw [SupportField.action_congr V.background, SupportField.action_congr V.background Z, SupportField.action_congr V.background F₀,
      SupportField.action_congr V.background (SupportField.restrict W₁ H), eF, eH, ← hF, ← hH, hsum F, hsum H, add_sub_cancel_right, add_sub_cancel_right]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp2, hp1⟩ := mem_sdiff.1 hp
    have h := hcor fun h => hp1 (mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp2).1, h⟩)
    simp only [actionTerm, plaq_congr_of_bondsIn (hFH _ h) subset_rfl]

/-- **The axial minimisers on two supports** (Core, `lem:support` for `W₁ ⊂ W₂`): continued by the datum `V₀` they are the same field, for data which is regular
on the larger support. -/
theorem extend_axialMinimiser_eq [NeZero R] {a₀v a₁v B₃ B₃' : ℝ} (H₁ : MinimalOrbit hr D W₁ hG a₀v a₁v B₃) (H₂ : MinimalOrbit hr D W₂ hG a₀v a₁v B₃')
    (ha₁ : 0 ≤ a₁v) (hV : IsRegularData hr D W₂ V a₁v) :
    (axialMinimiser hr D W₁ hG 𝔱 a₀v a₁v V).extend V.background = (axialMinimiser hr D W₂ hG 𝔱 a₀v a₁v V).extend V.background := by
  have hW₁ : D.ContainsΩOneBonds W₁ := containsΩOneBonds_of_near hnear
  have hW₂ : D.ContainsΩOneBonds W₂ := fun b hb => bondsIn_mono hWW (hW₁ b hb)
  have hWL₁ : D.ContainsLayerBlocks W₁ := containsLayerBlocks_of_mem_of_dinf_le hRM fun x y hy h => hnear x y hy (h.trans (by omega))
  have hWL₂ : D.ContainsLayerBlocks W₂ := containsLayerBlocks_of_mem_of_dinf_le hRM fun x y hy h => hWW (hnear x y hy (h.trans (by omega)))
  have hV₁ : IsRegularData hr D W₁ V a₁v := fun j hj p hp hpW => hV j hj p hp (hpW.trans hWW)
  obtain ⟨⟨hU, hUm⟩, hUa⟩ := axialMinimiser_isMinimal_isAxialGaugeOn (𝔱 := 𝔱) hRM hWL₂ hW₂ H₂ ha₁ hV
  set U := axialMinimiser hr D W₂ hG 𝔱 a₀v a₁v V with hUdef
  set F := U.extend V.background with hF
  have eF : (SupportField.restrict W₁ F).extend V.background = F := extend_restrict_background hW₁ fun μ x h1 h2 => extend_eq_background hU.2 h1 h2
  have hreg : SupportField.restrict W₂ F ∈ regularFields D W₂ hG a₀v := by rw [hF, SupportField.restrict_extend]; exact hU.1
  have hmem : SupportField.restrict W₁ F ∈ constraintSet hr D W₁ hG a₀v V :=
    ⟨SupportField.restrict_mem_regularFields_of_subset hWW hreg, fun j hj b hb h1 h2 => by rw [eF]; exact hU.2 j hj b hb (hWW h1) (hWW h2)⟩
  have hmin : IsMinimal hr D W₁ hG a₀v V (SupportField.restrict W₁ F) := by
    refine ⟨hmem, fun Z hZ => ?_⟩
    obtain ⟨h1, h2⟩ := restrict_extend_mem_constraintSet hRM hWW hnear hU hZ
    have h3 : U.action ≤ (SupportField.restrict W₂ (Z.extend V.background)).action := hUm h1
    show (SupportField.restrict W₁ F).action ≤ Z.action
    linarith only [h2, h3]
  have hax : D.IsAxialGaugeOn W₁ 𝔱 hr V (SupportField.restrict W₁ F) := by
    unfold IsAxialGaugeOn
    rw [eF]
    exact hUa
  rw [← eq_axialMinimiser hRM hWL₁ hW₁ H₁ ha₁ hV₁ hmin hax, eF]

end Two

end DomainSeq

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n)

/-- The set `W⁺` contains the sites within two sides of a cube of `π₁` of `Ω₁`. -/
theorem mem_supportPlus_of_dinf_le {x y : Site C.size} (hy : y ∈ ℓ.Ω 1) (h : Blocks.dinf x y ≤ 2 * (C.M * C.L)) : x ∈ ℓ.supportPlus := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · rw [ℓ.supportPlus_of_ord_eq_zero h0]
    exact mem_univ x
  replace hn : 1 ≤ n := hn
  have hc : (C.pi 1 (hn.trans ℓ.ord_le)).cubeOf y ∈ (C.pi 1 (hn.trans ℓ.ord_le)).inner (ℓ.Ω 1) := by
    rw [← (ℓ.isUnion_Ω 1 hn).unionSites_inner, CubeGrid.mem_unionSites] at hy
    exact hy
  rw [ℓ.supportPlus_of_one_le hn, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
  exact ⟨_, hc, CubeGrid.near_of_dinf_le_mul_side (r := 2) (by rw [C.pi_side, pow_one, Blocks.dinf_comm]; exact h)⟩

/-- **The set `W⁺` of a label is a support of its sequence** (Core, `def:density`(i)), if `R₂ M₁ ≤ M`. -/
def supportPlusSupport {eM₁ R₂ : ℕ} (heM₁ : eM₁ ≤ C.mT + C.k) (h1 : eM₁ ≤ C.eM) (h2 : R₂ * C.L ^ eM₁ ≤ C.M) : ℓ.toDomainSeq.Support eM₁ heM₁ R₂ where
  sites := ℓ.supportPlus
  isUnion := by
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · rw [ℓ.supportPlus_of_ord_eq_zero h0]
      exact CubeGrid.isUnion_univ
    · rw [ℓ.supportPlus_of_one_le hn]
      exact (CubeGrid.isUnion_unionSites _).of_dvd (Scales.grid_side_dvd _ _ (by omega))
  mem_of_dinf_le x y hy h := ℓ.mem_supportPlus_of_dinf_le hy (h.trans (by
    calc R₂ * C.L ^ eM₁ * C.L ≤ C.M * C.L := Nat.mul_le_mul_right _ h2
      _ ≤ 2 * (C.M * C.L) := Nat.le_mul_of_pos_left _ (by norm_num)))

end Label

end WilsonLoop

end CoreLean

end
