module

public import CoreLean.WilsonLoop.Core.DensityMinimiserSetting
public import CoreLean.WilsonLoop.Core.LabelExtension
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.OperationLocality
public import CoreLean.WilsonLoop.Core.StepReferenceConstant
public import CoreLean.WilsonLoop.Core.StepReferenceFamily
public import CoreLean.WilsonLoop.Core.WLRegime

/-!
# The configurations of the label and the factor of the old region

`lem:component-factor-monotone`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): for a
small and old component `X` and fields as in `lem:label-data-real`, the configuration `c^{(0)}_X` of
`def:label-data` belongs to the set `𝒦_Z` of `def:component-factor` for `Z = Z_h ∩ X`, at the fields
of `Z`.  So the action of its plaquettes in `Z` is at least `a_Z`, which `lem:old-region-factor`
uses.

The configuration is the minimal configuration in the axial gauge of the sequence of a stage
localised to `X`, on the support `X ⊇ Z^{∼1}`.  Near the old region this sequence is that of the
label of the order `h` from which `ℓ` arises (`Label.ExtendsIn`), and the data are the field `F`.

## Main statements

* `Label.IsSmallOld.stageLocalSeq_agreeIn_of_extendsIn`: the sequence of every stage agrees with
  that of the label of the order `h` on `W_h^{∼2}`.
* `Label.IsSmallOld.componentNbhd_subset_oldNbhd`: `Z^{∼1} ⊆ W_h^{∼1}` for `Z ⊆ Z_h ∩ X`.
* `Label.IsSmallOld.localMinimiser_mem_componentConfigs`: the minimiser of a stage, for regular data
  which are `F` near the old region, belongs to `𝒦_Z`.
* `HasSupportMovedMinimiser.exists_realLabelConfig_mem_componentConfigs`:
  **`lem:component-factor-monotone`(iii)**.

## Implementation notes

* **The label of the order `h`.**  The set `Z = Z_h ∩ X` belongs to the label of the order `h` from
  which `ℓ` arises by steps and operations; it is any label `ℓ₀` of this order with
  `ℓ.ExtendsIn ℓ₀ X`, as in `Core/OldRegionFields.lean`.
* **The set `Z`** is any union of cubes of `π_h` in `Z_h ∩ X`: `Z_h ∩ X` itself, as in the Core, or
  one of its connected components.
* **The stage.**  The Core has the stage `0`; the statements hold for every stage.
* **The block size** of the sequence is `M_c`, not that of the labels; the definition of `𝒦_Z`
  admits it (`Label.componentConfigs`).

## References

* Core, `lem:component-factor-monotone`, `def:component-factor`, `def:label-data`,
  `lem:label-data-real`, `def:successive-sequences`, `lem:old-region-factor`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
  {ℓ₀ : Label C (P.oldOrder n)} (hA : ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X))
  {Z : Finset (C.pi (P.oldOrder n) ℓ₀.ord_le).Idx}
include hX hA

/-- **The sequence of every stage is that of the label of the order `h` on `W_h^{∼2}`** (Core, the
proof of `lem:component-factor-monotone`(iii)): there the localisation to `X` removes nothing from
the domains of the orders `i ≤ h`, and the domains of the orders `i > h` are empty. -/
theorem stageLocalSeq_agreeIn_of_extendsIn (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (m : ℕ) :
    (hX.stageLocalSeq hL 𝔫 m).AgreeIn ℓ₀.toDomainSeq (ℓ.oldNbhd X (P.oldOrder n) 2) := by
  have h₂₃ : ℓ.oldNbhd X (P.oldOrder n) 2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 :=
    Label.oldNbhd_mono (by norm_num)
  refine ((hX.stageLocalSeq_agreeIn_depth hL 𝔫 m).mono h₂₃).trans fun i ↦ ?_
  rcases le_or_gt i (P.oldOrder n) with hi | hi
  · ext x
    simp only [mem_inter, and_congr_left_iff]
    intro hx
    refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ (hA.mem_Ω_iff hi
      (hX.oldNbhd_oldOrder_three_subset_unionSites (h₂₃ hx)))
    · simp only [stageLocalSeq, DomainSeq.localisedSeq_Ω, stageSeq_Ω] at h
      rw [stageΩ_of_le (hi.trans (Nat.le_add_right _ _)), reducedΩ_of_le_oldOrder hi] at h
      exact (mem_inter.1 h).1
    · obtain _ | i := i
      · rw [DomainSeq.Ω_zero]
        exact mem_univ x
      · exact hX.boxHalfSeq_Ω_subset hL 𝔫 _ (hX.mem_boxHalfSeq_Ω_succ hL hi hx h)
  · have h := (hX.disjoint_oldNbhd_stageLocalSeq_depth_Ω hL 𝔫).mono h₂₃
      (DomainSeq.Ω_anti _ (Nat.succ_le_of_lt hi))
    rw [disjoint_iff_inter_eq_empty.1 h.symm, toDomainSeq_Ω, ℓ₀.Ω_of_lt i hi, empty_inter]

/-- **`Z ⊆ W_h`** for `Z ⊆ Z_h ∩ X` (Core, `def:treated-components`(iii)). -/
theorem unionSites_subset_oldNbhd
    (hZ : (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ.oldNbhd X (P.oldOrder n) 0 := fun x hx ↦ by
  obtain ⟨hxZ, hxX⟩ := mem_inter.1 (hZ hx)
  refine Label.inter_Z_subset_oldNbhd hX.oldOrder_lt 0 (mem_inter.2 ⟨mem_compl.2 fun h ↦ ?_, hxX⟩)
  have := Finset.ext_iff.1 (hA.sets _ le_rfl).2.1 x
  simp only [mem_inter, hxX, and_true] at this
  exact mem_compl.1 hxZ (this.1 h)

/-- **`Z^{∼1} ⊆ W_h^{∼1}`** for `Z ⊆ Z_h ∩ X`, the operations of `𝗋_h` and of `𝗋_{h+1}`: the second
grid is the coarser one. -/
theorem componentNbhd_subset_oldNbhd
    (hZ : (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X) :
    ℓ₀.componentNbhd Z 1 ⊆ ℓ.oldNbhd X (P.oldOrder n) 1 := by
  have hh := hX.oldOrder_lt.trans_le ℓ.ord_le
  refine (CubeGrid.enlargeSites_mono _ 1 (hX.unionSites_subset_oldNbhd hA hZ)).trans
    ((CubeGrid.enlargeSites_subset_of_dvd
      (C.r_side_dvd_r_of_le (Nat.le_succ _) hh) le_rfl _).trans ?_)
  rw [Label.oldNbhd_of_lt hX.oldOrder_lt, CubeGrid.enlargeSites_unionSites,
    Label.oldNbhd_of_lt hX.oldOrder_lt]
  exact Subset.rfl

/-- **The set `W⁺` of the label of the order `h` near the old region** (Core, `def:label`,
`def:component-measure`): its part in `W_h^{∼1}` lies in the support `X ∩ W⁺`, as the two labels
have the same `Ω₁` in `X`, and `W⁺ = Ω₁^{∼2}` with the cubes of `π₁`. -/
theorem oldNbhd_inter_supportPlus_subset :
    ℓ.oldNbhd X (P.oldOrder n) 1 ∩ ℓ₀.supportPlus ⊆ ℓ.componentSupport X := fun x hx ↦ by
  obtain ⟨hx₁, hx₀⟩ := mem_inter.1 hx
  have hh := hX.oldOrder_lt
  have h₁ := hX.isActive.one_le_oldOrder
  have hn : 1 ≤ n := h₁.trans hh.le
  have hside : (C.pi 1 (h₁.trans ℓ₀.ord_le)).side = C.M * C.L := by rw [C.pi_side, pow_one]
  rw [ℓ₀.supportPlus_of_one_le h₁, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter] at hx₀
  obtain ⟨c, hc, hcx⟩ := hx₀
  -- the centre of a cube of `Ω₁` near `x` lies in `X`, where the domains agree
  set y := (C.pi 1 (h₁.trans ℓ₀.ord_le)).centre c with hy
  have hcy : (C.pi 1 (h₁.trans ℓ₀.ord_le)).cubeOf y = c := CubeGrid.cubeOf_centre _
  have hyΩ : y ∈ ℓ₀.Ω 1 := by
    rw [← (ℓ₀.isUnion_Ω 1 h₁).unionSites_inner, CubeGrid.mem_unionSites, hcy]
    exact hc
  have hxy : Blocks.dinf x y ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
    have h := CubeGrid.near_cubeOf_iff_dinf_centre_le.1 hcx.symm
    have h₂ : 3 * (C.M * C.L) ≤ C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := by
      have hR : 1 ≤ C.R (P.oldOrder n + 1) := Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'
      have hL₂ : C.L * C.L ≤ C.L ^ (P.oldOrder n + 1) := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right C.L_pos (by omega)
      calc 3 * (C.M * C.L) ≤ C.L * (C.M * C.L) := Nat.mul_le_mul_right _ C.three_le_L
        _ = C.M * 1 * (C.L * C.L) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hL₂
    rw [hside] at h
    exact h.trans (by omega)
  have hyX : y ∈ (C.pi n ℓ.ord_le).unionSites X :=
    hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num)
      (Label.mem_oldNbhd_succ_of_dinf_le hh hx₁ hxy)
  have hyΩ' : y ∈ ℓ.Ω 1 :=
    (mem_inter.1 ((hA.sets 1 h₁).1.superset (mem_inter.2 ⟨hyΩ, hyX⟩))).1
  refine mem_componentSupport.2 ⟨hX.oldNbhd_subset_unionSites le_rfl hh (by norm_num) hx₁, ?_⟩
  rw [← (ℓ.isUnion_Ω 1 hn).unionSites_inner, CubeGrid.mem_unionSites] at hyΩ'
  rw [ℓ.supportPlus_of_one_le hn, CubeGrid.mem_unionSites, Cubes.mem_enlargeIter]
  exact ⟨c, by rwa [← hcy], hcx⟩

/-- **Data which are `F` at the bonds of the layers with an end in `W_h^{∼1}` equal the data of the
fields of `Z`** (`Label.IsComponentData`; Core, the proof of
`lem:component-factor-monotone`(iii)). -/
theorem isComponentData_of_stage (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {m : ℕ}
    (hZ : (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    {F V : Data G C.toScales}
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) →
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V i b.1 b.2 = F i b.1 b.2) :
    ℓ₀.IsComponentData Z F V := by
  have hW₀ := hX.unionSites_subset_oldNbhd hA hZ
  have key {i : ℕ} (hi : i ≤ P.oldOrder n) {b : Fin 4 × Site (C.cellNum i)}
      (hb : b ∈ ℓ₀.toDomainSeq.layerBonds i (hi.trans ℓ₀.ord_le))
      (hbZ : b ∈ C.bondsMeeting i (hi.trans ℓ₀.ord_le) ((C.pi _ ℓ₀.ord_le).unionSites Z)) :
      V i b.1 b.2 = F i b.1 b.2 := by
    have hb₁ := Scales.bondsMeeting_mono (hW₀.trans (Label.oldNbhd_mono zero_le_one)) hbZ
    have hb₂ := bondsMeeting_oldNbhd_subset_bondsWithin (hi.trans ℓ₀.ord_le) (by omega) 1 hb₁
    exact hV i _ b (((hX.stageLocalSeq_agreeIn_of_extendsIn hA hL 𝔫 m).mem_layerBonds_iff hb₂).2 hb)
      (Scales.bondsWithin_mono (Label.oldNbhd_mono (by norm_num)) hb₂) hb₁
  refine ⟨fun k hk b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact key hk.le (mem_inter.1 hb).1 (mem_inter.1 hb).2
  · exact key le_rfl (mem_inter.1 hb).2 (mem_componentBonds.1 (mem_inter.1 hb).1).1

variable [NeZero N] [CompactSpace G.carrier]

/-- **The minimal configuration of a stage belongs to `𝒦_Z`** (Core, the proof of
`lem:component-factor-monotone`(iii)): for `Z ⊆ Z_h ∩ X`, the numbers of the stages being those of
the densities, and data `V` on `X` which are regular with the constant `a ≤ a^v_1` and equal to `F`
at the bonds of the layers with an end in `W_h^{∼1}`, the minimal configuration in the axial gauge
of the sequence of the stage `m`, on the support `X ∩ W⁺ ⊇ Z^{∼1} ∩ W⁺`, belongs to the set `𝒦_Z` at
the data `F` of the fields of `Z`. -/
theorem localMinimiser_mem_componentConfigs (hL : 28 ≤ C.L) {c : DensityConstants C G} {g : ℕ → ℝ}
    (hS : (c.stageNumbers g).MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} (ha : a ≤ c.minimiser.a₁v)
    (hZ : (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)
    {m : ℕ} {F V : Data G C.toScales}
    (hreg : IsRegularData c.hr (hX.stageLocalSeq hL (c.stageNumbers g) m)
      (ℓ.componentSupport X) V a)
    (hV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL (c.stageNumbers g) m).layerBonds i hi,
      b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) →
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → V i b.1 b.2 = F i b.1 b.2) :
    (hX.localMinimiser hL (c.stageNumbers g) m V).extend V.background ∈
      ℓ₀.componentConfigs Z c heM₁ a F := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have hreg' := hreg.mono (ha.trans hS.a₁v_eq.ge)
  have hsub := hX.componentNbhd_subset_oldNbhd hA hZ
  have h₁₂ : ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 :=
    Label.oldNbhd_mono (by norm_num)
  rw [localMinimiser, H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq]
  exact mem_componentConfigs (le_refl c.eMc) (hS.stageSupport hX hL m)
    ((inter_subset_inter hsub subset_rfl).trans (hX.oldNbhd_inter_supportPlus_subset hA))
    ((hX.stageLocalSeq_agreeIn_of_extendsIn hA hL _ m).mono (hsub.trans h₁₂)) hreg
    (hX.isComponentData_of_stage hA hL _ hZ hV) (H.isMinimal_axialMinimiser c.𝔱 hreg')
    (H.isAxialGaugeOn_axialMinimiser c.𝔱 hreg')

end Label.IsSmallOld

/-! ### Fields as in `lem:label-data-real` -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {L eMc : ℕ} {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers}
  {c₉ B₈ c₁₀ C₁₄ : ℝ} {Q : LocalisedBackgroundConstants}

/-- **A property of the log radius and the numbers of `thm:minimiser` holds at equal pairs.**  The
type of the numbers depends on the log radius, so run data share them with a setting by an equality
of pairs `(r_G, K)`. -/
theorem MinimiserConstants.of_sigma_eq {L : ℕ}
    {p : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r L → Prop} {r r' : ℝ}
    {K : MinimiserConstants G r L} {K' : MinimiserConstants G r' L}
    (e : (⟨r, K⟩ : Σ r, MinimiserConstants G r L) = ⟨r', K'⟩) {hr' : G.IsLogRadius r'}
    (h : p r' hr' K') (hr : G.IsLogRadius r) : p r hr K := by
  cases e
  exact h

/-- **The numbers of the stages of densities with the numbers `K`**: for constants of densities
whose numbers of `thm:minimiser` are `K`, with the block size `M_c ≤ M₂`, the numbers of the stages
satisfy the conditions of the minimisers, both for the numbers of the constants and for `K`. -/
theorem DensityConstants.minimiserSetting_of_sigma_eq {C : CubeSystem} (c : DensityConstants C G)
    {K : MinimiserConstants G r C.L} (hK : K.IsMinimalOrbit hr hG)
    (hcK : (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, K⟩) (hM₂ : c.eMc ≤ C.eM₂)
    (g : ℕ → ℝ) : (c.stageNumbers g).MinimiserSetting c.minimiser c.hr c.hG c.eMc ∧
      (c.stageNumbers g).MinimiserSetting K hr hG c.eMc := by
  have hSc : (c.stageNumbers g).MinimiserSetting c.minimiser c.hr c.hG c.eMc :=
    c.minimiserSetting (MinimiserConstants.of_sigma_eq
      (p := fun _ hr K ↦ K.IsMinimalOrbit hr hG) hcK hK _) hM₂
  exact ⟨hSc, MinimiserConstants.of_sigma_eq
    (p := fun _ hr K ↦ (c.stageNumbers g).MinimiserSetting K hr hG c.eMc) hcK.symm hSc _⟩

/-- **`lem:component-factor-monotone`(iii)** (Core): for a small and old component `X` and fields as
in `lem:label-data-real`, every configuration `c^{(m)}_X` of `def:label-data`, in particular
`c^{(0)}_X`, belongs to the set `𝒦_Z` of `def:component-factor`, `Z ⊆ Z_h ∩ X`, at the field `F`.

The numbers, the constants and the conditions on the size of the fields are those of
`HasSupportMovedMinimiser.exists_isRegularData_realLabelData`.  The densities have the numbers `K`
of `thm:minimiser` (with the log radius), the block size `M_c = L^{eMc} ≤ M₂` and the mean
transports.  `Z_h` belongs to a label `ℓ₀` of the order `h` from which `ℓ` arises in `X`. -/
theorem HasSupportMovedMinimiser.exists_realLabelConfig_mem_componentConfigs
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      0 < cX ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (hCL : C.L = L) (c : DensityConstants C G),
      (⟨c.r, c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → c.eMc = eMc →
      c.eMc ≤ C.eM₂ → c.historyTests.UsesMeanTransports →
      ∀ (g : ℕ → ℝ) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)
        (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X (c.stageNumbers g).cubeTest.hG),
      hX.IsRealFields hL (c.stageNumbers g) ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL (c.stageNumbers g) K Kd c₉ B₈ ε R V V.toConfig B'
          F.toComplex ∧
        ∀ (ℓ₀ : Label C (P.oldOrder n)), ℓ.ExtendsIn ℓ₀ ((C.pi n ℓ.ord_le).unionSites X) →
        ∀ Z : Finset (C.pi (P.oldOrder n) ℓ₀.ord_le).Idx,
          (C.pi _ ℓ₀.ord_le).unionSites Z ⊆ ℓ₀.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X →
        ∀ m, P.oldOrder n + m ≤ n →
          (hX.realLabelConfig hL (c.stageNumbers g) W B m).extend
              (hX.realLabelData hL (c.stageNumbers g) W B m).background ∈
            ℓ₀.componentConfigs Z c heM₁ (2 * P.aStar) F := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  have ha₁ := K.a₁v_pos
  refine ⟨min a₀ (K.a₁v / 2), δ, by positivity, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₀, haa₁⟩ := le_min_iff.1 haa
  obtain ⟨c₁₀', cX, hc₁₀', hle, hcX, H⟩ := H a ha haa₀
  refine ⟨c₁₀', cX, hc₁₀', hle, hcX, ?_⟩
  intro C hL hCL c hcK heMc hM₂ h𝔱 g heM₁ n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hreal
  subst hCL heMc
  obtain ⟨hSc, hSK⟩ := c.minimiserSetting_of_sigma_eq hK hcK hM₂ g
  have hac : 2 * P.aStar ≤ c.minimiser.a₁v := by
    have : c.minimiser.a₁v = K.a₁v :=
      congrArg (fun σ : Σ r, MinimiserConstants G r C.L ↦ σ.2.a₁v) hcK
    linarith
  obtain ⟨W, hW, hreg⟩ := H C hL _ hSK h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hreal
  exact ⟨W, hW, fun ℓ₀ hA Z hZ m hm ↦ hX.localMinimiser_mem_componentConfigs hA hL hSc hac hZ
    (hreg m hm) fun _ _ _ hb hbY hbW ↦
      Label.IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hW B hb hbY hbW⟩

end CoreLean.WilsonLoop
