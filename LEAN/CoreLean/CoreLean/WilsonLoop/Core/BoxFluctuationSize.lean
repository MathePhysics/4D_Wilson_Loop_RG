module

public import CoreLean.WilsonLoop.Core.BoxInnerLower
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.LastStageTested

/-!
# The size of the fluctuation field of the box

Let `U` have the averages `W = V^{(N)}` on the layers of the last stage. Then `W` in the gauge of the box is near the reference data `V_0` on all bonds of the box, and on the inner bonds the distance is
bounded by the action of `U` outside the old region (Core, the proof of `lem:box-test-action`, steps (1) and (3)).

* `Label.IsSmallOld.fieldAverage_boxReferenceField_of_outer`: the averages of the reference field outside the box are `V_n`.
* `exists_dev_boxGaugedData_le_action`: the bounds.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open LatticePath Blocks

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]

/-- **The averages of the reference field of the box are `V_n`** (Core, `def:box-fluctuation`(i), with `sec:free-data`) on the bonds of `T^{(n)}` next to the box with no end in it. -/
theorem Label.IsSmallOld.fieldAverage_boxReferenceField_of_outer {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)} (hdef : ℓ.IsBoxDefinedAt P X 𝔫 R s V) {b : Fin 4 × Site (C.cellNum n)}
    (hb₁ : (C.cells n ℓ.ord_le).centre b.2 ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n)) (hb₂ : (C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1) ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n))
    (hb₁' : (C.cells n ℓ.ord_le).centre b.2 ∉ ℓ.treatedBox P.toOperationParams X) (hb₂' : (C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1) ∉ ℓ.treatedBox P.toOperationParams X) :
    fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxReferenceField P X 𝔫 R s V) b.1 b.2 = V b.1 b.2 := by
  have hint : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n), x ∈ ℓ.componentInterior X := fun x hx => by
    obtain ⟨y, hy, hyx⟩ := mem_boxNbhd.1 hx
    have h3 : 1 ≤ C.M * C.R n := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (Nat.one_le_pow _ _ C.L_pos)
    have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
    exact hX.mem_componentInterior_of_dinf_le hy (by omega)
  have hΩ : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n), x ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω n := fun x hx => by
    rw [minimalSeq_Ω_of_le le_rfl]
    exact componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl (hint x hx)
  have hX₁ := componentInterior_subset _ (hint _ hb₁)
  have hX₂ := componentInterior_subset _ (hint _ hb₂)
  have hl : b ∈ (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2
    ⟨Or.inl (hΩ _ hb₁), by rw [CubeTestParams.freeSeq_Ω_succ]; exact notMem_empty _, by rw [CubeTestParams.freeSeq_Ω_succ]; exact notMem_empty _⟩
  have h1 := (CubeTestParams.freeMinimiser_spec hdef.2).1.1.2 n ℓ.ord_le b hl hX₁ hX₂
  have h2 : fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) b.1 b.2 = V b.1 b.2 := by
    have hcell := C.bondCells_subset ℓ.ord_le ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) hX₁ hX₂
    refine (fieldAverage_apply_congr_of_bondCells _ _ ℓ.ord_le b fun μ x hx hx' => ?_).trans (h1.trans ?_)
    · exact Subtype.ext (SupportField.eqOnBondsIn_extend 1 _ _ (μ, x) (mem_bondsIn.2 ⟨hcell hx, hcell hx'⟩))
    · rw [cubeData_self]
      exact (CubeTestParams.boxBackground_spec hdef.1).1.1.1 b fun h => (Scales.mem_bondsMeeting.1 h).elim hb₁' hb₂'
  have g₁ : ℓ.boxGaugeAt P X 𝔫 ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) ((C.cells n ℓ.ord_le).centre b.2) = 1 := boxGaugeAt_eq_one_of_notMem _ hb₁'
  have g₂ : ℓ.boxGaugeAt P X 𝔫 ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) ((C.cells n ℓ.ord_le).centre (b.2 + unit _ b.1)) = 1 := boxGaugeAt_eq_one_of_notMem _ hb₂'
  rw [boxReferenceField, fieldAverage_gauge]
  refine (congrArg₂ (fun u v : G.carrier => u * fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) b.1 b.2 * v⁻¹) g₁ g₂).trans ?_
  rw [one_mul, inv_one, mul_one, h2]

/-- **The distance of `V^{(N)}` from `V_0` on the bonds of the box** (Core, `lem:box-test-action`, steps (1) and (3)): let `U` be regular on the support of `X` for the sequence of the label with the
constant `β`, with the averages `W` on the layers of the last stage, and let the minimiser `U^r_0` of the box at `W_n` be regular with `α`. Then `W` in the gauge of the box is within
`C₀K'³(L^{2N}β + α)` of `V_0` on `𝐁_0`, and on the bonds in the box of the layers up to `h + 3` the square of the distance is at most `C₀K'⁴(A(χ_{X∖Z}, U) + (L^{2N}β)⁴ + (αL^{-2N})²)`. -/
theorem exists_dev_boxGaugedData_le_action {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL0 : 0 < L) :
    ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4)) (K' : ℕ), 1 ≤ K' →
      (∀ i (hi : i ≤ C.k), P.oldOrder n ≤ i → i ≤ n →
        SidesLE K' ((C.toScales.pointsAt i hi (ℓ.boxQ P.toOperationParams X (i + 1))).image (LatticeSymm.ofSignedPerm R : LatticeSymm (C.cellNum i)).site)) →
      ∀ (s : ℝ) (W : Data G C.toScales), ℓ.IsBoxDefinedAt P X 𝔫 R s (W n) → ∀ (U : GField G C.size) (α β : ℝ), 0 ≤ α → 0 ≤ β → α ≤ c → (C.L : ℝ) ^ (2 * P.depth) * β ≤ c →
      SupportField.restrict (ℓ.componentSupport X) U ∈ regularFields (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) 𝔫.cubeTest.hG β →
      ℓ.boxMinimiserAt P X 𝔫 R s (W n) ∈ regularFields (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG α →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X →
        fieldAverage C.toScales 𝔫.cubeTest.hr i hi U b.1 b.2 = W i b.1 b.2) →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi,
        dev (ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W i b.1 b.2 * (ℓ.boxReferenceData P X 𝔫 R s (W n) i b.1 b.2)⁻¹) ≤ C₀ * K' ^ 3 * ((C.L : ℝ) ^ (2 * P.depth) * β + α) ∧
        (i ≤ P.oldOrder n + 3 → (C.cells i hi).centre b.2 ∈ ℓ.treatedBox P.toOperationParams X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.treatedBox P.toOperationParams X →
          dev (ℓ.boxGaugedData P.toOperationParams X R (ℓ.boxReferenceData P X 𝔫 R s (W n)) W i b.1 b.2 * (ℓ.boxReferenceData P X 𝔫 R s (W n) i b.1 b.2)⁻¹) ^ 2 ≤ C₀ * K' ^ 4 *
            (regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig +
              ((C.L : ℝ) ^ (2 * P.depth) * β) ^ 4 + (α * (C.L : ℝ)⁻¹ ^ (2 * P.depth)) ^ 2)) := by
  obtain ⟨c, C₀, hc, hC₀, H⟩ := Label.IsSmallOld.exists_dev_box_le_action (N := N) hr hG L hL0
  refine ⟨c, C₀, hc, hC₀, ?_⟩
  intro K eMc C hL 𝔫 h𝔫 n ℓ P X hX R K' hK' hsides s W hdef U α β hα hβ hαc hβc hU hU₀ havg
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have hhn := hX.oldOrder_add_one_lt
  have hh1 := hX.isActive.one_le_oldOrder
  have hMS := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have hρ : 3 * C.L ^ n ≤ 7 * (C.M * C.R n * C.L ^ n) := by
    have h3 : 1 ≤ C.M * C.R n := Nat.mul_pos (Nat.one_le_pow _ _ C.L_pos) (Nat.one_le_pow _ _ C.L_pos)
    have h4 := Nat.mul_le_mul_right (C.L ^ n) h3
    omega
  set W₀ := ℓ.boxReferenceData P X 𝔫 R s (W n) with hW₀
  set t := ℓ.boxTreeGauge P.toOperationParams X R (W₀, W) with ht
  -- the averages in the gauge of the box
  have hav : ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C.cells i hi).centre b.2 ∈ ℓ.componentSupport X → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ ℓ.componentSupport X →
      fieldAverage C.toScales 𝔫.cubeTest.hr i hi (U.gauge t) b.1 b.2 = ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2 := fun i hi b hb h₁ h₂ => by
    rw [fieldAverage_gauge, Label.boxGaugedData_def, Data.gauge_apply_of_le _ _ hi, GField.gauge, GField.gauge, havg i hi b hb h₁ h₂]
  have hF : ∀ i (hi : i ≤ C.k), ∀ b : Fin 4 × Site (C.cellNum i), W₀ i b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr i hi (ℓ.boxReferenceField P X 𝔫 R s (W n)) b.1 b.2 := fun i hi b => by
    rw [hW₀, Label.boxReferenceData, Data.averages_apply_of_le _ _ hi]
  have hlay : ∀ i (hi : i ≤ C.k), ∀ b : Fin 4 × Site (C.cellNum i), b ∈ ℓ.boxTree P.toOperationParams X R i hi ∨ b ∈ hX.boxBonds hL i hi →
      fieldAverage C.toScales 𝔫.cubeTest.hr i hi (U.gauge t) b.1 b.2 = ℓ.boxGaugedData P.toOperationParams X R W₀ W i b.1 b.2 := fun i hi b hb => by
    have hbl : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi := hX.mem_layerBonds_stageLocalSeq_of_mem_treatedBox hL 𝔫
      (hb.elim (fun h => hX.boxTree_subset_layerBonds hL R i hi h) fun h => ((hX.mem_boxBonds hL).1 h).1) (hX.mem_bondsMeeting_treatedBox_of_mem hL hb)
    have hi1 : 1 ≤ i := by
      by_contra h0
      obtain rfl : i = 0 := by omega
      rcases hb with hb | hb
      · rw [Label.boxTree_eq_empty_of_not (by omega)] at hb
        exact notMem_empty _ hb
      · have := (hX.mem_boxBonds_cases hL hb).1
        omega
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 (hMS.hasCollar.mem_bondsWithin hMS.two_mul_L_le hi1 hbl)
    exact hav i hi b hbl h₁ h₂
  have hreg0 : ∀ x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n), x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) → x ∈ (hX.stageLocalSeq hL 𝔫 0).Ω (P.oldOrder n) := fun x hx hxQ => by
    have h1 := hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 hρ hx le_rfl (by omega) hxQ
    rw [hX.stageLocalSeq_depth_Ω hL 𝔫 (by omega)] at h1
    rwa [Label.IsSmallOld.stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le (by omega), Label.IsSmallOld.stageSeq_Ω, Label.stageΩ_of_le (by omega)]
  have hUpl : ∀ p : Site C.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ x ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n)) →
      (plaqDev (U.gauge t) p : ℝ) ≤ β * (C.spacing 0 / C.spacing (P.oldOrder n)) ^ 2 := fun p hp => by
    rw [plaqDev_gauge]
    have h1 := plaqDev_extend_le_of_mem_regularFields (hX.stageLocalSeq hL 𝔫 0) 𝔫.cubeTest.hG hβ hU U (j := P.oldOrder n) (by have := ℓ.ord_le; omega) (x := p.1) (ν := p.2.1) (ρ := p.2.2)
      fun x hx => mem_inter.2 ⟨hX.stageLocalSeq_Ω_one_subset hL 𝔫 0 ((hX.stageLocalSeq hL 𝔫 0).Ω_anti hh1 (hreg0 x (hp x hx).1 (hp x hx).2)), hreg0 x (hp x hx).1 (hp x hx).2⟩
    rwa [SupportField.extend_restrict] at h1
  have hFpl : ∀ p : Site C.size × Fin 4 × Fin 4, (∀ x ∈ plaqCorners p.1 p.2.1 p.2.2, x ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n)) →
      (plaqDev (ℓ.boxReferenceField P X 𝔫 R s (W n)) p : ℝ) ≤ α * (C.spacing 0 / C.spacing n) ^ 2 := fun p hp => by
    rw [Label.boxReferenceField, plaqDev_gauge]
    refine plaqDev_extend_le_of_mem_regularFields _ 𝔫.cubeTest.hG hα hU₀ 1 ℓ.ord_le (x := p.1) (ν := p.2.1) (ρ := p.2.2) fun x hx => ?_
    obtain ⟨y, hy, hyx⟩ := Label.mem_boxNbhd.1 (hp x hx)
    have h1 := hX.mem_componentInterior_of_dinf_le hy (hyx.trans hρ)
    refine mem_inter.2 ⟨Label.componentInterior_subset _ h1, ?_⟩
    rw [minimalSeq_Ω_of_le le_rfl]
    exact Label.componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl h1
  -- the bonds outside the box
  have hcen : ∀ y : Site (C.cellNum n), y ∈ surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)) →
      (C.cells n ℓ.ord_le).centre y ∈ ℓ.boxNbhd P.toOperationParams X (3 * C.L ^ n) ∧ (C.cells n ℓ.ord_le).centre y ∉ ℓ.boxQ P.toOperationParams X (P.oldOrder n) := fun y hy =>
    hX.mem_boxNbhd_and_notMem_boxQ hL ℓ.ord_le (by omega) le_rfl (Or.inr (Or.inr ⟨rfl, by
      rw [Label.IsSmallOld.boxQ_top]
      have e : (C.cells n ℓ.ord_le).cubeOf ((C.cells n ℓ.ord_le).centre y) = y := CubeGrid.cubeOf_centre _
      exact e.symm ▸ hy⟩))
  have hout : ∀ b ∈ bondsIn (surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X))), b.2 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
      b.2 + unit _ b.1 ∉ C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
      fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le (U.gauge t) b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxReferenceField P X 𝔫 R s (W n)) b.1 b.2 := fun b hb h₁ h₂ => by
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    rw [Scales.mem_pointsAt] at h₁ h₂
    have hΩ : ∀ y : Site (C.cellNum n), y ∈ surfaceNbhd (C.toScales.pointsAt n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X)) → (C.cells n ℓ.ord_le).centre y ∉ ℓ.treatedBox P.toOperationParams X →
        (C.cells n ℓ.ord_le).centre y ∈ (hX.stageLocalSeq hL 𝔫 P.depth).Ω n := fun y hy hyΛ =>
      hX.mem_stageLocalSeq_Ω_of_mem_boxNbhd hL 𝔫 hρ (hcen y hy).1 (by omega) le_rfl fun h => hyΛ (hX.boxQ_subset_treatedBox _ h)
    have hempty : (hX.stageLocalSeq hL 𝔫 P.depth).Ω (n + 1) = ∅ := DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
    have hsup : (hX.stageLocalSeq hL 𝔫 P.depth).Ω n ⊆ ℓ.componentSupport X := ((hX.stageLocalSeq hL 𝔫 P.depth).Ω_anti (by omega)).trans (hX.stageLocalSeq_Ω_one_subset hL 𝔫 P.depth)
    have e₁ := hav n ℓ.ord_le b ((DomainSeq.mem_layerBonds _).2 ⟨Or.inl (hΩ _ hb₁ h₁), by rw [hempty]; exact notMem_empty _, by rw [hempty]; exact notMem_empty _⟩)
      (hsup (hΩ _ hb₁ h₁)) (hsup (hΩ _ hb₂ h₂))
    rw [e₁, hX.boxGaugedData_apply_of_notMem hL W₀ W fun h => (Scales.mem_bondsMeeting.1 h).elim h₁ h₂,
      hX.fieldAverage_boxReferenceField_of_outer hL hdef (hcen _ hb₁).1 (hcen _ hb₂).1 h₁ h₂]
  have hT : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.boxTree P.toOperationParams X R i hi,
      fieldAverage C.toScales 𝔫.cubeTest.hr i hi (U.gauge t) b.1 b.2 = fieldAverage C.toScales 𝔫.cubeTest.hr i hi (ℓ.boxReferenceField P X 𝔫 R s (W n)) b.1 b.2 := fun i hi b hb => by
    rw [hlay i hi b (Or.inl hb), ← hF i hi b]
    exact (hX.isBoxTreeGauge_boxTreeGauge hL R W₀ W).2 i hi b hb
  have hact : regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) (U.gauge t).toConfig =
      regionAction (fun _ ↦ 1) (plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X)) U.toConfig := by
    have hlt : ∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X) \ plaquettesIn (ℓ.Z (P.oldOrder n) ∩ (C.pi n ℓ.ord_le).unionSites X), p.2.1 < p.2.2 := fun p hp => (mem_plaquettesIn.1 (mem_sdiff.1 hp).1).1
    rw [regionAction_eq_sum _ hlt, regionAction_eq_sum _ hlt]
    exact sum_congr rfl fun p _ => by rw [plaqDev_gauge]
  intro i hi b hb
  have key := H rfl hX hL R hK' hsides hT hout hα hβ hαc hβc hUpl hFpl i hi b hb
  rwa [hact, hlay i hi b (Or.inr hb), ← hF i hi b] at key

end CoreLean.WilsonLoop
