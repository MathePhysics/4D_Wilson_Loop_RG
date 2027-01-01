module

public import CoreLean.WilsonLoop.Core.StageBondCells
public import CoreLean.WilsonLoop.Core.StageBondRow
public import CoreLean.WilsonLoop.Core.StageCoordinateMove
public import CoreLean.WilsonLoop.Core.ThirdOuterCases

/-!
# The data of the label in a component as moves of the real data

Core, `lem:label-data-complex`, in the form which `eq:third-constraint` uses: on every bond of a layer of the label in the set `X^{∼-1}` of a component the data at the pair are a small move of the real data of the centre, and the latter are regular in the blocks of the bond.

## Main statements

* `Label.IsSmallOld.realLabelData_zero_eq_of_stage`: a stage changes the real data on its own bonds only.
* `HasSupportMovedMinimiser.exists_isMoveOn_labelData`: **the data of the label as moves**.
* `Label.IsSmallOld.isInteriorRegular_bondCells`: **regularity in the blocks of a bond**.

## References

* Core, `lem:label-data-complex`, `lem:label-data-real`(i), `eq:third-constraint`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Label.IsSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

omit [NeZero N] in
/-- **A stage changes the real data on its own bonds only** (Core, `def:label-data`(iii)): on a bond which belongs to the same layer of the stages `0` and `m`, the real data of the label are those of the stage `m`. -/
theorem realLabelData_zero_eq_of_stage (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {i m : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (h₀ : b ∈ (hX.stageSeq hL 0).layerBonds i hi) (h₁ : b ∈ (hX.stageSeq hL m).layerBonds i hi) : hX.realLabelData hL 𝔫 V B 0 i b.1 b.2 = hX.realLabelData hL 𝔫 V B m i b.1 b.2 := by
  have key : ∀ k ≤ m, hX.realLabelData hL 𝔫 V B 0 i b.1 b.2 = hX.realLabelData hL 𝔫 V B k i b.1 b.2 := by
    intro k
    induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans ?_
      have hb : b ∈ (hX.stageSeq hL (k + 1)).layerBonds i hi := by
        obtain ⟨h, -, -⟩ := (DomainSeq.mem_layerBonds _).1 h₀
        obtain ⟨-, h', h''⟩ := (DomainSeq.mem_layerBonds _).1 h₁
        exact (DomainSeq.mem_layerBonds _).2 ⟨h.imp (hX.stageΩ_mono (Nat.zero_le _) i ·) (hX.stageΩ_mono (Nat.zero_le _) i ·), fun h ↦ h' (hX.stageΩ_mono hk _ h), fun h ↦ h'' (hX.stageΩ_mono hk _ h)⟩
      by_cases hm : P.oldOrder n + k < n
      · rw [hX.realLabelData_of_lt hL 𝔫 hm, realStageStep]
        rcases eq_or_ne i (P.oldOrder n + k) with rfl | hne
        · refine stageFieldData_apply_of_notMem fun hmem ↦ ?_
          rw [hX.fine_stageCoordinateSets] at hmem
          have h : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + k) hm := (mem_map' _).1 hmem
          rw [hX.stageFineBonds_eq hL hm] at h
          exact (mem_sdiff.1 h).2 hb
        · exact congrFun₂ (stageFieldData_of_ne hne) _ _
      · rw [hX.realLabelData_of_not_lt hL 𝔫 hm, hX.realLabelData_of_not_lt hL 𝔫 (by omega)]
  exact key m le_rfl

omit [NeZero N] in
/-- **Regularity in the blocks of a bond** (Core, `lem:label-data-real`(i), `eq:third-constraint`): let the real data of the label in `X` be regular with the constant `a` on the support of the component. Then they are regular inside the layers of the label on the blocks of the ends of every bond of a layer of the label in `X^{∼-1}`. Off `W⁺` the bond is one of
the layer zero, and its blocks, which are two points, contain no plaquette. -/
theorem isInteriorRegular_bondCells (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {V : Data G C.toScales} {a : ℝ} (ha : 0 ≤ a) (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X) V a)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) (hbI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X)) : V.IsInteriorRegular ℓ.toDomainSeq (C.bondCells hi b) a := by
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · -- two points contain no plaquette
    refine Data.isInteriorRegular_of_forall_lt (D := ℓ.toDomainSeq) ha fun j hj y μ ν hμν _ hpW ↦ absurd hpW fun hpW ↦ ?_
    obtain ⟨h₁, h₂, h₃, -, -⟩ := DomainSeq.centre_mem_plaqCornerSites hj y μ ν
    have hend {x : Site C.size} (hx : x ∈ C.bondCells hi b) : x = (C.cells 0 hi).centre b.2 ∨ x = (C.cells 0 hi).centre (b.2 + unit _ b.1) := by
      have h : (C.cells 0 hi).cubeOf x = x.cast C.cellNum_zero.symm := by
        have h' := CubeGrid.cubeOf_centre (g := C.cells 0 hi) (x.cast C.cellNum_zero.symm)
        rwa [C.centre_cells_zero_cast x] at h'
      refine (Scales.mem_bondCells.1 hx).imp (fun e ↦ ?_) fun e ↦ ?_ <;>
        exact (C.centre_cells_zero_cast x).symm.trans (congrArg (C.cells 0 hi).centre (h.symm.trans e))
    have hinj {u v : Site (C.cellNum j)} (h : (C.cells j hj).centre u = (C.cells j hj).centre v) : u = v := CubeGrid.centre_injective (g := C.cells j hj) h
    have h2 := C.two_le_cellNum j
    have : Fact (1 < C.cellNum j) := ⟨h2⟩
    have n₁ : y ≠ y + unit _ μ := fun h ↦ by
      have h' := congrFun h μ
      simp [unit] at h'
    have n₂ : y ≠ y + unit _ ν := fun h ↦ by
      have h' := congrFun h ν
      simp [unit] at h'
    have n₃ : y + unit _ μ ≠ y + unit _ ν := fun h ↦ by
      have h' := congrFun h μ
      simp [unit, hμν.ne] at h'
    rcases hend (hpW h₁) with e₁ | e₁ <;> rcases hend (hpW h₂) with e₂ | e₂ <;> rcases hend (hpW h₃) with e₃ | e₃
    · exact n₁ (hinj (e₁.trans e₂.symm))
    · exact n₁ (hinj (e₁.trans e₂.symm))
    · exact n₂ (hinj (e₁.trans e₃.symm))
    · exact n₃ (hinj (e₂.trans e₃.symm))
    · exact n₃ (hinj (e₂.trans e₃.symm))
    · exact n₂ (hinj (e₁.trans e₃.symm))
    · exact n₁ (hinj (e₁.trans e₂.symm))
    · exact n₁ (hinj (e₁.trans e₂.symm))
  -- the blocks lie in the support of the component
  have hcI : C.bondCells hi b ⊆ ℓ.componentInterior X := C.bondCells_subset hi ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells hi ℓ.ord_le hin)) hI₁ hI₂
  have hcW : C.bondCells hi b ⊆ ℓ.componentSupport X := fun x hx ↦ mem_inter.2 ⟨componentInterior_subset X (hcI hx),
    ℓ.hasCollar_supportPlus.bondCells_subset C.two_mul_L_le_mul_pow_eM hi hi₀ le_rfl (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1) hx⟩
  intro j hj p hp hpW
  refine hV.isInteriorRegular 𝔫.cubeTest.hr ha j hj p (fun x hx ↦ ?_) (hpW.trans hcW)
  obtain ⟨hx₀, hx₁⟩ := mem_sdiff.1 (hp hx)
  have hjn : j ≤ n := by
    by_contra h
    have h' : x ∈ ℓ.Ω j := hx₀
    rw [ℓ.Ω_of_lt j (not_le.1 h)] at h'
    exact notMem_empty x h'
  have hs : ∀ k, x ∈ (hX.stageSeq hL 0).Ω k ↔ x ∈ ℓ.Ω k := fun k ↦ by rw [stageSeq_Ω, stageΩ_zero]
  exact mem_sdiff.2 ⟨mem_inter.2 ⟨(hs j).2 hx₀, (minimalΩ_of_le hjn).ge (componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hjn (hcI (hpW hx)))⟩, fun h ↦ hx₁ ((hs (j + 1)).1 (DomainSeq.localisedSeq_Ω_subset (j + 1) h))⟩

end Label.IsSmallOld

section Moves

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The data of the label in a component as moves of the real data** (Core, `lem:label-data-complex`): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number `c_⋄ > 0`, with the following property. Let the data of the component at the centre be regular with the constant `2a` at every stage and its coordinates at most `y`, let the data `W` of
the last stage be a move of those of the centre by at most `y`, `K_⋄^N y ≤ c_⋄`, and let the data of every stage at the coordinates `A` be on its own layer a move by at most `δ` of those at the coordinates zero. Then on the bonds of the layers of the label in `X^{∼-1}` the data of the label are moves of the real data by at most `(3/2)(K_⋄^N y + δ)`. -/
theorem HasSupportMovedMinimiser.exists_isMoveOn_labelData (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
        {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z → ∀ {y : ℝ}, 0 < y → Kc ^ P.depth * y ≤ c → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y) → ∀ {W : ComplexData N C.toScales},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) y (W i)) → ∀ {A : Label.StageForms N C n P} {δ : ℝ}, 0 ≤ δ →
      (∀ (m : ℕ) (hm : P.oldOrder n + m < n), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le) (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m (P.oldOrder n + m)) δ (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m))) → Kc ^ P.depth * y + δ ≤ 1 / 16 →
      ∀ i (hi : i ≤ C.k), G.IsMoveOn (ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (ℓ.componentInterior X)) ((hX.realLabelData hL 𝔫 Z.data Z.coord 0).toComplex i) (3 / 2 * (Kc ^ P.depth * y + δ)) (hX.pairLabelData hL 𝔫 Z W A 0 i) := by
  obtain ⟨Kc, Cgm, c₀, hKc, -, hc₀, H⟩ := hS.exists_isMovedStage
  refine ⟨Kc, c₀, hKc, hc₀, fun eMc hMc a ha hac ↦ ?_⟩
  obtain ⟨c, hc, H⟩ := H hMc a ha hac
  refine ⟨min c c₀, lt_min hc hc₀, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX Z hZ y hy hyc hZy W hW A δ hδ hA hs i hi b hb
  obtain ⟨hbℓ, hbI⟩ := mem_inter.1 hb
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  have hpow : 1 ≤ Kc ^ P.depth := one_le_pow₀ hKc
  have hy' : y ≤ Kc ^ P.depth * y := le_mul_of_one_le_left hy.le hpow
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hlie₀ : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  -- the stages at the coordinates zero
  obtain ⟨-, hst⟩ := H h𝔫 (hX := hX) (hL := hL) hZ (fun m hm ↦ (hZy m hm).trans (hy'.trans (hyc.trans (min_le_right _ _)))) hy (hyc.trans (min_le_left _ _)) hW (A := fun _ _ ↦ 0) (fun _ _ _ _ ↦ hlie₀) fun m hm ↦ by
    rw [zero_sub, norm_neg]
    exact hZy m hm
  have h₀ : b ∈ (hX.stageSeq hL 0).layerBonds i hi := by
    rw [DomainSeq.mem_layerBonds] at hbℓ ⊢
    simp only [IsSmallOld.stageSeq_Ω, stageΩ_zero]
    exact hbℓ
  have hloc {m : ℕ} (hm : b ∈ (hX.stageSeq hL m).layerBonds i hi) : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi := by
    obtain ⟨k₀, k₁, k₂⟩ := (DomainSeq.mem_layerBonds _).1 hm
    have h {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) (hxi : x ∈ (hX.stageSeq hL m).Ω i) : x ∈ (hX.stageLocalSeq hL 𝔫 m).Ω i :=
      mem_inter.2 ⟨hxi, (minimalΩ_of_le hin).ge (componentInterior_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le hin hx)⟩
    exact (DomainSeq.mem_layerBonds _).2 ⟨k₀.imp (h hI₁) (h hI₂), fun h ↦ k₁ (DomainSeq.localisedSeq_Ω_subset (i + 1) h), fun h ↦ k₂ (DomainSeq.localisedSeq_Ω_subset (i + 1) h)⟩
  have hδ' : 3 / 2 * (Kc ^ P.depth * y + δ) = 3 / 2 * (Kc ^ P.depth * y) + 3 / 2 * δ := by ring
  rcases hX.mem_layerBonds_or_exists_stageFineBonds hL hbℓ with hN | ⟨m, hm, e, hbm⟩
  · -- the bond keeps its layer
    obtain ⟨B, hB, hBn, eB⟩ := hW i hi b (hloc hN)
    refine ⟨B, hB, by linarith only [hBn, hy', hy, hδ, hδ'], ?_⟩
    rw [hX.pairLabelData_zero_eq_of_mem_layerBonds hL 𝔫 Z h₀ hN, eB, Data.toComplex_apply, Data.toComplex_apply, hX.realLabelData_zero_eq_of_stage hL 𝔫 h₀ hN, hX.realLabelData_of_not_lt hL 𝔫 (by omega)]
  · -- the bond is one of the stage `m`
    subst e
    have hbm' : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := hbm
    have hmb : b ∈ (hX.stageSeq hL m).layerBonds (P.oldOrder n + m) hi := by
      rw [hX.stageFineBonds_eq hL hm] at hbm'
      exact (mem_sdiff.1 hbm').1
    have hmd : m ≤ P.depth := by omega
    have h₁ : G.IsMoveOn {b} ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex (P.oldOrder n + m)) (Kc ^ P.depth * y) (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m (P.oldOrder n + m)) :=
      ((hst m hmd).isMoveOn (P.oldOrder n + m) hi).mono (singleton_subset_iff.2 (hloc hmb)) (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKc (Nat.sub_le _ _)) hy.le)
    have h₂ : G.IsMoveOn {b} (hX.pairLabelData hL 𝔫 Z W (fun _ _ ↦ 0) m (P.oldOrder n + m)) δ (hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m)) := (hA m hm).mono (singleton_subset_iff.2 (hloc hmb)) le_rfl
    obtain ⟨B, hB, hBn, eB⟩ := h₁.trans hG h₂ hs b (mem_singleton_self b)
    refine ⟨B, hB, hBn, ?_⟩
    rw [hX.pairLabelData_zero_eq_of_stage hL 𝔫 Z h₀ hmb, eB, Data.toComplex_apply, Data.toComplex_apply, hX.realLabelData_zero_eq_of_stage hL 𝔫 h₀ hmb]

end Moves

end CoreLean.WilsonLoop

end
