module

public import CoreLean.HolomorphicEstimates
public import CoreLean.WilsonLoop.Core.LabelDataComplexFamily
public import CoreLean.WilsonLoop.Core.LabelDataOrders
public import CoreLean.WilsonLoop.Core.OldRegionRowGrowth

/-!
# The data of a component at the averages `e^{i𝔠}V` — `prop:wilson-local-complex`, Step 1

In the proof of `prop:wilson-local-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) the data `𝖵^{(m)}_X` of a small and old component `X`
at the complex averages `e^{i𝔠}V` are compared with those at the real averages `V` and the same
fields `B'`, `B_j`.  On the bonds of the layers the first are `e^{iB_+}` times the second.  At
vanishing fields the bound of `B_+` is that of `Core/WilsonLocalComplexRows.lean`, with the factor
`a_i/a_n` in the layer `i`; the rest vanishes at `𝔠 = 0` and at vanishing fields, and
`lem:holomorphic-estimates`(i) bounds it by the product of the two sizes.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.labelDataFamily`: the data of the stages as a function of
  the coordinates `(𝔠, (B', gB))` of `lem:label-data-complex`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_labelDataFamily_eq`: the comparison.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_lastStageData_spacing`:
  the data of the last stage at `B' = 0`, with the factor `a_i/a_n` on the bonds with an end in
  `Λ_X`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.labelDataFamily_apply_eq_of_mem_oldNbhd`: on the bonds with
  an end in `W_h^{∼1}` the data are `F`, whatever the averages and the fields.
* `CoreLean.WilsonLoop.norm_quotient_sub_quotient_le`,
  `CoreLean.GaugeGroup.exists_expU_mul_of_differentiableOn`: the mixed variation of the quotients
  of a holomorphic family of units, and its logarithm.

## Implementation notes

The Core states Step 1 with the bound `12ϑ_c a_i/a_n` at vanishing fields and bounds the stage
fields by `lem:label-data-complex` alone.  Here the two contributions to `B_+` are kept apart: the
second one has no factor `a_i/a_n`, but the factor `‖x‖/r_⋄` of the fields.

## References

* Core, `prop:wilson-local-complex`, Step 1, `lem:label-data-complex`, `def:label-data`,
  `lem:holomorphic-estimates`(i), `prop:box-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.IsSmallOld

variable {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The data at the bonds of the old region -/

section Geometry

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

/-- **The data of the last stage read `F` or nothing on the bonds of `Λ_X` outside `𝐁_0`** (Core,
`def:label-data`(i)): at a bond with an end in `Λ_X` which is not in `𝐁_0` they do not depend on
`M^n(𝐔)`, `V_0[𝐔]` and `B'`. -/
theorem lastStageData_apply_eq_of_mem_treatedBox {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hbΛ : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P X))
    (hb₀ : b ∉ hX.boxBonds hL i hi) (F : ComplexData N C.toScales)
    (Vn Vn' : Config N (C.cellNum n)) (V₀ V₀' : ComplexData N C.toScales)
    (B B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) :
    hX.lastStageData hL 𝔫 Vn V₀ B F i b.1 b.2 = hX.lastStageData hL 𝔫 Vn' V₀' B' F i b.1 b.2 := by
  unfold lastStageData
  by_cases hb : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
  swap
  · simp only [ComplexData.piecewise_apply_of_notMem hi hb]
  simp only [ComplexData.piecewise_apply_of_mem hi hb, ComplexData.piecewise_apply_of_notMem hi hb₀]
  by_cases hW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · exact (ComplexData.piecewise_apply_of_mem
      (B := fun i hi ↦ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) hi hW).trans
      (ComplexData.piecewise_apply_of_mem
        (B := fun i hi ↦ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) hi hW).symm
  · exact absurd hbΛ (hX.notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds hL 𝔫 hb hb₀ hW)

include hX in
/-- `W_h^{∼1}` lies in `Λ_X`. -/
theorem oldNbhd_oldOrder_one_subset_treatedBox :
    ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ ℓ.treatedBox P X :=
  (oldNbhd_mono (by norm_num)).trans (hX.oldNbhd_subset_oldNbhd le_rfl
    hX.isActive.oldOrder_lt_baseOrder (by have := hX.isActive.baseOrder_add_one_lt; omega)
      (k := 1) (by norm_num) |>.trans (oldNbhd_mono (by norm_num)))

omit hX in
/-- **The bonds of `𝖻(D_j)` have no end in a set at a distance of more than `a_j` from the
complement of `Z''_{j+1}`** (Core, `def:reduced-regions`): they meet `D_j`, which lies in this
complement. -/
theorem notMem_bondsMeeting_of_mem_stageFineBonds_of_distGE {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.stageFineBonds P X j hj)
    {A : Finset (Site C.size)} {D : ℕ} (hD : C.L ^ j < D)
    (hdist : DistGE D A (ℓ.reducedRegion P X (j + 1))ᶜ) :
    b ∉ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le A := by
  have hout {x : Site C.size} (hx : x ∈ ℓ.stageDomain P X j) :
      x ∈ (ℓ.reducedRegion P X (j + 1))ᶜ := by
    obtain ⟨hxX, hxD⟩ := mem_inter.1 hx
    exact mem_compl.2 ((mem_reducedΩ_iff_of_mem_unionSites (by omega) hxX).1 (mem_sdiff.1 hxD).1)
  have hnot {x y : Site C.size} (hx : x ∈ ℓ.stageDomain P X j) (hxy : dinf y x ≤ C.L ^ j) :
      y ∉ A :=
    hdist.notMem_of_dinf_le (hout hx) (fun h ↦ disjoint_left.1 (hdist.disjoint (by omega)) h
      (hout hx)) (hxy.trans hD.le)
  have hd := (C.cells _ (hj.trans_le ℓ.ord_le).le).dinf_centre_add_unit_le b.2 b.1
  rw [C.cells_side] at hd
  have hd' := hd
  rw [dinf_comm] at hd'
  rcases Scales.mem_bondsMeeting.1 (mem_stageFineBonds.1 hb).1 with h | h <;>
    refine fun h' ↦ (Scales.mem_bondsMeeting.1 h').elim ?_ ?_
  · exact hnot h (by simp)
  · exact hnot h hd'
  · exact hnot h hd
  · exact hnot h (by simp)

include hX hL in
/-- **The bonds of `𝖻(D_j)`, `j > h`, have no end in `W_h^{∼7}`** (Core, `def:reduced-regions`):
`W_h^{∼7} ⊂ W_{h+1}`, and `W_{h+1}^{∼1} ⊂ Z''_{h+2}`. -/
theorem notMem_bondsMeeting_oldNbhd_seven_of_mem_stageFineBonds {j : ℕ} (hhj : P.oldOrder n < j)
    (hj : j < n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    b ∉ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.oldNbhd X (P.oldOrder n) 7) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h2 := hX.isActive.baseOrder_add_one_lt
  have hM : 1 ≤ C.M := pow_pos C.L_pos _
  have hsub : ℓ.oldNbhd X (P.oldOrder n) 7 ⊆ ℓ.oldNbhd X (P.oldOrder n + 1) 0 :=
    hX.oldNbhd_subset_oldNbhd_succ le_rfl (by omega) (by norm_num)
  obtain ⟨D, hD, hdist⟩ : ∃ D, C.L ^ j < D ∧ DistGE D (ℓ.oldNbhd X (P.oldOrder n) 7)
      (ℓ.reducedRegion P X (j + 1))ᶜ := by
    rcases (Nat.succ_le_of_lt hhj).eq_or_lt with rfl | hhj
    · refine ⟨_, ?_, (hX.distGE_oldNbhd_reducedRegion_succ (by omega) (by omega)).mono le_rfl hsub
        subset_rfl⟩
      exact (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)).trans_le
        ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 28)).trans
          (C.mul_pow_le_M_mul_R_mul_pow hL _))
    · refine ⟨_, ?_, (hX.distGE_reducedRegion_succ hL (by omega) hj).mono le_rfl ?_ subset_rfl⟩
      · rw [mul_assoc]
        have := Nat.le_mul_of_pos_left (C.L ^ j) hM
        omega
      · exact (hsub.trans (oldNbhd_mono (Nat.zero_le _))).trans
          ((hX.oldNbhd_one_subset_reducedRegion_succ (by omega) (by omega)).trans
            (hX.reducedRegion_mono (by omega) hhj))
  exact notMem_bondsMeeting_of_mem_stageFineBonds_of_distGE hhj.le hj hb hD hdist

include hX hL in
/-- **The bonds of `𝖻(D_j)` have no end in `W_h^{∼1}`** (Core, `def:reduced-regions`, for
`prop:wilson-local-complex`, Step 1: "`B_+ = 0` on the bonds with an end in `W_h^{∼1}`"). -/
theorem notMem_bondsMeeting_oldNbhd_of_mem_stageFineBonds {j : ℕ} (hhj : P.oldOrder n ≤ j)
    (hj : j < n) {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    b ∉ C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.oldNbhd X (P.oldOrder n) 1) := by
  rcases hhj.eq_or_lt with rfl | hlt
  · have h1 := hX.isActive.oldOrder_lt_baseOrder
    refine notMem_bondsMeeting_of_mem_stageFineBonds_of_distGE le_rfl hj hb
      (D := 2 * (C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1))) ?_ (by
        rw [reducedRegion_of_le_baseOrder (j := P.oldOrder n + 1) (by omega) h1 (by omega),
          Nat.add_sub_cancel]
        exact distGE_oldNbhd hj 1 2)
    have h₂ : C.L ^ P.oldOrder n < C.L ^ (P.oldOrder n + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    have h₃ := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
    omega
  · exact fun h ↦ hX.notMem_bondsMeeting_oldNbhd_seven_of_mem_stageFineBonds hL hlt hj hb
      (Scales.bondsMeeting_mono (oldNbhd_mono (by norm_num)) h)

/-- **The recursion leaves the data at a bond which belongs to no `𝖻(D_j)`** (Core,
`def:label-data`(iii)): if a bond of a layer of the stage `m` is in none of the sets `𝖻(D_j)`,
`j ≥ h + m`, it is a bond of the same layer of the last stage, and the datum there is that of the
last stage. -/
theorem pairLabelData_apply_of_forall_notMem [NeZero N] [CompactSpace G.carrier]
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales) (A : StageForms N C n P)
    {m : ℕ} (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbf : ∀ m' (hm' : P.oldOrder n + m' < n) (e : i = P.oldOrder n + m'),
      (b.1, b.2.cast (congrArg C.cellNum e)) ∉ ℓ.stageFineBonds P X (P.oldOrder n + m') hm') :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∧
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = W i b.1 b.2 := by
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  induction hm using Nat.decreasingInduction with
  | self => exact ⟨hb, by rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]⟩
  | of_succ m hm ih =>
    obtain ⟨hb', e⟩ := hX.pairLabelData_apply_of_notMem hL Z W A (by omega : _ < n) hb
      (hbf m (by omega))
    exact ⟨(ih hb').1, e.trans (ih hb').2⟩

/-- **The data of every stage at the bonds with an end in `W_h^{∼1}` are those of the last stage**
(Core, `prop:wilson-local-complex`, Step 1). -/
theorem pairLabelData_apply_of_mem_oldNbhd [NeZero N] [CompactSpace G.carrier]
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales) (A : StageForms N C n P)
    {m : ℕ} (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∧
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = W i b.1 b.2 :=
  hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z W A hm hi hb fun m' hm' e hbf ↦ by
    subst e
    exact hX.notMem_bondsMeeting_oldNbhd_of_mem_stageFineBonds hL (Nat.le_add_right _ _) hm' hbf hbW

/-- **The data of every stage at the bonds of the layers above `h` with an end in `W_h^{∼7}` are
those of the last stage** (Core, `prop:wilson-local-complex`, Step 1). -/
theorem pairLabelData_apply_of_mem_oldNbhd_seven [NeZero N] [CompactSpace G.carrier]
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (W : ComplexData N C.toScales) (A : StageForms N C n P)
    {m : ℕ} (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) (hhi : P.oldOrder n < i)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 7)) :
    b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∧
      hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = W i b.1 b.2 :=
  hX.pairLabelData_apply_of_forall_notMem hL 𝔫 Z W A hm hi hb fun m' hm' e hbf ↦ by
    subst e
    exact hX.notMem_bondsMeeting_oldNbhd_seven_of_mem_stageFineBonds hL hhi hm' hbf hbW

include hX hL in
/-- **The bonds of `𝖻(D_j)` start at a distance of at least `½σ` from `W_h^{∼2}`**, `σ` the side
of the cubes of `𝗋_{h+1}` (Core, `prop:wilson-local-complex`, Step B, (B1)(iv)): they meet the
complement of `Z''_{j+1} ⊃ W_h^{∼3}`. -/
theorem le_two_mul_dinf_centre_of_mem_stageFineBonds {j : ℕ} (hhj : P.oldOrder n ≤ j) (hj : j < n)
    {b : Fin 4 × Site (C.cellNum j)} (hb : b ∈ ℓ.stageFineBonds P X j hj) {w : Site C.size}
    (hw : w ∈ ℓ.oldNbhd X (P.oldOrder n) 2) :
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) ≤
      2 * dinf w ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2) := by
  have h1 := hX.isActive.oldOrder_lt_baseOrder
  have h₃ := C.mul_pow_le_M_mul_R_mul_pow hL (P.oldOrder n + 1)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) := ⟨_, rfl⟩
  rw [← hσ] at h₃ ⊢
  have hpos : 0 < C.L ^ (P.oldOrder n + 1) := pow_pos C.L_pos _
  rcases hhj.eq_or_lt with rfl | hlt
  · -- the sites within `½σ` of `W_h^{∼2}` are at a distance of more than `a_h` from `Z''_{h+1}ᶜ`
    by_contra hlt
    have hd : DistGE (σ / 2) (siteNbhd (ℓ.oldNbhd X (P.oldOrder n) 2) (σ / 2))
        (ℓ.reducedRegion P X (P.oldOrder n + 1))ᶜ := by
      intro x hx y hy
      obtain ⟨v, hv, hxv⟩ := mem_siteNbhd.1 hx
      have h := distGE_oldNbhd (ℓ := ℓ) (X := X) hj 2 1 v hv y (by
        rwa [reducedRegion_of_le_baseOrder (j := P.oldOrder n + 1) (by omega) h1 (by omega),
          Nat.add_sub_cancel] at hy)
      rw [one_mul, ← hσ] at h
      have := dinf_triangle v x y
      rw [dinf_comm v x] at this
      omega
    have h₂ := Nat.pow_succ (n := C.L) (m := P.oldOrder n)
    have h₄ : 28 * C.L ^ P.oldOrder n ≤ C.L ^ (P.oldOrder n + 1) := by
      rw [h₂, mul_comm]
      exact Nat.mul_le_mul_left _ hL
    refine notMem_bondsMeeting_of_mem_stageFineBonds_of_distGE le_rfl hj hb (by omega) hd
      (Scales.mem_bondsMeeting.2 (.inl (mem_siteNbhd.2 ⟨w, hw, ?_⟩)))
    rw [dinf_comm]
    omega
  · -- the bond starts outside `W_h^{∼7}`
    have hd := distGE_oldNbhd (ℓ := ℓ) (X := X) hX.oldOrder_lt 2 5 w hw _ (mem_compl.2 fun h ↦
      hX.notMem_bondsMeeting_oldNbhd_seven_of_mem_stageFineBonds hL hlt hj hb
        (Scales.mem_bondsMeeting.2 (.inl h)))
    rw [← hσ] at hd
    omega

end Geometry

end Label.IsSmallOld

/-! ### The rows of the last stage -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}

/-- **The rows `B̂_N` at zero fields** (Core, `prop:wilson-local-complex`, Step 1:
"`‖B̂_N(c')‖ ≤ 12ϑ_c a_i/a_n`"): there is `c > 0`, depending on `G` and `L` only, with the following
property.  In the setting of `prop:box-pair` at `ε`, with `C₂₄M⁷ε ≤ c`, let `M^n(𝐔) = e^{i𝔠}V` with
`‖𝔠‖_∞ ≤ ρ_c ≤ ε`.  Then at `B' = 0` the data `𝖵^{(N)}_X[𝐔]` are `e^{iY}𝖵^{(N)}_X[U]` on the bonds
of the layers of `𝒮^X_N`, with `Y` in `𝔤^c`, `‖Y‖ ≤ 6C₂₄M⁷ρ_c`, and `‖Y‖ ≤ 6C₂₄M⁷ρ_c a_i/a_n` at the
bonds of the layer `i` with an end in `Λ_X`. -/
theorem MinimiserConstants.IsBoxPairConstants.exists_isMoveOn_lastStageData_spacing
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) (hC₂₄ : 1 ≤ C₂₄) :
    ∃ c : ℝ, 0 < c ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ → ∀ t : RetainedGauge.TransportRule,
      𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG t →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X) (ε rc : ℝ), 0 < rc → rc ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (W : Config N (C.cellNum n)),
      G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X)) V.toConfig rc W →
      ∀ (F : ComplexData N C.toScales) (i : ℕ) (hi : i ≤ C.k),
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F i)
          (6 * (C₂₄ * (C.M : ℝ) ^ 7 * rc))
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V W 0 F i) ∧
        G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩
            C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X))
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F i)
          (6 * (C₂₄ * (C.M : ℝ) ^ 7 * rc) * (C.spacing i / C.spacing n))
          (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V W 0 F i) := by
  obtain ⟨c, hc, H⟩ := hbox.exists_isMoveOn_boxPairReferenceAt_spacing (by linarith)
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 h₁₄ hsm V hV R W hW F i hi
  have hbox (i) (hi : i ≤ C.k) := H C hL 𝔫 h𝔫 hM₂ t ht n ℓ P X hX ε rc hrc hrcε h16 h5 h₁₄ hsm V hV
    R W hW i hi
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 :=
    one_le_pow₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne'))
  have hx := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hC₂₄ hM) hrc.le
  have hsn := C.spacing_pos n
  have hsi := C.spacing_pos i
  constructor
  · refine hX.isMoveOn_lastStageData hL 𝔫 hG F (by positivity)
      (hW.mono subset_rfl (by linarith)) (fun i hi b hb ↦ ?_) i hi
    obtain ⟨Y, hY, hYn, hYe⟩ := hbox i hi b hb
    obtain ⟨hin, -⟩ := hX.le_and_mem_bondsWithin_of_mem (R := R) hL (.inr hb)
    exact ⟨Y, hY, hYn.trans (mul_le_of_le_one_right (by positivity)
      ((div_le_one hsn).2 (C.spacing_monotone hin))), by simpa using hYe⟩
  · intro b hb
    obtain ⟨-, hbΛ⟩ := mem_inter.1 hb
    have hself {u v : GLN} (h : v = u) : ∃ A ∈ G.lieC, ‖A‖ ≤
        6 * (C₂₄ * (C.M : ℝ) ^ 7 * rc) * (C.spacing i / C.spacing n) ∧
          v = expU (Complex.I • A) * u :=
      ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; positivity, by simp [h]⟩
    by_cases hb₀ : b ∈ hX.boxBonds hL i hi
    swap
    · exact hself (hX.lastStageData_apply_eq_of_mem_treatedBox hL 𝔫 hi hbΛ hb₀ F _ _ _ _ _ _)
    by_cases hbd : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi
    · obtain ⟨Y, hY, hYn, hYe⟩ := hbox i hi b hb₀
      refine ⟨Y, hY, hYn, ?_⟩
      simp only [Label.IsSmallOld.lastStageDataAt, Label.IsSmallOld.lastStageData,
        ComplexData.piecewise_apply_of_mem hi hbd,
        ComplexData.piecewise_apply_of_mem hi hb₀]
      simpa using hYe
    · refine hself ?_
      simp only [Label.IsSmallOld.lastStageDataAt, Label.IsSmallOld.lastStageData,
        ComplexData.piecewise_apply_of_notMem hi hbd]

/-! ### The mixed variation of a quotient -/

/-- **The mixed variation of a quotient of holomorphic families of units** (Core,
`lem:holomorphic-estimates`(i), as used in the proof of `prop:wilson-local-complex`, Step 1): if `D`
is holomorphic on the product of the balls of radius `ϱ` and stays within `q ≤ 1/8` of a unit `E`,
then the quotients `D(x, y) D(0, y)⁻¹` at `y` and at `0` differ by at most `12 q ‖x‖‖y‖/ϱ²`. -/
theorem norm_quotient_sub_quotient_le {E₁ E₂ R : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedRing R] [NormedAlgebra ℂ R]
    {D : E₁ × E₂ → Rˣ} (E : Rˣ) {ϱ q : ℝ} (hϱ : 0 < ϱ) (hq : q ≤ 1 / 8)
    (hD : DifferentiableOn ℂ (fun p ↦ (D p : R)) (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ))
    (hE : ∀ p ∈ Metric.ball (0 : E₁) ϱ ×ˢ Metric.ball (0 : E₂) ϱ, ‖((D p * E⁻¹ : Rˣ) : R) - 1‖ ≤ q)
    {x : E₁} (hx : x ∈ Metric.ball 0 ϱ) {y : E₂} (hy : y ∈ Metric.ball 0 ϱ) :
    ‖((D (x, y) * (D (0, y))⁻¹ : Rˣ) : R) - ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R)‖ ≤
      12 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ) := by
  have h₁ : (0 : E₁) ∈ Metric.ball (0 : E₁) ϱ := Metric.mem_ball_self hϱ
  have h₂ : (0 : E₂) ∈ Metric.ball (0 : E₂) ϱ := Metric.mem_ball_self hϱ
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hE (0, 0) ⟨h₁, h₂⟩)
  have hk {x : E₁} (hx : x ∈ Metric.ball 0 ϱ) :
      ‖((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1‖ ≤ 3 * q := by
    have h := Units.norm_mul_inv_sub_one_le _ _ (hE (x, 0) ⟨hx, h₂⟩) (hE (0, 0) ⟨h₁, h₂⟩)
      (by linarith)
    rw [← Units.val_mul, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at h
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  -- the difference before the division by `D(0, y)`
  have hest := (RelativeAverage.holomorphic_estimates (M := 6 * q)
    (f := fun p : E₁ × E₂ ↦ ((D p * E⁻¹ : Rˣ) : R) -
      ((D (p.1, 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, p.2) * E⁻¹ : Rˣ) : R)) hϱ hϱ ?_ ?_).1 ?_ ?_
      x hx y hy
  · have hv := Units.norm_mul_inv_sub_one_le (1 : R) _ (by simp : ‖(1 : R) - 1‖ ≤ 0)
      (hE (0, y) ⟨h₁, hy⟩) (by linarith)
    have hv' : (0 + q) / (1 - q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    set f := ((D (x, y) * E⁻¹ : Rˣ) : R) -
      ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, y) * E⁻¹ : Rˣ) : R)
    have e : ((D (x, y) * (D (0, y))⁻¹ : Rˣ) : R) - ((D (x, 0) * (D (0, 0))⁻¹ : Rˣ) : R) =
        f + f * (1 * ((D (0, y) * E⁻¹)⁻¹ : Rˣ) - 1) := by
      rw [one_mul, mul_sub, mul_one, add_sub_cancel, sub_mul, ← Units.val_mul, ← Units.val_mul,
        ← Units.val_mul, mul_inv_cancel_right, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left]
    rw [e]
    calc _ ≤ ‖f‖ + ‖f‖ * 1 := (norm_add_le _ _).trans (by
          gcongr
          exact (norm_mul_le _ _).trans (by gcongr; exact hv.trans hv'))
      _ ≤ 2 * (6 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ)) := by linarith
      _ = _ := by ring
  · have hD₁ : DifferentiableOn ℂ (fun p : E₁ × E₂ ↦ (D (p.1, 0) : R))
        (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ) :=
      hD.comp (differentiable_fst.prodMk (differentiable_const _)).differentiableOn
        fun p hp ↦ ⟨hp.1, h₂⟩
    have hD₂ : DifferentiableOn ℂ (fun p : E₁ × E₂ ↦ (D (0, p.2) : R))
        (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ) :=
      hD.comp ((differentiable_const _).prodMk differentiable_snd).differentiableOn
        fun p hp ↦ ⟨h₁, hp.2⟩
    simp only [Units.val_mul]
    exact (hD.mul_const _).sub ((hD₁.mul_const _).mul (hD₂.mul_const _))
  · intro x' hx' y' hy'
    have e : ((D (x', y') * E⁻¹ : Rˣ) : R) -
        ((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) * ((D (0, y') * E⁻¹ : Rˣ) : R) =
        (((D (x', y') * E⁻¹ : Rˣ) : R) - 1) - (((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1) -
          (((D (x', 0) * (D (0, 0))⁻¹ : Rˣ) : R) - 1) * (((D (0, y') * E⁻¹ : Rˣ) : R) - 1) -
          (((D (0, y') * E⁻¹ : Rˣ) : R) - 1) := by noncomm_ring
    have h := hE (x', y') ⟨hx', hy'⟩
    have h' := hE (0, y') ⟨h₁, hy'⟩
    dsimp only
    rw [e]
    calc _ ≤ q + 3 * q + 3 * q * q + q :=
          (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add h (hk hx'))) ((norm_mul_le _ _).trans
              (mul_le_mul (hk hx') h' (norm_nonneg _) (by positivity))))) h')
      _ ≤ 6 * q := by nlinarith
  · intro x'
    simp only
    rw [← Units.val_mul, ← mul_assoc, inv_mul_cancel_right, sub_self]
  · intro y'
    simp only
    rw [mul_inv_cancel, Units.val_one, one_mul, sub_self]

omit [NeZero N] in
/-- **The move between two members of a holomorphic family** (Core, `prop:wilson-local-complex`,
Step 1): there is `r₀ > 0`, depending on `G` only, with the following property.  Let `D` be as in
`norm_quotient_sub_quotient_le`, with values in the group generated by `G^c` and `G`, and let
`D(x, 0) = e^{iY₀} D(0, 0)` with `‖Y₀‖ ≤ 1`.  If `2‖Y₀‖ + 12 q ‖x‖‖y‖/ϱ² ≤ r₀`, then
`D(x, y) = e^{iY} D(0, y)` with `Y` in `𝔤^c` and `‖Y‖ ≤ 2(2‖Y₀‖ + 12 q ‖x‖‖y‖/ϱ²)`. -/
theorem _root_.CoreLean.GaugeGroup.exists_expU_mul_of_differentiableOn (G : GaugeGroup N)
    [CompactSpace G.carrier] :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {D : E₁ × E₂ → GLN} {E : GLN} {ϱ q : ℝ},
      0 < ϱ → q ≤ 1 / 8 →
      DifferentiableOn ℂ (fun p ↦ (D p : Mat)) (Metric.ball 0 ϱ ×ˢ Metric.ball 0 ϱ) →
      (∀ p ∈ Metric.ball (0 : E₁) ϱ ×ˢ Metric.ball (0 : E₂) ϱ,
        ‖((D p * E⁻¹ : GLN) : Mat) - 1‖ ≤ q ∧ D p ∈ G.complexified ⊔ G.carrier) →
      ∀ {x : E₁} {y : E₂}, x ∈ Metric.ball 0 ϱ → y ∈ Metric.ball 0 ϱ → ∀ {Y₀ : Mat}, ‖Y₀‖ ≤ 1 →
      D (x, 0) = expU (Complex.I • Y₀) * D (0, 0) →
      2 * ‖Y₀‖ + 12 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ) ≤ r₀ →
      ∃ Y ∈ G.lieC, ‖Y‖ ≤ 2 * (2 * ‖Y₀‖ + 12 * q * ‖x‖ * ‖y‖ / (ϱ * ϱ)) ∧
        D (x, y) = expU (Complex.I • Y) * D (0, y) := by
  obtain ⟨r₀, hr₀, -, hmove⟩ := G.exists_isMoveOn_of_mem_sup
  refine ⟨r₀, hr₀, ?_⟩
  intro E₁ E₂ _ _ _ _ D E ϱ q hϱ hq hD hE x y hx hy Y₀ hY₀ hY₀e hr
  have h₁ : (0 : E₁) ∈ Metric.ball (0 : E₁) ϱ := Metric.mem_ball_self hϱ
  have hq₀ : 0 ≤ q := (norm_nonneg _).trans (hE (0, y) ⟨h₁, hy⟩).1
  refine hmove (m := 1) (T := univ) (V := fun _ _ ↦ D (0, y)) (W := fun _ _ ↦ D (x, y))
    (by positivity) hr (fun _ _ ↦ mul_mem (hE _ ⟨hx, hy⟩).2 (inv_mem (hE _ ⟨h₁, hy⟩).2))
    (fun _ _ ↦ ?_) (0, 0) (mem_univ _)
  have h := norm_add_le_of_le
    (norm_quotient_sub_quotient_le E hϱ hq hD (fun p hp ↦ (hE p hp).1) hx hy)
    (norm_expU_I_smul_sub_one_le_two_mul hY₀)
  rw [hY₀e, mul_inv_cancel_right, sub_add_sub_cancel] at h
  linarith

/-! ### The data at the averages `e^{i𝔠}V` -/

/-- **The data of the stages in the coordinates of `lem:label-data-complex`** at the real centre
with the averages `V` and vanishing fields (Core, `def:label-data`): `𝖵^{(m)}_X` at the averages
`e^{i𝔠}V`, the box field `B'` and the scaled forms `g_jB_j`, for `p = (𝔠, (B', gB))`.  `V₀` is the
reference field as a function of the averages. -/
def Label.IsSmallOld.labelDataFamily {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales) (m : ℕ)
    (p : ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG) : ComplexData N C.toScales :=
  hX.pairLabelData hL 𝔫 Z (hX.lastStageData hL 𝔫 (p.1.move V) (V₀ (p.1.move V)) p.2.1.toField F)
    p.2.2.toForms m

/-- **`B_+` vanishes on the bonds with an end in `W_h^{∼1}`** (Core, `prop:wilson-local-complex`,
Step 1): there the data of every stage are `F`, whatever the averages. -/
theorem Label.IsSmallOld.labelDataFamily_apply_eq_of_mem_oldNbhd {C : CubeSystem} {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG) (V : GField G (C.cellNum n))
    (V₀ : Config N (C.cellNum n) → ComplexData N C.toScales) (F : ComplexData N C.toScales) {m : ℕ}
    (hm : m ≤ P.depth) {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1))
    (p p' : ℓ.OuterCoordinates P X hG × hX.OrderCoordinates hL hG) :
    hX.labelDataFamily hL 𝔫 Z V V₀ F m p i b.1 b.2 =
      hX.labelDataFamily hL 𝔫 Z V V₀ F m p' i b.1 b.2 :=
  ((hX.pairLabelData_apply_of_mem_oldNbhd hL 𝔫 Z _ _ hm hi hb hbW).2.trans
    (hX.lastStageData_apply_eq_of_mem_treatedBox hL 𝔫 hi
      (Scales.bondsMeeting_mono (hX.oldNbhd_oldOrder_one_subset_treatedBox) hbW)
      (fun h ↦ ((hX.mem_boxBonds hL).1 h).2.2 hbW) F _ _ _ _ _ _)).trans
    (hX.pairLabelData_apply_of_mem_oldNbhd hL 𝔫 Z _ _ hm hi hb hbW).2.symm

/-- **The data at the averages `e^{i𝔠}V` and at `V`** (Core, `prop:wilson-local-complex`, Step 1):
there are `C₁ ≥ 1` and `ϱ`, depending on the numbers `K` and `Kd` only; for the constants of
`prop:box-pair` at a block size `M_c ≥ ϱ` there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0`
with `2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the
following property.  Let `Z` be the real centre with the averages `V` and vanishing fields `B'` and
`B_j`, regular with the constant `2a` at every stage, and let `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`,
`r_⋄ ≤ ε`.  Then for `‖𝔠‖_∞ ≤ ρ_c < r_⋄` and complex fields `x = (B', gB)` with `‖x‖_∞ < r_⋄` the
data of every stage at the averages `e^{i𝔠}V` are, on the bonds of the layers, `e^{iB_+}` times
those at `V` and the same fields, with `B_+` in `𝔤^c` and

* `‖B_+‖ ≤ C₁(C₂₄M⁷ρ_c a_i/a_n + ω ρ_c)` at a bond of the layer `i < n₀` with an end in `Λ_X`;
* `‖B_+‖ ≤ C₁(C₂₄M⁷ρ_c + ω ρ_c)` at every bond;
* `B_+ = 0` at a bond with an end in `W_h^{∼1}`,

where `ω = K_⋄^{N+1}(1 + C₂₄M⁷)‖x‖_∞/r_⋄`.  The first terms are the rows at vanishing fields, the
second one is `lem:holomorphic-estimates`(i) for the rest, which vanishes at `𝔠 = 0` and at
`x = 0`. -/
theorem HasSupportMovedMinimiser.exists_labelDataFamily_eq [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₁ ϱ : ℝ, 1 ≤ C₁ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ϱ ≤ (L : ℝ) ^ eMc → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        (hX : ℓ.IsSmallOld P.toOperationParams X) {ε rd : ℝ}, 0 < rd → rd ≤ ε →
      (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₀ → ∀ {V : GField G (C.cellNum n)},
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (R : SignedPerm (Fin 4)) (F : ComplexData N C.toScales)
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig 0 F →
      Z.coord = (fun _ _ ↦ 0) → hX.IsRegularCentre hL 𝔫 Kd (2 * a) Z →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG} {x : hX.OrderCoordinates hL hG} {ρ : ℝ},
      0 < ρ → ρ < rd → ‖𝔠‖ ≤ ρ → ‖x‖ < rd →
      ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k), ∀ b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi,
        ∃ Y ∈ G.lieC, ‖Y‖ ≤ C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ +
            Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ) * (‖x‖ / rd)) ∧
          (i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
            ‖Y‖ ≤ C₁ * (C₂₄ * (C.M : ℝ) ^ 7 * ρ * (C.spacing i / C.spacing n) +
              Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ρ) * (‖x‖ / rd))) ∧
          (b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → Y = 0) ∧
          hX.labelDataFamily hL 𝔫 Z V (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V)) F m (𝔠, x)
              i b.1 b.2 = expU (Complex.I • Y) *
            hX.labelDataFamily hL 𝔫 Z V (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
              (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V)) F m (0, x)
              i b.1 b.2 := by
  obtain ⟨C₁, ϱ, hC₁, hzero⟩ := hS.exists_pairLabelData_zero_eq hK
  obtain ⟨r₀, hr₀, hmove⟩ := G.exists_expU_mul_of_differentiableOn.{0, 0}
  refine ⟨48 * C₁, ϱ, by linarith, fun {eMc c₉ B₈ c₁₀ c₁₄ C₂₄} hMc hϱ hc₁₄ hC₂₄ hbox ↦ ?_⟩
  obtain ⟨Kc₁, c₁, hKc₁, hc₁, hzero⟩ := hzero hMc hϱ
  obtain ⟨Kc₂, Cgm, c₂, hKc₂, -, hc₂, hdata⟩ :=
    hS.exists_labelData_complex_analytic.{0} hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨c₃, hc₃, hlast⟩ := hbox.exists_isMoveOn_lastStageData_spacing hC₂₄
  refine ⟨max Kc₁ Kc₂, min (min c₁ c₂) (min c₃ c₁₄), hKc₁.trans (le_max_left _ _), by positivity,
    fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨c₄, hc₄, hzero⟩ := hzero a ha hac.1.1
  obtain ⟨c₅, hc₅, hdata⟩ := hdata a ha hac.1.2
  refine ⟨min (min (c₄ / 6) c₅) (min (1 / 16) (min (1 / (6 * C₁)) (r₀ / (12 * C₁ + 24)))),
    by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX ε rd hrd hrdε h16 h5 hsm V hV R F Z hZdata hZc hZ hb₀ 𝔠 x ρ hρ
    hρrd h𝔠 hx m hm i hi b hb
  simp only [le_min_iff] at hsm hb₀
  obtain ⟨⟨hb₄, hb₅⟩, hb16, hbC, hbr⟩ := hb₀
  obtain ⟨⟨-, hsm₂⟩, hsm₃, hsm₁₄⟩ := hsm
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [h𝔫.𝔱_eq h𝔱, TransportRule.ofRetained_mean]
  set V₀ := ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
    (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) with hV₀
  set Q : ℝ := C₂₄ * (C.M : ℝ) ^ 7 with hQ
  set κ : ℝ := max Kc₁ Kc₂ ^ (P.depth + 1) with hκ
  have hQ₀ : 0 < Q := mul_pos (by linarith)
    (pow_pos (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)) _)
  have hκ₁ : 1 ≤ κ := one_le_pow₀ (hKc₁.trans (le_max_left _ _))
  have hκ' {K' : ℝ} (h1 : 1 ≤ K') (hK' : K' ≤ max Kc₁ Kc₂) {j : ℕ} (hj : j ≤ P.depth + 1) :
      K' ^ j ≤ κ := (pow_le_pow_right₀ h1 hj).trans (pow_le_pow_left₀ (by linarith) hK' _)
  have hQκ {s : ℝ} (hs : 0 < s) : Q * s ≤ κ * ((1 + Q) * s) :=
    (by nlinarith : Q * s ≤ (1 + Q) * s).trans (le_mul_of_one_le_left (by positivity) hκ₁)
  have hsn := C.spacing_pos n
  have hsi := C.spacing_pos i
  by_cases hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)
  · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; positivity,
      fun _ _ ↦ by rw [norm_zero]; positivity, fun _ ↦ rfl, ?_⟩
    simpa using hX.labelDataFamily_apply_eq_of_mem_oldNbhd hL 𝔫 Z V V₀ F hm hi hb hbW (𝔠, x) (0, x)
  have hZc₀ m hm : ‖Z.coord.toForms m hm‖ = 0 := by
    simp only [hZc, Label.StageCoordinates.toForms, map_zero, norm_zero]
  -- the data at zero fields
  obtain ⟨Y₀, -, hY₀, hY₀Λ, hY₀e⟩ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ C₁ * (6 * (Q * ρ)) ∧
      (i < P.baseOrder C n → b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) →
        ‖Y‖ ≤ C₁ * (6 * (Q * ρ) * (C.spacing i / C.spacing n))) ∧
      hX.labelDataFamily hL 𝔫 Z V V₀ F m (𝔠, 0) i b.1 b.2 = expU (Complex.I • Y) *
        hX.labelDataFamily hL 𝔫 Z V V₀ F m (0, 0) i b.1 b.2 := by
    have hmv := hlast C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε ρ hρ
      (hρrd.le.trans hrdε) h16 h5 hsm₁₄ hsm₃ V hV R (𝔠.move V)
      (Label.IsSmallOld.isNearRealFields_zero (hX := hX) (hL := hL) V h𝔠
        (x := 0) (by rw [norm_zero]; exact hρ.le)).isMoveOn F
    have hβn : 6 * (Q * ρ) / C.spacing n * C.spacing n = 6 * (Q * ρ) :=
      div_mul_cancel₀ _ hsn.ne'
    have hβi (j : ℕ) : 6 * (Q * ρ) / C.spacing n * C.spacing j =
        6 * (Q * ρ) * (C.spacing j / C.spacing n) := by ring
    obtain ⟨Y, hY, hYn, hYΛ, hYe⟩ := hzero h𝔫 h𝔱 hZ
      (W := hX.lastStageData hL 𝔫 (𝔠.move V) (V₀ (𝔠.move V)) 0 F)
      (β := 6 * (Q * ρ) / C.spacing n) (div_pos (by positivity) hsn)
      (by
        rw [hβn]
        have h1 := mul_le_mul_of_nonneg_right
          (hκ' hKc₁ (le_max_left _ _) (Nat.le_succ P.depth)) (by positivity : 0 ≤ 6 * (Q * ρ))
        have h2 : κ * (Q * ρ) ≤ κ * ((1 + Q) * rd) := by gcongr; linarith
        linarith)
      (fun m' hm' ↦ by
        rw [hZc₀, hβn]
        positivity)
      (fun j hj ↦ by rw [hβn, hZdata]; exact (hmv j hj).1)
      (fun j hj ↦ by rw [hβi, hZdata]; exact (hmv j hj).2) m hm i hi b hb
    rw [hβn] at hYn
    simp only [hβi] at hYΛ
    have hA : (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms =
        fun _ _ ↦ 0 := by
      funext m hm
      exact Label.ComplexStageCoordinates.toForms_zero m hm
    refine ⟨Y, hY, hYn, hYΛ, ?_⟩
    simp only [Label.IsSmallOld.labelDataFamily, Prod.fst_zero, Prod.snd_zero, hA,
      Label.IsSmallOld.BoxCoordinates.toField_zero, Label.OuterCoordinates.move_zero]
    rw [hZdata] at hYe
    exact hYe
  -- the data in the polydisc
  have hfam {p : ℓ.OuterCoordinates P.toOperationParams X hG × hX.OrderCoordinates hL hG}
      (hp : p ∈ Metric.ball 0 rd ×ˢ Metric.ball 0 rd) :
      G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
        ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) (κ * ((1 + Q) * rd))
        (hX.labelDataFamily hL 𝔫 Z V V₀ F m p i) ∧
      AnalyticAt ℂ (fun p ↦ (hX.labelDataFamily hL 𝔫 Z V V₀ F m p i b.1 b.2 : Mat)) p := by
    obtain ⟨h1, h2, h3, h4⟩ := Label.IsSmallOld.isNearRealFields_and_analyticAt (hX := hX)
      (hL := hL) V (p := p) (r := rd)
      ⟨Metric.ball_subset_closedBall hp.1, Metric.ball_subset_closedBall hp.2⟩
    obtain ⟨hmoved, hana, -⟩ := (hdata C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht
      n ℓ P X hX ε rd hrd hrdε h16 h5 hsm₂ V hV R F 0
      (fun j hj b' _ ↦ ⟨(G.lieSubmodule hG).zero_mem, by simpa using hc₂.le⟩) Z hZdata hZ
      (fun m' hm' ↦ (hZc₀ m' hm').trans_le hc₂.le)
      ((mul_le_mul_of_nonneg_right (hκ' hKc₂ (le_max_right _ _) le_rfl) (by positivity)).trans hb₅)
      (fun q ↦ q.1.move V) (fun q ↦ q.2.1.toField) (fun q ↦ q.2.2.toForms) p
      (by rw [hZc]; exact h1) h2 h3 h4).2 m hm
    exact ⟨(hmoved.isMoveOn i hi).mono subset_rfl (mul_le_mul_of_nonneg_right
      (hκ' hKc₂ (le_max_right _ _) (Nat.sub_le _ _)) (by positivity)), hana i hi b hb⟩
  have h𝔠' : 𝔠 ∈ Metric.ball 0 rd := mem_ball_zero_iff.2 (h𝔠.trans_lt hρrd)
  have hx' : x ∈ Metric.ball 0 rd := mem_ball_zero_iff.2 hx
  have hQρ : C₁ * (Q * ρ) ≤ C₁ * (κ * ((1 + Q) * rd)) :=
    mul_le_mul_of_nonneg_left ((by gcongr : Q * ρ ≤ Q * rd).trans (hQκ hrd)) (by linarith)
  have hY₀1 : ‖Y₀‖ ≤ 1 := by
    refine hY₀.trans ?_
    rw [le_div_iff₀ (by positivity)] at hbC
    linarith
  set ω : ℝ := κ * ((1 + Q) * ρ) * (‖x‖ / rd) with hω
  have hω₀ : 0 ≤ ω := by positivity
  have hωb : ω ≤ κ * ((1 + Q) * rd) :=
    (mul_le_of_le_one_right (by positivity) ((div_le_one hrd).2 hx.le)).trans (by gcongr)
  have hmix : 12 * (2 * (κ * ((1 + Q) * rd))) * ‖𝔠‖ * ‖x‖ / (rd * rd) ≤ 24 * ω := by
    calc _ ≤ 12 * (2 * (κ * ((1 + Q) * rd))) * ρ * ‖x‖ / (rd * rd) := by gcongr
      _ = 24 * ω := by rw [hω]; field_simp; ring
  obtain ⟨Y, hY, hYn, hYe⟩ := hmove
    (D := fun p ↦ hX.labelDataFamily hL 𝔫 Z V V₀ F m p i b.1 b.2)
    (E := (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i b.1 b.2) hrd
    (q := 2 * (κ * ((1 + Q) * rd))) (by linarith)
    (fun p hp ↦ (hfam hp).2.differentiableAt.differentiableWithinAt)
    (fun p hp ↦ ⟨(hfam hp).1.norm_mul_inv_sub_one_le (by linarith) hb, (hfam hp).1.mem_sup hb⟩)
    h𝔠' hx' hY₀1 hY₀e (by
      rw [le_div_iff₀ (by positivity)] at hbr
      linarith)
  have hω₁ : ω ≤ C₁ * ω := le_mul_of_one_le_left hω₀ hC₁
  have hC₁₀ : 0 < C₁ := by linarith
  refine ⟨Y, hY, hYn.trans ?_, fun hi' hbΛ ↦ hYn.trans ?_, fun h ↦ absurd h hbW, hYe⟩
  · linarith [show 0 ≤ C₁ * (Q * ρ) by positivity]
  · linarith [hY₀Λ hi' hbΛ, show 0 ≤ C₁ * (Q * ρ * (C.spacing i / C.spacing n)) by positivity]

end CoreLean.WilsonLoop
