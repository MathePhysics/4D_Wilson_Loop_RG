module

public import CoreLean.WilsonLoop.Core.LabelDataOrdersAction
public import CoreLean.WilsonLoop.Core.OperationFactors

/-!
# The fields of `lem:label-data-real`

`lem:label-data-real` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): at a real pair,
where the fields of a small and old component `X` have the bounds which the tests of the operation
give, (i) the data `𝖵^{(m)}_X[U]` of `def:label-data` are defined and regular with the constant
`2a_⋆` at every stage `m`, and (ii) the plaquettes of the configurations `c^{(m)}_X[U]` away from
the old region of large fields are small with the couplings, not only with `a_⋆`.  This file has the
objects of the lemma.  The lemma is `HasSupportMovedMinimiser.exists_realLabelData`, in
`Core/LabelDataRealExists.lean`.  At the new background, where the tests do not vanish, (i) is
proved with another constant in `Core/LabelDataRegular.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Label.labelDataSizeFrom`: the number which stands for the bound of the stage
  `m` in (ii); `CoreLean.WilsonLoop.Label.labelDataSize`, which stands for `t_X`, is that of the
  stage `0`.
* `CoreLean.WilsonLoop.Label.oldFarSites`: the set `𝖷_⋆` of (ii).
* `CoreLean.WilsonLoop.Label.IsSmallOld.IsRealFields`: the hypotheses of the lemma on the fields.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.isRealFields_one_of_isRegularData`: they hold at `V = 1`,
  `B' = 0`, `B = 0` and a field `F` whose data `D_h` are regular.

## Implementation notes

* **The numbers.**  The Core gives `t_X` explicitly, with constants which depend on `L` and `G`.
  Here these are replaced by one; see `Label.labelDataSize`.

## References

* Core, `lem:label-data-real`, `def:label-data`, `def:box-fluctuation`(v), `eq:a-star`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

/-- **The size of the fields of a component** (Core, `lem:label-data-real`): with the old order
`h = n - N`,
`M⁷ε + δ'_n + a_⋆ e^{-δLMR_{h+1}} + ∑_{h ≤ j < n} δ'_j`.

It stands for the number `t_X` of the Core, which is this sum with a constant depending on `L` and
`G` only in front of each term, `M⁶ε + M⁷ε` for `M⁷ε`, and `δ = δ₂/8`.  So `t_X` is at most `C`
times it, and `t_X ≤ c_X` holds where it is at most `c_X/C`. -/
def labelDataSize (C : CubeSystem) (P : ROperationParams) (n : ℕ) (δ ε : ℝ) : ℝ :=
  (C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
    ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j

/-- **The bound of the stage `m`** (Core, `lem:label-data-real`(ii)): the terms of `labelDataSize`,
with the sum over `h + m ≤ j < n`.  It stands for `t_N + C_pC_cK_sc ∑_{j=h+m}^{n-1} δ'_j`. -/
def labelDataSizeFrom (C : CubeSystem) (P : ROperationParams) (n : ℕ) (δ ε : ℝ) (m : ℕ) : ℝ :=
  (C.M : ℝ) ^ 7 * ε + P.δ' n + P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) +
    ∑ j ∈ Finset.Ico (P.oldOrder n + m) n, P.δ' j

/-- **The set `𝖷_⋆`** (Core, `lem:label-data-real`): the sites of `X` at a distance of at least
`½ M R_{h+1} a_{h+1}` from `W_h^{∼2}`, for the old order `h`.  A site is the centre of its cell, so
that it has the distance `(|x - y|_∞ - ½) a₀` from the cell of `y`, and
`|x - y|_∞ - ½ ≥ ½ M R_{h+1} L^{h+1}` says that `M R_{h+1} L^{h+1} < 2 |x - y|_∞`. -/
def oldFarSites {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) : Finset (Site C.size) :=
  {x ∈ (C.pi n ℓ.ord_le).unionSites X | ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
    C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < 2 * Blocks.dinf x y}

/-- Membership in the far part `𝖷_⋆` of `X` (Core, `lem:label-data-real`(ii)). -/
@[simp] theorem mem_oldFarSites {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {x : Site C.size} :
    x ∈ ℓ.oldFarSites P X ↔ x ∈ (C.pi n ℓ.ord_le).unionSites X ∧
      ∀ y ∈ ℓ.oldNbhd X (P.oldOrder n) 2,
        C.M * C.R (P.oldOrder n + 1) * C.L ^ (P.oldOrder n + 1) < 2 * Blocks.dinf x y :=
  Finset.mem_filter

/-- The far part `𝖷_⋆` lies in `X` (Core, `lem:label-data-real`(ii)). -/
theorem oldFarSites_subset {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
    (X : Finset (C.pi n ℓ.ord_le).Idx) :
    ℓ.oldFarSites P X ⊆ (C.pi n ℓ.ord_le).unionSites X :=
  Finset.filter_subset _ _

section Size

variable {C : CubeSystem} {P : ROperationParams} {n : ℕ} {δ ε c : ℝ}

/-- The four terms of `labelDataSize` are nonnegative, so that each is at most a bound of it. -/
theorem le_of_labelDataSize_le (hε : 0 ≤ ε) (h : labelDataSize C P n δ ε ≤ c) :
    (C.M : ℝ) ^ 7 * ε ≤ c ∧ P.δ' n ≤ c ∧ ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c := by
  have h₁ : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have h₂ := (P.δ'_pos n).le
  have h₃ : 0 ≤ P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) :=
    mul_nonneg P.aStar_pos.le (Real.exp_nonneg _)
  have h₄ : 0 ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    sum_nonneg fun j _ ↦ (P.δ'_pos j).le
  rw [labelDataSize] at h
  refine ⟨by linarith, by linarith, fun j hj hjn ↦ ?_⟩
  have h₅ : P.δ' j ≤ ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j :=
    single_le_sum (f := P.δ') (fun j _ ↦ (P.δ'_pos j).le) (mem_Ico.2 ⟨hj, hjn⟩)
  linarith

/-- At stage zero the sum runs over all stages (Core, `lem:label-data-real`(ii)). -/
@[simp] theorem labelDataSizeFrom_zero :
    labelDataSizeFrom C P n δ ε 0 = labelDataSize C P n δ ε := rfl

/-- The bound of a stage is at most `labelDataSize`, that of the stage `0` (Core,
`lem:label-data-real`(ii), "`≤ t_X`"). -/
theorem labelDataSizeFrom_le (m : ℕ) :
    labelDataSizeFrom C P n δ ε m ≤ labelDataSize C P n δ ε :=
  add_le_add_right (sum_le_sum_of_subset_of_nonneg
    (Finset.Ico_subset_Ico_left (Nat.le_add_right _ _)) fun j _ _ ↦ (P.δ'_pos j).le) _

/-- `labelDataSize` decreases in the rate `δ`. -/
theorem labelDataSize_antitone : Antitone (fun δ ↦ labelDataSize C P n δ ε) := by
  intro δ δ' h
  have := P.aStar_pos
  dsimp only [labelDataSize]
  gcongr

end Size

namespace IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The hypotheses of `lem:label-data-real` on the fields of a component** (Core): the field
`V = M^n(U)` of the order `n`, the field `F` of the label, the field `B'` on `𝐁_0` and the
coordinates `B = (g_jB_j)_j`. -/
structure IsRealFields (ε : ℝ) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
    (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) : Prop where
  /-- The plaquettes of `V` in `X` are at most `ε`. -/
  plaqSmallOn : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V
  /-- `B'` has values in `𝔤`, and `‖B'‖_∞ ≤ δ'_n`. -/
  box : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ P.δ' n
  /-- `g_j‖B_j‖_∞ ≤ δ'_j`. -/
  norm_coord_le : ∀ m hm, ‖B.toForms m hm‖ ≤ P.δ' (P.oldOrder n + m)
  /-- The data `D_h` of `def:box-fluctuation`(v), formed with `F`, are regular with the constant
  `a_⋆`. -/
  isRegularData : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
    (ℓ.boxHalfData P X F) P.aStar

/-- **The fields `V = 1`, `B' = 0`, `B = 0`** and a field `F` of the label whose data `D_h` are
regular have the bounds of `lem:label-data-real` (Core), for every bound `ε ≥ 0` of the plaquettes.
The proof of `lem:old-region-factor` takes them at `χ_{h,1/2}(F) ≠ 0`. -/
theorem isRealFields_one_of_isRegularData {ε : ℝ} (hε : 0 ≤ ε) {F : Data G C.toScales}
    (hF : IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X 𝔫) (ℓ.oldNbhd X (P.oldOrder n) 3)
      (ℓ.boxHalfData P X F) P.aStar) :
    hX.IsRealFields hL 𝔫 ε 1 F (fun _ _ ↦ 0) (fun _ _ ↦ 0) where
  plaqSmallOn p _ := (congrArg NNReal.toReal (plaqDev_one p)).trans_le hε
  box _ _ _ _ := ⟨G.zero_mem_lie, norm_zero.trans_le (P.δ'_pos n).le⟩
  norm_coord_le m hm := by
    rw [show StageCoordinates.toForms (fun _ _ ↦ 0) m hm = 0 from map_zero _, norm_zero]
    exact (P.δ'_pos _).le
  isRegularData := hF

end IsSmallOld

end Label

end CoreLean.WilsonLoop
