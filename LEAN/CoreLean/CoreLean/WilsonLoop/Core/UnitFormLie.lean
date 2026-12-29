module

public import CoreLean.WilsonLoop.Core.UnitFormLieLocal
public import CoreLean.RetainedUnitPairSum
public import CoreLean.RelativeAverageGc

/-!
# The operators `h C̃^{(2)}` and `B̃(y, x)` of the unit lattice of a step preserve `𝔤`

At a regular field `U ∈ 𝔘(α)` of the torus with a small constant, the field `V^{(n)} = M^n(U)`
of the step is `G`-valued with small plaquettes near the bonds of `𝖼(𝒪)` and the blocks of
`𝒪 = Ω_{n+1}` (upstream's `step_box_regular`, from `prop:regular-averages`(ii)), not on the whole
torus.  The operators of the form of the unit lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`) which read `V^{(n)}`
read it only there, so they map the functions with values in `𝔤` to such functions:

* `h C̃^{(2)}`: at each `c ∈ 𝖼(𝒪)` the data of `lem:unit-average-bond` hold for `V^{(n)}` with a
  form `A_c` in `𝔤` (upstream's `exists_step_bond_data_of_support`), so `C̃(tB)(c) ∈ 𝔤` for
  small real `t` (`Ct_mem_lie`), hence `C̃^{(2)}(B)(c) ∈ 𝔤` (`Ct2_mem_lie_of_ray`), and
  `(Lq_c)⁻¹` maps `𝔤` to itself (`inv_mem_lie`);
* `B̃(y, x)` at the points `y` of `𝒪 ∩ T^{(n+1)}`: it reads `V^{(n)}` only on the block `B(y)`
  (`Btil_congr`), where `V^{(n)}` agrees with its `G`-valued extension `gExt`, whose quotients are
  small (`quotG_small`), so upstream's `Btil_mem_lie` applies.

The file imports upstream's library and `Core/UnitFormLieLocal.lean` only.

## Main statements

* `CoreLean.RetainedUnit.exists_hmap_Ct2_mem_of_isStepAt`: `h C̃^{(2)}(B)` has values in `𝔤` at
  every setting of the step at a regular field with a small constant.
* `CoreLean.RetainedUnit.exists_Btil_mem_of_regularField`: `B̃(y, x)B ∈ 𝔤` at `V^{(n)}`, at the
  points `y` of `𝒪 ∩ T^{(n+1)}`.

## Implementation notes

The constants depend on `L` and `G` only.  The statements ask `α ≤ a` and the block size
`M ≥ L` (`IsStepSequence S n L`), which follow from the hypotheses `M α ≤ a₉`, `M ≥ M_c ≥ L` of the
Core (upstream's `IsStepSequence.mono`).

## References

* Core, `def:unit-average`, `def:unit-form`, `eq:unit-form`, `eq:unit-gauge-fixing`,
  `lem:unit-average-bond`(iv), `prop:unit-linearising`(iv), `prop:relative-average`(i),
  `prop:regular-averages`(ii), `def:group`(i), `lem:lie-algebra`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RetainedUnit

open Lattices MultiscaleAverages SequenceAverages RetainedGauge BlockPaths AxialReference

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {G : GaugeGroup N}

/-- **`h C̃^{(2)}` preserves `𝔤` at the setting of a step** (Core, `def:unit-average`(ii),
`eq:unit-form`; `lem:unit-average-bond`(iv), `prop:unit-linearising`(iv)): for a compact `G` there
is `a > 0`, depending on `L` and `G` only, such that for every sequence `S` of a step of the order
`n` with the scale factor `L` and the block size `M ≥ L`, every regular field `U ∈ 𝔘(α)` of the
torus with `0 ≤ α ≤ a`, every setting `σ` of the step at `U` (of any radius), and every form `X` of
`T^{(n)}` with values in `𝔤`, the form `h C̃^{(2)}(X)` has values in `𝔤`.

At `c ∈ 𝖼(𝒪)` the data of `lem:unit-average-bond` hold for `V^{(n)}`, with the form `A_c` in `𝔤`
(`exists_step_bond_data_of_support`) at a radius `r_M ≤ r_G/(16L)`; then `C̃(tX)(c) ∈ 𝔤` for
small real `t` (`Ct_mem_lie`), so `C̃^{(2)}(X)(c) ∈ 𝔤` (`Ct2_mem_lie_of_ray`), and `(Lq_c)⁻¹`
preserves `𝔤` (`inv_mem_lie`). -/
theorem exists_hmap_Ct2_mem_of_isStepAt [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ {n : ℕ}, IsStepSequence S n L →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → α ≤ a → RegularField S hG U α →
      ∀ {r₀ : ℝ} (σ : CoordSetting G r₀ (hS S) S.mT S.k n), σ.IsStepAt S U →
      ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, X μ x ∈ G.lie) →
        ∀ μ x, σ.hmap (fun c ↦ σ.Ct2 X c) μ x ∈ G.lie := by
  obtain ⟨r, hr, -, hlog⟩ := RelativeAverage.G_radius G G.isClosed_mats
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie := fun W hW hWr ↦ (hlog hW hWr).1
  rcases lt_or_ge L 3 with hL3 | hL3
  · exact ⟨1, one_pos, fun S hSL ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  have hrM : 0 < r / (16 * Lr h) := div_pos hr (by have := Lr_pos h; positivity)
  obtain ⟨αul, hαul, -, H⟩ :=
    exists_step_bond_data_of_support G G.isClosed_mats hG h hh (r / (16 * Lr h)) hrM
  refine ⟨αul / 2, by positivity, fun S hSL n hstep U α hα hαa hU r₀ σ hσ X hX ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  refine σ.hmap_mem_lie_of_qinv hG fun c hc ↦ ?_
  obtain ⟨A, hA, hAlie, -⟩ :=
    H S rfl hstep (hSL ▸ le_rfl) (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) U hU.1
      (RetainedSmallField.regularField_baseBounds S U hα hU) hα (by linarith) c ((hσ.mem_cset_iff c).1 hc)
  have hCt2 : σ.Ct2 X c ∈ G.lie := by
    rw [CoordSetting.Ct2, hσ.Vref_eq]
    refine Ct2_mem_lie_of_ray hG ?_
    filter_upwards [eventually_normC_ofReal_smul_lt (cm (hS S) S.mT S.k n c) (hS S) c.1 X
      (r0_pos hrM)] with t ht
    exact Ct_mem_lie hA hG G.isClosed_mats hLog hrM le_rfl hAlie
      (fun ν z ↦ G.smul_mem_lie (hX ν z) t) ht
  rw [CoordSetting.qinv, CoordSetting.q, hσ.Vref_eq]
  exact inv_mem_lie hA hG G.isClosed_mats hLog hrM le_rfl hAlie hCt2

/-- **`B̃(y, x)` preserves `𝔤` at the field of a step, at the points of `𝒪`** (Core,
`def:unit-form`(i), `eq:unit-gauge-fixing`; `prop:relative-average`(i), `def:group`(i)): for a
compact `G` (`[CompactSpace G.carrier]`) there is `a > 0`, depending on `L` and `G` only, such
that for every sequence `S` of a step of the order `n` with the scale factor `L` and the block size
`M ≥ L`, every regular field `U ∈ 𝔘(α)` of the torus with `0 ≤ α ≤ a`, every point `y` of
`T^{(n+1)}` in `𝒪 = Ω_{n+1}` (in particular every point of `Γ_{n+1}`), every point `x` of the block
and every form `X` of `T^{(n)}` with values in `𝔤`, `B̃(up y, x)X ∈ 𝔤` at `V^{(n)} = M^n(U)`.

`V^{(n)}` is `G`-valued with plaquettes at most `2α` on the blocks of the bonds from `y`
(`step_box_regular`); `B̃(up y, x)` reads it only on the block of `up y` (`Btil_congr`), where it
agrees with its `G`-valued extension `gExt`, whose quotients are small there (`quotG_small`), so
upstream's `Btil_mem_lie` applies. -/
theorem exists_Btil_mem_of_regularField [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ {n : ℕ}, IsStepSequence S n L →
      ∀ (U : Config N (SequenceAverages.N0 S)) {α : ℝ}, 0 ≤ α → α ≤ a → RegularField S hG U α →
      ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Ω (n + 1) →
      ∀ (x : Pts (hS S)) (X : Form1 N (nn (hS S) S.mT S.k n)), (∀ μ x, X μ x ∈ G.lie) →
        Btil (averaged S U n) (up (hS S) S.mT S.k n y) (hS S) x X ∈ G.lie := by
  obtain ⟨rB, hrB, hB⟩ := Btil_mem_lie G G.isClosed_mats
  rcases lt_or_ge L 3 with hL3 | hL3
  · exact ⟨1, one_pos, fun S hSL ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨h, hh, hLh⟩ : ∃ h, 1 ≤ h ∧ (L - 1) / 2 = h := ⟨_, by omega, rfl⟩
  obtain ⟨cq, hcq, hq⟩ := RelativeAverage.quotG_small (N := N) (half_pos hrB) h 0
  obtain ⟨ε, hε, hReg⟩ :=
    RetainedRegionalRegularAverages.retained_regional_regular_averages G G.isClosed_mats h hh
  refine ⟨min (cq / 2) (ε / ((L : ℝ) ^ 2 + 1)), lt_min (by positivity) (by positivity),
    fun S hSL n hstep U α hα hαa hU y hy x X hX ↦ ?_⟩
  obtain rfl : hS S = h := by rw [hS, hSL, hLh]
  have hαε : (S.L : ℝ) ^ 2 * α ≤ ε := by
    have h1 := hαa.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hSL]
    nlinarith
  obtain ⟨hL, hP⟩ := step_box_regular S hG U hReg hU hα hαε
    (hstep.four_mul_L_le hSL.le) hstep.lt_k y 0 (Or.inl hy)
  have hn := four_h_le_nn S hstep.lt_k
  set V := averaged S U n
  rw [Btil_congr (V' := gExt G V) (by omega) (fun μ z hz hz' ↦
    (gExt_eq (localGauge_pos hL (mem_twoBlocks (Or.inl hz)) (mem_twoBlocks (Or.inl hz')))).symm) x]
  refine hB (gExt G V) (gExt_isG G V) _ x X hX fun i ↦ ?_
  have hP' := plaqBoundHS_gExt hL hP
  rw [RetainedAxialSmallness.twoBlocks_eq_boxR] at hP'
  have := hq (gExt G V) (gExt_isG G V).gauge hn _ (2 * α) (by positivity)
    (by linarith [hαa.trans (min_le_left _ _)]) hP' false x i
  simp only [RelativeAverage.endW, Bool.false_eq_true, ↓reduceIte, LatticePaths.ofs_zero] at this
  linarith

end RetainedUnit

end CoreLean
