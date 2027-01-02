module

public import CoreLean.WilsonLoop.Core.TwoRunLocalAverages
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.TwoRunNearFields

/-!
# The local differences and the local divergences of two runs

The operators `D_U h²_□` and `h²_□ D*_U` of two runs, at the spacings `a₀` and `a₀/L`, are
close, with the gain `(a₀/a_n)^{(1+β)/2}` (Supplement `lem:two-run-one-cube`(i)).  Together with
the local averages and their transposes (`TwoRunLocalAverages`), these are the six local
factors of the walk families.

## Main statements

* `exists_close_localDifference`: the families `D_U h²_□` are close.
* `exists_close_localDivergence`: the families `h²_□ D*_U` are close.

## Implementation notes

* A defect is a linear map of the field which vanishes at the sites outside `□̃⁰` and, at a site
  of `□̃⁰`, is bounded by the block norms of the field on `□̃⁵` (`TwoRunNearFields`).  That it
  reads only `□̃⁵` is the case `M = 0` of this bound.

## References

* Supplement `lem:two-run-one-cube`, `def:two-run-families`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete WalkBridge WalkLocal
  WalkFamilies TwoRunWalkSetting

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (L : ℕ) (β : ℝ)

/-- **The local differences `D_U h²_□` of the two runs are close, with the gain
`(a₀/a_n)^{(1+β)/2}`** (Supplement `lem:two-run-one-cube`(i)). -/
theorem exists_close_localDifference (hL : 28 ≤ L) (hβ : 0 < β) (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose (fieldKind (upperExp β)) sourceKind1 (W.sh.scalarMap W.Φ.U) (W.sh.formMap W.Φ.U)
        (walkZ W.hD (200 * L)) (pwD W.hD) (walkZ W.hD' (200 * L)) (pwD W.hD') 0 C (upperExp β)
        δ := by
  obtain ⟨c, hc, C₁, hC₁, H⟩ := exists_norm_difference_defect_le G L (200 * L) (50 * L) hL
  refine ⟨0, 0, 0, c, 1, hc, one_pos, fun mM _ ↦
    ⟨max (Real.exp (48 * (L : ℝ) ^ mM)) C₁, lt_max_of_lt_right hC₁, 1, one_pos,
      fun cc cE γ hcc₀ hcc _ _ _ _ W hW ↦ ?_⟩⟩
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have hb₀ : 0 ≤ upperExp β := by unfold upperExp; linarith
  have hb₁ : upperExp β ≤ 1 := by unfold upperExp; linarith
  -- the defect, a linear map
  let g (q : DCube W.hD) (q' : DCube W.hD') : Form0 N (SequenceAverages.N0 W.sh.fine) →ₗ[ℂ]
      Form1 N (SequenceAverages.N0 W.A) :=
    W.sh.formMap W.Φ.U ∘ₗ (pwD W.hD' q' W.Φ).toLinearMap -
      (pwD W.hD q W.ΦA).toLinearMap ∘ₗ W.sh.scalarMap W.Φ.U
  have hg₀ {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1) (f) {x}
      (hx : x ∉ enl q.1 0) (μ) : g q q' f μ x = 0 :=
    (difference_divergence_defect_eq_zero hLA hq hx).1 f μ
  have hg {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1)
      (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y) {f M} {x} (hx : x ∈ enl q.1 0)
      (hf : W.IsNearField x (fun _ : Fin 1 ↦ f) M (upperExp β)) (μ) :
      ‖g q q' f μ x‖ ≤ C₁ * W.gain ^ upperExp β * M :=
    H hW hcc₀.le hcc hq hY hb₁ hx hf μ
  refine isClose_walkZ (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _)
    (fun U f y ↦ field_nonneg U _ _ y) (fun q q' hq hY f f' hff ↦ ?_)
    (fun q q' hq hY f y hy ↦ ?_) fun q q' hq hY f y hy M hM ↦ ?_
  · change g q q' f = g q q' f'
    rw [← sub_eq_zero, ← map_sub]
    refine funext₂ fun μ x ↦ ?_
    by_cases hx : x ∈ enl q.1 0
    · refine norm_le_zero_iff.1 ((hg hq hY hx (isNearField_zero hLA hq _ (fun z hz _ ↦ ?_) hx)
        μ).trans_eq (mul_zero _))
      have h := congrFun hff z
      simp only [fieldKind, ite_eq_left hz] at h
      simp [h]
    · exact hg₀ hq _ hx μ
  · refine le_antisymm (blk_source_le_of W.ΦA.U 0 (g q q' f) y le_rfl fun x hx ↦ ?_)
      (supSet_nonneg' _ _)
    refine ((pi_norm_le_iff_of_nonneg le_rfl).2 fun μ ↦ ?_)
    rw [hg₀ hq f (fun h ↦ hy (enl_mono q.1 (by norm_num) (mem_enl_of_mem_Blk hx h))) μ, norm_zero]
  · have hM₀ := nonneg_of_blk_le (fun z ↦ field_nonneg W.Φ.U _ _ z) hq hy hM
    have hgain := Real.rpow_pos_of_pos W.gain_pos (upperExp β)
    have hle : C₁ * W.gain ^ upperExp β * M ≤ max (Real.exp (48 * (L : ℝ) ^ mM)) C₁ *
        W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ (0 : ℤ) * M := by
      rw [zpow_zero, mul_one]
      gcongr
      exact le_max_right _ _
    have h₀ : 0 ≤ C₁ * W.gain ^ upperExp β * M := by positivity
    refine (blk_source_le_of W.ΦA.U 0 (g q q' f) y h₀ fun x _ ↦
      (pi_norm_le_iff_of_nonneg h₀).2 fun μ ↦ ?_).trans hle
    by_cases hx : x ∈ enl q.1 0
    · exact hg hq hY hx (isNearField_of_blockNorm hLA hW.gauge.gauge hq hb₀ hb₁ hM₀ hM hx) μ
    · rwa [hg₀ hq f hx μ, norm_zero]

/-- **The local divergences `h²_□ D*_U` of the two runs are close, with the gain
`(a₀/a_n)^{(1+β)/2}`** (Supplement `lem:two-run-one-cube`(i)). -/
theorem exists_close_localDivergence (hL : 28 ≤ L) (hβ : 0 < β) (hβ' : β < 1) :
    UniformlyOnTwoRuns G L (200 * L) (50 * L) β fun W C δ _ ↦
      W.IsClose (fieldKind1 (upperExp β)) sourceKind (W.sh.fieldMap W.Φ.U) (W.sh.scalarMap W.Φ.U)
        (walkZ W.hD (200 * L)) (pwDs W.hD) (walkZ W.hD' (200 * L)) (pwDs W.hD') 0 C (upperExp β)
        δ := by
  obtain ⟨c, hc, C₁, hC₁, H⟩ := exists_norm_divergence_defect_le G L (200 * L) (50 * L) hL
  refine ⟨0, 0, 0, c, 1, hc, one_pos, fun mM _ ↦
    ⟨max (Real.exp (48 * (L : ℝ) ^ mM)) C₁, lt_max_of_lt_right hC₁, 1, one_pos,
      fun cc cE γ hcc₀ hcc _ _ _ _ W hW ↦ ?_⟩⟩
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have hb₀ : 0 ≤ upperExp β := by unfold upperExp; linarith
  have hb₁ : upperExp β ≤ 1 := by unfold upperExp; linarith
  have hcut (q : DCube W.hD) : h2c W.hD q.1 = h2D W.hD q.1 :=
    funext fun x ↦ ite_eq_left (W.ΩD_eq ▸ Set.mem_univ _)
  have hcut' (q' : DCube W.hD') : h2c W.hD' q'.1 = h2D W.hD' q'.1 :=
    funext fun x ↦ ite_eq_left (W.ΩD_eq ▸ Set.mem_univ _)
  -- the defect, a linear map
  let g (q : DCube W.hD) (q' : DCube W.hD') : Form1 N (SequenceAverages.N0 W.sh.fine) →ₗ[ℂ]
      Form0 N (SequenceAverages.N0 W.A) :=
    W.sh.scalarMap W.Φ.U ∘ₗ hmulL (h2D W.hD' q'.1) ∘ₗ Ds1L (aC W.sh.fine) W.Φ.U -
      hmulL (h2D W.hD q.1) ∘ₗ Ds1L (aC W.A) W.ΦA.U ∘ₗ W.sh.fieldMap W.Φ.U
  have hdef (q : DCube W.hD) (q' : DCube W.hD') (f) :
      W.sh.scalarMap W.Φ.U (pwDs W.hD' q' W.Φ f) - pwDs W.hD q W.ΦA (W.sh.fieldMap W.Φ.U f) =
        g q q' f := by
    change W.sh.scalarMap W.Φ.U (hmul (h2c W.hD' q'.1) _) - hmul (h2c W.hD q.1) _ = _
    rw [hcut, hcut']
    rfl
  have hg₀ {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1) (f) {x}
      (hx : x ∉ enl q.1 0) : g q q' f x = 0 :=
    (difference_divergence_defect_eq_zero hLA hq hx).2 f
  have hg {q : DCube W.hD} {q' : DCube W.hD'} (hq : IsSameCube W.sh q.1 q'.1)
      (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y) {f M} {x} (hx : x ∈ enl q.1 0)
      (hf : W.IsNearField x f M (upperExp β)) :
      ‖g q q' f x‖ ≤ C₁ * W.gain ^ upperExp β * M :=
    H hW hcc₀.le hcc hq hY hb₁ hx hf
  refine isClose_walkZ (by rw [hW.L_eq, hW.mM_eq]; exact le_max_left _ _)
    (fun U f y ↦ field_nonneg U _ f y) (fun q q' hq hY f f' hff ↦ ?_)
    (fun q q' hq hY f y hy ↦ ?_) fun q q' hq hY f y hy M hM ↦ ?_
  · rw [hdef, hdef, ← sub_eq_zero, ← map_sub]
    refine funext fun x ↦ ?_
    by_cases hx : x ∈ enl q.1 0
    · refine norm_le_zero_iff.1 ((hg hq hY hx (isNearField_zero hLA hq _ (fun z hz μ ↦ ?_)
        hx)).trans_eq (mul_zero _))
      have h := congrFun₂ hff μ z
      simp only [fieldKind1, ite_eq_left hz] at h
      simp [h]
    · exact hg₀ hq _ hx
  · rw [hdef]
    refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx ↦ ?_) (supSet_nonneg' _ _)
    refine ((pi_norm_le_iff_of_nonneg le_rfl).2 fun _ ↦ ?_)
    rw [hg₀ hq f fun h ↦ hy (enl_mono q.1 (by norm_num) (mem_enl_of_mem_Blk hx h)), norm_zero]
  · rw [hdef]
    have hM₀ := nonneg_of_blk_le (fun z ↦ field_nonneg W.Φ.U _ f z) hq hy hM
    have hgain := Real.rpow_pos_of_pos W.gain_pos (upperExp β)
    have hle : C₁ * W.gain ^ upperExp β * M ≤ max (Real.exp (48 * (L : ℝ) ^ mM)) C₁ *
        W.gain ^ upperExp β * sp W.A.L W.A.k W.n ^ (0 : ℤ) * M := by
      rw [zpow_zero, mul_one]
      gcongr
      exact le_max_right _ _
    have h₀ : 0 ≤ C₁ * W.gain ^ upperExp β * M := by positivity
    refine (supSet_le_of _ _ h₀ fun x _ ↦
      (pi_norm_le_iff_of_nonneg h₀).2 fun _ ↦ ?_).trans hle
    by_cases hx : x ∈ enl q.1 0
    · exact hg hq hY hx (isNearField_of_blockNorm hLA hW.gauge.gauge hq hb₀ hb₁ hM₀ hM hx)
    · rwa [hg₀ hq f hx, norm_zero]

end CoreLean.WilsonLoop
