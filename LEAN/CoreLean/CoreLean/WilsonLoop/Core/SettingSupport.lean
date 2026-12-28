module

public import CoreLean.WilsonLoop.Core.UnitLatticeSupport
public import CoreLean.WilsonLoop.Core.FieldAverageLocality

@[expose] public section

/-!
# The coordinate setting of a step reads the background on the support

Core (`BALABAN_CORE.tex`), `def:step-setting`(iii), `def:coordinate-setting`: the setting of the coordinates of a step reads the field `V^{(n)} = M^n(U)` on
the blocks of the coarse bonds and of the points of the new layer only, and these averages read `U` on the support `W`. So a setting for the background
continued by the trivial field is a setting for the background continued by any other field.

* `Scales.Mpow_congr_of_mem_centresIn`: the averages in a union of cells read the field in it.
* `DomainSeq.isUnitFormSetting_congr`: the setting reads the field on the support.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit PairConcrete RelativeAverage AxialReference BlockHolonomies BlockPaths MeanTransports

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales}

/-- **The averages in a union of cells read the field in it** (Core, `lem:average`(ii)): the averages `M^l`, `l ≤ J`, on the bonds with both ends in a union
`W` of cells of `T^{(J)}`. -/
theorem Scales.Mpow_congr_of_mem_centresIn (hr : G.IsLogRadius r) {W : Finset (Site S.size)} {J : ℕ} (hJ : J ≤ S.k) (hW : (S.cells J hJ).IsUnion W)
    {V V' : GField G S.size} (hV : EqOnBondsIn W V V') {l : ℕ} (hl : l ≤ J) {b : Fin 4 × Site (nn S.blockRadius S.mT S.k l)}
    (hb : b ∈ Form1.bondsIn (· ∈ S.centresIn W l)) :
    Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU (V.toConfig.cast S.size_eq_nn) l b.1 b.2 =
      Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU (V'.toConfig.cast S.size_eq_nn) l b.1 b.2 := by
  obtain ⟨μ, z⟩ := b
  obtain ⟨⟨hlk, h₁⟩, ⟨_, h₂⟩⟩ := hb
  obtain ⟨y, rfl⟩ := Site.cast_surjective (cellNum_eq_nn hlk) z
  rw [Site.cast_symm_cast] at h₁
  rw [← Site.cast_add_unit, Site.cast_symm_cast] at h₂
  have h := fieldAverage_apply_congr S hr hJ hW (fun μ x hx hx' ↦ hV (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩)) hl μ y h₁ h₂
  rw [← GField.toConfig_cast, ← GField.toConfig_cast, ← toConfig_fieldAverage_cast hr S hlk, ← toConfig_fieldAverage_cast hr S hlk, GField.toConfig_cast, GField.toConfig_cast, Config.cast_apply_cast,
    Config.cast_apply_cast, GField.toConfig_apply, GField.toConfig_apply, h]

variable [NeZero N] {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R] {n : ℕ}

/-- **The setting of the coordinates reads the field on the support** (Core, `def:step-setting`(iii), `def:coordinate-setting`): for a set `W` which
contains `Ω_{n+1}` and the blocks of the bonds of `T^{(n+1)}` which meet it, a setting for a field `U` is a setting for every field which agrees with `U`
on the bonds in `W`. -/
theorem DomainSeq.isUnitFormSetting_congr (hr : G.IsLogRadius r) (hn : n + 1 ≤ S.k) {W : Finset (Site S.size)} (hΩ : D.Ω (n + 1) ⊆ W)
    (hW : ∀ c ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1)), S.bondCells hn c ⊆ W) {U U' : GField G S.size} (hU : EqOnBondsIn W U U')
    {r₀ : ℝ} {σ : CoordSetting G r₀ (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n}
    {sets : CoordinateSets D.toSeqDom.L (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k (n + 1))} (hcs : ∀ c ∈ σ.cset, c ∈ cO D.toSeqDom n)
    (h : σ.IsUnitFormSetting hn r (U.toConfig.cast (D.size_eq_N0_oldSeq n)) sets) :
    σ.IsUnitFormSetting hn r (U'.toConfig.cast (D.size_eq_N0_oldSeq n)) sets where
  Vref_eqOn_coarse := by
    rintro ⟨μ, y⟩ hc b hb
    refine (h.Vref_eqOn_coarse _ hc b hb).trans ?_
    obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
    have hc' := (D.cast_mem_cO_iff hn (μ, y)).1 (hcs _ hc)
    have hX := S.isUnion_bondCells hn (μ, y)
    have hy : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (S.bondCells hn (μ, y)) (n + 1) :=
      (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_left hn (μ, y))
    have hy' : y.cast (Scales.cellNum_eq_nn hn) + unit _ μ ∈ S.centresIn (S.bondCells hn (μ, y)) (n + 1) := by
      rw [← Site.cast_add_unit]
      exact (Scales.cast_mem_centresIn_iff hn).2 (S.centre_mem_bondCells_right hn (μ, y))
    exact Scales.Mpow_congr_of_mem_centresIn hr hn hX (hU.mono (hW _ hc')) (Nat.le_succ n)
      ((Scales.isBlockClosed_centresIn hn hX).coneClosed hn n (Nat.lt_succ_self n) μ _ ⟨hy, hy'⟩ b.1 b.2 hb.1 hb.2)
  Vref_eqOn_layer := by
    intro y hy b hb
    refine (h.Vref_eqOn_layer y hy b hb).trans ?_
    obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
    have hyΓ := (D.levelPoint_cast_mem_Γ_iff hn y).1 (mem_stepLayerSites.1 hy)
    have hy' : y.cast (Scales.cellNum_eq_nn hn) ∈ S.centresIn (D.Ω (n + 1)) (n + 1) :=
      (Scales.cast_mem_centresIn_iff hn).2 (Finset.mem_sdiff.1 (D.mem_layer.1 hyΓ)).1
    have hB := Scales.isBlockClosed_centresIn hn (D.isUnion_cells hn)
    exact Scales.Mpow_congr_of_mem_centresIn hr hn (D.isUnion_cells hn) (hU.mono hΩ) (Nat.le_succ n)
      ⟨hB n (Nat.lt_succ_self n) _ hy' (mem_regB_of_bm hb.1), hB n (Nat.lt_succ_self n) _ hy' (mem_regB_of_bm hb.2)⟩
  cset_eq := h.cset_eq
  central_mem := h.central_mem
  loops := h.loops

end WilsonLoop

end CoreLean

end
