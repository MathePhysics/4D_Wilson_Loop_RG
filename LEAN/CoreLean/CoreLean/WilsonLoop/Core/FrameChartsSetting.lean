module

public import CoreLean.AA2a
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.FrameCharts
public import CoreLean.WilsonLoop.Core.LocalReference
public import CoreLean.WilsonLoop.Core.LocalisedOperators

/-!
# The charts of a change of frame in a localised setting

In a localised setting let `e^{ia₀𝒜}F` be a small complex move of a field `F` which is regular on the
support `Y`, and let its transform by a complex gauge transformation `u` be, on the bonds of `Y`, a
base `W = e^{ia₀𝐒}U`.  Then the operators with the Dirichlet domain `Y` are covariant at the move under
`u` (Core, `lem:complex-minimisers`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_frameCharts`.

## References

* Core `lem:complex-minimisers`, `eq:base`, `lem:chart-domain`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Lattices SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  RetainedVariational SmallFieldBlocks LatticePaths Blocks

/-- **The charts of the change from a move of the minimal configuration to a base** (Core,
`lem:complex-minimisers`). -/
theorem exists_frameCharts {N : ℕ} [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), S.L = L → 2 ≤ S.mT → 𝔖.D'.HasCollar 𝔖.Y →
      ∀ {m₁ : ℕ} (he₁ : m₁ ≤ e'),
        SupportCollar (𝔖.D'.reblock m₁ he₁).toSeqDom
          ((𝔖.D'.reblock m₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) →
        2 * S.L ≤ (𝔖.D'.reblock m₁ he₁).toSeqDom.R * S.L ^ (𝔖.D'.reblock m₁ he₁).toSeqDom.mM →
      ∀ {α s : ℝ}, 0 ≤ α → 0 < s → (L : ℝ) ^ 2 * α ≤ c → (L : ℝ) * s ≤ c →
      ∀ {F : GField G S.size}, SupportField.restrict 𝔖.Y F ∈ regularFields 𝔖.D' 𝔖.Y hG α →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG α →
      ∀ {𝒜 : Form1 N (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁).toSeqDom)},
        (∀ μ x, 𝒜 μ x ∈ G.lieC) →
        backgroundFieldNorm (S := (𝔖.D'.reblock m₁ he₁).toSeqDom)
          (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0) 𝒜 ≤ s →
      ∀ {βd τ : ℝ}, 0 ≤ τ → 3 * τ ≤ s → ∀ {A : Form1 N S.size} {W : Config N S.size},
        IsBaseRep 𝔖 hG βd τ (U.extend 1).toConfig A W →
      ∀ {u : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁).toSeqDom) →
          (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, u x ∈ G.complexified) →
        (∀ μ x, x ∈ bondsOf ((𝔖.D'.reblock m₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) μ →
          ((AverageHolo.moveC (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
              (aC (𝔖.D'.reblock m₁ he₁).toSeqDom • 𝒜)).gauge u) μ x =
            AverageHolo.moveC ((U.extend 1).toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
              ((𝔖.cutForm A).cast (𝔖.D'.reblock m₁ he₁).size_eq_N0) μ x) →
        LiftCovHyp (S := (𝔖.D'.reblock m₁ he₁).toSeqDom) hG
          (AverageHolo.moveC (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
            (aC (𝔖.D'.reblock m₁ he₁).toSeqDom • 𝒜)) u (S.toTorus 𝔖.Y) ∧
        SFCov.ChartBoth (𝔖.D'.reblock m₁ he₁).toSeqDom
          (AverageHolo.moveC (F.toConfig.cast (𝔖.D'.reblock m₁ he₁).size_eq_N0)
            (aC (𝔖.D'.reblock m₁ he₁).toSeqDom • 𝒜)) u := by
  obtain ⟨c, hc, hmain⟩ := exists_liftCovHyp_of_moves G hG G.isClosed_mats ((L - 1) / 2) (by omega)
  refine ⟨c, hc, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hmT hY m₁ he₁ hcol hRM α s hα hs hαc hsc F hF U hU 𝒜 h𝒜 h𝒜n βd τ
    hτ hτs A W hW u hu hmove
  obtain rfl := hSL
  have hh : SequenceAverages.hS (𝔖.D'.reblock m₁ he₁).toSeqDom = (S.L - 1) / 2 := by
    have h : S.L = 2 * SequenceAverages.hS (𝔖.D'.reblock m₁ he₁).toSeqDom + 1 :=
      SequenceAverages.L_eq (𝔖.D'.reblock m₁ he₁).toSeqDom
    omega
  have hsize := (𝔖.D'.reblock m₁ he₁).size_eq_N0
  have ha₀ : ‖aC (𝔖.D'.reblock m₁ he₁).toSeqDom‖ = a0 (𝔖.D'.reblock m₁ he₁).toSeqDom := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos _).le]
  -- the field `U` is regular on `Y` for the localised sequence
  have hU' : SupportField.restrict 𝔖.Y (U.extend 1) ∈
      regularFields (𝔖.D'.reblock m₁ he₁) 𝔖.Y hG α := by
    refine restrict_mem_regularFields_of_inter_subset 𝔖.Y_subset_X
      (fun i ↦ Finset.inter_subset_left.trans (𝔖.Ω_subset i)) (F := U.extend 1) ?_
    rwa [SupportField.restrict_extend]
  have hF' : SupportField.restrict 𝔖.Y F ∈ regularFields (𝔖.D'.reblock m₁ he₁) 𝔖.Y hG α := hF
  have hgroup (V : GField G S.size) : LatticeKappa.IsGField G (V.toConfig.cast hsize) := by
    rw [← GField.toConfig_cast]; exact GField.isGField_toConfig _
  obtain ⟨hXl, hXb⟩ := hW.retainedBaseComplexBounds hτ hY he₁
  -- the sites of `Y` and their neighbours lie in `X`
  have hYX (x : Site S.size) (hx : x ∈ 𝔖.Y) (z : Site S.size) (hz : dinf z x ≤ 1) : z ∈ 𝔖.X :=
    𝔖.unitCube_subset x hx ((DomainSeq.mem_unitCube 𝔖.D).2 (hz.trans
      ((by omega : 1 ≤ 2).trans (Nat.le_mul_of_pos_right 2 (pow_pos S.L_pos _)))))
  have hmemY {x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁).toSeqDom)}
      (hx : x ∈ (𝔖.D'.reblock m₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) :
      ∃ y ∈ 𝔖.Y, y.cast hsize = x := by
    rw [DomainSeq.ef_preimage_toTorus] at hx
    exact hx
  have hnb {x : Site (SequenceAverages.N0 (𝔖.D'.reblock m₁ he₁).toSeqDom)}
      (hx : x ∈ (𝔖.D'.reblock m₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) :
      x ∈ Site.cast hsize '' (𝔖.X : Set (Site S.size)) ∧
      ∀ μ, x + unit _ μ ∈ Site.cast hsize '' (𝔖.X : Set (Site S.size)) ∧
        x - unit _ μ ∈ Site.cast hsize '' (𝔖.X : Set (Site S.size)) := by
    obtain ⟨y, hy, rfl⟩ := hmemY hx
    refine ⟨⟨y, 𝔖.Y_subset_X hy, rfl⟩, fun μ ↦ ⟨⟨y + unit _ μ, hYX y hy _ (dinf_add_unit y μ),
      Site.cast_add_unit hsize y μ⟩, ⟨y - unit _ μ, hYX y hy _ ?_, ?_⟩⟩⟩
    · have h := dinf_add_unit (y - unit S.size μ) μ
      rwa [sub_add_cancel, dinf_comm] at h
    · have h := Site.cast_add_unit hsize (y - unit S.size μ) μ
      rw [sub_add_cancel] at h
      rw [h, add_sub_cancel_right]
  refine hmain (𝔖.D'.reblock m₁ he₁).toSeqDom hh hmT (S.toTorus 𝔖.Y) hcol hRM
    (F.toConfig.cast hsize) ((U.extend 1).toConfig.cast hsize) (hgroup F) (hgroup (U.extend 1)) α s
    hα hs hαc hsc
    (fun i μ ν x _ hx ↦ DomainSeq.hs_plaq_cast_le_of_mem_regularFields hα hF' i μ ν x hx)
    (fun i μ ν x _ hx ↦ DomainSeq.hs_plaq_cast_le_of_mem_regularFields hα hU' i μ ν x hx)
    (aC (𝔖.D'.reblock m₁ he₁).toSeqDom • 𝒜) ((𝔖.cutForm A).cast hsize)
    (fun μ x hx hx' ↦ ⟨(G.lieCSubmodule hG).smul_mem _ (h𝒜 μ x), hXl μ x (hnb hx).1 (hnb hx').1⟩)
    (fun i μ x hx _ ↦ ⟨?_, ?_⟩) u hu (fun μ x hx hx' ↦ hmove μ x ⟨hx, hx'⟩)
  · -- the move of `F`
    have h₁ := (mul_norm_le_backgroundFieldNorm (S := (𝔖.D'.reblock m₁ he₁).toSeqDom)
      (V := F.toConfig.cast hsize) (A := 𝒜)
      (WalkFamilies.sp_le_vectorBlockSpacing (𝔖.D'.reblock m₁ he₁).toSeqDom
        ((𝔖.D'.reblock m₁ he₁).toSeqDom.mem_toDomSeq_Ω.2 hx.1)) μ).trans h𝒜n
    have h₂ : Lattices.sp (𝔖.D'.reblock m₁ he₁).toSeqDom.L (𝔖.D'.reblock m₁ he₁).toSeqDom.k i =
        a0 (𝔖.D'.reblock m₁ he₁).toSeqDom * (S.L : ℝ) ^ i := by
      simp only [Lattices.sp, SequenceAverages.a0, DomainSeq.toSeqDom_L]; ring
    rw [h₂] at h₁
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, ha₀]
    change (S.L : ℝ) ^ i * (a0 (𝔖.D'.reblock m₁ he₁).toSeqDom * ‖𝒜 μ x‖) ≤ s
    refine le_of_eq_of_le ?_ h₁
    ring
  · -- the move of `U`
    have hsc' : i ≤ (𝔖.D'.reblock m₁ he₁).toSeqDom.toDomSeq.sc x :=
      ((𝔖.D'.reblock m₁ he₁).toSeqDom.toDomSeq.mem_iff x i).1
        ((𝔖.D'.reblock m₁ he₁).toSeqDom.mem_toDomSeq_Ω.2 hx.1)
    have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
    have h₁ := hXb x (hnb hx.2).1 (hnb hx.2).2 μ 0 μ
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL₁ hsc')
      (norm_nonneg ((𝔖.cutForm A).cast hsize μ x))
    refine h₂.trans (le_trans (le_add_of_nonneg_right ?_) (h₁.trans hτs))
    positivity

end CoreLean.WilsonLoop.LocalisedSetting
