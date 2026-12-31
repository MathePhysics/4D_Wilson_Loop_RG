module

public import CoreLean.RetainedSupportMovedMinimiserTheorem
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.ComplexCriticalField

/-!
# The critical equation of the minimiser at complex data

The background field `𝓗(𝔟_B)` at a base `U₀` is a holomorphic function of the rows `B`, and
`e^{ia₀𝓗(𝔟_B)}U₀` is a critical field for `B` with values in `𝔤`.  So it satisfies the critical
equation at all complex rows of the polydisc (Core, the proof of `lem:complex-minimisers`, the
pair `(W_*, J(W_*))`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_complexCriticalField_supportBackgroundField`.

## References

* Core `lem:complex-minimisers`, `thm:background-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators BlockHolonomies
  PairConcrete WalkLocal SFBounds RetainedVariational BlockFormDirichlet BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The critical equation of the minimiser at complex rows** (Core, the proof of
`lem:complex-minimisers`): there is `c > 0`, depending on `L` and `G` only, such that at a base
`(V₀, U₀)` of the background field on a support `W` which contains the sites within `7a₁` of `Ω₁`,
with `B₆ρ ≤ c` and with plaquettes of `U₀` on `W` of at most `ε(a₀/a_j)²`, `ε ≤ c`, the
configuration `e^{ia₀𝓗(𝔟_B)}U₀` satisfies the critical equation at every complex row `B` of the
polydisc. -/
theorem exists_complexCriticalField_supportBackgroundField (hG : G.LieInput)
    (hGc : IsClosed G.mats) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 4 * S.L ≤ R * S.L ^ e → ∀ W : Finset (Site S.size),
      (∀ x : Site (SequenceAverages.N0 D.toSeqDom), ∀ y ∈ D.toSeqDom.Ω 1,
        dist (D.toSeqDom.ef x) y ≤ 7 * sp D.toSeqDom.L D.toSeqDom.k 1 →
          x ∈ Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) →
      ∀ (a₀v : ℝ) (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ : ℝ),
      D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → 0 ≤ B₆ → B₆ * ρ ≤ c →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c →
      (∀ j ≤ D.toSeqDom.k, PlaqBoundHS (U₀.toConfig.cast D.size_eq_N0)
        (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j)
        (ε * (a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k j) ^ 2)) →
      ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) ρ,
        ComplexCriticalField D.toSeqDom hG (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • D.supportBackgroundField hG W V₀ U₀ ρ B₆ B)) := by
  obtain ⟨c, hc, h⟩ := exists_complexCriticalField_of_real hG hGc L hL
  refine ⟨c, hc, ?_⟩
  intro S hSL e he R _ D hRM W hW a₀v V₀ U₀ ρ B₆ hbase hB₆ hBρ ε hε hεc hP
  obtain ⟨W', hW'⟩ : ∃ W' : Set (Site (SequenceAverages.N0 D.toSeqDom)),
      W' = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)),
      Z = {z | ∃ y ∈ D.toSeqDom.Ω 1, dist z y ≤ 5 * sp D.toSeqDom.L D.toSeqDom.k 1} := ⟨_, rfl⟩
  have hsp : 0 < sp D.toSeqDom.L D.toSeqDom.k 1 := Lattices.sp_pos D.toSeqDom.Lpos 1
  have ha : a0 D.toSeqDom ≤ sp D.toSeqDom.L D.toSeqDom.k 1 := by
    have h₀ := D.toSeqDom.sp_mono_one
    simpa only [sp, pow_zero, one_mul] using h₀
  have hcollar : SupportCollar D.toSeqDom W' := fun x y hy hxy ↦ by
    rw [hW']
    exact hW x y hy (hxy.trans (by linarith only [hsp]))
  have hRM₂ : 2 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM :=
    (Nat.mul_le_mul_right D.toSeqDom.L (by norm_num : 2 ≤ 4)).trans hRM
  have hwide : D.toSeqDom.IsWide Z := Or.inr fun z hz ↦ by rw [hZ]; exact hz
  have hnear : ∀ x : Site (SequenceAverages.N0 D.toSeqDom), D.toSeqDom.ef x ∈ Z → x ∈ W' ∧
      ∀ i : Fin 4, x + unit _ i ∈ W' ∧ x - unit _ i ∈ W' := fun x hx ↦ by
    rw [hZ] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    rw [hW']
    refine ⟨hW x y hy (hxy.trans (by linarith only [hsp])), fun i ↦ ⟨?_, ?_⟩⟩
    · refine hW _ y hy ((dist_triangle _ (D.toSeqDom.ef x) _).trans ?_)
      linarith only [hxy, ha, hsp, RetainedSmallField.dist_ef_add_unit D.toSeqDom x i]
    · have h₁ := RetainedSmallField.dist_ef_add_unit D.toSeqDom (x - unit _ i) i
      rw [sub_add_cancel, dist_comm] at h₁
      refine hW _ y hy ((dist_triangle _ (D.toSeqDom.ef x) _).trans ?_)
      linarith only [hxy, ha, hsp, h₁]
  have hfam := hbase.isLandauFamilyOn_supportBackgroundField
  have hpre : D.toSeqDom.ef ⁻¹' S.toTorus W = W' := by rw [hW']; exact D.ef_preimage_toTorus W
  intro B hB
  refine h D.toSeqDom hSL hRM Z W' (U₀.toConfig.cast D.size_eq_N0) hwide ?_ ?_ ?_ hnear ε hε hεc
    (by rw [hW']; exact hP) (D.supportBackgroundField hG W V₀ U₀ ρ B₆) ρ hfam.analyticOnNhd
    (fun B hB ↦ ⟨fun μ x ↦ ?_, ?_⟩) (fun B hB ↦ ⟨(hfam.real B hB).mem_lie, ?_⟩) B hB
  · rw [← GField.toConfig_cast]
    exact fun μ x ↦ ((U₀.cast D.size_eq_N0) μ x).2
  · exact support_chart_test_support D.toSeqDom hcollar hRM₂ _
  · intro b hb
    have h₀ := ef_initialFine D.toSeqDom b
    have h₁ : D.toSeqDom.ef (ynext D.toSeqDom b.scale (initialFine D.toSeqDom b) b.val.2.2) =
        D.toSeqDom.bend b.scale b.val.2.1 b.val.2.2 := by
      rw [ef_ynext, ef_initialFine]
      rfl
    exact ⟨⟨_, (hnear _ (by rw [h₀]; exact hb.1)).1, h₀⟩, ⟨_, (hnear _ (by rw [h₁]; exact hb.2)).1, h₁⟩⟩
  · rw [← (hfam.complex B hB).piF1_eq]
    exact QLieC.piF1_mem hG _ _ μ x
  · have h₁ := (hfam.complex B hB).backgroundFieldNorm_le
    have h₂ : landauFieldNorm (U₀.toConfig.cast D.size_eq_N0) (fun _ ↦ 1)
        (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) ≤
          backgroundFieldNorm (U₀.toConfig.cast D.size_eq_N0)
            (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B) := by
      rw [backgroundFieldNorm, add_assoc]
      exact le_add_of_nonneg_right (add_nonneg
        (landauValueNorm_nonneg (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3) _)
        (landauValueNorm_nonneg (fun _ ↦ 1) (fun _ ↦ zero_le_one) (-3) _))
    exact (h₂.trans h₁).trans ((mul_le_mul_of_nonneg_left hB.2 hB₆).trans hBρ)
  · have h₁ := (hfam.real B hB).supportedCriticalField
    rw [hpre] at h₁
    exact (retained_support_critical_iff D.toSeqDom hG W' hcollar hRM₂ _).2 h₁

end CoreLean.WilsonLoop.DomainSeq
