module

public import CoreLean.WilsonLoop.Core.LiftCovariance
public import CoreLean.WilsonLoop.Core.MoveCones
public import CoreLean.WilsonLoop.Core.SupportBridge
public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# The charts of a change of frame

Let `V = e^{iX}F` be a small complex move of a gauge field `F` with small plaquettes, and let its
transform by a complex gauge transformation `u` be, on the bonds of the Dirichlet domain, a small move
of a second such gauge field.  Then the operators of the domain are covariant at `V` under `u` (Core,
`lem:complex-minimisers`).  No bound of `u` is needed.

## Main statements

* `CoreLean.RetainedVariational.exists_liftCovHyp_of_moves`: the hypotheses of the covariance.
* `CoreLean.WilsonLoop.DomainSeq.hs_plaq_cast_le_of_mem_regularFields`: the plaquettes of a regular
  field on a support, on the lattice of the operators.

## References

* Core `lem:complex-minimisers`, `lem:chart-domain`, `def:regular-fields`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete WalkLocal
  RetainedGauge LatticePaths
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The covariance of the operators at a small complex move whose transform is a small complex
move** (Core, `lem:complex-minimisers`). -/
theorem exists_liftCovHyp_of_moves [NeZero N] (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → 2 ≤ S.mT →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), SupportCollar S (S.ef ⁻¹' Ω) →
        2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ F F' : Config N (SequenceAverages.N0 S), LatticeKappa.IsGField G F →
        LatticeKappa.IsGField G F' →
      ∀ α s : ℝ, 0 ≤ α → 0 < s → (S.L : ℝ) ^ 2 * α ≤ c → (S.L : ℝ) * s ≤ c →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω i ∩ S.ef ⁻¹' Ω) μ ν x →
        hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Ω i ∩ S.ef ⁻¹' Ω) μ ν x →
        hs ((plaq F' μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k i) ^ 2) →
      ∀ X X' : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, x ∈ S.ef ⁻¹' Ω → x + unit _ μ ∈ S.ef ⁻¹' Ω → X μ x ∈ G.lieC ∧ X' μ x ∈ G.lieC) →
      (∀ i μ x, x ∈ S.ef ⁻¹' S.Ω i ∩ S.ef ⁻¹' Ω → x + unit _ μ ∈ S.ef ⁻¹' S.Ω i ∩ S.ef ⁻¹' Ω →
        (S.L : ℝ) ^ i * ‖X μ x‖ ≤ s ∧ (S.L : ℝ) ^ i * ‖X' μ x‖ ≤ s) →
      ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x, u x ∈ G.complexified) →
      (∀ μ x, x ∈ S.ef ⁻¹' Ω → x + unit _ μ ∈ S.ef ⁻¹' Ω →
        ((AverageHolo.moveC F X).gauge u) μ x = AverageHolo.moveC F' X' μ x) →
        LiftCovHyp hG (AverageHolo.moveC F X) u Ω ∧ SFCov.ChartBoth S (AverageHolo.moveC F X) u := by
  obtain ⟨c, hc, hQ⟩ := exists_qGood1_of_move G hG hGc h hh
  refine ⟨c, hc, ?_⟩
  intro S hSh hmT Ω hcol hRM F F' hF hF' α s hα hs₀ hαc hsc hP hP' X X' hX hXs u hu hmove
  have ha : aC S ≠ 0 := aC_ne S
  have ha₀ : 0 < a0 S := a0_pos S
  have hna : ‖aC S‖ = a0 S := by rw [aC, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  have hsp (i : ℕ) : sp S.L S.k i = a0 S * (S.L : ℝ) ^ i := by
    simp only [Lattices.sp, SequenceAverages.a0]; ring
  -- a move `e^{iX}F` in the units of the operators
  have hunit (Y : Mat) : (Complex.I * aC S) • ((aC S)⁻¹ • Y) = Complex.I • Y := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have hscale (i : ℕ) (Y : Mat) : sp S.L S.k i * ‖(aC S)⁻¹ • Y‖ = (S.L : ℝ) ^ i * ‖Y‖ := by
    rw [hsp, norm_smul, norm_inv, hna]
    field_simp
  have hlie {Y : Mat} (hY : Y ∈ G.lieC) : (aC S)⁻¹ • Y ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ hY
  have hgood := hQ S hSh hmT (S.ef ⁻¹' Ω) hcol hRM F hF α s hα hs₀ hαc hsc hP ((aC S)⁻¹ • X)
    (fun μ x hx hx' ↦ hlie (hX μ x hx hx').1)
    (fun i μ x hx hx' ↦ (hscale i (X μ x)).le.trans (hXs i μ x hx hx').1) (AverageHolo.moveC F X)
    (fun μ x _ _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, hunit]
      rfl)
  have hgood' := hQ S hSh hmT (S.ef ⁻¹' Ω) hcol hRM F' hF' α s hα hs₀ hαc hsc hP' ((aC S)⁻¹ • X')
    (fun μ x hx hx' ↦ hlie (hX μ x hx hx').2)
    (fun i μ x hx hx' ↦ (hscale i (X' μ x)).le.trans (hXs i μ x hx hx').2)
    ((AverageHolo.moveC F X).gauge u) (fun μ x hx hx' ↦ by
      rw [hmove μ x hx hx', Pi.smul_apply, Pi.smul_apply, hunit]
      rfl)
  obtain ⟨hchart, hboth⟩ := chartBoth_goodBoth_of_qGood1 hmT hgood hgood'
  exact ⟨LiftCovHyp.of_charts hG Ω (RetainedSmallField.level_size_all S hmT) hu
    (fun x ↦ G.complexified.inv_mem (hu x)) hchart hboth, hchart⟩

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SequenceAverages SequenceIndex RetainedVariational RetainedSmallField LatticePaths
open scoped Matrix.Norms.L2Operator

/-- **The plaquettes of a field which is regular on a support, on the lattice of the operators**
(Core, `def:regular-fields`(i)). -/
theorem hs_plaq_cast_le_of_mem_regularFields {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} {α : ℝ} (hα : 0 ≤ α) {F : GField G S.size}
    (hF : SupportField.restrict W F ∈ regularFields D W hG α) (i : ℕ) (μ ν : Fin 4)
    (x : Site (SequenceAverages.N0 D.toSeqDom))
    (hx : PlaqIn (D.toSeqDom.ef ⁻¹' D.toSeqDom.Ω i ∩ D.toSeqDom.ef ⁻¹' S.toTorus W) μ ν x) :
    hs ((plaq (F.toConfig.cast D.size_eq_N0) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      α * (a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k i) ^ 2 := by
  have hi : i ≤ D.toSeqDom.k := by
    by_contra h
    have hx₁ := D.toSeqDom.mem_toDomSeq_Ω.2 hx.1.1
    rw [D.toSeqDom.toDomSeq.Ω_empty (not_le.1 h)] at hx₁
    exact hx₁
  have h := (supportedRegularField_toSupported_iff (D := D) hG α (SupportField.restrict W F) hα).2 hF
  rw [SupportField.toSupported_restrict, ← D.ef_preimage_toTorus] at h
  have h' := hs_plaq_sub_one_le_of_baseFieldBounds (Set.Subset.refl _) h.2 hi hx
  rwa [plaq_restrict_eq' D.toSeqDom (D.toSeqDom.ef ⁻¹' S.toTorus W) (F.toConfig.cast D.size_eq_N0)
    ⟨hx.1.2, hx.2.1.2, hx.2.2.1.2, hx.2.2.2.2⟩] at h'

end CoreLean.WilsonLoop.DomainSeq
