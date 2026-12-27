module

public import CoreLean.P3B28a
public import CoreLean.P3B4
public import CoreLean.WilsonLoop.Core.BoxPairReal
public import CoreLean.WilsonLoop.Core.SupportMovedBase

/-!
# The trivial configuration as a base of the background field

The proof of `prop:box-general`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) applies
`thm:background-field` "on the support `Λ_X` and at this base", the trivial configuration, and gets
a gauge transformation with values in the group.  This file has the two facts for every sequence of
domains and every support.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.isSupportBackgroundBase_one`: the trivial
  configuration is a base of the background field on every support.
* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_one_mem`: the gauge transformation of the gauged
  move of the trivial configuration by a small form with values in `𝔤` has its values in `G`.

## References

* Core, `prop:box-general`(iii), `thm:background-field`, `thm:support`, `lem:admissible-explicit`,
  `eq:gauged-move`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge SequenceAverages
  SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {G : GaugeGroup N}

/-- **The gauge transformation of a real move of the trivial field takes its values in `G`** (Core,
`lem:admissible-explicit`, `eq:gauged-move`): there is a number `ρ > 0`, depending on `G` and `L`
only, such that this holds for the forms `A` with values in `𝔤` with `a(x)|A(x)| ≤ ρ`, `a(x)` the
spacing of the block of `x`. -/
theorem exists_moveGauge_one_mem [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (A : Form1 N S.size), (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      ∀ x, D.moveGauge A 1 x ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨ρ, hρ, H⟩ := principal_gauge_analytic G G.isClosed_mats ((L - 1) / 2) hL
    refine ⟨ρ / 2, half_pos hρ, fun {S} hS {e he R _} D hRM A hA hAn x ↦ ?_⟩
    subst hS
    set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp
    have hval : supportedConfigValue D.toSeqDom (Site.cast D.size_eq_N0 ''
        ((univ : Finset (Site S.size)) : Set (Site S.size)))
        ((1 : SupportField G univ).toSupported D.toSeqDom D.size_eq_N0) =
          (1 : Config N S.size).cast D.size_eq_N0 := by
      rw [SupportField.supportedConfigValue_toSupported, SupportField.extend_one_one,
        GField.toConfig_one]
    have hch (p : BPt D.toSeqDom) (hp : 1 ≤ p.val.1) := WalkFamilies.blockCharts_of_supported hG
      (S := D.toSeqDom) (W := Site.cast D.size_eq_N0 ''
        ((univ : Finset (Site S.size)) : Set (Site S.size)))
      (fun x _ _ _ ↦ ⟨x.cast D.size_eq_N0.symm, by simp, by simp⟩) (by exact_mod_cast hRM) le_rfl
      ((supportedRegularField_toSupported_iff (D := D) (W := univ) hG 0 1 le_rfl).2
        (one_mem_regularFields le_rfl)) p hp
    rw [hval] at hch
    refine (H D.toSeqDom rfl ((1 : Config N S.size).cast D.size_eq_N0) 0 le_rfl
      (by simpa using hρ.le) (fun μ y ↦ ?_) hch p (Form1.cast D.size_eq_N0 A) (fun i y hy _ ↦ ?_)
      (x.cast D.size_eq_N0) (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))).2
      fun i y ↦ ?_
    · rw [Config.cast_one]
      exact G.carrier.one_mem
    · rw [← determiningBlock_local_spacing _ p y hy]
      obtain ⟨z, rfl⟩ : ∃ z : Site S.size, z.cast D.size_eq_N0 = y :=
        ⟨y.cast D.size_eq_N0.symm, by simp⟩
      rw [Form1.cast_apply_cast]
      exact hAn i z
    · obtain ⟨z, rfl⟩ : ∃ z : Site S.size, z.cast D.size_eq_N0 = y :=
        ⟨y.cast D.size_eq_N0.symm, by simp⟩
      rw [Form1.cast_apply_cast]
      exact hA i z
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **The trivial configuration is a base of the background field** (Core, `thm:background-field`,
`thm:support`, `def:pair-setting`) on every support of a sequence, on the polydiscs of radius
`C_dε`, `C'_dε ≤ a^v_1`: it is minimal for the trivial data. -/
theorem _root_.CoreLean.WilsonLoop.HasSupportMovedMinimiser.isSupportBackgroundBase_one
    [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} (h : HasSupportMovedMinimiser K hr hG Kd)
    (hD : D.FitsBlock L K.eM₁ K.R₂) (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e)
    (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂)
    {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) :
    D.IsSupportBackgroundBase hG W.sites K.a₀v 1 1 (Kd.Cd * ε) Kd.B₆ :=
  h D hD heM₁ W hM hR 1 _ ε hε hCd' ((isRegularData_one hr D W.sites).mono hε)
    (isMinimal_one hr D W.sites hG K.a₀v_pos.le) 1 rfl

end DomainSeq

end CoreLean.WilsonLoop
