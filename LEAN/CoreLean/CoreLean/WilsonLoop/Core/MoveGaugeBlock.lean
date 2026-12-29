module

public import CoreLean.WilsonLoop.Core.LocalisedSetting
public import CoreLean.WilsonLoop.Core.MoveGaugeBound

/-!
# The gauge transformation of a real move on one block — `lem:gauged-bound`

The gauge transformation `g` of a gauged move `𝒢(A; U) = (e^{ia₀A}U)^g` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:gauged-move`) is formed on each block of the sequence of domains from
the values of `U` and `A` on the bonds of the block.  So for a gauge field `U` and a form `A` with
values in `𝔤` it has values in `G` on every block on which the plaquettes of `U` and the form are
small, whatever `U` and `A` are elsewhere.  The bound of `g` on one block is
`DomainSeq.exists_norm_moveGauge_sub_one_le`.

## Main statements

* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_mem`,
  `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_mem_of_mem_sites`: the values on one block, on
  upstream's lattice and on ours.
* `DomainSeq.exists_moveGauge_mem` and `DomainSeq.exists_moveGauge_one_mem` give the
  global result with a collar and its specialisation to the trivial field.

## Implementation notes

Upstream has the membership for fields which are small on all blocks
(`RetainedGauge.admissibleTransformation_move_mem_on_group_chart`).  It is applied to the field and
the form which are cut off outside the block: the field is `1` there and the form vanishes.

## References

* Core, `def:gauged-move`, `lem:gauged-bound`, `lem:admissible-explicit`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedAdmissiblePair PairConcrete WalkLocal LatticePaths AverageHolo LatticeKappa
  MultiscaleAverages RelativeAverage WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **The transformation of a small real move on one block has values in `G`** (Core,
`lem:gauged-bound`, `lem:admissible-explicit`), on a sequence of domains: there is `ρ > 0`,
depending on `G` and the block size only, with the following property.  Let `Δ` be the block of a
point of the determining set, of the scale `a_j`, `U` a gauge field with
`|U(∂p) - 1| ≤ α (a₀/a_j)²`, `α ≤ ρ`, at the plaquettes with corners in `Δ`, and `A` a form with
values in `𝔤` and `a_j |A| ≤ ρ` on the bonds of `Δ`.  Then the transformation of `e^{ia₀A}U`
relative to `U` has values in `G` on `Δ`. -/
theorem exists_principalAdmissibleTransformation_mem (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h → ∀ (p : BPt S)
      (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (α : ℝ),
      IsGField G U → 0 ≤ α → α ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        A μ x ∈ G.lie ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ ρ) →
      ∀ x, S.ef x ∈ S.Δy p.val →
        principalAdmissibleTransformation S .mean U (moveC U (aC S • A)) x ∈ G.carrier := by
  classical
  obtain ⟨r₀, hr₀, hG⟩ := admissibleTransformation_move_mem_on_group_chart G hGc
  obtain ⟨ρ, C, hρ, -, H⟩ := exists_move_of_move_chart G hGc h hh
    (r₀ := min r₀ (1 / 2)) (by positivity)
  refine ⟨ρ, hρ, fun S hSh p U A α hU hα hαρ hP hA x hx ↦ ?_⟩
  have hSize (q : BPt S) (j : ℕ) (hj : j < q.val.1) :
      4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le q.property.1))
  -- the field and the form, cut off outside the block
  set U' : Config N (SequenceAverages.N0 S) := fun μ z ↦
    if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then U μ z else 1 with hU'_def
  set A' : Form1 N (SequenceAverages.N0 S) := fun μ z ↦
    if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then A μ z else 0 with hA'_def
  have hU' : IsGField G U' := fun μ z ↦ by
    rw [hU'_def]
    beta_reduce
    split_ifs
    exacts [hU μ z, G.carrier.one_mem]
  have hA' (μ) (z) : A' μ z ∈ G.lie := by
    rw [hA'_def]
    beta_reduce
    split_ifs with hz
    exacts [(hA μ z hz.1 hz.2).1, G.zero_mem_lie]
  -- in the other blocks they are trivial
  have hne {q : BPt S} (hq : q ≠ p) {z} (hz : S.ef z ∈ S.Δy q.val) : S.ef z ∉ S.Δy p.val :=
    fun hz' ↦ hq ((determiningBlockOfFine_eq S z q hz).symm.trans
      (determiningBlockOfFine_eq S z p hz'))
  have hchart (q : BPt S) :
      AdmissibleTransformationGroupChart S .mean U' (moveC U' (aC S • A')) q (min r₀ (1 / 2)) := by
    have key := (H S hSh q U' 0 A' α 0 ρ hU' hα hαρ le_rfl hρ.le hρ.le le_rfl
      (fun μ ν z hμν hz ↦ ?_) (fun μ z _ _ ↦ ⟨by simpa using G.lie_subset_lieC G.zero_mem_lie,
        by simp⟩) fun μ z hz _ ↦ ?_).1
    · rw [smul_zero, moveC_zero] at key
      exact key
    · let X := (S.ef ⁻¹' S.Δy q.val).toFinset
      have hx : plaqCorners z μ ν ⊆ X := by
        simpa only [plaqCorners_subset_iff, X, Set.mem_toFinset, PlaqIn] using hz
      have heq : EqOnBondsIn X U' (if q = p then U else oneC) := by
        intro b hb
        have hb' := mem_bondsIn.1 hb
        simp only [X, Set.mem_toFinset, Set.mem_preimage] at hb'
        split_ifs with hq
        · subst q
          exact ite_eq_left hb'
        · exact ite_eq_right fun h ↦ hne hq hb'.1 h.1
      rw [plaq_congr_of_bondsIn heq hx]
      split_ifs with hq
      · subst q
        exact hP μ ν z hμν hz
      · rw [plaq_oneC, Units.val_one, sub_self,
          show hs (0 : Matrix (Fin N) (Fin N) ℂ) = 0 by simp [hs, hs2, ntr]]
        positivity
    · rw [hA'_def]
      beta_reduce
      split_ifs with h
      · obtain rfl : q = p := by_contra fun hq ↦ hne hq hz h.1
        exact (hA μ z h.1 h.2).2
      · simpa using hρ.le
  have hx' := hG S .mean U' A' hSize hU' hA'
    (fun q ↦ admissiblePair_groupChart_mono S q _ _ (min_le_left _ _) (hchart q)) x
  rw [principalAdmissibleTransformation_move_congr_on_determining_block S .mean p (hSize p)
    (U₀' := U') (A' := A') (fun μ z h₁ h₂ ↦ (ite_eq_left ⟨h₁, h₂⟩).symm)
      (fun μ z h₁ h₂ ↦ (ite_eq_left ⟨h₁, h₂⟩).symm) x hx,
    principalAdmissibleTransformation_eq_series_on_block S .mean _ _ p (hSize p)
      ((min_le_right _ _).trans_lt one_half_lt_one) (hchart p) x hx]
  exact hx'

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedVariational PairConcrete WalkLocal LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The gauge transformation of a real gauged move has values in `G`** (Core, `def:gauged-move`,
`lem:gauged-bound`): there is `ρ > 0`, depending on `G` and `L` only, with the following property.
Let the plaquettes of the gauge field `U` in the cell of a site `x` of the layer `j` be at most
`α (a₀/a_j)²`, `α ≤ ρ`, and let the form `A` have on the bonds of the cell values in `𝔤` and
`a_j‖A‖ ≤ ρ`.  Then the gauge transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` has a value in `G` at
`x`. -/
theorem exists_moveGauge_mem_of_mem_sites (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A : Form1 N S.size) (α : ℝ),
      0 ≤ α → α ≤ ρ →
      ∀ (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx),
      ∀ x ∈ (S.cells j hj).sites y, D.toDomSeq.sc x = j →
      (∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
        (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        A b.1 b.2 ∈ G.lie ∧ S.spacing j * ‖A b.1 b.2‖ ≤ ρ) →
      D.moveGauge A U.toConfig x ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨ρ, hρ, H⟩ := exists_principalAdmissibleTransformation_mem G G.isClosed_mats
      ((L - 1) / 2) hL
    refine ⟨ρ, hρ, ?_⟩
    intro S hS e he R _ D U A α hα hαρ j hj y x hx hxj hP hA
    subst hS
    set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp_def
    have hxp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨hs, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
    obtain rfl : p.val.1 = j := hs.symm.trans hxj
    obtain rfl : D.bptSite p = y := (CubeGrid.mem_sites.1 hxp').symm.trans (CubeGrid.mem_sites.1 hx)
    refine H D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) α ?_
      hα hαρ (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hα hP μ ν z)
        (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
          (P := fun X ↦ X ∈ G.lie ∧ S.spacing p.val.1 * ‖X‖ ≤ ρ) hA) (x.cast D.size_eq_N0) hxp
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **The gauge transformation of a real gauged move has values in `G`** (Core, `def:gauged-move`,
`lem:gauged-bound`): there is `ρ > 0`, depending on `G` and `L` only, such that for a set `W`
with a collar, a gauge field `U` whose plaquettes in `W ∩ Ω_i` are at most `α (a₀/a_i)²`, `α ≤ ρ`,
and a form `A` with values in `𝔤` and `a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`, the gauge
transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` has values in `G`.

Apply `exists_moveGauge_mem_of_mem_sites` on the determining block of each site. The collar
places the positive plaquettes of each block in the support. -/
theorem exists_moveGauge_mem (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {U : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ ρ → D.PlaqDevLE W α U →
      ∀ {A : Form1 N S.size}, (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, D.spacingAt x * ‖A μ x‖ ≤ ρ) →
      ∀ x, D.moveGauge A U.toConfig x ∈ G.carrier := by
  obtain ⟨ρ, hρ, H⟩ := exists_moveGauge_mem_of_mem_sites G L
  refine ⟨ρ, hρ, ?_⟩
  intro S hS e he R _ D _ W hW U α hα hαρ hU A hA hAn x
  let p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
  obtain ⟨hs, hx⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p
    (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))
  refine H hS D U A α hα hαρ _ p.2.1 _ x hx hs
    (hW.plaqDev_le p.2.1 (hU _ p.2.1) hx hs) fun b hb ↦ ⟨hA _ _, ?_⟩
  have hz := (D.ef_mem_Δy_iff p b.2).2 (CubeGrid.mem_sites.1 (mem_bondsIn.1 hb).1)
  rw [← (D.sc_eq_and_mem_sites_of_ef_mem_Δy p hz).1]
  exact hAn b.1 b.2

/-- **The gauge transformation of a real move of the trivial field takes its values in `G`** (Core,
`lem:admissible-explicit`, `eq:gauged-move`): there is a number `ρ > 0`, depending on `G` and `L`
only, such that this holds for the forms `A` with values in `𝔤` with `a(x)|A(x)| ≤ ρ`, `a(x)` the
spacing of the block of `x`.  It is `exists_moveGauge_mem` at the base `1`. -/
theorem exists_moveGauge_one_mem [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (A : Form1 N S.size), (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, D.spacingAt x * ‖A μ x‖ ≤ ρ) →
      ∀ x, D.moveGauge A 1 x ∈ G.carrier := by
  obtain ⟨ρ, hρ, H⟩ := exists_moveGauge_mem G L
  refine ⟨ρ, hρ, fun {S} hS {e he R _} D hRM A hA hAn x ↦ ?_⟩
  rw [← GField.toConfig_one (G := G)]
  exact H hS hRM D.hasCollar_univ (U := 1) le_rfl hρ.le
    ((restrict_mem_regularFields_iff (1 : GField G S.size)).1
      (one_mem_regularFields (hG := hG) le_rfl)).1 hA hAn x

end CoreLean.WilsonLoop.DomainSeq
