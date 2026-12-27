module

public import CoreLean.WilsonLoop.Core.GaugedMoveSequences
public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas

/-!
# The averages of a gauged move with real form, at an outer bond of a link

The data of a link of the chain are, on the outer bonds, the averages of the gauged move of the
configuration from which the link starts (`def:chain-pair`(iii)–(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  Where that configuration has values in `G` and the form
of the move has values in `𝔤`, so have the averages, and they are near those of the configuration.

The configuration is regular for its own sequence `D'`, and the gauged move is that of the sequence
`D` of the link.  Both are read where the layers of the two sequences agree.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_mem`: the gauge transformation of a gauged move
  with real form at a regular gauge field has values in `G`.
* `CoreLean.WilsonLoop.DomainSeq.exists_complexAverage_gaugedMove_real`: the averages.

## References

* Core, `def:gauged-move`, `lem:gauged-bound`, `def:chain-pair`(iii)–(v),
  `prop:relative-average-order`(vi), the proof of `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo RetainedGauge RetainedVariational SequenceIndex SupportField WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The gauge transformation of a real gauged move has values in `G`** (Core, `def:gauged-move`,
`lem:gauged-bound`): there is `ρ > 0`, depending on `G` and `L` only, such that for a gauge field
`U` whose restriction to a set `W` with a collar lies in `𝔘_W(α)`, `α ≤ ρ`, and a form `A` with
values in `𝔤` and `a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`, the gauge transformation `g` of
`𝒢(A; U) = (e^{ia₀A}U)^g` has values in `G`.

It is `exists_moveGauge_chart` for real forms, and `exists_moveGauge_one_mem` for a regular base. -/
theorem exists_moveGauge_mem (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {U : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ ρ → restrict W U ∈ regularFields D W hG α →
      ∀ {A : Form1 N S.size}, (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, D.spacingAt x * ‖A μ x‖ ≤ ρ) → ∀ x, D.moveGauge A U.toConfig x ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ, hρ, H⟩ := principal_gauge_analytic G G.isClosed_mats ((L - 1) / 2) hL
  have hL₀ : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  refine ⟨min (ρ / 2) (2 * ρ / L ^ 2), by positivity, ?_⟩
  intro S hS e he R _ D hRM W hW U α hα hαρ hU A hA hAn x
  have hα' : (S.L : ℝ) ^ 2 * α ≤ 2 * ρ := by
    rw [hS]
    exact (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
  refine (H D.toSeqDom (hS ▸ rfl) (U.toConfig.cast D.size_eq_N0) α hα hα' ?_
    (determiningBlockPlaquetteChart_of_mem_regularFields hRM hW hα hU)
    (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)) (Form1.cast D.size_eq_N0 A)
    (fun i y hy _ ↦ ?_) (x.cast D.size_eq_N0)
    (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))).2 fun i y ↦ ?_
  · rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  · rw [← determiningBlock_local_spacing _ _ y hy]
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast, ← spacingAt_eq_vectorBlockSpacing]
    exact (hAn i z).trans (min_le_left _ _)
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast]
    exact hA i z

/-- **The averages of a real gauged move at an outer bond** (Core, `def:chain-pair`(iii)–(v), the
proof of `lem:component-hypotheses`(ii); `lem:gauged-bound`, `prop:relative-average-order`(vi)):
there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.
Let `U₀` be a gauge field in `𝔘_W(α)`, `α ≤ c`, for a sequence `D'` and a set `W` with its collar.
Let `Y` be a union of blocks of `D'` where the layers of `D` and `D'` are the same, `c₀` a
configuration which is `U₀` on `Y`, and `H` a form with values in `𝔤` and `a(x)‖H‖ ≤ t ≤ c` on `Y`.
Then at a bond of `T^{(j)}` whose blocks lie in `Y`, in `W` and in the domain `j` of `D'`, the
average of the gauged move `𝒢(H; c₀)` of the sequence `D` has a value in `G`, within `K t` of the
average of `U₀`.

`exists_bondDeviation_averages_gaugedMove_le` assumes that the gauged move is a regular gauge field;
here this is not known, and the base is known on `Y` only. -/
theorem exists_complexAverage_gaugedMove_real {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
      {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}, 2 * S.L ≤ R' * S.L ^ e' →
      ∀ {W : Finset (Site S.size)}, D'.HasCollar W → ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → restrict W U₀ ∈ regularFields D' W hG α →
      ∀ {Y : Finset (Site S.size)}, D'.IsBlockUnion Y →
      (∀ x ∈ Y, D.toDomSeq.sc x = D'.toDomSeq.sc x) →
      ∀ {c₀ : Config N S.size}, EqOnBondsIn Y c₀ U₀.toConfig →
      ∀ {H : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn Y, H b.1 b.2 ∈ G.lie ∧ D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ t) →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ Y →
        S.bondCells hj b ⊆ W → S.bondCells hj b ⊆ D'.Ω j →
        ∃ g : G.carrier, S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 = g ∧
          ‖((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
            (((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
              Matrix (Fin N) (Fin N) ℂ)‖ ≤ K * t := by
  classical
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c₁, K, hc₁, hK, hnear⟩ := exists_gaugedMove_near hG L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_extend_eq_complexAverage hr L
  obtain ⟨c₃, hc₃, hmem⟩ := exists_moveGauge_mem hG L
  obtain ⟨c₄, hc₄, hmove⟩ := exists_fieldAverage_eq_Mpow_LogM_of_move G hr hL0
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := by omega
    positivity
  refine ⟨min (min c₁ c₂) (min c₃ (min c₄ (c₄ / (L : ℝ) ^ 2))), K, by positivity, hK, ?_⟩
  intro S hS hmT e e' he he' R R' _ _ D D' hRM W hW U₀ α hα hαc hU₀ Y hY hsc c₀ hc₀ H t ht htc hH
    j hj b hbY hbW hbΩ
  simp only [le_min_iff] at hαc htc
  obtain ⟨⟨hα₁, hα₂⟩, hα₃, -, hα₄⟩ := hαc
  obtain ⟨⟨ht₁, -⟩, ht₃, ht₄, -⟩ := htc
  subst hS
  -- the form, cut off outside `Y`
  set A : Form1 N S.size := fun μ x ↦ if (μ, x) ∈ bondsIn Y then H μ x else 0 with hA_def
  have hA : ∀ μ x, A μ x ∈ G.lie := fun μ x ↦ by
    rw [hA_def]
    dsimp only
    split_ifs with h
    exacts [(hH _ h).1, (G.lieSubmodule hG).zero_mem]
  have hAn : ∀ μ x, D'.spacingAt x * ‖A μ x‖ ≤ t := fun μ x ↦ by
    rw [hA_def]
    dsimp only
    split_ifs with h
    · have h' := (hH _ h).2
      rwa [spacingAt, hsc _ (mem_bondsIn.1 h).1] at h'
    · simpa using ht
  -- the two gauged moves
  have hEq : EqOnBondsIn Y (D.gaugedMove H c₀) (D'.gaugedMove A U₀.toConfig) := fun d hd ↦ by
    rw [gaugedMove_congr_seq H c₀ hsc d hd]
    exact gaugedMove_congr hY hc₀ (fun d hd ↦ (ite_eq_left hd).symm) hd
  have hbm : b ∈ S.bondsMeeting j hj (D'.Ω j) :=
    Scales.mem_bondsMeeting.2 (.inl (hbΩ (S.centre_mem_bondCells_left hj b)))
  have hplaq : S.PlaqLeOnBlocks hj b U₀ ((S.L : ℝ) ^ 2 * α) := by
    have := D'.plaqLeOnBlocks_extend_of_mem_regularFields hRM hα hU₀ U₀ hj hbm hbW
    rwa [extend_restrict] at this
  have hav : ((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      S.complexAverage j hj U₀.toConfig b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ hj, ← havg rfl D' hRM hG hα hα₂ hU₀ rfl U₀ hj b hbm hbW,
      extend_restrict]
  have hC : S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 =
      S.complexAverage j hj (D'.gaugedMove A U₀.toConfig) b.1 b.2 :=
    Scales.complexAverage_congr fun d hd ↦ hEq d (bondsIn_mono hbY hd)
  -- the move is a gauge field
  have hA' : ∀ μ x, (((S.spacing 0 : ℝ) : ℂ) • A) μ x ∈ G.lie := fun μ x ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
    exact (G.lieSubmodule hG).smul_mem _ (hA μ x)
  have hV := GField.toConfig_move U₀ (((S.spacing 0 : ℝ) : ℂ) • A) hA'
  have hval := hmove (S := S) (by have := S.L_eq_two_mul_blockRadius_add_one; omega) hj b hV
    (by positivity) (by rwa [le_div_iff₀' hL] at hα₄) ht ht₄ hplaq fun ν x hx _ ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
        (S.spacing_pos 0).le, ← mul_assoc, ← S.spacing_eq_pow_mul]
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone
        ((D'.toDomSeq.mem_iff x _).1 (D'.mem_toDomSeq_Ω.2 (hbΩ hx)))) (norm_nonneg _)).trans
          (hAn ν x)
  have hgr := hmem rfl hRM hW hα hα₃ hU₀ hA fun μ x ↦ (hAn μ x).trans ht₃
  have hreal : S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 ∈ G.carrier := by
    rw [hC, gaugedMove_eq_gauge, Scales.complexAverage_gauge, Config.gauge]
    refine G.carrier.mul_mem (G.carrier.mul_mem (hgr _) ?_) (G.carrier.inv_mem (hgr _))
    rw [← hV, Scales.complexAverage, ← GField.toConfig_cast]
    exact hval ▸ Subtype.prop _
  refine ⟨⟨_, hreal⟩, rfl, ?_⟩
  rw [hav, Subtype.coe_mk, hC]
  refine (hnear rfl hmT D' hRM W hW U₀ α hα hα₁ hU₀ A t ht ht₁
    (fun μ x ↦ G.lie_subset_lieC (hA μ x))
    fun μ x ↦ (D'.spacingAt_eq_vectorBlockSpacing x) ▸ hAn μ x).2 j hj b hbW hbΩ ?_
  rw [← hav]
  exact (CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))).le

end CoreLean.WilsonLoop.DomainSeq
