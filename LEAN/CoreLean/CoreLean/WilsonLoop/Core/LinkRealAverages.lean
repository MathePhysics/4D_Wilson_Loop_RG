module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.GaugedMoveSequences
public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.TopLayerScale

/-!
# The averages of a gauged move with real form, at an outer bond of a link

The data of a link of the chain are, on the outer bonds, the averages of the gauged move of the
configuration from which the link starts (`def:chain-pair`(iii)–(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  Where that configuration has values in `G` and the form
of the move has values in `𝔤`, so have the averages, and they are near those of the configuration.

The configuration has small plaquettes for its own sequence `D'`, and the gauged move is that of the
sequence `D` of the link.  Both are read where the layers of the two sequences agree.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_mem`: the gauge transformation of a gauged move
  with real form at a gauge field with small plaquettes has values in `G`.
* `CoreLean.WilsonLoop.DomainSeq.exists_complexAverage_gaugedMove_real`: the averages.
* `CoreLean.WilsonLoop.DomainSeq.exists_bondDeviation_linkData_le`: the data of a real link on the
  outer bonds in the last domains.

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
`lem:gauged-bound`): there is `ρ > 0`, depending on `G` and `L` only, such that for a set `W`
with a collar, a gauge field `U` whose plaquettes in `W ∩ Ω_i` are at most `α (a₀/a_i)²`, `α ≤ ρ`,
and a form `A` with values in `𝔤` and `a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`, the gauge
transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` has values in `G`.

It is `exists_moveGauge_chart_of_plaqDev_le` for real forms, and `exists_moveGauge_one_mem` for a
base with small plaquettes. -/
theorem exists_moveGauge_mem (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {U : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ ρ → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω i),
        (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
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
    (determiningBlockPlaquetteChart_of_plaqDev_le hRM hW hα hU)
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
Let `U₀` be a gauge field whose plaquettes in `W ∩ Ω_i` are at most `α (a₀/a_i)²`, `α ≤ c`, for a
sequence `D'` and a set `W` with its collar.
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
      α ≤ c → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D'.Ω i),
        (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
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
  obtain ⟨c₁, K, hc₁, hK, hnear⟩ := exists_gaugedMove_near_of_plaqDev_le hG L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨c₃, hc₃, hmem⟩ := exists_moveGauge_mem G L
  obtain ⟨c₄, hc₄, hmove⟩ := exists_fieldAverage_eq_Mpow_LogM_of_move G hr hL0
  have hL : (0 : ℝ) < (L : ℝ) ^ 2 := by
    have : 0 < L := by omega
    positivity
  refine ⟨min (min c₁ (c₂ / (L : ℝ) ^ 2)) (min c₃ (min c₄ (c₄ / (L : ℝ) ^ 2))), K, by positivity,
    hK, ?_⟩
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
  have hplaq := D'.plaqLeOnBlocks_of_plaqDev_le hRM hα hU₀ hj hbm hbW
  have hav : ((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      S.complexAverage j hj U₀.toConfig b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ hj]
    exact havg (by have := S.L_eq_two_mul_blockRadius_add_one; omega) (by positivity)
      ((le_div_iff₀' hL).1 hα₂) hplaq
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

/-- **The averages of a real gauged move on the top layer** (Core, `def:chain-pair`(iii)–(v),
`lem:gauged-bound`, `prop:relative-average-order`(vi)): the theorem
`exists_complexAverage_gaugedMove_real` on a union `T` of cells of `T^{(n)}` in the last domains
`Ω_n` of the two sequences.  There both have the layer `n` only, so that the bound of the form is in
the unit `a_n`, and the average is at any bond of an order `j ≤ n` whose blocks lie in `T`. -/
theorem exists_complexAverage_gaugedMove_real_of_subset_Ω {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
      {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}, 2 * S.L ≤ R' * S.L ^ e' →
      ∀ {n : ℕ} (hn : n ≤ S.k), D.Ω (n + 1) = ∅ → D'.Ω (n + 1) = ∅ →
      ∀ {W : Finset (Site S.size)}, D'.HasCollar W → ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D'.Ω i),
        (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
      ∀ {T : Finset (Site S.size)}, (S.cells n hn).IsUnion T → T ⊆ D.Ω n → T ⊆ D'.Ω n → T ⊆ W →
      ∀ {c₀ : Config N S.size}, EqOnBondsIn T c₀ U₀.toConfig →
      ∀ {H : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lie ∧ S.spacing n * ‖H b.1 b.2‖ ≤ t) →
      ∀ {j : ℕ} (hj : j ≤ S.k), j ≤ n → ∀ {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ T →
        ∃ g : G.carrier, S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 = g ∧
          ‖((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
            (((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
              Matrix (Fin N) (Fin N) ℂ)‖ ≤ K * t := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_complexAverage_gaugedMove_real hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e e' he he' R R' _ _ D D' hRM n hn hD hD' W hW U₀ α hα hαc hU₀ T hT hTD hTD' hTW c₀
    hc₀ A t ht htc hA j hj hjn b hb
  have hsc {x} (hx : x ∈ T) : D.toDomSeq.sc x = n :=
    Blocks.DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (hTD hx) (coe_eq_empty.2 hD)
  have hsc' {x} (hx : x ∈ T) : D'.toDomSeq.sc x = n :=
    Blocks.DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (hTD' hx) (coe_eq_empty.2 hD')
  exact H hS hmT hRM hW hα hαc hU₀ (isBlockUnion_of_isUnion hn hT fun x hx ↦ (hsc' hx).le)
    (fun x hx ↦ (hsc hx).trans (hsc' hx).symm) hc₀ ht htc (fun d hd ↦ by
      rw [spacingAt, hsc (mem_bondsIn.1 hd).1]
      exact hA d hd) hb (hb.trans hTW) ((hb.trans hTD').trans (D'.Ω_anti hjn))

/-- **The data of a real link on the outer bonds are near the averages of the configuration from
which it starts** (Core, `def:chain-pair`(iii)–(v), `lem:gauged-bound`,
`prop:relative-average-order`(vi)).  On a set `T` as in
`exists_complexAverage_gaugedMove_real_of_subset_Ω` a bond of an order `j < n` is an outer bond, as
`T` lies in the last domain of the sequence `D` of the link.  So where the data of the link are data
`V'` with values in `G`, these are within `K t` of the averages of `U₀`. -/
theorem exists_bondDeviation_linkData_le {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
      {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}, 2 * S.L ≤ R' * S.L ^ e' →
      ∀ {n : ℕ} (hn : n ≤ S.k), D.Ω (n + 1) = ∅ → D'.Ω (n + 1) = ∅ →
      ∀ {W : Finset (Site S.size)}, D'.HasCollar W → ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D'.Ω i),
        (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
      ∀ {T : Finset (Site S.size)}, (S.cells n hn).IsUnion T → T ⊆ D.Ω n → T ⊆ D'.Ω n → T ⊆ W →
      ∀ {c₀ : Config N S.size}, EqOnBondsIn T c₀ U₀.toConfig →
      ∀ {H : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lie ∧ S.spacing n * ‖H b.1 b.2‖ ≤ t) →
      ∀ {V : ComplexData N S} {V' : Data G S} {j : ℕ} {hj : j ≤ S.k}, j < n →
      ∀ {b : Fin 4 × Site (S.cellNum j)}, b ∈ S.bondsWithin j hj T →
        D.linkData V H c₀ j b.1 b.2 = V' j b.1 b.2 →
        bondDeviation (V' j) (Data.averages hr U₀ j) b ≤ ENNReal.ofReal (K * t) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_complexAverage_gaugedMove_real_of_subset_Ω hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e e' he he' R R' _ _ D D' hRM n hn hD hD' W hW U₀ α hα hαc hU₀ T hT hTD hTD' hTW c₀
    hc₀ A t ht htc hA V V' j hj hjn b hb hV
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hbT := S.bondCells_subset hj (hT.of_dvd (S.cells_side_dvd_cells hj hn hjn.le)) h₁ h₂
  obtain ⟨g, hg, hgn⟩ := H hS hmT hRM hn hD hD' hW hα hαc hU₀ hT hTD hTD' hTW hc₀ ht htc hA hj
    hjn.le hbT
  rw [linkData_of_notMem hj fun h ↦ (D.mem_layerBonds.1 h).2.1 (D.Ω_anti hjn (hTD h₁)), hg] at hV
  rwa [bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (by linarith) ht), ← hV]

end CoreLean.WilsonLoop.DomainSeq
