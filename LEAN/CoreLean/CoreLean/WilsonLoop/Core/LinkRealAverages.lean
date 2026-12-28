module

public import CoreLean.WilsonLoop.Core.BondDeviationNorm
public import CoreLean.WilsonLoop.Core.GaugedMoveSequences
public import CoreLean.WilsonLoop.Core.LinkAverages
public import CoreLean.WilsonLoop.Core.MoveGaugeBlock
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.TopLayerScale
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The averages of a gauged move with real form, at an outer bond of a link

The data of a link of the chain are, on the outer bonds, the averages of the gauged move of the
configuration from which the link starts (`def:chain-pair`(iii)–(v) of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  Where that configuration has values in `G` and the form
of the move has values in `𝔤`, so have the averages, and they are near those of the configuration.

A gauged move is formed on each block of its sequence from the values there.  So the configuration
needs small plaquettes on the blocks only which the average reads, and no collar about them.

## Main statements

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

/-- **The averages of a real gauged move** (Core, `def:chain-pair`(iii)–(v), the proof of
`lem:component-hypotheses`(ii); `lem:gauged-bound`, `prop:relative-average-order`(vi)):
there are `c > 0` and `K ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.
Let `Y` be a union of blocks of the sequence `D` of the gauged move, and `U₀` a gauge field whose
plaquettes in `Y ∩ Ω_i` are at most `α (a₀/a_i)²`, `α ≤ c`.  Let `c₀` be a configuration which is
`U₀` on `Y`, and `H` a form with values in `𝔤` and `a(x)‖H‖ ≤ t ≤ c` on `Y`.  Then at a bond of
`T^{(j)}` whose blocks lie in `Y ∩ Ω_j`, the average of the gauged move `𝒢(H; c₀)` has a value in
`G`, within `K t` of the average of `U₀`.

`exists_bondDeviation_averages_gaugedMove_le` assumes that the gauged move is a regular gauge field;
here this is not known, and nothing is known outside `Y`. -/
theorem exists_complexAverage_gaugedMove_real {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
      {Y : Finset (Site S.size)}, D.IsBlockUnion Y → ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ c → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (Y ∩ D.Ω i),
        (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
      ∀ {c₀ : Config N S.size}, EqOnBondsIn Y c₀ U₀.toConfig →
      ∀ {H : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn Y, H b.1 b.2 ∈ G.lie ∧ D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ t) →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ Y →
        S.bondCells hj b ⊆ D.Ω j →
        ∃ g : G.carrier, S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 = g ∧
          ‖((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
            (((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
              Matrix (Fin N) (Fin N) ℂ)‖ ≤ K * t := by
  classical
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c₁, C₁, hc₁, hC₁, hgauge⟩ := exists_norm_moveGauge_sub_one_le G L
  obtain ⟨c₂, hc₂, havg⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨c₃, hc₃, hmem⟩ := exists_moveGauge_mem_of_mem_sites G L
  obtain ⟨c₄, hc₄, hmove⟩ := exists_fieldAverage_eq_Mpow_LogM_of_move G hr hL0
  obtain ⟨c₅, hc₅, K, hK, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL0
  set C := C₁ + 2 * K + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (min (min c₁ c₂) (min c₃ c₄)) (min c₅ (1 / (4 * C))), 6 * C, by positivity,
    by linarith, ?_⟩
  intro S hS hmT e he R _ D Y hY U₀ α hα hαc hU₀ c₀ hc₀ H t ht htc hH j hj b hbY hbΩ
  simp only [le_min_iff] at hαc htc
  obtain ⟨⟨⟨hα₁, hα₂⟩, hα₃, hα₄⟩, hα₅, -⟩ := hαc
  obtain ⟨⟨⟨ht₁, -⟩, ht₃, ht₄⟩, ht₅, ht₆⟩ := htc
  rw [le_div_iff₀ (by positivity)] at ht₆
  subst hS
  have hh : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  -- the form, cut off outside `Y`
  set A : Form1 N S.size := fun μ x ↦ if (μ, x) ∈ bondsIn Y then H μ x else 0 with hA_def
  have hA : ∀ μ x, A μ x ∈ G.lie := fun μ x ↦ by
    rw [hA_def]
    dsimp only
    split_ifs with h
    exacts [(hH _ h).1, (G.lieSubmodule hG).zero_mem]
  have hAn : ∀ μ x, D.spacingAt x * ‖A μ x‖ ≤ t := fun μ x ↦ by
    rw [hA_def]
    dsimp only
    split_ifs with h
    · exact (hH _ h).2
    · simpa using ht
  -- the bound in the units of a layer `i`, at the sites of `Ω_i`
  have hAi {i : ℕ} {x : Site S.size} (hx : x ∈ D.Ω i) (μ : Fin 4) : S.spacing i * ‖A μ x‖ ≤ t :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone ((D.toDomSeq.mem_iff x _).1
      (D.mem_toDomSeq_Ω.2 hx))) (norm_nonneg _)).trans (hAn μ x)
  have hEq : EqOnBondsIn Y (D.gaugedMove H c₀) (D.gaugedMove A U₀.toConfig) := fun d hd ↦
    gaugedMove_congr hY hc₀ (fun d hd ↦ (ite_eq_left hd).symm) hd
  have hplaq : S.PlaqLeOnBlocks hj b U₀ α :=
    (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hα).2 fun q hq ↦
      hU₀ j hj q (plaquettesIn_mono (subset_inter hbY hbΩ) hq)
  have hav : ((Data.averages hr U₀ j b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
      S.complexAverage j hj U₀.toConfig b.1 b.2 := by
    rw [Data.averages_apply_of_le _ _ hj]
    exact havg hh hα hα₂ hplaq
  -- the move is a gauge field
  have hA' : ∀ μ x, (((S.spacing 0 : ℝ) : ℂ) • A) μ x ∈ G.lie := fun μ x ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, Complex.coe_smul]
    exact (G.lieSubmodule hG).smul_mem _ (hA μ x)
  have hV := GField.toConfig_move U₀ (((S.spacing 0 : ℝ) : ℂ) • A) hA'
  have hXn : S.NormLeOnBlocks hj b (((S.spacing 0 : ℝ) : ℂ) • A) t := fun ν x hx _ ↦ by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg
      (S.spacing_pos 0).le, ← mul_assoc, ← S.spacing_eq_pow_mul]
    exact hAi (hbΩ hx) ν
  have hval := hmove hh hj b hV hα hα₄ ht ht₄ hplaq hXn
  -- its gauge transformation on the blocks of `Y`
  have hg {x} (hx : x ∈ Y) : D.moveGauge A U₀.toConfig x ∈ G.carrier ∧
      ‖((D.moveGauge A U₀.toConfig x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t := by
    have hi := D.toDomSeq.sc_le x
    have hxi := CubeGrid.mem_sites.2 (Eq.refl ((S.cells _ hi).cubeOf x))
    have hcΩ := D.isUnion_cells hi x (D.toDomSeq.mem_sc x)
    have hP : ∀ q ∈ plaquettesIn ((S.cells _ hi).sites ((S.cells _ hi).cubeOf x)), _ := fun q hq ↦
      hU₀ _ hi q (plaquettesIn_mono (subset_inter (hY x hx) hcΩ) hq)
    have hAb (d) (hd : d ∈ bondsIn ((S.cells _ hi).sites ((S.cells _ hi).cubeOf x))) :=
      hAi (hcΩ (mem_bondsIn.1 hd).1) d.1
    exact ⟨hmem rfl D U₀ A α hα hα₃ _ hi _ x hxi rfl hP fun d hd ↦
        ⟨hA _ _, (hAb d hd).trans ht₃⟩,
      (hgauge rfl D U₀ A α t hα hα₁ ht ht₁ _ hi _ x hxi rfl hP fun d hd ↦
        ⟨G.lie_subset_lieC (hA _ _), hAb d hd⟩).trans (by gcongr; linarith)⟩
  have hg₁ := hg (hbY (S.centre_mem_bondCells_left hj b))
  have hg₂ := hg (hbY (S.centre_mem_bondCells_right hj b))
  have hC' : S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 =
      S.complexAverage j hj (D.gaugedMove A U₀.toConfig) b.1 b.2 :=
    Scales.complexAverage_congr fun d hd ↦ hEq d (bondsIn_mono hbY hd)
  have hreal : S.complexAverage j hj (D.gaugedMove H c₀) b.1 b.2 ∈ G.carrier := by
    rw [hC', gaugedMove_eq_gauge, Scales.complexAverage_gauge]
    refine Config.gauge_apply_mem hg₁.1 ?_ hg₂.1
    rw [← hV, Scales.complexAverage, ← GField.toConfig_cast]
    exact hval ▸ Subtype.prop _
  refine ⟨⟨_, hreal⟩, rfl, ?_⟩
  rw [hav, Subtype.coe_mk, hC', gaugedMove_eq_gauge]
  have hE := hexp hh hmT (hn := hj) hα hα₅ ht₅ hplaq
    (fun d _ ↦ G.lie_subset_lieC (hA' _ _)) hXn
  refine (hE.norm_complexAverage_gauge_sub_le (δ := C * t) ?_ hg₁.2 hg₂.2 ?_
    (by linarith)).trans_eq (mul_assoc _ _ _).symm
  · rw [← hav]
    exact (CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _))).le
  · nlinarith

/-- **The averages of a real gauged move on the top layer** (Core, `def:chain-pair`(iii)–(v),
`lem:gauged-bound`, `prop:relative-average-order`(vi)): the theorem
`exists_complexAverage_gaugedMove_real` on a union `T` of cells of `T^{(n)}` in the last domain
`Ω_n` of the sequence.  There it has the layer `n` only, so that the bounds of the plaquettes and of
the form are in the unit `a_n`, and the average is at any bond of an order `j ≤ n` whose blocks lie
in `T`. -/
theorem exists_complexAverage_gaugedMove_real_of_subset_Ω {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
      {n : ℕ} (hn : n ≤ S.k), D.Ω (n + 1) = ∅ →
      ∀ {T : Finset (Site S.size)}, (S.cells n hn).IsUnion T → T ⊆ D.Ω n →
      ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      (∀ q ∈ plaquettesIn T, (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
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
  intro S hS hmT e he R _ D n hn hD T hT hTD U₀ α hα hαc hU₀ c₀ hc₀ A t ht htc hA j hj hjn b hb
  have hsc {x} (hx : x ∈ T) : D.toDomSeq.sc x = n :=
    Blocks.DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (hTD hx) (coe_eq_empty.2 hD)
  refine H hS hmT (isBlockUnion_of_isUnion hn hT fun x hx ↦ (hsc hx).le) hα hαc
    (fun i _ q hq ↦ ?_) hc₀ ht htc (fun d hd ↦ by
      rw [spacingAt, hsc (mem_bondsIn.1 hd).1]
      exact hA d hd) hb ((hb.trans hTD).trans (D.Ω_anti hjn))
  rcases le_or_gt i n with hin | hin
  · refine (hU₀ q (plaquettesIn_mono inter_subset_left hq)).trans ?_
    have h₀ := S.spacing_pos 0
    have h₁ := S.spacing_pos i
    have h₂ := S.spacing_pos n
    have h₃ := S.spacing_monotone hin
    gcongr
  · have h := (mem_inter.1 ((mem_plaquettesIn.1 hq).2 (mem_insert_self q.1 _))).2
    exact absurd (D.Ω_anti (Nat.succ_le_of_lt hin) h) (hD ▸ notMem_empty _)

/-- **The data of a real link on the outer bonds are near the averages of the configuration from
which it starts** (Core, `def:chain-pair`(iii)–(v), `lem:gauged-bound`,
`prop:relative-average-order`(vi)).  On a set `T` as in
`exists_complexAverage_gaugedMove_real_of_subset_Ω` a bond of an order `j < n` is an outer bond, as
`T` lies in the last domain of the sequence `D` of the link.  So where the data of the link are data
`V'` with values in `G`, these are within `K t` of the averages of `U₀`. -/
theorem exists_bondDeviation_linkData_le {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
      {n : ℕ} (hn : n ≤ S.k), D.Ω (n + 1) = ∅ →
      ∀ {T : Finset (Site S.size)}, (S.cells n hn).IsUnion T → T ⊆ D.Ω n →
      ∀ {U₀ : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      (∀ q ∈ plaquettesIn T, (plaqDev U₀ q : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2) →
      ∀ {c₀ : Config N S.size}, EqOnBondsIn T c₀ U₀.toConfig →
      ∀ {H : Form1 N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      (∀ b ∈ bondsIn T, H b.1 b.2 ∈ G.lie ∧ S.spacing n * ‖H b.1 b.2‖ ≤ t) →
      ∀ {V : ComplexData N S} {V' : Data G S} {j : ℕ} {hj : j ≤ S.k}, j < n →
      ∀ {b : Fin 4 × Site (S.cellNum j)}, b ∈ S.bondsWithin j hj T →
        D.linkData V H c₀ j b.1 b.2 = V' j b.1 b.2 →
        bondDeviation (V' j) (Data.averages hr U₀ j) b ≤ ENNReal.ofReal (K * t) := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_complexAverage_gaugedMove_real_of_subset_Ω hr hG L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hS hmT e he R _ D n hn hD T hT hTD U₀ α hα hαc hU₀ c₀ hc₀ A t ht htc hA V V' j hj hjn b hb
    hV
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  have hbT := S.bondCells_subset hj (hT.of_dvd (S.cells_side_dvd_cells hj hn hjn.le)) h₁ h₂
  obtain ⟨g, hg, hgn⟩ := H hS hmT hn hD hT hTD hα hαc hU₀ hc₀ ht htc hA hj hjn.le hbT
  rw [linkData_of_notMem hj fun h ↦ (D.mem_layerBonds.1 h).2.1 (D.Ω_anti hjn (hTD h₁)), hg] at hV
  rwa [bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (by linarith) ht), ← hV]

end CoreLean.WilsonLoop.DomainSeq
