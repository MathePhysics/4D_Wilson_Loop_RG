module

public import CoreLean.WilsonLoop.Core.ChainReadFamily

/-!
# One family for all the terms of the old action

Core, `prop:chain-membership`(iii), `prop:membership-chain`: the third configuration is one pair on `Y₁`, in one gauge (`eq:third-pair`), and every term of the old action with its set in `Y₁` reads its restriction. The explicit conditions for the
scale `n` of the label with the factors `c⁺_{n,i}` contain those for the scales `j < n` with the factors `θc_{j,i}`, also with the room of a rotation near the anchors of the relic regions (`layer_sum_le`).

## Main statements

* `StepRadii.IsValid.factor_le_room`: the factors of the scale `n` leave the room of a rotation at the scales `j < n`.
* `StepFrame.readsOldTerms_of_family`: **the terms of the old action read a configuration which belongs to a holomorphic family over one critical gauge field**.
-/

@[expose] public section

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField WalkFamilies Cubes CubeGrid CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The factors of the scale `n` leave the room of a rotation at the scales `j < n`**: `c⁺_{n,i} ≤ θc_{j,i} - ⅛θβ2^{-(n-i)}`, and the right-hand side is at least `1/16`. -/
theorem StepRadii.IsValid.factor_le_room {S : SeqDom} {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {n j i : ℕ} (hj : j < n) (hi : i ≤ j) :
    ρ.factor .large n i ≤ ρ.θ * layerFactor ρ.β j i - ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i) ∧ 1 / 16 ≤ ρ.θ * layerFactor ρ.β j i - ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨h1, h1'⟩ := layer_sum_le hρ.half_le hρ.lt_one.le hρ.β_nonneg hρ.β_le hi (show j ≤ m by omega)
  have h2 : 0 ≤ ρ.θ * ρ.β * 2⁻¹ ^ (m - i) := by
    have := mul_nonneg (show 0 ≤ ρ.θ by linarith only [hρ.half_le]) hρ.β_nonneg; positivity
  have h3 : (2⁻¹ : ℝ) ^ (m + 1 - i) = 2⁻¹ ^ (m - i) / 2 := by
    rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
  rw [h3]
  refine ⟨?_, by linarith only [h1', h2]⟩
  change layerFactorPlus ρ.θ ρ.β (m + 1) i ≤ _
  linarith only [h1, h2]

/-- The comparison of the layers for these factors. -/
theorem layerLe_factor_room {S : SeqDom} (hL : 28 ≤ S.L) {ρ : StepRadii} (hρ : ρ.IsValid N S.L) {n j : ℕ} (hj : j < n) {Ω : ℕ → Set (Tor (ellT S.L S.mT))} (hanti : ∀ i, Ω (i + 1) ⊆ Ω i) (X : Set (Tor (ellT S.L S.mT))) {r : ℕ → ℝ}
    (hr : ∀ i, 0 ≤ r i) (hgr : RadiusGrowth r) :
    LayerLe Ω Ω n j X (fun i => ρ.factor .large n i * r i) fun i => (ρ.θ * layerFactor ρ.β j i - ρ.θ * ρ.β / 8 * 2⁻¹ ^ (n - i)) * r i := fun x _ l m hl hm => by
  have hlm : l ≤ m := inLayer_le hj.le (fun i _ => hanti i) (fun _ _ => subset_rfl) hl hm
  refine ⟨hlm, fun k hk T hT0 hT => ?_⟩
  rcases hlm.eq_or_lt with rfl | hlt
  · exact hT.trans (mul_le_mul_of_nonneg_right (hρ.factor_le_room hj hl.le).1 (hr l))
  · exact (quantity_lower hL hlt hr hgr hk hT0 (hT.trans (mul_le_of_le_one_left (hr m) (hρ.factor_mem .large hm.le).2))).trans (mul_le_mul_of_nonneg_right (hρ.factor_le_room hj hl.le).2 (hr l))

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **A gauge field is regular near the sets of the old terms which are read on `Y₁`** (Core, `def:evaluation-pairs`, the condition (E2)): on the part in `W⁺` of the neighbourhood `24Ma_j` of the support of every boundary term and relic term whose support meets `W` in `Y₁`, `j` its scale, and on the part in `W⁺` of the
neighbourhood `24Ma_n` of `Y₁`. The support of a boundary term need not lie in `W`, so that the second condition does not contain the first. -/
structure StepFrame.IsRegularNear (Φ : StepFrame C G) (t : CoreTerm C G n) (hn : n ≤ Φ.D₀.toSeqDom.k) (Y₁ : Finset (Site C.size)) (U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)) : Prop where
  boundary : ∀ i ∈ TermAction.bdSet t.label Φ.D₀ hn, (t.familyData Φ.D₀ hn i).B.support (t.familyData Φ.D₀ hn i).X ∩ t.label.support ⊆ Y₁ →
    IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr (t.familyData Φ.D₀ hn i).j (fun l ↦ C.toScales.toTorus (t.label.Ω l))
      (extSet Φ.D₀.toSeqDom (C.toScales.toTorus ((t.familyData Φ.D₀ hn i).B.support (t.familyData Φ.D₀ hn i).X)) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k (t.familyData Φ.D₀ hn i).j)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U
  sites : IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr n (fun l ↦ C.toScales.toTorus (t.label.Ω l))
    (extSet Φ.D₀.toSeqDom (C.toScales.toTorus Y₁) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k n)) ∩
      latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U

/-- A gauge field which is regular on every subset of `W⁺` on which `U` is regular, is regular near the sets of the old terms if `U` is. -/
theorem StepFrame.IsRegularNear.transfer {Φ : StepFrame C G} {t : CoreTerm C G n} {hn : n ≤ Φ.D₀.toSeqDom.k} {Y₁ : Finset (Site C.size)} {U U' : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} (h : Φ.IsRegularNear t hn Y₁ U)
    (hU : ∀ j ≤ n, ∀ Z ⊆ latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size))),
      IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j (fun l ↦ C.toScales.toTorus (t.label.Ω l)) Z U → IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j (fun l ↦ C.toScales.toTorus (t.label.Ω l)) Z U') : Φ.IsRegularNear t hn Y₁ U' where
  boundary i hi hs := hU (t.familyData Φ.D₀ hn i).j (Nat.lt_succ_iff.1 (t.action.bdIdx t.label Φ.D₀ hn i).1.2) _ inter_subset_right (h.boundary i hi hs)
  sites := hU n le_rfl _ inter_subset_right h.sites

/-- **The terms of the old action read a configuration which belongs to a holomorphic family over one critical gauge field** (Core, `prop:chain-membership`(iii)). The family is given on the bonds of `Y₁ ∩ W`, with the explicit conditions, the
condition on a base, and the Hölder bound of the form for the scale `n` of the label; the gauge field is regular in the layers and near the sets of the terms. The configuration `R` is the member `i` of the family on the bonds of `Y₁ ∩ W`.
The pairs of the terms without relic regions have the gauge field of the family. -/
theorem StepFrame.readsOldTerms_of_family {Φ : StepFrame C G} (hΦ : Φ.HasClass) (hn : StepPairNums Φ) (hL : 28 ≤ C.L) {t : CoreTerm C G n} (hk : n ≤ Φ.D₀.toSeqDom.k) {Y₁ : Finset (Site C.size)} {Ω : ℕ → Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))}
    (hΩ : ∀ l, Ω l = C.toScales.toTorus (t.label.Ω l)) {Y : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT))} (hY : Y = C.toScales.toTorus (Y₁ ∩ t.label.support)) {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hU : selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y U ∈ criticalRoots Φ.c.hG Φ.D₀.toSeqDom Φ.αr Φ.bases)
    (hUl : IsLayerRegular Φ.c.hG Φ.D₀.toSeqDom Φ.ρ.Kreg (fun i => Φ.ρ.factor .large n i * Φ.ρ.reg i) (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y U).P)
    (hreg : Φ.IsRegularNear t hk Y₁ U)
    {W : ℂ → Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)} {F : ℂ → BaseForms N Φ.D₀.toSeqDom}
    (hW : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z => (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hF : ∀ y ∈ Icc (-1 : ℝ) 1, FormsAnalyticAt (S := Φ.D₀.toSeqDom) Y F (y * Complex.I))
    (hreal : ∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W r μ x ∈ G.carrier) ∧ FormsReal (S := Φ.D₀.toSeqDom) G Y (F r))
    (hE : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω n Y (Φ.ρ.factor .large n) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ (W (y * Complex.I))
      (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, HasHolderBound Φ.D₀.toSeqDom ((1 + Φ.Q₀.βd) / 2) Ω n Y (fun i => Φ.ρ.factor .large n i * Φ.ρ.ρ₁ i) U (F (y * Complex.I)).A)
    (h𝔅 : ∀ y ∈ Icc (-1 : ℝ) 1, Φ.bases.holds n Ω Y U (W (y * Complex.I)))
    {R : Config N C.size} (hR : ∀ b ∈ bondsIn (Y₁ ∩ t.label.support), W Complex.I b.1 (b.2.cast Φ.D₀.size_eq_N0) = R b.1 b.2) :
    Φ.ReadsOldTerms t hk Y₁ R ∧ ∀ {j : ℕ}, j ≤ n → ∀ {X : Finset (Site C.size)}, X ⊆ Y₁ → ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize n j) ∅ j X R P ∧ P.U = U := by
  have hv : Φ.ρ.IsValid N Φ.D₀.toSeqDom.L := hΦ.valid
  replace hL : 28 ≤ Φ.D₀.toSeqDom.L := hL
  have hβ : 0 ≤ Φ.Q₀.βd := Φ.Q₀.βd_pos.le
  have h0 : Ω 0 = univ := (hΩ 0).trans t.label.toDomainSeq.toSeqDom.Ω_zero
  have ha : ∀ i, Ω (i + 1) ⊆ Ω i := fun i => ((hΩ (i + 1)).trans_subset (t.label.toDomainSeq.toSeqDom.Ω_succ i)).trans_eq (hΩ i).symm
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  -- the pair of one term
  have key : ∀ {j : ℕ}, j ≤ n → ∀ {X : Finset (Site C.size)} (𝒬 : Finset (ℕ × Finset (Site C.size))), X ∩ t.label.support ⊆ Y₁ →
      IsRegularIn Φ.c.hG Φ.D₀.toSeqDom Φ.τr j (fun l ↦ C.toScales.toTorus (t.label.Ω l)) (extSet Φ.D₀.toSeqDom (C.toScales.toTorus X) (24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j)) ∩
        latSupport Φ.D₀.toSeqDom (Site.cast Φ.D₀.size_eq_N0 '' (t.label.supportPlus : Set (Site C.size)))) U →
      ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize n j) (readRegions n j 𝒬) j X R P ∧ P.U = U := fun {j} hj {X} 𝒬 hX hXr => by
    have hs : readSize n j = lowerSize n j .large := rfl
    obtain ⟨Z, hZ⟩ : ∃ Z : Set (Tor (ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT)), Z = C.toScales.toTorus (X ∩ t.label.support) := ⟨_, rfl⟩
    have hXY : Z ⊆ Y := by
      rw [hZ, hY]
      exact C.toScales.toTorus_mono fun x hx => Finset.mem_inter.2 ⟨hX hx, (Finset.mem_inter.1 hx).2⟩
    have hf : fineSet Φ.D₀.toSeqDom Z ⊆ fineSet Φ.D₀.toSeqDom Y := preimage_mono hXY
    have hb : IsBelow (selfRoot Φ.c.hG Φ.D₀.toSeqDom n Ω Y U).P j Ω Z :=
      ⟨hj, h0, fun i _ => ha i, fun _ _ => subset_rfl, hXY⟩
    have hE' : ∀ y ∈ Icc (-1 : ℝ) 1, ExplicitConditions Φ.D₀.toSeqDom G Φ.Q₀.βd Ω j Z (Φ.ρ.factor (readSize n j) j) Φ.ρ.ρ₀ Φ.ρ.ρ₁ Φ.ρ.CJ (W (y * Complex.I))
        (current (aC Φ.D₀.toSeqDom) Φ.c.hG (W (y * Complex.I))) U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p := fun y hy =>
      hs ▸ (hE y hy).restrict_scale hL hβ hv hj h0 (fun i _ => ha i) (fun _ _ => subset_rfl) hXY
    have hbd : ∀ {μ x}, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet Φ.D₀.toSeqDom Z) μ → x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet Φ.D₀.toSeqDom Y) μ :=
      fun h => ⟨hf h.1, hf h.2⟩
    have hrest : ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize n j) (readRegions n j 𝒬) j X ((W Complex.I).cast Φ.D₀.size_eq_N0.symm) P ∧ P.U = U := by
      refine Φ.isReadPair_of_family hΦ hn hj (hj.trans hk) hΩ hZ (restrict_mem_stepRoots Φ.bases (criticalRoots_subset_stepRoots Φ.bases hU) hb).1
        (hUl.below hj (fun _ _ => subset_rfl) hXY rfl fun i hi => mul_le_mul_of_nonneg_right (hv.factor_le_lower .large hj hi) (hv.reg_nonneg i))
        (hXr.mono le_rfl (fun l _ => (hΩ l).subset) subset_rfl) hW
        (fun y hy => ⟨fun μ x hx => (hF y hy).A μ x (hbd hx), fun μ ν x hμ hx => (hF y hy).K μ ν x hμ (RetainedSmallField.plaqIn_mono _ hf hx), fun x hx => (hF y hy).ψ x (hf hx),
          fun μ x hx => (hF y hy).p μ x (WalkFamilies.isInteriorBond_mono hf hx), fun μ x hx => (hF y hy).base μ x (hbd hx)⟩)
        (hreal.mono fun r h => ⟨h.1, fun μ x hx => h.2.A μ x (hbd hx), fun μ ν x hμ hx => h.2.K μ ν x hμ (RetainedSmallField.plaqIn_mono _ hf hx), fun x hx => h.2.ψ x (hf hx),
          fun μ x hx => h.2.p μ x (WalkFamilies.isInteriorBond_mono hf hx), fun μ x hx => h.2.base μ x (hbd hx)⟩) hE'
        (fun y hy => (((hE y hy).isBaseForm (hH y hy)).restrict (by linarith only [hβ]) h0 hXY
          (layerLe_factor hL hv .large hj h0 (fun i _ => ha i) (fun _ _ => subset_rfl) _ hv.ρ₁_nonneg hv.growth₁)).form_holder)
        (fun y hy => Φ.bases.mono (h𝔅 y hy) hj (fun _ _ => subset_rfl) hXY) ?_ fun μ x => ?_
      · have hE₁ := hE' 1 h1
        rw [Complex.ofReal_one, one_mul] at hE₁
        by_cases hjn : j < n
        · have hE₂ := (hE 1 h1).restrict (d := fun i => Φ.ρ.θ * layerFactor Φ.ρ.β j i - Φ.ρ.θ * Φ.ρ.β / 8 * 2⁻¹ ^ (n - i)) hβ h0 hXY (layerLe_factor_room hL hv hjn ha _ hv.ρ₀_nonneg hv.growth₀)
            (layerLe_factor_room hL hv hjn ha _ hv.ρ₁_nonneg hv.growth₁)
            (layerLe_factor_room hL hv hjn ha _ (r := fun i => Φ.ρ.ρ₀ i / Φ.ρ.CJ) (fun i => div_nonneg (hv.ρ₀_nonneg i) (zero_le_one.trans hv.one_le_CJ)) fun i g hig =>
              (div_le_div_of_nonneg_right (hv.growth₀ i g hig) (zero_le_one.trans hv.one_le_CJ)).trans_eq (mul_div_assoc _ _ _))
          rw [Complex.ofReal_one, one_mul] at hE₂
          exact hE₂.hasRoom hβ h0 (fun i _ => ha i) (.inl rfl)
        · refine hE₁.hasRoom hβ h0 (fun i _ => ha i) (.inr ?_)
          rintro z - ⟨q, hq, -⟩
          rw [readRegions, ite_eq_right hjn] at hq
          exact Finset.notMem_empty q hq
      · have h₂ := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm (W Complex.I) μ (x.cast Φ.D₀.size_eq_N0)
        rw [Site.cast_symm_cast] at h₂
        exact h₂.symm
    obtain ⟨Q, ⟨hQj, hQΩ, hQX, hQJ, hQr, hQm, hQU, hQc⟩, hQe⟩ := hrest
    have hRW : EqOnBondsIn (X ∩ t.label.support) R ((W Complex.I).cast Φ.D₀.size_eq_N0.symm) := fun b hb => by
      have h₂ := Config.cast_apply_cast Φ.D₀.size_eq_N0.symm (W Complex.I) b.1 (b.2.cast Φ.D₀.size_eq_N0)
      rw [Site.cast_symm_cast] at h₂
      exact (hR b (bondsIn_mono (fun x hx => Finset.mem_inter.2 ⟨hX hx, (Finset.mem_inter.1 hx).2⟩) hb)).symm.trans h₂.symm
    exact ⟨Q, ⟨hQj, hQΩ, hQX, hQJ, hQr, hQm, fun b hb => (hRW b hb).trans (hQU b hb), fun b hb => (current_congr_of_eqOnBondsIn (C.spacing 0 : ℂ) Φ.c.hG hRW hb).trans (hQc b hb)⟩, hQe⟩
  -- the terms without relic regions
  have key' : ∀ {j : ℕ}, j ≤ n → ∀ {X : Finset (Site C.size)}, X ⊆ Y₁ → ∃ P : PairData Φ.D₀.toSeqDom N, Φ.ReadsPairData t.label (readSize n j) ∅ j X R P ∧ P.U = U := fun {j} hj {X} hX => by
    have hsp : sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j ≤ sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k n := Φ.D₀.toSeqDom.sp_mono hj
    have hd : 24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j) ≤ 24 * ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp (by positivity)) (by norm_num)
    have h := key hj ∅ (Finset.inter_subset_left.trans hX) (hreg.sites.mono hj (fun _ _ => subset_rfl) (inter_subset_inter_left _ fun p ⟨x, hx, hpx⟩ => ⟨x, C.toScales.toTorus_mono hX hx, hpx.trans hd⟩))
    rwa [readRegions, ite_self] at h
  exact ⟨⟨fun i hi hs => (key (Nat.lt_succ_iff.1 (t.action.bdIdx t.label Φ.D₀ hk i).1.2) _ hs (hreg.boundary i hi hs)).imp fun _ h => h.1, fun i _ hs => (key' (Nat.lt_succ_iff.1 i.1.2) hs).imp fun _ h => h.1,
    fun j hj _ X _ _ hs => (key' hj hs).imp fun _ h => h.1⟩, key'⟩

end CoreLean.WilsonLoop

end
