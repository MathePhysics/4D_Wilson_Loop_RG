module

public import CoreLean.WilsonLoop.Core.BaseCurrentFamily
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.OuterOperationThresholds
public import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# The argument of an operation over its base

Core, `def:evaluation-pairs`, `lem:base-current`, `prop:chain-membership`(iii): the pair which is the argument of an operation is a move of the base of its root. With the current of the base in the place of its second entry it satisfies the explicit conditions, with a holomorphic family of
forms, on the domain of the second link.

* `forSmall_outerArgument`: the explicit conditions, the modulus and the supremum of the form of the base.
-/

@[expose] public section

open Finset Metric Function Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete RetainedVariational LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The argument on the lattice of the labels** (Core, `def:evaluation-pairs`, `lem:base-current`, `prop:chain-membership`(iii)). The pair satisfies the explicit conditions with the current of its base in the place of the second entry, with a holomorphic family of forms. -/
theorem forSmall_outerArgument (B : OperationBase G) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ (L : S.SecondLink) (TT : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), TT = C.toScales.toTorus S.pairSites₂ →
    ∃ P₀ : ℂ → BaseForms N S.Φ.D₀.toSeqDom, (∀ z, (P₀ z).A = (S.Fz z).A) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I; ExplicitConditions S.Φ.D₀.toSeqDom G K.ν.βd S.p.Ω S.n TT (fun i ↦ S.outerRadii.θ * layerFactor S.outerRadii.β S.n i) S.outerRadii.ρ₀ S.outerRadii.ρ₁ S.outerRadii.CJ ((L.argument z).cast S.Φ.D₀.size_eq_N0)
        (Form1.cast S.Φ.D₀.size_eq_N0 (current (C.spacing 0 : ℂ) B.hG (L.flow z).config)) (S.realField.cast S.Φ.D₀.size_eq_N0) (P₀ z).A (P₀ z).K (P₀ z).ψ (P₀ z).p) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound S.Φ.D₀.toSeqDom ((1 + K.ν.βd) / 2) S.p.Ω S.n TT (fun i ↦ S.outerRadii.θ * layerFactor S.outerRadii.β S.n i * S.outerRadii.ρ₁ i) (S.realField.cast S.Φ.D₀.size_eq_N0) (Form1.cast S.Φ.D₀.size_eq_N0 (L.flow (y * Complex.I)).form)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := S.Φ.D₀.toSeqDom) TT P₀ (y * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, FormsReal (S := S.Φ.D₀.toSeqDom) G TT (P₀ x)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.setting₂.Y, ∀ μ, S.setting₂.D'.spacingAt x * ‖(L.flow (y * Complex.I)).form μ x‖ ≤ (outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁)) := by
  refine (forSmall_sizes B (δ := fun _ ↦ 1) fun _ ↦ one_pos).mono ?_
  intro K T f c ϖ a C n S ⟨hβ₀, _, hr⟩ L TT hTT
  have hvΦ : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hv : S.radii.IsValid N S.Φ.D₀.toSeqDom.L := hvΦ.narrow hβ₀ (by norm_num) (by norm_num)
  have hnN : S.n ≤ C.k := S.ℓ.ord_le
  have hN : 4 * S.Φ.D₀.toSeqDom.L ^ S.n < SequenceAverages.N0 S.Φ.D₀.toSeqDom := S.Φ.D₀.size_eq_N0 ▸ C.four_mul_pow_lt_size hnN
  have hβd : 0 ≤ K.ν.βd := (K.hν.2.2.2.2 ▸ B.hβd).1.le
  have hη : 0 < S.radii.loss S.n := hv.loss_pos hβ₀ S.n
  have hg : S.A.IsPieceGeometry := (S.hv.chain 0 ⟨by norm_num, by norm_num⟩).geometry
  -- the sets
  have hXp : C.toScales.toTorus S.pairSites₂ ⊆ S.p.X := S.toTorus_pairSites₂_subset hg
  have hX₂ : S.pairSites₂ ⊆ S.setting₂.X := Finset.inter_subset_left
  have hTp : TT ⊆ S.p.X := by
    rw [hTT]
    exact hXp
  have hfT : RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT = Site.cast S.Φ.D₀.size_eq_N0 '' (S.pairSites₂ : Set (Site C.size)) := by
    rw [hTT]
    exact S.Φ.D₀.ef_preimage_toTorus S.pairSites₂
  have hbp {μ : Fin 4} {x : Site C.size} (h : (μ, x) ∈ bondsIn S.pairSites₂) : x.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) μ := by
    have h' := (cast_mem_bondsOf_fineSet_iff (S.Φ.D₀.ef_preimage_toTorus S.pairSites₂)).2 h
    exact ⟨hXp h'.1, hXp h'.2⟩
  have hp₀ : S.p.Ω 0 = Set.univ := by
    rw [S.hpΩ, DomainSeq.Ω_zero]
    exact C.toScales.toTorus_univ
  have hanti : ∀ i < S.n, S.p.Ω (i + 1) ⊆ S.p.Ω i := fun i _ ↦ by
    rw [S.hpΩ, S.hpΩ]
    exact C.toScales.toTorus_mono ((S.A.h𝒳.chainNewSeq S.A.hL).Ω_anti (Nat.le_succ i))
  -- the gauge field
  obtain ⟨V, hV⟩ : ∃ V : Config N C.size, V = S.centre.base.toConfig := ⟨_, rfl⟩
  have hVr (μ : Fin 4) (x : Site C.size) : V μ x ∈ G.carrier := by rw [hV]; exact (S.centre.base μ x).2
  have hpU : S.p.U = V.cast S.Φ.D₀.size_eq_N0 := by rw [hV]; exact S.hpU
  have hVX : EqOnBondsIn S.setting₂.X S.realField V := by
    rw [hV]
    exact SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1
  have hRr (μ : Fin 4) (x : Site C.size) : S.realField μ x ∈ G.carrier := (S.base₂.extend 1 μ x).2
  obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = S.realField := ⟨_, rfl⟩
  rw [← hW] at hVX hRr ⊢
  have hWr (μ : Fin 4) (x : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) : W.cast S.Φ.D₀.size_eq_N0 μ x ∈ G.carrier := by
    rw [Config.cast_apply_eq]
    exact hRr μ _
  have hUW : EqOnBondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) (V.cast S.Φ.D₀.size_eq_N0) (W.cast S.Φ.D₀.size_eq_N0) :=
    ZoneSetup.zoneReadCastBonds S.Φ.D₀ hTT (fun b hb ↦ (hVX b (bondsIn_mono hX₂ hb)).symm)
  -- the factors of the pair
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℝ, d = S.Φ.ρ.factor .strict S.n := ⟨_, rfl⟩
  have hd₀ (i : ℕ) (hi : i ≤ S.n) : 0 < d i := by
    rw [hd]
    exact (by norm_num : (0 : ℝ) < 1 / 16).trans_le (hvΦ.factor_mem (S := S.Φ.D₀.toSeqDom) .strict hi).1
  have hCJ : 0 < S.Φ.ρ.CJ := one_pos.trans_le hvΦ.one_le_CJ
  have hstrict (i : ℕ) (r : ℝ) : S.outerRadii.θ * layerFactor S.outerRadii.β S.n i * (S.radii.narrowScale (1 / 4) * (S.Φ.ρ.narrowScale (1 / 2) * r)) = (1 + S.radii.loss S.n) * d i * r := by
    have h₁ := hv.outer_strict hβ₀ S.n i (S.Φ.ρ.narrowScale (1 / 2) * r)
    have h₂ : S.radii.θ * layerFactor S.radii.β S.n i * (S.Φ.ρ.narrowScale (1 / 2) * r) = d i * r := by
      rw [hd]
      exact hvΦ.narrow_strict hβ₀ (by norm_num) (by norm_num) S.n i r
    rw [h₁, mul_assoc, h₂, mul_assoc]
  have hgrow (i : ℕ) (hi : i ≤ S.n) {r : ℝ} (hr : 0 ≤ r) : d i * r ≤ (1 + S.radii.loss S.n) * d i * r :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (hd₀ i hi).le (by linarith only [hη])) hr
  -- the pair at a point of the segment, and the base of its root
  have key (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      ExplicitConditions S.Φ.D₀.toSeqDom G K.ν.βd S.p.Ω S.n S.p.X d S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ ((L.argument (y * Complex.I)).cast S.Φ.D₀.size_eq_N0) (S.Pz (y * Complex.I)).J (V.cast S.Φ.D₀.size_eq_N0) (S.Fz (y * Complex.I)).A (S.Fz (y * Complex.I)).K (S.Fz (y * Complex.I)).ψ (S.Fz (y * Complex.I)).p ∧
      ∃ W₀ : Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom), IsBaseForm G ((1 + K.ν.βd) / 2) S.p.Ω S.n S.p.X (fun i ↦ d i * S.Φ.ρ.ρ₁ i) W₀ (V.cast S.Φ.D₀.size_eq_N0) (S.Fz (y * Complex.I)).base ∧
        ∃ K₀ ψ₀ p₀, ExplicitConditions S.Φ.D₀.toSeqDom G K.ν.βd S.p.Ω S.n S.p.X d S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (V.cast S.Φ.D₀.size_eq_N0) (current (aC S.Φ.D₀.toSeqDom) B.hG W₀) (V.cast S.Φ.D₀.size_eq_N0) 0 K₀ ψ₀ p₀ := by
    obtain ⟨⟨r, tw, R, hin, hb⟩, hE⟩ := S.hv.mem y hy
    obtain ⟨e₁, e₂, e₃, e₄⟩ := S.hv.fixed (y * Complex.I)
    have e₅ : (S.Pz (y * Complex.I)).Ub = (L.argument (y * Complex.I)).cast S.Φ.D₀.size_eq_N0 := by rw [(S.hv.pair _).1, L.argument_eq y hy]
    have hbf := hb.form
    have hbc := hin.base
    unfold BaseCurrent at hbc
    dsimp only at hE hbf
    rw [e₁, e₂, e₃, e₄, S.hpj, hpU, ← S.hβd] at hbc hbf hE
    rw [e₅] at hE
    rw [hd]
    exact ⟨hE, r.W, hbf, hbc⟩
  -- the base of the second link is the base of the root
  have hform (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) (hb : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1) :
      (L.flow (y * Complex.I)).form b.1 b.2 = (S.Fz (y * Complex.I)).base b.1 (b.2.cast S.Φ.D₀.size_eq_N0) :=
    (congrFun (congrFun (L.form_eq y hy) b.1) b.2).trans (S.castBase_apply _ hb)
  have hbase (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := (L.output y hy).chainLink.isFlowArgument.isFlowBase.isBaseRep
  have hconf (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn S.pairSites₂) :
      (L.flow (y * Complex.I)).config b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • (S.Fz (y * Complex.I)).base b.1 (b.2.cast S.Φ.D₀.size_eq_N0)) * V b.1 b.2 := by
    have h : (L.flow (y * Complex.I)).config b.1 b.2 = expU ((Complex.I * (C.spacing 0 : ℂ)) • (L.flow (y * Complex.I)).form b.1 b.2) * S.realField b.1 b.2 := (hbase y hy).eq b (bondsIn_mono hX₂ hb)
    rw [h, ← hW, hVX b (bondsIn_mono hX₂ hb), hform y hy b (hbp hb)]
  have hmem (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn S.pairSites₂) : (L.flow (y * Complex.I)).config b.1 b.2 ∈ G.complexified := by
    obtain ⟨-, W₀, hf, K₀, ψ₀, p₀, hc⟩ := key y hy
    rw [hconf y hy b hb]
    refine G.complexified.mul_mem ?_ ?_
    · rw [mul_smul]
      exact expU_mem_complexified B.hG ((GaugeGroup.lieCSubmodule B.hG).smul_mem _ (hf.form_mem b.1 _ (hbp hb)))
    · have h := hc.pair_mem b.1 (b.2.cast S.Φ.D₀.size_eq_N0)
      rwa [Config.cast_apply_cast] at h
  -- the current of the base along the family
  obtain ⟨J, hJ⟩ : ∃ J : ℂ → Form1 N (SequenceAverages.N0 S.Φ.D₀.toSeqDom), ∀ z, J z = Form1.cast S.Φ.D₀.size_eq_N0 (current (C.spacing 0 : ℂ) B.hG (L.flow z).config) := ⟨_, fun _ ↦ rfl⟩
  have hJ' (z : ℂ) (μ : Fin 4) (x : Site C.size) : J z μ (x.cast S.Φ.D₀.size_eq_N0) = current (C.spacing 0 : ℂ) B.hG (L.flow z).config μ x := by
    rw [hJ, Form1.cast_apply_cast]
  have hint {μ : Fin 4} {x : Site C.size} (h : RetainedSmallField.IsInteriorBond S.Φ.D₀.toSeqDom (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) μ (x.cast S.Φ.D₀.size_eq_N0)) : (μ, x) ∈ innerBondsIn S.pairSites₂ :=
    (isInteriorBond_fineSet_cast_iff hfT).1 h
  have hJa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, RetainedSmallField.IsInteriorBond S.Φ.D₀.toSeqDom (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) μ x → AnalyticAt ℂ (fun z ↦ J z μ x) (y * Complex.I) ∧ J (y * Complex.I) μ x ∈ G.lieC := by
    intro y hy μ x hx
    obtain ⟨x, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 x
    simp only [hJ']
    exact ⟨analyticAt_current_of_bondsIn (C.spacing 0 : ℂ) B.hG (X := S.pairSites₂) (W := fun z ↦ (L.flow z).config) (fun b hb ↦ (L.analytic y hy).1.config b (bondsIn_mono hX₂ hb)) (hint hx),
      current_mem_lieC_of_mem_bondsIn (C.spacing 0 : ℂ) B.hG (X := S.pairSites₂) (U := (L.flow (y * Complex.I)).config) (fun b hb ↦ hmem y hy b hb) (hint hx)⟩
  have hJr : ∀ᶠ r : ℝ in 𝓝 0, ∀ μ x, RetainedSmallField.IsInteriorBond S.Φ.D₀.toSeqDom (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) μ x → J r μ x ∈ G.lie := by
    refine L.real.mono fun r h μ x hx ↦ ?_
    obtain ⟨x, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 x
    rw [hJ']
    exact current_mem_lie_of_bondsIn (C.spacing 0) B.hG (X := S.pairSites₂) (W := (L.flow r).config) (fun b hb ↦ (h.1 b (bondsIn_mono hX₂ hb)).1) (hint hx)
  have hcomplex (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) : W.cast S.Φ.D₀.size_eq_N0 μ x ∈ G.complexified := by
    obtain ⟨-, W₀, -, K₀, ψ₀, p₀, hc⟩ := key y hy
    obtain ⟨x, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 x
    rw [Config.cast_apply_cast]
    by_cases hb : (μ, x) ∈ bondsIn S.setting₂.X
    · rw [hVX (μ, x) hb]
      have h := hc.pair_mem μ (x.cast S.Φ.D₀.size_eq_N0)
      rwa [Config.cast_apply_cast] at h
    · rw [hW]
      have h : S.realField μ x = 1 := by
        change ((S.base₂.extend 1 μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1
        rw [SupportField.extend_of_notMem _ _ hb]
        rfl
      rw [h]
      exact one_mem _
  have H : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ K₀ ψ₀ p₀, ExplicitConditions S.Φ.D₀.toSeqDom G K.ν.βd S.p.Ω S.n TT d S.Φ.ρ.ρ₀ S.Φ.ρ.ρ₁ S.Φ.ρ.CJ (W.cast S.Φ.D₀.size_eq_N0) (J (y * Complex.I)) (W.cast S.Φ.D₀.size_eq_N0) 0 K₀ ψ₀ p₀ := by
    intro y hy
    obtain ⟨-, W₀, hf, K₀, ψ₀, p₀, hc⟩ := key y hy
    refine ⟨K₀, ψ₀, p₀, (hc.mono_products hβd hp₀ hanti hTp (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hCJ.le).congr hN hUW (fun μ x hx ↦ ?_) hUW hWr (hcomplex y hy)⟩
    rw [hJ, form1_cast_current, ← S.Φ.D₀.aC_toSeqDom]
    refine current_congr_interior B.hG (W := RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) (fun ν x hx ↦ ?_) hx
    obtain ⟨x, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 x
    have hb : (ν, x) ∈ bondsIn S.pairSites₂ := ((cast_mem_bondsOf_fineSet_iff hfT).1 hx)
    have h : W₀ ν (x.cast S.Φ.D₀.size_eq_N0) = expU ((Complex.I * aC S.Φ.D₀.toSeqDom) • (S.Fz (y * Complex.I)).base ν (x.cast S.Φ.D₀.size_eq_N0)) * V.cast S.Φ.D₀.size_eq_N0 ν (x.cast S.Φ.D₀.size_eq_N0) := hf.rep ν _ (hbp hb)
    rw [h, Config.cast_apply_cast, Config.cast_apply_cast, hconf y hy (ν, x) hb, S.Φ.D₀.aC_toSeqDom]
  have hr₀ (i : ℕ) (hi : i ≤ S.n) : 0 < S.Φ.ρ.ρ₀ i := (hr i hi).1.1
  have hr₁ (i : ℕ) (hi : i ≤ S.n) : 0 < S.Φ.ρ.ρ₁ i := (hr i hi).2.1
  obtain ⟨K', ψ', p', ha, hre, hsec⟩ := exists_analytic_secondForms (S := S.Φ.D₀.toSeqDom) B.hG (βd := K.ν.βd) (CJ := S.Φ.ρ.CJ) (ε := S.radii.loss S.n) (Ω := S.p.Ω) (j := S.n) (X := TT) (d := d) (ρ₀ := S.Φ.ρ.ρ₀) (ρ₁ := S.Φ.ρ.ρ₁) (U := W.cast S.Φ.D₀.size_eq_N0) (J := J) hWr
    (fun i hi ↦ mul_pos (hd₀ i hi) (div_pos (hr₀ i hi) hCJ)) (fun i hi ↦ mul_nonneg (hd₀ i hi).le (hr₀ i hi).le) (fun i hi ↦ mul_nonneg (hd₀ i hi).le (hr₁ i hi).le) hη hJa hJr H
  have hbT {μ : Fin 4} {x : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)} (h : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) μ) : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) μ := ⟨hTp h.1, hTp h.2⟩
  refine ⟨fun z ↦ ⟨(S.Fz z).A, K' z, ψ' z, p' z, (S.Fz z).base⟩, fun _ ↦ rfl, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_, fun y hy x hx μ ↦ ?_⟩
  · -- the explicit conditions
    have h₁ := ((key y hy).1.mono_products (X := TT) (d := fun i ↦ (1 + S.radii.loss S.n) * d i) (ρ₀ := S.Φ.ρ.ρ₀) (ρ₁ := S.Φ.ρ.ρ₁) hβd hp₀ hanti hTp (fun i hi ↦ hgrow i hi (hr₀ i hi).le) (fun i hi ↦ hgrow i hi (hr₁ i hi).le) hCJ.le).congr hN
      (EqOnBondsOf.refl _ _) (fun _ _ _ ↦ rfl) hUW hWr (key y hy).1.pair_mem
    have h₂ := hsec y hy
    rw [hJ] at h₂
    exact ExplicitConditions.mono_products (d' := fun i ↦ (1 + S.radii.loss S.n) * d i) (ρ₀' := S.Φ.ρ.ρ₀) (ρ₁' := S.Φ.ρ.ρ₁) hβd hp₀ hanti Set.Subset.rfl (fun i _ ↦ (hstrict i (S.Φ.ρ.ρ₀ i)).ge) (fun i _ ↦ (hstrict i (S.Φ.ρ.ρ₁ i)).ge) hCJ.le
      { h₁ with
        K_mem := h₂.K_mem
        ψ_mem := h₂.ψ_mem
        p_mem := h₂.p_mem
        K_skew := h₂.K_skew
        second := h₂.second
        K_sup := h₂.K_sup
        K_holder := h₂.K_holder
        ψ_sup := h₂.ψ_sup
        ψ_holder := h₂.ψ_holder
        p_sup := h₂.p_sup }
  · -- the modulus of the form of the base
    obtain ⟨-, W₀, hf, -⟩ := key y hy
    have e (μ : Fin 4) (x : Site (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (hx : x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TT) μ) :
        Form1.cast S.Φ.D₀.size_eq_N0 (L.flow (y * Complex.I)).form μ x = (S.Fz (y * Complex.I)).base μ x := by
      obtain ⟨x, rfl⟩ := Site.cast_surjective S.Φ.D₀.size_eq_N0 x
      rw [Form1.cast_apply_cast]
      exact hform y hy (μ, x) (hbT hx)
    have h := ZoneSetup.zoneReadCongr (hf.form_holder.mono_set hTp) hUW
    intro i x hi μ ν x' γ h₁ h₂ h₃ h₄
    rw [gradU_congr_of_bondsOf e _ (h₁ x (by rw [Transports.d1_self]; exact Nat.zero_le _) μ ν), gradU_congr_of_bondsOf e _ (h₁ x' le_rfl μ ν)]
    exact (h i x hi μ ν x' γ h₁ h₂ h₃ h₄).trans ((hgrow i hi.le (hr₁ i hi.le).le).trans (hstrict i (S.Φ.ρ.ρ₁ i)).ge)
  · obtain ⟨h₁, h₂, h₃⟩ := ha y hy
    have h := (S.hv.analytic y hy).2.2
    exact ⟨fun μ x hx ↦ h.A μ x (hbT hx), fun μ ν x _ _ ↦ h₁ μ ν x, fun x _ ↦ h₂ x, h₃, fun μ x hx ↦ h.base μ x (hbT hx)⟩
  · filter_upwards [hre, S.hv.real] with r ⟨h₁, h₂, h₃⟩ h
    exact ⟨fun μ x hx ↦ h.2.A μ x (hbT hx), h₁, h₂, h₃, fun μ x hx ↦ h.2.base μ x (hbT hx)⟩
  · -- the supremum of the form of the base
    obtain ⟨-, W₀, hf, -⟩ := key y hy
    obtain ⟨m, hm, hmax⟩ := exists_inLayer (S := S.Φ.D₀.toSeqDom) hp₀ S.n (x.cast S.Φ.D₀.size_eq_N0)
    -- outside the domain of the pair the form is zero
    by_cases hb : (μ, x).2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) (μ, x).1
    swap
    · rw [show (L.flow (y * Complex.I)).form μ x = 0 from (congrFun (congrFun (L.form_eq y hy) μ) x).trans (S.castBase_apply_of_notMem _ hb), norm_zero, mul_zero]
      exact le_max_left _ _
    have hold : x ∈ S.ℓ.chainOldΩ S.ops S.ξ.treated (S.setting₂.D'.toDomSeq.sc x) := S.setting₂.Ω_subset _ (S.setting₂.D'.toDomSeq.mem_sc x)
    have hsn : S.setting₂.D'.toDomSeq.sc x ≤ S.n := by
      by_contra h
      rw [Label.chainOldΩ_of_gt (not_le.1 h)] at hold
      exact absurd hold (Finset.notMem_empty _)
    have hsm : S.setting₂.D'.toDomSeq.sc x ≤ m := by
      refine hmax _ hsn ?_
      rw [S.hpΩ]
      refine S.Φ.D₀.ef_cast_mem_toTorus_iff.2 ?_
      rw [Label.AreSmallOld.chainNewSeq_Ω, Label.chainNewΩ, ite_eq_left hsn]
      exact Finset.mem_union_left _ hold
    have h₁ : sp S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.k m * ‖(S.Fz (y * Complex.I)).base μ (x.cast S.Φ.D₀.size_eq_N0)‖ ≤ d m * S.Φ.ρ.ρ₁ m := hf.form_sup m _ hm μ hb
    rw [S.Φ.D₀.sp_toSeqDom] at h₁
    have h₂ : (L.flow (y * Complex.I)).form μ x = (S.Fz (y * Complex.I)).base μ (x.cast S.Φ.D₀.size_eq_N0) := hform y hy (μ, x) hb
    rw [h₂]
    have h₃ : S.setting₂.D'.spacingAt x ≤ C.spacing m := C.toScales.spacing_monotone hsm
    have h₄ : S.outerRadii.θ * layerFactor S.outerRadii.β S.n m * S.outerRadii.ρ₁ m ≤ outerArgumentRadius S.outerRadii.θ S.outerRadii.β S.n S.outerRadii.ρ₁ :=
      (Finset.le_sup' (fun i ↦ S.outerRadii.θ * layerFactor S.outerRadii.β S.n i * S.outerRadii.ρ₁ i) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hm.le))).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)).trans (h₁.trans (((hgrow m hm.le (hr₁ m hm.le).le).trans (hstrict m (S.Φ.ρ.ρ₁ m)).ge).trans h₄))

end CoreLean.WilsonLoop

end
