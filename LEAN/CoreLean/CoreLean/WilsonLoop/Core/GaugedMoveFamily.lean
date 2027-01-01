module

public import CoreLean.WilsonLoop.Core.GaugedMoveAverage
public import CoreLean.WilsonLoop.Core.InterpolatedGauge

/-!
# The averages of a gauged move over a family

Core, `def:chain-pair`(iii)–(v), `lem:gauged-covariance`, `lem:average-domain`: on its outer bonds a link of the chain has the averages of the gauged move `𝒢(H; W)` of the configuration `W` before the link.  For a family of pairs `W = (e^{ia₀A}U)^k` is a complex transform of a small complex move of a fixed gauge field.
The gauged move is covariant, so that its averages are holomorphic where `A`, `k`, and `H` are.  The parameters of a family are in a complex normed space `𝓔`.

## Main statements

* `DomainSeq.exists_analyticAt_moveGauge`: the transformation of the gauged move at a site.
* `DomainSeq.exists_analyticAt_complexAverage_moveC`: the average of the move before the transformation.
* `DomainSeq.exists_analyticAt_complexAverage_gaugedMove`: **the average of the gauged move**.
-/

@[expose] public section

open Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge RetainedVariational PairConcrete WalkLocal LatticePaths AverageHolo

variable {N : ℕ} {G : GaugeGroup N}

/-- `Ad_{k⁻¹}X` is holomorphic where `k` and `X` are. -/
theorem analyticAt_Ad_inv {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {k : 𝓔 → (Matrix (Fin N) (Fin N) ℂ)ˣ} {X : 𝓔 → Matrix (Fin N) (Fin N) ℂ} {z₀ : 𝓔} (hk : AnalyticAt ℂ (fun z ↦ (k z : Matrix (Fin N) (Fin N) ℂ)) z₀) (hX : AnalyticAt ℂ X z₀) : AnalyticAt ℂ (fun z ↦ Ad (k z)⁻¹ (X z)) z₀ := by
  simp only [Ad, inv_inv]
  exact (hk.val_units_inv.fun_mul hX).fun_mul hk

/-- The conditions for a move on a smaller set and with larger constants. -/
theorem IsComplexMoveOn.mono {S : Scales} {ρ ρ' t t' a : ℝ} {T T' : Finset (Site S.size)} {U : GField G S.size} {A H : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N S.size} (h : IsComplexMoveOn G ρ t a T U A H k W) (hT : T' ⊆ T) (hρ : ρ ≤ ρ') (ht : t ≤ t') :
    IsComplexMoveOn G ρ' t' a T' U A H k W where
  plaq_le q hq := (h.plaq_le q (plaquettesIn_mono hT hq)).trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))
  eqOn d hd := h.eqOn d (bondsIn_mono hT hd)
  base_le d hd := ⟨(h.base_le d (bondsIn_mono hT hd)).1, (h.base_le d (bondsIn_mono hT hd)).2.trans hρ⟩
  form_le d hd := ⟨(h.form_le d (bondsIn_mono hT hd)).1, (h.form_le d (bondsIn_mono hT hd)).2.trans ht⟩
  gauge_mem x hx := h.gauge_mem x (hT hx)
  gauge_le x hx := h.gauge_le x (hT hx)

namespace DomainSeq

/-- **A family of configurations before a link** (Core, `def:chain-pair`(iii)–(v), `prop:chain-membership`(iii)) on a union `T` of blocks of the sequence `D`: near the segment from `-i` to `i` the configuration is `W(z) = (e^{ia₀A(z)}U₀)^{k(z)}` for a fixed gauge field `U₀`, with the conditions `IsComplexMoveOn` for the constant `ρ` in the units of the layers;
`A`, `k`, and the form `H` of the link are holomorphic on the segment; and at the real `z` near zero `W(z)` is a gauge field with plaquettes at most `ρ` in the units of the layers, and `H` has values in `𝔤`. -/
structure IsFamilyMoveOn (G : GaugeGroup N) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (ρ : ℝ) (T : Finset (Site S.size)) (U₀ : GField G S.size) (A H : ℂ → Form1 N S.size) (k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (W : ℂ → Config N S.size) : Prop where
  analyticAt_base : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ d ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ A z d.1 d.2) (y * Complex.I)
  analyticAt_form : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ d ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ H z d.1 d.2) (y * Complex.I)
  analyticAt_gauge : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ T, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)
  isComplexMoveOn : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ≤ S.k, IsComplexMoveOn G ρ ρ (S.spacing i) (T ∩ D.Ω i) U₀ (A z) (H z) (k z) (W z)
  real : ∀ᶠ x : ℝ in 𝓝 0, ∃ U' : GField G S.size, EqOnBondsIn T (W x) U'.toConfig ∧ D.PlaqDevLE T ρ U'
  form_mem : ∀ᶠ x : ℝ in 𝓝 0, ∀ d ∈ bondsIn T, H x d.1 d.2 ∈ G.lie ∧ D.spacingAt d.2 * ‖H x d.1 d.2‖ ≤ ρ

/-- A family with a larger constant. -/
theorem IsFamilyMoveOn.mono {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {ρ ρ' : ℝ} {T : Finset (Site S.size)} {U₀ : GField G S.size} {A H : ℂ → Form1 N S.size} {k : ℂ → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : ℂ → Config N S.size} (h : D.IsFamilyMoveOn G ρ T U₀ A H k W) (hρ : ρ ≤ ρ') : D.IsFamilyMoveOn G ρ' T U₀ A H k W where
  analyticAt_base := h.analyticAt_base
  analyticAt_form := h.analyticAt_form
  analyticAt_gauge := h.analyticAt_gauge
  isComplexMoveOn y hy := (h.isComplexMoveOn y hy).mono fun _ hz i hi ↦ (hz i hi).mono subset_rfl hρ hρ
  real := h.real.mono fun _ ⟨U', h₁, h₂⟩ ↦ ⟨U', h₁, fun j hj p hp ↦ (h₂ j hj p hp).trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))⟩
  form_mem := h.form_mem.mono fun _ hx d hd ↦ ⟨(hx d hd).1, (hx d hd).2.trans hρ⟩

variable [NeZero N]

/-- **The transformation of a gauged move over a family** (Core, `lem:gauged-covariance`, `lem:admissible-explicit`): there is `ρ > 0`, depending on `G` and `L` only, such that under the conditions `IsComplexMoveOn` on the cell of a site `x`, in the unit of its layer, near a parameter, the transformation of
`𝒢(H(z); W(z))` at `x` is holomorphic there if `A`, `H`, and `k` are on the cell. -/
theorem exists_analyticAt_moveGauge [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : GField G S.size} {A H : 𝓔 → Form1 N S.size} {k : 𝓔 → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : 𝓔 → Config N S.size} {z₀ : 𝓔}
      {j : ℕ} {hj : j ≤ S.k} {y : (S.cells j hj).Idx} {x : Site S.size}, x ∈ (S.cells j hj).sites y → D.toDomSeq.sc x = j → (∀ᶠ z in 𝓝 z₀, IsComplexMoveOn G ρ ρ (S.spacing j) ((S.cells j hj).sites y) U (A z) (H z) (k z) (W z)) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y), AnalyticAt ℂ (fun z ↦ A z b.1 b.2) z₀ ∧ AnalyticAt ℂ (fun z ↦ H z b.1 b.2) z₀) → (∀ x ∈ (S.cells j hj).sites y, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      AnalyticAt ℂ (fun z ↦ (D.moveGauge (H z) (W z) x : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  obtain ⟨ρ, hρ, hc⟩ := exists_moveChartAt G L
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro S hS e he R _ D 𝓔 _ _ U A H k W z₀ j hj y x hx hxj h hAH hk
  have ha := S.spacing_pos j
  have hchart {z : 𝓔} (hz : IsComplexMoveOn G (ρ / 2) (ρ / 2) (S.spacing j) ((S.cells j hj).sites y) U (A z) (H z) (k z) (W z)) :
      D.MoveChartAt (AdF1 (fun x ↦ (k z x)⁻¹) (H z)) (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A z)) x := by
    refine hc hS D U (A z) _ j hj y x hx hxj (fun q hq ↦ (hz.plaq_le q hq).trans (mul_le_mul_of_nonneg_right (by linarith only [hρ]) (sq_nonneg _))) (fun b hb ↦ ⟨(hz.base_le b hb).1, (hz.base_le b hb).2.trans (by linarith only [hρ])⟩) fun b hb ↦ ?_
    exact (hz.adF1_inv hG ha.le b hb).2.trans (by linarith only)
  -- the covariance near the parameter
  have hcov : ∀ᶠ z in 𝓝 z₀, k z x * D.moveGauge (AdF1 (fun x ↦ (k z x)⁻¹) (H z)) (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A z)) x * (k z x)⁻¹ = D.moveGauge (H z) (W z) x := by
    filter_upwards [h] with z hz
    have h₁ := (hchart hz).moveGauge_gauge (k := k z) fun w hw X ↦ by
      subst hxj
      rw [CubeGrid.mem_sites.1 hx] at hw
      exact (hz.gauge_le w hw X).1
    rw [adF1_adF1_inv] at h₁
    rw [← h₁, moveGauge_congr_of_sites hx hxj hz.eqOn]
  -- the transformation over the family of the moves
  have hmain : AnalyticAt ℂ (fun z ↦ (D.moveGauge (AdF1 (fun x ↦ (k z x)⁻¹) (H z)) (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A z)) x : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
    have hcz := (hchart h.self_of_nhds).principal
    have hp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨p, hp'⟩ : ∃ p, p = determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) := ⟨_, rfl⟩
    rw [← hp'] at hcz hp
    obtain ⟨hs, hxp⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hp
    obtain rfl : p.val.1 = j := hs.symm.trans hxj
    obtain rfl : D.bptSite p = y := (CubeGrid.mem_sites.1 hxp).symm.trans (CubeGrid.mem_sites.1 hx)
    have hbond (μ : Fin 4) (w : Site (SequenceAverages.N0 D.toSeqDom)) (hw : D.toSeqDom.ef w ∈ D.toSeqDom.Δy p.val) (hw' : D.toSeqDom.ef (w + unit _ μ) ∈ D.toSeqDom.Δy p.val) : ∃ v : Site S.size, v.cast D.size_eq_N0 = w ∧ (μ, v) ∈ bondsIn ((S.cells p.val.1 hj).sites (D.bptSite p)) := by
      obtain ⟨v, rfl⟩ := Site.cast_surjective D.size_eq_N0 w
      rw [← Site.cast_add_unit] at hw'
      exact ⟨v, rfl, mem_bondsIn.2 ⟨(D.ef_mem_Δy_iff p).1 hw, (D.ef_mem_Δy_iff p).1 hw'⟩⟩
    refine principalAdmissibleTransformation_move_analyticAt_on_determining_block D.toSeqDom .mean p
      (fun j hj ↦ (by omega : 4 * SequenceAverages.hS D.toSeqDom + 2 ≤ 4 * SequenceAverages.hS D.toSeqDom + 4).trans (RetainedInteriorAveragesStep.level_size D.toSeqDom (hj.trans_le p.property.1)))
      (fun z ↦ (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A z)).cast D.size_eq_N0) (fun z ↦ Form1.cast D.size_eq_N0 (AdF1 (fun x ↦ (k z x)⁻¹) (H z))) z₀ (fun μ w hw hw' ↦ ?_) (fun μ w hw hw' ↦ ?_) ?_ _ hp
    · obtain ⟨v, rfl, hv⟩ := hbond μ w hw hw'
      simp only [Config.cast_apply_cast, moveC, Units.val_mul]
      exact (analyticAt_expU ((hAH _ hv).1.fun_const_smul (c := ((S.spacing 0 : ℝ) : ℂ))) Complex.I).mul analyticAt_const
    · obtain ⟨v, rfl, hv⟩ := hbond μ w hw hw'
      simp only [Form1.cast_apply_cast, AdF1]
      exact analyticAt_Ad_inv (hk v (mem_bondsIn.1 hv).1) (hAH _ hv).2
    · rwa [moveC_cast_aC_smul]
  refine (((hk x hx).fun_mul hmain).fun_mul (hk x hx).val_units_inv).congr ?_
  filter_upwards [hcov] with z hz
  rw [← hz, Units.val_mul, Units.val_mul]

/-- **The average of the move before the transformation, over a family** (Core, `lem:average-domain`(ii)): there is `ρ > 0`, depending on `G` and `L` only, such that under the conditions `IsComplexMoveOn` on the blocks of a bond `b` of `T^{(i)}`, in the unit `a_i`, near a parameter, the average `M^i(e^{ia₀H(z)}W(z))` is holomorphic
there at `b` if `A`, `H`, and `k` are on the blocks. -/
theorem exists_analyticAt_complexAverage_moveC [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : GField G S.size} {A H : 𝓔 → Form1 N S.size} {k : 𝓔 → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : 𝓔 → Config N S.size} {z₀ : 𝓔}
      {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, (∀ᶠ z in 𝓝 z₀, IsComplexMoveOn G ρ ρ (S.spacing i) (S.bondCells hi b) U (A z) (H z) (k z) (W z)) →
      (∀ d ∈ bondsIn (S.bondCells hi b), AnalyticAt ℂ (fun z ↦ A z d.1 d.2) z₀ ∧ AnalyticAt ℂ (fun z ↦ H z d.1 d.2) z₀) → (∀ x ∈ S.bondCells hi b, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      AnalyticAt ℂ (fun z ↦ (S.complexAverage i hi (moveC (W z) (((S.spacing 0 : ℝ) : ℂ) • H z)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  classical
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c, hc, hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  refine ⟨min (c / 5) (1 / 256), by positivity, ?_⟩
  intro S hS hmT 𝓔 _ _ U A H k W z₀ i hi b h hAH hk
  subst hS
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min (c / 5) (1 / 256) := ⟨_, rfl⟩
  rw [← hρ] at h
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  have hρ₁ : ρ ≤ c / 5 := hρ ▸ min_le_left _ _
  have hρ₂ : ρ ≤ 1 / 256 := hρ ▸ min_le_right _ _
  have hrad : S.blockRadius = S.L / 2 := by have := S.L_eq_two_mul_blockRadius_add_one; omega
  have ha := S.spacing_pos i
  have hLi : (1 : ℝ) ≤ (S.L : ℝ) ^ i := one_le_pow₀ (Nat.one_le_cast.2 S.L_pos)
  -- the move before the transformation
  obtain ⟨V, hV⟩ : ∃ V : 𝓔 → Config N S.size, ∀ z, V z = moveC (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A z)) (((S.spacing 0 : ℝ) : ℂ) • AdF1 (fun x ↦ (k z x)⁻¹) (H z)) := ⟨_, fun _ ↦ rfl⟩
  have hc₁ := S.centre_mem_bondCells_left hi b
  have hc₂ := S.centre_mem_bondCells_right hi b
  have heq : ∀ᶠ z in 𝓝 z₀, S.complexAverage i hi (moveC (W z) (((S.spacing 0 : ℝ) : ℂ) • H z)) b.1 b.2 = k z ((S.cells i hi).centre b.2) * S.complexAverage i hi (V z) b.1 b.2 * (k z ((S.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
    filter_upwards [h] with z hz
    have h₁ : EqOnBondsIn (S.bondCells hi b) (moveC (W z) (((S.spacing 0 : ℝ) : ℂ) • H z)) ((V z).gauge (k z)) := fun d hd ↦ by
      rw [hV, ← moveC_gauge_smul_adF1, adF1_adF1_inv, moveC, moveC, hz.eqOn d hd]
    rw [Scales.complexAverage_congr h₁, Scales.complexAverage_gauge]
    rfl
  -- the average of the move is defined
  have hz := h.self_of_nhds
  have hsmall (d) (hd : d ∈ bondsIn (S.bondCells hi b)) : (S.L : ℝ) ^ i * ‖((S.spacing 0 : ℝ) : ℂ) • AdF1 (fun x ↦ (k z₀ x)⁻¹) (H z₀) d.1 d.2‖ ≤ 2 * ρ ∧ (S.L : ℝ) ^ i * ‖((S.spacing 0 : ℝ) : ℂ) • A z₀ d.1 d.2‖ ≤ ρ := by
    have hs (X : Matrix (Fin N) (Fin N) ℂ) : (S.L : ℝ) ^ i * ‖((S.spacing 0 : ℝ) : ℂ) • X‖ = S.spacing i * ‖X‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le, ← mul_assoc, ← S.spacing_eq_pow_mul]
    rw [hs, hs]
    exact ⟨(hz.adF1_inv hG ha.le d hd).2, (hz.base_le d hd).2⟩
  have hle {X : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (hX : (S.L : ℝ) ^ i * ‖X‖ ≤ t) : ‖X‖ ≤ t := (le_mul_of_one_le_left (norm_nonneg X) hLi).trans hX
  obtain ⟨X, hX⟩ : ∃ X : Form1 N S.size, ∀ μ x, X μ x = psi (((S.spacing 0 : ℝ) : ℂ) • AdF1 (fun x ↦ (k z₀ x)⁻¹) (H z₀) μ x) (((S.spacing 0 : ℝ) : ℂ) • A z₀ μ x) := ⟨_, fun _ _ ↦ rfl⟩
  have hVX : EqOnBondsIn (S.bondCells hi b) (V z₀) (moveC U.toConfig X) := fun d hd ↦ by
    obtain ⟨h₁, h₂⟩ := hsmall d hd
    rw [hV, moveC, moveC, moveC, hX, expU_I_smul_psi ((hle h₁).trans (by linarith only [hρ₂])) ((hle h₂).trans (by linarith only [hρ₂])), mul_assoc]
    rfl
  have hdV : S.IsAverageDefined i hi (V z₀) b := by
    refine (Scales.isAverageDefined_congr hVX).2 ?_
    have h₁ := hdef hrad hmT (hn := hi) (U := U) (X := X) (b := b) (α := ρ) (t := 5 * ρ) hρ₀.le (by linarith only [hρ₁, hρ₀]) (by linarith only [hρ₁]) ((Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hρ₀.le).2 hz.plaq_le) (fun d hd ↦ ?_) (fun ν x hx hx' ↦ ?_) 1 fun x _ ↦ by
      rw [Pi.one_apply, Units.val_one, sub_self, norm_zero]
      norm_num
    · rwa [Config.gauge_one] at h₁
    · obtain ⟨h₂, h₃⟩ := hsmall d hd
      rw [hX]
      exact psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ (hz.adF1_inv hG ha.le d hd).1) ((G.lieCSubmodule hG).smul_mem _ (hz.base_le d hd).1) ((hle h₂).trans_lt (by linarith only [hρ₂])) ((hle h₃).trans_lt (by linarith only [hρ₂]))
    · obtain ⟨h₂, h₃⟩ := hsmall (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)
      have h₄ := norm_psi_le_mul (X := ((S.spacing 0 : ℝ) : ℂ) • AdF1 (fun x ↦ (k z₀ x)⁻¹) (H z₀) ν x) (Y := ((S.spacing 0 : ℝ) : ℂ) • A z₀ ν x) (by linarith only [hle h₂, hle h₃, hρ₂])
      rw [hX]
      have h₅ := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hLi)
      linarith only [h₂, h₃, h₅, hρ₀]
  have hVan : AnalyticAt ℂ (fun z ↦ (S.complexAverage i hi (V z) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
    refine Scales.IsAverageDefined.analyticAt (U := V) hdV fun d hd ↦ ?_
    simp only [hV, moveC, Units.val_mul]
    refine (analyticAt_expU ((analyticAt_Ad_inv (hk d.2 (mem_bondsIn.1 hd).1) (hAH d hd).2).fun_const_smul (c := ((S.spacing 0 : ℝ) : ℂ))) Complex.I).mul ?_
    exact (analyticAt_expU ((hAH d hd).1.fun_const_smul (c := ((S.spacing 0 : ℝ) : ℂ))) Complex.I).mul analyticAt_const
  refine (((hk _ hc₁).fun_mul hVan).fun_mul (hk _ hc₂).val_units_inv).congr ?_
  filter_upwards [heq] with z hz
  rw [hz, Units.val_mul, Units.val_mul]

/-- **The average of a gauged move over a family** (Core, `def:chain-pair`(iii)–(v), `lem:gauged-covariance`, `lem:average-domain`(ii)): there is `ρ > 0`, depending on `G` and `L` only, with the following property.  Let the conditions `IsComplexMoveOn` hold near a parameter on the blocks of a bond `b` of `T^{(i)}`, in the unit `a_i`,
and on the cells of the two centres of these blocks, in the units of their layers, and let `A`, `H`, and `k` be holomorphic there.  Then the average `M^i(𝒢(H(z); W(z)))` is holomorphic at the parameter at the bond `b`. -/
theorem exists_analyticAt_complexAverage_gaugedMove [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : GField G S.size} {A H : 𝓔 → Form1 N S.size} {k : 𝓔 → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : 𝓔 → Config N S.size} {z₀ : 𝓔}
      {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, letI cell x := (S.cells _ (D.toDomSeq.sc_le x)).sites ((S.cells _ (D.toDomSeq.sc_le x)).cubeOf x)
      letI isCentre x := x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)
      (∀ᶠ z in 𝓝 z₀, IsComplexMoveOn G ρ ρ (S.spacing i) (S.bondCells hi b) U (A z) (H z) (k z) (W z)) → (∀ x, isCentre x → ∀ᶠ z in 𝓝 z₀, IsComplexMoveOn G ρ ρ (D.spacingAt x) (cell x) U (A z) (H z) (k z) (W z)) →
      ∀ {T : Finset (Site S.size)}, S.bondCells hi b ⊆ T → (∀ x, isCentre x → cell x ⊆ T) → (∀ d ∈ bondsIn T, AnalyticAt ℂ (fun z ↦ A z d.1 d.2) z₀ ∧ AnalyticAt ℂ (fun z ↦ H z d.1 d.2) z₀) →
      (∀ x ∈ T, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) z₀) → AnalyticAt ℂ (fun z ↦ (S.complexAverage i hi (D.gaugedMove (H z) (W z)) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀ := by
  obtain ⟨ρ₁, hρ₁, h₁⟩ := exists_analyticAt_moveGauge (N := N) hG L
  obtain ⟨ρ₂, hρ₂, h₂⟩ := exists_analyticAt_complexAverage_moveC (N := N) hG L
  refine ⟨min ρ₁ ρ₂, by positivity, ?_⟩
  intro S hS hmT e he R _ D 𝓔 _ _ U A H k W z₀ i hi b hb hx T hbT hxT hAH hk
  have hg (x) (hx' : x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1)) : AnalyticAt ℂ (fun z ↦ (D.moveGauge (H z) (W z) x : Matrix (Fin N) (Fin N) ℂ)) z₀ :=
    h₁ hS D (CubeGrid.mem_sites.2 rfl) rfl ((hx x hx').mono fun z hz ↦ hz.mono subset_rfl (min_le_left _ _) (min_le_left _ _)) (fun d hd ↦ hAH d (bondsIn_mono (hxT x hx') hd)) fun y hy ↦ hk y (hxT x hx' hy)
  have hav := h₂ hS hmT (hb.mono fun z hz ↦ hz.mono subset_rfl (min_le_right _ _) (min_le_right _ _)) (fun d hd ↦ hAH d (bondsIn_mono hbT hd)) fun x hx ↦ hk x (hbT hx)
  refine (((hg _ (.inl rfl)).fun_mul hav).fun_mul (hg _ (.inr rfl)).val_units_inv).congr (.of_forall fun z ↦ ?_)
  beta_reduce
  rw [gaugedMove_eq_gauge, Scales.complexAverage_gauge, Config.gauge, Units.val_mul, Units.val_mul]
  rfl

end DomainSeq

end CoreLean.WilsonLoop

end
