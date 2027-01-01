module

public import CoreLean.WilsonLoop.Core.FlowHolomorphicInputs
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.LinkEstimates

/-!
# The objects of a link are holomorphic

The form `𝒜`, the function `E`, and the function `υ` of `lem:chain-link` are holomorphic in the parameters on which the data `W₀`, `𝔄`, `𝒜°`, `𝐇`, and `E°` depend holomorphically.  The form `𝐒₀` of the base is the logarithm of `W₀U⁻¹`, and so it
is holomorphic too.  The averages are those of moves of `U` by holomorphic forms, `υ` is the transformation of a gauged move over such a family, and `E` is the logarithm of a product of these.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_analyticAt_complexAverage_expMul`: the averages of `e^{ia₀H}e^{ia₀A}W₀` over a family.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_analyticAt_link`: **`𝒜`, `E`, and `υ` are holomorphic**.

## References

* Core `lem:chain-link`, the last statement.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **The form of a base is holomorphic where the base is** (Core, `lem:chain-link`): `𝐒₀ = (ia₀)⁻¹log(W₀U⁻¹)`. -/
theorem analyticAt_form_of_isBaseRep [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {βd : ℝ} {U : Config N S.size} {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {C : 𝓔 → Form1 N S.size}
    {W : 𝓔 → Config N S.size} {p : 𝓔} {d : Fin 4 × Site S.size} (hd : d ∈ bondsIn 𝔖.X) (hW : AnalyticAt ℂ (fun q ↦ (W q d.1 d.2 : Mat)) p)
    (h : ∀ᶠ q in 𝓝 p, (∃ τ₀ : ℝ, IsBaseRep 𝔖 hG βd τ₀ U (C q) (W q)) ∧ S.spacing 0 * ‖C q d.1 d.2‖ ≤ 1 / 256) : AnalyticAt ℂ (fun q ↦ C q d.1 d.2) p := by
  have hlog : (1 : ℝ) / 256 < Real.log 2 := by
    have k₁ := Real.log_two_gt_d9
    linarith only [k₁]
  have heq (q : 𝓔) (hq : (∃ τ₀ : ℝ, IsBaseRep 𝔖 hG βd τ₀ U (C q) (W q)) ∧ S.spacing 0 * ‖C q d.1 d.2‖ ≤ 1 / 256) :
      W q d.1 d.2 = expU ((Complex.I * (S.spacing 0 : ℂ)) • C q d.1 d.2) * U d.1 d.2 := by
    obtain ⟨⟨τ₀, hB⟩, -⟩ := hq
    exact hB.eq d hd
  have h₀ := heq p h.self_of_nhds
  have hnear : ‖((W p d.1 d.2 * (U d.1 d.2)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1 := by
    rw [h₀, mul_inv_cancel_right, mul_smul]
    have hn : ‖(S.spacing 0 : ℂ) • C p d.1 d.2‖ ≤ 1 / 256 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
      exact h.self_of_nhds.2
    exact (norm_expU_I_smul_sub_one_le_two_mul (B := (S.spacing 0 : ℂ) • C p d.1 d.2) (hn.trans (by norm_num))).trans_lt (by linarith only [hn])
  refine (analyticAt_logForm (U := fun _ : 𝓔 ↦ U) (W := W) (μ := d.1) (x := d.2) analyticAt_const hW hnear).congr ?_
  filter_upwards [h] with q hq
  exact logForm_eq_of_eq_expU_mul (heq q hq) (hq.2.trans_lt hlog)

/-- **The averages of a move over a family** (Core, `lem:average-domain`(ii), for the configurations of `lem:chain-link`): there is `ρ > 0`, depending on `G` and `L` only, such that the average of `e^{ia₀H}e^{ia₀A}W₀` at a bond of the given sequence is holomorphic in the parameters, if `A`, `H`, the form
of the base, and its constant are at most `ρ`, and if `A`, `H`, and `W₀` are holomorphic. -/
theorem exists_analyticAt_complexAverage_expMul [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4096 ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e →
      ∀ {t βd : ℝ} {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ρ →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {A H C : 𝓔 → Form1 N S.size} {W : 𝓔 → Config N S.size} {p : 𝓔},
        (∀ᶠ q in 𝓝 p, (∃ τ₀ ≤ ρ, IsBaseRep 𝔖 hG βd τ₀ (U.extend 1).toConfig (C q) (W q)) ∧
          (∀ d ∈ bondsIn 𝔖.X, A q d.1 d.2 ∈ G.lieC ∧ H q d.1 d.2 ∈ G.lieC ∧ S.spacing 0 * ‖C q d.1 d.2‖ ≤ ρ ∧ S.spacing 0 * ‖A q d.1 d.2‖ ≤ ρ) ∧
          ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig (A q) (𝔖.D.spacingAt z) z ≤ ρ ∧ unitNorm (U.extend 1).toConfig (H q) (𝔖.D.spacingAt z) z ≤ ρ) →
      ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, b ∈ 𝔖.D.layerBonds i hi → S.bondCells hi b ⊆ 𝔖.Y →
        (∀ d ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ A q d.1 d.2) p ∧ AnalyticAt ℂ (fun q ↦ H q d.1 d.2) p ∧ AnalyticAt ℂ (fun q ↦ (W q d.1 d.2 : Mat)) p) →
        AnalyticAt ℂ (fun q ↦ (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) (H q) (expMul (S.spacing 0 : ℂ) (A q) (W q))) b.1 b.2 : Mat)) p := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1 / 4096, by norm_num, le_rfl, fun {S} {_ _ _ _ _ _} _ _ {_} hS ↦ absurd S.L_pos (by omega)⟩
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  obtain ⟨ρ₂, hρ₂, hav⟩ := DomainSeq.exists_analyticAt_complexAverage_moveC (N := N) (G := G) hG L
  obtain ⟨ρ, hρ, hρ₁, hρ₃⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4096 ∧ 4 * ρ ≤ ρ₂ / (L : ℝ) ^ 2 := by
    refine ⟨min (1 / 4096) (ρ₂ / (4 * (L : ℝ) ^ 2)), by positivity, min_le_left _ _, ?_⟩
    have h₁ : min (1 / 4096) (ρ₂ / (4 * (L : ℝ) ^ 2)) ≤ ρ₂ / (4 * (L : ℝ) ^ 2) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h₁ ⊢
    linarith only [h₁]
  have hLρ : (L : ℝ) * ρ ≤ ρ₂ := by
    have h₁ : 4 * ρ * (L : ℝ) ^ 2 ≤ ρ₂ := (le_div_iff₀ (by positivity)).1 hρ₃
    have h₂ : (L : ℝ) * ρ ≤ (L : ℝ) ^ 2 * ρ := mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left hL₀.le hL₁) hρ.le
    have h₃ : 0 ≤ (L : ℝ) ^ 2 * ρ := by positivity
    linarith only [h₁, h₂, h₃]
  refine ⟨ρ, hρ, hρ₁, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hmT hRM t βd U hU ht htρ 𝓔 _ _ A H C W p h i hi b hbD hcY hAH
  have hcX : S.bondCells hi b ⊆ 𝔖.X := hcY.trans 𝔖.Y_subset_X
  have hmeet : b ∈ S.bondsMeeting i hi (𝔖.D.Ω i) := by
    rw [DomainSeq.layerBonds_eq_sdiff] at hbD
    exact (Finset.mem_sdiff.1 hbD).1
  have hcΩ : S.bondCells hi b ⊆ 𝔖.D.Ω (i - 1) := 𝔖.D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hmeet
  have hai : S.spacing i ≤ L * S.spacing (i - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · exact le_mul_of_one_le_left (S.spacing_pos 0).le hL₁
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, S.spacing_succ, hSL]
  have hmove : ∀ᶠ q in 𝓝 p, IsComplexMoveOn G ρ₂ ρ₂ (S.spacing i) (S.bondCells hi b) (U.extend 1) (movedForm (S.spacing 0) (A q) (C q)) (H q) 1 (expMul (S.spacing 0 : ℂ) (A q) (W q)) := by
    filter_upwards [h] with q hq
    obtain ⟨⟨τ₀, hτ, hB⟩, hb, hz⟩ := hq
    have k₁ := isComplexMoveOn_before (𝔖 := 𝔖) (hG := hG) (ρ := ρ₂ / (L : ℝ) ^ 2) (s := ρ) (m := ρ) hU ht (by linarith only [htρ, hρ₃, hρ])
      (J := { config := W q, form := C q, gauge := 1, fluctuation := A q, inner := 0, outer := H q, exponent := fun _ _ _ ↦ 0 }) hB (fun d hd ↦ (hb d hd).1) (fun d hd ↦ (hb d hd).2.1) (fun z hz' ↦ (hz z hz').1)
      (by linarith only [hρ₁]) (by linarith only [hτ, hρ₁]) (by linarith only [hτ, hρ₃]) hcY ((Nat.sub_le i 1).trans hi) hcΩ (fun z hz' ↦ (hz z (hcY hz')).2)
    have k₂ := k₁.rescale (S.spacing_pos (i - 1)) (S.spacing_monotone (Nat.sub_le i 1)) hai (by positivity)
    rw [mul_div_cancel₀ ρ₂ (pow_ne_zero 2 hL₀.ne')] at k₂
    exact k₂.mono subset_rfl le_rfl hLρ
  have hC (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : AnalyticAt ℂ (fun q ↦ C q d.1 d.2) p := by
    refine analyticAt_form_of_isBaseRep (𝔖 := 𝔖) (hG := hG) (βd := βd) (U := (U.extend 1).toConfig) (W := W) hd (hAH d hd).2.2 ?_
    filter_upwards [h] with q hq
    obtain ⟨⟨τ₀, -, hB⟩, hb, -⟩ := hq
    exact ⟨⟨τ₀, hB⟩, (hb d hd).2.2.1.trans (hρ₁.trans (by norm_num))⟩
  have hsum (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖A p d.1 d.2‖ + S.spacing 0 * ‖C p d.1 d.2‖ < Real.log 2 := by
    have k₁ := h.self_of_nhds.2.1 d hd
    have k₂ := Real.log_two_gt_d9
    linarith only [k₁.2.2.1, k₁.2.2.2, k₂, hρ₁]
  have hmain := hav (S := S) hSL hmT (𝓔 := 𝓔) (U := U.extend 1) (A := fun q ↦ movedForm (S.spacing 0) (A q) (C q)) (H := H) (k := fun _ ↦ 1) (W := fun q ↦ expMul (S.spacing 0 : ℂ) (A q) (W q)) (z₀ := p) (hi := hi) (b := b) hmove
    (fun d hd ↦ ⟨analyticAt_movedForm (S.spacing_pos 0) (hAH d (bondsIn_mono hcX hd)).1 (hC d (bondsIn_mono hcX hd)) (hsum d (bondsIn_mono hcX hd)), (hAH d (bondsIn_mono hcX hd)).2.1⟩)
    fun _ _ ↦ analyticAt_const
  refine hmain.congr (.of_forall fun q ↦ ?_)
  have k₁ : moveC (expMul (S.spacing 0 : ℂ) (A q) (W q)) (((S.spacing 0 : ℝ) : ℂ) • H q) = expMul (S.spacing 0 : ℂ) (H q) (expMul (S.spacing 0 : ℂ) (A q) (W q)) := by
    funext μ x
    change expU (Complex.I • ((S.spacing 0 : ℂ) • H q μ x)) * _ = expU ((Complex.I * (S.spacing 0 : ℂ)) • H q μ x) * _
    rw [smul_smul]
  beta_reduce
  rw [k₁]

/-- **The form `𝐇` of a link on `S_∂`** (Core, `lem:chain-link`): there `N(𝐇; w) ≤ e^{8δL²}s`. -/
theorem IsLinkArgument.unitNorm_outer_le [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {n : ℕ} {Y₀ : Finset (Site S.size)} {hG : G.LieInput} {ν : FlowNumbers} (hδ : 0 ≤ ν.rate) (hRM₁ : 2 * S.L ≤ R' * S.L ^ e')
    {τ₀ s : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {J : LinkArgument N S} (h : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ s J) {w : Site S.size} (hw : w ∈ 𝔖.boundarySites n Y₀) :
    unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ Real.exp (ν.rate * (8 * (S.L : ℝ) ^ 2)) * s := by
  obtain ⟨s₁, s₂, hs₁₂, h₁, hs₂, -⟩ := h.exists_le
  obtain ⟨x, hx, hwx⟩ := mem_siteNbhd.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hw).1).2
  have hL₁ : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  have hdist : 𝔖.D'.siteDist x w ≤ 8 * (S.L : ℝ) ^ 2 := by
    have k₁ := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) (x := x) (y := w) hRM₁ (by
      rw [dinf_comm, one_mul]; exact hwx.trans (Nat.one_le_pow _ _ S.L_pos))
    rw [Nat.cast_one] at k₁
    have k₂ := mul_le_mul_of_nonneg_right hL₁ (zero_le_one.trans hL₁)
    rw [sq]
    linarith only [k₁, k₂, hL₁]
  refine (unitNorm_le_exp_mul_unitNormOn (𝔖 := 𝔖) (U := (U.extend 1).toConfig) (c := J.outer) hδ hw hdist).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have k₀ := h₁ x hx
  have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.fluctuation x := weightedUnitNorm_nonneg
  have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig J.inner x := weightedUnitNorm_nonneg
  linarith only [k₀, k₄, k₅, hs₁₂, hs₂]

/-- **The objects of a link are holomorphic** (Core, `lem:chain-link`, the last statement): there is `ρ > 0`, depending on `G` and `L` only, such that `𝒜`, `E`, and `υ` at the points of `𝐁'` are holomorphic at a parameter at which the data are, if the hypotheses of the lemma
hold near it with a constant `ϑ`, `e^{8δL²}ϑ ≤ ρ`, and `n_𝒜 ≤ ρ` there. -/
theorem exists_analyticAt_link [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e → 2 * S.L ≤ R' * S.L ^ e' →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}, 𝔖.IsLinkGeometry M₁ n Y₀ → 𝔖.IsBoundaryCutoff M₁ n Y₀ χ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) → (∀ x ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq x ∈ 𝔖.Y) →
      ∀ {ν : FlowNumbers}, 0 ≤ ν.rate → ∀ {t ϑ : ℝ} {U : SupportField G 𝔖.X} {Z : MinimiserCentre G S}, IsReferenceField 𝔖 hG t U → 0 ≤ t → t ≤ ϑ → Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) * ϑ ≤ ρ →
      ∀ {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {J : 𝓔 → LinkArgument N S} {p : 𝓔}, (∀ᶠ q in 𝓝 p, ∃ τ₀ ≤ ϑ, 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ (J q)) →
        (∀ᶠ q in 𝓝 p, ∀ z ∈ 𝔖.Y, 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (linkMove χ (J q)) z ≤ ρ) → 𝔖.IsHolomorphicLinkAt J p →
        (∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ linkMove χ (J q) b.1 b.2) p) ∧
          (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y → AnalyticAt ℂ (fun q ↦ 𝔖.linkExponent n Y₀ χ (J q) i b.1 b.2) p) ∧
          ∀ x ∈ 𝔖.Y, AnalyticAt ℂ (fun q ↦ (𝔖.linkDataFactor n Y₀ (J q) (bc 𝔖.D'.toDomSeq x) : Mat)) p := by
  obtain ⟨ρ₁, hρ₁, hρ₁', hav⟩ := exists_analyticAt_complexAverage_expMul (N := N) (G := G) hG L
  obtain ⟨ρ₂, C₂, hρ₂, hρ₂', hC₂, hE⟩ := exists_linkExponent_bound (N := N) (G := G) hr hG L
  obtain ⟨ρ₃, hρ₃, hυ⟩ := DomainSeq.exists_analyticAt_moveGauge (N := N) (G := G) hG L
  obtain ⟨ρ, hρ, r₁, r₂, r₃, r₄⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ 4 * ρ ≤ ρ₃ ∧ (1 + C₂) * ρ ≤ 1 / 4 := by
    refine ⟨min (min ρ₁ ρ₂) (min (ρ₃ / 4) (1 / (4 * (1 + C₂)))), by positivity, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have h₁ : min (min ρ₁ ρ₂) (min (ρ₃ / 4) (1 / (4 * (1 + C₂)))) ≤ ρ₃ / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [h₁]
    · have h₁ : min (min ρ₁ ρ₂) (min (ρ₃ / 4) (1 / (4 * (1 + C₂)))) ≤ 1 / (4 * (1 + C₂)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h₁
      linarith only [h₁]
  refine ⟨ρ, hρ, ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL h11 hmT hRM hRM₁ M₁ n Y₀ χ hgeo hχ hΩ hX hbc ν hδ t ϑ U Z hU ht htϑ hϑ 𝓔 _ _ J p hJ h𝒜 han
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = Real.exp (ν.rate * (8 * (L : ℝ) ^ 2)) := ⟨_, rfl⟩
  have hκ₁ : 1 ≤ κ := by rw [hκ, Real.one_le_exp_iff]; positivity
  rw [← hκ] at hϑ
  have hϑ₀ : 0 ≤ ϑ := ht.trans htϑ
  have hϑρ : ϑ ≤ ρ := (le_mul_of_one_le_left hϑ₀ hκ₁).trans hϑ
  have hκϑ : 0 ≤ κ * ϑ := mul_nonneg (zero_le_one.trans hκ₁) hϑ₀
  have h4096 : ϑ ≤ 1 / 4096 := (hϑρ.trans r₁).trans hρ₁'
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  have hout (q : 𝓔) (τ₀ : ℝ) (hq : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ (J q)) (w : Site S.size) (hw : w ∈ 𝔖.boundarySites n Y₀) : unitNorm (U.extend 1).toConfig (J q).outer (𝔖.D.spacingAt w) w ≤ κ * ϑ := by
    have k₁ := hq.unitNorm_outer_le hδ hRM₁ hw
    rwa [hSL, ← hκ] at k₁
  have hsm (q : 𝓔) (τ₀ : ℝ) (hq : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ (J q)) (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖(J q).form d.1 d.2‖ ≤ ϑ ∧ S.spacing 0 * ‖(J q).fluctuation d.1 d.2‖ ≤ ϑ ∧ S.spacing 0 * (‖(χ d.2 : ℂ) • (J q).outer d.1 d.2‖ + ‖(J q).inner d.1 d.2‖ + ‖(J q).fluctuation d.1 d.2‖) ≤ ϑ := by
    have k₀ := hq.norm_le d hd
    have k₁ := mul_nonneg ha₀.le (norm_nonneg ((J q).form d.1 d.2))
    have k₂ := mul_nonneg ha₀.le (norm_nonneg ((J q).fluctuation d.1 d.2))
    have k₃ := mul_nonneg ha₀.le (norm_nonneg ((J q).inner d.1 d.2))
    have k₄ := mul_nonneg ha₀.le (norm_nonneg ((J q).outer d.1 d.2))
    have k₅ := mul_le_mul_of_nonneg_left (norm_cutoff_smul_le (hχ.mem_Icc d.2 (mem_bondsIn.1 hd).1) ((J q).outer d.1 d.2)) ha₀.le
    refine ⟨by linarith only [k₀, k₁, k₂, k₃, k₄], by linarith only [k₀, k₁, k₂, k₃, k₄], ?_⟩
    rw [mul_add, mul_add]
    linarith only [k₀, k₁, k₂, k₃, k₄, k₅]
  have h𝒜an (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : AnalyticAt ℂ (fun q ↦ linkMove χ (J q) d.1 d.2) p := by
    obtain ⟨τ₀, -, hp⟩ := hJ.self_of_nhds
    exact analyticAt_linkMove (han.outer d hd) (han.inner d hd) (han.fluctuation d hd) ((hsm p τ₀ hp d hd).2.2.trans (by linarith only [h4096]))
  have hform (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : AnalyticAt ℂ (fun q ↦ (J q).form d.1 d.2) p := by
    refine analyticAt_form_of_isBaseRep (𝔖 := 𝔖) (hG := hG) (βd := ν.βd) (U := (U.extend 1).toConfig) (W := fun q ↦ (J q).config) hd (han.config d hd) ?_
    filter_upwards [hJ] with q hq
    obtain ⟨τ₀, -, hq⟩ := hq
    exact ⟨⟨τ₀, hq.isFlowBase.isBaseRep⟩, (hsm q τ₀ hq d hd).1.trans (by linarith only [h4096])⟩
  -- the transformation
  have hυan (z : Site S.size) (hz : z ∈ 𝔖.Y) : AnalyticAt ℂ (fun q ↦ (𝔖.linkDataFactor n Y₀ (J q) z : Mat)) p := by
    by_cases hend : ∃ (i : ℕ) (hi : i ≤ S.k), ∃ b ∈ 𝔖.boundaryBonds n Y₀ i hi, (S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z
    swap
    · have h₁ (q : 𝓔) : 𝔖.linkDataFactor n Y₀ (J q) z = 1 := ite_eq_right hend
      simp only [h₁]
      exact analyticAt_const
    have h₁ (q : 𝓔) : 𝔖.linkDataFactor n Y₀ (J q) z = 𝔖.D.moveGauge (J q).outer (J q).before z := ite_eq_left hend
    simp only [h₁]
    obtain ⟨i, hi, b, hb, hbz⟩ := hend
    have hblock := hgeo.block_subset i hi b hb z hz hbz
    obtain ⟨T, hT⟩ : ∃ T : Finset (Site S.size), T = (S.cells (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z)).sites ((S.cells (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z)).cubeOf z) := ⟨_, rfl⟩
    have hTb (w : Site S.size) (hw : w ∈ T) : bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq z ∧ 𝔖.D.toDomSeq.sc w = 𝔖.D.toDomSeq.sc z := by rw [hT] at hw; exact bc_eq_of_mem_sites hw
    have hTY : T ⊆ 𝔖.Y := fun w hw ↦ (hblock w (hTb w hw).1).1
    refine hυ (S := S) hSL 𝔖.D (𝓔 := 𝓔) (U := U.extend 1) (A := fun q ↦ movedForm (S.spacing 0) (J q).fluctuation (J q).form) (H := fun q ↦ (J q).outer) (k := fun _ ↦ 1) (W := fun q ↦ (J q).before) (z₀ := p) (j := 𝔖.D.toDomSeq.sc z) (hj := 𝔖.D.toDomSeq.sc_le z)
      (y := (S.cells (𝔖.D.toDomSeq.sc z) (𝔖.D.toDomSeq.sc_le z)).cubeOf z) (x := z) (CubeGrid.mem_sites.2 rfl) rfl ?_ ?_ fun _ _ ↦ analyticAt_const
    · rw [← hT]
      filter_upwards [hJ] with q hq
      obtain ⟨τ₀, hτ, hq⟩ := hq
      have hIn := hq.isLinkInput hU
      exact (isComplexMoveOn_before (𝔖 := 𝔖) (hG := hG) (ρ := ρ₃) (s := ϑ) (m := κ * ϑ) hU ht (by linarith only [htϑ, hϑρ, r₃, hρ]) hIn.isBaseRep hIn.fluctuation_mem hIn.outer_mem hIn.fluctuation_le (by linarith only [h4096]) (by linarith only [hτ, h4096])
        (by linarith only [hτ, hϑρ, r₃]) hTY (𝔖.D.toDomSeq.sc_le z) (fun w hw ↦ by rw [← (hTb w hw).2]; exact 𝔖.D.toDomSeq.mem_sc w)
        fun w hw ↦ hout q τ₀ hq w (Finset.mem_inter.2 ⟨𝔖.Y_subset_plusSites (hTY hw), (hblock w (hTb w hw).1).2⟩)).mono subset_rfl le_rfl (by linarith only [hϑ, r₃, hρ])
    · rw [← hT]
      intro d hd
      have hdX := bondsIn_mono (hTY.trans 𝔖.Y_subset_X) hd
      obtain ⟨τ₀, -, hp⟩ := hJ.self_of_nhds
      refine ⟨analyticAt_movedForm ha₀ (han.fluctuation d hdX) (hform d hdX) ?_, han.outer d hdX⟩
      have k₁ := hsm p τ₀ hp d hdX
      have k₂ := Real.log_two_gt_d9
      linarith only [k₁.1, k₁.2.1, k₂, h4096]
  refine ⟨h𝒜an, fun i hi b hb hbY ↦ ?_, fun x hx ↦ hυan _ (hbc x hx)⟩
  have hends := Scales.mem_bondsWithin.1 hbY
  have hEs (q : 𝓔) (τ₀ : ℝ) (hq : 𝔖.IsLinkArgument n Y₀ hG ν U Z τ₀ ϑ (J q)) : ‖(J q).exponent i b.1 b.2‖ ≤ ϑ := by
    obtain ⟨s₁, s₂, hs₁₂, h₁, -, h₂⟩ := hq.exists_le
    have k₀ := h₁ _ hends.1
    have k₃ : 0 ≤ 𝔖.unitNormOn (𝔖.boundarySites n Y₀) ν.rate (U.extend 1).toConfig (J q).outer ((S.cells i hi).centre b.2) := unitNormOn_nonneg
    have k₄ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (J q).fluctuation ((S.cells i hi).centre b.2) := weightedUnitNorm_nonneg
    have k₅ : 0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig (J q).inner ((S.cells i hi).centre b.2) := weightedUnitNorm_nonneg
    have k₆ := h₂ i hi b hb hbY
    linarith only [k₀, k₃, k₄, k₅, k₆, hs₁₂]
  by_cases hbS : b ∈ S.bondsMeeting i hi (𝔖.boundarySites n Y₀)
  swap
  · -- away from `S_∂` the function is `E°`
    refine (han.exponent i hi b hb hbY).congr ?_
    filter_upwards [hJ] with q hq
    obtain ⟨τ₀, -, hq⟩ := hq
    have k₂ := Real.log_two_gt_d9
    exact (hgeo.transform_eq_of_notMem_bondsMeeting hχ (hq.isLinkInput hU) (by linarith only [h4096]) hb hbY hbS ((hEs q τ₀ hq).trans_lt (by linarith only [h4096, k₂]))).2.symm
  by_cases hbD : b ∈ 𝔖.D.layerBonds i hi
  swap
  · -- on the boundary bonds the function vanishes
    have hbB : b ∈ 𝔖.boundaryBonds n Y₀ i hi := Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hb, hbD⟩, hbS⟩
    refine (analyticAt_const (𝕜 := ℂ) (v := (0 : Mat)) (x := p)).congr ?_
    filter_upwards [hJ] with q hq
    obtain ⟨τ₀, -, hq⟩ := hq
    exact (hgeo.transform_eq_of_mem_boundaryBonds hχ (hq.isLinkInput hU) (by linarith only [h4096]) hbB hbY).2.symm
  have hbB : b ∉ 𝔖.boundaryBonds n Y₀ i hi := fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).1).2 hbD
  have hcY : S.bondCells hi b ⊆ 𝔖.Y := hgeo.cells_subset i hi b hb hbY
  -- the two averages
  have hav₁ : AnalyticAt ℂ (fun q ↦ (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) (J q).inner (J q).before) b.1 b.2 : Mat)) p := by
    refine hav (𝔖 := 𝔖) hSL hmT hRM hU ht ((htϑ.trans hϑρ).trans r₁) (βd := ν.βd) (A := fun q ↦ (J q).fluctuation) (H := fun q ↦ (J q).inner) (C := fun q ↦ (J q).form) (W := fun q ↦ (J q).config) ?_ hbD hcY fun d hd ↦ ⟨han.fluctuation d hd, han.inner d hd, han.config d hd⟩
    filter_upwards [hJ] with q hq
    obtain ⟨τ₀, hτ, hq⟩ := hq
    have hIn := hq.isLinkInput hU
    exact ⟨⟨τ₀, (hτ.trans hϑρ).trans r₁, hIn.isBaseRep⟩, fun d hd ↦ ⟨hIn.fluctuation_mem d hd, hIn.inner_mem d hd, ((hsm q τ₀ hq d hd).1.trans hϑρ).trans r₁, ((hsm q τ₀ hq d hd).2.1.trans hϑρ).trans r₁⟩,
      fun z hz ↦ ⟨((hIn.fluctuation_le z hz).trans hϑρ).trans r₁, ((hIn.inner_le z hz).trans hϑρ).trans r₁⟩⟩
  have hav₂ : AnalyticAt ℂ (fun q ↦ (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) (linkMove χ (J q)) (J q).config) b.1 b.2 : Mat)) p := by
    have h₁ := hav (𝔖 := 𝔖) hSL hmT hRM hU ht ((htϑ.trans hϑρ).trans r₁) (βd := ν.βd) (A := fun _ ↦ (0 : Form1 N S.size)) (H := fun q ↦ linkMove χ (J q)) (C := fun q ↦ (J q).form) (W := fun q ↦ (J q).config) (p := p) (by
      filter_upwards [hJ, h𝒜] with q hq hq'
      obtain ⟨τ₀, hτ, hq⟩ := hq
      have hIn := hq.isLinkInput hU
      refine ⟨⟨τ₀, (hτ.trans hϑρ).trans r₁, hIn.isBaseRep⟩, fun d hd ↦ ⟨(G.lieCSubmodule hG).zero_mem, ?_, ((hsm q τ₀ hq d hd).1.trans hϑρ).trans r₁, ?_⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
      · exact linkMove_mem_lieC hG (hIn.outer_mem d hd) (hIn.inner_mem d hd) (hIn.fluctuation_mem d hd) ((hsm q τ₀ hq d hd).2.2.trans (by linarith only [h4096]))
      · change S.spacing 0 * ‖(0 : Mat)‖ ≤ ρ₁
        rw [norm_zero, mul_zero]; exact hρ₁.le
      · rw [unitNorm_zero]; exact hρ₁.le
      · exact ((unitNorm_le_weightedUnitNorm (𝔖 := 𝔖) (δ := ν.rate) (U := (U.extend 1).toConfig) (A := linkMove χ (J q)) hz).trans (hq' z hz)).trans r₁) hbD hcY fun d hd ↦ ⟨analyticAt_const, h𝒜an d hd, han.config d hd⟩
    refine h₁.congr (.of_forall fun q ↦ ?_)
    have h₂ : expMul (S.spacing 0 : ℂ) (0 : Form1 N S.size) (J q).config = (J q).config := by
      funext μ x
      change expU ((Complex.I * (S.spacing 0 : ℂ)) • (0 : Mat)) * (J q).config μ x = (J q).config μ x
      rw [smul_zero, expU_zero, one_mul]
    beta_reduce
    rw [h₂]
  -- the argument of the logarithm
  have hT (q : 𝓔) : (𝔖.linkData n Y₀ (J q)).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ (J q) z)⁻¹) i b.1 b.2 = (𝔖.linkDataFactor n Y₀ (J q) ((S.cells i hi).centre b.2))⁻¹ *
      (expU (Complex.I • (J q).exponent i b.1 b.2) * S.complexAverage i hi (expMul (S.spacing 0 : ℂ) (J q).inner (J q).before) b.1 b.2) * 𝔖.linkDataFactor n Y₀ (J q) ((S.cells i hi).centre (b.2 + unit _ b.1)) := by
    rw [linkData_transform_apply hi, linkData, ComplexData.piecewise_apply_of_notMem hi hbB, Scales.complexAverages_of_le _ hi]
  have hmain : AnalyticAt ℂ (fun q ↦ (((𝔖.linkData n Y₀ (J q)).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ (J q) z)⁻¹) i b.1 b.2 * (S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ (J q)) (J q).config) i b.1 b.2)⁻¹ : (Mat)ˣ) : Mat)) p := by
    simp only [hT, Scales.complexAverages_of_le _ hi, Units.val_mul]
    exact (((hυan _ hends.1).val_units_inv.fun_mul ((analyticAt_expU_family (han.exponent i hi b hb hbY).fun_const_smul).fun_mul hav₁)).fun_mul (hυan _ hends.2)).fun_mul hav₂.val_units_inv
  have hnear : ‖(((𝔖.linkData n Y₀ (J p)).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ (J p) z)⁻¹) i b.1 b.2 * (S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ (J p)) (J p).config) i b.1 b.2)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1 := by
    obtain ⟨τ₀, hτ, hp⟩ := hJ.self_of_nhds
    obtain ⟨-, hn, heq⟩ := hE (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hχ hΩ hX (hp.isLinkInput hU) ht ((htϑ.trans hϑρ).trans r₂) (hϑρ.trans r₂) ((hτ.trans hϑρ).trans r₂) hκϑ (hϑ.trans r₂) hb hbD hbY (hp.exponent_mem i hi b hb hbY) (((hEs p τ₀ hp).trans hϑρ).trans r₂)
      fun w hw _ ↦ hout p τ₀ hp w hw
    have h₁ : ‖𝔖.linkExponent n Y₀ χ (J p) i b.1 b.2‖ ≤ 1 / 4 := by
      have k₁ := hEs p τ₀ hp
      have k₂ := mul_le_mul_of_nonneg_left hϑ hC₂.le
      linarith only [hn, k₁, k₂, hϑρ, r₄]
    rw [heq, mul_inv_cancel_right]
    exact (norm_expU_I_smul_sub_one_le_two_mul (B := 𝔖.linkExponent n Y₀ χ (J p) i b.1 b.2) (h₁.trans (by norm_num))).trans_lt (by linarith only [h₁])
  exact ((analyticOnNhd_LogM _ hnear).comp_of_eq (f := fun q ↦ (((𝔖.linkData n Y₀ (J q)).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ (J q) z)⁻¹) i b.1 b.2 * (S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ (J q)) (J q).config) i b.1 b.2)⁻¹ : (Mat)ˣ) : Mat)) hmain rfl).fun_const_smul (c := -Complex.I)

end CoreLean.WilsonLoop.LocalisedSetting

end

end
