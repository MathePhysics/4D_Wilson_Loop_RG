module

public import CoreLean.WilsonLoop.Core.GaugeFixingAnalytic
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.TwoMinimisersComparison

/-!
# Two minimisers with close averages at a bond

Two critical configurations on a support whose averages are close are close to each other in a gauge, with a bound which decays with the distance from the bonds at which the averages differ more
(Core, `prop:comparison`(ii), (iii), with `eq:comparison`). `Core/PlaquetteComparison.lean` has the consequence for the plaquettes; the values on the bonds are used in the proof of
`lem:box-test-action`, where the base of the last stage is compared with the background of the box.

* `ComparisonConstants.ComparesAt.exists_gauge_norm_sub_le`: the bound in the settings of the proposition.
* `MinimiserConstants.BondComparison`, `MinimiserConstants.IsMinimalOrbit.exists_bondComparison`: the bound for two critical configurations with the data `V₁` and `e^{iB}V₁`, as in `lem:two-minimisers`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The bonds of two minimisers with close averages** (Core, `prop:comparison`(ii), (iii)): let `U₁`, `U₂` be the critical fields of two settings of the proposition (`IsComparisonSetting`) with the
same second sequence `D'` on the support `W`, whose averages differ by at most `β'` on the bonds of the layers in `W`. Then there is a gauge transformation `u` such that for every bond `(μ, x)` in `W`
with `x` in a layer of an index at least `n`

`‖U₂^u(μ, x) - U₁(μ, x)‖ ≤ (π/2) C (β + e^{-½ δ₂ d} β') a₀/a_n`,

if the averages differ by at most `β` on the bonds of the layers whose weighted distance from `x` is less than `d`. The numbers `ϱ` and `C` depend on those of the proposition only, and `u` does not
depend on the bond, `β`, and `d`. -/
theorem ComparisonConstants.ComparesAt.exists_gauge_norm_sub_le [NeZero N] {L m₁ R₂ : ℕ} {Q : ComparisonConstants} (h : Q.ComparesAt hG hr L m₁ R₂) (hR₂ : 2 * L ≤ R₂) :
    ∃ ϱ C : ℝ, 0 ≤ C ∧
      HoldsOnSupportsAt L m₁ R₂ fun {S e' _ R' _} D' W ↦ ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) →
        ∀ ⦃e₁ : ℕ⦄ ⦃he₁ : e₁ ≤ S.mT⦄ ⦃R₁ : ℕ⦄ [NeZero R₁] ⦃D₁ : DomainSeq S e₁ he₁ R₁⦄
          ⦃W₁ : Finset (Site S.size)⦄ ⦃V₁ : Data G S⦄ ⦃U₁ : SupportField G W₁⦄ ⦃ε₁ : ℝ⦄
          ⦃e₂ : ℕ⦄ ⦃he₂ : e₂ ≤ S.mT⦄ ⦃R₂ : ℕ⦄ [NeZero R₂] ⦃D₂ : DomainSeq S e₂ he₂ R₂⦄
          ⦃W₂ : Finset (Site S.size)⦄ ⦃V₂ : Data G S⦄ ⦃U₂ : SupportField G W₂⦄ ⦃ε₂ : ℝ⦄,
          IsComparisonSetting hG hr D₁ W₁ D' W V₁ U₁ Q ε₁ →
          IsComparisonSetting hG hr D₂ W₂ D' W V₂ U₂ Q ε₂ →
          ∀ ⦃β' : ℝ⦄, 0 ≤ β' → β' ≤ r → Real.pi / 2 * β' ≤ Q.ρ →
          (Data.averages hr (U₂.extend 1)).DeviationOnLayersLe D' W (Data.averages hr (U₁.extend 1)) β' →
          ∃ u : Site S.size → G.carrier, ∀ ⦃β d : ℝ⦄, 0 ≤ β → ∀ ⦃n : ℕ⦄ ⦃μ : Fin 4⦄ ⦃x : Site S.size⦄, (μ, x) ∈ bondsIn W →
            n ≤ D'.toDomSeq.sc x →
            (∀ j (hj : j ≤ S.k), ∀ b ∈ D'.layerBonds j hj, b ∈ S.bondsWithin j hj W →
              (bondDeviation (Data.averages hr (U₂.extend 1) j) (Data.averages hr (U₁.extend 1) j) b).toReal ≤ β ∨
              d ≤ D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((S.cells j hj).centre b.2)) →
            ‖((((U₂.extend 1).gauge u) μ x : GLN) : Mat) - ((U₁.extend 1 μ x : GLN) : Mat)‖ ≤
              Real.pi / 2 * C * (β + Real.exp (-(Q.δ₂ / 2 * d)) * β') * (S.spacing 0 / S.spacing n) := by
  obtain ⟨ϱ, C, hC, h⟩ := h.exists_isComparisonMove_and_mem_orbit hR₂
  refine ⟨ϱ, C, hC, fun S e' he' R' _ D' hD' heM₁ W hϱ e₁ he₁ R₁ _ D₁ W₁ V₁ U₁ ε₁ e₂ he₂ R₂' _ D₂ W₂ V₂ U₂ ε₂ hX₁ hX₂ β' hβ' hβr hβρ hdev ↦ ?_⟩
  -- the averages of `U₂` are `e^{iB}𝖵₁`, so `U₂` is a gauge transform of the moved field of `U₁`
  obtain ⟨B, hBeq, hBn, hBd, hB₀⟩ := hdev.exists_eqOnLayers_expMul_bondDeviation hr hG hβ' hβr
  obtain ⟨H, hH, w, hmove, horb⟩ := h D' hD' heM₁ W hϱ hX₁ hX₂ (fun j b ↦ (hBn j b).trans hβρ) hBeq
  obtain ⟨u, hu⟩ : ∃ u : Site S.size → G.carrier, SupportField.restrict W.sites (U₂.extend 1) = (SupportField.restrict W.sites ((U₁.extend 1).spacingMove hH w)).gauge u := by
    obtain ⟨u, -, hu⟩ := DomainSeq.mem_orbit_detGauges_iff.1 horb
    exact ⟨_, hu⟩
  refine ⟨(u * w)⁻¹, fun β d hβ n μ x hb hxn hz ↦ ?_⟩
  -- the gauge transform of `U₂` is the move of `U₁` at the bonds in `W`
  have hval : ((U₂.extend 1).gauge (u * w)⁻¹) μ x = ((U₁.extend 1).move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)) μ x := by
    have h1 : SupportField.restrict W.sites ((U₂.extend 1).gauge (u * w)⁻¹) =
        SupportField.restrict W.sites ((U₁.extend 1).move ((S.spacing 0 : ℂ) • H) (smul_mem_lie_of_forall hH _)) := by
      rw [SupportField.restrict_gauge, hu, GField.spacingMove, SupportField.restrict_gauge, SupportField.gauge_gauge, SupportField.gauge_gauge, mul_assoc, inv_mul_cancel, SupportField.gauge_one]
    exact congrFun h1 ⟨(μ, x), hb⟩
  rw [hval]
  refine (GField.norm_coe_move_apply_sub_le hG _ _ _ μ x).trans ?_
  -- `eq:comparison` with the two sets of bonds
  have hsize : comparisonFieldSize (U₁.extend 1) H (S.spacing n) x ≤ Real.pi / 2 * C * (β + Real.exp (-(Q.δ₂ / 2 * d)) * β') := by
    refine (comparisonFieldSize_mono _ H (S.spacing_pos n).le (S.spacing_monotone hxn) x).trans ?_
    refine (hmove.size_le x (Real.pi / 2 * β) d (Real.pi / 2 * β') (by positivity) (by positivity) fun j hj b hb ↦ ?_).trans_eq (by ring)
    by_cases hbW : b ∈ S.bondsWithin j hj W.sites
    · refine (hz j hj b hb hbW).imp (fun h' ↦ (hBd j b).trans ?_) fun h' ↦ ⟨h', hBn j b⟩
      exact mul_le_mul_of_nonneg_left h' (by positivity)
    · rw [hB₀ j hj b fun h' ↦ hbW (Scales.mem_bondsWithin.2 h'), map_zero, norm_zero]
      exact Or.inl (by positivity)
  have hn := S.spacing_pos n
  have h0 := S.spacing_pos 0
  have hH' := (mul_norm_le_comparisonFieldSize (U₁.extend 1) H hn.le x μ).trans hsize
  have e : ‖((S.spacing 0 : ℂ) • H) μ x‖ = S.spacing 0 * ‖H μ x‖ := by
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h0.le]
  rw [e, mul_div_assoc', le_div_iff₀ hn]
  calc S.spacing 0 * ‖H μ x‖ * S.spacing n = S.spacing n * ‖H μ x‖ * S.spacing 0 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hH' h0.le

/-- **The bonds of two critical configurations** (Core, `prop:comparison`, in the setting of `lem:two-minimisers`(ii)), at the block size `L^{eMc}` and the numbers `c`, `δ`, `C`. Let `F₁`, `F₂` be
critical on a support `W` for the data `V₁`, `V₂`, where `V₁` is regular with the constant `c` and `V₂ = e^{iB}V₁` on the bonds of the layers, `‖B‖ ≤ b₁` off a set `S₂` of bonds and `‖B‖ ≤ b₂` on it,
`b₁ + b₂ ≤ c`. Then there is a gauge transformation `u` such that for every bond `(μ, x)` in `W` with `x` in a layer of an index at least `j`, at the weighted distance at least `d ≥ 0` from `S₂`,

`‖F₂^u(μ, x) - F₁(μ, x)‖ ≤ C (b₁ + e^{-½ δ d} b₂) a₀/a_j`. -/
def MinimiserConstants.BondComparison [NeZero N] {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) (eMc : ℕ) (c δ C : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂), K.Fits D → eMc ≤ e → 27 ≤ R →
  ∀ ⦃V₁ V₂ : Data G S⦄ ⦃F₁ F₂ : GField G S.size⦄, IsCritical hr D W.sites hG K.a₀v V₁ (SupportField.restrict W.sites F₁) →
  IsCritical hr D W.sites hG K.a₀v V₂ (SupportField.restrict W.sites F₂) → IsRegularData hr D W.sites V₁ c →
  ∀ (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (S₂ : (j : ℕ) → Set (Fin 4 × Site (S.cellNum j))) (b₁ b₂ : ℝ), 0 ≤ b₁ → 0 ≤ b₂ →
  V₂.EqOnLayers D W.sites (Data.expMul hG B V₁) → (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∉ S₂ i → ‖LieSpace.val (B i b)‖ ≤ b₁) →
  (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S₂ i → ‖LieSpace.val (B i b)‖ ≤ b₂) → b₁ + b₂ ≤ c →
  ∃ u : Site S.size → G.carrier, ∀ (j : ℕ) (μ : Fin 4) (x : Site S.size) (d : ℝ), 0 ≤ d → (μ, x) ∈ bondsIn W.sites → j ≤ D.toDomSeq.sc x →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, b ∈ S₂ i → d ≤ D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) ((S.cells i hi).centre b.2)) →
    ‖(((F₂.gauge u) μ x : GLN) : Mat) - ((F₁ μ x : GLN) : Mat)‖ ≤ C * (b₁ + Real.exp (-(δ / 2 * d)) * b₂) * (S.spacing 0 / S.spacing j)

/-- **The bonds of two critical configurations**: the property `MinimiserConstants.BondComparison` holds for numbers `c > 0`, `δ > 0`, and `C`, and for all large block sizes. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_bondComparison [NeZero N] [ConnectedSpace G.carrier] {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) :
    ∃ c δ C : ℝ, 0 < c ∧ 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ eMc in Filter.atTop, K.BondComparison hr hG eMc c δ C := by
  have hL := K.one_lt_L
  have hR₂ := K.twentyOne_mul_le_R₂
  have hB₃ := K.B₃_pos
  obtain ⟨Qc, hQc⟩ := K.hasRestrictionComparison hG hr
  obtain ⟨ϱ, C, hC, hcomp⟩ := hQc.exists_gauge_norm_sub_le (by omega)
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_expMul hr hG L
  -- the threshold `c` of the data
  obtain ⟨ε₁, hε₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : ∃ ε₁ > (0 : ℝ), ε₁ ≤ cA ∧ 2 * ε₁ ≤ Qc.ρ ∧ CA * ε₁ ≤ K.a₁v ∧ K.B₃ * (CA * ε₁) ≤ Qc.a₀ ∧
      (L : ℝ) ^ 2 * (K.B₃ * (CA * ε₁)) ≤ regAvgSmallConst G r L ∧ 2 * ((L : ℝ) ^ 2 * (K.B₃ * (CA * ε₁))) ≤ Qc.εMax ∧ ε₁ ≤ r := by
    obtain ⟨ε, h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and ((eventually_mul_le_nhdsGT 1 hcA).and
      ((eventually_mul_le_nhdsGT 2 Qc.ρ_pos).and ((eventually_mul_le_nhdsGT CA K.a₁v_pos).and ((eventually_mul_le_nhdsGT (K.B₃ * CA) Qc.a₀_pos).and
      ((eventually_mul_le_nhdsGT ((L : ℝ) ^ 2 * K.B₃ * CA) (regAvgSmallConst_pos G hr.pos (zero_lt_one.trans hL))).and
      ((eventually_mul_le_nhdsGT (2 * (L : ℝ) ^ 2 * K.B₃ * CA) Qc.εMax_pos).and (eventually_mul_le_nhdsGT 1 hr.pos)))))))).exists
    exact ⟨ε, h₀, by linarith only [h₁], h₂, h₃, by linarith only [h₄], by linarith only [h₅], by linarith only [h₆], by linarith only [h₇]⟩
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (L : ℝ) ^ m) Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hL)
  refine ⟨ε₁, Qc.δ₂, 4 * C, hε₁, Qc.δ₂_pos, by positivity, ?_⟩
  filter_upwards [hpow.eventually_ge_atTop ϱ] with eMc hϱ
  intro S e he R _ D heM₁ W hD heMc hR V₁ V₂ F₁ F₂ hU₁ hU₂ hV₁ B S₂ b₁ b₂ hb₁ hb₂ hEq hB₁ hB₂ hsum
  obtain rfl : S.L = L := hD.L_eq
  have hRM := hD.two_mul_L_le
  have hcol := W.hasCollar hD.two_le_R₂_mul
  have hblocks := hcol.containsLayerBlocks hRM
  have hCε : ε₁ ≤ CA * ε₁ := le_mul_of_one_le_left hε₁.le (by linarith only [hCA])
  -- both data are regular
  have hV₂' : IsRegularData hr D W.sites V₂ (CA * ε₁) := by
    refine (hEq.isRegularData_iff hRM hcol).2 (hA rfl D hRM W (one_le_two.trans K.two_le_eM₁) (by have := S.L_pos; omega) hε₁.le h₁ hV₁ B fun i hi b hb _ _ ↦ ?_)
    by_cases hS : b ∈ S₂ i
    · exact (hB₂ i hi b hb hS).trans (by linarith only [hsum, hb₁])
    · exact (hB₁ i hi b hb hS).trans (by linarith only [hsum, hb₂])
  have hC0 : 0 ≤ CA * ε₁ := hε₁.le.trans hCε
  have hX₁ := hK.isComparisonSetting_of_isCritical hD W hU₁ hC0 h₃ h₄ h₅ h₆ (hV₁.mono hCε)
  have hX₂ := hK.isComparisonSetting_of_isCritical hD W hU₂ hC0 h₃ h₄ h₅ h₆ hV₂'
  -- the averages of the two fields are the data, so that they differ by `e^{iB}`
  have hav : ∀ {V : Data G S} {U : SupportField G W.sites}, IsCritical hr D W.sites hG K.a₀v V U → V.EqOnLayers D W.sites (Data.averages hr (U.extend 1)) := fun {V U} hU ↦
    Data.EqOnLayers.trans ⟨fun i hi b hb hc₁ hc₂ ↦ by
      rw [Data.averages_apply_of_le hr _ hi]
      exact (hU.1.2 i hi b hb hc₁ hc₂).symm⟩ (hblocks.averages_extend_eqOnLayers hr subset_rfl U V.background 1)
  set U₁ := SupportField.restrict W.sites F₁
  set U₂ := SupportField.restrict W.sites F₂
  have hdev : ∀ i (hi : i ≤ S.k), ∀ b ∈ D.layerBonds i hi, (S.cells i hi).centre b.2 ∈ W.sites → (S.cells i hi).centre (b.2 + unit _ b.1) ∈ W.sites →
      bondDeviation (Data.averages hr (U₂.extend 1) i) (Data.averages hr (U₁.extend 1) i) b ≤ ENNReal.ofReal ‖LieSpace.val (B i b)‖ := fun i hi b hb hc₁ hc₂ ↦ by
    have e₂ := (hav hU₂).layer i hi b hb hc₁ hc₂
    have e₁ := (hav hU₁).layer i hi b hb hc₁ hc₂
    have e₃ := hEq.layer i hi b hb hc₁ hc₂
    rw [bondDeviation_eq_ofReal, ← e₂, ← e₁, e₃, Data.expMul_apply, mul_inv_cancel_right]
    exact ENNReal.ofReal_le_ofReal (LieSpace.norm_expChart_sub_one_le _)
  have hπ := Real.pi_le_four
  obtain ⟨u, hu⟩ := hcomp D hD heM₁ W (hϱ.trans (by exact_mod_cast (Nat.pow_le_pow_right S.L_pos heMc).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < R)))) hX₁ hX₂ (β' := b₁ + b₂)
    (by positivity) (hsum.trans h₇) ((mul_le_mul (by linarith only [hπ]) hsum (by positivity) zero_le_two).trans h₂)
    (fun i hi b hb hc₁ hc₂ ↦ (hdev i hi b hb hc₁ hc₂).trans (ENNReal.ofReal_le_ofReal (by
      by_cases hS : b ∈ S₂ i
      · exact (hB₂ i hi b hb hS).trans (by linarith only [hb₁])
      · exact (hB₁ i hi b hb hS).trans (by linarith only [hb₂]))))
  refine ⟨u, fun j μ x d hd hb hj hS ↦ ?_⟩
  have key := hu (β := b₁) (d := d) hb₁ (n := j) hb hj fun i hi b hbl hbW ↦ by
    obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hbW
    by_cases hS' : b ∈ S₂ i
    · exact Or.inr (hS i hi b hbl hS')
    · exact Or.inl ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdev i hi b hbl hc₁ hc₂)).trans ((ENNReal.toReal_ofReal (norm_nonneg _)).trans_le (hB₁ i hi b hbl hS')))
  have e₂ : ((U₂.extend 1).gauge u) μ x = (F₂.gauge u) μ x := by
    change u x * U₂.extend 1 μ x * (u (x + unit _ μ))⁻¹ = u x * F₂ μ x * (u (x + unit _ μ))⁻¹
    rw [SupportField.extend_of_mem 1 U₂ hb]
    rfl
  have e₁ : U₁.extend 1 μ x = F₁ μ x := SupportField.extend_of_mem 1 U₁ hb
  rw [e₂, e₁] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (div_pos (S.spacing_pos 0) (S.spacing_pos j)).le)
  have hE₀ := Real.exp_pos (-(Qc.δ₂ / 2 * d))
  have hE₁ : Real.exp (-(Qc.δ₂ / 2 * d)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (half_pos Qc.δ₂_pos).le hd))
  calc Real.pi / 2 * C * (b₁ + Real.exp (-(Qc.δ₂ / 2 * d)) * (b₁ + b₂)) ≤ 2 * C * (2 * (b₁ + Real.exp (-(Qc.δ₂ / 2 * d)) * b₂)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hπ]) hC) ?_ (by positivity) (by positivity)
        have h1 := mul_le_mul_of_nonneg_right hE₁ hb₁
        have h2 := mul_nonneg hE₀.le hb₂
        linarith only [h1, h2]
    _ = _ := by ring

end CoreLean.WilsonLoop
