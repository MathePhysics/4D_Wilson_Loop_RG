module

public import CoreLean.WilsonLoop.Core.OuterRowSizes

/-!
# The radii and the form of the argument on the reading set

Core, `eq:layer-factor-plus`, `eq:excess-room`, the proof of `prop:membership-chain`: the numbers of the allowances of the outer family.

* `StepRadii.IsValid.outer_narrow_numbers`: the room and the radii of the outer family against those of the construction.
* `OperationFamily.outerLayers`: the layers of a site of the reading set in the sequences of the label and of the pair, with the radius at the site.
* `OperationFamily.argumentForm`: the form of the argument at a site of the reading set is at most `c_b` times the radius.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Cubes Blocks Lattices SeqDom LatticePaths

/-- **The numbers of the radii of the outer family** (Core, `eq:layer-factor-plus`), for `θ = 1/2` and `β = 1/8`: the room is at least `1/256`, and the radii lose at most the factor `1/2`. -/
theorem StepRadii.IsValid.outer_narrow_numbers {ρ : StepRadii} {N L : ℕ} (hρ : ρ.IsValid N L) (hθ : ρ.θ = 1 / 2) (hβ : ρ.β = 1 / 8) (n : ℕ) :
    let ρ' := (ρ.narrow (1 / 2)).outer n
    1 / 256 ≤ min (ρ'.β * ρ'.θ / 2) ((1 - ρ'.θ) * (1 - ρ'.β)) ∧ (∀ i, 1 / 2 * ρ.ρ₀ i ≤ ρ'.ρ₀ i ∧ ρ'.ρ₀ i ≤ ρ.ρ₀ i) ∧ (∀ i, 1 / 2 * ρ.ρ₁ i ≤ ρ'.ρ₁ i ∧ ρ'.ρ₁ i ≤ ρ.ρ₁ i) ∧ ∀ i, 1 / 2 * ρ.ρ₁ i ≤ (ρ.narrow (1 / 2)).ρ₁ i := by
  intro ρ'
  have h₁ : ρ.room = 1 / 32 := by
    unfold StepRadii.room
    rw [hθ, hβ]
    norm_num
  have h₂ : ρ.narrowScale (1 / 2) = 29 / 56 := by
    unfold StepRadii.narrowScale
    rw [h₁, hθ, hβ]
    norm_num
  have h₃ : (ρ.narrow (1 / 2)).θ = 28 / 29 := by
    change ρ.θ / ρ.narrowScale (1 / 2) = _
    rw [h₂, hθ]
    norm_num
  have h₄ : (ρ.narrow (1 / 2)).β = 1 / 8 := hβ
  have h₅ : (ρ.narrow (1 / 2)).room = 7 / 232 := by
    unfold StepRadii.room
    rw [h₃, h₄]
    norm_num
  have h₆ : (ρ.narrow (1 / 2)).narrowScale (1 / 4) = 113 / 116 := by
    unfold StepRadii.narrowScale
    rw [h₅, h₃, h₄]
    norm_num
  have h₇ : (ρ.narrow (1 / 2)).loss n ≤ 7 / 1856 := by
    unfold StepRadii.loss
    rw [h₅]
    have h : (2⁻¹ : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith only [h]
  have h₈ : 0 ≤ (ρ.narrow (1 / 2)).loss n := by
    unfold StepRadii.loss
    rw [h₅]
    positivity
  have hθ' : ρ'.θ = (1 + (ρ.narrow (1 / 2)).loss n) * (112 / 113) := by
    change (1 + (ρ.narrow (1 / 2)).loss n) * ((ρ.narrow (1 / 2)).θ / (ρ.narrow (1 / 2)).narrowScale (1 / 4)) = _
    rw [h₆, h₃]
    norm_num
  have hβ' : ρ'.β = 1 / 8 := hβ
  have hr₀ (i : ℕ) : ρ'.ρ₀ i = 113 / 116 * (29 / 56 * ρ.ρ₀ i) := by
    change (ρ.narrow (1 / 2)).narrowScale (1 / 4) * (ρ.narrowScale (1 / 2) * ρ.ρ₀ i) = _
    rw [h₆, h₂]
  have hr₁ (i : ℕ) : ρ'.ρ₁ i = 113 / 116 * (29 / 56 * ρ.ρ₁ i) := by
    change (ρ.narrow (1 / 2)).narrowScale (1 / 4) * (ρ.narrowScale (1 / 2) * ρ.ρ₁ i) = _
    rw [h₆, h₂]
  refine ⟨?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hθ', hβ']
    refine le_min ?_ ?_
    · linarith only [h₈]
    · linarith only [h₇]
  · rw [hr₀]
    have h := hρ.ρ₀_nonneg i
    constructor <;> linarith only [h]
  · rw [hr₁]
    have h := hρ.ρ₁_nonneg i
    constructor <;> linarith only [h]
  · change _ ≤ ρ.narrowScale (1 / 2) * ρ.ρ₁ i
    rw [h₂]
    have h := hρ.ρ₁_nonneg i
    linarith only [h]

/-- The norm `N(c; x)` in a smaller unit gains the ratio of the units. -/
theorem unitNorm_mul_unit_le {N : ℕ} [NeZero N] {S : Scales} {U : Config N S.size} {c : Form1 N S.size} {x : Site S.size} {a t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) : unitNorm U c (t * a) x ≤ t * unitNorm U c a x := by
  unfold unitNorm
  have h : t ^ 2 ≤ t := (sq t).trans_le (mul_le_of_le_one_left ht ht₁)
  rw [mul_add, mul_pow]
  refine add_le_add (le_of_eq (by ring)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (norm_nonneg _)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- The radius at a site is at most the radius of its layer, and at least the profile of the label. -/
theorem siteRadius_mem (x : Site C.size) : 2⁻¹ ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ S.siteRadius x ∧ S.siteRadius x ≤ S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := by
  have hρ := S.hΦ.valid.ρ₀_nonneg (S.ℓ.toDomainSeq.toDomSeq.sc x)
  have h : (2⁻¹ : ℝ) ^ (S.n - S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold siteRadius
  split_ifs
  · exact ⟨mul_le_mul_of_nonneg_right h hρ, (one_mul _).le⟩
  · exact ⟨le_rfl, mul_le_of_le_one_left hρ h⟩

/-- **The layers of a site of the reading set** (Core, `def:pair-space-layers`, the proof of `prop:membership-chain`): the layer `i` of the label is that of the common sequence, and it is at most the layer `m` of the pair; the radius at the site is `2^{-(n-m)}ρ_{0,m}` if `i = m`, and `ρ_{0,i}` if `i < m`. -/
theorem outerLayers {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) {i m : ℕ} (hi : i ≤ S.n) (hil : x ∈ layerOf S.ℓ.Ω S.n S.A.outerReadingSet i) (hm : InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (x.cast S.Φ.D₀.size_eq_N0)) :
    i = S.ℓ.toDomainSeq.toDomSeq.sc x ∧ i = S.common.toDomSeq.sc x ∧ i ≤ m ∧ (i = m → S.siteRadius x = 2⁻¹ ^ (S.n - m) * S.Φ.ρ.ρ₀ m) ∧ (i < m → S.siteRadius x = S.Φ.ρ.ρ₀ i) := by
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := (S.hv.chain 0 ⟨by norm_num, by norm_num⟩).geometry
  obtain ⟨hD₁, hD₁₂, -⟩ := hg.outerStageDomains (D := S.D) hst
  have h₁ : i = S.common.toDomSeq.sc x ∧ i ≤ m := by
    have h := hg.outerPieceScales S.Φ.D₀ (Ω := S.p.Ω) S.hpΩ hx hi hil hm
    rw [← hD₁] at h
    exact h
  have h₂ : S.common.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := by
    have h := (hg.outerReadingUnits hD₁₂ hx).1
    rw [← hD₁] at h
    exact h
  have hl : i = S.ℓ.toDomainSeq.toDomSeq.sc x := h₁.1.trans h₂
  have hmem : x ∈ (S.A.h𝒳.chainNewSeq S.A.hL).Ω m := by
    have h := hm.mem
    rw [S.hpΩ] at h
    exact (S.Φ.D₀.ef_cast_mem_toTorus_iff (Y := (S.A.h𝒳.chainNewSeq S.A.hL).Ω m) (x := x)).1 h
  have hmn : m ≤ (S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x := ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.mem_iff x m).1 ((DomainSeq.mem_toDomSeq_Ω (S.A.h𝒳.chainNewSeq S.A.hL)).2 hmem)
  by_cases hxr : x ∈ S.ξ.region
  · -- in a component the layer of the pair is `n`
    have hmn' : m = S.n := by
      refine le_antisymm hm.le (not_lt.1 fun h ↦ hm.notMem h ?_)
      rw [S.hpΩ]
      refine (S.Φ.D₀.ef_cast_mem_toTorus_iff (Y := (S.A.h𝒳.chainNewSeq S.A.hL).Ω (m + 1)) (x := x)).2 ?_
      rw [Label.AreSmallOld.chainNewSeq_Ω, chainNewΩ, ite_eq_left (show m + 1 ≤ S.n from h)]
      exact mem_union_right _ hxr
    refine ⟨hl, h₁.1, h₁.2, fun h ↦ ?_, fun _ ↦ ?_⟩
    · rw [siteRadius, ite_eq_left hxr, ← hl, h, hmn', Nat.sub_self, pow_zero]
    · rw [siteRadius, ite_eq_left hxr, ← hl, one_mul]
  · -- outside the components it is the layer of the label
    have him : i = m := le_antisymm h₁.2 (hmn.trans_eq ((S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hxr).trans hl.symm))
    refine ⟨hl, h₁.1, h₁.2, fun h ↦ ?_, fun h ↦ absurd him h.ne⟩
    rw [siteRadius, ite_eq_right hxr, ← hl, h]

/-- **The form of the argument on the reading set** (Core, `eq:boundary-field-condition`, `lem:label-data-complex`): its values lie in the complexified Lie algebra, and in the unit of the label it is at most `c_b` times the radius at the site. -/
theorem argumentForm (L : S.SecondLink) {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    (∀ b ∈ bondsIn S.A.outerReadingSet, L.𝔄 (v * Complex.I) b.1 b.2 ∈ G.lieC) ∧ ∀ x ∈ S.A.outerReadingSet, unitNorm S.realField (L.𝔄 (v * Complex.I)) (S.common.spacingAt x) x ≤ K.cb * S.siteRadius x := by
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hg : S.A.IsPieceGeometry := (S.hv.chain 0 ⟨by norm_num, by norm_num⟩).geometry
  obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, -, -, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hmar := hg.outerStageMargins (D := S.D) hst
  obtain ⟨𝔖, h𝔖⟩ : ∃ 𝔖, 𝔖 = S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ := ⟨_, rfl⟩
  have h₂₃ : S.Y₂ ⊆ S.Y₃ := ((C.pi S.n S.ℓ.ord_le).subset_enlargeSites 1 S.Y₂).trans hD₂₃
  have hnb {x : Site C.size} (hx : x ∈ S.A.outerReadingSet) (μ : Fin 4) : x ∈ S.outerSites ∧ x + unit _ μ ∈ S.outerSites := by
    have h := mem_bondsIn.1 ((hmar x hx).1 μ)
    rw [← hD₁] at h
    exact h
  have hos {x : Site C.size} (hx : x ∈ S.outerSites) : x ∈ S.A.Y₁ := hD₁ ▸ (mem_inter.1 hx).1
  have hY₁ {x : Site C.size} (hx : x ∈ S.outerSites) : x ∈ 𝔖.Y := by
    rw [h𝔖]
    exact mem_inter.2 ⟨h₂₃ (hD₁₂ (hos hx)), mem_union_left _ (mem_inter.1 (mem_inter.1 hx).2).2⟩
  have hT {x : Site C.size} (hx : x ∈ S.outerSites) : x ∈ S.setting₂.X := S.setting₂.Y_subset_X (mem_inter.2 ⟨mem_sdiff.2 ⟨hD₁₂ (hos hx), mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1⟩, (mem_inter.1 (mem_inter.1 hx).2).2⟩)
  constructor
  · intro b hb
    have hb' := mem_bondsIn.1 hb
    exact (L.near v hv).self_of_nhds.2.1.move_mem b (mem_bondsIn.2 ⟨𝔖.Y_subset_X (hY₁ (hnb hb'.1 0).1) |> (h𝔖 ▸ ·), 𝔖.Y_subset_X (hY₁ (hnb hb'.2 0).1) |> (h𝔖 ▸ ·)⟩)
  · intro x hx
    have hxY : x ∈ 𝔖.Y := hY₁ (hnb hx 0).1
    have h := (L.profile v hv).move_le x (h𝔖 ▸ 𝔖.Y_subset_plusSites hxY)
    -- the background
    have hU : EqOnBondsIn S.outerSites ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig S.realField := by
      intro b hb
      have hb' := mem_bondsIn.1 hb
      have h₁ : b ∈ bondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X := mem_bondsIn.2 ⟨h𝔖 ▸ 𝔖.Y_subset_X (hY₁ hb'.1), h𝔖 ▸ 𝔖.Y_subset_X (hY₁ hb'.2)⟩
      have h₂ : b ∈ bondsIn S.setting₂.X := mem_bondsIn.2 ⟨hT hb'.1, hT hb'.2⟩
      exact (SupportField.eqOnBondsIn_toConfig_extend_restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base 1 b h₁).trans (SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1 b h₂).symm
    rw [unitNorm_congr hU (hnb hx 0).1 fun μ ↦ (hnb hx μ).2] at h
    -- the units
    obtain ⟨l, hl⟩ : ∃ l, l = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
    have hln : l ≤ S.n := hl ▸ S.ℓ.sc_le x
    have hsc : S.common.toDomSeq.sc x = l := by
      have h := (hg.outerReadingUnits hD₁₂ hx).1
      rw [← hD₁] at h
      exact h.trans hl.symm
    have hcb : 0 ≤ K.cb := K.hcb.le
    change unitNorm S.realField (L.𝔄 (v * Complex.I)) (C.spacing (S.common.toDomSeq.sc x)) x ≤ _
    rw [hsc]
    change unitNorm S.realField (L.𝔄 (v * Complex.I)) (C.spacing ((S.A.h𝒳.chainNewSeq S.A.hL).toDomSeq.sc x)) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x at h
    by_cases hxr : x ∈ S.ξ.region
    · rw [S.A.h𝒳.sc_chainNewSeq_of_mem S.A.hL hxr, S.A.h𝒳.layerProfile_of_mem S.A.hL hxr] at h
      obtain ⟨t, ht⟩ : ∃ t, t = C.spacing l / C.spacing S.n := ⟨_, rfl⟩
      have hn₀ : 0 < C.spacing S.n := C.spacing_pos _
      have ht₀ : 0 ≤ t := ht ▸ (div_pos (C.spacing_pos _) hn₀).le
      have ht₁ : t ≤ 1 := by
        rw [ht, C.spacing_div_spacing_eq_inv_pow hln]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast C.L_pos))
      have he : C.spacing l = t * C.spacing S.n := by rw [ht, div_mul_cancel₀ _ hn₀.ne']
      have hs : t * S.Φ.ρ.ρ₀ S.n ≤ S.Φ.ρ.ρ₀ l := by
        have k₁ : t ≤ Real.sqrt t := Real.le_sqrt_of_sq_le ((sq t).trans_le (mul_le_of_le_one_left ht₀ ht₁))
        have k₂ := RadiusGrowth.sqrt_spacing_mul_le (S := C.toScales) (by have := S.A.hL; omega) S.hΦ.valid.ρ₀_nonneg S.hΦ.valid.growth₀ hln
        rw [← ht] at k₂
        exact ((mul_le_mul_of_nonneg_right k₁ (S.hΦ.valid.ρ₀_nonneg _)).trans k₂).trans (mul_le_of_le_one_left (S.hΦ.valid.ρ₀_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num)))
      rw [he, siteRadius, ite_eq_left hxr, one_mul, ← hl]
      refine (unitNorm_mul_unit_le ht₀ ht₁).trans ((mul_le_mul_of_nonneg_left h ht₀).trans ?_)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs hcb
    · rw [S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hxr, ← hl] at h
      refine h.trans (le_of_eq ?_)
      rw [Label.AreSmallOld.layerProfile, S.A.h𝒳.sc_chainNewSeq_of_notMem S.A.hL hxr, siteRadius, ite_eq_right hxr]

end OperationFamily

end CoreLean.WilsonLoop

end
