module

public import CoreLean.WilsonLoop.Core.ComplexGroupSegment
public import CoreLean.WilsonLoop.Core.OperationReading
public import CoreLean.WilsonLoop.Core.RelicLayer
public import CoreLean.WilsonLoop.Core.StepTurnRadii
public import CoreLean.WilsonLoop.Core.TreatedCoupling

/-!
# The rotation of a reading and its anchors

Core, `def:term-pieces`(iii), `eq:rotation-bound`, `eq:anchor-rotation`, `lem:component-rotation`: the rotation `tκg` with which the terms of the old action read the third configuration is admissible for them.

* `OperationFamily.argGauge_anchor`: the gauge of the argument is `1` at the anchors of the relic regions.
* `forSmall_readRotation`: **the rotation `tκg` has the bounds of the scale `n` near every member**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Label Lattices SeqDom SequenceIndex SequenceAverages RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- The constant of the anchors is at most one. -/
theorem CubeSystem.anchorConst_le_one (C : CubeSystem) : C.anchorConst ≤ 1 := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have h₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ hL
  rw [CubeSystem.anchorConst]
  exact inv_le_one_of_one_le₀ (by linarith only [h₁])

/-- The radii of the rotations and of the anchors are positive and at most one for small couplings. -/
theorem forSmall_roomRadii (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ (∀ i, 0 < S.Φ.c.rotationRadius i ∧ S.Φ.c.rotationRadius i ≤ 1) ∧ ∀ i ≤ n, 0 < C.anchorConst * S.Φ.c.collection.ρ₂ i ∧ C.anchorConst * S.Φ.c.collection.ρ₂ i ≤ 1 := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hp₀ : 0 < T.p₀ := by linarith only [h₁]
  have hq₀ : 0 ≤ T.q₀ := by linarith only [h₁, h₂]
  have hcρ : 0 < K.cρ := K.hcθ.2.2
  have G₁ : ForSmall T fun a C ↦ 4 ≤ C.L → ∀ i, 0 < a.turnRadius C.k K.cθ i ∧ a.turnRadius C.k K.cθ i ≤ 1 := by
    obtain ⟨γ₅, k₀, k₁, H⟩ := exists_gamma_turn T hp₀ hq₀ (cR := 1) (C₁ := 0) (C₂ := 0) (C₃ := 0) (τ := 1) K.hcθ.1 K.hcθ.2.1 one_pos le_rfl le_rfl le_rfl one_pos
    exact ⟨γ₅, k₀, k₁, fun γ hγ hγ' {a C} ha hL i ↦ ⟨((H γ hγ hγ' ha hL).1 i).1, ((H γ hγ hγ' ha hL).1 i).2.1⟩⟩
  refine (G₁.and (forSmall_basic T hp₀ hq₀ h₃ (inv_pos.2 hcρ) 1)).mono fun a C ⟨g₁, hpos, hsm, _, _, _⟩ n S _ _ _ ↦ ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
  · have hL : 4 ≤ C.L := by
      rw [S.hCL]
      exact (by norm_num : 4 ≤ 28).trans B.hL
    rw [(S.hturn i).1]
    exact g₁ hL i
  · have hik : i ≤ C.k := hi.trans S.ℓ.ord_le
    have hα : 0 < a.α₀ i := (hpos i hik).2.2.2.2.1
    have hf₀ : 0 < f := one_pos.trans_le hf
    have h₄ : a.α₀ i / f ≤ K.cρ⁻¹ := (div_le_self hα.le hf).trans (hsm i hik).2.2.2.1
    have h₅ : K.cρ * (a.α₀ i / f) ≤ 1 := (mul_le_mul_of_nonneg_left h₄ hcρ.le).trans_eq (mul_inv_cancel₀ hcρ.ne')
    have h₆ : 0 < K.cρ * (a.α₀ i / f) := mul_pos hcρ (div_pos hα hf₀)
    rw [S.hanchor i hik]
    exact ⟨mul_pos C.anchorConst_pos h₆, (mul_le_mul C.anchorConst_le_one h₅ h₆.le zero_le_one).trans_eq (one_mul 1)⟩

namespace OperationFamily

variable (S : OperationFamily G K T f c ϖ a C n)

/-- **The transports to the determining set are `1` at the anchors** of the relic regions, for every configuration (Core, `eq:argument-gauge`). -/
theorem blockChainTransport_anchor (W : Config N C.size) {q : ℕ × Finset (Site C.size)} (hq : q ∈ S.ℓ.relics) {x : Site C.size} (hx : x ∈ C.relicAnchors q) : RetainedSmallField.blockChainTransport S.ℓ.toDomainSeq.toSeqDom (W.cast S.ℓ.toDomainSeq.size_eq_N0) (x.cast S.ℓ.toDomainSeq.size_eq_N0) = 1 := by
  have hqk : q.1 ≤ C.k := S.ℓ.relic_scale_le_k hq
  obtain ⟨-, hlay⟩ : x ∈ S.ℓ.Ω q.1 ∧ x ∉ S.ℓ.Ω (q.1 + 1) := S.t.1.formation.anchor_layer hq hx
  obtain ⟨y, hy⟩ : x ∈ Set.range (C.cells q.1 hqk).centre := by
    have h := hx
    rw [CubeSystem.relicAnchors, dite_eq_left hqk] at h
    exact (mem_filter.1 h).2.1
  have hsc : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ q.1 := by
    by_contra h
    exact hlay (S.ℓ.le_sc_iff.1 (not_le.1 h))
  subst hy
  obtain ⟨p, hp⟩ : ∃ p : BPt S.ℓ.toDomainSeq.toSeqDom, p = RetainedGauge.determiningBlockOfFine S.ℓ.toDomainSeq.toSeqDom (((C.cells q.1 hqk).centre y).cast S.ℓ.toDomainSeq.size_eq_N0) := ⟨_, rfl⟩
  have hc : (C.cells p.val.1 p.2.1).centre (S.ℓ.toDomainSeq.bptSite p) = (C.cells q.1 hqk).centre y := by
    rw [hp]
    exact S.ℓ.toDomainSeq.centre_bptSite_determiningBlockOfFine hqk y hsc
  have he : crd S.ℓ.toDomainSeq.toSeqDom 0 p.val.2 = ((C.cells q.1 hqk).centre y).cast S.ℓ.toDomainSeq.size_eq_N0 := by
    rw [← S.ℓ.toDomainSeq.emb_centre_bptSite p, hc]
    exact S.ℓ.toDomainSeq.crd_zero_emb _
  change RetainedSmallField.blockChainTransport S.ℓ.toDomainSeq.toSeqDom _ (((C.cells q.1 hqk).centre y).cast S.ℓ.toDomainSeq.size_eq_N0) = 1
  rw [← he]
  exact RetainedSmallField.blockChainTransport_det_one _ _ p

/-- **The gauge of the argument is `1` at the anchors** of the relic regions, which are points of the determining set (Core, `eq:argument-gauge`). -/
theorem argGauge_anchor (z : ℂ) {q : ℕ × Finset (Site C.size)} (hq : q ∈ S.ℓ.relics) {x : Site C.size} (hx : x ∈ C.relicAnchors q) : S.argGauge z x = 1 :=
  S.blockChainTransport_anchor (S.v z).F.pairConfig hq hx

/-- The room at a site is at most the radius of its layer. -/
theorem room_le_layer {x : Site C.size} {i : ℕ} (h₁ : 1 ≤ i) (hi : i ≤ n) (hx : x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) (hx' : x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1)) : S.room x ≤ S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) := by
  have e : max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x) = i := by
    have k₁ : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ i := by
      rcases hi.lt_or_eq with hlt | rfl
      · rw [Label.rotationLayers, ite_eq_left (Nat.succ_le_of_lt hlt)] at hx'
        by_contra h
        exact hx' (S.ℓ.le_sc_iff.1 (not_le.1 h))
      · exact S.ℓ.sc_le x
    rcases hx with hx | rfl
    · rw [Label.rotationLayers, ite_eq_left hi] at hx
      have k₂ : i ≤ S.ℓ.toDomainSeq.toDomSeq.sc x := S.ℓ.le_sc_iff.2 hx
      omega
    · omega
  have h : S.room x ≤ S.Φ.c.rotationRadius (max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)) * 2⁻¹ ^ (n - max 1 (S.ℓ.toDomainSeq.toDomSeq.sc x)) := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  rwa [e] at h

/-- The room at an anchor is at most the radius of the anchor. -/
theorem room_le_anchor {x : Site C.size} {q : ℕ × Finset (Site C.size)} (hq : q ∈ S.ℓ.relics) (hx : x ∈ C.relicAnchors q) : S.room x ≤ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q, Finset.mem_filter.2 ⟨hq, hx⟩, rfl⟩))

end OperationFamily

/-- **The rotation of a reading** (Core, `def:term-pieces`(iii), `eq:rotation-bound`, `eq:anchor-rotation`): let the transformation `t` be close to that of the argument at the members of the segment, within a small part of the room. Then near every member the product of `t` and of the rotation `κg` has values in `G^c`, the bound of a rotation of the scale `n` on the reading set, and the bounds at the anchors; it is `1` off the support of the label. -/
theorem forSmall_readRotation [ConnectedSpace G.carrier] (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ C n} S ↦ S.HasThirdField →
    ∀ (g : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (η : ℂ → ScaleForms N C.size), S.IsArgumentRotation g η →
    ∀ w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) → (∀ᶠ x : ℝ in 𝓝 0, ∀ y, w x y ∈ G.carrier) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearArgument (1 / 64) (y * Complex.I) x (w (y * Complex.I) x)) →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, (S.readGauge w z * S.rotation g z) x ∈ G.complexified ∧ (x ∉ S.A.readSites ∩ S.ℓ.support → (S.readGauge w z * S.rotation g z) x = 1) ∧
      (∀ i, 1 ≤ i → i ≤ n → (x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) → x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1) → AdBound ((S.readGauge w z * S.rotation g z) x) (1 + S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i))) ∧
      ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound ((S.readGauge w z * S.rotation g z) x) (C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1)) := by
  refine ((forSmall_roomRadii B).and (OperationFamily.forSmall_argGauge B)).mono ?_
  intro K T f c ϖ a C n S ⟨⟨hθ, hA⟩, hgau⟩ hthird g η hg w hwa hwr hw y hy
  have hgau := hgau hthird
  have hθa (i : ℕ) : 0 < S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) ∧ S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) ≤ 1 :=
    ⟨mul_pos (hθ i).1 (by positivity), (mul_le_mul (hθ i).2 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one).trans_eq (one_mul 1)⟩
  have hAa (q : ℕ × Finset (Site C.size)) (hq : q ∈ S.ℓ.relics) : 0 < C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) ∧ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) ≤ 1 :=
    ⟨mul_pos (hA q.1 (S.ℓ.relic_scale q hq).2).1 (by positivity), (mul_le_mul (hA q.1 (S.ℓ.relic_scale q hq).2).2 (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity) zero_le_one).trans_eq (one_mul 1)⟩
  refine eventually_all.2 fun x ↦ ?_
  by_cases hx : x ∈ S.A.readSites ∩ S.ℓ.support
  swap
  · -- off the reading set the rotation is `1`
    refine .of_forall fun z ↦ ?_
    have e₁ : S.readGauge w z x = 1 := ite_eq_right hx
    have e₂ : S.rotation g z x = 1 := ite_eq_right fun h ↦ hx (Finset.mem_sdiff.1 h).1
    have e : (S.readGauge w z * S.rotation g z) x = 1 := by rw [Pi.mul_apply, e₁, e₂, mul_one]
    rw [e]
    exact ⟨one_mem _, fun _ ↦ rfl, fun i _ _ _ _ ↦ adBound_one (le_add_of_nonneg_right (hθa i).1.le), fun q hq _ ↦ anchorBound_one (hAa q hq).1.le⟩
  have e₁ (z : ℂ) : S.readGauge w z x = w z x := cutRot_of_mem hx
  -- the product is holomorphic along the segment and real at the real members
  have hRa : ∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ ((S.readGauge w z * S.rotation g z) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := fun y hy ↦ by
    by_cases hxr : x ∈ S.ξ.region
    · refine (hwa y hy x).congr (.of_forall fun z ↦ ?_)
      have e₂ : S.rotation g z x = 1 := ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hxr
      have e : (S.readGauge w z * S.rotation g z) x = w z x := by rw [Pi.mul_apply, e₁, e₂, mul_one]
      exact (congrArg Units.val e).symm
    · have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨hx, hxr⟩
      refine ((hwa y hy x).mul (((hgau x hxg).1 y hy).mul ((hg.analytic y hy).1 x))).congr (.of_forall fun z ↦ ?_)
      have e₂ : S.rotation g z x = S.argGauge z x * g z x := cutRot_of_mem hxg
      have e : (S.readGauge w z * S.rotation g z) x = w z x * (S.argGauge z x * g z x) := by rw [Pi.mul_apply, e₁, e₂]
      exact ((congrArg Units.val e).trans ((Units.val_mul _ _).trans (congrArg (fun A : Matrix (Fin N) (Fin N) ℂ ↦ (w z x : Matrix (Fin N) (Fin N) ℂ) * A) (Units.val_mul _ _)))).symm
  have hRr : ∀ᶠ r : ℝ in 𝓝 0, (S.readGauge w r * S.rotation g r) x ∈ G.carrier := by
    by_cases hxr : x ∈ S.ξ.region
    · filter_upwards [hwr] with r h₁
      have e₂ : S.rotation g r x = 1 := ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hxr
      rw [Pi.mul_apply, e₁, e₂, mul_one]
      exact h₁ x
    · have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨hx, hxr⟩
      filter_upwards [hwr, (hgau x hxg).2.1, hg.real] with r h₁ h₂ h₃
      have e₂ : S.rotation g r x = S.argGauge r x * g r x := cutRot_of_mem hxg
      rw [Pi.mul_apply, e₁, e₂]
      exact mul_mem (h₁ x) (mul_mem h₂ (h₃.1 x))
  have hc : ContinuousAt (fun z ↦ ((S.readGauge w z * S.rotation g z) x : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := (hRa y hy).continuousAt
  have hc' : ContinuousAt (fun z ↦ ((((S.readGauge w z * S.rotation g z) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ((y : ℂ) * Complex.I) := ContinuousAt.coe_units_inv (f := fun z ↦ (S.readGauge w z * S.rotation g z) x) hc
  have hnear : S.IsNearArgument (1 / 64) (y * Complex.I) x (w (y * Complex.I) x) := hw y hy x hx
  -- the bounds at the member, with a little room
  have hlayer (i : ℕ) (h₁ : 1 ≤ i) (hi : i ≤ n) (hxi : x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) (hxi' : x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1)) :
      AdBound ((S.readGauge w (y * Complex.I) * S.rotation g (y * Complex.I)) x) (1 + 493 / 512 * (S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i))) := by
    have hroom : S.room x ≤ S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) := S.room_le_layer h₁ hi hxi hxi'
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i) := ⟨_, rfl⟩
    have ht₀ : 0 < t := ht ▸ (hθa i).1
    have ht₁ : t ≤ 1 := ht ▸ (hθa i).2
    have hsq : t * t ≤ t := mul_le_of_le_one_left ht₀.le ht₁
    have hr : 1 / 64 * S.room x ≤ 1 / 64 * t := mul_le_mul_of_nonneg_left (ht ▸ hroom) (by norm_num)
    have hnum : 2 * (1 / 64 * t) + (1 / 64 * t) ^ 2 ≤ 3 / 64 * t := by
      rw [pow_two]
      linarith only [hsq, ht₀]
    rw [← ht]
    by_cases hxr : x ∈ S.ξ.region
    · have e₂ : S.rotation g (y * Complex.I) x = 1 := ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hxr
      rw [Pi.mul_apply, e₁, e₂, mul_one]
      exact (((hnear.inner hxr).mono hr).adBound hnum (by positivity)).mono (by linarith only [ht₀])
    · have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨hx, hxr⟩
      have e₂ : S.rotation g (y * Complex.I) x = S.argGauge (y * Complex.I) x * g (y * Complex.I) x := cutRot_of_mem hxg
      have h₂ : AdBound (w (y * Complex.I) x * S.argGauge (y * Complex.I) x) (1 + 3 / 64 * t) := ((hnear.outer hxr).mono hr).adBound hnum (by positivity)
      have h₃ : AdBound (g (y * Complex.I) x) (1 + 7 / 8 * S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i)) := (hg.rotation y hy x hxg).2 i h₁ hi hxi hxi'
      rw [mul_assoc, ← ht] at h₃
      rw [Pi.mul_apply, e₁, e₂, ← mul_assoc]
      refine (h₂.mul (by positivity) (by positivity) h₃).mono ?_
      linarith only [hsq, ht₀]
  have hanch (q : ℕ × Finset (Site C.size)) (hq : q ∈ S.ℓ.relics) (hxq : x ∈ C.relicAnchors q) :
      AnchorBound ((S.readGauge w (y * Complex.I) * S.rotation g (y * Complex.I)) x) (463 / 512 * (C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1))) := by
    have hroom : S.room x ≤ C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) := S.room_le_anchor hq hxq
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) := ⟨_, rfl⟩
    have ht₀ : 0 < t := ht ▸ (hAa q hq).1
    have ht₁ : t ≤ 1 := ht ▸ (hAa q hq).2
    have hsq : t * t ≤ t := mul_le_of_le_one_left ht₀.le ht₁
    have h₂ : AnchorBound (w (y * Complex.I) x) (1 / 64 * t) := (hnear.anchor q hq hxq).mono (mul_le_mul_of_nonneg_left (ht ▸ hroom) (by norm_num))
    rw [← ht]
    by_cases hxr : x ∈ S.ξ.region
    · have e₂ : S.rotation g (y * Complex.I) x = 1 := ite_eq_right fun h ↦ (Finset.mem_sdiff.1 h).2 hxr
      rw [Pi.mul_apply, e₁, e₂, mul_one]
      exact h₂.mono (by linarith only [ht₀])
    · have hxg : x ∈ S.gaugeSites := Finset.mem_sdiff.2 ⟨hx, hxr⟩
      have e₂ : S.rotation g (y * Complex.I) x = S.argGauge (y * Complex.I) x * g (y * Complex.I) x := cutRot_of_mem hxg
      have h₃ : AnchorBound (g (y * Complex.I) x) (7 / 8 * (C.anchorConst * S.Φ.c.collection.ρ₂ q.1) * 2⁻¹ ^ (n - q.1)) := hg.anchor y hy q hq x hxq hx hxr
      rw [mul_assoc, ← ht] at h₃
      rw [Pi.mul_apply, e₁, e₂, S.argGauge_anchor _ hq hxq, one_mul]
      exact (h₂.mul h₃).mono (by linarith only [hsq, ht₀])
  -- the bounds near the member
  have hev₁ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ i ∈ Finset.Icc 1 n, (x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) → x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1) → AdBound ((S.readGauge w z * S.rotation g z) x) (1 + S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i)) :=
    (eventually_all_finset _).2 fun i hi ↦ by
      obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 hi
      by_cases hxi : (x ∈ S.ℓ.rotationLayers n S.ℓ.ord_le i ∨ i = 1) ∧ x ∉ S.ℓ.rotationLayers n S.ℓ.ord_le (i + 1)
      · have ht₀ := (hθa i).1
        exact (eventually_adBound hc hc' (by positivity) (by linarith only [ht₀]) (hlayer i h₁ h₂ hxi.1 hxi.2)).mono fun z hz _ _ ↦ hz
      · exact .of_forall fun z k₁ k₂ ↦ (hxi ⟨k₁, k₂⟩).elim
  have hev₂ : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ q ∈ S.ℓ.relics, x ∈ C.relicAnchors q → AnchorBound ((S.readGauge w z * S.rotation g z) x) (C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1)) :=
    (eventually_all_finset _).2 fun q hq ↦ by
      by_cases hxq : x ∈ C.relicAnchors q
      · have ht₀ := (hAa q hq).1
        have h := hanch q hq hxq
        have hlt : 463 / 512 * (C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1)) < C.anchorConst * S.Φ.c.collection.ρ₂ q.1 * 2⁻¹ ^ (n - q.1) := by linarith only [ht₀]
        filter_upwards [(hc.sub continuousAt_const).norm.eventually_lt continuousAt_const (h.1.trans_lt hlt), (hc'.sub continuousAt_const).norm.eventually_lt continuousAt_const (h.2.trans_lt hlt)] with z h₁ h₂ _
        exact ⟨h₁.le, h₂.le⟩
      · exact .of_forall fun z k ↦ (hxq k).elim
  filter_upwards [eventually_mem_complexified_of_real hRa hRr y hy, hev₁, hev₂] with z h₁ h₂ h₃
  exact ⟨h₁, fun h ↦ (h hx).elim, fun i k₁ k₂ k₃ k₄ ↦ h₂ i (Finset.mem_Icc.2 ⟨k₁, k₂⟩) k₃ k₄, h₃⟩

end CoreLean.WilsonLoop

end
