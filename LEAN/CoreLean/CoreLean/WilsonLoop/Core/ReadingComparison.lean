module

public import CoreLean.WilsonLoop.Core.ContinuedCentre
public import CoreLean.WilsonLoop.Core.OuterGaugeOutside
public import CoreLean.WilsonLoop.Core.OuterOperationForm

/-!
# The comparison of the third configuration with the argument on the reading set

Core, `prop:chain-excess`, `lem:argument-gauge`, `lem:third-gauge-regular`.

* `forSmall_readingComparison`: the comparison exists with any constant, for small couplings.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

theorem OperationFamily.siteRadius_nonneg (S : OperationFamily G K T f c ϖ a C n) (x : Site C.size) : 0 ≤ S.siteRadius x := by
  rw [OperationFamily.siteRadius]
  refine mul_nonneg ?_ (S.hΦ.valid.ρ₀_nonneg _)
  split_ifs
  · exact zero_le_one
  · positivity

/-- The radius at a site is at most the radius of its layer. -/
theorem OperationFamily.siteRadius_le (S : OperationFamily G K T f c ϖ a C n) (x : Site C.size) : S.siteRadius x ≤ S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := by
  rw [OperationFamily.siteRadius]
  refine mul_le_of_le_one_left (S.hΦ.valid.ρ₀_nonneg _) ?_
  split_ifs
  · exact le_rfl
  · exact pow_le_one₀ (by norm_num) (by norm_num)

/-- **The comparison on the reading set** (Core, `prop:chain-excess`, `lem:argument-gauge`(ii)): the form of the centre is small in the units of the layers. In the layer `0` the gauge of the argument is `1`, hence there the gauge transformation is close to one. -/
theorem forSmall_readingComparison [ConnectedSpace G.carrier] (B : OperationBase G) {κ : OperationConstants G B → ℝ} (hκ : ∀ K, 0 < κ K) (hκb : OperationConstants.IsBoundaryFree κ) :
    ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField →
      ∃ (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔥 : Form1 N C.size), S.IsReadingComparison g 𝔥 (κ K) := by
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : OperationConstants G B → ℝ, ∀ K, κ₁ K = min (κ K) 1 / 4 := ⟨_, fun _ ↦ rfl⟩
  have hκ₁₀ (K : OperationConstants G B) : 0 < κ₁ K := by
    rw [hκ₁]
    exact div_pos (lt_min (hκ K) one_pos) (by norm_num)
  have hκ₁b : OperationConstants.IsBoundaryFree κ₁ := fun K ↦ by rw [hκ₁, hκ₁, hκb K]
  obtain ⟨ϑ₁, hϑ₁, hform⟩ := forSmall_centreForm B hκ₁₀ hκ₁b
  obtain ⟨ϑ₂, hϑ₂, hcentres⟩ := forSmall_outerCentres B (ϑ := fun _ ↦ 1) fun _ ↦ one_pos
  refine ⟨fun K ↦ min (ϑ₁ K) (ϑ₂ K), fun K ↦ lt_min (hϑ₁ K) (hϑ₂ K), ((hform.and hcentres).and (((forSmall_outerGaugeRadius_point B hκ₁₀ hκ₁b).and ((forSmall_isPoint_centre B).and (forSmall_hasSource B))).and (forSmall_regNumber B (δ := fun K ↦ K.ϖ₀) fun K ↦ K.hϖ₀))).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨hform, hcen⟩, ⟨hgau, hpt, hsou⟩, hreg⟩ hfirst hcomp hthird
  obtain ⟨L⟩ := hthird.nonempty_thirdLink
  obtain ⟨g, 𝔥, hg₁, h𝔥, heq, hbd, hgk⟩ := hform (hfirst.mono (min_le_left _ _)) hcomp L
  obtain ⟨-, -, -, -, -, -, B₃, -, -, -, -, -, -, -, -, -, -, -, cuni, ccol, cax, crc, -⟩ := hcen (hfirst.mono (min_le_right _ _)) L
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hk : 4 * κ₁ K ≤ κ K ∧ κ₁ K ≤ 1 / 4 := by
    rw [hκ₁]
    exact ⟨by linarith only [min_le_left (κ K) 1], by linarith only [min_le_right (κ K) 1]⟩
  have hk₀ : 0 < κ₁ K := hκ₁₀ K
  have hR (x : Site C.size) : 0 ≤ S.siteRadius x := S.siteRadius_nonneg x
  have hR₁ (x : Site C.size) : S.siteRadius x ≤ 1 := by
    refine (S.siteRadius_le x).trans ?_
    have h := hreg (S.ℓ.toDomainSeq.toDomSeq.sc x)
    have e : S.Φ.ρ.reg (S.ℓ.toDomainSeq.toDomSeq.sc x) = ϖ * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) := by
      rw [S.hρ]
      rfl
    have h' : K.ϖ₀ * S.Φ.ρ.ρ₀ (S.ℓ.toDomainSeq.toDomSeq.sc x) ≤ K.ϖ₀ * 1 := by
      rw [mul_one]
      refine (mul_le_mul_of_nonneg_right S.hϖ (S.hΦ.valid.ρ₀_nonneg _)).trans ?_
      rw [← e]
      exact h
    exact le_of_mul_le_mul_left h' K.hϖ₀
  refine ⟨g, 𝔥, hg₁, h𝔥, heq, fun x hx z hz ↦ ?_, fun x hx hx₁ ↦ ?_⟩
  · have hsc : S.common.toDomSeq.sc x = S.ℓ.toDomainSeq.toDomSeq.sc x := by
      have h := (hg.outerReadingUnits (Finset.Subset.refl S.A.Y₁) hx).1
      rw [← hD₁] at h
      exact h
    have h := (hbd x hx).1 z (hz.trans (Nat.one_le_pow _ _ C.L_pos))
    have e : S.common.spacingAt x = C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x) := by rw [← hsc]; rfl
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hk.1, hk₀]) (hR x))
  · have hxr : x ∉ S.ξ.region := fun h ↦ hx₁ (S.ℓ.le_sc_iff.1 (S.one_le.trans (oldOrder_le_sc hx h)))
    obtain ⟨b, hb, hgb, -, -, -, hbR⟩ := hgk x hx
    have hbR' : ‖(b : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ₁ K * S.siteRadius x := hbR hxr
    have h : AnchorBound ((L.toSecondLink.centreValues.k₂ x)⁻¹ * L.toSecondLink.centreValues.argGauge x) (κ₁ K * S.siteRadius x) :=
      hgau L.toSecondLink L.toSecondLink.centreValues (hpt hcomp L.toSecondLink) (hsou L.toSecondLink).2 B₃ cuni ccol cax crc x hx hxr
    have e : L.toSecondLink.centreValues.argGauge x = 1 := by
      refine GridMaps.blockChainTransport_eq_one_of_not_mem S.ℓ.toDomainSeq.toSeqDom (S.ℓ.toDomainSeq.toSeqDom.Ω 1) (fun j hj ↦ ?_) _ _ ?_
      · exact S.ℓ.toDomainSeq.toSeqDom.Ω_anti hj
      · exact fun h' ↦ hx₁ ((DomainSeq.ef_cast_mem_toTorus_iff (D := S.ℓ.toDomainSeq) (Y := S.ℓ.Ω 1) (x := x)).1 h')
    rw [e, mul_one] at h
    have hk₂ : ‖(L.kc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ₁ K * S.siteRadius x := by
      have h' := h.2
      rw [inv_inv] at h'
      exact h'
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = κ₁ K * S.siteRadius x := ⟨_, rfl⟩
    rw [← hε] at hbR' hk₂
    have hε₀ : 0 ≤ ε := by rw [hε]; exact mul_nonneg hk₀.le (hR x)
    have hε₁ : ε ≤ 1 := by
      rw [hε]
      exact (mul_le_of_le_one_right hk₀.le (hR₁ x)).trans (hk.2.trans (by norm_num))
    have e₂ : (g x : Matrix (Fin N) (Fin N) ℂ) - 1 = ((b : Matrix (Fin N) (Fin N) ℂ) - 1) * ((L.kc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1) + ((b : Matrix (Fin N) (Fin N) ℂ) - 1) + ((L.kc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1) := by
      rw [hgb, Units.val_mul]
      noncomm_ring
    have h₃ : ‖((b : Matrix (Fin N) (Fin N) ℂ) - 1) * ((L.kc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1)‖ ≤ ε * 1 := (norm_mul_le _ _).trans (mul_le_mul hbR' (hk₂.trans hε₁) (norm_nonneg _) hε₀)
    have h₄ : 4 * ε ≤ κ K * S.siteRadius x := by
      rw [hε, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk.1 (hR x)
    rw [e₂]
    refine (norm_add_le _ _).trans ?_
    have h₅ := norm_add_le (((b : Matrix (Fin N) (Fin N) ℂ) - 1) * ((L.kc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1)) ((b : Matrix (Fin N) (Fin N) ℂ) - 1)
    linarith only [h₃, h₄, h₅, hbR', hk₂, hε₀]

end CoreLean.WilsonLoop

end
