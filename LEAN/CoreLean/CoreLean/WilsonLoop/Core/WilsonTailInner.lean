module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.OldRegionAction
public import CoreLean.WilsonLoop.Core.WilsonTailInnerBonds

/-!
# The inner action of the label — `lem:wilson-tail`(1)

## Main statements

* `StepNumbers.IsAdmissible.depth_mul_le_inv_sq` absorbs the coupling decrements.
* `MinimiserConstants.exists_norm_wilsonInner_layer_sub_le` estimates the first bracket for
  plaquettes below a given layer, `Label.IsSmallOld.norm_wilsonInner_le_of_layer_decay` sums such
  bounds, for arbitrary configurations, and `MinimiserConstants.exists_norm_wilsonInner_sub_le` is
  the estimate of the first bracket.

## Implementation notes

Use a single comparison on the inner plaquettes outside the old region. Inside, compare
one layer at a time so the decay across the layers pays for the increase in their size.

## References

Core, `lem:wilson-tail`(1), `lem:treated-coupling`, `eq:cascade-factor-bounds`,
`eq:layer-condition`, `lem:distance`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {C : CubeSystem} {s : StepNumbers} {T : ThresholdData} {n : ℕ} {β : ℝ}

/-- **Small coupling outside the old region** (Core, `lem:wilson-tail`(1)). Use
`eq:cascade-factor-bounds` at order `n` and the cubic term of the exponential. The
hypothesis `hdepth` is the field `AdmissibleConstants.CascadeFactorBounds.sqrt_depth_le` at
`l = n`. The other two bounds of the structure are not needed. -/
theorem StepNumbers.IsAdmissible.depth_mul_le_inv_sq (hs : s.IsAdmissible T C)
    (hn : n ≤ C.k) {d : ℕ} (hd : 1 ≤ d)
    (hdepth : (1 + T.β₀) * Real.sqrt d ≤ Real.log (s.ĝ n ^ (-2 : ℤ)))
    (hβ : 0 ≤ β) (hγ : T.γ ≤ Real.exp (-(9 * β))) :
    (d + 1 : ℝ) * β ≤ (s.g n ^ 2)⁻¹ := by
  have hp := hs.ĝ_pos n hn
  have hg := hp.trans_le (hs.ĝ_le_g n hn)
  let x := Real.log (s.ĝ n ^ 2)⁻¹
  have hx : 18 * β ≤ x := by
    have h := Real.log_le_log hp ((hs.ĝ_le n hn).trans hγ)
    rw [Real.log_exp] at h
    unfold x
    rw [Real.log_inv, Real.log_pow]
    push_cast
    linarith
  have hd' : Real.sqrt d ≤ x := by
    refine (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_add_of_nonneg_right
      T.β₀_pos.le)).trans ?_
    simpa [x] using hdepth
  have hd₂ : (d : ℝ) ≤ x ^ 2 :=
    (Real.sq_sqrt (Nat.cast_nonneg d)).symm.le.trans (by gcongr)
  have h : (d + 1 : ℝ) * β * (3 / 2) ≤ (s.ĝ n ^ 2)⁻¹ := by
    calc _ ≤ 2 * x ^ 2 * β * (3 / 2) := by
            have : (1 : ℝ) ≤ d := by exact_mod_cast hd
            gcongr
            linarith
         _ ≤ x ^ 3 / (Nat.factorial 3 : ℝ) := by
            norm_num [Nat.factorial]
            nlinarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
         _ ≤ Real.exp x := Real.pow_div_factorial_le_exp x
            ((Real.sqrt_nonneg _).trans hd') 3
         _ = _ := Real.exp_log (by positivity)
  have hsq : s.g n ^ 2 ≤ 3 / 2 * s.ĝ n ^ 2 := by
    refine (pow_le_pow_left₀ hg.le (hs.g_le_ĝ n hn) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  rw [← one_div, le_div_iff₀ (by positivity)] at h ⊢
  refine (mul_le_mul_of_nonneg_left hsq (by positivity)).trans ?_
  rwa [← mul_assoc _ (3 / 2 : ℝ)]

variable {N : ℕ} {G : GaugeGroup N}

namespace Label

variable {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {φ : ℕ → Site C.size → ℝ}

/-- **Summing the first bracket** (Core, `lem:wilson-tail`(1)). In `H`, the lower layer
`k` controls the counting measure and the upper layer `i` controls the decay. -/
theorem IsSmallOld.norm_wilsonInner_le_of_layer_bounds (hX : ℓ.IsSmallOld P X)
    (hsep : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) (hs : s.IsAdmissible T C)
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β)
    (hdepth : (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)))
    (hγ : T.γ ≤ Real.exp (-(9 * β))) {U U' : Config N C.size}
    {j : Site C.size → ℕ} (hj : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ ℓ.toDomainSeq.toDomSeq.sc x) {A : ℝ} (hA : 0 ≤ A)
    (H : ∀ (w : Site C.size × Fin 4 × Fin 4 → ℝ) (Y : Finset (Site C.size))
      (k : Site C.size → ℕ) (i : ℕ) (w₀ : ℝ), 0 ≤ w₀ →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → ℓ.wilsonInnerWeight X p = 1 ∧ p.1 ∈ Y ∧
        k p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 ∧ ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ i ∧
        0 ≤ w p ∧ w p ≤ w₀) →
      ‖plaquetteAction w U - plaquetteAction w U'‖ ≤
        A * ((∑ x ∈ Y, (C.spacing 0 / C.spacing (k x)) ^ 4) *
          oldLayerDecay C.L (P.oldOrder n) i * w₀)) :
    ‖plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U -
      plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U'‖ ≤
      A * (2 + treatedCouplingConst C.L) * ((s.g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
        P.depth * (s.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) := by
  classical
  let O := ℓ.oldNbhd X (P.oldOrder n) 0
  let f := invCouplingSq s.g φ n
  let old := (O : Set (Site C.size)).indicator f
  let w := (fun p ↦ f p.1) * ℓ.wilsonInnerWeight X
  let rem := w - fun p ↦ old p.1
  have hf (x) : 0 ≤ f x := by
    obtain ⟨hx, hx'⟩ := mem_sdiff.1 (ℓ.toDomainSeq.mem_sdiff_sc x)
    have h := invCouplingSq_mem_uIcc_of_mem_layer hsep hφ s.g (ℓ.sc_le x) hx hx'
    exact le_trans (le_min (by positivity) (by positivity)) h.1
  have hout : ‖plaquetteAction rem U - plaquetteAction rem U'‖ ≤
      A * 2 * ((s.g n ^ 2)⁻¹ * ℓ.wilsonCount P X j) := by
    refine (H rem (ℓ.componentNbhd X 1 \ O) j n (2 * (s.g n ^ 2)⁻¹)
      (by positivity) ?_).trans_eq ?_
    · intro p hp hne
      have ho : p.1 ∉ O := by
        intro h
        exact hne (by simp [rem, w, old, hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd hp h, h])
      have he : rem p = f p.1 * ℓ.wilsonInnerWeight X p := by simp [rem, w, old, ho]
      have hi : ℓ.wilsonInnerWeight X p ≠ 0 := fun h ↦ hne (by rw [he, h, mul_zero])
      have hx : p.1 ∈ (C.pi n ℓ.ord_le).unionSites X := by_contra fun h ↦
        hi (wilsonInnerWeight_eq_zero_of_notMem (mem_plaqCorners_self ..) h)
      have hw : ℓ.wilsonInnerWeight X p = 1 := by
        unfold wilsonInnerWeight
        exact ite_eq_left (by_contra fun h ↦ hi (ite_eq_right h))
      rw [he, hw, mul_one]
      refine ⟨rfl, mem_sdiff.2 ⟨ℓ.unionSites_subset_componentNbhd X hx, ho⟩, hj _ hx,
        ℓ.sc_le _, hf _, ?_⟩
      have hb := (abs_nonneg _).trans (hβ n hX.oldOrder_lt.le le_rfl)
      have h := (le_abs_self _).trans ((hX.abs_invCouplingSq_sub_le hsep hφ hβ hx ho).trans
        (hs.depth_mul_le_inv_sq ℓ.ord_le P.one_le_depth hdepth hb hγ))
      unfold f
      linarith only [h]
    · rw [oldLayerDecay, Nat.sub_eq_zero_of_le hX.oldOrder_lt.le, wilsonCount]
      simp only [Nat.zero_sub, mul_zero, pow_zero, inv_one]
      ring
  have hin : ‖weightedAction old U - weightedAction old U'‖ ≤
      A * (treatedCouplingConst C.L * P.depth * (s.g n ^ 2)⁻¹ *
        (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) := by
    let v (i : Fin (P.oldOrder n + 1)) := (ℓ.oldLayer P X i : Set (Site C.size)).indicator f
    have he : old = ∑ i, v i := by
      unfold old O
      rw [← hX.biUnion_oldLayer, coe_biUnion]
      simp only [mem_coe]
      rw [Finset.indicator_biUnion (univ : Finset (Fin (P.oldOrder n + 1))) _
        fun i hi l hl hil ↦ disjoint_coe.2
          (pairwiseDisjoint_oldLayer (ℓ := ℓ) (X := X) _ hi hl hil)]
      funext x
      rw [Finset.sum_apply]
    rw [he, weightedAction_sum, weightedAction_sum, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (hX.sum_card_oldLayerPoints_mul_le (s.g n)) hA))
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hw := oldCouplingBound_nonneg (s.g n) P.depth (P.oldOrder n) i
    refine (H (fun p ↦ v i p.1) (ℓ.oldLayer P X i) (fun _ ↦ i) i _ hw ?_).trans ?_
    · intro p hp hne
      have hx : p.1 ∈ ℓ.oldLayer P X i := by_contra fun h ↦ hne (by simp [v, h])
      obtain ⟨ho, hl, hu⟩ := mem_oldLayer.1 hx
      have hc := ℓ.toDomainSeq.mem_sdiff_iff_eq_sc.1 (mem_sdiff.2 ⟨hl, hu⟩)
      rw [show v i p.1 = f p.1 by simp [v, hx]]
      exact ⟨hX.wilsonInnerWeight_eq_one_of_mem_oldNbhd hp ho, hx, hc.le, hc.ge, hf _,
        invCouplingSq_le_oldCouplingBound hsep hφ hs P.one_le_depth hX.isActive.depth_lt.le
          (Nat.le_of_lt_succ i.isLt) hl hu⟩
    · rw [sum_const, nsmul_eq_mul]
      have := oldLayerDecay_nonneg C.L (P.oldOrder n) i
      gcongr
      exact hX.card_oldLayer_mul_le i
  have he (V : Config N C.size) :
      plaquetteAction w V = plaquetteAction rem V + weightedAction old V := by
    rw [weightedAction, show rem = w - (fun p ↦ old p.1) from rfl, plaquetteAction_sub,
      sub_add_cancel]
  change ‖plaquetteAction w U - plaquetteAction w U'‖ ≤ _
  rw [he, he, add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hout hin).trans ?_)
  have hc : 0 ≤ treatedCouplingConst C.L := by unfold treatedCouplingConst; positivity
  have hn : 0 ≤ ℓ.wilsonCount P X j := by unfold wilsonCount; positivity
  rw [show A * (treatedCouplingConst C.L * P.depth * (s.g n ^ 2)⁻¹ *
    (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) =
    A * treatedCouplingConst C.L * (P.depth * (s.g n ^ 2)⁻¹ *
      (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) by ring, mul_add (A * _)]
  gcongr <;> simp [hc]

/-- **Summing the first bracket with the decay of the layers** (Core, `lem:wilson-tail`(1),
`eq:layer-condition`): as `norm_wilsonInner_le_of_layer_bounds`, if the bound in the layer `l` has
the factor `e^{-δ/2 (MR_n/4 + 27M_c(m - l - 2))}`, `m` the old order. For `32 log L ≤ 27 δM_c` it
beats the count and the couplings of the old layers. -/
theorem IsSmallOld.norm_wilsonInner_le_of_layer_decay (hX : ℓ.IsSmallOld P X)
    (hsep : ℓ.Separated) (hφ : ℓ.AreCutoffs φ) (hs : s.IsAdmissible T C)
    (hβ : ∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β)
    (hdepth : (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)))
    (hγ : T.γ ≤ Real.exp (-(9 * β))) {U U' : Config N C.size}
    {j : Site C.size → ℕ} (hj : ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ ℓ.toDomainSeq.toDomSeq.sc x) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) {eMc : ℕ}
    (hδL : 32 * Real.log C.L ≤ 27 * δ * (C.L : ℝ) ^ eMc)
    (H : ∀ (w : Site C.size × Fin 4 × Fin 4 → ℝ) (Y : Finset (Site C.size))
      (k : Site C.size → ℕ) (l : ℕ) (w₀ : ℝ), 0 ≤ w₀ →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → ℓ.wilsonInnerWeight X p = 1 ∧ p.1 ∈ Y ∧
        k p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 ∧ ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ l ∧
        0 ≤ w p ∧ w p ≤ w₀) →
      ‖plaquetteAction w U - plaquetteAction w U'‖ ≤
        A * ((∑ x ∈ Y, (C.spacing 0 / C.spacing (k x)) ^ 4) * w₀) *
          Real.exp (-(δ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ))))) :
    ‖plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U -
      plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U'‖ ≤
      A * (2 + treatedCouplingConst C.L) * ((s.g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
        P.depth * (s.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
          Real.exp (-(δ * C.M * C.R n / 8)) := by
  refine (hX.norm_wilsonInner_le_of_layer_bounds hsep hφ hs hβ hdepth hγ hj
    (A := A * Real.exp (-(δ * C.M * C.R n / 8))) (by positivity)
    fun w Y k l w₀ hw₀ hw ↦ (H w Y k l w₀ hw₀ hw).trans ?_).trans_eq (by ring)
  have hdec : Real.exp (-(δ / 2 * (27 * (C.L : ℝ) ^ eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ)))) ≤
      oldLayerDecay C.L (P.oldOrder n) l := by
    simpa only [oldLayerDecay, Nat.cast_ofNat] using
      C.exp_neg_half_mul_le_inv_pow (R := 27) le_rfl (le_refl eMc) hδ hδL (P.oldOrder n - l - 2)
  rw [show δ / 2 * ((C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ eMc *
    ((P.oldOrder n - l - 2 : ℕ) : ℝ)) = δ * C.M * C.R n / 8 + δ / 2 * (27 * (C.L : ℝ) ^ eMc *
      ((P.oldOrder n - l - 2 : ℕ) : ℝ)) by ring, neg_add, Real.exp_add]
  have : 0 ≤ A * ((∑ x ∈ Y, (C.spacing 0 / C.spacing (k x)) ^ 4) * w₀) *
      Real.exp (-(δ * C.M * C.R n / 8)) := by positivity
  refine (Eq.trans_le ?_ (mul_le_mul_of_nonneg_left hdec this)).trans_eq ?_ <;> ring

end Label

namespace MinimiserConstants

open Label

variable [CompactSpace G.carrier] {r : ℝ}

/-- The inner bracket restricted to plaquettes in `W⁺`. The data at inherited bonds need
only agree within `X ∩ W⁺`. -/
theorem exists_norm_wilsonInner_layer_sub_le_on_support [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}, ℓ.AreSmallOld P 𝒳 → X ∈ 𝒳 →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
        c ∈ ℓ.toDomainSeq.layerBonds i hi → V i c.1 c.2 = V' i c.1 c.2) →
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ ℓ.toDomainSeq.layerBonds i hi →
        bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (ℓ.componentSupport X) V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V' (restrict (ℓ.componentSupport X) U') →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (TransportRule.ofRetained C.toScales hr hG t) hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict (ℓ.componentSupport X) U') →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {Y : Finset (Site C.size)} {k : Site C.size → ℕ} {l : ℕ}
      {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → ℓ.wilsonInnerWeight X p = 1 ∧ p.1 ∈ Y ∧
        k p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 ∧ ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ l ∧
        0 ≤ w p ∧ w p ≤ w₀) →
      ‖plaquetteAction (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus then w p else 0) U.toConfig -
        plaquetteAction (fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus then w p else 0) U'.toConfig‖ ≤
        A * (aStar + b) ^ 2 * ((∑ x ∈ Y, (C.spacing 0 / C.spacing (k x)) ^ 4) * w₀) *
          Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ 𝔟.eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ)))) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_abs_action_sub_le_of_restrict hr hG
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, hbr⟩ := exists_wilsonBracket_le K Q
  refine ⟨A * (L : ℝ) ^ 4, by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X 𝒳 h𝒳 hmem V V' hold hnew hdata U U' t t' hU hU' hax hax'
    w Y₀ k l w₀ hw₀ hw
  obtain rfl := hnum.L_eq
  have hX := h𝒳 X hmem
  let W := (C.pi n ℓ.ord_le).unionSites X
  let D := ℓ.labelSeqOn 𝔟 W
  let B := ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)
  have hZ : W ⊆ ℓ.bodyDomain X 0 := unionSites_subset_bodyDomain
  have hΩ (i) : D.Ω i ⊆ B.Ω i :=
    DomainSeq.localisedSeq_Ω_mono (fun _ ↦ Subset.rfl) hZ i
  have hMc := hnum.R₂_mul_M₁_le
  have fits (E : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27) : K.Fits E :=
    K.fits_of_le rfl 𝔟.heMc hMc (by norm_num) le_rfl E
  have he := (K.eM₁_le_of_mul_le hMc).trans (𝔟.heMc.trans (Nat.le_add_right _ C.k))
  obtain ⟨Y, hYs⟩ : ∃ Y : B.Support K.eM₁ he K.R₂, Y.sites = ℓ.bodyDomain X 0 ∩ ℓ.supportPlus :=
    ⟨hnum.supportPlusOn ℓ (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 0)) he, rfl⟩
  obtain ⟨Z, hZs⟩ : ∃ Z : D.Support K.eM₁ he K.R₂, Z.sites = ℓ.componentSupport X :=
    ⟨hnum.supportPlusOn ℓ (CubeGrid.isUnion_unionSites X) he, rfl⟩
  rw [← hYs] at hdata hU hax
  rw [← hZs] at hdata hU' hax'
  have hZW : Z.sites ⊆ W := hZs ▸ ℓ.componentSupport_subset X
  have hZB : Z.sites ⊆ Y.sites := fun x hx ↦ by
    rw [hZs] at hx
    obtain ⟨h₁, h₂⟩ := mem_componentSupport.1 hx
    exact hYs ▸ mem_inter.2 ⟨hZ h₁, h₂⟩
  have hwW (p : Site C.size × Fin 4 × Fin 4) (h : p.2.1 < p.2.2) (hne : w p ≠ 0) :
      plaqCorners p.1 p.2.1 p.2.2 ⊆ W := fun z hz ↦ by_contra fun ho ↦ by
    have h₁ := (hw p h hne).1
    rw [wilsonInnerWeight_eq_zero_of_notMem hz ho] at h₁
    exact zero_ne_one h₁
  obtain ⟨w', hw'⟩ : ∃ w' : Site C.size × Fin 4 × Fin 4 → ℝ, w' = fun p ↦
    if plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus then w p else 0 := ⟨_, rfl⟩
  rw [← hw']
  let Pl := univ.filter fun p : Site C.size × Fin 4 × Fin 4 ↦ p.2.1 < p.2.2 ∧ w' p ≠ 0
  have hPw (p) (h : p ∈ Pl) : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus ∧ w' p = w p := by
    by_cases hq : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus
    · exact ⟨hq, (congrFun hw' p).trans (ite_eq_left hq)⟩
    · exact absurd ((congrFun hw' p).trans (ite_eq_right hq)) (mem_filter.1 h).2.2
  have hp (p) (h : p ∈ Pl) := hw p (mem_filter.1 h).2.1 ((hPw p h).2 ▸ (mem_filter.1 h).2.2)
  have hi (p) (h : p ∈ Pl) : ℓ.wilsonInnerWeight X p ≠ 0 := by rw [(hp p h).1]; norm_num
  have hPl : Pl ⊆ plaquettesIn Z.sites := fun p h ↦ by
    refine mem_plaquettesIn.2 ⟨(mem_filter.1 h).2.1, fun z hz ↦ ?_⟩
    rw [hZs]
    exact mem_componentSupport.2
      ⟨hwW p (mem_filter.1 h).2.1 ((hPw p h).2 ▸ (mem_filter.1 h).2.2) hz, (hPw p h).1 hz⟩
  let d := 27 * (C.L : ℝ) ^ 𝔟.eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ)
  have hbond {i : ℕ} {hi : i ≤ C.k} {c : Fin 4 × Site (C.cellNum i)}
      (hc : c ∈ D.layerBonds i hi) (hz : c ∈ C.bondsWithin i hi Z.sites) :
      (c ∈ B.layerBonds i hi ∧ V i c.1 c.2 = V' i c.1 c.2) ∨
      (c ∉ ℓ.toDomainSeq.layerBonds i hi ∧ c ∈ C.bondsWithin i hi (ℓ.Ω n) ∧
        B.IsLayerReference hr V hi c (cubeData C hr n ℓ.ord_le (V n) i) ∧
        bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b) := by
    have hwX := Scales.bondsWithin_mono hZW hz
    by_cases h : c ∈ ℓ.toDomainSeq.layerBonds i hi
    · exact .inl ⟨mem_layerBonds_labelSeqOn_bodyDomain 𝔟 hc h, hold i hi c hc (hZs ▸ hz) h⟩
    have he := ((layerBonds_labelSeqOn_cases 𝔟 hnum.le_L hc hwX).resolve_left fun h' ↦ h h'.2).2
    refine .inr ⟨h, Scales.bondsWithin_mono ((hX.unionSites_sdiff_subset_labelSeqOn_Ω 𝔟 hnum.le_L).trans
      (DomainSeq.localisedSeq_Ω_subset n)) he, ?_, hnew i hi c hc hwX h⟩
    apply DomainSeq.IsLayerReference.straight ℓ.ord_le
      (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc)
    unfold B
    rw [labelSeqOn, DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n), sdiff_empty]
    exact Scales.bondsWithin_mono (hX.unionSites_sdiff_subset_labelSeqOn_Ω 𝔟 hnum.le_L) he
  have hle := H hK hcomp hnum.Cs_le hnum.aStar_nonneg hnum.two_mul_le_a₁v
    hnum.two_mul_B₃_mul_le hnum.operationClass hdata.nonneg hnum.le_aCirc hnum.le_radius
    Z Y Z (fits D) le_rfl le_rfl (fits B) (fits D) hΩ (fun _ ↦ Subset.rfl) hZB Subset.rfl
    hdata.regular_left hdata.regular_right hU hU' hax hax' (fun i hi c hc hz ↦ ?_)
    hPl (w := w') (w₀ := w₀) (fun p h ↦ (hPw p h).2 ▸ (hp p h).2.2.2.2.1)
    (fun p h ↦ (hPw p h).2 ▸ (hp p h).2.2.2.2.2) (j := fun x ↦ k x - 1) (fun p h z hz ↦ ?_)
    (d := (C.M : ℝ) * C.R n / 4 + d) (fun p h z hz i hi' c hc hZc hne y hy ↦ ?_)
  · have cut := plaquetteAction_ite_of_mem (N := N) (Pl := Pl) (w := w')
      (fun _ h hw ↦ mem_filter.2 ⟨mem_univ _, h, hw⟩)
    rw [cut, cut, mul_add (Q.δ₂ / 2), neg_add, Real.exp_add] at hle
    have hsub : Pl.image Prod.fst ⊆ Y₀ := by
      intro x hx
      obtain ⟨p, h, rfl⟩ := mem_image.1 hx
      exact (hp p h).2.1
    have hcount := mul_le_mul_of_nonneg_right (sum_spacing_pred_le (C := C) k hsub)
      (mul_nonneg hw₀ (Real.exp_pos (-(Q.δ₂ / 2 * d))).le)
    have hbound := hbr (m := C.M) (R := C.R n) hnum.aStar_nonneg hdata.nonneg
      (by positivity) hcount 1
    have hact := norm_inv_sq_mul_plaquetteAction_sub_le 1 hle
    simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one] at hbound hact
    rw [show Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 + 27 * (C.L : ℝ) ^ 𝔟.eMc *
      ((P.oldOrder n - l - 2 : ℕ) : ℝ)) = Q.δ₂ * C.M * C.R n / 8 + Q.δ₂ / 2 * d by ring, neg_add,
      Real.exp_add]
    refine (hact.trans_eq ?_).trans (hbound.trans_eq ?_) <;> ring
  · rcases hbond hc hz with
      ⟨hb, heq⟩ | ⟨-, -, href, heq⟩
    · refine ⟨_, _, .datum hb, .datum hc, ?_⟩
      rw [bondDeviation_congr heq.symm rfl, bondDeviation_self]
      exact zero_le
    · exact ⟨_, _, href, .datum hc, heq⟩
  · exact (Nat.sub_le_iff_le_add.2 ((hp p h).2.2.1.trans
      (ℓ.toDomainSeq.sc_le_plaqMinLayer_add_one (p := p) (mem_filter.1 h).2.1.ne))).trans
        ((ℓ.toDomainSeq.plaqMinLayer_le_sc hz).trans
          (sc_le_labelSeqOn_of_wilsonInnerWeight 𝔟 hnum.le_L (hi p h) hz))
  · rcases hbond hc hZc with
      ⟨hb, heq⟩ | ⟨ho, hΩn, -⟩
    · obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hZc
      have bD := Z.containsLayerBlocks (fits D).two_mul_L_le (fits D).two_le_R₂_mul
      have bB := Y.containsLayerBlocks (fits B).two_mul_L_le (fits B).two_le_R₂_mul
      have heD := (bD.averages_eqOnLayers_of_restrict_mem hU'.1.2).layer i hi' c hc hx hy'
      have heB := (bB.averages_eqOnLayers_of_restrict_mem hU.1.2).layer i hi' c hb (hZB hx)
          (hZB hy')
      exact (hne (heD.trans (heq.symm.trans heB.symm))).elim
    exact wilsonInner_distance 𝔟 hnum.le_L (mem_filter.1 h).2.1 (hi p h) hz
      (hp p h).2.2.2.1 hX.oldOrder_lt.le hc ho hΩn hy

/-- **The first bracket of the Wilson tail in one layer** (Core, `lem:wilson-tail`(1)). The body
data `V` and the label data `V'` are arbitrary data which agree on the bonds of the label in `X`,
and the two fields agree at the bonds of `X` with no end in `Ω₁`, which are bonds of the layer `0`:
off `W⁺` both are continued by the datum of this layer, so that the plaquettes there cancel. On
the new bonds of the localisation to `X`, `V'` is within `b` of the straight continuation of the top
data of `V`. The weight `w`, `0 ≤ w ≤ w₀`, is one of plaquettes with `χ_in = 1` which are based in
`Y` and in a layer between `k(x)` and `l`. The path from the layer `l` to the new bonds crosses the
layers between, so the bound has the decay `e^{-δ₂/2 (MR_n/4 + 27M_c(m - l - 2))}`, `m` the old
order. -/
theorem exists_norm_wilsonInner_layer_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}, ℓ.AreSmallOld P 𝒳 → X ∈ 𝒳 →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∈ ℓ.toDomainSeq.layerBonds i hi → V i c.1 c.2 = V' i c.1 c.2) →
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ ℓ.toDomainSeq.layerBonds i hi →
        bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (ℓ.componentSupport X) V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V' (restrict (ℓ.componentSupport X) U') →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (TransportRule.ofRetained C.toScales hr hG t) hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict (ℓ.componentSupport X) U') →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), b.2 ∉ ℓ.Ω 1 → b.2 + unit _ b.1 ∉ ℓ.Ω 1 →
        U b.1 b.2 = U' b.1 b.2) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ} {Y : Finset (Site C.size)} {k : Site C.size → ℕ} {l : ℕ}
      {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → ℓ.wilsonInnerWeight X p = 1 ∧ p.1 ∈ Y ∧
        k p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 ∧ ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ l ∧
        0 ≤ w p ∧ w p ≤ w₀) →
      ‖plaquetteAction w U.toConfig - plaquetteAction w U'.toConfig‖ ≤
        A * (aStar + b) ^ 2 * ((∑ x ∈ Y, (C.spacing 0 / C.spacing (k x)) ^ 4) * w₀) *
          Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ 𝔟.eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonInner_layer_sub_le_on_support hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X 𝒳 h𝒳 hmem V V' hold hnew hdata U U' t t' hU hU' hax hax'
    hoff w Y k l w₀ hw₀ hw
  have hwW (p : Site C.size × Fin 4 × Fin 4) (h : p.2.1 < p.2.2) (hne : w p ≠ 0) :
      plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X := fun z hz ↦ by_contra fun ho ↦
    one_ne_zero ((hw p h hne).1.symm.trans (wilsonInnerWeight_eq_zero_of_notMem hz ho))
  rw [ℓ.hasCollar_supportPlus.plaquetteAction_sub_eq hwW fun b hb h₀ h₁ ↦
    congrArg Subtype.val (hoff b hb h₀ h₁)]
  exact HA 𝔟 hK hcomp hnum h𝒳 hmem
    (fun i hi c hc hz ↦ hold i hi c hc (Scales.bondsWithin_mono (ℓ.componentSupport_subset X) hz))
    hnew hdata hU hU' hax hax' hw₀ hw

/-- **The first bracket of the Wilson tail** (Core, `lem:wilson-tail`(1)). The body data
`V` and the label data `V'` are arbitrary data which agree on the bonds of the label in `X`. On the
new bonds of the localisation to `X`, `V'` is within `b` of the straight continuation of the top
data of `V`. For the configurations of `def:wilson-part` this is
`Label.IsSmallOld.wilsonInner_data`.
The bound uses `eq:layer-condition`, the depth estimate of `eq:cascade-factor-bounds`
at `n` and a smallness threshold for `γ` depending only on the decrement bound `β`. -/
theorem exists_norm_wilsonInner_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}, ℓ.AreSmallOld P 𝒳 → X ∈ 𝒳 →
    ∀ {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T C →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∈ ℓ.toDomainSeq.layerBonds i hi → V i c.1 c.2 = V' i c.1 c.2) →
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ ℓ.toDomainSeq.layerBonds i hi →
        bondDeviation (V' i) (cubeData C hr n ℓ.ord_le (V n) i) c ≤ ENNReal.ofReal b) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (ℓ.componentSupport X) V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V' (restrict (ℓ.componentSupport X) U') →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (TransportRule.ofRetained C.toScales hr hG t) hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U) →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict (ℓ.componentSupport X) U') →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X), b.2 ∉ ℓ.Ω 1 → b.2 + unit _ b.1 ∉ ℓ.Ω 1 →
        U b.1 b.2 = U' b.1 b.2) →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      ‖plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U.toConfig -
        plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X) U'.toConfig‖ ≤
        A * ((s.g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
          P.depth * (s.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) *
          (aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonInner_layer_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A * (2 + treatedCouplingConst L), by
    unfold treatedCouplingConst
    positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum hδ n ℓ P X 𝒳 h𝒳 hmem s T β φ hsep hφ hs hβ hdepth hγ
    V V' hold hnew hdata U U' t t' hU hU' hax hax' hoff j hj
  obtain rfl := hnum.L_eq
  refine ((h𝒳 X hmem).norm_wilsonInner_le_of_layer_decay hsep hφ hs hβ hdepth hγ hj
    (A := A * (a + b) ^ 2) (by positivity) Q.δ₂_pos hδ fun w Y k l w₀ hw₀ hw ↦
      H 𝔟 hK hcomp hnum h𝒳 hmem hold hnew hdata hU hU' hax hax' hoff hw₀ hw).trans_eq (by ring)

end MinimiserConstants

end CoreLean.WilsonLoop
