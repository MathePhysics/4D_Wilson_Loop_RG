module

public import CoreLean.WilsonLoop.Core.WilsonTailCollar
public import CoreLean.WilsonLoop.Core.WilsonTailInner
public import CoreLean.WilsonLoop.Core.WilsonTailRealPoints

/-!
# The brackets of the Wilson tail in the fine layers, at complex data — `lem:wilson-tail-complex`

The brackets (1) and (5) of `lem:wilson-tail` for two minimisers at complex data: the inner
plaquettes, which reach into the old region, and the collar of the component, which reaches into the
fine layers next to its complement.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonInner_centred_sub_le`: (1), the
  inner plaquettes.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonCollar_centred_sub_le`: (5), the
  collar.

## Implementation notes

The number of the plaquettes in units of the layers grows by `L⁴` from a layer to the next finer
one, and the weighted distance to the bonds at which the data differ grows as well.  So the estimate
of a holomorphic function by its values at the real points is applied in one layer at a time
(`Core/WilsonTailRealPoints.lean`), and the layers are summed afterwards, as at a real pair.  It
keeps a quarter of the rate, so the condition on `M_c` of `def:minimal-sequence` is
`128 log L ≤ 27 δ₂ M_c` in the place of `32 log L ≤ 27 δ₂ M_c`.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`(1),(5), `lem:holomorphic-estimates`(v),
  `def:label-data`, `def:minimal-sequence`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField Label MinimiserConstants

/-- A higher layer has the smaller count of plaquettes in its units. -/
private theorem spacing_div_pow_le {S : Scales} {i j : ℕ} (h : i ≤ j) :
    (S.spacing 0 / S.spacing j) ^ 4 ≤ (S.spacing 0 / S.spacing i) ^ 4 :=
  pow_le_pow_left₀ (div_nonneg (S.spacing_pos _).le (S.spacing_pos _).le)
    (div_le_div_of_nonneg_left (S.spacing_pos _).le (S.spacing_pos _) (S.spacing_monotone h)) 4

/-- The layer of a site in a sequence with larger domains is at least that in the other. -/
private theorem sc_le_sc_of_mem {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
    {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {x : Site S.size}
    (h : x ∈ D.Ω (D.toDomSeq.sc x) → x ∈ D'.Ω (D.toDomSeq.sc x)) :
    D.toDomSeq.sc x ≤ D'.toDomSeq.sc x :=
  (D'.toDomSeq.mem_iff _ _).1 (D'.mem_toDomSeq_Ω.2 (h (DomainSeq.mem_Ω_of_sc_eq rfl)))

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The first bracket of the Wilson tail at complex data** (Core, `lem:wilson-tail-complex`,
`lem:wilson-tail`(1)): there are `c > 0`, `C ≥ 1`, `ϱ`, `C_s ≥ 1`, `c_s > 0`, which depend on the
numbers of `thm:minimiser` and `thm:background-field` only, and `A ≥ 0`, which depends also on the
comparison `Q`, with the following property for `M_c ≥ ϱ` with `128 log L ≤ 27 δ₂ M_c`.  Let `V₁` be
complex data within `C_dε`, `0 < ε ≤ c`, of regular data `V₀₁` for the label on the body `𝖻_X ∩ W⁺`,
and `V₂` complex data within `C_dε` of regular data `V₀₂` for the label localised to `X ∩ W⁺`.  Let
the data at the base satisfy the condition of the Wilson tail with `b ≤ ε`, let both pairs agree at
the bonds of the label in `X`, and at the new bonds of the localisation let `V₀₂` be within `b` of
the straight continuation of `V₀₁` from the order `n`.  Let the two minimisers agree at the bonds of
`X` with no end in `Ω₁`: these are bonds of the layer `0`, where both are the datum of the layer
`0`, in `W⁺` by the constraint and off `W⁺` by the continuation (as `layerZero_eq` of
`AreSmallOld.IsWilsonTailAt` at real data).  Then

`|A(g''⁻²χ_in, c₁[V₁]) - A(g''⁻²χ_in, c₂[V₂])|`
`  ≤ A (g_n⁻² 𝒩_𝖻 + N g_n⁻² (L M R_{h+1})⁴) ε² e^{-δ₂MR_n/32}`,

with the couplings `g''` of the label.  The hypotheses on the couplings are those of
`MinimiserConstants.exists_norm_wilsonInner_sub_le`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonInner_centred_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {𝒞 : CubeSystem} (𝔟 : BoundaryParams 𝒞 G) {Kd' : BackgroundFieldNumbers},
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd' Q → ϱ ≤ (L : ℝ) ^ 𝔟.eMc →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ c →
      K.IsWilsonTailNumbers Q Kd' 𝒞 𝔟.eMc 𝔟.M₁ Cs cs (C * ε) (C * ε) →
      128 * Real.log 𝒞.L ≤ 27 * Q.δ₂ * (𝒞.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (𝒞.pi n ℓ.ord_le).Idx)}, ℓ.AreSmallOld P 𝒳 → X ∈ 𝒳 →
    ∀ {s : StepNumbers} {T : ThresholdData} {β : ℝ} {φ : ℕ → Site 𝒞.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible T 𝒞 →
      (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      (1 + T.β₀) * Real.sqrt P.depth ≤ Real.log (s.ĝ n ^ (-2 : ℤ)) →
      T.γ ≤ Real.exp (-(9 * β)) →
    ∀ {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {V₀₁ V₀₂ : Data G 𝒞.toScales}
      {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales} {V₁ V₂ : ComplexData N 𝒞.toScales} {aStar b : ℝ},
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) T₁ ε V₀₁ Z₁ V₁ →
      (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.componentSupport X) T₂ ε V₀₂ Z₂ V₂ →
      b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (ℓ.componentSupport X) V₀₁ V₀₂ →
      (∀ i (hi : i ≤ 𝒞.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ 𝒞.bondsWithin i hi ((𝒞.pi n ℓ.ord_le).unionSites X) →
        c ∈ ℓ.toDomainSeq.layerBonds i hi →
          V₀₁ i c.1 c.2 = V₀₂ i c.1 c.2 ∧ V₁ i c.1 c.2 = V₂ i c.1 c.2) →
      (∀ i (hi : i ≤ 𝒞.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ 𝒞.bondsWithin i hi ((𝒞.pi n ℓ.ord_le).unionSites X) →
        c ∉ ℓ.toDomainSeq.layerBonds i hi →
        bondDeviation (V₀₂ i) (cubeData 𝒞 hr n ℓ.ord_le (V₀₁ n) i) c ≤ ENNReal.ofReal b) →
      (∀ c ∈ bondsIn ((𝒞.pi n ℓ.ord_le).unionSites X), c.2 ∉ ℓ.Ω 1 → c.2 + unit _ c.1 ∉ ℓ.Ω 1 →
        (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).centredMinimiser hG
            (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) Z₁ V₁ c.1 c.2 =
          (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).centredMinimiser hG
            (ℓ.componentSupport X) Z₂ V₂ c.1 c.2) →
    ∀ (j : Site 𝒞.size → ℕ), (∀ x ∈ (𝒞.pi n ℓ.ord_le).unionSites X,
      j x ≤ ℓ.toDomainSeq.toDomSeq.sc x) →
      ‖plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X)
          ((ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).centredMinimiser hG
            (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) Z₁ V₁) -
        plaquetteAction ((fun p ↦ invCouplingSq s.g φ n p.1) * ℓ.wilsonInnerWeight X)
          ((ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).centredMinimiser hG
            (ℓ.componentSupport X) Z₂ V₂)‖ ≤
        A * ((s.g n ^ 2)⁻¹ * ℓ.wilsonCount P X j +
          P.depth * (s.g n ^ 2)⁻¹ * (𝒞.L * 𝒞.M * 𝒞.R (P.oldOrder n + 1) : ℝ) ^ 4) *
          ε ^ 2 * Real.exp (-(Q.δ₂ * 𝒞.M * 𝒞.R n / 32)) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonBracket_sub_le_of_real hK
  have hCd := Kd.one_le_Cd
  let C' := max C (16 * Kd.Cd + 1)
  have hCC' : C ≤ C' := le_max_left _ _
  obtain ⟨Cs, hCs, cs, hcs, HA⟩ := exists_norm_wilsonInner_layer_sub_le hr hG K
  refine ⟨min c (1 / (4 * Kd.Cd)), C', ϱ, Cs, cs, by positivity, hC.trans hCC', hCs, hcs,
    fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := HA Q
  have hδ₂ := Q.δ₂_pos
  refine ⟨C * (1 + 4 * A * C' ^ 2) * (2 + treatedCouplingConst L), by
    unfold treatedCouplingConst
    positivity, ?_⟩
  intro 𝒞 𝔟 Kd' hcomp hϱ ε hε hεc hnum hδ n ℓ P X 𝒳 h𝒳 hX𝒳 s T β φ hsep hφ hs hβ hdepth hγ T₁ T₂
    V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ aStar b hV₁ hV₂ hb hdata hold hnew hoff j hj
  obtain rfl := hnum.L_eq
  obtain ⟨hεc, hε₁⟩ := le_min_iff.1 hεc
  rw [le_div_iff₀ (by positivity)] at hε₁
  have hX := h𝒳 X hX𝒳
  set W := (𝒞.pi n ℓ.ord_le).unionSites X
  have hW₂ : ℓ.componentSupport X ⊆ ℓ.bodyDomain X 0 ∩ ℓ.supportPlus := fun x hx ↦
    mem_inter.2 ⟨unionSites_subset_bodyDomain (mem_componentSupport.1 hx).1,
      (mem_componentSupport.1 hx).2⟩
  have hZΩ := hX.unionSites_sdiff_subset_labelSeqOn_Ω 𝔟 hnum.le_L
  -- the shell of `X` lies in `Ω_n ⊆ Ω₁ ⊆ W⁺`
  have hZW : W \ ℓ.componentInterior X 2 ⊆ ℓ.componentSupport X := fun x hx ↦
    mem_componentSupport.2 ⟨(mem_sdiff.1 hx).1, ℓ.hasCollar_supportPlus.Ω_one_subset
      (ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt)
        (DomainSeq.localisedSeq_Ω_subset n (hZΩ hx)))⟩
  have htop : (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  have hZ : (𝒞.cells n ℓ.ord_le).IsUnion (W \ ℓ.componentInterior X 2) :=
    ((hX.isUnion_r.sdiff ((𝒞.r n ℓ.ord_le).isUnion_shrinkSites _ 2)).of_dvd
      (𝒞.pi_side_dvd_r ℓ.ord_le)).of_dvd (𝒞.cells_side_dvd_pi ℓ.ord_le)
  refine (hX.norm_wilsonInner_le_of_layer_decay hsep hφ hs hβ hdepth hγ hj
    (A := C * (1 + 4 * A * C' ^ 2) * ε ^ 2) (δ := Q.δ₂ / 4) (eMc := 𝔟.eMc) (by positivity)
    (by positivity) (by linarith) fun w Y k l w₀ hw₀ hw ↦ ?_).trans_eq (by
      rw [show Q.δ₂ / 4 * 𝒞.M * 𝒞.R n / 8 = Q.δ₂ * 𝒞.M * 𝒞.R n / 32 by ring]
      ring)
  -- one layer
  -- off `W⁺` both minimisers are the datum of the layer `0`, so that these plaquettes cancel
  have hwW (p : Site 𝒞.size × Fin 4 × Fin 4) (h : p.2.1 < p.2.2) (hne : w p ≠ 0) :
      plaqCorners p.1 p.2.1 p.2.2 ⊆ W := fun z hz ↦ by_contra fun ho ↦ by
    have h₁ := (hw p h hne).1
    rw [wilsonInnerWeight_eq_zero_of_notMem hz ho] at h₁
    exact zero_ne_one h₁
  rw [ℓ.hasCollar_supportPlus.plaquetteAction_sub_eq hwW hoff]
  set w' : Site 𝒞.size × Fin 4 × Fin 4 → ℝ :=
    fun p ↦ if plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus then w p else 0 with hw'
  have hw'w (p) (h : w' p ≠ 0) : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus ∧ w' p = w p := by
    by_cases hq : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus
    · exact ⟨hq, ite_eq_left hq⟩
    · exact absurd (ite_eq_right hq) h
  have hw'' (p) (h : p.2.1 < p.2.2) (h0 : w' p ≠ 0) :
      ℓ.wilsonInnerWeight X p = 1 ∧ p.1 ∈ Y ∧ k p.1 ≤ ℓ.toDomainSeq.toDomSeq.sc p.1 ∧
        ℓ.toDomainSeq.toDomSeq.sc p.1 ≤ l ∧ 0 ≤ w' p ∧ w' p ≤ w₀ := by
    rw [(hw'w p h0).2]
    exact hw p h ((hw'w p h0).2 ▸ h0)
  have hwX (p) (h : p.2.1 < p.2.2) (h0 : w' p ≠ 0) :
      plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.componentSupport X := fun z hz ↦
    mem_componentSupport.2 ⟨hwW p h ((hw'w p h0).2 ▸ h0) hz, (hw'w p h0).1 hz⟩
  set d := (𝒞.M : ℝ) * 𝒞.R n / 4 + 27 * (𝒞.L : ℝ) ^ 𝔟.eMc * ((P.oldOrder n - l - 2 : ℕ) : ℝ)
  have hd : 0 ≤ d := by positivity
  let Y' := Y.filter fun x ↦ k x ≤ (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc x ∧
    k x ≤ (ℓ.labelSeqOn 𝔟 W).toDomSeq.sc x
  have hsum {σ : Site 𝒞.size → ℕ} (h : ∀ x ∈ Y', k x ≤ σ x) :
      w₀ * ∑ x ∈ Y', (𝒞.spacing 0 / 𝒞.spacing (σ x)) ^ 4 ≤
        (∑ x ∈ Y, (𝒞.spacing 0 / 𝒞.spacing (k x)) ^ 4) * w₀ := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((sum_le_sum fun x hx ↦ spacing_div_pow_le (h x hx)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)) hw₀
  have key := H hϱ hε hεc hV₁ hV₂ hb hdata (w := w') hw₀ (fun p hp h0 ↦ ?_)
    (hsum fun x hx ↦ (mem_filter.1 hx).2.1) (hsum fun x hx ↦ (mem_filter.1 hx).2.2)
    (A := 4 * A * C' ^ 2) (x := Q.δ₂ / 4 / 2 * d) (by positivity) (by positivity) 1
    fun V₁' V₂' hnear hdata' U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ ?_
  · simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one] at key
    exact key.trans_eq (by ring)
  · obtain ⟨hin, hY, hk, -, h₀, h₁⟩ := hw'' p hp h0
    have hsc₂ := hk.trans (sc_le_labelSeqOn_of_wilsonInnerWeight 𝔟 hnum.le_L
      (hin.trans_ne one_ne_zero) (mem_plaqCorners_self p.1 p.2.1 p.2.2))
    exact ⟨mem_filter.2 ⟨hY, hsc₂.trans (sc_le_sc_of_mem fun h ↦ inter_subset_inter Subset.rfl
      (minimalSeq_Ω_mono unionSites_subset_bodyDomain _) h), hsc₂⟩, abs_le.2 ⟨by linarith, h₁⟩,
      (hwX p hp h0).trans hW₂, hwX p hp h0⟩
  · have hle : C * ε ≤ C' * ε := by gcongr
    -- the data of the label off `X ∩ W⁺`, where the problem does not read them, are taken to be
    -- those of the body on the bonds of the label and the straight continuation on the new bonds
    obtain ⟨_, Y₂, hY₂⟩ := hV₂.support
    have hRM := hV₂.fits.two_mul_L_le
    have hM := hV₂.fits.two_le_R₂_mul
    let V₃ : Data G 𝒞.toScales := Data.piecewise (fun i hi ↦ 𝒞.bondsWithin i hi
      (ℓ.componentSupport X)) V₂' (Data.piecewise (fun i hi ↦ ℓ.toDomainSeq.layerBonds i hi) V₁'
        (cubeData 𝒞 hr n ℓ.ord_le (V₁' n)))
    have hV₃ {i : ℕ} (hi : i ≤ 𝒞.k) {c : Fin 4 × Site (𝒞.cellNum i)}
        (h : c ∈ 𝒞.bondsWithin i hi (ℓ.componentSupport X)) : V₃ i c.1 c.2 = V₂' i c.1 c.2 :=
      Data.piecewise_apply_of_mem hi h
    have hV₃' {i : ℕ} (hi : i ≤ 𝒞.k) {c : Fin 4 × Site (𝒞.cellNum i)}
        (h : c ∉ 𝒞.bondsWithin i hi (ℓ.componentSupport X)) :
        V₃ i c.1 c.2 = Data.piecewise (fun i hi ↦ ℓ.toDomainSeq.layerBonds i hi) V₁'
          (cubeData 𝒞 hr n ℓ.ord_le (V₁' n)) i c.1 c.2 :=
      Data.piecewise_apply_of_notMem hi h
    have h₃ : V₂'.EqOnLayers (ℓ.labelSeqOn 𝔟 W) (ℓ.componentSupport X) V₃ :=
      ⟨fun i hi _ _ h₁ h₂ ↦ (hV₃ hi (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).symm⟩
    have hU₃ := (isMinimal_congr ((hY₂ ▸ Y₂.containsLayerBlocks hRM hM).fieldsWithData_congr h₃)
      _).1 hU₂
    have hax₃ := (DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset (hY₂ ▸ Y₂.Ω_one_subset) V₂' V₃
      _).1 hax₂
    have hdata₃ : ℓ.IsWilsonTailData X hr hG (C * ε) (C * ε) (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.labelSeqOn 𝔟 W) (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) (ℓ.componentSupport X) V₁' V₃ := by
      refine ⟨hdata'.regular_left, (h₃.isRegularData_iff_of_containsPlaquetteBlocks hRM
        (hY₂ ▸ (Y₂.hasCollar hM).containsPlaquetteBlocks hRM)).1 hdata'.regular_right,
        hdata'.nonneg, fun i hi c h₁ h₂ hw₁ hw₂ hs ↦ ?_⟩
      obtain ⟨B, hB, e⟩ := hdata'.close i hi c h₁ h₂ hw₁ hw₂ hs
      exact ⟨B, hB, (hV₃ hi hw₂).trans e⟩
    -- the first configuration is continued off its support by the second
    let U₃ : GField G 𝒞.size := (restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U₁).extend U₂
    have hU₁' : restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U₃ =
        restrict (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) U₁ := restrict_extend _ _
    -- at the bonds of `X ∩ W⁺` the data of the body and of the label agree
    have hagree {i : ℕ} {hi : i ≤ 𝒞.k} {c : Fin 4 × Site (𝒞.cellNum i)}
        (hc : c ∈ (ℓ.labelSeqOn 𝔟 W).layerBonds i hi)
        (hc₂ : c ∈ 𝒞.bondsWithin i hi (ℓ.componentSupport X))
        (hl : c ∈ ℓ.toDomainSeq.layerBonds i hi) : V₁' i c.1 c.2 = V₂' i c.1 c.2 := by
      obtain ⟨h₀, h₁⟩ := hold i hi c hc (Scales.bondsWithin_mono (ℓ.componentSupport_subset X) hc₂)
        hl
      exact hnear.agree i hi c (hV₁.layerBonds_subset i hi (mem_inter.2
        ⟨mem_layerBonds_labelSeqOn_bodyDomain 𝔟 hc hl, Scales.bondsWithin_mono hW₂ hc₂⟩))
        (hV₂.layerBonds_subset i hi (mem_inter.2 ⟨hc, hc₂⟩)) h₀ h₁
    -- the two configurations are the data of the layer `0` at the bonds with no end in `Ω₁`
    have hoff' : ∀ c ∈ bondsIn W, c.2 ∉ ℓ.Ω 1 → c.2 + unit _ c.1 ∉ ℓ.Ω 1 →
        U₃ c.1 c.2 = U₂ c.1 c.2 := by
      rintro ⟨μ, x⟩ hc h₀ h₁
      by_cases hc₁ : (μ, x) ∈ bondsIn (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
      swap
      · exact SupportField.extend_of_notMem _ _ hc₁
      have hc₂ : (μ, x) ∈ bondsIn (ℓ.componentSupport X) := mem_bondsIn.2
        ⟨mem_componentSupport.2 ⟨(mem_bondsIn.1 hc).1, (mem_inter.1 (mem_bondsIn.1 hc₁).1).2⟩,
          mem_componentSupport.2 ⟨(mem_bondsIn.1 hc).2, (mem_inter.1 (mem_bondsIn.1 hc₁).2).2⟩⟩
      have e₁ := extend_background_apply_of_notMem_Ω_one hU₁.1.2
        (fun h ↦ h₀ (DomainSeq.localisedSeq_Ω_subset 1 h))
        (fun h ↦ h₁ (DomainSeq.localisedSeq_Ω_subset 1 h))
      have e₂ := extend_background_apply_of_notMem_Ω_one hU₂.1.2
        (fun h ↦ h₀ (DomainSeq.localisedSeq_Ω_subset 1 h))
        (fun h ↦ h₁ (DomainSeq.localisedSeq_Ω_subset 1 h))
      rw [SupportField.extend_of_mem _ _ hc₁] at e₁
      rw [SupportField.extend_of_mem _ _ hc₂] at e₂
      have hl₀ := (DomainSeq.mem_layerBonds_zero_cast_iff (D := ℓ.toDomainSeq) (μ := μ)
        (x := x)).2 ⟨h₀, h₁⟩
      have hw₀ : (μ, x.cast 𝒞.cellNum_zero.symm) ∈
          𝒞.bondsWithin 0 (Nat.zero_le _) (ℓ.componentSupport X) :=
        Scales.mem_bondsWithin.2 ⟨(𝒞.centre_cells_zero_cast x).symm ▸ (mem_bondsIn.1 hc₂).1,
          (𝒞.centre_cells_zero_cast_add_unit x μ).symm ▸ (mem_bondsIn.1 hc₂).2⟩
      have hdat (V' : Data G 𝒞.toScales) :
          V'.background μ x = V' 0 μ (x.cast 𝒞.cellNum_zero.symm) :=
        GField.cast_apply_eq 𝒞.cellNum_zero _ μ x
      have k₁ : U₁ μ x = V₁' 0 μ (x.cast 𝒞.cellNum_zero.symm) := e₁.trans (hdat V₁')
      have k₂ : U₂ μ x = V₂' 0 μ (x.cast 𝒞.cellNum_zero.symm) := e₂.trans (hdat V₂')
      exact (SupportField.extend_of_mem _ _ hc₁).trans (k₁.trans ((hagree
        ((DomainSeq.mem_layerBonds_zero_cast_iff (μ := μ) (x := x)).2
          ⟨fun h ↦ h₀ (DomainSeq.localisedSeq_Ω_subset 1 h),
            fun h ↦ h₁ (DomainSeq.localisedSeq_Ω_subset 1 h)⟩) hw₀ hl₀).trans k₂.symm))
    have hreal := HA 𝔟 hK hcomp hnum h𝒳 hX𝒳 (V := V₁') (V' := V₃) (fun i hi c hc hc' hl ↦ ?_)
      (fun i hi c hc hc' hl ↦ ?_) (hdata₃.mono hle hle) (hU₁'.symm ▸ hU₁) hU₃ (t := .mean)
      (t' := .mean) (hU₁'.symm ▸ hax₁) hax₃ hoff' hw₀ hw''
    · have hU : plaquetteAction w' U₃.toConfig = plaquetteAction w' U₁.toConfig := by
        refine sub_eq_zero.1 ((plaquetteAction_sub_eq_of_eq_off (q := fun _ ↦ False)
          fun p hp h0 _ c hc ↦ ?_).trans (by simp [plaquetteAction]))
        exact congrArg Subtype.val (SupportField.extend_of_mem _ _
          (bondsIn_mono ((hwX p hp h0).trans hW₂) hc))
      rw [← hU]
      simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one]
      exact hreal.trans_eq (by
        rw [show 4 * (Q.δ₂ / 4 / 2 * d) = Q.δ₂ / 2 * d by ring]
        ring)
    · by_cases hc₂ : c ∈ 𝒞.bondsWithin i hi (ℓ.componentSupport X)
      · exact (hagree hc hc₂ hl).trans (hV₃ hi hc₂).symm
      · exact ((hV₃' hi hc₂).trans (Data.piecewise_apply_of_mem hi hl)).symm
    · by_cases hc₂ : c ∈ 𝒞.bondsWithin i hi (ℓ.componentSupport X)
      swap
      · rw [bondDeviation_congr ((hV₃' hi hc₂).trans (Data.piecewise_apply_of_notMem hi hl)) rfl,
          bondDeviation_self]
        exact zero_le
      rw [bondDeviation_congr (hV₃ hi hc₂) rfl]
      -- at the new bonds the data stay near the straight continuation
      have hcZ := ((layerBonds_labelSeqOn_cases 𝔟 hnum.le_L hc hc').resolve_left
        fun h ↦ hl h.2).2
      refine (hnear.bondDeviation_cubeData_le hG (by positivity) (by linarith) hdata.nonneg hZ
        (fun c hc ↦ hV₁.layerBonds_subset n ℓ.ord_le (mem_inter.2
          ⟨DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω htop (Scales.bondsWithin_mono hZΩ hc),
            Scales.bondsWithin_mono (hZW.trans hW₂) hc⟩))
        (DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) hc)
        hcZ (hV₂.layerBonds_subset i hi (mem_inter.2 ⟨hc, hc₂⟩)) (hnew i hi c hc hc' hl)).trans
          (ENNReal.ofReal_le_ofReal ?_)
      have : (16 * Kd.Cd + 1) * ε ≤ C' * ε := by
        gcongr
        exact le_max_right _ _
      linarith

/-- **The fifth bracket of the Wilson tail at complex data** (Core, `lem:wilson-tail-complex`,
`lem:wilson-tail`(5)): with constants as in
`HasSupportMovedMinimiser.exists_norm_wilsonInner_centred_sub_le`, let `V₁` and `V₂` be complex data
within `C_dε` of regular data `V₀₁`, `V₀₂` for the label localised to `X`, on `X ∩ W⁺`, and for the
sequence of the box on `X`.  Let the data at the base satisfy the condition of the Wilson tail with
`b ≤ ε`, and let both pairs agree at the bonds of the label localised to `X` off the second shrink
of `X`.  The tested plaquettes lie in `Ω_n ⊆ W⁺`, so in both supports.  Then

`g⁻²|A(χ_coll, c₁[V₁]) - A(χ_coll, c₂[V₂])| ≤ A g⁻² (L M R_n)⁴ ε² e^{-δ₂MR_n/32}`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonCollar_centred_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {𝒞 : CubeSystem} (𝔟 : BoundaryParams 𝒞 G) {Kd' : BackgroundFieldNumbers},
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd' Q → ϱ ≤ (L : ℝ) ^ 𝔟.eMc →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ c →
      K.IsWilsonTailNumbers Q Kd' 𝒞 𝔟.eMc 𝔟.M₁ Cs cs (C * ε) (C * ε) →
      128 * Real.log 𝒞.L ≤ 27 * Q.δ₂ * (𝒞.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {V₀₁ V₀₂ : Data G 𝒞.toScales}
      {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales} {V₁ V₂ : ComplexData N 𝒞.toScales} {aStar b : ℝ},
      (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.componentSupport X) T₁ ε V₀₁ Z₁ V₁ →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((𝒞.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserNear K Kd hr hG
          ((𝒞.pi n ℓ.ord_le).unionSites X) T₂ ε V₀₂ Z₂ V₂ →
      b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((𝒞.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((𝒞.pi n ℓ.ord_le).unionSites X) V₀₁ V₀₂ →
      (∀ i (hi : i ≤ 𝒞.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ 𝒞.bondsWithin i hi ((𝒞.pi n ℓ.ord_le).unionSites X) →
        c ∉ 𝒞.bondsMeeting i hi (ℓ.componentInterior X 2) →
          V₀₁ i c.1 c.2 = V₀₂ i c.1 c.2 ∧ V₁ i c.1 c.2 = V₂ i c.1 c.2) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X)
          ((ℓ.labelSeqOn 𝔟 ((𝒞.pi n ℓ.ord_le).unionSites X)).centredMinimiser hG
            (ℓ.componentSupport X) Z₁ V₁) -
        plaquetteAction (ℓ.wilsonCollarWeight X)
          ((𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
            ((𝒞.pi n ℓ.ord_le).unionSites X)).centredMinimiser hG
              ((𝒞.pi n ℓ.ord_le).unionSites X) Z₂ V₂))‖ ≤
        A * (g ^ 2)⁻¹ * (𝒞.L * 𝒞.M * 𝒞.R n : ℝ) ^ 4 * ε ^ 2 *
          Real.exp (-(Q.δ₂ * 𝒞.M * 𝒞.R n / 32)) := by
  classical
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonBracket_sub_le_of_real hK
  obtain ⟨Cs, hCs, cs, hcs, HA⟩ := exists_norm_wilsonCollar_layer_sub_le hr hG K
  refine ⟨c, C, ϱ, Cs, cs, hc, hC, hCs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := HA Q
  have hδ₂ := Q.δ₂_pos
  refine ⟨C * (1 + 4 * A * C ^ 2) * ((L : ℝ) ^ 8 * 100 ^ 4), by positivity, ?_⟩
  intro 𝒞 𝔟 Kd' hcomp hϱ ε hε hεc hnum hδ n ℓ P X hX T₁ T₂ V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ aStar b hV₁ hV₂ hb
    hdata heq g
  obtain rfl := hnum.L_eq
  set W := (𝒞.pi n ℓ.ord_le).unionSites X
  let D := 𝔟.toCubeTestParams.freeSeq n ℓ.ord_le W
  let B := ℓ.labelSeqOn 𝔟 W
  have htop : D.Ω (n + 1) = ∅ := minimalSeq_Ω_succ
  have hσ (x) : D.toDomSeq.sc x ≤ n := DomainSeq.le_of_mem_Ω htop (DomainSeq.mem_Ω_of_sc_eq rfl)
  have hΩ : W \ ℓ.componentInterior X 2 ⊆ ℓ.Ω n := by
    have h : W \ ℓ.Ω n ⊆ ℓ.componentInterior X 2 :=
      hX.unionSites_sdiff_Ω_eq_componentInterior_two.subset
    exact fun x hx ↦ by_contra fun ho ↦ (mem_sdiff.1 hx).2
      (h (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, ho⟩))
  -- the collar lies in `Ω_n ⊆ Ω₁ ⊆ W⁺`
  have hWI : W \ ℓ.componentInterior X 2 ⊆ ℓ.componentSupport X := fun x hx ↦
    mem_componentSupport.2 ⟨(mem_sdiff.1 hx).1, ℓ.hasCollar_supportPlus.Ω_one_subset
      (ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt) (hΩ hx))⟩
  have hbI {i : ℕ} {hi : i ≤ 𝒞.k} {c : Fin 4 × Site (𝒞.cellNum i)} (hc' : c ∈ 𝒞.bondsWithin i hi W)
      (hI : c ∉ 𝒞.bondsMeeting i hi (ℓ.componentInterior X 2)) :
      c ∈ 𝒞.bondsWithin i hi (ℓ.componentSupport X) := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hc'
    exact Scales.mem_bondsWithin.2 ⟨hWI (mem_sdiff.2 ⟨h₁, fun h ↦ hI (Scales.mem_bondsMeeting.2
      (.inl h))⟩), hWI (mem_sdiff.2 ⟨h₂, fun h ↦ hI (Scales.mem_bondsMeeting.2 (.inr h))⟩)⟩
  -- in the shells the two sequences have the same domains
  have hBΩ {i : ℕ} (hi : i ≤ n) {x : Site 𝒞.size} (hx : x ∈ W \ ℓ.componentInterior X 2)
      (h : x ∈ D.Ω i) : x ∈ B.Ω i :=
    mem_inter.2 ⟨ℓ.toDomainSeq.Ω_anti hi (hΩ hx), h⟩
  have hbonds {i : ℕ} {hi : i ≤ 𝒞.k} {c : Fin 4 × Site (𝒞.cellNum i)} (hc : c ∈ B.layerBonds i hi)
      (hc' : c ∈ 𝒞.bondsWithin i hi W) (hI : c ∉ 𝒞.bondsMeeting i hi (ℓ.componentInterior X 2)) :
      c ∈ D.layerBonds i hi := by
    have hsub : B.Ω i ⊆ D.Ω i := DomainSeq.localisedSeq_Ω_subset_minimalSeq _
    obtain ⟨h, hl, hr⟩ := B.mem_layerBonds.1 hc
    obtain ⟨hl', hr'⟩ := Scales.mem_bondsWithin.1 hc'
    have hn (x) (hx : x ∈ D.Ω (i + 1)) : i + 1 ≤ n := DomainSeq.le_of_mem_Ω htop hx
    exact D.mem_layerBonds.2 ⟨h.imp (@hsub _) (@hsub _),
      fun h ↦ hl (hBΩ (hn _ h) (mem_sdiff.2 ⟨hl', fun h ↦ hI (Scales.mem_bondsMeeting.2
        (.inl h))⟩) h),
      fun h ↦ hr (hBΩ (hn _ h) (mem_sdiff.2 ⟨hr', fun h ↦ hI (Scales.mem_bondsMeeting.2
        (.inr h))⟩) h)⟩
  have hlayer := ℓ.norm_wilsonCollar_le_of_layers (P := P) (X := X) hσ D.toDomSeq.sc
    (U := B.centredMinimiser hG (ℓ.componentSupport X) Z₁ V₁) (U' := D.centredMinimiser hG W Z₂ V₂)
    (A := C * (1 + 4 * A * C ^ 2) * ε ^ 2) (δ := Q.δ₂ / 4) (eMc := 𝔟.eMc) fun l ↦ ?_
  · rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
    have hcount := hX.sum_collarSites_layer_decay_le (δ := Q.δ₂ / 4) (eMc := 𝔟.eMc)
      (by linarith) D.toDomSeq.sc
    refine (mul_le_mul_of_nonneg_left (hlayer.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcount (by positivity)) (Real.exp_pos _).le))
        (by positivity)).trans_eq ?_
    rw [show Q.δ₂ / 4 * 𝒞.M * 𝒞.R n / 8 = Q.δ₂ * 𝒞.M * 𝒞.R n / 32 by ring]
    ring
  -- one layer
  set d := (𝒞.M : ℝ) * 𝒞.R n / 4 + 27 * (𝒞.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)
  have hd : 0 ≤ d := by positivity
  have key := H hϱ hε hεc hV₁ hV₂ hb hdata zero_le_one
    (w := fun p ↦ if D.toDomSeq.sc p.1 = l then ℓ.wilsonCollarWeight X p else 0)
    (Q := (ℓ.collarSites P X).filter fun x ↦ D.toDomSeq.sc x = l) (fun p hp h0 ↦ ?_)
    ((one_mul _).trans_le (sum_le_sum fun x hx ↦ spacing_div_pow_le (sc_le_sc_of_mem fun h ↦
      hBΩ (hσ x) (mem_sdiff.1 (mem_filter.1 hx).1).1 h))) (one_mul _).le
    (A := 4 * A * C ^ 2) (x := Q.δ₂ / 4 / 2 * d) (by positivity) (by positivity) 1
    fun V₁' V₂' hnear hdata' U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ ?_
  · simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one] at key
    exact key.trans_eq (by ring)
  · have hl : D.toDomSeq.sc p.1 = l := by_contra fun h ↦ h0 (ite_eq_right h)
    replace h0 : ℓ.wilsonCollarWeight X p ≠ 0 := fun h ↦ h0 ((ite_eq_left hl).trans h)
    obtain ⟨h₁, ho, h⟩ := hX.wilsonCollar_margin hp h0
    have hW (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : z ∈ W := (mem_sdiff.1 (h z hz).1).1
    exact ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨(h _ (mem_plaqCorners_self ..)).1, ho⟩, hl⟩,
      by rw [ite_eq_left hl, h₁, abs_one], fun z hz ↦ hWI (h z hz).1, hW⟩
  · have hreal := HA 𝔟 hK hcomp hnum hX (V := V₁') (V' := V₂') (fun i hi c hc hc' hI ↦ ?_) hdata'
      hU₁ hU₂ (t := .mean) (t' := .mean) hax₁ hax₂ D.toDomSeq.sc (fun _ _ ↦ le_rfl) l
    · simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, mul_one]
      exact hreal.trans_eq (by
        rw [show 4 * (Q.δ₂ / 4 / 2 * d) = Q.δ₂ / 2 * d by ring]
        ring)
    · obtain ⟨h₀, h₁⟩ := heq i hi c hc hc' hI
      exact (hnear.agree i hi c (hV₁.layerBonds_subset i hi (mem_inter.2 ⟨hc, hbI hc' hI⟩))
        (hV₂.layerBonds_subset i hi (mem_inter.2 ⟨hbonds hc hc' hI, hc'⟩)) h₀ h₁).symm

end CoreLean.WilsonLoop
