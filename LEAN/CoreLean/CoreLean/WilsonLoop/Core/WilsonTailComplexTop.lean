module

public import CoreLean.WilsonLoop.Core.WilsonTailAtData
public import CoreLean.WilsonLoop.Core.WilsonTailOuter
public import CoreLean.WilsonLoop.Core.WilsonTailRealPoints

/-!
# The brackets of the Wilson tail in the last layer, at complex data

The brackets (2), (3) and (4) of `lem:wilson-tail`, for `lem:wilson-tail-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`).  All their plaquettes are based in the layer `n` of the
two sequences.  The two minimisers of a bracket are formed at complex data which are moves by at
most `C_dε` of data of `G` at the base, regular with the constant `ε`, and the data agree where
those of the real lemma do.  Then the bracket at the complex data has the bound of the real lemma,
with `ε` in the place of `a_⋆ + b` and a quarter of the rate.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonTop_sub_le_of_real`: a bracket in
  the last layer.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonBox_centred_sub_le`: (3), the box.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonFree_centred_sub_le`: (2), the
  free minimiser.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_wilsonOuter_centred_sub_le`: (4), the
  body.

## Implementation notes

A bracket is a holomorphic function of the values of the data at the bonds, where a value which is
the same for both minimisers is one variable.  The polydisc has the radius `4C_dε`, which does not
depend on the order `n`.  At its real points the data have their values in `G`, they are regular
with a multiple of `ε`, they agree where the complex data do, and on the shell they differ by a
multiple of `ε` (`Core/WilsonTailRealPoints.lean`).  So the real bracket applies there.  The quarter
of the rate is the loss in the estimate of a holomorphic function by its values at the real points.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`(2)–(4), `lem:holomorphic-estimates`(v),
  `def:box-pair`, `def:wilson-part`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField Label MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **A bracket of the Wilson tail in the last layer, at complex data** (Core,
`lem:wilson-tail-complex`): there are `c > 0`, `C ≥ 1` and `ϱ`, depending on the numbers of
`thm:minimiser` and `thm:background-field` only, with the following property for `M_c ≥ ϱ`.  Let
`V₁`, `V₂` be complex data within `C_dε`, `0 < ε ≤ c`, of data `V₀₁`, `V₀₂` which are regular with
the constant `ε` and satisfy the condition of the Wilson tail with `b ≤ ε`.  Let the plaquettes of
the weight `w`, `|w| ≤ 1`, lie in both supports and be based in `X^∼` and in the last domains `Ω_n`
of both sequences.  Let `C' ≥ C`.  If the bracket for `w` has the bound of `lem:wilson-tail` with a
constant `A` at all real data within `4C_dε` of `V₀₁`, `V₀₂` which agree where the given data do and
satisfy the condition of the Wilson tail with `a_⋆ = b = C'ε`, then that of the minimisers at `V₁`
and `V₂` is at most `(100⁴ + 1) C (1 + 4AC'²) g⁻² 𝒩_𝖻 ε² e^{-δMR_n/32}`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonTop_sub_le_of_real
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {eMc : ℕ}, ϱ ≤ (L : ℝ) ^ eMc →
    ∀ {𝒞 : CubeSystem} {he : eMc ≤ 𝒞.mT} {D₁ D₂ : DomainSeq 𝒞.toScales eMc he 27}
      {W₁ W₂ : Finset (Site 𝒞.size)}
      {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {ε : ℝ}, 0 < ε → ε ≤ c →
    ∀ {V₀₁ V₀₂ : Data G 𝒞.toScales} {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales}
      {V₁ V₂ : ComplexData N 𝒞.toScales},
      D₁.IsCentredMinimiserNear K Kd hr hG W₁ T₁ ε V₀₁ Z₁ V₁ →
      D₂.IsCentredMinimiserNear K Kd hr hG W₂ T₂ ε V₀₂ Z₂ V₂ →
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx}
      {aStar b : ℝ}, ℓ.IsSmallOld P X → b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b D₁ D₂ W₁ W₂ V₀₁ V₀₂ →
      D₁.Ω (n + 1) = ∅ → D₂.Ω (n + 1) = ∅ →
    ∀ {w : Site 𝒞.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → |w p| ≤ 1 ∧ p.1 ∈ ℓ.componentNbhd X 1 ∧
        plaqCorners p.1 p.2.1 p.2.2 ⊆ W₁ ∧ plaqCorners p.1 p.2.1 p.2.2 ⊆ W₂ ∧
        p.1 ∈ D₁.Ω n ∧ p.1 ∈ D₂.Ω n) →
    ∀ {C' A δ : ℝ}, C ≤ C' → 0 ≤ A → 0 ≤ δ →
    ∀ {j : Site 𝒞.size → ℕ}, (∀ x, j x ≤ n) → ∀ g : ℝ,
      (∀ V₁' V₂' : Data G 𝒞.toScales,
        IsRealPairNear T₁ T₂ V₀₁ V₀₂ V₁ V₂ (4 * (Kd.Cd * ε)) V₁' V₂' →
        ℓ.IsWilsonTailData X hr hG (C' * ε) (C' * ε) D₁ D₂ W₁ W₂ V₁' V₂' →
        ∀ U₁ U₂ : GField G 𝒞.size,
          IsMinimal hr D₁ W₁ hG K.a₀v V₁' (restrict W₁ U₁) →
          IsMinimal hr D₂ W₂ hG K.a₀v V₂' (restrict W₂ U₂) →
          D₁.IsAxialGaugeOn W₁ (TransportRule.mean 𝒞.toScales hr hG) hr V₁' (restrict W₁ U₁) →
          D₂.IsAxialGaugeOn W₂ (TransportRule.mean 𝒞.toScales hr hG) hr V₂' (restrict W₂ U₂) →
          ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w U₁.toConfig - plaquetteAction w U₂.toConfig)‖ ≤
            A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (C' * ε + C' * ε) ^ 2 *
              Real.exp (-(δ * 𝒞.M * 𝒞.R n / 8))) →
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction w (D₁.centredMinimiser hG W₁ Z₁ V₁) -
          plaquetteAction w (D₂.centredMinimiser hG W₂ Z₂ V₂))‖ ≤
        (100 ^ 4 + 1) * C * (1 + 4 * A * C' ^ 2) * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * ε ^ 2 *
          Real.exp (-(δ * 𝒞.M * 𝒞.R n / 32)) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonBracket_sub_le_of_real hK
  refine ⟨c, C, ϱ, hc, hC, ?_⟩
  intro eMc hϱ 𝒞 he D₁ D₂ W₁ W₂ T₁ T₂ ε hε hεc V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ hV₁ hV₂ n ℓ P X aStar b hX hb
    hdata hD₁ hD₂ w hw C' A δ hCC' hA hδ j hj g hreal
  have hC' : 0 ≤ C' := by linarith
  let Q := (ℓ.componentNbhd X 1).filter fun x ↦ x ∈ D₁.Ω n ∧ x ∈ D₂.Ω n
  have hsum {D : DomainSeq 𝒞.toScales eMc he 27} (hD : D.Ω (n + 1) = ∅)
      (hQ : ∀ x ∈ Q, x ∈ D.Ω n) :
      1 * ∑ x ∈ Q, (𝒞.spacing 0 / 𝒞.spacing (D.toDomSeq.sc x)) ^ 4 ≤
        (100 ^ 4 + 1) * ℓ.wilsonCount P X j := by
    rw [one_mul]
    refine (sum_congr rfl fun x hx ↦ ?_).trans_le
      (hX.sum_le_mul_wilsonCount (filter_subset _ _) hj)
    rw [D.toDomSeq.sc_eq_of_mem_of_succ_eq_empty (n := n) ((D.mem_toDomSeq_Ω ..).2 (hQ x hx)) (by
      ext y
      simp [hD])]
  have hcount : 0 ≤ ℓ.wilsonCount P X j := sum_nonneg fun x _ ↦ by positivity
  refine (H hϱ hε hεc hV₁ hV₂ hb hdata zero_le_one (fun p hp h0 ↦ ?_)
    (hsum hD₁ fun x hx ↦ (mem_filter.1 hx).2.1) (hsum hD₂ fun x hx ↦ (mem_filter.1 hx).2.2)
    (A := 4 * A * C' ^ 2) (x := δ * 𝒞.M * 𝒞.R n / 32) (by positivity) (by positivity) g
    fun V₁' V₂' hnear h U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ ?_).trans_eq (by ring)
  · obtain ⟨h₁, hx, hW₁, hW₂, hΩ₁, hΩ₂⟩ := hw p hp h0
    exact ⟨mem_filter.2 ⟨hx, hΩ₁, hΩ₂⟩, h₁, hW₁, hW₂⟩
  · have hle : C * ε ≤ C' * ε := by
      gcongr
    refine (hreal V₁' V₂' hnear (h.mono hle hle) U₁ U₂ hU₁ hU₂ hax₁ hax₂).trans ?_
    calc _ = 4 * A * C' ^ 2 * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * ε ^ 2 *
          Real.exp (-(4 * (δ * 𝒞.M * 𝒞.R n / 32))) := by
          rw [show -(4 * (δ * 𝒞.M * 𝒞.R n / 32)) = -(δ * 𝒞.M * 𝒞.R n / 8) by ring]
          ring
      _ ≤ _ := by
        gcongr
        linarith

/-- **The third bracket of the Wilson tail at complex data** (Core, `lem:wilson-tail-complex`,
`lem:wilson-tail`(3)): there are `c > 0`, `C ≥ 1`, `ϱ`, `C_s ≥ 1`, `c_s > 0`, which depend on the
numbers of `thm:minimiser` and `thm:background-field` only, and `A ≥ 0`, which depends also on the
comparison `Q`, with the following property for `M_c ≥ ϱ`.  Let `V₁`, `V₂` be complex
data within `C_dε`, `0 < ε ≤ c`, of data `V₀₁`, `V₀₂` which are regular on `X` with the constant
`ε`, let both pairs of data agree at the bonds with no end in the box `Λ_X`, and let the numbers for
`a_⋆ = b = Cε` be small (`IsWilsonTailNumbers`).  Then for the minimisers `c₁`, `c₂` about centres
at `V₀₁`, `V₀₂`

`g⁻²|A(χ_in - ζ_X, c₁[V₁]) - A(χ_in - ζ_X, c₂[V₂])| ≤ A g⁻² 𝒩_𝖻 ε² e^{-δ₂MR_n/32}`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonBox_centred_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {eMc : ℕ} {Kd' : BackgroundFieldNumbers}, K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ϱ ≤ (L : ℝ) ^ eMc →
    ∀ {𝒞 : CubeSystem} {he : eMc ≤ 𝒞.mT} {ε : ℝ}, 0 < ε → ε ≤ c →
      K.IsWilsonTailNumbers Q Kd' 𝒞 eMc K.M₁ Cs cs (C * ε) (C * ε) →
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {V₀₁ V₀₂ : Data G 𝒞.toScales}
      {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales} {V₁ V₂ : ComplexData N 𝒞.toScales},
      (minimalSeq 𝒞.toScales eMc K.M₁ ((𝒞.pi n ℓ.ord_le).unionSites X) he n
        ℓ.ord_le).IsCentredMinimiserNear K Kd hr hG ((𝒞.pi n ℓ.ord_le).unionSites X) T₁ ε V₀₁
          Z₁ V₁ →
      (minimalSeq 𝒞.toScales eMc K.M₁ ((𝒞.pi n ℓ.ord_le).unionSites X) he n
        ℓ.ord_le).IsCentredMinimiserNear K Kd hr hG ((𝒞.pi n ℓ.ord_le).unionSites X) T₂ ε V₀₂
          Z₂ V₂ →
      (∀ i (hi : i ≤ 𝒞.k), ∀ c ∈ (minimalSeq 𝒞.toScales eMc K.M₁
          ((𝒞.pi n ℓ.ord_le).unionSites X) he n ℓ.ord_le).layerBonds i hi,
        c ∈ 𝒞.bondsWithin i hi ((𝒞.pi n ℓ.ord_le).unionSites X) →
        c ∉ 𝒞.bondsMeeting i hi (ℓ.treatedBox P X) →
          V₀₁ i c.1 c.2 = V₀₂ i c.1 c.2 ∧ V₁ i c.1 c.2 = V₂ i c.1 c.2) →
    ∀ (j : Site 𝒞.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X)
          ((minimalSeq 𝒞.toScales eMc K.M₁ ((𝒞.pi n ℓ.ord_le).unionSites X) he n
            ℓ.ord_le).centredMinimiser hG ((𝒞.pi n ℓ.ord_le).unionSites X) Z₁ V₁) -
        plaquetteAction (ℓ.wilsonInnerWeight X - ℓ.boxActionWeight X)
          ((minimalSeq 𝒞.toScales eMc K.M₁ ((𝒞.pi n ℓ.ord_le).unionSites X) he n
            ℓ.ord_le).centredMinimiser hG ((𝒞.pi n ℓ.ord_le).unionSites X) Z₂ V₂))‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * ε ^ 2 *
          Real.exp (-(Q.δ₂ * 𝒞.M * 𝒞.R n / 32)) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonTop_sub_le_of_real hK
  obtain ⟨Cs, hCs, cs, hcs, HA⟩ := exists_norm_wilsonBox_sub_le hr hG K
  refine ⟨c, C, ϱ, Cs, cs, hc, hC, hCs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := HA Q
  refine ⟨(100 ^ 4 + 1) * C * (1 + 4 * A * C ^ 2), by positivity, ?_⟩
  intro eMc Kd' hcomp hϱ 𝒞 he ε hε hεc hnum n ℓ P X hX T₁ T₂ V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ hV₁ hV₂ hout j hj
    g
  have hM₁ : K.M₁ ≤ 𝒞.L ^ eMc := (Nat.le_mul_of_pos_left _ K.R₂_pos).trans hnum.R₂_mul_M₁_le
  refine H hϱ hε hεc hV₁ hV₂ hX hε.le (IsWilsonTailData.of_eq (aStar := ε / 2)
    (hV₁.regular.mono (by linarith)) (hV₂.regular.mono (by linarith)) fun i hi c hc _ hw _ hs ↦
      (hout i hi c hc hw (disjoint_right.1 (Scales.disjoint_bondsMeeting_bondsWithin
        (disjoint_sdiff.mono_left hX.treatedBox_subset_componentInterior_two)) hs)).1)
    minimalSeq_Ω_succ minimalSeq_Ω_succ (fun p hp h0 ↦ ?_) le_rfl hA Q.δ₂_pos.le hj g
    fun V₁' V₂' hnear hdata U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ HA hK hcomp hnum hX (fun i hi c hc hw hb ↦ ?_)
      hdata hU₁ hU₂ (t := .mean) (t' := .mean) hax₁ hax₂ j hj g
  · obtain ⟨h₀, h₁⟩ := wilsonInnerWeight_sub_boxActionWeight_mem_Icc (ℓ := ℓ) (X := X) p
    obtain ⟨hi, hp'⟩ := wilsonInnerWeight_eq_one_of_sub_boxActionWeight_ne_zero h0
    have hW := (mem_plaquettesIn.1 (mem_filter.1 (hp' hp)).1).2
    have hsc := (wilsonRegion_distance (heMc := he) hnum.le_L hnum.eMc_le_eM₂ hM₁ (hp' hp)
      (hi.trans_ne one_ne_zero) (mem_plaqCorners_self _ _ _)).2.1
    have hΩ := minimalSeq_Ω_mono wilsonRegion_subset n (DomainSeq.mem_Ω_of_sc_eq hsc)
    exact ⟨abs_le.2 ⟨by linarith, h₁⟩,
      ℓ.unionSites_subset_componentNbhd X (hW (mem_plaqCorners_self _ _ _)), hW, hW, hΩ, hΩ⟩
  · have hm := mem_inter.2 ⟨hc, hw⟩
    obtain ⟨h₀, h₁⟩ := hout i hi c hc hw hb
    exact (hnear.agree i hi c (hV₁.layerBonds_subset i hi hm) (hV₂.layerBonds_subset i hi hm)
      h₀ h₁).symm

/-- **The second bracket of the Wilson tail at complex data** (Core, `lem:wilson-tail-complex`,
`lem:wilson-tail`(2)): with constants as in
`HasSupportMovedMinimiser.exists_norm_wilsonBox_centred_sub_le`, let `V₁` be complex data within
`C_dε` of regular data `V₀₁` for the new sequence on the enlarged body, and `V₂` complex data within
`C_dε` of regular data `V₀₂` for the free sequence on `X`.  Let the data at the base satisfy the
condition of the Wilson tail with `b ≤ ε`, and let `V₀₂` be within `b` of the straight continuation
of `V₀₁` from the order `n`.  Let both pairs agree at the bonds of the layer `n` of the free
sequence in `X`.  Then

`g⁻²|A(χ_in, c₁[V₁]) - A(χ_in, c₂[V₂])| ≤ A g⁻² 𝒩_𝖻 ε² e^{-δ₂MR_n/32}`.

In `def:wilson-part`, `V₁` are the averages of the configuration of the pair, and `V₂` is their
straight continuation. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonFree_centred_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {𝒞 : CubeSystem} (𝔟 : BoundaryParams 𝒞 G) {Kd' : BackgroundFieldNumbers},
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd' Q → ϱ ≤ (L : ℝ) ^ 𝔟.eMc →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ c →
    ∀ (hnum : K.IsWilsonTailNumbers Q Kd' 𝒞 𝔟.eMc 𝔟.M₁ Cs cs (C * ε) (C * ε)),
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (𝒞.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {V₀₁ V₀₂ : Data G 𝒞.toScales}
      {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales} {V₁ V₂ : ComplexData N 𝒞.toScales} {aStar b : ℝ},
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) T₁ ε V₀₁ Z₁ V₁ →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((𝒞.pi n ℓ.ord_le).unionSites X)).IsCentredMinimiserNear K Kd hr hG
          ((𝒞.pi n ℓ.ord_le).unionSites X) T₂ ε V₀₂ Z₂ V₂ →
      b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((𝒞.pi n ℓ.ord_le).unionSites X))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) ((𝒞.pi n ℓ.ord_le).unionSites X) V₀₁ V₀₂ →
      (∀ c ∈ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((𝒞.pi n ℓ.ord_le).unionSites X)).layerBonds n ℓ.ord_le,
        c ∈ 𝒞.bondsWithin n ℓ.ord_le ((𝒞.pi n ℓ.ord_le).unionSites X) →
          V₀₁ n c.1 c.2 = V₀₂ n c.1 c.2 ∧ V₁ n c.1 c.2 = V₂ n c.1 c.2) →
      (∀ i (hi : i ≤ 𝒞.k), ∀ c ∈ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((𝒞.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ 𝒞.bondsWithin i hi ((𝒞.pi n ℓ.ord_le).unionSites X) →
        bondDeviation (V₀₂ i) (cubeData 𝒞 hr n ℓ.ord_le (V₀₁ n) i) c ≤ ENNReal.ofReal b) →
    ∀ (j : Site 𝒞.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonInnerWeight X)
          ((h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).centredMinimiser hG
            (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) Z₁ V₁) -
        plaquetteAction (ℓ.wilsonInnerWeight X)
          ((𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
            ((𝒞.pi n ℓ.ord_le).unionSites X)).centredMinimiser hG
              ((𝒞.pi n ℓ.ord_le).unionSites X) Z₂ V₂))‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * ε ^ 2 *
          Real.exp (-(Q.δ₂ * 𝒞.M * 𝒞.R n / 32)) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonTop_sub_le_of_real hK
  have hCd := Kd.one_le_Cd
  let C' := max C (16 * Kd.Cd + 1)
  have hCC' : C ≤ C' := le_max_left _ _
  obtain ⟨Cs, hCs, cs, hcs, HA⟩ := exists_norm_wilsonFree_sub_le hr hG K
  refine ⟨min c (1 / (4 * Kd.Cd)), C', ϱ, Cs, cs, by positivity, hC.trans hCC', hCs, hcs,
    fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := HA Q
  refine ⟨(100 ^ 4 + 1) * C * (1 + 4 * A * C' ^ 2), by positivity, ?_⟩
  intro 𝒞 𝔟 Kd' hcomp hϱ ε hε hεc hnum n ℓ P X 𝒳 h𝒳 hX𝒳 T₁ T₂ V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ aStar b hV₁
    hV₂ hb hdata heq hlow j hj g
  obtain ⟨hεc, hε₁⟩ := le_min_iff.1 hεc
  rw [le_div_iff₀ (by positivity)] at hε₁
  have hX := h𝒳 X hX𝒳
  set W := (𝒞.pi n ℓ.ord_le).unionSites X
  have hWB : W ⊆ ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 :=
    unionSites_subset_bodyDomain.trans_eq
      (inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX𝒳 (by norm_num : 2 ≤ 3))).symm
  have hWΩ := h𝒳.unionSites_subset_newSeqOn_Ω hX𝒳 𝔟 hnum.le_L
  have htop : (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  -- the bonds of `T^{(n)}` in `X` are bonds of the layer `n` of the new sequence
  have hT₁ {c : Fin 4 × Site (𝒞.cellNum n)} (hc : c ∈ 𝒞.bondsWithin n ℓ.ord_le W) :
      c ∈ T₁ n ℓ.ord_le :=
    hV₁.layerBonds_subset n ℓ.ord_le (mem_inter.2 ⟨DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω
      htop (Scales.bondsWithin_mono hWΩ hc), Scales.bondsWithin_mono hWB hc⟩)
  refine H hϱ hε hεc hV₁ hV₂ hX hb hdata htop minimalSeq_Ω_succ (fun p hp h0 ↦ ?_) hCC' hA
    Q.δ₂_pos.le hj g fun V₁' V₂' hnear hdata' U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ HA 𝔟 hK hcomp hnum h𝒳 hX𝒳
      (fun c hc hw ↦ ?_) (fun i hi c hc hw ↦ ?_) hdata' hU₁ hU₂ (t := .mean) (t' := .mean) hax₁
      hax₂ j hj g
  · have h := of_not_not (fun hn ↦ h0 (ite_eq_right hn))
    have hc (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
      mem_and_sc_freeSeq_eq_and_le_siteDist 𝔟 hnum.le_L (hn := ℓ.ord_le) (h z hz)
    have hz := hc p.1 (mem_plaqCorners_self _ _ _)
    exact ⟨by unfold wilsonInnerWeight; split <;> norm_num,
      ℓ.unionSites_subset_componentNbhd X hz.1, fun z hz ↦ hWB (hc z hz).1, fun z hz ↦ (hc z hz).1,
      hWΩ hz.1, DomainSeq.mem_Ω_of_sc_eq hz.2.1⟩
  · obtain ⟨h₀, h₁⟩ := heq c hc hw
    exact (hnear.agree n ℓ.ord_le c (hT₁ hw)
      (hV₂.layerBonds_subset n ℓ.ord_le (mem_inter.2 ⟨hc, hw⟩)) h₀ h₁).symm
  · -- the data on the lower layers stay near the straight continuation
    refine (hnear.bondDeviation_cubeData_le hG (by positivity) (by linarith) hdata.nonneg
      ((CubeGrid.isUnion_unionSites X).of_dvd (𝒞.cells_side_dvd_pi ℓ.ord_le)) (fun c hc ↦ hT₁ hc)
      (DomainSeq.le_of_mem_layerBonds minimalSeq_Ω_succ hc) hw
      (hV₂.layerBonds_subset i hi (mem_inter.2 ⟨hc, hw⟩)) (hlow i hi c hc hw)).trans
        (ENNReal.ofReal_le_ofReal ?_)
    have : (16 * Kd.Cd + 1) * ε ≤ C' * ε := by
      gcongr
      exact le_max_right _ _
    linarith

/-- **The fourth bracket of the Wilson tail at complex data** (Core, `lem:wilson-tail-complex`,
`lem:wilson-tail`(4)): with constants as in
`HasSupportMovedMinimiser.exists_norm_wilsonBox_centred_sub_le`, let `V₁` be complex data within
`C_dε` of regular data `V₀₁` for the new sequence on the enlarged body, and `V₂` complex data within
`C_dε` of regular data `V₀₂` for the label on the body, on its support `𝖻_X ∩ W⁺`.  Let the data
at the base satisfy the condition of the Wilson tail with `b ≤ ε`, and let both pairs agree at the
bonds of `T^{(n)}` in the last domain of the body off the second shrink of `X`.  Then

`g⁻²|A(χ_out, c₁[V₁]) - A(χ_out, c₂[V₂])| ≤ A g⁻² 𝒩_𝖻 ε² e^{-δ₂MR_n/32}`. -/
theorem HasSupportMovedMinimiser.exists_norm_wilsonOuter_centred_sub_le
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ c C ϱ Cs cs : ℝ, 0 < c ∧ 1 ≤ C ∧ 1 ≤ Cs ∧ 0 < cs ∧
    ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {𝒞 : CubeSystem} (𝔟 : BoundaryParams 𝒞 G) {Kd' : BackgroundFieldNumbers},
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd' Q → ϱ ≤ (L : ℝ) ^ 𝔟.eMc →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ c →
    ∀ (hnum : K.IsWilsonTailNumbers Q Kd' 𝒞 𝔟.eMc 𝔟.M₁ Cs cs (C * ε) (C * ε)),
    ∀ {n : ℕ} {ℓ : Label 𝒞 n} {P : OperationParams} {X : Finset (𝒞.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (𝒞.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {T₁ T₂ : ∀ i, i ≤ 𝒞.k → Finset (Fin 4 × Site (𝒞.cellNum i))} {V₀₁ V₀₂ : Data G 𝒞.toScales}
      {Z₁ Z₂ : MinimiserCentre G 𝒞.toScales} {V₁ V₂ : ComplexData N 𝒞.toScales} {aStar b : ℝ},
      (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) T₁ ε V₀₁ Z₁ V₁ →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsCentredMinimiserNear K Kd hr hG
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) T₂ ε V₀₂ Z₂ V₂ →
      b ≤ ε →
      ℓ.IsWilsonTailData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2))
        (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)) (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) V₀₁ V₀₂ →
      (∀ c ∈ 𝒞.bondsWithin n ℓ.ord_le
          (minimalDomain 𝒞.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2),
        V₀₁ n c.1 c.2 = V₀₂ n c.1 c.2 ∧ V₁ n c.1 c.2 = V₂ n c.1 c.2) →
    ∀ (j : Site 𝒞.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonOuterWeight X)
          ((h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).centredMinimiser hG
            (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) Z₁ V₁) -
        plaquetteAction (ℓ.wilsonOuterWeight X)
          ((ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).centredMinimiser hG
            (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus) Z₂ V₂))‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * ε ^ 2 *
          Real.exp (-(Q.δ₂ * 𝒞.M * 𝒞.R n / 32)) := by
  obtain ⟨c, C, ϱ, hc, hC, H⟩ := hS.exists_norm_wilsonTop_sub_le_of_real hK
  obtain ⟨Cs, hCs, cs, hcs, HA⟩ := exists_norm_wilsonOuter_sub_le hr hG K
  refine ⟨c, C, ϱ, Cs, cs, hc, hC, hCs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, HA⟩ := HA Q
  refine ⟨(100 ^ 4 + 1) * C * (1 + 4 * A * C ^ 2), by positivity, ?_⟩
  intro 𝒞 𝔟 Kd' hcomp hϱ ε hε hεc hnum n ℓ P X 𝒳 h𝒳 hX𝒳 T₁ T₂ V₀₁ V₀₂ Z₁ Z₂ V₁ V₂ aStar b hV₁
    hV₂ hb hdata heq j hj g
  have hX := h𝒳 X hX𝒳
  have hn := hX.oldOrder_lt
  set Z := minimalDomain 𝒞.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2
  have hZB : Z ⊆ ℓ.bodyDomain X 0 := sdiff_subset.trans (minimalDomain_subset (by omega))
  -- the region lies in `Ω_n`, hence in `W⁺`
  have hZ₂ : Z ⊆ ℓ.bodyDomain X 0 ∩ ℓ.supportPlus := subset_inter hZB
    ((hX.outerRegion_subset_Ω 𝔟).trans
      ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hn)).trans ℓ.hasCollar_supportPlus.Ω_one_subset))
  have hZ₁ : Z ⊆ ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳 :=
    (hZB.trans (bodyDomain_mono (by norm_num))).trans_eq
      (inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX𝒳 (by norm_num : 2 ≤ 3))).symm
  have hΩ₁ := h𝒳.outerRegion_subset_newSeqOn_Ω hX𝒳 𝔟 hnum.le_L
  have hΩ₂ := hX.outerRegion_subset_labelSeqOn_Ω 𝔟
  have htop₁ : (h𝒳.newSeqOn 𝔟 hnum.le_L (ℓ.bodyDomain X 2)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  have htop₂ : (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).Ω (n + 1) = ∅ :=
    DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)
  refine H hϱ hε hεc hV₁ hV₂ hX hb hdata htop₁ htop₂ (fun p hp h0 ↦ ?_) le_rfl hA
    Q.δ₂_pos.le hj g fun V₁' V₂' hnear hdata' U₁ U₂ hU₁ hU₂ hax₁ hax₂ ↦ HA 𝔟 hK hcomp hnum h𝒳 hX𝒳
      (fun c hc ↦ ?_) hdata' hU₁ hU₂ (t := .mean) (t' := .mean) hax₁ hax₂ j hj g
  · obtain ⟨hx, h₁, h⟩ := hX.wilsonOuter_margin 𝔟 hnum.le_L p hp h0
    have hZ (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : z ∈ Z := by
      by_contra hn
      have := h z hz z (mem_compl.2 hn)
      rw [dinf_self] at this
      have := 𝒞.one_le_M_mul_R_mul_pow n
      omega
    have hz := hZ p.1 (mem_plaqCorners_self _ _ _)
    exact ⟨by rw [h₁, abs_one], hx, fun z hz ↦ hZ₁ (hZ z hz), fun z hz ↦ hZ₂ (hZ z hz), hΩ₁ hz,
      hΩ₂ hz⟩
  · obtain ⟨h₀, h₁⟩ := heq c hc
    exact (hnear.agree n ℓ.ord_le c
      (hV₁.layerBonds_subset n ℓ.ord_le (mem_inter.2
        ⟨DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω htop₁ (Scales.bondsWithin_mono hΩ₁ hc),
          Scales.bondsWithin_mono hZ₁ hc⟩))
      (hV₂.layerBonds_subset n ℓ.ord_le (mem_inter.2
        ⟨DomainSeq.mem_layerBonds_of_mem_bondsWithin_Ω htop₂ (Scales.bondsWithin_mono hΩ₂ hc),
          Scales.bondsWithin_mono hZ₂ hc⟩)) h₀ h₁).symm

end CoreLean.WilsonLoop
