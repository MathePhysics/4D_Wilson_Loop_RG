module

public import CoreLean.WilsonLoop.Core.ShellComparison
public import CoreLean.WilsonLoop.Core.WilsonTailFree

/-!
# The label and box minimisers on the collar — `lem:wilson-tail`(5)

## Main statements

* `MinimiserConstants.exists_norm_wilsonCollar_layer_sub_le` estimates the fifth bracket in one
  layer, and `Label.norm_wilsonCollar_le_of_layers` sums such bounds, for arbitrary configurations.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le_sum` estimates the fifth bracket by a sum
  over the sites of the shells of `X`, with the gain of the weighted distance across the layers.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le_pow`: the sum is at most `C(L M R_n)⁴`, so
  that the bracket is exponentially small in `M R_n`, uniformly in `n`.
* `MinimiserConstants.exists_norm_wilsonCollar_sub_le`: the form with a count `𝒩_𝖻` in any layers.

## Implementation notes

Keep the two outer shells of `X` on the grid `𝗋_n`. The label has layer `n` there before
localisation. Both localisations retain the lower layers at the outer edge of `X`. The
only new bonds of the restriction lie near the *inner* edge of the two shells.

The last form has the factor `𝒩_𝖻 e^{-δ₂MR_n/8}`.  When the layers are those of the sequences
localised to `X`, the count `𝒩_𝖻` contains the fine layers next to the complement of `X` and is at
least `(M L^n)³` (`Label.IsSmallOld.pow_three_le_wilsonCount`, `Core/CollarCount.lean`), so that the
factor is not small uniformly in `n`.  The first theorem therefore keeps the gain of the
weighted distance across the layers (`Core/CollarLayers.lean`), and the second one sums it.

The estimate in one layer is `MinimiserConstants.exists_norm_shell_layer_sub_le`
(`Core/ShellComparison.lean`) for the label localised to `X`, the depth `2` and `m = 1`.

## References

Core, `lem:wilson-tail`(5), `def:label-data`(i),(iii), `def:box-pair`, `lem:reduced-regions`(ii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "I" => Label.componentInterior ℓ X 2
local notation "Z" => W \ I
local notation "width" => C.M * C.R n * C.L ^ n

namespace Label

/-- `0 ≤ χ_coll ≤ 1`: the plaquettes of `χ_in` have their corners in `X`. -/
theorem wilsonCollarWeight_mem_Icc (p : Site C.size × Fin 4 × Fin 4) :
    ℓ.wilsonCollarWeight X p ∈ Set.Icc (0 : ℝ) 1 := by
  have h₀ := ℓ.wilsonInnerWeight_nonneg (X := X) p
  have h₁ := ℓ.wilsonInnerWeight_le_one (X := X) p
  by_cases h : plaqCorners p.1 p.2.1 p.2.2 ⊆ W
  · simp only [wilsonCollarWeight, Pi.sub_apply, ite_eq_left h]
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  · obtain ⟨z, hz, hzX⟩ := not_subset.1 h
    simp [wilsonCollarWeight, ite_eq_right h, wilsonInnerWeight_eq_zero_of_notMem hz hzX]

/-- **The inner edge of the two shells** (Core, `lem:wilson-tail`(5)). Discarded cubes
are two shell widths from the exterior, so even the far corner of a collar plaquette
is more than one width from them. -/
theorem IsSmallOld.wilsonCollar_margin (hX : ℓ.IsSmallOld P X)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2) (hw : ℓ.wilsonCollarWeight X p ≠ 0) :
    ℓ.wilsonCollarWeight X p = 1 ∧ p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 ∧
    ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, z ∈ Z ∧ (∀ y ∈ I, width < dinf y z) ∧
      ∃ y ∉ W, 2 * dinf z y ≤ width + 2 := by
  obtain ⟨hW, ho, hi⟩ :=
    hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p) id hp hw
  refine ⟨by simp [wilsonCollarWeight, hW, hi], ho, fun z hz ↦ ?_⟩
  have hd := distGE_componentInterior (ℓ := ℓ) X 2
  obtain ⟨v, hv, hzv⟩ := exists_dinf_le_of_wilsonInnerWeight_eq_zero hp.ne hi hz
  have far (y) (hy : y ∈ I) : width < dinf y z := by
    have := hd y hy v (mem_compl.2 hv)
    have := dinf_triangle y z v
    have := C.two_mul_pow_le_M_mul_R_mul_pow n n
    have := pow_pos C.L_pos n
    omega
  exact ⟨mem_sdiff.2 ⟨hW hz, fun h ↦ by simpa using far z h⟩, far, v, hv, hzv⟩

variable (ℓ P X) in
/-- The sites of the two outer shells `X ∖ X^{∼-2}` of the component outside the old region
(Core, `lem:wilson-tail`(5)): they contain the base points of the plaquettes of `χ_coll`. -/
def collarSites : Finset (Site C.size) :=
  Z \ ℓ.oldNbhd X (P.oldOrder n) 0

/-- **Summing the fifth bracket** (Core, `lem:wilson-tail`(5)), for arbitrary configurations: bounds
in the layers `l ≤ n` of a layer function `σ` with the factor
`e^{-δ/2 (MR_n/4 + ½ 27M_c(n - l - 2))}` give the bound by a sum over the sites of the shells. -/
theorem norm_wilsonCollar_le_of_layers {U U' : Config N C.size} {σ : Site C.size → ℕ}
    (hσ : ∀ x, σ x ≤ n) (j : Site C.size → ℕ) {A δ : ℝ} {eMc : ℕ}
    (H : ∀ l : ℕ, ‖plaquetteAction (fun p ↦ if σ p.1 = l then ℓ.wilsonCollarWeight X p else 0) U -
        plaquetteAction (fun p ↦ if σ p.1 = l then ℓ.wilsonCollarWeight X p else 0) U'‖ ≤
      A * (∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦ σ x = l),
        (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(δ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ eMc / 2 * ((n - l - 2 : ℕ) : ℝ))))) :
    ‖plaquetteAction (ℓ.wilsonCollarWeight X) U - plaquetteAction (ℓ.wilsonCollarWeight X) U'‖ ≤
      A * (∑ x ∈ ℓ.collarSites P X, (C.spacing 0 / C.spacing (j x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ))))) *
          Real.exp (-(δ * C.M * C.R n / 8)) := by
  have h := norm_plaquetteAction_sub_le_of_layers (T := ℓ.collarSites P X) (R := C.M * C.R n)
    (M := (C.L : ℝ) ^ eMc) hσ j H
  rwa [← mul_assoc δ] at h

/-- **The sum over the fine layers of the shells** (Core, `lem:wilson-tail`(5),
`def:minimal-sequence`): for `32 log L ≤ 27 δM_c` the decay across the layers beats their count, and
the sum of `norm_wilsonCollar_le_of_layers` is at most `L⁸ (100 L M R_n)⁴`. -/
theorem IsSmallOld.sum_collarSites_layer_decay_le (hX : ℓ.IsSmallOld P X) {δ : ℝ} {eMc : ℕ}
    (hδ : 32 * Real.log C.L ≤ 27 * δ * (C.L : ℝ) ^ eMc) (σ : Site C.size → ℕ) :
    ∑ x ∈ ℓ.collarSites P X, (C.spacing 0 / C.spacing (σ x)) ^ 4 *
        Real.exp (-(δ / 4 * (27 * (C.L : ℝ) ^ eMc * ((n - σ x - 2 : ℕ) : ℝ)))) ≤
      C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4 :=
  hX.sum_layer_decay_le (sdiff_subset.trans sdiff_subset) hδ σ

end Label

namespace MinimiserConstants

open Label

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The fifth bracket of the Wilson tail in one layer** (Core, `lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
For the plaquettes of `χ_coll` based in the layer `l` of the sequence of the box, the path from the
outer collar to the changed bonds crosses the layers between `l` and `n`, so the bound has the decay
`e^{-δ₂/2 (MR_n/4 + ½ 27M_c(n - l - 2))}`. The constants depend only on those of the minimisers,
and `A` also on those of their comparison. -/
theorem exists_norm_wilsonCollar_layer_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ l : ℕ,
      ‖plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then ℓ.wilsonCollarWeight X p
            else 0) U.toConfig -
        plaquetteAction (fun p ↦ if (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc p.1 = l then ℓ.wilsonCollarWeight X p
            else 0) U'.toConfig‖ ≤
        A * (aStar + b) ^ 2 * (∑ x ∈ (ℓ.collarSites P X).filter (fun x ↦
          (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
            ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x = l),
              (C.spacing 0 / C.spacing (j x)) ^ 4) *
          Real.exp (-(Q.δ₂ / 2 * ((C.M : ℝ) * C.R n / 4 +
            27 * (C.L : ℝ) ^ 𝔟.eMc / 2 * ((n - l - 2 : ℕ) : ℝ)))) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_shell_layer_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V' hlabel hdata U U' t t' hU hU' hax hax' j hj l
  obtain rfl := hnum.L_eq
  have ha := hnum.aStar_nonneg
  have hb := hdata.nonneg
  have hΩ : (C.pi n ℓ.ord_le).unionSites X \ ℓ.componentInterior X 2 ⊆ ℓ.Ω n := by
    rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two]
    exact fun x hx ↦ by_contra fun ho ↦
      (mem_sdiff.1 hx).2 (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, ho⟩)
  have hnum₀ : K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs a 0 :=
    { hnum with
      le_aCirc := by linarith [hnum.le_aCirc]
      le_radius := by linarith [hnum.le_radius] }
  have hsub (i) (hi : i ≤ n) :
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).Ω i \
        ℓ.componentInterior X 2 ⊆ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).Ω i := by
    intro x hx
    obtain ⟨hxD, hxI⟩ := mem_sdiff.1 hx
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · simp [(ℓ.labelSeqOn 𝔟 _).Ω_zero]
    have hxW := hxD
    rw [CubeTestParams.freeSeq, minimalSeq_Ω_of_le hi] at hxW
    exact mem_inter.2 ⟨ℓ.toDomainSeq.Ω_anti hi (hΩ (mem_sdiff.2
      ⟨minimalDomain_subset hi₀ hxW, hxI⟩)), hxD⟩
  refine (H 𝔟 hK hcomp hnum₀ hX (k := 2) (m := 1) le_rfl
    (B := ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
    (fun i ↦ DomainSeq.localisedSeq_Ω_subset_minimalSeq i) hsub
    (fun he ↦ by exact ⟨hnum.supportPlusOn ℓ (CubeGrid.isUnion_unionSites X) he, rfl⟩)
    (fun x hx ↦ mem_componentSupport.2 ⟨(mem_sdiff.1 hx).1, ℓ.hasCollar_supportPlus.Ω_one_subset
      (ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt) (hΩ hx))⟩) hlabel
    hdata.regular_left hdata.regular_right hU hU' hax hax' (w := ℓ.wilsonCollarWeight X)
    (T := ℓ.collarSites P X) (fun p ↦ (wilsonCollarWeight_mem_Icc p).1)
    (fun p ↦ (wilsonCollarWeight_mem_Icc p).2) (fun p hp hw ↦ ?_) j hj l).trans ?_
  · obtain ⟨-, ho, h⟩ := hX.wilsonCollar_margin hp hw
    refine ⟨mem_sdiff.2 ⟨(h _ (mem_plaqCorners_self ..)).1, ho⟩, fun z hz ↦ ?_⟩
    obtain ⟨hz, -, y, hy, hzy⟩ := h z hz
    exact ⟨(mem_sdiff.1 hz).1, y, hy, by rwa [one_mul]⟩
  · gcongr
    exact le_add_of_nonneg_right hb

/-- **The fifth bracket of the Wilson tail as a sum over the sites of the component** (Core,
`lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
The count allows the layer of either localisation on `X` or any lower index.
A site of a layer `i` of the sequence of the box has the factor `exp(-¼ δ₂ · 27 M_c (n - i - 2))`:
the path from the outer collar to the changed bonds crosses the layers between `i` and `n`. The
constants depend only on those of the minimisers, and `A` also on those of their comparison. -/
theorem exists_norm_wilsonCollar_sub_le_sum [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (∑ x ∈ ℓ.collarSites P X,
          (C.spacing 0 / C.spacing (j x)) ^ 4 * Real.exp (-(Q.δ₂ / 4 * (27 * (C.L : ℝ) ^ 𝔟.eMc *
            ((n - (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
              ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x - 2 : ℕ) : ℝ))))) *
            (aStar + b) ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_layer_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V' hlabel hdata U U' t t' hU hU' hax hax' j hj g
  have hσ (x) : (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x ≤ n :=
    DomainSeq.le_of_mem_Ω minimalSeq_Ω_succ ((DomainSeq.toDomSeq _).mem_iff _ _ |>.2 le_rfl)
  have hle := norm_wilsonCollar_le_of_layers hσ j
    (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' j hj)
  rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

/-- **The fifth bracket of the Wilson tail** (Core, `lem:wilson-tail`(5)).
The data `V` of the label and `V'` of the box are arbitrary data which agree on the bonds of the
label localised to `X` off the second shrink on `𝗋_n`. In `def:label-data`(i),(iii) and
`def:box-pair` both are there the straight continuation of one field on `T^{(n)}`
(`Label.WilsonTailDataAgree.collarBonds`).
The minimiser of the label lives on `X ∩ W⁺`, which contains the tested plaquettes, as these lie in
`Ω_n`; that of the box lives on `X`.
The count allows the layer of either localisation on `X` or any lower index. -/
theorem exists_norm_wilsonCollar_sub_le [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ (j : Site C.size → ℕ), (∀ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      j x ≤ (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc x) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_sub_le_sum hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum n ℓ P X hX V V' hlabel hdata U U' t t'
    hU hU' hax hax' j hj g
  refine (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' j hj g).trans ?_
  have hδ := Q.δ₂_pos
  unfold wilsonCount
  gcongr ?_ * _ * _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_le_sum fun x _ ↦ mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2
    (neg_nonpos.2 (by positivity)))).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (sdiff_subset_sdiff (sdiff_subset.trans (ℓ.unionSites_subset_componentNbhd X)) Subset.rfl)
    fun _ _ _ ↦ by positivity

/-- **The fifth bracket of the Wilson tail, uniformly in the scale** (Core, `lem:wilson-tail`(5)):
the sum over the fine layers next to the complement of `X` is at most `C (L M R_n)⁴`, as the decay
rate beats the growth `L⁴` of the count from one layer to the next.  The condition for this,
`32 log L ≤ 27 δ₂ M_c`, is `27 δ_⋆ M_c ≥ 8 log L` of `def:minimal-sequence` with `δ_⋆ = δ₂/4`.  So
the bracket is at most `A g⁻² (L M R_n)⁴ (a_⋆ + b)² e^{-δ₂ M R_n / 8}`, with a constant which
depends only on those of the minimisers and of their comparison, not on `n`. -/
theorem exists_norm_wilsonCollar_sub_le_pow [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G) {Kd : BackgroundFieldNumbers},
      K.IsMinimalOrbit hr hG → K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q →
    ∀ {aStar b : ℝ}, K.IsWilsonTailNumbers Q Kd C 𝔟.eMc 𝔟.M₁ Cs cs aStar b →
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ 𝔟.eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsSmallOld P X →
    ∀ {V V' : Data G C.toScales},
      (∀ i (hi : i ≤ C.k), ∀ c ∈ (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi,
        c ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        c ∉ C.bondsMeeting i hi (ℓ.componentInterior X 2) →
        V' i c.1 c.2 = V i c.1 c.2) →
      ℓ.IsWilsonTailData X hr hG aStar b (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) ((C.pi n ℓ.ord_le).unionSites X)
        V V' →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X))
        (ℓ.componentSupport X) hG K.a₀v V (restrict (ℓ.componentSupport X) U) →
      IsMinimal hr (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        ((C.pi n ℓ.ord_le).unionSites X) hG K.a₀v V'
        (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
      (ℓ.labelSeqOn 𝔟 ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        (ℓ.componentSupport X) (TransportRule.ofRetained C.toScales hr hG t) hr V
        (restrict (ℓ.componentSupport X) U) →
      (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).IsAxialGaugeOn
        ((C.pi n ℓ.ord_le).unionSites X) (TransportRule.ofRetained C.toScales hr hG t') hr
        V' (restrict ((C.pi n ℓ.ord_le).unionSites X) U') →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonCollarWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonCollarWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonCollar_sub_le_sum hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A * ((L : ℝ) ^ 8 * 100 ^ 4), by positivity, ?_⟩
  intro C 𝔟 Kd hK hcomp a b hnum hδL n ℓ P X hX V V' hlabel hdata U U' t t' hU hU' hax hax' g
  obtain rfl := hnum.L_eq
  refine (H 𝔟 hK hcomp hnum hX hlabel hdata hU hU' hax hax' _ (fun _ _ ↦ le_rfl) g).trans ?_
  have key := hX.sum_collarSites_layer_decay_le hδL
    (𝔟.toCubeTestParams.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)).toDomSeq.sc
  calc _ ≤ A * (g ^ 2)⁻¹ * (C.L ^ 8 * (100 * (C.L * C.M * C.R n)) ^ 4) * (a + b) ^ 2 *
        Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by gcongr
    _ = _ := by ring

end MinimiserConstants

end CoreLean.WilsonLoop
