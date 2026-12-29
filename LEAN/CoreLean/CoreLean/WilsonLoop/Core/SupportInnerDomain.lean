module

public import CoreLean.RetainedSupportMoved
public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.LandauGaugeComponents
public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The Landau critical fields of a support and of its inner domain

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a
minimal configuration on a support `W` with its data.  The theorems on the critical fields hold for
an inner domain `W° ⊆ W`, on which the operators at the configuration have the bounds of the walk
expansions.  The bonds of `W` which are not bonds of `W°` lie at the scale `a₀`, where the average
of a form is the form; so the constraint prescribes a critical field there, `A = a₀⁻¹B`.

This file proves that this is the whole difference: with `ℰ_B` the form which is `a₀⁻¹B` on these
bonds and `0` elsewhere (upstream's `retainedSupportExteriorForm`), `A` is a Landau critical field
of `W` for the rows `B` if and only if `A - ℰ_B` is one of `W°` for the rows `B` without those of
these bonds.

## Main statements

* `CoreLean.RetainedVariational.relativeAverage_congr`: the relative average `𝖷(A)` on a layer bond
  of a wide domain reads the configuration and the form on the bonds of the domain only.
* `CoreLean.RetainedVariational.landauCriticalFieldOn_add_exterior_iff`: the equivalence.

## Implementation notes

The equivalence asks that the projections `R` of the two domains are equal
(`BlockFormDirichlet.RsD_eq_of_subset_of_ne_univ`) and that `ℰ_B` is in the Landau gauge of `W°`
(upstream's `retained_support_exterior_in_landau`).

## References

* Core, `lem:support-moved-minimiser`, `lem:nested-dirichlet`, `thm:critical`(ii), `thm:support`,
  `eq:landau-constraint`, `lem:average`(ii).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds PairConcrete MultiscaleAverages
  SFLocality

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {W Ω : Set (Tor (ellT S.L S.mT))} {U U' : Config N (SequenceAverages.N0 S)}
  {A A' H : Form1 N (SequenceAverages.N0 S)} {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : LBond S → Matrix (Fin N) (Fin N) ℂ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "ext" => retainedSupportExteriorForm (S.ef ⁻¹' W) Ω

/-! ### The relative average reads the domain -/

omit [NeZero N] in
/-- The fields `B^{(j)}` of the relative averages read the configuration and the form on the cone of
the bond. -/
theorem Bseq_congr_of_coneB (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) :
    ∀ j i x, ConeB (hS S) S.mT S.k (fun μ z ↦ U μ z = U' μ z ∧ A μ z = A' μ z) j i x →
      Bseq (hS S) S.mT S.k (fun _ ↦ True) logM U A j i x =
        Bseq (hS S) S.mT S.k (fun _ ↦ True) logM U' A' j i x := by
  intro j
  induction j with
  | zero => exact fun i x hx ↦ hx.2
  | succ j ih =>
    intro i x hx
    have hSize : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j := (by omega : _ ≤ 4 * hS S + 4).trans (hn j)
    simp only [Bseq, RelativeAverage.relLog]
    rw [RelativeAverage.relAvg_local hSize fun μ z hz hz' ↦
      ⟨Mpow_local hn U U' j μ z (ConeB_mono (fun _ _ h ↦ h.1) _ _ _ (hx μ z ⟨hz, hz'⟩)),
        ih μ z (hx μ z ⟨hz, hz'⟩)⟩]

omit [NeZero N] in
/-- A bond of the layer of the scale `0` is a bond of a domain if and only if the fine bond is. -/
theorem mem_retainedLayerBonds_iff_of_scale_eq_zero {c : LBond S} (hc : c.scale = 0) :
    c ∈ retainedLayerBonds S Ω ↔ initialFine S c ∈ bondsOf (S.ef ⁻¹' Ω) c.val.2.2 := by
  have h := ef_add_unit S (initialFine S c) c.val.2.2
  rw [ef_initialFine S c, ← hc] at h
  change (c.val.2.1 ∈ Ω ∧ S.bend c.scale c.val.2.1 c.val.2.2 ∈ Ω) ↔
    (S.ef (initialFine S c) ∈ Ω ∧ S.ef (initialFine S c + unit _ c.val.2.2) ∈ Ω)
  rw [ef_initialFine S c, h]

/-- **The relative average reads the configuration and the form on the domain** (Core,
`eq:landau-constraint`, `lem:average`(ii)): on a layer bond of a wide domain `𝖷(A)` is the same for
two configurations and two forms which are equal on the bonds of the domain. -/
theorem relativeAverage_congr (hΩ : S.IsWide Ω) (hm : 2 ≤ S.mM)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hU : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) i, U i x = U' i x)
    (hA : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' Ω) i, A i x = A' i x) {c : LBond S}
    (hc : c ∈ retainedLayerBonds S Ω) : relativeAverage S U A c = relativeAverage S U' A' c := by
  rcases Nat.eq_zero_or_pos c.scale with h₀ | hpos
  · rw [relativeAverage_scale_zero U A c h₀, relativeAverage_scale_zero U' A' c h₀]
    exact hA _ _ ((mem_retainedLayerBonds_iff_of_scale_eq_zero h₀).1 hc)
  refine smul_right_injective Mat (Complex.ofReal_ne_zero.2 (LBond.ac_pos c).ne') ?_
  change (c.ac : ℂ) • relativeAverage S U A c = (c.ac : ℂ) • relativeAverage S U' A' c
  rw [scaledRelativeAverage_eq_remMap, scaledRelativeAverage_eq_remMap]
  have hW := (retained_landau_wide_domain_conditions Ω hΩ).1
  have hn := hn_of_mM S hm
  obtain ⟨⟨j, t, i⟩, hjk, ht, hend, hn₁, hn₂⟩ := c
  obtain ⟨y, rfl⟩ : t ∈ range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S ht
  have hrow : (j, y, i) ∈ QB S := by
    simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      true_and]
    refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht,
      ht, ?_, hn₁, ?_⟩ <;> rw [bend_eq_step] <;> assumption
  have hcone := coneB_QB S (by exact_mod_cast hRM) hn
    (fun x hx ↦ hW x x hx (by rw [dinf_self'']; omega)) hW hrow hpos
  exact Bseq_congr_of_coneB hn j i _ (ConeB_mono (fun μ z hz ↦
    ⟨hU μ z hz, congrArg (aC S • ·) (hA μ z hz)⟩) _ _ _ hcone)

/-! ### The rows of the bonds off the inner domain -/

/-- **The constraint of the moved data at the scale `a₀` is the row** (Core, `thm:critical`(ii)):
`𝔟_B(c) = a₀⁻¹B(c)` for `‖B(c)‖ < log 2`, on a bond of the layer of the scale `0`. -/
theorem retainedBackgroundConstraint_of_scale_eq_zero {c : LBond S} (hc : c.scale = 0)
    (hB : ‖B c‖ < Real.log 2) : retainedBackgroundConstraint V₀ B c = (aC S)⁻¹ • B c := by
  have hac : (c.ac : ℂ) = aC S := by
    rw [RemainderLink.ac_eq, show c.val.1 = 0 from hc, pow_zero, one_mul]
  have hI : (Complex.I * (c.ac : ℂ))⁻¹ = (aC S)⁻¹ * -Complex.I := by
    rw [mul_inv, Complex.inv_I, hac, mul_comm]
  have hq : constraintQuotientWithFactor S (principalConstraintFactor S V₀)
      (retainedBackgroundMovedData V₀ B) V₀ c = expU (Complex.I • B c) := by
    simp [constraintQuotientWithFactor, principalConstraintFactor, hc, retainedBackgroundMovedData]
  rw [retainedBackgroundConstraint, principalConstraintField, hI, mul_smul, hq]
  beta_reduce
  rw [Logarithm.principalLog_eq_LogM, WilsonLoop.neg_I_smul_LogM_expU hB]
  exact norm_exp_sub_one_lt_one (by rwa [WilsonLoop.norm_I_smul'])

omit [NeZero N] in
/-- The exterior form vanishes on the bonds of the inner domain. -/
theorem retainedSupportExteriorForm_eq_zero (hΩ : S.IsWide Ω) {i : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i) : ext hΩ B i x = 0 :=
  dite_eq_right fun h ↦ h.2 hx

omit [NeZero N] in
/-- The exterior form is `a₀⁻¹B` on the bonds of the support off the inner domain. -/
theorem retainedSupportExteriorForm_of_mem_diff (hΩ : S.IsWide Ω) {c : LBond S}
    (hc : c.scale = 0) (hcW : c ∈ retainedLayerBonds S W) (hcΩ : c ∉ retainedLayerBonds S Ω) :
    ext hΩ B c.val.2.2 (initialFine S c) = (aC S)⁻¹ • B c := by
  have hx := fun h ↦ hcΩ ((mem_retainedLayerBonds_iff_of_scale_eq_zero hc).2 h)
  refine (dite_eq_left ⟨(mem_retainedLayerBonds_iff_of_scale_eq_zero hc).1 hcW, hx⟩).trans ?_
  congr 2
  exact Subtype.ext (Prod.ext hc.symm (Prod.ext (ef_initialFine S c) rfl))

/-- The bonds of the layers off a wide domain have the scale `0`. -/
theorem scale_eq_zero_of_notMem_retainedLayerBonds (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {c : LBond S} (hc : c ∉ retainedLayerBonds S Ω) :
    c.scale = 0 := by
  by_contra h
  exact hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) c
    (Nat.pos_of_ne_zero h))

/-- **The constraint on a support is that on the inner domain, with the prescribed values on the
other bonds** (Core, `thm:critical`(ii), `lem:support-moved-minimiser`). -/
theorem retainedLinearisingConstraint_add_exterior_eq_iff (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W)
    (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hB : ‖B‖ < Real.log 2) :
    retainedLinearisingConstraint W U (H + ext hΩ B) =
        retainedLayerRestrictL W (retainedBackgroundConstraint V₀ B) ↔
      retainedLinearisingConstraint Ω U H = retainedLayerRestrictL Ω
          (retainedBackgroundConstraint V₀ (B - retainedSupportExteriorData (S.ef ⁻¹' W) Ω B)) ∧
        ∀ c ∈ retainedLayerBonds S W, c ∉ retainedLayerBonds S Ω →
          H c.val.2.2 (initialFine S c) = 0 := by
  have hin {c : LBond S} (hc : c ∈ retainedLayerBonds S Ω) :
      relativeAverage S U (H + ext hΩ B) c = relativeAverage S U H c :=
    relativeAverage_congr hΩ hm hRM (fun _ _ _ ↦ rfl)
      (fun i x hx ↦ by
        rw [Pi.add_apply, Pi.add_apply, retainedSupportExteriorForm_eq_zero hΩ hx, add_zero]) hc
  have hrow {c : LBond S} (hc : c ∈ retainedLayerBonds S Ω) : retainedBackgroundConstraint V₀
      (B - retainedSupportExteriorData (S.ef ⁻¹' W) Ω B) c = retainedBackgroundConstraint V₀ B c :=
    retained_background_constraint_local V₀ _ _ c fun b hb ↦ by
      have hbΩ := retained_support_constraint_reads_inside Ω hΩ hRM c b hc hb
      rw [Pi.sub_apply, retainedSupportExteriorData, ite_eq_right fun h ↦ h.2 hbΩ, sub_zero]
  have hout {c : LBond S} (hcW : c ∈ retainedLayerBonds S W) (hcΩ : c ∉ retainedLayerBonds S Ω) :
      relativeAverage S U (H + ext hΩ B) c = retainedBackgroundConstraint V₀ B c ↔
        H c.val.2.2 (initialFine S c) = 0 := by
    have h₀ := scale_eq_zero_of_notMem_retainedLayerBonds hΩ hRM hcΩ
    rw [relativeAverage_scale_zero _ _ _ h₀, retainedBackgroundConstraint_of_scale_eq_zero h₀
      ((norm_le_pi_norm B c).trans_lt hB), Pi.add_apply, Pi.add_apply]
    change H c.val.2.2 (initialFine S c) + ext hΩ B c.val.2.2 (initialFine S c) = _ ↔ _
    rw [retainedSupportExteriorForm_of_mem_diff hΩ h₀ hcW hcΩ, add_eq_right]
  constructor
  · intro h
    have h' (c) (hc : c ∈ retainedLayerBonds S W) :
        relativeAverage S U (H + ext hΩ B) c = retainedBackgroundConstraint V₀ B c :=
      congrFun h ⟨c, hc⟩
    refine ⟨funext fun c ↦ ?_, fun c hcW hcΩ ↦ (hout hcW hcΩ).1 (h' c hcW)⟩
    exact (hin c.2).symm.trans ((h' c ⟨hΩW c.2.1, hΩW c.2.2⟩).trans (hrow c.2).symm)
  · rintro ⟨h, h'⟩
    refine funext fun c ↦ ?_
    change relativeAverage S U (H + ext hΩ B) c = retainedBackgroundConstraint V₀ B c
    by_cases hc : c.val ∈ retainedLayerBonds S Ω
    · exact (hin hc).trans ((congrFun h ⟨c, hc⟩).trans (hrow hc))
    · exact (hout c.2 hc).2 (h' c c.2 hc)

/-! ### The equivalence -/

omit [NeZero N] in
/-- A form on a support which vanishes at the rows of the bonds off the inner domain vanishes off
the inner domain. -/
theorem eq_zero_of_rows_eq_zero (hΩ : S.IsWide Ω)
    (h : ∀ c ∈ retainedLayerBonds S W, c ∉ retainedLayerBonds S Ω →
      H c.val.2.2 (initialFine S c) = 0)
    (hW : ∀ i, ∀ x ∉ bondsOf (S.ef ⁻¹' W) i, H i x = 0) (i : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∉ bondsOf (S.ef ⁻¹' Ω) i) : H i x = 0 := by
  by_cases hxW : x ∈ bondsOf (S.ef ⁻¹' W) i
  · let c := supportZeroBond S i x (continuation_exterior_off_active Ω hΩ i x hx)
    have hcx : initialFine S c = x := crd_zero_emb S x
    have hc {D : Set (Tor (ellT S.L S.mT))} :
        c ∈ retainedLayerBonds S D ↔ x ∈ bondsOf (S.ef ⁻¹' D) i := by
      rw [mem_retainedLayerBonds_iff_of_scale_eq_zero (show c.scale = 0 from rfl), hcx]
      rfl
    have h₁ := h c (hc.2 hxW) fun h ↦ hx (hc.1 h)
    rwa [hcx] at h₁
  · exact hW i x hxW

omit [NeZero N] in
/-- A form with values in `𝔤^c` which vanishes off the bonds of a domain is supported there. -/
theorem piF1_eq_self_of_forall_notMem {n : ℕ} {D : Set (Site n)} {A : Form1 N n}
    (hA : ∀ i x, A i x ∈ G.lieC) (h : ∀ i, ∀ x ∉ bondsOf D i, A i x = 0) : piF1 hG D A = A := by
  funext i x
  change (bondsOf D i).indicator (fun y ↦ piProj hG (A i y)) x = A i x
  by_cases hx : x ∈ bondsOf D i
  · rw [indicator_of_mem hx, RelativeAverage.piProj_self hG (hA i x)]
  · rw [indicator_of_notMem hx, h i x hx]

/-- **The criticality on a support is that on the inner domain** (Core,
`lem:support-moved-minimiser`): a variation with averages `0` vanishes on the bonds of the scale
`a₀`, so that both are the criticality on the torus (upstream's `retained_support_critical_iff`),
and the two moved configurations are equal on the bonds of the inner domain. -/
theorem supportedCriticalField_add_exterior_iff (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) :
    SupportedCriticalField S hG (S.ef ⁻¹' W) (restrictSupport S (S.ef ⁻¹' W)
        (AverageHolo.moveC U (aC S • (H + ext hΩ B)))) ↔
      SupportedCriticalField S hG (S.ef ⁻¹' Ω) (restrictSupport S (S.ef ⁻¹' Ω)
        (AverageHolo.moveC U (aC S • H))) := by
  have hc : SupportCollar S (S.ef ⁻¹' Ω) := fun x y hy hx ↦
    retained_nested_wide_margin Ω hΩ y hy _ hx
  have hcW : SupportCollar S (S.ef ⁻¹' W) := fun x y hy hx ↦ hΩW (hc x y hy hx)
  rw [← retained_support_critical_iff S hG _ hcW hRM, retained_support_critical_iff S hG _ hc hRM]
  refine iff_of_eq (congrArg _ (restrictSupport_congr fun i x hx ↦ ?_))
  change expU (Complex.I • (aC S • (H i x + ext hΩ B i x))) * U i x = _
  rw [retainedSupportExteriorForm_eq_zero hΩ hx, add_zero]
  rfl

/-- **The Landau critical fields of a support and of its inner domain** (Core,
`lem:support-moved-minimiser`, `lem:nested-dirichlet`): for real rows `B` with `‖B‖ < log 2`, the
form `H + ℰ_B` is a Landau critical field of `W` for `B` if and only if `H` is one of the inner
domain `Ω` for the rows `B` without those of the bonds of `W` off `Ω`.  The projections `R` of the
two domains are equal and `ℰ_B` is in the Landau gauge, by hypothesis. -/
theorem landauCriticalFieldOn_add_exterior_iff (hΩ : S.IsWide Ω) (hΩW : Ω ⊆ W)
    (hm : 2 ≤ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hR : RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' Ω) =
      RsD S hG (fun _ ↦ True) logM U 1 (S.ef ⁻¹' W))
    (hE : InLandauGauge S hG Ω U (ext hΩ B)) (hBl : ∀ c, B c ∈ G.lie) (hB : ‖B‖ < Real.log 2) :
    LandauCriticalFieldOn S hG W V₀ U B (H + ext hΩ B) ↔
      LandauCriticalFieldOn S hG Ω V₀ U
        (B - retainedSupportExteriorData (S.ef ⁻¹' W) Ω B) H := by
  have hEl := (retained_support_exterior_form_lie G hG (S.ef ⁻¹' W) Ω hΩ B).2 hBl
  have hbonds (i) : bondsOf (S.ef ⁻¹' Ω) i ⊆ bondsOf (S.ef ⁻¹' W) i :=
    fun x hx ↦ ⟨hΩW hx.1, hΩW hx.2⟩
  have hgauge : InLandauGauge S hG W U (H + ext hΩ B) ↔ InLandauGauge S hG Ω U H := by
    have h : InLandauGauge S hG W U (H + ext hΩ B) ↔ InLandauGauge S hG Ω U (H + ext hΩ B) := by
      simp only [InLandauGauge, hR]
    exact h.trans ⟨fun h ↦ by simpa using h.sub hE, fun h ↦ h.add hE⟩
  constructor
  · intro h
    obtain ⟨hc, h₀⟩ := (retainedLinearisingConstraint_add_exterior_eq_iff hΩ hΩW hm hRM hB).1
      h.constraint_eq
    have hHl (i x) : H i x ∈ G.lie := by
      have := (G.lieSubmodule hG).sub_mem (h.mem_lie i x) (hEl i x)
      simpa using this
    refine ⟨piF1_eq_self_of_forall_notMem (fun i x ↦ G.lie_subset_lieC (hHl i x)) ?_, hHl,
      hgauge.1 h.inLandauGauge,
      (supportedCriticalField_add_exterior_iff hΩ hΩW hRM).1 h.supportedCriticalField, hc⟩
    refine eq_zero_of_rows_eq_zero hΩ h₀ fun i x hx ↦ ?_
    have h₁ : H i x + ext hΩ B i x = 0 := eq_zero_of_piF1_eq_of_not_bondOf h.piF1_eq hx
    have h₂ : ext hΩ B i x = 0 := dite_eq_right fun h ↦ hx h.1
    rwa [h₂, add_zero] at h₁
  · intro h
    have hAl (i x) : (H + ext hΩ B) i x ∈ G.lie :=
      (G.lieSubmodule hG).add_mem (h.mem_lie i x) (hEl i x)
    refine ⟨piF1_eq_self_of_forall_notMem (fun i x ↦ G.lie_subset_lieC (hAl i x)) ?_, hAl,
      hgauge.2 h.inLandauGauge,
      (supportedCriticalField_add_exterior_iff hΩ hΩW hRM).2 h.supportedCriticalField,
      (retainedLinearisingConstraint_add_exterior_eq_iff hΩ hΩW hm hRM hB).2
        ⟨h.constraint_eq, fun c _ hcΩ ↦ ?_⟩⟩
    · intro i x hx
      have h₁ : H i x = 0 := eq_zero_of_piF1_eq_of_not_bondOf h.piF1_eq fun h ↦ hx (hbonds i h)
      have h₂ : ext hΩ B i x = 0 := dite_eq_right fun h ↦ hx h.1
      rw [Pi.add_apply, Pi.add_apply, h₁, h₂, add_zero]
    · exact eq_zero_of_piF1_eq_of_not_bondOf h.piF1_eq fun hx ↦
        hcΩ ((mem_retainedLayerBonds_iff_of_scale_eq_zero
          (scale_eq_zero_of_notMem_retainedLayerBonds hΩ hRM hcΩ)).2 hx)

end CoreLean.RetainedVariational
