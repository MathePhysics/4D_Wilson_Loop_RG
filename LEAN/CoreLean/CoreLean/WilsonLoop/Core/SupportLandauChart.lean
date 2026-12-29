module

public import CoreLean.RetainedSupportMovedMinimiserUniform
public import CoreLean.WilsonLoop.Core.BackgroundFieldNormContinuation
public import CoreLean.WilsonLoop.Core.NestedScalarProjection
public import CoreLean.WilsonLoop.Core.SupportInnerDomain
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser

/-!
# The moved minimiser at every continuation

`lem:support-moved-minimiser` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) moves a
minimal configuration on a support `W` by the form `𝒜_B = 𝓗(𝔟_{B°}) + ℰ_B`, where `𝓗` is the
background field of the inner domain `W°` and `ℰ_B` prescribes the rows of `B` on the other bonds of
`W`.
Upstream proves this at the continuation of the configuration by `1`
(`RetainedSupportMovedMinimiserAt`).  Here we show that `𝒜_B` is the Landau family of the domain `W`
itself, that it is the only one, and that all this holds at *every* continuation, with a larger
constant.

## Main definitions

* `CoreLean.RetainedVariational.IsInnerLandauChart hG a₅`: the property of a chart of an inner
  domain which is needed: at real rows the background field is a Landau critical field, and it is
  the only one with a norm of at most `a₅` (`thm:critical`(ii)).
* `CoreLean.RetainedVariational.IsSupportLandauChart`: the moved minimiser on a support at one
  configuration, with this property.

## Main statements

For a chart at `U₀` and a gauge field `U` which is `U₀` on the bonds of `W`:

* `IsSupportLandauChart.isLandauFamilyOn`: `B ↦ 𝒜_B` is a Landau family of `W` at `U`.
* `IsSupportLandauChart.eq_movedForm`, `IsSupportLandauChart.isLandauUniqueOn`: a Landau critical
  field of `W` at `U` with a small norm is `𝒜_B`.
* `IsSupportLandauChart.supportedMinimalField`: the move `(e^{ia₀𝒜_B}U)^{u_B}` is minimal on `W` for
  the data `e^{iB}V₀`, and in the axial gauge of `U`.
* `IsSupportLandauChart.principalAdmissibleTransformation_mem`: `u_B` has values in `G`.

## References

* Core, `lem:support-moved-minimiser`, `eq:support-moved-bounds`, `lem:continuation-independence`,
  `thm:critical`(ii), `thm:background-field`(ii), (iii).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds LatticeKappa

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-! ### The gauge transformation of a move reads the support -/

section Continuation

variable {S : SeqDom} {W : Set (Site (SequenceAverages.N0 S))}
  {U U' V V' : Config N (SequenceAverages.N0 S)}

omit [NeZero N] in
/-- Configurations equal on the bonds of a support with the collar are equal on the blocks of the
determining set of a positive scale. -/
theorem agreesOnDeterminingBlock_of_eqOn_bondsOf (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (h : ∀ i, ∀ x ∈ bondsOf W i, U i x = U' i x) {p : BPt S}
    (hp : 0 < p.val.1) : AgreesOnDeterminingBlock S p 0 U U' := fun i x hx _ ↦ h i x <|
  by_contra fun hn ↦ hp.ne' <| by
    rw [← determiningBlockOfFine_eq S x p hx]
    exact (support_off_bond_determining_zero S hW hRM i x hn).1

/-- **The principal admissible transformation reads the two configurations on the bonds of a support
with the collar** (Core, `lem:admissible-explicit`, `lem:continuation-independence`): it is `1` off
`Ω₁`, and on a block of the determining set in `Ω₁` it reads the bonds of the block. -/
theorem principalAdmissibleTransformation_congr_of_eqOn_bondsOf (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hU : ∀ i, ∀ x ∈ bondsOf W i, U i x = U' i x)
    (hV : ∀ i, ∀ x ∈ bondsOf W i, V i x = V' i x) :
    principalAdmissibleTransformation S .mean U V =
      principalAdmissibleTransformation S .mean U' V' := by
  funext x
  have hx := mem_determiningBlockOfFine S x
  rcases Nat.eq_zero_or_pos (determiningBlockOfFine S x).val.1 with h | h
  · rw [principalAdmissibleTransformation_scale_zero S U V _ h x hx,
      principalAdmissibleTransformation_scale_zero S U' V' _ h x hx]
  · exact admissibleTransformationWith_congr_on_determining_block S .mean _ _
      (fun j hj ↦ (Nat.add_le_add_left (by norm_num) _).trans
        (RetainedInteriorAveragesStep.level_size S
          (hj.trans_le (determiningBlockOfFine S x).property.1)))
      (agreesOnDeterminingBlock_of_eqOn_bondsOf hW hRM hU h)
      (agreesOnDeterminingBlock_of_eqOn_bondsOf hW hRM hV h) x hx

end Continuation

/-! ### The charts -/

/-- **The background field of an inner domain is the Landau critical field** (Core,
`thm:critical`(ii), `thm:background-field`(ii)): at the real rows in the open ball of the chart it
is a Landau critical field of the domain, and at most one Landau critical field of the domain has a
norm `‖A‖_{∞,*} ≤ a₅`. -/
def IsInnerLandauChart (hG : G.LieInput) (a₅ : ℝ) : RetainedSupportInnerChartProperty hG :=
  fun T Ω U V₀ D F₀ r ↦
    (∀ B : LBond T → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lie) → LandauCriticalFieldOn T hG Ω V₀ U B
      (retainedSupportedComparisonSolution (S := T) hG Ω U V₀ D F₀ B)) ∧
    ∀ B A A', LandauCriticalFieldOn T hG Ω V₀ U B A → LandauCriticalFieldOn T hG Ω V₀ U B A' →
      landauFieldNorm U (fun _ ↦ 1) A ≤ a₅ → landauFieldNorm U (fun _ ↦ 1) A' ≤ a₅ → A = A'

/-- **The moved minimiser on a support at one configuration** (Core, `lem:support-moved-minimiser`):
upstream's `RetainedSupportMovedMinimiserAt` on a support `W` with the inner domain `Ω`, at a
configuration `U₀` for which the projections `R` of `Ω` and `W` are equal (`lem:nested-dirichlet`),
with the background field of `Ω` as the only small Landau critical field of `Ω`. -/
structure IsSupportLandauChart (S : SeqDom) (hG : G.LieInput) (W Ω : Set Torus[S])
    (hΩ : S.IsWide Ω) (V₀ : LBond S → Matˣ) (U₀ : Cfg[S])
    (D : Forms[S] → retainedLayerBonds S Ω → Mat)
    (F₀ : lieForms (n := SequenceAverages.N0 S) hG → Forms[S]) (r a C a₅ : ℝ) : Prop where
  /-- `Ω` is a part of the support. -/
  subset : Ω ⊆ W
  /-- The block size is at least `L²`. -/
  two_le_mM : 2 ≤ S.mM
  /-- The separation `R M` of the domains is at least `2L`. -/
  two_mul_L_le : 2 * S.L ≤ S.R * S.L ^ S.mM
  /-- `U₀` has values in `G`. -/
  isGField : IsGField G U₀
  /-- The projections `R` of the two domains are equal. -/
  rsD_eq : RsD S hG (fun _ ↦ True) logM U₀ 1 (S.ef ⁻¹' Ω) =
    RsD S hG (fun _ ↦ True) logM U₀ 1 (S.ef ⁻¹' W)
  /-- The moved minimiser of upstream. -/
  moved : RetainedSupportMovedMinimiserAt (S := S) hG (S.ef ⁻¹' W) Ω hΩ U₀ V₀ D F₀ r a C
  /-- The bounds of the background field of the inner domain. -/
  inner : ∀ B ∈ rowPolydiscC G (LBond S) r, LandauBoundOn S hG Ω U₀ C B
    (retainedSupportedComparisonSolution (S := S) hG Ω U₀ V₀ D F₀ B)
  /-- The background field of the inner domain is its Landau critical field. -/
  landau : IsInnerLandauChart hG a₅ S Ω U₀ V₀ D F₀ r
  /-- The constant of the bounds is not negative. -/
  nonneg : 0 ≤ C
  /-- The radius of the rows is in the domain where `e^{iB}` has the logarithm `B`. -/
  le_log_two : r ≤ Real.log 2

namespace IsSupportLandauChart

variable {S : SeqDom} {hG : G.LieInput} {W Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₀ U : Config N (SequenceAverages.N0 S)}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → Matrix (Fin N) (Fin N) ℂ}
  {F₀ : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}
  {r a C a₅ ρ B₆ : ℝ} {B : LBond S → Matrix (Fin N) (Fin N) ℂ} {A : Form1 N (SequenceAverages.N0 S)}

local notation "𝒜" => retainedSupportMovedForm (S := S) hG (S.ef ⁻¹' W) Ω hΩ U₀ V₀ D F₀
local notation "𝓗" => retainedSupportedComparisonSolution (S := S) hG Ω U₀ V₀ D F₀
local notation "ℰ" => retainedSupportExteriorForm (S.ef ⁻¹' W) Ω hΩ
local notation "inn" => fun B : LBond S → Mat ↦ B - retainedSupportExteriorData (S.ef ⁻¹' W) Ω B

variable (h : IsSupportLandauChart S hG W Ω hΩ V₀ U₀ D F₀ r a C a₅)
include h

theorem supportCollar : SupportCollar S (S.ef ⁻¹' W) := fun _ _ hy hx ↦
  h.subset (retained_nested_wide_margin Ω hΩ _ hy _ hx)

theorem isWide : S.IsWide W :=
  hΩ.mono h.subset

/-- The bounds of the inner field at the rows of the inner domain. -/
theorem inner_bound (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ < r) :
    LandauBoundOn S hG Ω U₀ C (inn B) (𝓗 (inn B)) := by
  refine h.inner _ ⟨fun c ↦ ?_, (retained_support_inner_data_norm _ Ω B).trans hr.le⟩
  classical
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · rw [sub_self]
    exact (G.lieCSubmodule hG).zero_mem
  · simpa using hB c

/-- The exterior form is in the Landau gauge of the inner domain. -/
theorem inLandauGauge_exterior (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ < r) :
    InLandauGauge S hG Ω U₀ (ℰ B) := by
  have h₁ : InLandauGauge S hG Ω U₀ (𝒜 B) := (h.moved.2.2 B hr hB).2.2.2.2.1
  have h₂ := (h.inner_bound hB hr).inLandauGauge
  have h₃ := h₁.sub h₂
  have h₄ : 𝒜 B - 𝓗 (inn B) = ℰ B := add_sub_cancel_left _ _
  rwa [h₄] at h₃

/-- The exterior form is bounded by the rows. -/
theorem landauFieldNorm_exterior_le (hB : ∀ c, B c ∈ G.lieC) (hr : ‖B‖ < r) :
    landauFieldNorm U₀ (fun _ ↦ 1) (ℰ B) ≤ 2 * C * ‖B‖ := by
  have h₁ : backgroundFieldNorm U₀ (𝒜 B) ≤ C * ‖B‖ := (h.moved.2.2 B hr hB).2.2.2.2.2.1
  have h₂ := (h.inner_bound hB hr).backgroundFieldNorm_le.trans
    (mul_le_mul_of_nonneg_left (retained_support_inner_data_norm _ Ω B) h.nonneg)
  have h₄ : 𝒜 B - 𝓗 (inn B) = ℰ B := add_sub_cancel_left _ _
  rw [← h₄]
  linarith [landauFieldNorm_sub_le U₀ (fun _ ↦ 1) (fun _ ↦ zero_le_one) (𝒜 B) (𝓗 (inn B)),
    landauFieldNorm_le_backgroundFieldNorm U₀ (𝒜 B),
    landauFieldNorm_le_backgroundFieldNorm U₀ (𝓗 (inn B))]

/-- **The Landau critical fields of the support are those of the inner domain, moved by the exterior
form.** -/
theorem landauCriticalFieldOn_add_iff (hB : ∀ c, B c ∈ G.lie) (hr : ‖B‖ < r) :
    LandauCriticalFieldOn S hG W V₀ U₀ B (A + ℰ B) ↔
      LandauCriticalFieldOn S hG Ω V₀ U₀ (inn B) A :=
  landauCriticalFieldOn_add_exterior_iff hΩ h.subset h.two_le_mM h.two_mul_L_le h.rsD_eq
    (h.inLandauGauge_exterior (fun c ↦ G.lie_subset_lieC (hB c)) hr) hB
    (hr.trans_le h.le_log_two)

/-- **The moved form is a Landau critical field of the support.** -/
theorem landauCriticalFieldOn (hB : ∀ c, B c ∈ G.lie) (hr : ‖B‖ < r) :
    LandauCriticalFieldOn S hG W V₀ U₀ B (𝒜 B) := by
  refine (h.landauCriticalFieldOn_add_iff hB hr).2 (h.landau.1 _
    ((retained_support_inner_data_norm _ Ω B).trans_lt hr) fun c ↦ ?_)
  classical
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · simpa using G.zero_mem_lie
  · simpa using hB c

variable (hU : ∀ i, ∀ x ∈ bondsOf (S.ef ⁻¹' W) i, U i x = U₀ i x)
include hU

/-- **The moved form is a Landau family of the support at every continuation** (Core,
`lem:support-moved-minimiser`, `eq:support-moved-bounds`), with `50 C` in place of the constant `C`
of the continuation by `1`. -/
theorem isLandauFamilyOn (hUG : IsGField G U) (hρ : ρ < r) :
    IsLandauFamilyOn S hG W V₀ U ρ (50 * C) (𝒜) where
  analyticOnNhd B hB := (h.moved.2.2 B (hB.2.trans_lt hρ) hB.1).1
  complex B hB := by
    have hr := hB.2.trans_lt hρ
    obtain ⟨-, hAl, -, -, hL, hn, -⟩ := h.moved.2.2 B hr hB.1
    have hpi : piF1 hG (S.ef ⁻¹' W) (𝒜 B) = 𝒜 B := by
      refine piF1_eq_self_of_forall_notMem hAl fun i x hx ↦ ?_
      have h₁ : 𝓗 (inn B) i x = 0 := eq_zero_of_piF1_eq_of_not_bondOf
        (h.inner_bound hB.1 hr).piF1_eq fun h' ↦ hx ⟨h.subset h'.1, h.subset h'.2⟩
      have h₂ : ℰ B i x = 0 := dite_eq_right fun h' ↦ hx h'.1
      change 𝓗 (inn B) i x + ℰ B i x = 0
      rw [h₁, h₂, add_zero]
    refine ⟨hpi, (inLandauGauge_congr_of_eqOn_bondsOf h.isWide h.two_le_mM h.two_mul_L_le hU hpi).2
      ?_, ?_⟩
    · rw [InLandauGauge, ← h.rsD_eq]
      exact hL
    · rw [mul_assoc]
      exact (backgroundFieldNorm_le_of_eqOn_bondsOf
        (retained_landau_wide_domain_conditions W h.isWide).1 hUG hU _).trans
          (mul_le_mul_of_nonneg_left hn (by norm_num))
  real B hB := (h.landauCriticalFieldOn hB.1 (hB.2.trans_lt hρ)).congr_of_eqOn_bondsOf h.isWide
    h.two_le_mM h.two_mul_L_le (fun i x hx ↦ (hU i x hx).symm) fun _ _ ↦ rfl

/-- **A small Landau critical field of the support is the moved form** (Core, `thm:critical`(ii) on
a support), at every continuation. -/
theorem eq_movedForm (hρ : ρ < r) (hB₆ : 0 ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅)
    (hB : B ∈ rowPolydisc G (LBond S) ρ) (hA : LandauBoundOn S hG W U B₆ B A)
    (hA' : LandauCriticalFieldOn S hG W V₀ U B A) : A = 𝒜 B := by
  have hr := hB.2.trans_lt hρ
  have hBc := fun c ↦ G.lie_subset_lieC (hB.1 c)
  have hC := h.nonneg
  have hA₀ := hA'.congr_of_eqOn_bondsOf h.isWide h.two_le_mM h.two_mul_L_le hU fun _ _ ↦ rfl
  rw [← sub_add_cancel A (ℰ B), h.landauCriticalFieldOn_add_iff hB.1 hr] at hA₀
  have h₀ := (h.landauCriticalFieldOn_add_iff hB.1 hr).1 (h.landauCriticalFieldOn hB.1 hr)
  have hsm : (50 * B₆ + 2 * C) * ‖B‖ ≤ a₅ :=
    (mul_le_mul_of_nonneg_left hB.2 (by positivity)).trans hs
  rw [← sub_add_cancel A (ℰ B), h.landau.2 _ _ _ hA₀ h₀ ?_ ?_]
  · rfl
  · have h₁ := (backgroundFieldNorm_le_of_eqOn_bondsOf
      (retained_landau_wide_domain_conditions W h.isWide).1 h.isGField
      (fun i x hx ↦ (hU i x hx).symm) A).trans
        (mul_le_mul_of_nonneg_left hA.backgroundFieldNorm_le (by norm_num))
    linarith [landauFieldNorm_sub_le U₀ (fun _ ↦ 1) (fun _ ↦ zero_le_one) A (ℰ B),
      landauFieldNorm_le_backgroundFieldNorm U₀ A, h.landauFieldNorm_exterior_le hBc hr]
  · have h₂ := (h.inner_bound hBc hr).backgroundFieldNorm_le.trans
      (mul_le_mul_of_nonneg_left (retained_support_inner_data_norm _ Ω B) hC)
    have h₃ := mul_nonneg hC (norm_nonneg B)
    have h₄ := mul_nonneg hB₆ (norm_nonneg B)
    refine (landauFieldNorm_le_backgroundFieldNorm U₀ _).trans (h₂.trans ?_)
    linarith

/-- **The Landau critical field of the support is unique** (Core, `thm:critical`(ii)), at every
continuation. -/
theorem isLandauUniqueOn (hρ : ρ < r) (hB₆ : 0 ≤ B₆) (hs : (50 * B₆ + 2 * C) * ρ ≤ a₅) :
    IsLandauUniqueOn S hG W V₀ U ρ B₆ := fun _ hB _ hA _ hA' ↦
  (h.eq_movedForm hU hρ hB₆ hs hB hA.1 hA.2).trans (h.eq_movedForm hU hρ hB₆ hs hB hA'.1 hA'.2).symm

/-- The transformation `u_B` is the same at every continuation. -/
theorem principalAdmissibleTransformation_eq (A : Forms[S]) :
    principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • A)) =
      principalAdmissibleTransformation S .mean U₀ (AverageHolo.moveC U₀ (aC S • A)) :=
  principalAdmissibleTransformation_congr_of_eqOn_bondsOf h.supportCollar h.two_mul_L_le hU
    fun i x hx ↦ by change _ * U i x = _ * U₀ i x; rw [hU i x hx]

/-- **The transformation `u_B` of the moved minimiser has values in `G`** at the real rows (Core,
`lem:support-moved-minimiser`), at every continuation. -/
theorem principalAdmissibleTransformation_mem (hB : ∀ c, B c ∈ G.lie) (hr : ‖B‖ < r) (x) :
    principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • 𝒜 B)) x ∈
      G.carrier := by
  rw [h.principalAdmissibleTransformation_eq hU]
  exact ((h.moved.2.2 B hr fun c ↦ G.lie_subset_lieC (hB c)).2.2.2.2.2.2.2.2.1 hB).2.1 x

/-- **The moved configuration is minimal for the moved data** (Core, `lem:support-moved-minimiser`,
`eq:moved-minimiser`) and in the axial gauge of the configuration, at every continuation. -/
theorem supportedMinimalField (hB : ∀ c, B c ∈ G.lie) (hr : ‖B‖ < r) :
    SupportedMinimalField S hG (S.ef ⁻¹' W) a (retainedBackgroundMovedData V₀ B)
        (restrictSupport S (S.ef ⁻¹' W) (constraintChartMove S U (𝒜 B))) ∧
      InAxialGauge S .mean U (constraintChartMove S U (𝒜 B)) := by
  obtain ⟨-, -, -, -, -, -, hax, -, hreal, -⟩ :=
    h.moved.2.2 B hr fun c ↦ G.lie_subset_lieC (hB c)
  have he : restrictSupport S (S.ef ⁻¹' W) (constraintChartMove S U (𝒜 B)) =
      restrictSupport S (S.ef ⁻¹' W) (constraintChartMove S U₀ (𝒜 B)) :=
    restrictSupport_congr fun i x hx ↦ by
      simp only [constraintChartMove, Config.gauge, h.principalAdmissibleTransformation_eq hU]
      change _ * (_ * U i x) * _ = _ * (_ * U₀ i x) * _
      rw [hU i x hx]
  refine ⟨?_, retained_support_axial_congr _ h.supportCollar h.two_mul_L_le U₀ U
    (constraintChartMove S U₀ (𝒜 B)) _ (restrictSupport_congr fun i x hx ↦ (hU i x hx).symm)
    he.symm hax⟩
  rw [he]
  exact (hreal hB).2.2.2

end IsSupportLandauChart

end CoreLean.RetainedVariational
