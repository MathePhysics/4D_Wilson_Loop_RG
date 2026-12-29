module

public import CoreLean.RetainedSupportCriticalCovariance
public import CoreLean.WilsonLoop.Core.ExpansionFamilyLocality
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain

/-!
# The field of the Landau gauge theorem is a Landau critical field — `lem:critical-expansion`

`thm:landau-gauge` gives, for a configuration `U` near a regular base `U₀`, an admissible gauge
transformation `u` and a form `A` in the Landau gauge of `U₀` with `U^{u⁻¹} = e^{ia₀A}U₀` and the
bounds `eq:landau-bounds`.  This file has the two steps from there to `thm:critical`(ii) in the
proof of `lem:critical-expansion` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`).

## Main definitions

* `CoreLean.RetainedVariational.LandauBoundsOn S ΩD U₀ M A`: the bounds `eq:landau-bounds` with the
  constant `M` on the bonds of a support.

## Main statements

* `CoreLean.RetainedVariational.landauFieldNorm_le_of_landauBoundsOn`: the first two bounds say that
  `‖A‖_{∞,*} ≤ M`.
* `CoreLean.RetainedVariational.landauCriticalFieldOn_of_gauge`: if `U` is critical, `A` is a Landau
  critical field of the data `e^{iB}V₀`, for `𝖷(A) = 𝔟_B`.

## References

* Core, `lem:critical-expansion`, `thm:landau-gauge`, `eq:landau-bounds`, `eq:landau-constraint`,
  `lem:problem-covariance`, `thm:critical`.
-/

@[expose] public section

open Filter Set

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge WalkLocal
  BlockFormDirichlet SFBounds PairConcrete BlockFormDirichlet.LayerBump

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- **The bounds `eq:landau-bounds` with the constant `M` on a support** (Core, `thm:landau-gauge`;
there `M = B₂ε`): on the bonds of `ΩD` at the sites of `Ω_j`,
`a_j‖A‖`, `a_j²‖∇_{U₀}A‖`, `a_j³‖D^*_{U₀}D_{U₀}A‖` and `a_j³‖Δ_{U₀}A‖` are at most `M`. -/
def LandauBoundsOn (S : SeqDom) (ΩD : Set Torus[S]) (U₀ : Cfg[S]) (M : ℝ) (A : Forms[S]) : Prop :=
  ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x →
    sp S.L S.k j * ‖A μ x‖ ≤ M ∧
    (∀ ν : Fin 4, sp S.L S.k j ^ 2 * ‖Dfw (aC S) U₀ ν (A μ) x‖ ≤ M) ∧
    sp S.L S.k j ^ 3 * ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤ M ∧
    sp S.L S.k j ^ 3 * ‖Lap (aC S) U₀ (A μ) x‖ ≤ M

variable {S : SeqDom} {hG : G.LieInput} {ΩD : Set (Tor (ellT S.L S.mT))}
  {U U' U₀ : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {M : ℝ}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {B : LBond S → Matrix (Fin N) (Fin N) ℂ}

/-- The bounds of a form on the support read the base near the support. -/
theorem LandauBoundsOn.congr_base [NeZero N] (h : LandauBoundsOn S ΩD U M A)
    (hU : ∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → U i x = U' i x)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) : LandauBoundsOn S ΩD U' M A := by
  intro j hj μ x hx hb
  have h1 := h j hj μ x hx hb
  rwa [ds2_d1_congr_of_nearD hU hA μ hb.1, lap_congr_of_nearD hU hA μ hb.1,
    forall_congr' fun ν ↦ by rw [dfw_congr_of_nearD hU fun x hx ↦ eq_zero_of_piF1_eq hA hx]] at h1

/-- **The bounds `eq:landau-bounds` say that `‖A‖_{∞,*} ≤ M`** (Core, the proof of
`lem:critical-expansion`): the first two hold at the points of each layer with its spacing, and a
site whose derivative reads a bond of the support from outside it has the scale `0`. -/
theorem landauFieldNorm_le_of_landauBoundsOn [NeZero N] (hM : 0 ≤ M)
    (hU₀ : LatticeKappa.IsGField G U₀) (hΩ : S.IsWide ΩD)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A) (h : LandauBoundsOn S ΩD U₀ M A) :
    landauFieldNorm U₀ (fun _ ↦ 1) A ≤ M := by
  have hsp (x : Site (SequenceAverages.N0 S)) :
      vectorBlockSpacing S x = sp S.L S.k (S.toDomSeq.sc x) := by
    simp only [vectorBlockSpacing, SequenceAverages.a0, sp]
    ring
  have hmem (x : Site (SequenceAverages.N0 S)) : S.ef x ∈ S.Ω (S.toDomSeq.sc x) :=
    S.mem_toDomSeq_Ω.1 (S.toDomSeq.mem_sc x)
  refine max_le ?_ ?_
  · have h1 := landauValueNorm_le_of_pow_mul_le (S := S) 1 A (M := M) fun μ x ↦ by
      by_cases hb : SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x
      · rw [pow_one, hsp]
        exact (h _ (S.toDomSeq.sc_le x) μ x (hmem x) hb).1
      · rwa [eq_zero_of_piF1_eq_of_not_bondOf hA hb, norm_zero, mul_zero]
    simpa using h1
  · have h1 := landauValueNorm_le_of_pow_mul_le (S := S) 2
      (fun i : Fin 4 × Fin 4 ↦ Dfw (aC S) U₀ i.1 (A i.2)) (M := M) fun i x ↦ by
      by_cases hb : SupportCont.BondOf (S.ef ⁻¹' ΩD) i.2 x
      · rw [hsp]
        exact (h _ (S.toDomSeq.sc_le x) i.2 x (hmem x) hb).2.1 i.1
      by_cases hb' : SupportCont.BondOf (S.ef ⁻¹' ΩD) i.2 (x + unit _ i.1)
      · have hsc : S.toDomSeq.sc x = 0 := by
          -- a site of `Ω₁` and its neighbours lie in the wide domain
          by_contra hsc
          have hx1 : S.ef x ∈ S.Ω 1 := S.Ω_anti (Nat.one_le_iff_ne_zero.2 hsc) (hmem x)
          have h1 := Lattices.sp_pos (k := S.k) S.Lpos 1
          have h01 : SequenceAverages.a0 S ≤ sp S.L S.k 1 := by
            simpa [SequenceAverages.a0, sp] using S.sp_mono (Nat.zero_le 1)
          refine hb (hΩ.elim (fun h ↦ by rw [h]; exact ⟨trivial, trivial⟩) fun h ↦
            ⟨h _ ⟨_, hx1, by rw [dist_self]; positivity⟩, h _ ⟨_, hx1, ?_⟩⟩)
          exact (WalkFamilies.dist_ef_add_unit x i.2).trans (by linarith)
        have h2 := (h 0 (Nat.zero_le _) i.2 _ (by rw [S.Ω_zero]; trivial) hb').1
        have ha : 0 < sp S.L S.k 0 := Lattices.sp_pos S.Lpos 0
        have haC : aC S = ((sp S.L S.k 0 : ℝ) : ℂ) := by simp [aC, SequenceAverages.a0, sp]
        rw [hsp, hsc]
        simp only [Dfw, eq_zero_of_piF1_eq_of_not_bondOf hA hb, sub_zero, norm_smul, norm_inv, haC,
          Complex.norm_real, Real.norm_of_nonneg ha.le, G.opNorm_Ad (hU₀ _ _)]
        calc _ = sp S.L S.k 0 * ‖A i.2 (x + unit _ i.1)‖ := by field_simp
          _ ≤ M := h2
      · simp only [Dfw, eq_zero_of_piF1_eq_of_not_bondOf hA hb,
          eq_zero_of_piF1_eq_of_not_bondOf hA hb']
        simpa [Ad] using hM
    simpa using h1

/-- **The field of the Landau gauge of a critical configuration is a Landau critical field** (Core,
the proof of `lem:critical-expansion`): if `U^{u⁻¹} = e^{ia₀A}U₀` on the bonds of the support for
`u` with values in `G`, `A` takes its values in `𝔤`, vanishes off the bonds of the support and is in
the Landau gauge of `U₀`, the gauge transforms of `U` are critical (`lem:problem-covariance`), and
`𝖷(A) = 𝔟_B` (`eq:landau-constraint`), then `A` is a Landau critical field of `e^{iB}V₀`. -/
theorem landauCriticalFieldOn_of_gauge [NeZero N] {u : Site (SequenceAverages.N0 S) → GLN}
    (hu : ∀ x, u x ∈ G.carrier) (hA : ∀ μ x, A μ x ∈ G.lie)
    (hA0 : ∀ μ x, ¬SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x → A μ x = 0)
    (hgauge : ∀ μ x, SupportCont.BondOf (S.ef ⁻¹' ΩD) μ x →
      (U.gauge fun x ↦ (u x)⁻¹) μ x = AverageHolo.moveC U₀ (aC S • A) μ x)
    (hL : InLandauGauge S hG ΩD U₀ A)
    (hcov : ∀ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) →
      SupportedCriticalField S hG (S.ef ⁻¹' ΩD)
        (gaugeSupportedConfig S (S.ef ⁻¹' ΩD) u (restrictSupport S (S.ef ⁻¹' ΩD) U)))
    (hB : ∀ c ∈ retainedLayerBonds S ΩD, relativeAverage S U₀ A c =
      retainedBackgroundConstraint V₀ B c) :
    LandauCriticalFieldOn S hG ΩD V₀ U₀ B A where
  piF1_eq := by
    funext μ x
    change (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun x ↦ piProj hG (A μ x)) x = A μ x
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
    · rw [Set.indicator_of_mem hx,
        RelativeAverage.piProj_self hG (GaugeGroup.lie_subset_lieC (hA μ x))]
    · rw [Set.indicator_of_notMem hx, hA0 μ x hx]
  mem_lie := hA
  inLandauGauge := hL
  supportedCriticalField := by
    have h := hcov (fun x ↦ (u x)⁻¹) fun x ↦ G.carrier.inv_mem (hu x)
    rwa [gaugeSupportedConfig, restrictSupport_congr (U' := AverageHolo.moveC U₀ (aC S • A))] at h
    intro μ x hx
    rw [← hgauge μ x hx]
    have hx' : (μ, x) ∈ supportBondSet S (S.ef ⁻¹' ΩD) := hx
    simp only [Config.gauge, supportedConfigValue, hx', dite_true, restrictSupport]
  constraint_eq := funext fun c ↦ hB c.val c.property

end CoreLean.RetainedVariational
