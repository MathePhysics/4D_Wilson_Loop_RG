module

public import CoreLean.WilsonLoop.Core.ConstructionPairRestrict
public import CoreLean.WilsonLoop.Core.DeepMembership
public import CoreLean.WilsonLoop.Core.DeepMembershipPairs
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge

/-!
# The explicit conditions of a restriction, by `prop:membership-step` with the zero field

The restriction to a domain `X ⊆ Y` of a finer scale `j ≤ n` of a pair with the explicit
conditions with the radii `ρ⁺` at the scale `n + 1` on `Y` satisfies the explicit conditions with
the radii `θρ` at the scale `j` on `X` (Core `def:evaluation-pairs`, `prop:membership-step` and the
remark after it, `Continuum Limit Drafts/BALABAN_CORE.tex`): the restriction is the moved pair with
the zero field and the zero function, and upstream's `explicitConditions_step` gives (E1), (E3),
(E4); the condition (E2) on the gauge field is the Core's `lem:layer-gauges`, a hypothesis here.
With it, the hypotheses on the explicit conditions of the restrictions in
`Core/ConstructionPairRestrict.lean` are discharged.

## Main definitions

* `CoreLean.WilsonLoop.EvaluationRadii.toStepRadii`: our radii with the numbers `β`, `C_α`, `c`
  as upstream's `StepRadii`; its radius of the moves is `c ρ₀` (`toStepRadii_ρ₂`), not our `ρ₂`.
* `CoreLean.WilsonLoop.Scales.IsStepSeparated`: a label separated as in `prop:membership-step`,
  upstream's `PairData.IsSeparated` of a label.

## Main statements

* `CoreLean.MovedPlaquette.move_zero`, `CoreLean.RetainedSmallField.movedSecond_zero_zero`: the
  move by the zero field and the zero function.
* `CoreLean.WilsonLoop.Label.isStepSeparated`: the labels of `def:labels` are separated as in
  `prop:membership-step`.
* `CoreLean.WilsonLoop.HasExplicitConditions.stepRestrict`: the explicit conditions with the radii
  `θρ` of a restriction to a finer scale, for radii with the conditions of `prop:membership-step`
  (`StepRadii.IsValid`), a separated label, `L ≥ 28`, and (E2) of the restricted gauge field
  (`HasLayerGauges`).
* `CoreLean.WilsonLoop.IsConstructionPair.restrict_of_le_of_stepRadii`,
  `IsConstructionPair.restrict_mem_scaledConstructionPairs_of_stepRadii`,
  `restrict_mem_scaledConstructionPairs_of_isUnion_of_stepRadii`: the restrictions of the pairs of
  the constructions with (E2) only.

## Implementation notes

* `HasExplicitConditions.deepRestrict` (`Core/DeepMembership.lean`, `lem:deep-restriction`) is the
  other route: on an interior domain, for radii with `eq:deep-restriction`, it proves (E2) as well.
  The route here asks neither, but asks the conditions of `prop:membership-step` on the radii and
  (E2).
* The restriction is taken first, at the scale `n + 1` (`IsLayerPairRep.restrict`), so that
  upstream's step is applied with `X = Y` and the configurations of the restricted pair, continued
  by `1` off `X`, are those of the bridge (`isLayerPairRep_explicit_iff_seqDom`).

## References

* Core `def:evaluation-pairs`, `prop:membership-step` and the remark after it, `lem:layer-gauges`,
  `eq:moved-pair`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SeqDom SequenceAverages RetainedSmallField

/-! ### The radii as upstream's `StepRadii` -/

namespace EvaluationRadii

/-- **Our radii as upstream's numbers of the sets of pairs** (Core `def:evaluation-pairs`,
`prop:membership-step`): `θ`, `C_J`, `ρ₀`, `ρ₁` of `R`, with the exponent `β` of the factors and the
numbers `C_α`, `c` of `prop:membership-step`.  Upstream's radius of the fields of the moves is
`c ρ₀` (`StepRadii.ρ₂`); ours is the free radius `R.ρ₂`. The numbers of the regularity are not used here. -/
def toStepRadii (R : EvaluationRadii) (β Cα c : ℝ) : StepRadii :=
  ⟨R.θ, β, R.CJ, Cα, c, R.ρ₀, R.ρ₁, 0, 1⟩

variable (R : EvaluationRadii) (β Cα c : ℝ)

@[simp] theorem toStepRadii_θ : (R.toStepRadii β Cα c).θ = R.θ := rfl

@[simp] theorem toStepRadii_β : (R.toStepRadii β Cα c).β = β := rfl

@[simp] theorem toStepRadii_CJ : (R.toStepRadii β Cα c).CJ = R.CJ := rfl

@[simp] theorem toStepRadii_Cα : (R.toStepRadii β Cα c).Cα = Cα := rfl

@[simp] theorem toStepRadii_c : (R.toStepRadii β Cα c).c = c := rfl

@[simp] theorem toStepRadii_ρ₀ : (R.toStepRadii β Cα c).ρ₀ = R.ρ₀ := rfl

@[simp] theorem toStepRadii_ρ₁ : (R.toStepRadii β Cα c).ρ₁ = R.ρ₁ := rfl

@[simp] theorem toStepRadii_ρ₂ (i : ℕ) : (R.toStepRadii β Cα c).ρ₂ i = c * R.ρ₀ i := rfl

/-- The factors of upstream's large sets are those of our bounds with the radii `ρ⁺`. -/
theorem plusBounds_eq_explicit (j : ℕ) :
    R.plusBounds β j = LayerBounds.explicit (R.toStepRadii β Cα c).ρ₀ (R.toStepRadii β Cα c).ρ₁
      (R.toStepRadii β Cα c).CJ ((R.toStepRadii β Cα c).factor .large j)
      ((R.toStepRadii β Cα c).gaugeFactor .large) := rfl

/-- The factors of upstream's small sets are those of our bounds with the radii `θρ`. -/
theorem scaledBounds_eq_explicit (j : ℕ) :
    R.scaledBounds β j = LayerBounds.explicit (R.toStepRadii β Cα c).ρ₀ (R.toStepRadii β Cα c).ρ₁
      (R.toStepRadii β Cα c).CJ ((R.toStepRadii β Cα c).factor .strict j)
      ((R.toStepRadii β Cα c).gaugeFactor .strict) := rfl

end EvaluationRadii

/-! ### The moves by the zero field -/

/-- The move of a configuration by the zero field is the configuration. -/
@[simp]
theorem _root_.CoreLean.MovedPlaquette.move_zero {n : ℕ} [NeZero n] (U : Config N n) (η : ℝ) :
    MovedPlaquette.move U (0 : Form1 N n) η = U := by
  rw [DirectAction.move_eq_expMul, expMul_zero']

/-- The second entry of the move by the zero field and the zero function is the second entry. -/
@[simp]
theorem _root_.CoreLean.RetainedSmallField.movedSecond_zero_zero (S : SeqDom) {G : GaugeGroup N}
    (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S)) :
    movedSecond S hG U J 0 0 = J := by
  funext μ x
  rw [movedSecond_zero, expMul_zero', sub_self, add_zero]

/-! ### The separation of the labels in `prop:membership-step` -/

namespace Scales

variable (S : Scales)

/-- **A label separated as in `prop:membership-step` up to the scale `n`**: `Ω_0` is the whole
lattice, and for `i < n` every point of the torus within `3 a_{i+1}` of the closed union of the
cells of `Ω_{i+1}` lies in that of `Ω_i`.  The labels of `def:labels` are separated
(`CoreLean.WilsonLoop.Label.isStepSeparated`); this is upstream's `PairData.IsSeparated` of a
label. -/
structure IsStepSeparated (Ω : ℕ → Finset (Site S.size)) (n : ℕ) : Prop where
  /-- `Ω_0` is the whole lattice. -/
  zero : Ω 0 = univ
  /-- The `3 a_{i+1}`-neighbourhood of the cells of `Ω_{i+1}` lies in the cells of `Ω_i`. -/
  sep : ∀ i < n, ∀ y ∈ S.toTorus (Ω (i + 1)), ∀ z,
    dist y z ≤ 3 * S.spacing (i + 1) → z ∈ S.toTorus (Ω i)

variable {S}

theorem IsStepSeparated.mono {Ω : ℕ → Finset (Site S.size)} {m n : ℕ}
    (h : S.IsStepSeparated Ω n) (hmn : m ≤ n) : S.IsStepSeparated Ω m :=
  ⟨h.zero, fun i hi ↦ h.sep i (hi.trans_le hmn)⟩

end Scales

/-- **The labels are separated as in `prop:membership-step`**, up to every scale (Core
`def:labels`, `eq:separation`): `dist(Ω_i^c, Ω_{i+1}) ≥ (27 M L^i + 1) a₀ > 3 a_{i+1}` for
`1 ≤ i < ord`, `Ω_{i+1} = ∅` for `i ≥ ord`, and `Ω_0 = 𝕋`. -/
theorem Label.isStepSeparated {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) {n : ℕ} :
    C.IsStepSeparated ℓ.Ω n := by
  refine ⟨ℓ.Ω_zero, fun i _ y hy z hz ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [ℓ.Ω_zero, Scales.toTorus_univ]
    exact Set.mem_univ z
  rcases lt_or_ge i ord with hi | hi
  swap
  · obtain ⟨x, hx, -⟩ := Scales.mem_toTorus.1 hy
    simp [ℓ.Ω_of_lt (i + 1) (by omega)] at hx
  by_contra hzΩ
  have hd := C.le_dist_of_distGE (ℓ.sep i hi0 hi) (C.compl_toTorus_subset _ hzΩ) hy
  rw [dist_comm, ← C.sp_eq_spacing, sp_eq_natCast_mul_eta] at hz
  have he : 0 < eta C.L C.k := eta_pos C.L_pos
  have hLM : (3 * (C.L ^ (i + 1) : ℕ) : ℝ) < ((27 * C.M * C.L ^ i + 1 : ℕ) : ℝ) := by
    have := C.L_le_M
    exact_mod_cast (show 3 * C.L ^ (i + 1) < 27 * C.M * C.L ^ i + 1 by
      rw [pow_succ']; nlinarith [Nat.zero_le (C.L ^ i)])
  nlinarith

/-! ### The explicit conditions of the restrictions -/

variable {C : CubeSystem} {G : GaugeGroup N} [NeZero N] {P : PairSpaceParams N C G}
  {R : EvaluationRadii} {Cα c : ℝ}

/-- **The explicit conditions of a restriction to a finer scale** (Core `prop:membership-step`
with the zero field, and the remark after it): let `q` be a pair on `Y` with the explicit
conditions with the radii `ρ⁺` at the scale `n + 1 ≤ k` for the label `Ω'`, separated as in
`prop:membership-step` (`Scales.IsStepSeparated`, true of the labels by `Label.isStepSeparated`),
for radii with the conditions of `prop:membership-step` (`StepRadii.IsValid`) and `L ≥ 28`.  Then
the restriction of `q` to `X ⊆ Y` satisfies the explicit conditions with the radii `θρ` at every
scale `j ≤ n`, for every label `Ω ⊆ Ω'` up to `j` with `Ω_0 = 𝕋`, as soon as the restricted gauge
field satisfies (E2) with the radii `θρ₀` (`HasLayerGauges`, Core `lem:layer-gauges`).

The number `c` of the radius `c ρ₀` of the moves is free (`c = 0` is admissible): the move here is
by the zero field. -/
theorem HasExplicitConditions.stepRestrict (hR : (R.toStepRadii P.β Cα c).IsValid N C.L)
    (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L)
    {Ω' Ω : ℕ → Finset (Site C.size)} {n j : ℕ} {X Y : Finset (Site C.size)} {q : PairOn N Y}
    {U : SupportField G Y} (h : HasExplicitConditions P Ω' (R.plusBounds P.β (n + 1)) (n + 1) q U)
    (hXY : X ⊆ Y) (hn : n + 1 ≤ C.k) (hjn : j ≤ n) (hΩ' : C.IsStepSeparated Ω' n)
    (hΩ0 : Ω 0 = univ) (hΩ : ∀ i ≤ j, Ω i ⊆ Ω' i)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig) :
    HasExplicitConditions P Ω (R.scaledBounds P.β j) j (q.restrict hXY)
      (SupportField.restrict X (U.extend 1)) := by
  obtain ⟨A', F, hA⟩ := h
  have hAX := hA.restrict hXY hn
  have hq : ∀ b, (q.restrict hXY).U b ∈ G.complexified := fun b ↦ by
    have := PairOn.toConfig_mem_complexified_of_eq P.setting.hG hComplex hAX.eq hAX.form_mem
      b.1.1 b.1.2
    rwa [PairOn.toConfig_of_mem _ b.2] at this
  have hc0 : 0 ≤ c * R.ρ₀ n := mul_nonneg hR.c_nonneg (hR.ρ₀_nonneg n)
  have hstep := explicitConditions_step P.setting.hG hComplex P.setting.pair hL
    (show 1 ≤ C.eM by have := C.eM₂_add_two_le; omega) (Nat.le_of_succ_le hn) hjn
    (by rw [hΩ'.zero]; exact Scales.toTorus_univ) (by rw [hΩ0]; exact Scales.toTorus_univ)
    (fun i hi y hy z hz ↦ hΩ'.sep i hi y hy z
      (by rwa [show sp C.seqDom.L C.seqDom.k (i + 1) = C.spacing (i + 1) from
        C.sp_eq_spacing (i + 1)] at hz))
    (fun i hi ↦ Scales.toTorus_mono (hΩ i hi)) subset_rfl hR.half_le hR.lt_one.le hR.β_nonneg
    hR.β_le hR.ρ₀_nonneg hR.ρ₁_nonneg hR.growth₀ hR.growth₁ le_rfl hR.one_le_CJ hR.one_le_Cα
    hR.c_nonneg hR.ρ₀_le (hR.step.trans_eq (sub_zero _).symm) hR.small
    (hAX.explicitConditions_seqDom hq)
    (A := 0) (fun _ _ ↦ (G.lieCSubmodule P.setting.hG).zero_mem)
    (fieldBounds_zero _ _ _ _ _ hc0) (ψ' := 0)
    (fun _ ↦ (G.lieCSubmodule P.setting.hG).zero_mem)
    ((mul_eq_zero_of_right _ (sup0On_zero _ _)).trans_le hc0)
    ((mul_eq_zero_of_right _ (holder0On_zero _ _ _ _ _)).trans_le hc0)
  simp only [zero_mul, sub_zero] at hstep
  rw [MovedPlaquette.move_zero, movedSecond_zero_zero] at hstep
  exact ⟨_, _, IsLayerPairRep.of_explicitConditions_seqDom (F := ⟨_, _, _⟩) hstep hE2 hAX.J_mem
    (R.nonnegUpTo_scaledBounds P.β_lt_one.le)⟩

namespace IsConstructionPair

variable {D : ℕ → Set (Finset (Site C.size))} {𝓚 : ConstructionClasses C G} {o : ℕ∞}
  {κ : ConstructionKind} {Ω' Ω : ℕ → Finset (Site C.size)} {i j : ℕ} {Y X : Finset (Site C.size)}
  {q : PairOn N Y} {U : SupportField G Y} {𝔄 : Form1 N C.size}

/-- **The restriction of a pair to a domain of a finer scale is a moved pair** (Core
`def:evaluation-pairs`(iii), `prop:membership-step` and the remark after it): `restrict_of_le`
with the explicit conditions of the restriction from `HasExplicitConditions.stepRestrict`, given
(E2) of the restricted gauge field (Core `lem:layer-gauges`). -/
theorem restrict_of_le_of_stepRadii (h : IsConstructionPair P D R 𝓚 o κ Ω' (i + 1) Y q U 𝔄)
    (hR : (R.toStepRadii P.β Cα c).IsValid N C.L) (hComplex : G.carrier ≤ G.complexified)
    (hL : 28 ≤ C.L) (hji : j ≤ i) (hXY : X ⊆ Y) (hXD : X ∈ D j) (hΩ' : C.IsStepSeparated Ω' i)
    (hΩ0 : Ω 0 = univ) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig) :
    IsConstructionPair P D R 𝓚 o .moved Ω j X (q.restrict hXY)
      (SupportField.restrict X (U.extend 1)) 𝔄 :=
  h.restrict_of_le hji hXY hΩ hXD
    (h.hasExplicitConditions.stepRestrict hR hComplex hL hXY h.le_k hji hΩ' hΩ0 hΩ
      hE2).plusBounds_of_scaledBounds

/-- **The restriction of a pair to a domain of a finer scale lies in `𝔈_j(X; θρ)`** (Core, the
remark after `prop:membership-step`): `restrict_mem_scaledConstructionPairs` with the explicit
conditions of the restriction from `HasExplicitConditions.stepRestrict`, given (E2) of the
restricted gauge field (Core `lem:layer-gauges`). -/
theorem restrict_mem_scaledConstructionPairs_of_stepRadii
    (h : IsConstructionPair P D R 𝓚 o κ Ω' (i + 1) Y q U 𝔄)
    (hR : (R.toStepRadii P.β Cα c).IsValid N C.L) (hComplex : G.carrier ≤ G.complexified)
    (hL : 28 ≤ C.L) (hji : j ≤ i) (hXY : X ⊆ Y) (hXD : X ∈ D j) (hΩ' : C.IsStepSeparated Ω' i)
    (hΩ0 : Ω 0 = univ) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    (hE2 : HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
      ((SupportField.restrict X (U.extend 1)).extend 1).toConfig) :
    q.restrict hXY ∈ scaledConstructionPairs P D R 𝓚 Ω j X :=
  h.restrict_mem_scaledConstructionPairs hji hXY hΩ hXD
    (h.hasExplicitConditions.stepRestrict hR hComplex hL hXY h.le_k hji hΩ' hΩ0 hΩ hE2)

end IsConstructionPair

/-- **The restrictions to the domains of a finer scale, for the full sets**, with (E2) only (the
geometric step of [WL] `lem:space-inclusion`(ii), with Core `prop:membership-step` and the remark
after it): `restrict_mem_scaledConstructionPairs_of_isUnion` with the explicit conditions of the
restrictions from `HasExplicitConditions.stepRestrict`.  The label `Ω'` of the pairs on the domains
of `𝐃_m` is separated as in `prop:membership-step`, and the restricted gauge fields of their
formations satisfy (E2) with the radii `θρ₀` (Core `lem:layer-gauges`). -/
theorem restrict_mem_scaledConstructionPairs_of_isUnion_of_stepRadii
    {𝓚 : ConstructionClasses C G} (hR : (R.toStepRadii P.β Cα c).IsValid N C.L)
    (hComplex : G.carrier ≤ G.complexified) (hL : 28 ≤ C.L)
    {Ω' Ω : ℕ → Finset (Site C.size)} {j m : ℕ} (hjm : j < m) (hm : m ≤ C.k)
    (hΩ' : C.IsStepSeparated Ω' (m - 1)) (hΩ0 : Ω 0 = univ) (hΩ : ∀ l ≤ j, Ω l ⊆ Ω' l)
    {Λ X : Finset (Site C.size)} (hΛ : (C.pi m hm).IsUnion Λ) (hX : X ∈ C.domainSites j)
    (hXΛ : X ⊆ Λ) {q : PairOn N Λ}
    (hq : ∀ Y ∈ C.domainSites m, ∀ hY : Y ⊆ Λ, ∃ o κ U 𝔄,
      IsConstructionPair P C.domainSites R 𝓚 o κ Ω' m Y (q.restrict hY) U 𝔄 ∧
        ∀ X ∈ C.domainSites j, X ⊆ Y →
          HasLayerGauges C G P.Br Ω j X (R.scaledBounds P.β j).box
            ((SupportField.restrict X (U.extend 1)).extend 1).toConfig) :
    q.restrict hXΛ ∈ scaledConstructionPairs P C.domainSites R 𝓚 Ω j X := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  refine restrict_mem_scaledConstructionPairs_of_isUnion hjm hm hΩ hΛ hX hXΛ
    fun Y hY hYΛ ↦ ?_
  obtain ⟨o, κ, U, 𝔄, h, hE2⟩ := hq Y hY hYΛ
  refine ⟨o, κ, U, 𝔄, h, fun X' hX' hXY ↦ ?_⟩
  have := h.hasExplicitConditions.stepRestrict hR hComplex hL hXY h.le_k
    (Nat.lt_succ_iff.1 hjm) hΩ' hΩ0 hΩ (hE2 X' hX' hXY)
  rwa [PairOn.restrict_restrict] at this

end WilsonLoop

end CoreLean
