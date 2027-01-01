module

public import CoreLean.WilsonLoop.Proof.GroupFactorBound
public import CoreLean.WilsonLoop.Proof.PreGroupingSum
public import CoreLean.WilsonLoop.Proof.RegroupingMajorant
public import CoreLean.WilsonLoop.Proof.StepGroupTotal
public import CoreLean.WilsonLoop.Proof.TermTensorWeight

/-!
# Absolute convergence of the sum over the terms — [WL] `prop:regrouping`, `thm:size-bound`

The rearrangement of [WL] `prop:regrouping`
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) supposes that the products of the
absolute values of the numerical factors of a term and of the norms of its tensors have a
convergent sum over the terms. This file proves it from the cube estimate `eq:size-bound-new` and
the finiteness of `eq:old-sum`, as in the last paragraph of the proof of `thm:size-bound`: the
product of a term is the product over its groups, so that the sum over the terms is at most the
exponential of the sum over the groups of the step; a group which is a single old member
contributes its norm `‖Y_W‖_{(k)}`, and every other group at most `P(𝒢)` of `eq:group-product`.

## Main statements

* `PreGroupingTerm.IsValid.eNorm_numericalFactor_mul_tensorWeight_toConstituents`: the product of
  the absolute factors of a term is the product over its groups.
* `PreGroupingTerm.hasSum_regrouping_termFactor_mul_ofConstituents`: the rearrangement of
  `prop:regrouping` for a contribution which is a function of the term.
* `StepGroup.eNorm_numericalFactor_mul_tensorWeight_le_groupProduct`: the product of a group at a
  configuration is at most `P(𝒢)`.
* `DressedLoopForm.IsDressed.tsum_eNorm_numericalFactor_mul_tensorWeight_le`: **the exponential
  bound** of the sum over the terms of the products of their absolute factors.
* `DressedLoopForm.IsDressed.summable_norm_preGrouping_of_sizeBound`: **the absolute convergence of
  the sum over the terms** for a word bounded by the norms of its tensors.
* `DressedLoopForm.IsDressed.hasSum_preGrouping_of_sizeBound`,
  `DressedLoopForm.IsDressed.hasSum_regrouping_of_sizeBound`: the sum over the terms as the sum over
  the bases of `eq:pre-grouping`, and as the sum over the sets of pairwise compatible groups.

## Implementation notes

The validity of a term tests only the compatibility of its members, so the exponential bound is on
the terms whose members are groups of the form, and the word is assumed to vanish on the others.
The bound of the word by the norms of its tensors is assumed here (expected from `lem:word-norm`,
at a real background, where the transports are unitary); the reference exponential `e^{-Ψ_∘(M)}` of
a marked polymer is part of the weight `H` of its tensor and occurs once. The majorant `B` of the
cube estimate is used only on the groups which are not a single old member.

## References

[WL] `eq:pre-grouping`, `prop:regrouping`, `eq:group-product`, `thm:size-bound`,
`eq:size-bound-new`, `eq:old-sum`.
-/

public section

open Finset
open scoped ENNReal

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)]

/-! ### The product of the absolute factors of a term -/

namespace PreGroupingTerm

variable (F) in
/-- **The product of the absolute factors of a term is the product over its groups** ([WL] the
proof of `thm:size-bound`, the convergence), for any weights `f` of the untouched members and `g`
of the marked polymers. -/
theorem IsValid.eNorm_numericalFactor_mul_tensorWeight_toConstituents
    [DecidableEq (TermConstituent γ t.label.ord_le hk)] (V V₀ : P → ℂ)
    (f : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (g : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    {Inc R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop}
    {IsOld : Multiset (TermGroup C γ t.label.ord_le) → Prop}
    {IsVac : Multiset (Finset (C.pi (k + 1) hk).Idx) → Prop}
    {u : PreGroupingTerm γ t.label.ord_le hk} (hu : u.IsValid Inc R IsOld IsVac) :
    ‖TermConstituent.numericalFactor F V V₀ u.toConstituents‖ₑ *
        TermConstituent.tensorWeight f g u.toConstituents =
      ∏ s ∈ (groupsEquiv Inc R IsOld IsVac ⟨u, hu⟩).1,
        ‖TermConstituent.numericalFactor F V V₀ s‖ₑ * TermConstituent.tensorWeight f g s := by
  have hsup := toConstituents_groupsEquiv_symm_apply (groupsEquiv Inc R IsOld IsVac ⟨u, hu⟩)
  rw [Equiv.symm_apply_apply] at hsup
  rw [hsup]
  exact TermConstituent.eNorm_numericalFactor_mul_tensorWeight_sup_of_isGroupFamily F V V₀ f g
    (fun _ h ↦ h.carriersValid) (fun _ h ↦ h.touchingValid) (groupsEquiv Inc R IsOld IsVac _).2

/-- **The rearrangement of [WL] `prop:regrouping` for a contribution `h` of the terms**: as
`hasSum_regrouping_termFactor_mul_of_summable_norm`, with `h` a function of the term instead of its
constituents; on a set of pairwise compatible groups it is read at the term of the union of their
constituents (`ofConstituents`). -/
theorem hasSum_regrouping_termFactor_mul_ofConstituents
    {hk₀ : k ≤ C.k} [DecidableEq (TermConstituent γ hk₀ hk)]
    {Inc R : TermGroup C γ hk₀ → TermGroup C γ hk₀ → Prop}
    {IsOld : Multiset (TermGroup C γ hk₀) → Prop}
    {IsVac : Multiset (Finset (C.pi (k + 1) hk).Idx) → Prop}
    {K : Type*} [NormedField K] [CompleteSpace K]
    (u : Finset (Finset (C.pi (k + 1) hk).Idx) × Multiset (Finset (C.pi (k + 1) hk).Idx) → K)
    (v : ℕ → Multiset (Finset (C.pi (k + 1) hk).Idx) → K)
    (φ : Multiset (TermGroup C γ hk₀) → K)
    (h : PreGroupingTerm γ hk₀ hk → K)
    (hsum : Summable fun z : {z : PreGroupingTerm γ hk₀ hk //
        z.IsValid Inc R IsOld IsVac} ↦
      ‖TermConstituent.termFactor u v φ z.1.toConstituents * h z.1‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk₀ hk)) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, TermConstituent.termFactor u v φ A) *
            h (ofConstituents γ hk₀ hk (𝔉.1.sup id)))
      (∑' z : {z : PreGroupingTerm γ hk₀ hk // z.IsValid Inc R IsOld IsVac},
        TermConstituent.termFactor u v φ z.1.toConstituents * h z.1) := by
  have hz (z : {z : PreGroupingTerm γ hk₀ hk // z.IsValid Inc R IsOld IsVac}) :
      h (ofConstituents γ hk₀ hk z.1.toConstituents) = h z.1 :=
    congrArg h (ofConstituents_toConstituents z.2)
  have hr := hasSum_regrouping_termFactor_mul_of_summable_norm (Inc := Inc) (R := R)
    (IsOld := IsOld) (IsVac := IsVac) u v φ (fun s ↦ h (ofConstituents γ _ hk s))
    (by simpa only [hz] using hsum)
  simpa only [hz] using hr

end PreGroupingTerm

/-! ### The product of the absolute factors of a group -/

namespace StepGroup

/-- The product of the absolute factors of a group which is a single old member is the weight of
the member ([WL] the proof of `thm:size-bound`, the convergence). -/
theorem eNorm_numericalFactor_mul_tensorWeight_of_eq_singleton (V V₀ : P → ℂ)
    (f : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (g : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    {A : StepGroup hk F P} {W : TermGroup C γ t.label.ord_le}
    (hA : A.constituents = {.inl (.inl W)}) :
    ‖TermConstituent.numericalFactor F V V₀ A.constituents‖ₑ *
      TermConstituent.tensorWeight f g A.constituents = f W := by
  have hW : TermConstituent.untouched A.constituents = {W} := by
    ext W'
    simp [hA]
  have hM : A.constituents.toRight = ∅ := by
    ext M
    simp [hA]
  rw [TermConstituent.tensorWeight, hW, hM, hA]
  simp [TermConstituent.numericalFactor, TermConstituent.termFactor,
    TermConstituent.constituentFactor]

variable [Fintype κ] {X : Type*} {D : Set X}

/-- **The product of the absolute factors of a group at a configuration of the space `D` of the
step is at most `P(𝒢)`** ([WL] `eq:group-product`), the factor of the transports being at least
one. -/
theorem eNorm_numericalFactor_mul_tensorWeight_le_groupProduct (A : StepGroup hk F P)
    (V : X → P → ℂ) (V₀ : P → ℂ)
    (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)
    {τ : ℝ} (hτ : 0 ≤ τ) {x : X} (hx : x ∈ D) :
    ‖TermConstituent.numericalFactor F (V x) V₀ A.constituents‖ₑ *
        TermConstituent.tensorWeight F.stepNorm (fun M ↦ H M.forgetLinks x) A.constituents ≤
      A.groupProduct τ (A.factorProduct D (fun y ↦ Cubes.clusterWeight P (V y))
        (Cubes.clusterWeight P V₀) H) :=
  (A.eNorm_termFactor_mul_le_factorProduct (fun y ↦ Cubes.clusterWeight P (V y))
    (Cubes.clusterWeight P V₀) H hx).trans
    (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))))

end StepGroup

/-! ### The absolute convergence -/

namespace DressedLoopForm.IsDressed

variable [Fintype κ] {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {X : Type*} {D : Set X} {V : X → P → ℂ} {V₀ : P → ℂ}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  {R τ : ℝ} {B : StepGroup hk F P → ℝ} {x : X}
  (hF : F.IsDressed π c b a hG) (hE : F.oldSum c ≠ ⊤) (hτ : 0 ≤ τ) (hx : x ∈ D)
  (hB : StepGroup.SizeBound c.ν (extentRate c.ν Λ) R B)
  (hmade : ∀ (A : StepGroup hk F P) Δ, A.IsMadeAt (.inr Δ) →
    A.groupProduct τ (A.factorProduct D (fun y ↦ Cubes.clusterWeight P (V y))
      (Cubes.clusterWeight P V₀) H) ≤ ENNReal.ofReal (B A))

include hF hE hτ hx hB hmade

/-- **The exponential bound of the sum over the terms** ([WL] the proof of `thm:size-bound`, the
convergence): under the cube estimate `eq:size-bound-new` for a majorant `B` of the products
`P(𝒢)`, and for a finite old sum, the sum over the valid terms with members in the form of the
products of the absolute values of their numerical factors and of the norms of their tensors is at
most the exponential of the number of the traversals of the step `k` times the old sum, plus the
number of the cubes of the torus times the right side of `eq:size-bound-new`. -/
theorem tsum_eNorm_numericalFactor_mul_tensorWeight_le :
    (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)},
      {z : PreGroupingTerm γ t.label.ord_le hk | ↑z.members ⊆ F.groups}.indicator
        (fun z ↦ ‖TermConstituent.numericalFactor F (V x) V₀ z.toConstituents‖ₑ *
          TermConstituent.tensorWeight F.stepNorm (fun M ↦ H M.forgetLinks x) z.toConstituents)
        u.1) ≤
      ENNReal.ofReal (Real.exp (#(loopTraversals γ (C.L ^ k)) * F.oldSum c +
        Fintype.card (C.pi (k + 1) hk).Idx *
          ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν * R)).toReal) := by
  classical
  let p : Finset (TermConstituent γ t.label.ord_le hk) → ℝ≥0∞ := fun s ↦
    ‖TermConstituent.numericalFactor F (V x) V₀ s‖ₑ *
      TermConstituent.tensorWeight F.stepNorm (fun M ↦ H M.forgetLinks x) s
  have hsingle (A : StepGroup hk F P) W (hA : A.constituents = {.inl (.inl W)}) :
      p A.constituents ≤ F.stepNorm W :=
    (A.eNorm_numericalFactor_mul_tensorWeight_of_eq_singleton _ _ _ _ hA).le
  have hnew (A : StepGroup hk F P) Δ (hA : A.IsMadeAt (.inr Δ)) :
      p A.constituents ≤ ENNReal.ofReal (B A) :=
    (A.eNorm_numericalFactor_mul_tensorWeight_le_groupProduct V V₀ H hτ hx).trans (hmade A Δ hA)
  have htop : #(loopTraversals γ (C.L ^ k)) * F.oldSum c + Fintype.card (C.pi (k + 1) hk).Idx *
      ENNReal.ofReal (Real.exp (2 * c.ν) / c.ν * R) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hE,
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top⟩
  have hsum := StepGroup.tsum_le_of_sizeBound (p := fun A ↦ p A.constituents) hF hB hsingle hnew
  refine (PreGroupingTerm.tsum_le_exp_tsum_groups hk F P p (fun z ↦ p z.toConstituents)
    (ne_top_of_le_ne_top htop hsum) fun u _ ↦
      (u.2.eNorm_numericalFactor_mul_tensorWeight_toConstituents F _ _ _ _).le).trans ?_
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono htop hsum))

variable {w : PreGroupingTerm γ t.label.ord_le hk → ℂ}
  (hw₀ : ∀ u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)},
    ¬ (↑u.1.members ⊆ F.groups) → w u.1.base = 0)
  (hw : ∀ u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)},
    (↑u.1.members ⊆ F.groups) →
    ‖(∏ M ∈ u.1.polymers, Complex.exp (-Psi P V₀ M)) * w u.1.base‖ₑ ≤
      (∏ W ∈ u.1.toConstituents.toLeft.toLeft \
        u.1.toConstituents.toRight.biUnion (fun M ↦ M.touched), F.stepNorm W) *
      (∏ M ∈ u.1.toConstituents.toRight, H M.forgetLinks x))

include hw₀ hw

/-- **The absolute convergence of the sum over the terms** ([WL] `prop:regrouping`, its hypothesis,
verified in `thm:size-bound`): at a configuration `x` of the space `D` of the step, let `B` be a
majorant of the products `P(𝒢)` of `eq:group-product` of the groups which are not a single old
member, with the cube estimate `eq:size-bound-new`, and let the old sum of `eq:old-sum` be finite.
Let `w` be a word of the bases which vanishes unless the members are groups of the form, and which,
with the reference exponentials `e^{-Ψ_∘(M)}`, is at most the product of the norms of the untouched
members and of the weights `H` of the marked polymers at `x` (assumed here; expected from
`lem:word-norm` at a real background). Then the contributions of the valid terms, their numerical
factors times the word with the reference exponentials, converge absolutely. -/
theorem summable_norm_preGrouping_of_sizeBound :
    Summable fun u : {u : PreGroupingTerm γ t.label.ord_le hk //
      u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
        F.IsReferenceCluster (Cubes.IsCluster P)} ↦
      ‖TermConstituent.numericalFactor F (V x) V₀ u.1.toConstituents *
        ((∏ M ∈ u.1.polymers, Complex.exp (-Psi P V₀ M)) * w u.1.base)‖ := by
  have hle := hF.tsum_eNorm_numericalFactor_mul_tensorWeight_le hE hτ hx hB hmade
  refine (ENNReal.summable_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((tsum_le_tsum fun u ↦ ?_).trans hle))).congr fun u ↦ toReal_eNorm _
  by_cases hu : ↑u.1.members ⊆ F.groups
  · rw [Set.indicator_of_mem (by exact hu), eNorm_mul]
    exact mul_le_mul_right (hw u hu) _
  · simp [hw₀ u hu]

/-- **The sum over the terms is the sum over the bases of `eq:pre-grouping`**, under the cube
estimate `eq:size-bound-new` (`summable_norm_preGrouping_of_sizeBound`) and the vacuum bounds of the
activities at the configuration and at the reference data
(`hasSum_preGrouping_of_summable_norm`). -/
theorem hasSum_preGrouping_of_sizeBound {κ₁ κ₀ : ℝ}
    (hV : (C.pi (k + 1) hk).IsVacuumBounded κ₁ (V x))
    (hV₀ : (C.pi (k + 1) hk).IsVacuumBounded κ₀ V₀)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ₁ : kappaVac ≤ κ₁) (hκ₀ : kappaVac ≤ κ₀) :
    HasSum (fun q : PreGroupingTerm.Base F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
          F.IsReferenceCluster (Cubes.IsCluster P) ↦
        F.interaction q.1.members *
          ((∏ M ∈ q.1.polymers, Complex.exp (-Psi P (V x) M)) * Qm P (V x) q.1.polymers) * w q.1)
      (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
          u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            F.IsReferenceCluster (Cubes.IsCluster P)},
        TermConstituent.numericalFactor F (V x) V₀ u.1.toConstituents *
          ((∏ M ∈ u.1.polymers, Complex.exp (-Psi P V₀ M)) * w u.1.base)) :=
  hF.hasSum_preGrouping_of_summable_norm hV hV₀ hP hκ₁ hκ₀ _ w
    (hF.summable_norm_preGrouping_of_sizeBound hE hτ hx hB hmade hw₀ hw)

/-- **The sum over the terms is the sum over the sets of pairwise compatible groups**
([WL] `prop:regrouping`, `eq:regrouped`), under the cube estimate `eq:size-bound-new`
(`summable_norm_preGrouping_of_sizeBound`): the numerical factors are distributed over the groups,
and the word is that of the base of the term of the union of their constituents
(`PreGroupingTerm.ofConstituents`). For `w = PreGroupingTerm.word F tr u y T` with cyclic
functionals `tr`, `StepGroup.hasSum_word_insertion` in `GroupFamilyWord` converts this sum to
the sum of the words of `Y_𝒢`. It uses `StepGroup.IsCompatibleFamily.word_base` and absorbs
the reference exponentials into the marked tensors. -/
theorem hasSum_regrouping_of_sizeBound [DecidableEq (TermConstituent γ t.label.ord_le hk)] :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk)) //
          TermConstituent.IsGroupFamily F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            (TermConstituent.IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉} ↦
        (∏ A ∈ 𝔉.1, TermConstituent.numericalFactor F (V x) V₀ A) *
          ((∏ M ∈ (PreGroupingTerm.ofConstituents γ _ hk (𝔉.1.sup id)).polymers,
            Complex.exp (-Psi P V₀ M)) *
              w (PreGroupingTerm.ofConstituents γ _ hk (𝔉.1.sup id)).base))
      (∑' u : {u : PreGroupingTerm γ t.label.ord_le hk //
          u.IsValid F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            F.IsReferenceCluster (Cubes.IsCluster P)},
        TermConstituent.numericalFactor F (V x) V₀ u.1.toConstituents *
          ((∏ M ∈ u.1.polymers, Complex.exp (-Psi P V₀ M)) * w u.1.base)) := by
  exact PreGroupingTerm.hasSum_regrouping_termFactor_mul_ofConstituents _ _ _
    (fun z ↦ (∏ M ∈ z.polymers, Complex.exp (-Psi P V₀ M)) * w z.base)
    (hF.summable_norm_preGrouping_of_sizeBound hE hτ hx hB hmade hw₀ hw)

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
