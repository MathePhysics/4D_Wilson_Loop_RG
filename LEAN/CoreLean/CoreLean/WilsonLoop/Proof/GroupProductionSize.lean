module

public import CoreLean.WilsonLoop.Proof.NewInsertions
public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# The production size of the groups of a step — [WL] `cor:production-bound`

The cube estimate of [WL] `thm:size-bound` and the flat subtraction of `cor:production-bound` are
stated here for one and the same product `P(𝒢)` of `eq:group-product`. The insertions may take
their values in a different space for each group.

## Main statements

* `StepGroup.prodSize_le_of_groupProduct`: for one group, the supremum after the subtraction plus
  the absolute flat value is at most `3 e^{ν σ(𝒢)} P(𝒢)`.
* `StepGroup.exists_sizeBound_and_prodSize_le`: real products `f = P` with both the cube estimate
  `StepGroup.SizeBound` and the bound of the sizes of all groups made at a cube or a traversal.
* `StepGroup.tsum_prodSize_le`: the sum `eq:size-bound` of these sizes at a cube or a traversal.

## Implementation notes

The bound `eq:group-sup` of the insertion before the subtraction is a hypothesis, in `ℝ≥0∞`. It
is converted to a real bound only at the groups made at a cube, where the rooted sums show that
the product is finite. A group whose insertion is not split has the flat value `0`; for a split
group the flat value is bounded by the insertion at a point of the evaluation set, the reference
data.

## References

[WL] `eq:group-product`, `eq:group-sup`, `lem:group-weight`, `thm:size-bound`,
`cor:production-bound`, `eq:size-bound`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k}
  {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {X : Type*} {D : Set X} {τ : ℝ}

/-- [WL] `cor:production-bound` for one group, `S_𝒢 ≤ 3 e^{ν σ(𝒢)} P(𝒢)`. Here `f` is the real
value of the product `P(𝒢)` of `eq:group-product` with the other factors `p`, `hY` is
`eq:group-sup`, `U` is the transport and `z` the flat value (`0` if the insertion is not split). -/
theorem prodSize_le_of_groupProduct (g : StepGroup hk F P) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] {Y U : X → V} {z : ℂ} {ν f : ℝ} {p : ℝ≥0∞}
    (hν : 0 ≤ ν) (hτ : τ ≤ ν / C.M) (hf : 0 ≤ f) (hfp : ENNReal.ofReal f = g.groupProduct τ p)
    (hY : ∀ x ∈ D, ‖Y x‖ₑ ≤ g.groupProduct τ p)
    (hU : ∀ x ∈ D, ‖U x‖ ≤ Real.exp (τ * (g.toInsertionGroup.traversals C.M).card))
    (hz : z = 0 ∨ ∃ x ∈ D, ‖z‖ ≤ ‖Y x‖) :
    (⨆ x ∈ D, ‖Y x - z • U x‖ₑ) + ‖z‖ₑ ≤
      ENNReal.ofReal (3 * Real.exp (ν * g.toInsertionGroup.size C.M) * f) := by
  have hM : 0 < C.M := pow_pos C.L_pos _
  have hσ : 0 ≤ g.toInsertionGroup.size C.M :=
    zero_le_one.trans (g.toInsertionGroup.one_le_size C.M)
  have hτM : τ * C.M ≤ ν := (le_div_iff₀ (by exact_mod_cast hM)).1 hτ
  refine iSup_enorm_sub_smul_add_enorm_le (mul_nonneg hν hσ) (fun x hx ↦ ?_) (fun x hx ↦ ?_) hz
  · rw [← ENNReal.ofReal_le_ofReal_iff hf, ofReal_norm, hfp]
    exact hY x hx
  · exact (hU x hx).trans
      (Real.exp_le_exp.2 (g.toInsertionGroup.mul_card_traversals_le hM hν hτM))

variable {Λ : ℝ} {c : DressedLoopConstants Λ} {π : ∀ i, UnitaryRep G (d i)}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {m : ℕ} [NeZero m] {hm : C.L ^ (k + 1) * m = C.size} {ℓ : κ → Loop m} {q : ℕ}
  {φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ}
  {B : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℝ}
  {H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞}
  {R : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → ℝ≥0∞}
  {w : TermConstituent γ t.label.ord_le hk → ℝ} {A B' O : ℝ}
  {V : StepGroup hk F P → Type*} [∀ g, NormedAddCommGroup (V g)] [∀ g, NormedSpace ℂ (V g)]
  {Y U : ∀ g, X → V g} {z : StepGroup hk F P → ℂ}
  (hF : F.IsDressed π c b a hG) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
  (hγ : IsStepLoops γ (C.L ^ (k + 1)) m hm ℓ Λ q) (hΛ : 2 ≤ Λ) (hτ : τ ≤ c.ν / C.M)
  (hb : ClusterBounds P D φ φ₀ B)
  (hH : ∀ v, .inr v ∈ occurringVertices hk F P → ∀ x ∈ D, H v x ≤ R v)
  (hR : RootedTotals hk F P c B R w (A + B') O) (hA : 0 ≤ A) (hB' : 0 ≤ B')
  (hE : A + B' + O ≤ c.ν / 2)
  (hY : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) → ∀ x ∈ D,
    ‖Y g x‖ₑ ≤ g.groupProduct τ (g.factorProduct D φ φ₀ H))
  (hU : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) → ∀ x ∈ D,
    ‖U g x‖ ≤ Real.exp (τ * (g.toInsertionGroup.traversals C.M).card))
  (hz : ∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) → z g = 0 ∨ ∃ x ∈ D, ‖z g‖ ≤ ‖Y g x‖)

include hF hP hγ hΛ hτ hb hH hR hA hB' hE hY hU hz

/-- **The cube estimate and the flat subtraction for one product** ([WL] `thm:size-bound`,
`cor:production-bound`). The real numbers `f g` are the products `P(𝒢)` of `eq:group-product` at
the groups made at a cube. They satisfy the cube estimate `eq:size-bound-new`, and the size after
the subtraction `S_𝒢 = sup_D ‖Y_𝒢 - z_𝒢 U_𝒢‖ + |z_𝒢|` is at most `3 e^{ν σ(𝒢)} f 𝒢` for every
group made at a cube or a traversal. The hypothesis `hY` is `eq:group-sup`. -/
theorem exists_sizeBound_and_prodSize_le :
    ∃ f : StepGroup hk F P → ℝ, (∀ g, 0 ≤ f g) ∧
      SizeBound c.ν (extentRate c.ν Λ) (sizeBoundTotal c.ν A B' O) f ∧
      (∀ (g : StepGroup hk F P) Δ, g.IsMadeAt (.inr Δ) →
        ENNReal.ofReal (f g) = g.groupProduct τ (g.factorProduct D φ φ₀ H)) ∧
      ∀ p (g : StepGroup hk F P), g.IsMadeAt p →
        (⨆ x ∈ D, ‖Y g x - z g • U g x‖ₑ) + ‖z g‖ₑ ≤
          ENNReal.ofReal (3 * Real.exp (c.ν * g.toInsertionGroup.size C.M) * f g) := by
  obtain ⟨f, hf, hprod, hsize⟩ :=
    exists_sizeBound_of_rootedSumLE hF hP hγ hΛ hτ hb hH hR hA hB' hE
  refine ⟨f, hf, hsize, hprod, fun p g hg ↦ ?_⟩
  obtain ⟨u, -, hu⟩ := exists_cubes_of_isMadeAt (F := F) (P := P) hγ p
  obtain ⟨Δ, -, hΔ⟩ := hu g hg
  exact g.prodSize_le_of_groupProduct c.ν_pos.le hτ (hf g) (hprod g Δ hΔ) (hY g Δ hΔ)
    (hU g Δ hΔ) (hz g Δ hΔ)

/-- **The production bound for the sizes after the subtraction** ([WL] `cor:production-bound`,
`eq:size-bound`), at a cube or a traversal `p`. Take `r = 0` for the production clause and
`r = 7/16` for the further factor. Only the upper bound on `θ` is needed. -/
theorem tsum_prodSize_le {r : ℝ} (hr : r ≤ 7 / 16) (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx)
    {θ : StepGroup hk F P → ℝ}
    (hθ : ∀ g, g.IsMadeAt p → θ g ≤ c.ν * g.toInsertionGroup.size C.M / 16) :
    ∑' g : StepGroup hk F P, {g | g.IsMadeAt p}.indicator
      (fun g ↦ g.weightedSize (θ g) ((1 + r) * c.ν) (extentRate c.ν Λ)
        ((⨆ x ∈ D, ‖Y g x - z g • U g x‖ₑ) + ‖z g‖ₑ)) g ≤
      ENNReal.ofReal (6 * Real.exp (2 * c.ν) / c.ν * sizeBoundTotal c.ν A B' O) := by
  obtain ⟨f, -, hsize, -, hS⟩ :=
    exists_sizeBound_and_prodSize_le hF hP hγ hΛ hτ hb hH hR hA hB' hE hY hU hz
  exact tsum_production_le hγ hsize c.ν_pos.le hr p hθ (hS p)

end StepGroup

end CoreLean.WilsonLoop
