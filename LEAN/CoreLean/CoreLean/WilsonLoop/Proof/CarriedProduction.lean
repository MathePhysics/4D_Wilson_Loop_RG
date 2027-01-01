module

public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# The production bounds of the earlier steps at a later order — [WL] `def:dressed-loop`(vii)

A group made at a step `j ≤ k` is a group of the terms of every order `n ≥ k`: its grid `π_j`,
its geometry, its tag and its size do not change. This file gives the inclusion of the groups of
the order `k` into those of the order `n` and carries the production clauses of the steps `j ≤ k`
from a form of the order `k` in the strong class to a form of the order `n`.

## Main definitions

* `CoreLean.WilsonLoop.TermGroup.castLE`: the embedding of the groups of a term of the order `k`
  into the groups of a term of an order `n ≥ k`.

## Main statements

* `TermGroup.exists_castLE`: the embedding keeps the tagged group, and its range consists of the
  groups made at the steps `j ≤ k`.
* `TermGroup.tsum_isMadeAtStep_le_of_castLE`: a sum over the groups of the order `n` made at a
  step `j ≤ k` at a place is at most a sum over groups of the order `k`, if the summands compare
  on the groups which occur.
* `FullDressedLoopForm.IsFullyDressed.tsum_productionMadeWeight_le_of_carried`: the bounds
  `eq:production-clause` and `eq:species-production` of the steps `j ≤ k` for a form of the
  order `n` whose groups made at these steps are groups of a form in the strong class, with no
  larger recorded sizes `S_W` and weights `θ(W)`.

## Implementation notes

The form of the order `n` is arbitrary: it is not assumed to be in the strong class, and a group
of the earlier form need not remain in it (in the regrouping [WL] `prop:regrouping` the members
which are absorbed into a group of the step disappear). That the groups which remain come from
the earlier form, with the recorded sizes and weights, is a hypothesis, to be met by the
construction of the form of the next step.

## References

[WL] `sec:dressed-loops`(a), `def:dressed-loop`(vii), `eq:production-clause`,
`eq:species-production`, `prop:regrouping`, `lem:cross-wrapping`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-! ### The groups of an order among those of a later order -/

namespace TermGroup

section Embedding

variable {κ : Type*} {γ : κ → List (Bond C.size)} {k m n : ℕ}
  {hk : k ≤ C.k} {hm : m ≤ C.k} {hn : n ≤ C.k}

/-- **The groups of the order `k` among those of an order `n ≥ k`** ([WL] `sec:dressed-loops`(a)):
the same tagged group, made at the same step. -/
def castLE (h : k ≤ n) (hk : k ≤ C.k) (hn : n ≤ C.k) : TermGroup C γ hk ↪ TermGroup C γ hn where
  toFun W := ⟨Fin.castLE h W.1, W.2⟩
  inj' := by
    rintro ⟨⟨i, hi⟩, W⟩ ⟨⟨j, hj⟩, W'⟩ hWW'
    obtain ⟨hij, hW⟩ := Sigma.mk.inj hWW'
    obtain rfl : i = j := congrArg Fin.val hij
    exact congrArg _ (eq_of_heq hW)

theorem castLE_apply (h : k ≤ n) (W : TermGroup C γ hk) :
    castLE h hk hn W = ⟨Fin.castLE h W.1, W.2⟩ :=
  rfl

@[simp]
theorem castLE_fst (h : k ≤ n) (W : TermGroup C γ hk) :
    (castLE h hk hn W).1 = Fin.castLE h W.1 :=
  rfl

@[simp]
theorem castLE_snd (h : k ≤ n) (W : TermGroup C γ hk) : (castLE h hk hn W).2 = W.2 :=
  rfl

@[simp]
theorem castLE_rfl (W : TermGroup C γ hk) : castLE le_rfl hk hk W = W :=
  rfl

@[simp]
theorem castLE_castLE (h : k ≤ m) (h' : m ≤ n) (W : TermGroup C γ hk) :
    castLE h' hm hn (castLE h hk hm W) = castLE (h.trans h') hk hn W :=
  rfl

/-- The groups of the order `n` which come from the order `k` are those made at the steps
`j ≤ k`. -/
theorem mem_range_castLE (h : k ≤ n) {V : TermGroup C γ hn} :
    V ∈ Set.range (castLE h hk hn) ↔ (V.1 : ℕ) + 1 ≤ k := by
  constructor
  · rintro ⟨W, rfl⟩
    exact W.1.isLt
  · exact fun hV ↦ ⟨⟨⟨V.1, hV⟩, V.2⟩, rfl⟩

/-- **The inclusion of the earlier groups** ([WL] `sec:dressed-loops`(a)): the groups of the order
`k` embed in those of an order `n ≥ k`, with the same tagged group, onto the groups made at the
steps `j ≤ k`. -/
theorem exists_castLE (h : k ≤ n) (hk : k ≤ C.k) (hn : n ≤ C.k) :
    ∃ f : TermGroup C γ hk ↪ TermGroup C γ hn,
      (∀ W, f W = ⟨Fin.castLE h W.1, W.2⟩) ∧ ∀ V, V ∈ Set.range f ↔ (V.1 : ℕ) + 1 ≤ k :=
  ⟨castLE h hk hn, castLE_apply h, fun _ ↦ mem_range_castLE h⟩

end Embedding

variable {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k n : ℕ}
  {hk : k ≤ C.k} {hn : n ≤ C.k}

/-- The weight `ν σ(W) + ν_e ext(W)` is taken at the step at which `W` was made. -/
@[simp]
theorem sizeWeight_castLE (h : k ≤ n) (W : TermGroup C γ hk) (ν Λ : ℝ) :
    (castLE h hk hn W).sizeWeight ν Λ = W.sizeWeight ν Λ :=
  rfl

/-- Whether a group embeds in the torus is read at the step at which it was made. -/
@[simp]
theorem embeds_castLE (h : k ≤ n) (W : TermGroup C γ hk) :
    (castLE h hk hn W).Embeds ↔ W.Embeds :=
  Iff.rfl

/-- The places of the step `j` at which a group was made do not depend on the order of the
term. -/
@[simp]
theorem isMadeAtStep_castLE (h : k ≤ n) (W : TermGroup C γ hk) {j : ℕ} (hj : j ≤ C.k)
    (p : (κ × ℕ) ⊕ (C.pi j hj).Idx) :
    (castLE h hk hn W).IsMadeAtStep j hj p ↔ W.IsMadeAtStep j hj p :=
  Iff.rfl

/-- **Comparison of the sums of a step `j ≤ k` at two orders** ([WL] `def:dressed-loop`(vii)): a
sum over groups `Q` of the order `n` made at the step `j` at a place `p` is at most the sum over
groups `P` of the order `k` there, if each group of the order `k` made at `p` which occurs in `Q`
is in `P`, with no smaller summand. -/
theorem tsum_isMadeAtStep_le_of_castLE (h : k ≤ n) {j : ℕ} (hjk : j ≤ k) (hj : j ≤ C.k)
    (p : (κ × ℕ) ⊕ (C.pi j hj).Idx) {P : TermGroup C γ hk → Prop} {Q : TermGroup C γ hn → Prop}
    {f : TermGroup C γ hk → ℝ≥0∞} {g : TermGroup C γ hn → ℝ≥0∞}
    (hPQ : ∀ W : TermGroup C γ hk, W.IsMadeAtStep j hj p → Q (castLE h hk hn W) →
      P W ∧ g (castLE h hk hn W) ≤ f W) :
    ∑' V, {V | Q V ∧ V.IsMadeAtStep j hj p}.indicator g V ≤
      ∑' W, {W | P W ∧ W.IsMadeAtStep j hj p}.indicator f W := by
  have hsupp : Function.support ({V | Q V ∧ V.IsMadeAtStep j hj p}.indicator g) ⊆
      Set.range (castLE h hk hn) := fun V hV ↦
    (mem_range_castLE h).2 ((Set.mem_of_indicator_ne_zero hV).2.1.trans_le hjk)
  rw [← (castLE h hk hn).injective.tsum_eq hsupp]
  refine tsum_le_tsum fun W ↦ Set.indicator_apply_le' (fun hW ↦ ?_) (fun _ ↦ zero_le)
  obtain ⟨hP, hle⟩ := hPQ W hW.2 hW.1
  rwa [Set.indicator_of_mem (show W ∈ {W | P W ∧ W.IsMadeAtStep j hj p} from ⟨hP, hW.2⟩)]

end TermGroup

/-! ### The production clauses of the earlier steps -/

namespace FullDressedLoopForm

variable {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {d : κ → ℕ} {k n : ℕ}
  {t : CoreTerm C G k} {u : CoreTerm C G n} {F : FullDressedLoopForm t γ (d := d)}
  {H : FullDressedLoopForm u γ (d := d)}

/-- The weight `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` of [WL] `eq:production-clause` grows with
the recorded size `S_W` and the weight `θ(W)`: the other factors are those of the group itself. -/
theorem productionMadeWeight_castLE_le (c : DressedLoopConstants Λ) (h : k ≤ n)
    {W : TermGroup C γ t.label.ord_le}
    (hS : H.madeSize (W.castLE h _ u.label.ord_le) ≤ F.madeSize W)
    (hθ : H.θ (W.castLE h _ u.label.ord_le) ≤ F.θ W) :
    H.productionMadeWeight c (W.castLE h _ u.label.ord_le) ≤ F.productionMadeWeight c W := by
  rw [productionMadeWeight_eq, productionMadeWeight_eq, TermGroup.sizeWeight_castLE,
    TermGroup.castLE_snd]
  gcongr
  exact le_rfl

/-- **The production clauses of the earlier steps at a later order** ([WL] `def:dressed-loop`(vii),
`eq:production-clause`, `eq:species-production`): let `F` be a form of the order `k` in the strong
class, on a term without large-field regions, and `H` a form of an order `n ≥ k` such that every
group of `H` made at a step `≤ k` is a group of `F`, with no larger recorded size `S_W` and weight
`θ(W)` (`hH`: assumed here, expected from the construction of the form of the next step, in which
the remaining groups are carried unchanged, `prop:regrouping`). Then at every step `j ≤ k`, and at
every traversal and every cube of that step, the weights
`e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` of `H` satisfy the bounds of the step `j`: for all
groups, for the cross species and for the wrapping species. -/
theorem IsFullyDressed.tsum_productionMadeWeight_le_of_carried [Fintype κ]
    {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ}
    {hG : G.LieInput} (hF : F.IsFullyDressed π c bs a hG) (hℓ : t.label.NoLargeFields) (h : k ≤ n)
    (hH : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
      W ∈ F.groups ∧ H.madeSize (W.castLE h _ u.label.ord_le) ≤ F.madeSize W ∧
        H.θ (W.castLE h _ u.label.ord_le) ≤ F.θ W)
    {j : ℕ} (hj : j ≤ k) (p : (κ × ℕ) ⊕ (C.pi j (hj.trans t.label.ord_le)).Idx) :
    (∑' V, {V | V ∈ H.groups ∧ V.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal (bs j).productionBound) ∧
    (∑' V, {V | H.IsCrossSpecies V ∧ V.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal (bs j).crossProductionBound) ∧
    (∑' V, {V | H.IsWrappingSpecies V ∧ V.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (H.productionMadeWeight c) V ≤ ENNReal.ofReal (bs j).wrapProductionBound) := by
  have hatt (W : TermGroup C γ t.label.ord_le) : W ∉ F.attached := by
    simp [hF.isDressed.attached_eq_empty hℓ]
  have hw {W : TermGroup C γ t.label.ord_le} (hW : W.castLE h _ u.label.ord_le ∈ H.groups) :
      H.productionMadeWeight c (W.castLE h _ u.label.ord_le) ≤ F.productionMadeWeight c W :=
    productionMadeWeight_castLE_le c h (hH W hW).2.1 (hH W hW).2.2
  refine ⟨?_, ?_, ?_⟩
  · exact (TermGroup.tsum_isMadeAtStep_le_of_castLE h hj _ p fun W _ hW ↦
      ⟨(hH W hW).1, hw hW⟩).trans (hF.tsum_madeWeight_le hℓ j hj p)
  · exact (TermGroup.tsum_isMadeAtStep_le_of_castLE h hj _ p fun W _ hW ↦
      ⟨⟨(hH W hW.1).1, hatt W, hW.2.2⟩, hw hW.1⟩).trans (hF.tsum_madeWeight_cross_le hℓ j hj p)
  · exact (TermGroup.tsum_isMadeAtStep_le_of_castLE h hj _ p fun W _ hW ↦
      ⟨⟨(hH W hW.1).1, hatt W, hW.2.2⟩, hw hW.1⟩).trans (hF.tsum_madeWeight_wrapping_le hℓ j hj p)

end FullDressedLoopForm

end CoreLean.WilsonLoop
