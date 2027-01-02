module

public import CoreLean.WilsonLoop.Lattice.ComplexTransport
public import CoreLean.WilsonLoop.Proof.GroupExtent
public import CoreLean.WilsonLoop.Proof.GroupProductionSize

/-!
# The transports along disjoint arcs of a group — [WL] `eq:group-product`, `cor:production-bound`

The transports along a family of disjoint arcs inside the intervals of a group cost one factor
`e^{c'_π r}` for each traversal of the group. Several arcs may meet the same traversal: their
lengths are added before they are compared with the number of traversals, so that this traversal
is counted once.

## Main definitions

* `InsertionGroup.IntervalMovesLE`: on the bonds of the intervals of a group, a list of moves has
  values in `𝔤^c` and the sum of their norms is at most `δ`.

## Main statements

* `CyclicArc.sum_len_le_mul_card_placeTraversals`: disjoint arcs inside a set of places have
  together at most `s` bonds for each traversal of `s` bonds which meets the set.
* `UnitaryRep.norm_tprod_transportC_le_exp_sum_len`: the projective norm of the tensor of the
  transports along a finite family of arcs is at most the exponential of the total length.
* `InsertionGroup.norm_tprod_transportC_le`: the bound `e^{a r n(W)}` for disjoint arcs inside
  the intervals of `W`, the first factor of `eq:group-product`.
* `InsertionGroup.norm_tprod_transportC_intervals_le_of_intervalMovesLE`: the case of all the
  intervals of `W` with a common bound on the moves.
* `StepGroup.prodSize_transport_le_of_intervalMovesLE`: the bound of
  `cor:production-bound` for one group, the subtracted tensor being that of the transports along
  its intervals, with a common bound on the moves there.

## Implementation notes

Arcs are sets of positions of the cyclic lists of bonds. Two visits of a loop to the same bond are
two positions, and both are counted.

The hypothesis on the moves bounds the sum of their norms at each bond of the arcs. It is a
condition on the given presentation `e^{iB¹} ⋯ e^{iBᵐ} U` of the configuration; another
presentation of the same configuration need not satisfy it. That the points of the space of the
step have such a presentation is not proved here, and neither is the bound `eq:group-sup` of the
full contraction.

## References

[WL] `lem:tensor-size`, `def:groups-of-step`, `eq:group-product`, `lem:new-insertions`,
`cor:production-bound`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The total length of disjoint arcs -/

/-- **Disjoint arcs inside a set `T` of places have together at most `s` bonds for each traversal
of `s` bonds which meets `T`** ([WL] `eq:group-product`, the count of the transports). A traversal
which meets several of the arcs is counted once. -/
theorem CyclicArc.sum_len_le_mul_card_placeTraversals {n s : ℕ} (hs : 0 < s) {κ : Type*}
    [DecidableEq κ] {γ : κ → List (Bond n)} {S : Finset (Σ i, CyclicArc (γ i).length)}
    {T : Finset (Σ i, Fin (γ i).length)}
    (hS : (S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hST : S.biUnion CyclicArc.places ⊆ T) :
    ∑ I ∈ S, I.2.len ≤ s * #(placeTraversals γ s T) := by
  calc ∑ I ∈ S, I.2.len = #(S.biUnion CyclicArc.places) := by simp [card_biUnion hS]
    _ ≤ #T := card_le_card hST
    _ ≤ _ := card_le_mul_card_placeTraversals hs T

/-- **Disjoint arcs inside the intervals of a group of the step `j` have together at most
`L^j n_j(W)` bonds** ([WL] `eq:group-product`). -/
theorem InsertionGroup.sum_len_le_mul_card_traversals {C : CubeSystem} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond C.size)} {j : ℕ} {hj : j ≤ C.k} (W : InsertionGroup (C.pi j hj) γ)
    {S : Finset (Σ i, CyclicArc (γ i).length)}
    (hS : (S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hSW : S.biUnion CyclicArc.places ⊆ W.places) :
    ∑ I ∈ S, I.2.len ≤ C.L ^ j * #(W.traversals C.M) := by
  rw [InsertionGroup.traversals_eq_placeTraversals, CubeSystem.pi_side_div_M]
  exact CyclicArc.sum_len_le_mul_card_placeTraversals (pow_pos C.L_pos _) hS hSW

/-! ### The tensor of the transports -/

/-- **The tensor of the transports along a finite family of arcs** has projective norm at most
`e^{a ρ Σ_I |I|}`, if `2 c_π ≤ a` for the representations and the norms of the moves at each bond
of the arcs have sum at most `ρ` ([WL] `lem:tensor-size`, the first factor of `eq:tensor-size`).
The arcs need not be disjoint. -/
theorem UnitaryRep.norm_tprod_transportC_le_exp_sum_len {n N : ℕ} {G : GaugeGroup N}
    {κ : Type*} {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput)
    {γ : κ → List (Bond n)} (S : Finset (Σ i, CyclicArc (γ i).length)) (U : GField G n)
    (Bs : List (Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ)) {a ρ : ℝ} (hρ : 0 ≤ ρ)
    (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hBs : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ ρ) :
    ‖⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ ≤
      Real.exp (a * ρ * (∑ I ∈ S, I.2.len : ℕ)) := by
  refine (projectiveSeminorm_tprod_le (𝕜 := ℂ) _).trans ?_
  rw [Nat.cast_sum, mul_sum, Real.exp_sum, ← prod_coe_sort S]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun I _ ↦ ?_
  refine ((π I.1.1).norm_transportC_le_of_forall_le hG U (hBs I I.2) (hb I I.2)).trans ?_
  rw [CyclicArc.length_elems]
  gcongr
  exact hπ _

namespace InsertionGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {N : ℕ} {G : GaugeGroup N} {d : κ → ℕ}

/-- **Small moves on the intervals of a group** ([WL] `def:dressed-loop`(iii),
`eq:group-product`): at every bond of the intervals, all the forms of the list `Bs` have values in
`𝔤^c`, and the sum of their operator norms is at most `δ`. -/
def IntervalMovesLE {n : ℕ} {g : CubeGrid n} {γ : κ → List (Bond n)}
    (W : InsertionGroup g γ) (G : GaugeGroup N) (Bs : List (Form1 N n)) (δ : ℝ) : Prop :=
  ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
    (∀ B ∈ Bs, B b.posCoord.1 b.posCoord.2 ∈ G.lieC) ∧
    (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ δ

/-- **The transports along disjoint arcs inside the intervals of a group cost one factor for each
traversal of the group** ([WL] `eq:group-product`, the factor `e^{c'_π 𝔯 n(𝒢)}`): if the norms of
the moves have sum at most `r L^{-(k+1)}` at each fine bond of the arcs, the tensor of the
transports has projective norm at most `e^{a r n(W)}`, where `2 c_π ≤ a`. The arcs may be proper
parts of the intervals, as between the factors of a contraction. -/
theorem norm_tprod_transportC_le (hk : k + 1 ≤ C.k) (π : ∀ i, UnitaryRep G (d i))
    (hG : G.LieInput) (W : InsertionGroup (C.pi (k + 1) hk) γ)
    (S : Finset (Σ i, CyclicArc (γ i).length)) (U : GField G C.size)
    (Bs : List (Fin 4 → Site C.size → Matrix (Fin N) (Fin N) ℂ)) (a r : ℝ) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hS : (↑S : Set (Σ i, CyclicArc (γ i).length)).PairwiseDisjoint CyclicArc.places)
    (hSW : S.biUnion CyclicArc.places ⊆ W.places)
    (hBs : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ S, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ‖⨂ₜ[ℂ] I : S, (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ ≤
      Real.exp (a * r * #(W.traversals C.M)) := by
  have hL : (0 : ℝ) < C.L ^ (k + 1) := pow_pos (by exact_mod_cast C.L_pos) _
  refine (UnitaryRep.norm_tprod_transportC_le_exp_sum_len π hG S U Bs (by positivity) hπ hBs
    hb).trans (Real.exp_le_exp.2 ?_)
  have hlen : ((∑ I ∈ S, I.2.len : ℕ) : ℝ) ≤ C.L ^ (k + 1) * #(W.traversals C.M) := by
    exact_mod_cast W.sum_len_le_mul_card_traversals hS hSW
  calc a * (r / C.L ^ (k + 1)) * (∑ I ∈ S, I.2.len : ℕ)
      ≤ a * (r / C.L ^ (k + 1)) * (C.L ^ (k + 1) * #(W.traversals C.M)) := by gcongr
    _ = a * r * #(W.traversals C.M) := by field_simp

/-- **The transport factor for all intervals of a group** ([WL] `eq:group-product`,
`cor:production-bound`). On the bonds of these intervals we assume the moves take values in
`𝔤^c` and the sum of their norms is at most `r L^{-(k+1)}` (expected from
`def:dressed-loop`(iii)). -/
theorem norm_tprod_transportC_intervals_le_of_intervalMovesLE
    (hk : k + 1 ≤ C.k) (π : ∀ i, UnitaryRep G (d i))
    (hG : G.LieInput) (W : InsertionGroup (C.pi (k + 1) hk) γ) (U : GField G C.size)
    (Bs : List (Form1 N C.size)) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hm : W.IntervalMovesLE G Bs (r / C.L ^ (k + 1))) :
    ‖⨂ₜ[ℂ] I : W.intervals,
        (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ ≤
      Real.exp (a * r * #(W.traversals C.M)) :=
  W.norm_tprod_transportC_le hk π hG _ U Bs a r ha hr hπ W.pairwiseDisjoint_places subset_rfl
    (fun I hI b hb ↦ (hm I hI b hb).1) fun I hI b hb ↦ (hm I hI b hb).2

/-- The interval transport bound of [WL] `cor:production-bound` with Lie algebra membership
and the sum of norms given separately. -/
theorem norm_tprod_transportC_intervals_le (hk : k + 1 ≤ C.k) (π : ∀ i, UnitaryRep G (d i))
    (hG : G.LieInput) (W : InsertionGroup (C.pi (k + 1) hk) γ) (U : GField G C.size)
    (Bs : List (Fin 4 → Site C.size → Matrix (Fin N) (Fin N) ℂ)) {a r : ℝ} (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hBs : ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ W.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ‖⨂ₜ[ℂ] I : W.intervals,
        (π I.1.1).transportC hG U Bs (CyclicArc.elems (γ I.1.1) I.1.2)‖ ≤
      Real.exp (a * r * #(W.traversals C.M)) :=
  W.norm_tprod_transportC_intervals_le_of_intervalMovesLE hk π hG U Bs ha hr hπ
    fun I hI b h ↦ ⟨hBs I hI b h, hb I hI b h⟩

end InsertionGroup

/-! ### The production bound with the transports of the group -/

/-- **The production bound of one group with the transports along its intervals** ([WL]
`cor:production-bound`, `S_𝒢 ≤ 3 e^{ν σ(𝒢)} P(𝒢)`): `StepGroup.prodSize_le_of_groupProduct` at the
rate `τ = a r`, where the subtracted tensor at a point `x` is that of the transports of the
configuration `e^{iB¹(x)} ⋯ e^{iBᵐ(x)} U(x)`.

Two bounds are assumed here at every point of `D`: the one of the insertion `Y` before the
subtraction (`hY`, expected from `eq:group-sup`), and the one of the moves on the bonds of the
intervals, with values in `𝔤^c` there (`hm`, expected from `def:dressed-loop`(iii)). Nothing is
asked of the moves on other bonds. The subtracted number `z` is zero or is bounded by the norm of
`Y` at a point of `D`, as is the flat value of a split insertion. -/
theorem StepGroup.prodSize_transport_le_of_intervalMovesLE {C : CubeSystem} {κ : Type*}
    [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ}
    {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (g : StepGroup hk F P)
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput) {X : Type*} {D : Set X}
    {Y : X → ⨂[ℂ] I : g.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (U : X → GField G C.size) (Bs : X → List (Form1 N C.size))
    {z : ℂ} {a r ν f : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hπ : ∀ i, 2 * (π i).repConst ≤ a) (hν : 0 ≤ ν) (har : a * r ≤ ν / C.M) (hf : 0 ≤ f)
    (hfp : ENNReal.ofReal f = g.groupProduct (a * r) p)
    (hY : ∀ x ∈ D, ‖Y x‖ₑ ≤ g.groupProduct (a * r) p)
    (hm : ∀ x ∈ D, g.toInsertionGroup.IntervalMovesLE G (Bs x) (r / C.L ^ (k + 1)))
    (hz : z = 0 ∨ ∃ x ∈ D, ‖z‖ ≤ ‖Y x‖) :
    (⨆ x ∈ D, ‖Y x - z • ⨂ₜ[ℂ] I : g.toInsertionGroup.intervals,
        (π I.1.1).transportC hG (U x) (Bs x) (CyclicArc.elems (γ I.1.1) I.1.2)‖ₑ) + ‖z‖ₑ ≤
      ENNReal.ofReal (3 * Real.exp (ν * g.toInsertionGroup.size C.M) * f) :=
  g.prodSize_le_of_groupProduct hν har hf hfp hY
    (fun x hx ↦ g.toInsertionGroup.norm_tprod_transportC_intervals_le_of_intervalMovesLE
      hk π hG (U x) (Bs x) ha hr hπ (hm x hx)) hz

/-- The production bound of [WL] `cor:production-bound` with Lie algebra membership and the sum of
norms given separately: `StepGroup.prodSize_transport_le_of_intervalMovesLE` for moves given by
these two conditions. -/
theorem StepGroup.prodSize_transport_le {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ]
    {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N}
    {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} (g : StepGroup hk F P)
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput) {X : Type*} {D : Set X}
    {Y : X → ⨂[ℂ] I : g.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (U : X → GField G C.size)
    (Bs : X → List (Fin 4 → Site C.size → Matrix (Fin N) (Fin N) ℂ))
    {z : ℂ} {a r ν f : ℝ} {p : ℝ≥0∞} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hπ : ∀ i, 2 * (π i).repConst ≤ a) (hν : 0 ≤ ν) (har : a * r ≤ ν / C.M) (hf : 0 ≤ f)
    (hfp : ENNReal.ofReal f = g.groupProduct (a * r) p)
    (hY : ∀ x ∈ D, ‖Y x‖ₑ ≤ g.groupProduct (a * r) p)
    (hBs : ∀ x ∈ D, ∀ I ∈ g.toInsertionGroup.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      ∀ B ∈ Bs x, B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ x ∈ D, ∀ I ∈ g.toInsertionGroup.intervals, ∀ b ∈ CyclicArc.elems (γ I.1) I.2,
      ((Bs x).map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1))
    (hz : z = 0 ∨ ∃ x ∈ D, ‖z‖ ≤ ‖Y x‖) :
    (⨆ x ∈ D, ‖Y x - z • ⨂ₜ[ℂ] I : g.toInsertionGroup.intervals,
        (π I.1.1).transportC hG (U x) (Bs x) (CyclicArc.elems (γ I.1.1) I.1.2)‖ₑ) + ‖z‖ₑ ≤
      ENNReal.ofReal (3 * Real.exp (ν * g.toInsertionGroup.size C.M) * f) :=
  g.prodSize_transport_le_of_intervalMovesLE π hG U Bs ha hr hπ hν har hf hfp hY
    (fun x hx I hI b h ↦ ⟨hBs x hx I hI b h, hb x hx I hI b h⟩) hz

end CoreLean.WilsonLoop
