module

public import CoreLean.WilsonLoop.Core.LoopArcs
public import CoreLean.WilsonLoop.Core.LoopWord
public import CoreLean.WilsonLoop.GaugeGroup.Representation
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm
public import CoreLean.WilsonLoop.Lattice.GField

@[expose] public section

/-!
# The words of the loops at the data of [WL]: normalised traces and unitary transports

The words of `Core/LoopWord.lean` at the data of [WL] Section `sec:dressed-loops`(c): on the loop
`c`, carrying the irreducible unitary representation `π_c`, the operators are matrices on the
space of `π_c` with the operator norm, the functional is the normalised trace `tr = (dim π_c)⁻¹ Tr`
(`CoreLean.ntrL`), and the transports along the arcs between the insertions are the matrices
`π_c(g)` of group elements, in [WL] the parallel transports `π_c(U(J))` of the gauge field along
the arcs `J` (`CoreLean.WilsonLoop.GField.hol`).  The normalised traces have norm at most one and
the transports norm one (`CoreLean.norm_ntrL_le_one`, `CoreLean.WilsonLoop.Irrep.norm_toHom`),
so [WL] `lem:word-norm` holds at this data (`CoreLean.WilsonLoop.norm_familyLoopsWord_irrep_le`,
`CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_le`).

For splittings of the loops of an ensemble at their intervals (`CoreLean.WilsonLoop.ArcSplitting`,
`Core/LoopArcs.lean`) the transports are those along the arcs outside the intervals
(`CoreLean.WilsonLoop.Ensemble.arcTransport`), and `lem:word-norm` holds for them
(`CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_arc_le`).  Putting at each interval the
transport along it gives back the observable `W_𝒞 = Π_i χ_i(U(C_i))` of the ensemble
(`CoreLean.WilsonLoop.Ensemble.loopsWord_arcTransport_intervalTransport`); in particular, without
intervals, the word of the empty family is the observable ([WL] `sec:dressed-loops`(c),
`w(∅) = Π_i f^{(i)}`; `CoreLean.WilsonLoop.Ensemble.familyLoopsWord_empty_arcTransport`).

## Main definitions

* `CoreLean.WilsonLoop.Ensemble.arcTransport`, `CoreLean.WilsonLoop.Ensemble.intervalTransport`:
  the matrices `π_c(U(J))` of the transports along the arcs outside the intervals and along the
  intervals.

## Main statements

* `CoreLean.WilsonLoop.norm_familyLoopsWord_irrep_le`: [WL] `lem:word-norm` for normalised traces
  and transports `π_c(g_{c,j})`.
* `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_le`: the same for the loops of an
  ensemble and the transports `π_c(V(γ_{c,j}))` of a gauge field along paths `γ_{c,j}`;
  `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_apply_le_of_le`: with bounds `C_W` on the
  insertions.
* `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_arc_le`: the same for the transports along
  the arcs of the loops outside the intervals.
* `CoreLean.WilsonLoop.UnitaryRep.coe_apply_hol`, `Irrep.coe_toHom_hol`:
  `π(U(γ)) = π(U(b₁)) ⋯ π(U(b_k))`.
* `CoreLean.WilsonLoop.ArcSplitting.arcTransport_val`: the transport of a gauge field along an arc
  is its parallel transport `U(J)`; `CoreLean.WilsonLoop.ArcSplitting.hol_rotate`: the transport
  along the loop read from `start` is `U(γ) = U(J_0) U(I_1) U(J_1) ⋯ U(I_k) U(J_k)`.
* `CoreLean.WilsonLoop.ArcSplitting.arcTransport_toHom_val`: the transport of a gauge field along
  an arc of a splitting, in a representation, is the representation of its parallel transport,
  `π(U(b₁)) ⋯ π(U(b_l)) = π(U(J))`; hence
  `CoreLean.WilsonLoop.Ensemble.arcTransport_eq_arcSplitting_arcTransport`: the transports along
  the arcs of the loops of an ensemble are those of the splittings.
* `CoreLean.WilsonLoop.ArcSplitting.loopWord_hol`: the word of a loop at the transports of its
  intervals is the character `χ(U(C))`.
* `CoreLean.WilsonLoop.Ensemble.loopsWord_arcTransport_intervalTransport`: the word of the loops
  at the transports of the intervals is the observable of the ensemble.
* `CoreLean.WilsonLoop.Ensemble.familyLoopsWord_empty_arcTransport`,
  `CoreLean.WilsonLoop.Ensemble.familyLoopsWord_empty_eq_observable`: the word of the empty family
  is the observable of the ensemble.

## Implementation notes

* In `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_hol_le` the arcs are any paths
  `γ_{c,j} : List (Bond m)`; the arcs of the loops between their intervals are the case
  `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_arc_le`.
* The loops of an ensemble are indexed by `Fin E.loops.length`, and read on the lattice of the
  field as `CoreLean.WilsonLoop.refinePath r C.bonds`, whose transport is `C.hol r`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:loop-ensemble`(iii), `eq:ensemble-observable`,
  Section `sec:dressed-loops`(c), `eq:projective-norm`, `lem:word-norm` and `def:dressed-loop`.
-/

open Finset PiTensorProduct

open scoped TensorProduct Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {α : Type*}

section Irrep

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {k : κ → ℕ}

/-- **[WL] `lem:word-norm` at normalised traces and unitary transports**: for the loops `c` with
irreducible unitary representations `π_c`, the normalised traces on their spaces and the
transports `π_c(g_{c,j})`, the word of a family is bounded by the product of the projective norms
(`eq:projective-norm`, with the operator norms of the factors) of its insertions,
`|w(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`. -/
theorem norm_familyLoopsWord_irrep_le (π : κ → Irrep G) (g : ∀ c, Fin (k c + 1) → G.carrier)
    {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    (Y : ∀ a : 𝔐, ⨂[ℂ] p : b a, Matrix (Fin (π p.1.1).dim) (Fin (π p.1.1).dim) ℂ) :
    ‖familyLoopsWord (fun _ ↦ ntrL)
        (fun c j ↦ ((π c).toHom (g c j) : Matrix (Fin (π c).dim) (Fin (π c).dim) ℂ)) b 𝔐 Y‖ ≤
      ∏ a, ‖Y a‖ :=
  norm_familyLoopsWord_apply_le_of_norm_le_one (fun _ ↦ norm_ntrL_le_one)
    (fun c _ ↦ ((π c).norm_toHom _).le) Y

/-- **The transport along a path in a representation** is the ordered product of the transports
along its bonds: `π(U(γ)) = π(U(b₁)) ⋯ π(U(b_k))`, for any continuous unitary representation. -/
theorem UnitaryRep.coe_apply_hol {m d : ℕ} (π : UnitaryRep G d) (V : GField G m)
    (γ : List (Bond m)) :
    (π (V.hol γ) : Matrix (Fin d) (Fin d) ℂ) =
      (γ.map fun b ↦ (π (V.val b) : Matrix (Fin d) (Fin d) ℂ)).prod := by
  rw [GField.hol_eq_prod, map_list_prod, SubmonoidClass.coe_list_prod, List.map_map,
    List.map_map]
  rfl

/-- **The transport along a path in a representation** is the ordered product of the transports
along its bonds: `π(U(γ)) = π(U(b₁)) ⋯ π(U(b_k))` (`UnitaryRep.coe_apply_hol`). -/
theorem Irrep.coe_toHom_hol {m : ℕ} (π : Irrep G) (V : GField G m) (γ : List (Bond m)) :
    (π.toHom (V.hol γ) : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (γ.map fun b ↦ (π.toHom (V.val b) : Matrix (Fin π.dim) (Fin π.dim) ℂ)).prod :=
  π.toUnitaryRep.coe_apply_hol V γ

/-- **The transport of a gauge field along an arc is its parallel transport** `U(J)`. -/
@[simp]
theorem ArcSplitting.arcTransport_val {m : ℕ} {γ : List (Bond m)} {k : ℕ} (S : ArcSplitting γ k)
    (V : GField G m) (j : Fin (k + 1)) : S.arcTransport V.val j = V.hol (S.arc j) :=
  (V.hol_eq_prod _).symm

/-- **The transport along a loop is the ordered product of the transports along its pieces**:
for the path read from `start`, `U(γ) = U(J_0) U(I_1) U(J_1) ⋯ U(I_k) U(J_k)` ([WL] Section
`sec:dressed-loops`(c), the ordered product along the loop; `ArcSplitting.prod_map_rotate` at the
transports `U(b)` of the bonds). -/
theorem ArcSplitting.hol_rotate {m : ℕ} {γ : List (Bond m)} {k : ℕ} (S : ArcSplitting γ k)
    (V : GField G m) :
    V.hol (γ.rotate S.start) =
      V.hol (S.arc 0) * (List.ofFn fun j ↦ V.hol (S.interval j) * V.hol (S.arc j.succ)).prod := by
  simp only [V.hol_eq_prod, S.prod_map_rotate, ArcSplitting.arcTransport]

/-- **The transport along an arc in a representation** is the representation of the parallel
transport: `π(U(b₁)) ⋯ π(U(b_l)) = π(U(J))` for the arc `J = b₁ ⋯ b_l`. -/
@[simp]
theorem ArcSplitting.arcTransport_toHom_val {m : ℕ} {γ : List (Bond m)} {k : ℕ}
    (S : ArcSplitting γ k) (π : Irrep G) (V : GField G m) (j : Fin (k + 1)) :
    S.arcTransport (fun b ↦ (π.toHom (V.val b) : Matrix (Fin π.dim) (Fin π.dim) ℂ)) j =
      π.toHom (V.hol (S.arc j)) :=
  (π.coe_toHom_hol V _).symm

/-- **The word of a loop at the transports of its intervals is the character**: for a splitting
of a path `γ` into arcs `J_j` and intervals `I_j`, the word with the transports `π(U(J_j))` along
the arcs and the operators `π(U(I_j))` at the intervals is `χ(U(γ))`, whatever the bond at which
the reading begins. -/
theorem ArcSplitting.loopWord_hol {m : ℕ} {γ : List (Bond m)} {k : ℕ} (S : ArcSplitting γ k)
    (π : Irrep G) (V : GField G m) :
    loopWord ntrL (fun j ↦ (π.toHom (V.hol (S.arc j)) : Matrix (Fin π.dim) (Fin π.dim) ℂ))
        (fun j ↦ (π.toHom (V.hol (S.interval j)) : Matrix (Fin π.dim) (Fin π.dim) ℂ)) =
      π.character (V.hol γ) := by
  rw [loopWord_apply, ← π.character_hol_rotate V γ S.start, S.hol_rotate, Irrep.character,
    ntrL_apply, map_mul, map_list_prod, List.map_ofFn]
  simp [Function.comp_def]

end Irrep

namespace Ensemble

variable {n m : ℕ} (E : Ensemble n G)

/-- **[WL] `lem:word-norm` for the loops of an ensemble**: with `k c` insertions on the loop `c`
and the transports `π_c(V(γ_{c,j}))` of a gauge field `V` along any paths `γ_{c,j}` (in [WL] the
arcs of `C_c` between the insertions, `CoreLean.WilsonLoop.Ensemble.norm_familyLoopsWord_arc_le`),
the word of a family is bounded by the product of the projective norms of its insertions. -/
theorem norm_familyLoopsWord_hol_le (V : GField G m) {k : Fin E.loops.length → ℕ}
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    (Y : ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    ‖familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom (V.hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 Y‖ ≤ ∏ a, ‖Y a‖ :=
  norm_familyLoopsWord_irrep_le (κ := Fin E.loops.length) (k := k) (fun c ↦ E.loops[c].2)
    (fun c j ↦ V.hol (γ c j)) (b := b) (𝔐 := 𝔐) Y

/-- **[WL] `lem:word-norm` for the loops of an ensemble, at bounded insertions**: with the
transports of a gauge field along any paths, `|w(𝔅)| ≤ Π_{W ∈ 𝔅} C_W` if `‖Y_W‖ ≤ C_W`. -/
theorem norm_familyLoopsWord_hol_apply_le_of_le (V : GField G m) {k : Fin E.loops.length → ℕ}
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    {Y : ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ} {C : 𝔐 → ℝ}
    (hY : ∀ a, ‖Y a‖ ≤ C a) :
    ‖familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom (V.hol (γ c j)) :
        Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 Y‖ ≤ ∏ a, C a :=
  (E.norm_familyLoopsWord_hol_le V γ Y).trans <|
    prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hY a

/-! ### The arcs of the loops between the intervals -/

section Arcs

variable {r : ℕ} {k : Fin E.loops.length → ℕ}
  (S : ∀ c, ArcSplitting (refinePath r (E.loops[c]'c.2).1.bonds) (k c)) (V : GField G (r * n))

/-- **The transports along the arcs outside the intervals** ([WL] Section `sec:dressed-loops`(c)):
for a splitting `S c` of each loop `C_c`, read on the lattice of the field, at `k c` intervals,
the matrices `π_c(U(J))` of the representation of the loop at the transports of `V` along its
arcs `J = (S c).arc j` outside the intervals.  They are the transports of the splittings
(`ArcSplitting.arcTransport`) at the matrices `π_c(U(b))` of the bonds
(`Ensemble.arcTransport_eq_arcSplitting_arcTransport`). -/
noncomputable def arcTransport (c : Fin E.loops.length) (j : Fin (k c + 1)) :
    Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ :=
  E.loops[c].2.toHom (V.hol ((S c).arc j))

/-- **The transports along the arcs are those of the splittings** (`ArcSplitting.arcTransport`):
the ordered products of the matrices `π_c(U(b))` of the transports along the bonds of the arcs. -/
theorem arcTransport_eq_arcSplitting_arcTransport :
    E.arcTransport S V = fun c ↦ (S c).arcTransport fun b ↦ (E.loops[c].2.toHom (V.val b) :
      Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ) :=
  funext fun c ↦ funext fun j ↦ ((S c).arcTransport_toHom_val _ V j).symm

/-- The transports along the intervals: the matrices `π_c(U(I))` of the representation of the loop
at the transports of `V` along its intervals `I = (S c).interval j`, the insertions of a field
without corrections.  It is indexed by the places `p = ⟨c, j⟩` of all the loops, as the operators
of `CoreLean.WilsonLoop.loopsWord` are, while `CoreLean.WilsonLoop.Ensemble.arcTransport` takes
`c` and `j` apart, as its transports are. -/
noncomputable def intervalTransport (p : Σ c : Fin E.loops.length, Fin (k c)) :
    Matrix (Fin E.loops[p.1].2.dim) (Fin E.loops[p.1].2.dim) ℂ :=
  E.loops[p.1].2.toHom (V.hol ((S p.1).interval p.2))

/-- **[WL] `lem:word-norm` for the arcs of the loops**: with the transports along the arcs
outside the intervals, the word of a family is bounded by the product of the projective norms of
its insertions, `|w(𝔅)| ≤ Π_{W ∈ 𝔅} ‖Y_W‖`. -/
theorem norm_familyLoopsWord_arc_le {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
    (Y : ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    ‖familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 Y‖ ≤ ∏ a, ‖Y a‖ :=
  E.norm_familyLoopsWord_hol_le V (fun c j ↦ (S c).arc j) Y

/-- **The word at the transports of the intervals is the observable**: putting at each interval
the transport along it gives back `W_𝒞(U) = Π_i χ_i(U(C_i))` ([WL] `eq:ensemble-observable`),
whatever the splittings of the loops. -/
theorem loopsWord_arcTransport_intervalTransport :
    loopsWord (fun _ ↦ ntrL) (E.arcTransport S V) (E.intervalTransport S V) =
      E.observable r V := by
  rw [loopsWord_apply, observable, ← Fin.prod_univ_fun_getElem]
  exact Finset.prod_congr rfl fun c _ ↦ (S c).loopWord_hol E.loops[c].2 V

/-- **The word of the empty family is the observable** ([WL] `sec:dressed-loops`(c),
`w(∅) = Π_i f^{(i)}` with the leading words `f^{(i)} = χ_i(U(C_i))`): for splittings of the loops
without intervals, the word of the empty family is `W_𝒞(U) = Π_i χ_i(U(C_i))`. -/
theorem familyLoopsWord_empty_arcTransport
    (S₀ : ∀ c : Fin E.loops.length, ArcSplitting (refinePath r E.loops[c].1.bonds) 0)
    (b : α → Finset (Σ _ : Fin E.loops.length, Fin 0))
    (Y : ∀ a : (∅ : Finset α), ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    familyLoopsWord (n := fun _ ↦ 0) (fun _ ↦ ntrL) (E.arcTransport S₀ V) b ∅ Y =
      E.observable r V := by
  rw [familyLoopsWord_empty, ← E.loopsWord_arcTransport_intervalTransport S₀ V, loopsWord_apply]
  simp

end Arcs

/-- **The word of the empty family is the observable** ([WL] `sec:dressed-loops`(c),
`w(∅) = Π_i f^{(i)}` with the leading words `f^{(i)} = χ_i(U(C_i))`, and
`eq:ensemble-observable`): without insertions, with the transport around each whole loop, the
word is `W_𝒞(U) = Π_i χ_i(U(C_i))`. -/
theorem familyLoopsWord_empty_eq_observable (r : ℕ) (V : GField G (r * n))
    (b : α → Finset (Σ _ : Fin E.loops.length, Fin 0))
    (Y : ∀ a : (∅ : Finset α), ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ) :
    familyLoopsWord (n := fun _ ↦ 0) (fun _ ↦ ntrL) (fun c _ ↦ (E.loops[c].2.toHom
        (E.loops[c].1.hol r V) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ))
      b ∅ Y = E.observable r V :=
  E.familyLoopsWord_empty_arcTransport V (fun _ ↦ ArcSplitting.whole _) b Y

end Ensemble

end CoreLean.WilsonLoop
