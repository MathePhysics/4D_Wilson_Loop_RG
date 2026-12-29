module

public import CoreLean.WilsonLoop.Core.InsertionGroups
public import CoreLean.WilsonLoop.Core.PathFlatten
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.UnitsConj

/-!
# The endpoints of the arcs of a loop and the conjugation of the insertions

[WL] `def:dressed-loop`(iii) states the covariance of the insertions under gauge transformations
(`eq:covariance-law`): for a group `W` with one interval from `x_W` to `x'_W` and a `G`-valued `v`,
`Y_W(𝐔^v, R(v)𝐉) = π(v(x_W)) Y_W(𝐔, 𝐉) π(v(x'_W))⁻¹`, and for several intervals "each factor of
the tensor is transformed in this way".  This file provides the two objects which this law is
written with.

* **The endpoints of an arc.** An arc `a` of a cyclic path `γ` (`CyclicArc`, its bonds
  `CyclicArc.elems γ a`) begins at the initial site of its first bond (`CyclicArc.startSite`) and
  ends at the initial site of the bond after its last bond (`CyclicArc.endSite`).  On a closed
  path the arc is a path from its start site to its end site (`CyclicArc.isPathFromTo_elems`), and
  the end site of a nonempty arc is the final site of its last bond (`CyclicArc.endSite_eq_plus`);
  an arc around the whole path ends where it begins (`CyclicArc.endSite_eq_startSite`).
* **The conjugation of an insertion.** For units `w_c(x)` of the algebras of the loops at the
  sites (in [WL], `π_c(v(x))`), `insertionConj 𝕜 γ w S` is the continuous linear map of
  `⨂_{I ∈ S} 𝒜_I` which conjugates the factor at each interval `I` by the units at its endpoints,
  `A ↦ w(x_I) A w(x'_I)⁻¹`: the factorwise conjugation `PiTensorProduct.unitsConjL` by the units
  at the endpoints, the form taken by `CoreLean.WilsonLoop.familyLoopsWord_units_conj`, so that
  its API (`unitsConjL_tprod`, the norm bounds) applies directly.  The conjugations are an action
  (`insertionConj_one`, `insertionConj_mul`), and units of norm at most one with inverses of norm
  at most one (unitary operators) preserve the projective norm (`norm_insertionConj_apply`).

## Main definitions

* `CoreLean.WilsonLoop.CyclicArc.startSite`, `CoreLean.WilsonLoop.CyclicArc.endSite`: the
  endpoints of an arc of a path.
* `CoreLean.WilsonLoop.insertionConj`: the conjugation of an insertion by units at the endpoints
  of its intervals, an abbreviation of `PiTensorProduct.unitsConjL`.

## Main statements

* `CoreLean.WilsonLoop.CyclicArc.isPathFromTo_elems`: an arc of a closed path is a path between its
  endpoints.
* `CoreLean.WilsonLoop.CyclicArc.site_getElem_zero_elems`,
  `CoreLean.WilsonLoop.CyclicArc.endSite_eq_startSite`: the start site is the site of the first
  bond, and a whole loop ends where it begins.
* `CoreLean.WilsonLoop.insertionConj_one`, `CoreLean.WilsonLoop.insertionConj_mul`,
  `CoreLean.WilsonLoop.insertionConj_inv_apply`: an action.
* `CoreLean.WilsonLoop.norm_insertionConj_apply`: unitary conjugations preserve the projective
  norm ([WL] `eq:projective-norm`).

## Implementation notes

* The units are any units `w c x` of any normed algebras `𝒜 c`, one family per loop, and the sets
  `S` of intervals any finite sets of arcs; [WL]'s case is `𝒜 c = End(V_{π_c})`, `w c x = π_c(v(x))`
  for a `G`-valued gauge transformation `v`, and `S = 𝓘(W)`.
* The end site is the initial site of the bond after the arc, which needs no hypothesis on the
  path and makes the end site of an arc the start site of the arc which follows it; on a closed
  path it is the final site of the last bond of the arc.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(a)–(c),
  `def:dressed-loop`(iii), `eq:covariance-law`, `eq:projective-norm`.
-/

@[expose] public section

open PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {n : ℕ}

namespace CyclicArc

variable (γ : List (Bond n)) (a : CyclicArc γ.length)

/-- **The start site of an arc** of a cyclic path: the initial site of its first bond.  For the
interval of a group `W` this is the point `x_W` of [WL] `def:dressed-loop`(iii),
`eq:covariance-law`, at which the insertion is multiplied by `π(v(x_W))`. -/
def startSite : Site n := (γ.get a.start).site

/-- **The end site of an arc** of a cyclic path: the initial site of the bond which follows its
last bond; on a closed path, the final site of its last bond (`CyclicArc.endSite_eq_plus`).  For
the interval of a group `W` this is the point `x'_W` of [WL] `def:dressed-loop`(iii),
`eq:covariance-law`, at which the insertion is multiplied by `π(v(x'_W))⁻¹`. -/
def endSite : Site n := (γ.get (a.pos a.len)).site

variable {γ a}

/-- On a closed path, each bond of an arc ends where the next one begins, cyclically. -/
theorem plus_get_pos {x : Site n} (h : IsPathFromTo x γ x) (j : ℕ) :
    (γ.get (a.pos j)).plus = (γ.get (a.pos (j + 1))).site := by
  have := h.plus_getElem (a.pos j).isLt
  simp only [List.get_eq_getElem, pos] at this ⊢
  rw [this]
  congr 2
  rw [Nat.mod_add_mod, add_assoc]

/-- **An arc of a closed path is a path from its start site to its end site.** -/
theorem isPathFromTo_elems {x : Site n} (h : IsPathFromTo x γ x) :
    IsPathFromTo (a.startSite γ) (elems γ a) (a.endSite γ) := by
  have := isPathFromTo_map_range (fun j ↦ γ.get (a.pos j)) (plus_get_pos h) a.len
  rw [pos_zero] at this
  rwa [elems_eq_map_get, toList, List.map_map]

/-- **On a closed path the end site of a nonempty arc is the final site of its last bond.** -/
theorem endSite_eq_plus {x : Site n} (h : IsPathFromTo x γ x) (ha : 0 < a.len) :
    a.endSite γ = (γ.get (a.pos (a.len - 1))).plus := by
  rw [plus_get_pos h, Nat.sub_add_cancel ha, endSite]

/-- The start site of a nonempty arc is the initial site of its first bond. -/
theorem site_getElem_zero_elems (ha : 0 < a.len) :
    ((elems γ a)[0]'(by simpa using ha)).site = a.startSite γ := by
  simp [elems_eq_map_get, toList, startSite]

/-- **An arc around the whole path ends where it begins.** -/
theorem endSite_eq_startSite (ha : a.len = γ.length) : a.endSite γ = a.startSite γ := by
  simp [endSite, startSite, pos, ha, Nat.mod_eq_of_lt a.start.isLt]

end CyclicArc

/-! ### The conjugation of an insertion -/

section InsertionConj

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} (γ : κ → List (Bond n))
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  (w : ∀ c, Site n → (𝒜 c)ˣ) (S : Finset (Σ c, CyclicArc (γ c).length))

variable (𝕜) in
/-- **The conjugation of an insertion** ([WL] `eq:covariance-law`): for units `w_c(x)` at the
sites (in [WL] `π_c(v(x))`, `v` a gauge transformation), the continuous linear map of
`⨂_{I ∈ S} 𝒜_I` which conjugates the factor at each interval `I` from `x_I` to `x'_I`,
`A ↦ w(x_I) A w(x'_I)⁻¹`: "each factor of the tensor is transformed in this way".  It is the
factorwise conjugation `PiTensorProduct.unitsConjL` by the units at the endpoints. -/
noncomputable abbrev insertionConj : (⨂[𝕜] I : S, 𝒜 I.1.1) →L[𝕜] ⨂[𝕜] I : S, 𝒜 I.1.1 :=
  unitsConjL 𝕜 (fun I : S ↦ w I.1.1 (I.1.2.startSite (γ I.1.1)))
    (fun I : S ↦ w I.1.1 (I.1.2.endSite (γ I.1.1)))

/-- The conjugation by the units `1` is the identity. -/
@[simp]
theorem insertionConj_one : insertionConj 𝕜 γ (1 : ∀ c, Site n → (𝒜 c)ˣ) S = 1 :=
  unitsConjL_one

/-- **The conjugations are an action**: conjugating by `w * w'` is conjugating by `w'`, then by
`w`. -/
theorem insertionConj_mul (w' : ∀ c, Site n → (𝒜 c)ˣ) :
    insertionConj 𝕜 γ (w * w') S = insertionConj 𝕜 γ w S * insertionConj 𝕜 γ w' S :=
  unitsConjL_mul _ _ _ _

/-- The conjugation by the inverse units undoes the conjugation. -/
@[simp]
theorem insertionConj_inv_apply (Y : ⨂[𝕜] I : S, 𝒜 I.1.1) :
    insertionConj 𝕜 γ w⁻¹ S (insertionConj 𝕜 γ w S Y) = Y :=
  unitsConjL_inv_apply _ _ Y

/-- The conjugation by the units undoes the conjugation by their inverses. -/
@[simp]
theorem insertionConj_apply_inv (Y : ⨂[𝕜] I : S, 𝒜 I.1.1) :
    insertionConj 𝕜 γ w S (insertionConj 𝕜 γ w⁻¹ S Y) = Y :=
  unitsConjL_apply_inv _ _ Y

variable {γ w S} in
/-- **The conjugation of an insertion by unitary units preserves its projective norm** ([WL]
`eq:projective-norm`): if the units and their inverses have norm at most one (in [WL], the
unitary operators `π_c(v(x))`), the conjugate has the norm of `Y`. -/
theorem norm_insertionConj_apply (hw : ∀ c x, ‖(w c x : 𝒜 c)‖ ≤ 1)
    (hw' : ∀ c x, ‖(↑(w c x)⁻¹ : 𝒜 c)‖ ≤ 1) (Y : ⨂[𝕜] I : S, 𝒜 I.1.1) :
    ‖insertionConj 𝕜 γ w S Y‖ = ‖Y‖ :=
  norm_unitsConjL_apply (fun _ ↦ hw _ _) (fun _ ↦ hw' _ _) (fun _ ↦ hw _ _) (fun _ ↦ hw' _ _) Y

end InsertionConj

end CoreLean.WilsonLoop
