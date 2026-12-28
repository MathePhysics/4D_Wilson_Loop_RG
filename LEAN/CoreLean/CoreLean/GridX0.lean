module

public import CoreLean.GridBox
public import CoreLean.GridLocalLayer
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The walks with `X⁺(ω) ⊂ X` and the bonds of `S`

`lem:walk-locality` compares the terms whose walks satisfy `X⁺(ω) ⊂ X`, `X⁺(ω)` the points within the `ℓ^∞`-distance
`a_n` of `X(ω)`, and assumes that `τ` maps the bonds of `S` with both ends in `X` onto those of `S'` with both ends in
`τ(X)`. These are the walks with `X(ω) ⊂ X₀`, `X₀` the points of `X` whose `ℓ^∞`-ball of the radius `a_n` lies in `X`
(`inner`, `xplus_sub_iff`), and a bond of the layers whose first end lies in `X₀` has both ends in `X`
(`end_mem`), so that on `X₀` the hypothesis on `S` is the one which the transports use (`lbS_iff`). The grid map
restricted to `X₀` (`restrict`) is a grid map with the same values, and `τ(X₀)` is the set `X₀'` of `τ(X)`
(`image_inner`), so that the walks of the second setting with `X⁺(ω') ⊂ τ(X)` are those with `X(ω') ⊂ τ(X₀)`.
* `GridMap.restrict`, `WGrid.restrict`, `WGrid.inner`, `innerOf`, `xplusF`, `xplus_sub_iff`, `WGrid.inner_sub`,
  `WGrid.image_inner`, `bondEnd`, `WGrid.end_mem`, `WGrid.lbS_iff`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SequenceIndex
  BlockFormDirichlet.LayerBump SequenceAverages

/-- **The restriction of a grid map** to a subset. -/
def GridMap.restrict {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {X₀ : Set (Site (SequenceAverages.N0 S))} (h : X₀ ⊆ X) : GridMap S S' n X₀ where
  map := τ.map
  σ := τ.σ
  isId := τ.isId
  id_spec := fun hi => ⟨(τ.id_spec hi).1, fun x hx => (τ.id_spec hi).2 x (h hx)⟩
  lift := τ.lift
  v := τ.v
  corner := τ.corner
  side := τ.side
  lift_spec := fun hi x hx => τ.lift_spec hi x (h hx)
  lift_box := fun hi x hx => τ.lift_box hi x (h hx)
  side_lt := τ.side_lt
  v_dvd := τ.v_dvd
  map_spec := fun hi x hx => τ.map_spec hi x (h hx)

/-- The points whose `ℓ^∞`-ball of the radius `r` (in the unit `a₀`) lies in `Y`. -/
def innerOf {m : ℕ} (r : ℕ) (Y : Set (Site m)) : Set (Site m) :=
  {y | ∀ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (r : ℤ)) → ofs y w ∈ Y}

/-- **`X⁺(ω)`**: the points within the `ℓ^∞`-distance `r` of `X(ω)` (`r = a_n/a₀`). -/
def xplusF {m : ℕ} (r : ℕ) (Z : Set (Site m)) : Set (Site m) :=
  {x | ∃ y ∈ Z, ∃ w : Fin 4 → ℤ, (∀ i, |w i| ≤ (r : ℤ)) ∧ x = ofs y w}

/-- **`X⁺(ω) ⊂ Y` if and only if `X(ω)` lies in the points whose ball lies in `Y`.** -/
lemma xplus_sub_iff {m : ℕ} (r : ℕ) (Z Y : Set (Site m)) : xplusF r Z ⊆ Y ↔ Z ⊆ innerOf r Y := by
  constructor
  · intro h y hy w hw
    exact h ⟨y, hy, w, hw, rfl⟩
  · rintro h x ⟨y, hy, w, hw, rfl⟩
    exact h hy w hw

lemma innerOf_sub {m : ℕ} [NeZero m] (r : ℕ) (Y : Set (Site m)) : innerOf r Y ⊆ Y := fun y hy => by
  have := hy 0 (fun i => by simp)
  rwa [ofs_zero] at this

namespace WGrid

variable (G : WGrid)

/-- **`X₀`**: the points of `X` whose `ℓ^∞`-ball of the radius `a_n` lies in `X`. -/
def inner : Set (Site (SequenceAverages.N0 G.T)) := innerOf (G.S.L ^ G.n) G.X

lemma inner_sub : G.inner ⊆ G.X := innerOf_sub _ _

/-- **The bundled setting with the grid map restricted to a subset of `X`.** -/
def restrict (X₀ : Set (Site (SequenceAverages.N0 G.T))) (h : X₀ ⊆ G.X) : WGrid :=
  { G with
    X := X₀
    τ := G.τ.restrict h
    hcorr := (fun x hx i => G.hcorr x (h hx) i)
    hOcorr := (fun x hx => G.hOcorr x (h hx))
    hDcorr := (fun x hx => G.hDcorr x (h hx))
    hDstep := (fun x hx => G.hDstep x (h hx))
    hpu := (fun q hq hqn hbox z hz hze => G.hpu q hq hqn (fun w hw => h (hbox w hw)) z (h hz) hze)
    hlb := (fun c hc => G.hlb c (h hc))
    hlb' := (fun c' w hw he => G.hlb' c' w (h hw) he) }

lemma Lpow_n_lt : 2 * ((G.S.L ^ G.n : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by
  have h1 : 40 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T := G.hsm40
  have h2 : G.S.L ^ G.n ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (Nat.le_add_left _ _)
  have : 2 * G.S.L ^ G.n < SequenceAverages.N0 G.T := by omega
  exact_mod_cast this

lemma Lpow_n_lt' : 2 * ((G.S.L ^ G.n : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by
  have h1 : 40 * G.S.L ^ (G.mw + G.n) < SequenceAverages.N0 G.T' := G.hsm40'
  have h2 : G.S.L ^ G.n ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (Nat.le_add_left _ _)
  have : 2 * G.S.L ^ G.n < SequenceAverages.N0 G.T' := by omega
  exact_mod_cast this

/-- **The image of `X₀` is the set `X₀'` of `τ(X)`**: the points of `τ(X)` whose ball of the radius `a_n` lies in
`τ(X)`. -/
theorem image_inner : G.τ.map '' G.inner = innerOf (G.S.L ^ G.n) (G.τ.map '' G.X) := by
  have hN := G.Lpow_n_lt
  have hN' := G.Lpow_n_lt'
  have hNw' : 2 * ((G.S.L ^ G.n : ℕ) : ℤ) < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := hN'
  ext y'
  constructor
  · rintro ⟨y, hy, rfl⟩ w hw
    have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
    have hs' : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by have := hw i; omega
    refine ⟨ofs y (w ∘ G.τ.σ), hy _ fun i => hw _, ?_⟩
    refine (G.τ.map_ofs (w := w ∘ G.τ.σ) (G.inner_sub hy) (hy _ fun i => hw _) (fun i => hs _) fun i => hs' _).trans ?_
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · intro hy'
    obtain ⟨y, hyX, rfl⟩ := innerOf_sub _ _ hy'
    refine ⟨y, fun w hw => ?_, rfl⟩
    have hb := G.τ.box_pre hyX (-((G.S.L ^ G.n : ℕ) : ℤ)) ((G.S.L ^ G.n : ℕ) : ℤ) (by omega) (by omega)
      (fun w' hw' => hy' w' fun i => abs_le.2 ⟨(hw' i).1, (hw' i).2⟩) w fun i => abs_le.1 (hw i)
    exact hb

/-- **The second end of a bond of the layers** in the fine sites: `c₋ + L^{j(c)}e_μ`. -/
def bondEnd (S : SeqDom) (c : LBond S) : Site (SequenceAverages.N0 S) :=
  ofs (initialFine S c) (Pi.single c.1.2.2 ((S.L ^ c.1.1 : ℕ) : ℤ))

lemma ef_bondEnd (S : SeqDom) (c : LBond S) : S.ef (bondEnd S c) = c.1.2.1 + step S c.1.1 c.1.2.2 := by
  unfold bondEnd
  rw [ef_ofs_single S rfl, ef_initialFine]

/-- **A bond of the layers with its first end in `X₀` has both ends in `X`.** -/
lemma end_mem {c : LBond G.T} (hc : initialFine G.T c ∈ G.inner) : bondEnd G.T c ∈ G.X := by
  have hj : c.1.1 ≤ G.n := G.lbond_scale_le c
  refine hc _ fun i => ?_
  by_cases hi : i = c.1.2.2
  · subst hi
    rw [Pi.single_eq_same, abs_of_nonneg (by positivity)]
    show ((G.S.L ^ c.1.1 : ℕ) : ℤ) ≤ ((G.S.L ^ G.n : ℕ) : ℤ)
    exact_mod_cast Nat.pow_le_pow_right G.S.Lpos hj
  · rw [Pi.single_eq_of_ne hi, abs_zero]; positivity

/-- **The hypothesis of `lem:walk-locality` on the sets of bonds, at the bonds with the first end in `X₀`**: if `τ`
carries the bonds of `S` with both ends in `X` to those of `S'`, then at the first ends in `X₀` membership is
carried. -/
lemma lbS_iff {Sb : Set (LBond G.T)} {Sb' : Set (LBond G.T')}
    (hS : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), bondEnd G.T c ∈ G.X → (G.lbMap c hc ∈ Sb' ↔ c ∈ Sb)) :
    ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ (G.restrict G.inner G.inner_sub).X),
      (G.restrict G.inner G.inner_sub).lbMap c hc ∈ Sb' ↔ c ∈ Sb :=
  fun c hc => hS c (G.inner_sub hc) (G.end_mem hc)

end WGrid

end GridMaps
end CoreLean
