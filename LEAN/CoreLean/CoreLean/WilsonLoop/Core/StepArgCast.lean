module

public import CoreLean.WilsonLoop.Core.StepPartsCast
public import CoreLean.WilsonLoop.Core.TermPairSets
public import CoreLean.WilsonLoop.Core.OpenArgs

@[expose] public section

/-!
# The arguments of a step over the lattice of the density

The parts of the numbers `P(X)` are defined over the lattice of the sequence of domains of the step, and the boundary terms of a density over the lattice of its label. The sets of
the arguments over the second lattice are the preimages of those over the first one, intersected with a set `𝒬` of pairs, on which the terms are defined which are subtracted from
`P(X)` or added to it.

* `castArgs`: the set of the arguments; `isRelOpen_castArgs`: it is open; `castArgs_congr`: it does not depend on the pending variables if the given set does not.
* `BdArgs.cast_normal`: the normal form over the two lattices.
* `HasPart.of_castArgs`: the parts.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N m n j : ℕ} [NeZero m] [NeZero n] {P : Type*}

/-- **The arguments over the lattice of the density** whose pair belongs to `𝒬` and which belong to the set `𝒜'` over the lattice of the step. -/
def castArgs (e : m = n) {Y : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) (𝒬 : Set (PairOn N Y))
    (𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y')) (F : ScaleForms N m) (p : P) : Set (BdArgs N m j Y) :=
  {t | t.1 ∈ 𝒬 ∧ BdArgs.cast e hY t ∈ 𝒜' (fun l => Form1.cast e (F l)) p}

theorem castArgs_congr (e : m = n) {Y : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) {𝒬 : Set (PairOn N Y)}
    {𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y')} (h : ∀ F p p', 𝒜' F p = 𝒜' F p') (F : ScaleForms N m) (p p' : P) :
    castArgs e hY 𝒬 𝒜' F p = castArgs e hY 𝒬 𝒜' F p' := by
  unfold castArgs
  rw [h _ p p']

/-- **The set of the arguments is open.** -/
theorem isRelOpen_castArgs (e : m = n) {G : GaugeGroup N} {Y W : Finset (Site m)} {Y' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) {𝒬 : Set (PairOn N Y)}
    (h𝒬 : TermPairSet G W 𝒬) {𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y')} {F : ScaleForms N m} {p : P}
    (h : BdArgs.IsRelOpen G Set.univ (𝒜' (fun l => Form1.cast e (F l)) p)) : BdArgs.IsRelOpen G Set.univ (castArgs e hY 𝒬 𝒜' F p) := by
  subst e
  obtain rfl : Y' = Y := hY.trans Finset.image_id
  exact h𝒬.isRelOpen.inter h

/-- **The normal form over the two lattices.** -/
theorem BdArgs.cast_normal (e : m = n) {Y W : Finset (Site m)} {Y' W' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e)) (hW : W' = W.image (Site.cast e))
    {Rb : Fin j → Set (Fin 4 × Site m)} {Rb' : Fin j → Set (Fin 4 × Site n)} (hRb : ∀ i μ x, (μ, x.cast e) ∈ Rb' i ↔ (μ, x) ∈ Rb i) (t : BdArgs N m j Y) :
    BdArgs.cast e hY (t.normal W Rb) = (BdArgs.cast e hY t).normal W' Rb' := by
  subst e
  obtain rfl : Y' = Y := hY.trans Finset.image_id
  obtain rfl : W' = W := hW.trans Finset.image_id
  obtain rfl : Rb' = Rb := funext fun i => Set.ext fun b => hRb i b.1 b.2
  rfl

/-- **The parts over the lattice of the density.** -/
theorem HasPart.of_castArgs (e : m = n) {G : GaugeGroup N} {Y W A : Finset (Site m)} {Y' W' A' : Finset (Site n)} (hY : Y' = Y.image (Site.cast e))
    (hW : W' = W.image (Site.cast e)) (hA : A' = A.image (Site.cast e)) {Rb : Fin j → Set (Fin 4 × Site m)} {Rb' : Fin j → Set (Fin 4 × Site n)}
    (hRb : ∀ i μ x, (μ, x.cast e) ∈ Rb' i ↔ (μ, x) ∈ Rb i) {𝒬 : Set (PairOn N Y)} {𝒜' : ScaleForms N n → P → Set (BdArgs N n j Y')} {Ω : Type*} {F : Ω → ScaleForms N m}
    {p : Ω → P} {t : Ω → BdArgs N m j Y} {free : Prop} {z : Ω → ℂ} {b : ℝ}
    (H : HasPart G W' Rb' A' 𝒜' (fun ω l => Form1.cast e (F ω l)) p (fun ω => BdArgs.cast e hY (t ω)) free z b) :
    HasPart G W Rb A (castArgs e hY 𝒬 𝒜') F p t free z b :=
  HasPart.of_cast (𝒜 := castArgs e hY 𝒬 𝒜') e hY hW hA hRb (fun _ _ _ ht => ht.2) H

end CoreLean.WilsonLoop

end
