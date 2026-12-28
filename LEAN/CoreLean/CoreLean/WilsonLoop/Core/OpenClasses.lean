module

public import CoreLean.WilsonLoop.Core.EffectiveTerms

@[expose] public section

/-!
# The openness of the domains of the terms

A step forms its new terms on a neighbourhood of a pair, so that the terms of the earlier scales must be defined at all pairs near one at which they are defined. The core
(`BALABAN_CORE.tex`, `thm:step-density`(iii)) forms the new terms along holomorphic families and does not state this property of the domains; here it is a clause of
the class of densities, and the step returns it for the new terms.

* `PairOn.IsRelOpen`, `RTermFamily.HasOpenDomains`: for the `𝐑`-terms, in the set of the pairs with values in `G^c` and `𝔤^c`.
* `BdArgs`: the arguments `(q, r, h)` of a boundary term, with `BdArgs.embed` and `BdArgs.Complexified`.
* `BdArgs.IsRelOpen C D`, `BoundaryFamily.HasOpenDomains`: for the boundary terms, relative to the admissible rotations and boundary fields, whose bounds are not strict.
-/

open Set Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace PairOn

variable (G) in
/-- **A set of pairs which is open in the set of the pairs with values in `G^c` and `𝔤^c`.** -/
def IsRelOpen (D : Set (PairOn N X)) : Prop :=
  ∀ q ∈ D, q.MemComplexified G → ∀ᶠ a in 𝓝 q.toAmbient, ∀ q' : PairOn N X, q'.toAmbient = a → q'.MemComplexified G → q' ∈ D

end PairOn

namespace RTermFamily

variable {π : CubeGrid n}

variable (G) in
/-- **The domains of the terms of a family are open** in the sets of the pairs with values in `G^c` and `𝔤^c`. -/
def HasOpenDomains (R : RTermFamily N π) : Prop := ∀ X ∈ Cubes.domains π.num, PairOn.IsRelOpen G (R.domain X)

end RTermFamily

section Boundary

variable {j : ℕ} {Y : Finset (Site n)} {P : Type*}

variable (N n j Y) in
/-- **The arguments `(q, r, h)` of a boundary term**: a pair on the support, a rotation, and a boundary field. -/
abbrev BdArgs := PairOn N Y × (Site n → GLN) × (Fin j → Form1 N n)

namespace BdArgs

/-- The embedding into the complex vector space in which holomorphy is stated. -/
def embed (t : BdArgs N n j Y) : PairOn.Ambient N Y × (Site n → Mat) × (Fin j → Form1 N n) := (t.1.toAmbient, fun x => (t.2.1 x : Mat), t.2.2)

variable (G) in
/-- The arguments with values in `G^c` and `𝔤^c`. -/
def Complexified (t : BdArgs N n j Y) : Prop := t.1.MemComplexified G ∧ (∀ x, t.2.1 x ∈ G.complexified) ∧ ∀ i μ x, t.2.2 i μ x ∈ G.lieC

variable (G) in
/-- **A set of arguments which is open** in the set of the arguments of `C` with values in `G^c` and `𝔤^c`. -/
def IsRelOpen (C D : Set (BdArgs N n j Y)) : Prop :=
  ∀ t ∈ D, t.Complexified G → ∀ᶠ a in 𝓝 t.embed, ∀ t' : BdArgs N n j Y, t'.embed = a → t'.Complexified G → t' ∈ C → t' ∈ D

end BdArgs

namespace BoundaryFamily

variable {π : CubeGrid n}

variable (G) in
/-- **The domains of the terms of a family are open** in the set of the arguments with values in `G^c` and `𝔤^c`, relative to the admissible rotations and boundary fields. -/
def HasOpenDomains (B : BoundaryFamily N π j P) (𝒟 : Set (Finset π.Idx)) (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (geo : BoundaryGeometry π)
    (S : ℕ → Set (Fin 4 × Site n)) (adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Prop :=
  ∀ X ∈ 𝒟, ∀ F p, BdArgs.IsRelOpen (Y := B.support X) G {t | t.2.1 ∈ adm X ∧ IsRotation G Ω ρ j (B.support X) t.2.1 ∧
    IsBoundaryField G ρ j (geo.boundaryBondsIn S (B.support X)) t.2.2} (B.domain X F p)

end BoundaryFamily

end Boundary

end CoreLean.WilsonLoop

end
