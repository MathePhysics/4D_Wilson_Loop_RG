module

public import CoreLean.WilsonLoop.Core.ReadBoundary

@[expose] public section

/-!
# The family of boundary terms of a finite sum of parts

Core, the proof of `thm:step-density`: the new boundary term of a domain `X` is the real part of a finite sum of parts, formed where all of them are defined.

* `BoundaryFamily.ofParts`: the family.
* `BoundaryFamily.isBounded_ofParts`, `readsOn_ofParts`, `readsRotatedFields_ofParts`, `isRealOnReal_ofParts`, `pendingFree_ofParts`: the clauses of a density.
* `BoundaryFamily.mem_domain_ofParts`: arguments whose transforms and their conjugates lie in the sets of all parts are in the domain.
* `BoundaryFamily.ofParts_real`: the value at real arguments is the real part of the sum.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*} {π : CubeGrid n}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

theorem BdArgs.conj_normal {Y W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} (t : BdArgs N n j Y) : (t.normal W Rb).conj = t.conj.normal W Rb := by
  classical
  refine Prod.ext (PairOn.ext (funext fun b => ?_) (funext fun b => ?_)) (Prod.ext (funext fun x => ?_) (funext fun i => funext fun μ => funext fun x => ?_))
  · exact (apply_ite conjU _ _ _).trans (congrArg (ite _ _) conjU_one)
  · exact (apply_ite Matrix.conjTranspose _ _ _).trans (congrArg (ite _ _) Matrix.conjTranspose_zero)
  · exact (apply_ite conjU _ _ _).trans (congrArg (ite _ _) conjU_one)
  · exact (apply_ite Matrix.conjTranspose _ _ _).trans (congrArg (ite _ _) Matrix.conjTranspose_zero)

omit [NeZero n] in
theorem cutForms_conjForms (F : ScaleForms N n) : conjForms (cutForms j F) = cutForms j (conjForms F) := by
  funext i μ x
  show (cutForms j F i μ x)ᴴ = cutForms j (conjForms F) i μ x
  unfold cutForms
  split_ifs
  exacts [rfl, Matrix.conjTranspose_zero]

namespace BoundaryFamily

variable (G) (Ω : ℕ → Finset (Site n)) (ρ : BoundaryRadii) (geo : BoundaryGeometry π) (S : ℕ → Set (Fin 4 × Site n)) (w k : ℕ) (W : Finset (Site n))
  (adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)) {ι : Finset π.Idx → Type*} (s : (X : Finset π.Idx) → Finset (ι X))
  (Dat : (X : Finset π.Idx) → ι X → ScaleForms N n → P → Set (BdArgs N n j (geo.support w k X)))
  (val : (X : Finset π.Idx) → ι X → ScaleForms N n → P → BdArgs N n j (geo.support w k X) → ℂ)

/-- The arguments at which all parts and their conjugates are defined. -/
def partsDat (X : Finset π.Idx) (F : ScaleForms N n) (p : P) : Set (BdArgs N n j (geo.support w k X)) :=
  {t | ∀ i ∈ s X, t ∈ Dat X i F p} ∩ {t | t.conj ∈ {t | ∀ i ∈ s X, t ∈ Dat X i (conjForms F) p}}

/-- The real part of the sum of the parts. -/
def partsVal (X : Finset π.Idx) (F : ScaleForms N n) (p : P) (t : BdArgs N n j (geo.support w k X)) : ℂ :=
  1 / 2 * (∑ i ∈ s X, val X i F p t + star (∑ i ∈ s X, val X i (conjForms F) p t.conj))

/-- **The family of boundary terms of a sum of parts.** -/
def ofParts : BoundaryFamily N π j P := ofRead G Ω ρ geo S w k W adm (partsDat geo w k s Dat) (partsVal geo w k s val)

variable {G Ω ρ geo S w k W adm s Dat val} {𝒟 : Set (Finset π.Idx)} {A : Finset π.Idx → Finset (Site n)} {b : (X : Finset π.Idx) → ι X → ℝ}

theorem isReadPart_parts {X : Finset π.Idx} (h : ∀ i ∈ s X, IsReadPart G W (readBonds geo S w k X) (A X) (Dat X i) (val X i) (b X i)) :
    IsReadPart G W (readBonds geo S w k X) (A X) (partsDat geo w k s Dat X) (partsVal geo w k s val X) (∑ i ∈ s X, b X i) :=
  (IsReadPart.sum (s X) h).realPart

/-- **The clause `def:other-terms`(ii)** for the family of the parts. -/
theorem isBounded_ofParts {𝔘 : (X : Finset π.Idx) → Set (PairOn N (geo.support w k X))} {B₀ κ : ℝ} (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    (hw : w = 0 ∨ w = 3) (hk : k ≤ geo.maxRange) (hρ : ρ.IsValid j)
    (hreach : ∀ X ∈ 𝒟, ∀ B ∈ geo.fieldReach w k X, B ⊆ geo.support w k X)
    (hadm : ∀ X ∈ 𝒟, ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X)
    (h𝔘 : ∀ X ∈ 𝒟, ∀ F p t, (∀ i ∈ s X, t ∈ Dat X i F p) → (∀ b, t.1.J b ∈ G.lieC) → t.1 ∈ 𝔘 X)
    (h𝔘c : ∀ X ∈ 𝒟, ∀ q q' : PairOn N (geo.support w k X), (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → q.U b = q'.U b) →
      (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → b.1 ∈ innerBondsIn (geo.support w k X ∩ W) → q.J b = q'.J b) → (∀ b, q'.J b ∈ G.lieC) → q ∈ 𝔘 X → q' ∈ 𝔘 X)
    (h : ∀ X ∈ 𝒟, ∀ i ∈ s X, IsReadPart G W (readBonds geo S w k X) (A X) (Dat X i) (val X i) (b X i))
    (hb : ∀ X ∈ 𝒟, ∑ i ∈ s X, b X i ≤ B₀ * Real.exp (-κ * π.linSize X)) :
    (ofParts G Ω ρ geo S w k W adm s Dat val).IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ :=
  isBounded_ofRead hG hle hw hk hρ hreach hadm (fun X hX F p t ht hJ => h𝔘 X hX F p t ht.1 hJ) h𝔘c fun X hX =>
    (isReadPart_parts (h X hX)).mono (fun _ _ => subset_rfl) (hb X hX)

/-- The terms read the pairs on `X^♮ ∩ W` only. -/
theorem readsOn_ofParts (hadm : ∀ X ∈ 𝒟, ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X) :
    (ofParts G Ω ρ geo S w k W adm s Dat val).ReadsOn 𝒟 W := readsOn_ofRead hadm

/-- The terms read the rotation through the rotated fluctuation fields and at the anchors only. -/
theorem readsRotatedFields_ofParts (hA : ∀ X ∈ 𝒟, A X ⊆ geo.support w k X)
    (h : ∀ X ∈ 𝒟, ∀ i ∈ s X, IsReadPart G W (readBonds geo S w k X) (A X) (Dat X i) (val X i) (b X i)) :
    (ofParts G Ω ρ geo S w k W adm s Dat val).ReadsRotatedFields G 𝒟 A := readsRotatedFields_ofRead hA fun X hX => isReadPart_parts (h X hX)

/-- A term is free of the pending variables if its parts are. -/
theorem pendingFree_ofParts {X : Finset π.Idx} (h : ∀ i ∈ s X, ∀ F p p', Dat X i F p = Dat X i F p' ∧ val X i F p = val X i F p') :
    (ofParts G Ω ρ geo S w k W adm s Dat val).PendingFree X := pendingFree_ofRead fun F p p' => by
  have e1 : ∀ F, {t | ∀ i ∈ s X, t ∈ Dat X i F p} = {t | ∀ i ∈ s X, t ∈ Dat X i F p'} := fun F => Set.ext fun _ =>
    forall₂_congr fun i hi => by rw [(h i hi F p p').1]
  refine ⟨?_, funext fun t => ?_⟩
  · unfold partsDat
    rw [e1, e1]
  · unfold partsVal
    rw [sum_congr rfl fun i hi => congrFun (h i hi F p p').2 t, sum_congr rfl fun i hi => congrFun (h i hi (conjForms F) p p').2 t.conj]

/-- The terms are real at real arguments. -/
theorem isRealOnReal_ofParts : (ofParts G Ω ρ geo S w k W adm s Dat val).IsRealOnReal G := isRealOnReal_ofRead fun X _ p hF _ ht _ =>
  (congrArg Complex.im (IsReadPart.realPart_of_real (val := fun F p t => ∑ i ∈ s X, val X i F p t) hF p ht)).trans (Complex.ofReal_im _)

variable {X : Finset π.Idx} {F : ScaleForms N n} {p : P}

/-- **The arguments of the domain**: the transforms with an admissible rotation and their conjugates lie in the sets of all parts. -/
theorem mem_domain_ofParts {t : BdArgs N n j (geo.support w k X)} (ha : t.2.1 ∈ adm X) (hr : IsRotation G Ω ρ j (geo.support w k X) t.2.1)
    (hf : IsBoundaryField G ρ j (geo.boundaryBondsIn S (geo.support w k X)) t.2.2)
    (h : ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X → ∀ i ∈ s X, (t.gauge u).normal W (readBonds geo S w k X) ∈ Dat X i (cutForms j F) p)
    (h' : ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X → ∀ i ∈ s X,
      (t.conj.gauge u).normal W (readBonds geo S w k X) ∈ Dat X i (cutForms j (conjForms F)) p) :
    t ∈ (ofParts G Ω ρ geo S w k W adm s Dat val).domain X F p :=
  ⟨ha, hr, hf, fun u hu hua => ⟨h u hu hua, fun i hi => by
    rw [cutForms_conjForms, BdArgs.conj_normal, BdArgs.conj_gauge hu]
    exact h' u hu hua i hi⟩⟩

/-- **The value at real arguments** is the real part of the sum of the parts. -/
theorem ofParts_real (hF : ∀ i μ x, F i μ x ∈ G.lie) {t : BdArgs N n j (geo.support w k X)} (ht : t ∈ (ofParts G Ω ρ geo S w k W adm s Dat val).domain X F p) (hr : t.Real G) :
    (ofParts G Ω ρ geo S w k W adm s Dat val) X t.1 F p t.2.1 t.2.2 =
      ((∑ i ∈ s X, val X i (cutForms j F) p (t.normal W (readBonds geo S w k X))).re : ℂ) :=
  (ofRead_apply ht).trans (IsReadPart.realPart_of_real (val := fun F p t => ∑ i ∈ s X, val X i F p t) (cutForms_mem hF) p hr.normal)

end BoundaryFamily

end CoreLean.WilsonLoop

end
