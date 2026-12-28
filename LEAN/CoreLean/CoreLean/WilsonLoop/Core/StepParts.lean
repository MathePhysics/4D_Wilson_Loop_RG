module

public import CoreLean.WilsonLoop.Core.OpenBoundary

@[expose] public section

/-!
# Numbers which are values of parts of a boundary term

Core, the proof of `thm:step-density`: the new boundary term of a domain `X` is a sum of terms of a step, each of which is the value at the background of a function of the
arguments `(q, r, h)`. For the assembly one needs of a summand only that such a function exists.

* `HasPart`: the numbers `z ω` are the values, at the arguments `t ω`, of a part which is defined at the arguments of the sets `𝒜`.
* `HasPart.zero`, `HasPart.add`, `HasPart.neg`, `HasPart.sum`: sums of such numbers.
* `BoundaryFamily.exists_ofHasPart`: the family of boundary terms with the clauses of a density and with the values `Re z ω`.
-/

open Finset

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N n j : ℕ} [NeZero n] {G : GaugeGroup N} {P : Type*}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Part

variable {Y : Finset (Site n)}

/-- **The numbers `z ω` have a part**: a part with the bound `b`, which is defined at the arguments of the sets `𝒜` and has at the arguments `t ω` the values `z ω`; if
`free` holds, it does not depend on the pending variables. -/
def HasPart (G : GaugeGroup N) (W : Finset (Site n)) (Rb : Fin j → Set (Fin 4 × Site n)) (A : Finset (Site n)) (𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y))
    {Ω : Type*} (F : Ω → ScaleForms N n) (p : Ω → P) (t : Ω → BdArgs N n j Y) (free : Prop) (z : Ω → ℂ) (b : ℝ) : Prop :=
  ∃ (Dat : ScaleForms N n → P → Set (BdArgs N n j Y)) (val : ScaleForms N n → P → BdArgs N n j Y → ℂ), IsReadPart G W Rb A Dat val b ∧
    (∀ F p, 𝒜 F p ⊆ Dat F p) ∧ (∀ ω, val (F ω) (p ω) (t ω) = z ω) ∧ (free → ∀ F p p', Dat F p = Dat F p' ∧ val F p = val F p')

namespace HasPart

variable {W : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {A : Finset (Site n)} {𝒜 : ScaleForms N n → P → Set (BdArgs N n j Y)} {Ω : Type*}
  {F : Ω → ScaleForms N n} {p : Ω → P} {t : Ω → BdArgs N n j Y} {free : Prop} {z z' : Ω → ℂ} {b b' : ℝ}

theorem congr (h : HasPart G W Rb A 𝒜 F p t free z b) (hz : ∀ ω, z ω = z' ω) (hb : b ≤ b') : HasPart G W Rb A 𝒜 F p t free z' b' := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨Dat, val, h1.mono (fun _ _ => subset_rfl) hb, h2, fun ω => (h3 ω).trans (hz ω), h4⟩

theorem add (h : HasPart G W Rb A 𝒜 F p t free z b) (h' : HasPart G W Rb A 𝒜 F p t free z' b') :
    HasPart G W Rb A 𝒜 F p t free (fun ω => z ω + z' ω) (b + b') := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  obtain ⟨Dat', val', k1, k2, k3, k4⟩ := h'
  exact ⟨_, _, h1.add k1, fun F p => Set.subset_inter (h2 F p) (k2 F p), fun ω => congrArg₂ (· + ·) (h3 ω) (k3 ω), fun hf F p p' =>
    ⟨congrArg₂ (· ∩ ·) (h4 hf F p p').1 (k4 hf F p p').1, congrArg₂ (fun f g : BdArgs N n j Y → ℂ => fun t => f t + g t) (h4 hf F p p').2 (k4 hf F p p').2⟩⟩

theorem neg (h : HasPart G W Rb A 𝒜 F p t free z b) : HasPart G W Rb A 𝒜 F p t free (fun ω => -z ω) b := by
  obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h
  exact ⟨_, _, h1.neg, h2, fun ω => congrArg Neg.neg (h3 ω), fun hf F p p' =>
    ⟨(h4 hf F p p').1, congrArg (fun f : BdArgs N n j Y → ℂ => fun t => -f t) (h4 hf F p p').2⟩⟩

theorem sub (h : HasPart G W Rb A 𝒜 F p t free z b) (h' : HasPart G W Rb A 𝒜 F p t free z' b') :
    HasPart G W Rb A 𝒜 F p t free (fun ω => z ω - z' ω) (b + b') :=
  (h.add h'.neg).congr (fun _ => (sub_eq_add_neg _ _).symm) le_rfl

variable (G W Rb A 𝒜 F p t free) in
/-- The number `0` has the part `0`. -/
theorem zero : HasPart G W Rb A 𝒜 F p t free (fun _ => 0) 0 := by
  refine ⟨fun _ _ => Set.univ, fun _ _ _ => 0, ?_, fun _ _ => Set.subset_univ _, fun _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩
  exact ((IsReadPart.sum (G := G) (W := W) (Rb := Rb) (A := A) (P := P) (Y := Y) (∅ : Finset Unit) (Dat := fun _ _ _ => Set.univ) (val := fun _ _ _ _ => 0) (b := fun _ => 0)
    fun i hi => absurd hi (Finset.notMem_empty i)).mono (fun _ _ _ _ i hi => absurd hi (Finset.notMem_empty i)) (Finset.sum_empty).le)

theorem sum {ι : Type*} (s : Finset ι) {z : ι → Ω → ℂ} {b : ι → ℝ} (h : ∀ i ∈ s, HasPart G W Rb A 𝒜 F p t free (z i) (b i)) :
    HasPart G W Rb A 𝒜 F p t free (fun ω => ∑ i ∈ s, z i ω) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (zero G W Rb A 𝒜 F p t free).congr (fun _ => Finset.sum_empty.symm) Finset.sum_empty.ge
  | insert i s hi ih =>
    exact ((h i (Finset.mem_insert_self i s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr (fun _ => by rw [Finset.sum_insert hi]) (by rw [Finset.sum_insert hi])

/-- A number which is present under a condition. -/
theorem ite {c : Prop} [Decidable c] (hb : 0 ≤ b) (h : c → HasPart G W Rb A 𝒜 F p t free z b) : HasPart G W Rb A 𝒜 F p t free (fun ω => if c then z ω else 0) b := by
  by_cases hc : c
  · exact (h hc).congr (fun _ => (ite_eq_left hc).symm) le_rfl
  · exact (zero G W Rb A 𝒜 F p t free).congr (fun _ => (ite_eq_right hc).symm) hb

end HasPart

end Part

namespace BoundaryFamily

variable {π : CubeGrid n} {Ω : ℕ → Finset (Site n)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)} {w k : ℕ} {W : Finset (Site n)}
  {adm : Finset π.Idx → Set (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {𝒟 : Set (Finset π.Idx)} {A : Finset π.Idx → Finset (Site n)}

/-- **The family of boundary terms from the parts of its values.** The family has the clauses of a density; its domain contains the arguments whose transforms and their
conjugates lie, in the normal form, in the sets `𝒜`, and it is open since these sets are open (`h𝒜o`); at the arguments `t X ω` the term of `X` is the real part of `z X ω`;
and the normal forms of the arguments of the domain lie in the sets `𝒜`. -/
theorem exists_ofHasPart {𝔘 : (X : Finset π.Idx) → Set (PairOn N (geo.support w k X))} {B₀ κ : ℝ} (hG : G.LieInput) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hw : w = 0 ∨ w = 3) (hk : k ≤ geo.maxRange) (hρ : ρ.IsValid j)
    (hreach : ∀ X ∈ 𝒟, ∀ B ∈ geo.fieldReach w k X, B ⊆ geo.support w k X)
    (hadm : ∀ X ∈ 𝒟, ∀ r r' : Site n → GLN, (∀ x ∈ geo.support w k X, r x = r' x) → r ∈ adm X → r' ∈ adm X)
    (hadc : ∀ X ∈ 𝒟, IsClosed (adm X)) (hA : ∀ X ∈ 𝒟, A X ⊆ geo.support w k X)
    (h𝔘c : ∀ X ∈ 𝒟, ∀ q q' : PairOn N (geo.support w k X), (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → q.U b = q'.U b) →
      (∀ b, b.1 ∈ bondsIn (geo.support w k X ∩ W) → b.1 ∈ innerBondsIn (geo.support w k X ∩ W) → q.J b = q'.J b) → (∀ b, q'.J b ∈ G.lieC) → q ∈ 𝔘 X → q' ∈ 𝔘 X)
    {𝒜 : (X : Finset π.Idx) → ScaleForms N n → P → Set (BdArgs N n j (geo.support w k X))}
    (h𝒜 : ∀ X ∈ 𝒟, ∀ F p, ∀ t ∈ 𝒜 X F p, (∀ b, t.1.J b ∈ G.lieC) → t.1 ∈ 𝔘 X)
    (h𝒜o : ∀ X ∈ 𝒟, ∀ F p, BdArgs.IsRelOpen G Set.univ (𝒜 X F p))
    {Ωs : Type*} {F : Ωs → ScaleForms N n} {p : Ωs → P} {t : (X : Finset π.Idx) → Ωs → BdArgs N n j (geo.support w k X)} {free : Finset π.Idx → Prop}
    {z : Finset π.Idx → Ωs → ℂ} {b : Finset π.Idx → ℝ}
    (h𝒜f : ∀ X ∈ 𝒟, free X → ∀ F p p', 𝒜 X F p = 𝒜 X F p') (h : ∀ X ∈ 𝒟, HasPart G W (readBonds geo S w k X) (A X) (𝒜 X) (fun ω => cutForms j (F ω)) p (t X) (free X) (z X) (b X))
    (hb : ∀ X ∈ 𝒟, b X ≤ B₀ * Real.exp (-κ * π.linSize X)) (hF : ∀ ω i μ x, F ω i μ x ∈ G.lie) (ht : ∀ X ∈ 𝒟, ∀ ω, (t X ω).Real G)
    (ht𝒜 : ∀ X ∈ 𝒟, ∀ ω, t X ω ∈ 𝒜 X (cutForms j (F ω)) (p ω) ∧ (t X ω).normal W (readBonds geo S w k X) ∈ 𝒜 X (cutForms j (F ω)) (p ω)) :
    ∃ (Dat : (X : Finset π.Idx) → Unit → ScaleForms N n → P → Set (BdArgs N n j (geo.support w k X)))
      (val : (X : Finset π.Idx) → Unit → ScaleForms N n → P → BdArgs N n j (geo.support w k X) → ℂ),
      (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).IsBounded G 𝒟 𝔘 Ω ρ geo S adm B₀ κ ∧
      (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).ReadsOn 𝒟 W ∧
      (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).ReadsRotatedFields G 𝒟 A ∧
      (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).IsRealOnReal G ∧
      (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).HasOpenDomains G 𝒟 Ω ρ geo S adm ∧
      (∀ X ∈ 𝒟, free X → (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).PendingFree X) ∧
      (∀ X ∈ 𝒟, ∀ F p (t : BdArgs N n j (geo.support w k X)), t.2.1 ∈ adm X → IsRotation G Ω ρ j (geo.support w k X) t.2.1 →
        IsBoundaryField G ρ j (geo.boundaryBondsIn S (geo.support w k X)) t.2.2 →
        (∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X → (t.gauge u).normal W (readBonds geo S w k X) ∈ 𝒜 X (cutForms j F) p) →
        (∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → u * t.2.1 ∈ adm X → (t.conj.gauge u).normal W (readBonds geo S w k X) ∈ 𝒜 X (cutForms j (conjForms F)) p) →
          t ∈ (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).domain X F p) ∧
      (∀ X ∈ 𝒟, ∀ ω, t X ω ∈ (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).domain X (F ω) (p ω) →
        (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val) X (t X ω).1 (F ω) (p ω) (t X ω).2.1 (t X ω).2.2 = ((z X ω).re : ℂ)) ∧
      ∀ X, ∀ F p, ∀ s ∈ (ofParts G Ω ρ geo S w k W adm (fun _ => univ) Dat val).domain X F p, BdArgs.normal W (readBonds geo S w k X) s ∈ 𝒜 X (cutForms j F) p := by
  -- the parts on the open sets `𝒜`
  have h' : ∀ X, ∃ val : ScaleForms N n → P → BdArgs N n j (geo.support w k X) → ℂ, X ∈ 𝒟 →
      IsReadPart G W (readBonds geo S w k X) (A X) (𝒜 X) val (b X) ∧ (∀ ω, val (cutForms j (F ω)) (p ω) (t X ω) = z X ω) ∧
        (free X → ∀ F p p', 𝒜 X F p = 𝒜 X F p' ∧ val F p = val F p') := fun X => by
    by_cases hX : X ∈ 𝒟
    · obtain ⟨Dat, val, h1, h2, h3, h4⟩ := h X hX
      exact ⟨val, fun _ => ⟨h1.mono h2 le_rfl, h3, fun hf F p p' => ⟨h𝒜f X hX hf F p p', (h4 hf F p p').2⟩⟩⟩
    · exact ⟨fun _ _ _ => 0, fun hX' => absurd hX' hX⟩
  choose val H using h'
  have H1 : ∀ X ∈ 𝒟, ∀ i ∈ (univ : Finset Unit), IsReadPart G W (readBonds geo S w k X) (A X) (𝒜 X) (val X) (b X) := fun X hX _ _ => (H X hX).1
  refine ⟨fun X _ => 𝒜 X, fun X _ => val X, ?_, readsOn_ofParts hadm, readsRotatedFields_ofParts hA H1, isRealOnReal_ofParts,
    hasOpenDomains_ofParts hG hGc hle hadc fun X hX _ _ => h𝒜o X hX, fun X hX hf => pendingFree_ofParts fun _ _ F p p' => (H X hX).2.2 hf F p p', fun X hX F p t h1 h2 h3 h4 h5 =>
      mem_domain_ofParts h1 h2 h3 (fun u hu hua _ _ => h4 u hu hua) fun u hu hua _ _ => h5 u hu hua, fun X hX ω hd => ?_, fun X F p s hs => (normal_mem hs).1 () (mem_univ _)⟩
  · exact isBounded_ofParts hG hle hw hk hρ hreach hadm (fun X hX F p t ht hJ => h𝒜 X hX F p t (ht () (mem_univ _)) hJ) h𝔘c H1 fun X hX => by
      rw [univ_unique, sum_singleton]
      exact hb X hX
  · refine (ofParts_real (hF ω) hd (ht X hX ω)).trans (congrArg (fun c : ℂ => (c.re : ℂ)) ?_)
    rw [univ_unique, sum_singleton, ← (H X hX).2.1 ω]
    refine (H X hX).1.gauge _ _ (cutForms_mem (hF ω)) _ (ht𝒜 X hX ω).1 (ht X hX ω) 1 (fun _ => G.carrier.one_mem) _ (ht𝒜 X hX ω).2 ?_
    rw [BdArgs.gauge_one]
    exact (BdArgs.agree_normal _).symm

end BoundaryFamily

end CoreLean.WilsonLoop

end
