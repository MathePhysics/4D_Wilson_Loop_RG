module

public import CoreLean.WilsonLoop.Core.ReadPart

@[expose] public section

/-!
# The pairs at which the subtracted and the collected terms are defined

Core, the proof of `thm:step-density`: a new boundary term subtracts an `𝐑`-term of the next scale and collects `𝐑`-terms of the earlier scales. Their domains are not known
beyond the clauses of `def:other-terms`(i), so the condition that the restrictions of a pair lie in them is a part of the domain of the new term.

* `TermPairSet G W 𝒬`: a set of pairs which is open, invariant under the gauge transformations with values in `G`, and which reads a pair at the bonds of the support only, its
  second entry at the interior ones.
* `RTermFamily.IsBounded.termPairSet`: the pairs whose restriction lies in the domain of an `𝐑`-term.
* `TermPairSet.normal_gauge_mem`: such a set contains the normal forms of the transforms of its pairs.
* `TermPairSet.of_normal`: it contains a pair if it contains its normal form.
* `TermPairSet.isRelOpen`: the arguments with a pair in the set form an open set.
-/

open Finset Filter

open scoped Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} {Y W : Finset (Site n)}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (G W) in
/-- **A set of pairs on `Y`** which is open, invariant under the gauge transformations with values in `G`, and which reads the pairs on `Y ∩ W`. -/
structure TermPairSet (𝒬 : Set (PairOn N Y)) : Prop where
  isOpen : PairOn.IsRelOpen G 𝒬
  gauge_mem : ∀ q ∈ 𝒬, ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → q.gauge u ∈ 𝒬
  local_mem : ∀ q ∈ 𝒬, ∀ q' : PairOn N Y, (∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → q.U b = q'.U b) →
    (∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → b.1 ∈ innerBondsIn (Y ∩ W) → q.J b = q'.J b) → q' ∈ 𝒬

namespace TermPairSet

theorem univ : TermPairSet G W (Set.univ : Set (PairOn N Y)) :=
  ⟨fun _ _ _ => Eventually.of_forall fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩

theorem inter {𝒬 𝒬' : Set (PairOn N Y)} (h : TermPairSet G W 𝒬) (h' : TermPairSet G W 𝒬') : TermPairSet G W (𝒬 ∩ 𝒬') :=
  ⟨h.isOpen.inter h'.isOpen, fun q hq u hu => ⟨h.gauge_mem q hq.1 u hu, h'.gauge_mem q hq.2 u hu⟩, fun q hq q' h1 h2 => ⟨h.local_mem q hq.1 q' h1 h2, h'.local_mem q hq.2 q' h1 h2⟩⟩

theorem iInter {ι : Sort*} [Finite ι] {𝒬 : ι → Set (PairOn N Y)} (h : ∀ i, TermPairSet G W (𝒬 i)) : TermPairSet G W (⋂ i, 𝒬 i) where
  isOpen q hq hc := (eventually_all.2 fun i => (h i).isOpen q (Set.mem_iInter.1 hq i) hc).mono fun _ ha q' e h1 => Set.mem_iInter.2 fun i => ha i q' e h1
  gauge_mem q hq u hu := Set.mem_iInter.2 fun i => (h i).gauge_mem q (Set.mem_iInter.1 hq i) u hu
  local_mem q hq q' h1 h2 := Set.mem_iInter.2 fun i => (h i).local_mem q (Set.mem_iInter.1 hq i) q' h1 h2

variable {𝒬 : Set (PairOn N Y)} {j : ℕ} {Rb : Fin j → Set (Fin 4 × Site n)}

/-- **The normal forms of the transforms** of a pair of the set lie in the set. -/
theorem normal_gauge_mem (h : TermPairSet G W 𝒬) {t : BdArgs N n j Y} (ht : t.1 ∈ 𝒬) {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    ((t.gauge u).normal W Rb).1 ∈ 𝒬 :=
  h.local_mem _ (h.gauge_mem _ ht u hu) _ (fun b hb => ((BdArgs.agree_normal (W := W) (Rb := Rb) (t.gauge u)).U b hb).symm)
    fun b hb hi => ((BdArgs.agree_normal (W := W) (Rb := Rb) (t.gauge u)).J b hb hi).symm

/-- **An argument whose normal form has its pair in the set** has its own pair in the set. -/
theorem of_normal (h : TermPairSet G W 𝒬) {t : BdArgs N n j Y} (ht : (t.normal W Rb).1 ∈ 𝒬) : t.1 ∈ 𝒬 :=
  h.local_mem _ ht _ (BdArgs.agree_normal (W := W) (Rb := Rb) t).U (BdArgs.agree_normal (W := W) (Rb := Rb) t).J

/-- **The arguments with a pair in the set** form an open set. -/
theorem isRelOpen (h : TermPairSet G W 𝒬) : BdArgs.IsRelOpen G Set.univ {t : BdArgs N n j Y | t.1 ∈ 𝒬} := fun t ht hc =>
  ((continuous_fst.tendsto t.embed).eventually (h.isOpen t.1 ht hc.1)).mono fun _ ha t' e hc' _ => ha t'.1 (congrArg Prod.fst e) hc'.1

end TermPairSet

/-- **The pairs whose restriction lies in the domain of an `𝐑`-term**, for a term whose set lies in the support. -/
theorem RTermFamily.IsBounded.termPairSet {π ρ : CubeGrid n} {R : RTermFamily N π} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (R.sites X))} {ϱ κ : ℝ}
    (hR : R.IsBounded G 𝔘 ρ ϱ κ) (ho : R.HasOpenDomains G) {X : Finset π.Idx} (hX : X ∈ Cubes.domains π.num) (hY : R.sites X ⊆ Y) (hW : R.sites X ⊆ W) :
    TermPairSet G W {q : PairOn N Y | q.restrict hY ∈ R.domain X} where
  isOpen q hq hc := by
    have hr : Continuous fun a : PairOn.Ambient N Y =>
        ((fun b => a.1 ⟨b.1, bondsIn_mono hY b.2⟩, fun b => a.2 ⟨b.1, bondsIn_mono hY b.2⟩) : PairOn.Ambient N (R.sites X)) := by fun_prop
    exact ((hr.tendsto q.toAmbient).eventually (ho X hX _ hq (hc.restrict hY))).mono fun a ha q' e hc' => ha (q'.restrict hY) (by subst e; rfl) (hc'.restrict hY)
  gauge_mem q hq u hu := hR.gauge_mem X hX _ hq u hu
  local_mem q hq q' h1 h2 := by
    have hs : R.sites X ⊆ Y ∩ W := subset_inter hY hW
    exact (hR.interior_local X hX _ _ ⟨funext fun b => h1 _ (bondsIn_mono hs b.2), fun b hb => h2 _ (bondsIn_mono hs b.2) (innerBondsIn_mono hs hb)⟩).1.1 hq

end CoreLean.WilsonLoop

end
