module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Chain
public import Mathlib.Topology.ContinuousOn

/-!
# Continuity of families of chains of maps

The composites of a chain of maps which depend on a parameter (`Function.chainComp`,
`Function.chainDomain`), and the steps on finitely many variables which keep some of them
(`Function.piFinsetUnionSkew`), are continuous in the parameter and the point jointly on the domain
where the steps are.  These are the topological forms of `measurable_chain_uncurry` and
`measurable_piFinsetUnionSkew_uncurry` (`MeasureTheory/Measure/ChangeOfVariablesChain.lean`).

They apply to any coordinates built by successive changes of variables which depend on a parameter:
an integral over such coordinates is continuous in the parameter if the steps are, by dominated
convergence.

## Main statements

* `continuousOn_chain_uncurry`: the composites of a family of chains.
* `continuousOn_piFinsetUnionSkew_uncurry`: a family of steps on finitely many variables.
-/

@[expose] public section

open Function Set

/-! ### Chains -/

section Chain

variable {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)] {N : ℕ} {γ : Type*} [TopologicalSpace γ]
  {F : γ → ∀ m, X (m + 1) → X m} {E : γ → ∀ m, Set (X (m + 1))} {Ψ : γ → ∀ m, X N → X m}

/-- **The composites of a family of chains are continuous in the parameter and the point jointly**
on the domains of the chains, if every step is on its domain. -/
theorem continuousOn_chain_uncurry (hΨN : ∀ p, Ψ p N = id)
    (hΨ : ∀ p, ∀ m < N, Ψ p m = F p m ∘ Ψ p (m + 1))
    (hF : ∀ m < N, ContinuousOn (uncurry fun p ↦ F p m) {q | q.2 ∈ E q.1 m}) {m : ℕ}
    (hm : m ≤ N) :
    ContinuousOn (uncurry fun p ↦ Ψ p m) {q | q.2 ∈ chainDomain (Ψ q.1) (E q.1) m} := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [show (uncurry fun p ↦ Ψ p N) = Prod.snd from funext fun ⟨p, x⟩ ↦ by simp [hΨN]]
    exact continuousOn_snd
  | of_succ m hmN ih =>
    rw [show (uncurry fun p ↦ Ψ p m) =
        fun q ↦ uncurry (fun p ↦ F p m) (q.1, uncurry (fun p ↦ Ψ p (m + 1)) q) from
      funext fun ⟨p, x⟩ ↦ by simp [hΨ p m hmN]]
    refine (hF m hmN).comp (continuousOn_fst.prodMk (ih.mono fun q hq k hk ↦ hq k ?_))
      fun q hq ↦ hq m (Finset.mem_Ico.2 ⟨le_rfl, hmN⟩)
    simp only [Finset.mem_Ico] at hk ⊢
    omega

end Chain

/-! ### Steps on finitely many variables -/

section Finite

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  {A A' P I O : Finset ι} {hA : A = P ∪ I} {hA' : A' = P ∪ O}
  {hPI : Disjoint P I} {hPO : Disjoint P O}

/-- **A family of steps on finitely many variables is continuous in the parameter and the variables
jointly** where the maps of the taken variables are. -/
theorem continuousOn_piFinsetUnionSkew_uncurry {γ : Type*} [TopologicalSpace γ]
    {Ψ : γ → ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}
    {S : Set (γ × ((i : ↥P) → α i) × ((i : ↥I) → α i))}
    (hΨ : ContinuousOn (uncurry fun p ↦ uncurry (Ψ p)) S) :
    ContinuousOn (uncurry fun p ↦ piFinsetUnionSkew hA hA' hPI hPO (Ψ p))
      ((fun q ↦ (q.1, Equiv.piFinsetUnionSplit hA hPI q.2)) ⁻¹' S) :=
  have he := (Homeomorph.piFinsetUnionSplit (α := α) hA hPI).continuous.comp
    (continuous_snd (X := γ))
  (Homeomorph.piFinsetUnionSplit hA' hPO).symm.continuous.comp_continuousOn
    ((continuous_fst.comp he).continuousOn.prodMk
      (hΨ.comp (continuous_fst.prodMk he).continuousOn fun _ hq ↦ hq))

end Finite
