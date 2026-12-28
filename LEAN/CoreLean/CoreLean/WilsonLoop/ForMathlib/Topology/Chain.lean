module

public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.PiFinsetUnion
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.Chain
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Interior points of the domain of a chain of maps

A chain of maps `f m : X (m + 1) → X m` has the composites `Φ m : X N → X m` and, for domains
`D m ⊆ X (m + 1)` of the steps, the domain `Function.chainDomain Φ D m` of the points whose images
pass through the domains of the steps `m, …, N - 1` (`ForMathlib/Logic/Function/Chain.lean`).  For
topological spaces `X m`, a point whose images lie in the interiors of the domains, at which every
step is continuous, is an interior point of the domain of the chain
(`Function.mem_interior_chainDomain`), and the composites are continuous there
(`Function.continuousAt_chain`).

The steps of the chains of changes of variables on finitely many variables replace some of the
values of a function on a finset by values computed from the others
(`Function.piFinsetUnionSkew`); the splitting of the values (`Equiv.piFinsetUnionSplit`) is a
homeomorphism (`Homeomorph.piFinsetUnionSplit`), so that such a step is continuous where the
replacement is (`Function.continuousAt_piFinsetUnionSkew`).

## Main statements

* `Function.continuousAt_chain`: the composites of a chain are continuous at a point at whose
  images the steps are continuous.
* `Function.mem_interior_chainDomain`: such a point whose images lie in the interiors of the
  domains of the steps is an interior point of the domain of the chain.
* `Homeomorph.piFinsetUnionSplit`: the splitting of the values on `P ∪ I` into those on `P` and on
  `I`, as a homeomorphism.
* `Function.continuousAt_piFinsetUnionSkew`: the replacement of values is continuous where the
  replacing map is.
-/

@[expose] public section

open Set Filter Topology

namespace Function

variable {X : ℕ → Type*} [∀ m, TopologicalSpace (X m)] {N : ℕ} {f : ∀ m, X (m + 1) → X m}
  {D : ∀ m, Set (X (m + 1))} {Φ : ∀ m, X N → X m}

/-- **The composites of a chain are continuous at a point at whose images the steps are
continuous**: if `f k` is continuous at `Φ (k + 1) x` for `m ≤ k < N`, then `Φ m` is continuous at
`x`. -/
theorem continuousAt_chain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1)) {m : ℕ}
    {x : X N} (hf : ∀ k ∈ Finset.Ico m N, ContinuousAt (f k) (Φ (k + 1) x)) (hm : m ≤ N) :
    ContinuousAt (Φ m) x := by
  induction hm using Nat.decreasingInduction with
  | self => rw [hΦN]; exact continuousAt_id
  | of_succ m hmN ih =>
    rw [hΦ m hmN]
    exact (hf m (Finset.mem_Ico.2 ⟨le_rfl, hmN⟩)).comp
      (ih fun k hk ↦ hf k (Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 hk).1.trans' m.le_succ,
        (Finset.mem_Ico.1 hk).2⟩))

/-- **The domain of a chain is a neighbourhood of a point whose images lie in the interiors of the
domains of the steps**, if the steps are continuous at these images: then `x` is an interior point
of the domain of the chain from `m`. -/
theorem mem_interior_chainDomain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    {m : ℕ} {x : X N} (hD : ∀ k ∈ Finset.Ico m N, D k ∈ 𝓝 (Φ (k + 1) x))
    (hf : ∀ k ∈ Finset.Ico m N, ContinuousAt (f k) (Φ (k + 1) x)) :
    x ∈ interior (chainDomain Φ D m) := by
  rw [mem_interior_iff_mem_nhds]
  have h : ∀ k ∈ Finset.Ico m N, Φ (k + 1) ⁻¹' D k ∈ 𝓝 x := fun k hk ↦ by
    have hk' := Finset.mem_Ico.1 hk
    refine (continuousAt_chain hΦN hΦ (fun k' hk'' ↦ hf k' ?_) hk'.2).preimage_mem_nhds (hD k hk)
    exact Finset.mem_Ico.2 ⟨by have := (Finset.mem_Ico.1 hk'').1; omega, (Finset.mem_Ico.1 hk'').2⟩
  filter_upwards [(Filter.biInter_finset_mem _).2 h] with y hy
  exact fun k hk ↦ mem_iInter₂.1 hy k hk

end Function

namespace Homeomorph

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  {A P I : Finset ι}

/-- **The splitting of the values on `A = P ∪ I` into those on `P` and those on `I`**, for
disjoint `P` and `I`, as a homeomorphism (`Equiv.piFinsetUnionSplit`). -/
def piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ((i : ↥A) → α i) ≃ₜ ((i : ↥P) → α i) × ((i : ↥I) → α i) where
  toEquiv := Equiv.piFinsetUnionSplit hA hPI
  continuous_toFun := (Finset.continuous_restrict₂ _).prodMk (Finset.continuous_restrict₂ _)
  continuous_invFun := by
    refine continuous_pi fun i ↦ ?_
    by_cases h : i.1 ∈ P
    · simp only [Equiv.piFinsetUnionSplit, Equiv.invFun_as_coe, Equiv.coe_fn_symm_mk, h,
        ↓reduceDIte]
      exact (continuous_apply _).comp continuous_fst
    · simp only [Equiv.piFinsetUnionSplit, Equiv.invFun_as_coe, Equiv.coe_fn_symm_mk, h,
        ↓reduceDIte]
      exact (continuous_apply _).comp continuous_snd

@[simp]
theorem coe_piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ⇑(piFinsetUnionSplit (α := α) hA hPI) = Equiv.piFinsetUnionSplit hA hPI :=
  rfl

@[simp]
theorem coe_piFinsetUnionSplit_symm (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ⇑(piFinsetUnionSplit (α := α) hA hPI).symm = (Equiv.piFinsetUnionSplit hA hPI).symm :=
  rfl

end Homeomorph

namespace Function

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, TopologicalSpace (α i)]
  {A A' P I O : Finset ι} {hA : A = P ∪ I} {hA' : A' = P ∪ O} {hPI : Disjoint P I}
  {hPO : Disjoint P O} {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}

/-- **The replacement of values is continuous where the replacing map is**: `piFinsetUnionSkew ψ`
is continuous at `v` if `ψ`, as a map of the kept and the replaced values, is continuous at the
splitting of `v`. -/
theorem continuousAt_piFinsetUnionSkew {v : (i : ↥A) → α i}
    (hψ : ContinuousAt (uncurry ψ) (Equiv.piFinsetUnionSplit hA hPI v)) :
    ContinuousAt (piFinsetUnionSkew hA hA' hPI hPO ψ) v := by
  have hs := (Homeomorph.piFinsetUnionSplit (α := α) hA hPI).continuous.continuousAt (x := v)
  exact (Homeomorph.piFinsetUnionSplit (α := α) hA' hPO).symm.continuous.continuousAt.comp
    ((continuousAt_fst.prodMk hψ).comp hs)

end Function
