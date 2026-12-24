module

public import CoreLean.LASumTransport
public import CoreLean.RemVCongr
public import CoreLean.RemCubeLift

@[expose] public section

/-! # The expansion terms of the cubes and the constituents under a correspondence of the cells

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The term of a cube or a constituent at a set `σ`
of cells is the term at `σ` of the parameter expansion of its function, if `σ` lies in the set `σ₀` of the parameter
cells and satisfies the condition `P` (the cells reachable from the cube), and `0` otherwise (`cubeTQ`, `liftT`). For a
set `σ''` of cells of the second torus with `σ ⊆ σ₀ ↔ σ'' ⊆ σ₀'`, the conditions corresponding, and the terms of the
expansions corresponding, the terms agree (`cubeTQ_transport`).
* `cubeTQ_transport`. -/

noncomputable section

namespace CoreLean
namespace RetainedUnit

open RemainderLocal

/-- **The term of a cube or a constituent at corresponding sets of cells** (see the module documentation). -/
theorem cubeTQ_transport {β β' W W' : Type*} [DecidableEq β] [DecidableEq β'] (σ₀ : Finset β) (σ₀' : Finset β')
    (P : Finset σ₀ → Prop) [DecidablePred P] (P' : Finset σ₀' → Prop) [DecidablePred P'] (l : List σ₀)
    (l' : List σ₀') (FQ : Finset σ₀ → W → (σ₀ → ℂ) → ℂ) (FQ' : Finset σ₀' → W' → (σ₀' → ℂ) → ℂ)
    (σ : Finset β) (σ'' : Finset β') (A : W) (A' : W') (hsub : σ'' ⊆ σ₀' ↔ σ ⊆ σ₀)
    (hP : σ ⊆ σ₀ → σ'' ⊆ σ₀' → (P' (liftF σ₀' σ'') ↔ P (liftF σ₀ σ)))
    (hterm : σ ⊆ σ₀ → σ'' ⊆ σ₀' → P (liftF σ₀ σ) →
      ParamExp.term l' (liftF σ₀' σ'') (FQ' (liftF σ₀' σ'') A') 0 =
        ParamExp.term l (liftF σ₀ σ) (FQ (liftF σ₀ σ) A) 0) :
    cubeTQ σ₀' P' l' FQ' σ'' A' = cubeTQ σ₀ P l FQ σ A := by
  unfold cubeTQ liftT
  by_cases hs : σ ⊆ σ₀
  · have hs' : σ'' ⊆ σ₀' := hsub.2 hs
    by_cases hp : P (liftF σ₀ σ)
    · rw [if_pos ⟨hs', (hP hs hs').2 hp⟩, if_pos ⟨hs, hp⟩]
      exact hterm hs hs' hp
    · rw [if_neg (fun h => hp ((hP hs hs').1 h.2)), if_neg (fun h => hp h.2)]
  · rw [if_neg (fun h => hs (hsub.1 h.1)), if_neg (fun h => hs h.1)]

end RetainedUnit
end CoreLean
