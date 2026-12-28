module

public import CoreLean.UnitFormLocal
public import CoreLean.PermSeq

@[expose] public section

/-! # The cubes of the walk grid and the partition of unity under `θ_σ`

The walk sequence of the permuted sequence has the same grid of cubes (`toScales` depends on the numbers only), and
`θ_σ` permutes its cubes by `ePerm` (`□ ↦ θ_σ□`). A cube belongs to `𝒟` of the permuted sequence if and only if its
preimage belongs to `𝒟` (`inD_perm`, `walk_inD_perm`), and the functions of the partition of unity are carried,
`h_{θ_σ□}(θ_σx) = h_□(x)` (`lem:partition-of-unity`(iii), `walk_hWDir_perm`).
* `inD_perm`, `walk_inD_perm`, `walk_hWDir_perm`. -/

noncomputable section

namespace CoreLean
namespace PermGrid

open Lattices Set PartitionUnity PartitionUnity.Domains WalkBridge WalkLocal

section Gen

variable {S : Scales}

local notation "E" => Fin 4 → ℝ

/-- **A cube belongs to `𝒟` of the permuted domains iff its preimage belongs to `𝒟`.** -/
lemma inD_perm (D D' : Domains S) (σ : Equiv.Perm (Fin 4))
    (hΩ : ∀ i y, y ∈ D'.Ω i ↔ (fun μ => y (σ μ)) ∈ D.Ω i) (hD : ∀ y, y ∈ D'.ΩD ↔ (fun μ => y (σ μ)) ∈ D.ΩD)
    (q : S.Idx) : D'.InD (ePerm S σ q) ↔ D.InD q := by
  set θ : E → E := fun x ν => x (σ.symm ν) with hθ
  set θi : E → E := fun y μ => y (σ μ) with hθi
  have hθi1 : ∀ x, θi (θ x) = x := fun x => by funext μ; simp [hθ, hθi]
  have hdT : ∀ a b : E, dT S.hℓ (θi a) (θi b) = dT S.hℓ a b := fun a b => by
    refine le_antisymm ((dT_le_iff S.hℓ).2 fun μ => le_dT S.hℓ a b (σ μ)) ((dT_le_iff S.hℓ).2 fun ν => ?_)
    have := le_dT S.hℓ (θi a) (θi b) (σ.symm ν)
    simpa [hθi] using this
  refine InD_transfer D D' θ θi hθi1 hΩ hD q (ePerm S σ q) rfl (Equiv.arrowCongr σ (Equiv.refl _))
    fun ε y => ?_
  have hgc : gc S (ePerm S σ q).1 (ePerm S σ q).2 (Equiv.arrowCongr σ (Equiv.refl _) ε) =
      θ (gc S q.1 q.2 ε) := by
    funext ν; simp [gc, ePerm_apply, hθ, cen, Equiv.arrowCongr_apply]
  simp only [gcube, Set.mem_setOf_eq, hgc]
  rw [← hdT, hθi1]
  rfl

end Gen

variable (S : SeqDom) (σ : Equiv.Perm (Fin 4)) (n mw : ℕ) (hmw : mw ≤ (RetainedUnit.oldSeq S n).mM)
  (hC : WalkLocal.RetainedBaseCells (RetainedUnit.oldSeq S n) mw)
  {hM : 12 ≤ (WalkFamilies.walkSeq S n mw hmw hC).L ^ (WalkFamilies.walkSeq S n mw hmw hC).mM}
  {hR : 12 * (WalkFamilies.walkSeq S n mw hmw hC).L ≤ (WalkFamilies.walkSeq S n mw hmw hC).R}

/-- The walk sequence of the permuted sequence. -/
abbrev walkPerm : SeqDom :=
  WalkFamilies.walkSeq (permSeq S σ) n mw hmw (retainedBaseCells_perm S σ n mw hC)

lemma walkPerm_Ω (i : ℕ) (y : Fin 4 → ℝ) :
    qT (ellT S.L S.mT) y ∈ (walkPerm S σ n mw hmw hC).Ω i ↔
      qT (ellT S.L S.mT) (fun μ => y (σ μ)) ∈ (WalkFamilies.walkSeq S n mw hmw hC).Ω i :=
  mem_oldSeq_permSeq_Ω S σ n i _

/-- **The cubes of `𝒟` of the permuted walk sequence are the permuted cubes of `𝒟`.** -/
theorem walk_inD_perm (q : WalkFamilies.Cube (S := WalkFamilies.walkSeq S n mw hmw hC) hM hR) :
    (toDomainsDirichlet (walkPerm S σ n mw hmw hC) hM hR (Or.inl rfl)).InD (ePerm _ σ q) ↔
      (toDomainsDirichlet (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Or.inl rfl)).InD q :=
  inD_perm _ _ σ (fun i y => walkPerm_Ω S σ n mw hmw hC i y) (fun y => by simp [toDomainsDirichlet]) q

/-- **The partition of unity of the walk cubes is carried by `θ_σ`**: `h_{θ_σ□}(θ_σx) = h_□(x)`. -/
theorem walk_hWDir_perm (q : WalkFamilies.Cube (S := WalkFamilies.walkSeq S n mw hmw hC) hM hR)
    (x : Site (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw hC))) :
    hWDir (walkPerm S σ n mw hmw hC) hM hR (Or.inl rfl) (ePerm _ σ q) (AverageHolo.permSite σ x) =
      hWDir (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Or.inl rfl) q x := by
  have h := pu_perm (toDomainsDirichlet (WalkFamilies.walkSeq S n mw hmw hC) hM hR (Or.inl rfl))
    (toDomainsDirichlet (walkPerm S σ n mw hmw hC) hM hR (Or.inl rfl)) σ
    (fun i y => walkPerm_Ω S σ n mw hmw hC i y) (fun y => by simp [toDomainsDirichlet]) q
    (WalkBridge.lift (WalkFamilies.walkSeq S n mw hmw hC) x)
  exact h

end PermGrid
end CoreLean
