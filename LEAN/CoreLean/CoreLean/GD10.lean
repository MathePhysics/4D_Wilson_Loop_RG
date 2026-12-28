module

public import CoreLean.GD9

@[expose] public section

/-! # `lem:g-walks`: the restriction `1_{Y^h_□}` as a family of one cube

BALABAN_CORE.tex, proof of `lem:g-walks`, (G10), (G11) (l. 9982): the products `χDG'_ωQ'^* · (1 - χ)𝒞 · Q'G'_{ω'} ·
1_{Y^h_□} · 𝒢_□` contain no factor of one cube among the factors of `0`-forms, while their restrictions depend on the cube
`□` of `𝒢_□`. The restriction `1_{Y(□)}` to the blocks of a set `Y(□)` of points of `𝐁` whose blocks lie in `□̃^{r+4}` is
itself a family of one cube: it is constant in the configuration, commutes with the adjoint action, and has the block
bound `(1, 0, δ)` in `□̃^{r+4}` (the block norm of sources of `1_{Y}f` at `y` is that of `f` or `0`, and the term `y' = y`
of the sum has the weight `e^{-δ d(y, y)} = 1`). It carries the cube of the product.
* `ind_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {RW : ℕ}

/-- **The restriction `1_{Y(□)}` is a family of one cube** with the constants `(1, 0, δ)` and the walks `((□, r))`. -/
theorem ind_family {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] (G : GaugeGroup N) (r : ℕ)
    (hr : r ≤ RW) (cw δ : ℝ) (hδ : 0 < δ) (Y : Cube S hM hR → Set (Bp S))
    (hY : ∀ q y, y ∈ Y q → (blockOf y : Set Fine) ⊆ enl q (r + 4)) :
    ∃ ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW,
      (∀ q, (ω q).cubes = [(q.1, r)]) ∧
      IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind (Qw (hM := hM) (hR := hR) (N := N) G cw) 1 0 δ ω
        (fun _ => 1)
        (fun q => oneCubeG hD (fun q _ _ => ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))) :
          (Fine → Mat) →ₗ[ℂ] (Fine → Mat))) q.1) := by
  have hsub : ∀ q x, x ∈ (⋃ y ∈ Y q, (blockOf y : Set Fine)) → x ∈ enl q (r + 4) := by
    intro q x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact hY q y hy hxy
  have hbb : ∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (Φ : Quad S N),
      Φ ∈ QSmall G cw 9 q →
      HasBlockBound (sourceKind (N := N) (S := S)) sourceKind Φ.U
        (((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))) : (Fine → Mat) →ₗ[ℂ] (Fine → Mat)))
        (enl q (r + 4)) 1 0 δ := by
    intro q _ Φ _
    refine ⟨fun f => ?_, fun f y hy => ?_, fun f y hy => ?_⟩
    · show restCLM S N _ f = restCLM S N _ ((sourceKind (N := N) (S := S)).rest (enl q (r + 4)) f)
      rw [restCLM_eq, restCLM_eq]
      funext x
      show (if x ∈ (⋃ y ∈ Y q, (blockOf y : Set Fine)) then f x else 0) =
        (if x ∈ (⋃ y ∈ Y q, (blockOf y : Set Fine)) then (if x ∈ enl q (r + 4) then f x else 0) else 0)
      by_cases hA : x ∈ (⋃ y ∈ Y q, (blockOf y : Set Fine))
      · rw [if_pos hA, if_pos hA, if_pos (hsub q x hA)]
      · rw [if_neg hA, if_neg hA]
    · show (sourceKind (N := N) (S := S)).blk Φ.U (restCLM S N _ f) y = 0
      rw [restCLM_eq, source_restrictsBlocks]
      rw [if_neg]
      intro hyY
      exact hy (hY q y hyY (self_mem_blockOf y))
    · show (sourceKind (N := N) (S := S)).blk Φ.U (restCLM S N _ f) y ≤ _
      rw [restCLM_eq, source_restrictsBlocks]
      have hle : (if y ∈ Y q then (sourceKind (N := N) (S := S)).blk Φ.U f y else 0) ≤
          (sourceKind (N := N) (S := S)).blk Φ.U f y := by
        split_ifs
        · exact le_refl _
        · exact sourceKind_nonneg _ _ _
      refine hle.trans ?_
      rw [one_mul, zpow_zero, one_mul]
      have hmem : y ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl q (r + 4)) := by simp [hy]
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y' : Bp S =>
        Real.exp (-(δ * S.dF y.1 y'.1)) * (sourceKind (N := N) (S := S)).blk Φ.U f y')
        (fun y' _ => mul_nonneg (Real.exp_pos _).le (sourceKind_nonneg _ _ _)) hmem)
      simp [S.dF_self]
  obtain ⟨ω, hc, hF, -⟩ := one_cube_family_gen (RW := RW) G r hr sourceKind sourceKind cw 1 0 δ zero_le_one hδ
    sourceKind_nonneg (fun U X => hb_zero _ _ source_zero sourceKind_nonneg zero_le_one 0 δ U X)
    (fun u => source_act_zero u)
    (fun q _ _ => ((restCLM S N (⋃ y ∈ Y q, (blockOf y : Set Fine))) : (Fine → Mat) →ₗ[ℂ] (Fine → Mat)))
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => analyticAt_const)
    (fun q _ Φ u _ _ _ f => by
      show restCLM S N _ ((sourceKind (N := N) (S := S)).act u f) =
        (sourceKind (N := N) (S := S)).act u (restCLM S N _ f)
      rw [restCLM_eq, restCLM_eq]
      exact source_rest_act _ _ _)
    hbb
  exact ⟨ω, hc, hF⟩

end WalkFamilies
end CoreLean

end
