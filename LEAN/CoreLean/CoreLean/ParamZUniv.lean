module

public import CoreLean.BlockInverseIV
public import CoreLean.ParamZ
public import CoreLean.ParamOne

@[expose] public section

/-! # `lem:remainder-local`(i), RL3-1: the set `Z(σ₀)` of all the cubes

The proof of `lem:remainder-local`(i) takes the expansion of `eq:parameter-localisation` at `s = (1, …, 1)`, with `σ₀` the
cells of `π_n` not contained in the centre: then `Y(σ₀)` is the torus, and `Z(σ₀)`, the union of the cubes `□̃⁴` of the
cubes `□ ∈ 𝒟(Ω_D)` with `□̃⁹ ⊆ Y(σ₀)`, contains every fine site of the Dirichlet domain `Ω_D`, since every such site lies in
`□̃⁰` of a cube `□ ∈ 𝒟(Ω_D)` (a cube whose function `h_□` does not vanish there, `Σ_□h_□² = 1` on `Ω_D`).
* `exists_inD_enl0`: every fine site of `Ω_D` lies in `□̃⁰` of a cube of `𝒟(Ω_D)`;
* `YSigma_all`: `Y(σ₀) = T^{(0)}`;
* `ef_mem_ZSigma_all`, `ZSigma_all_rows`: every fine site of `Ω_D` and the first end of every layer bond of `Ω_D` lie in
  `Z(σ₀)`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Torus" => Tor (ellT S.L S.mT)

/-- **Every fine site of `Ω_D` lies in `□̃⁰` of a cube `□ ∈ 𝒟(Ω_D)`**: a cube whose function `h_□` does not vanish at the
site, by `Σ_□h_□² = 1` on `Ω_D`. -/
theorem exists_inD_enl0 {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (x : Site (SequenceAverages.N0 S))
    (hxD : S.ef x ∈ ΩD) : ∃ q : Cube S hM hR, (toDomainsDirichlet S hM hR hD).InD q ∧ x ∈ enl q 0 := by
  classical
  by_contra h
  push Not at h
  have h1 := hWDir_sum_D hD hxD
  rw [Finset.sum_eq_zero fun q _ => by rw [hWDir_zero_of_not_mem0 hD (h q.1 q.2), zero_pow two_ne_zero]] at h1
  exact zero_ne_one h1

/-- **`Y(σ₀) = T^{(0)}`**: the cells of `π_n` cover the torus, and a cell not contained in the centre is a cell of
`σ₀`. -/
theorem YSigma_all (m n : ℕ) (Yc : Set Torus) :
    YSigma (S := S) m n Yc (paramCubes (S := S) m n Yc) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  obtain ⟨y, hy, hxy⟩ := cells_cover (RetainedSmallField.gridSide_pos S m n) (S.ef x)
  by_cases hY : cell (piSide (S := S) m n) y ⊆ Yc
  · exact Or.inl (hY hxy)
  · exact Or.inr (Set.mem_biUnion ⟨hy, hY⟩ hxy)

/-- **Every fine site of `Ω_D` lies in `Z(σ₀)`.** -/
theorem ef_mem_ZSigma_all {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (m n : ℕ) (Yc : Set Torus)
    (x : Site (SequenceAverages.N0 S)) (hxD : S.ef x ∈ ΩD) :
    S.ef x ∈ ZSigma hD m n Yc (paramCubes (S := S) m n Yc) := by
  obtain ⟨q, hq, hx⟩ := exists_inD_enl0 hD x hxD
  refine ⟨q, hq, ?_, x, CoreLean.WalkFamilies.enl_mono q (by norm_num) hx, rfl⟩
  rw [YSigma_all]
  exact Set.subset_univ _

/-- `S.ef⁻¹' Z(σ₀)` contains the fine sites of `Ω_D`. -/
theorem ef_preimage_ZSigma_all {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (m n : ℕ) (Yc : Set Torus) :
    S.ef ⁻¹' ΩD ⊆ S.ef ⁻¹' ZSigma hD m n Yc (paramCubes (S := S) m n Yc) :=
  fun x hx => ef_mem_ZSigma_all hD m n Yc x hx

/-- **The first end of every layer bond of `Ω_D` lies in `Z(σ₀)`.** -/
theorem ZSigma_all_rows {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) (m n : ℕ) (Yc : Set Torus)
    (c : LBond S) (hc : c ∈ BlockFormDirichlet.retainedLayerBonds S ΩD) :
    c.1.2.1 ∈ ZSigma hD m n Yc (paramCubes (S := S) m n Yc) := by
  have hx := BlockFormDirichlet.LayerBump.ef_initialFine S c
  rw [← hx]
  exact ef_mem_ZSigma_all hD m n Yc _ (by rw [hx]; exact hc.1)

end WalkFamilies
end CoreLean
