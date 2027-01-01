module

public import CoreLean.WilsonLoop.Core.ChainLocality
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.JacobianLevelLocality

/-!
# Averages which are trivial on the layers of a sequence

Core, `prop:chain-identities`(iii), and `eq:third-constraint`, "The averages of `𝖢₂`": if the averages of a configuration with values in `GL_N(ℂ)` are `1` on the bonds of the layers of a sequence of domains in a region, then the average of every order `i` is `1` at the bonds in the region which have
no end in the domain `Ω_{i+1}`. The average of the order `i + 1` at a bond is the average of that of the order `i` on the bonds between the blocks of its ends; if the bond has no end in `Ω_{i+1}`, then these blocks do not meet `Ω_{i+1}`.

## Main statement

* `Scales.complexAverages_eq_one_of_layerBonds`.

## References

* Core, `prop:chain-identities`(iii), `eq:third-constraint`, `lem:average`(ii).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open MultiscaleAverages

variable {N : ℕ}

/-- **The averages between the layers are trivial** (Core, `prop:chain-identities`(iii), the induction over the orders): let `Y` be a union of cells of the order `h`, and let the averages of `U` be `1` on the bonds in `Y` of the layers `j ≤ h` of a sequence of domains. Then for `i ≤ h` the average of the order `i` is `1` on
the bonds in `Y` with no end in `Ω_{i+1}`. -/
theorem Scales.complexAverages_eq_one_of_layerBonds {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) {h : ℕ} (hh : h ≤ S.k) {Y : Finset (Site S.size)} (hY : (S.cells h hh).IsUnion Y) {U : Config N S.size}
    (hdata : ∀ j (hj : j ≤ S.k), j ≤ h → ∀ b ∈ D.layerBonds j hj, b ∈ S.bondsWithin j hj Y → S.complexAverages U j b.1 b.2 = 1) :
    ∀ i (hi : i ≤ S.k), i ≤ h → ∀ b ∈ S.bondsWithin i hi Y, b ∉ S.bondsMeeting i hi (D.Ω (i + 1)) → S.complexAverages U i b.1 b.2 = 1 := by
  intro i
  induction i with
  | zero =>
    intro hi hih b hb hbΩ
    refine hdata 0 hi hih b ?_ hb
    rw [D.layerBonds_eq_sdiff, mem_sdiff]
    exact ⟨Scales.mem_bondsMeeting.2 (.inl (D.Ω_zero ▸ mem_univ _)), hbΩ⟩
  | succ i ih =>
    intro hi hih b hb hbΩ
    by_cases hbi : b ∈ S.bondsMeeting (i + 1) hi (D.Ω (i + 1))
    · exact hdata (i + 1) hi hih b (by rw [D.layerBonds_eq_sdiff, mem_sdiff]; exact ⟨hbi, hbΩ⟩) hb
    have hi' : i ≤ S.k := by omega
    obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hb
    have hcells : S.bondCells hi b ⊆ Y := S.bondCells_subset hi (hY.of_dvd (S.cells_side_dvd_cells hi hh hih)) hb₁ hb₂
    have hmiss (x : Site S.size) (hx : x ∈ S.bondCells hi b) : x ∉ D.Ω (i + 1) := fun hxΩ ↦ by
      have hc := ((D.isUnion_cells hi).centre_mem_iff _).2 (D.isUnion_cells hi x hxΩ)
      refine hbi (Scales.mem_bondsMeeting.2 ?_)
      rcases Scales.mem_bondCells.1 hx with h | h
      exacts [.inl (h ▸ hc), .inr (h ▸ hc)]
    have hcone := S.isBlockCone_bondsInCone hi (S.isUnion_bondCells hi b) i i.lt_succ_self b.1 (b.2.cast (Scales.cellNum_eq_nn hi)) (fun _ ↦ by
      rw [Site.cast_cast, Site.cast_rfl]
      exact ⟨S.centre_mem_bondCells_left hi b, S.centre_mem_bondCells_right hi b⟩)
    -- the average of the trivial configuration
    have hone : S.complexAverage (i + 1) hi (1 : Config N S.size) b.1 b.2 = 1 := congrFun₂ (Scales.complexAverage_one (N := N) hi) b.1 b.2
    rw [Scales.complexAverages_of_le _ hi, ← hone]
    obtain ⟨V, hV⟩ : ∃ V : Config N S.size → Config N (nn S.blockRadius S.mT S.k i), V = fun U ↦ Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) (U.cast S.size_eq_nn) i := ⟨_, rfl⟩
    have hMcfg (U : Config N S.size) : S.complexAverage (i + 1) hi U b.1 b.2 = Mcfg S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) i (V U) b.1 (b.2.cast (Scales.cellNum_eq_nn hi)) := by
      rw [hV]
      rfl
    have hVa (U : Config N S.size) (σ : Fin 4) (z : Site (S.cellNum i)) : V U σ (z.cast (Scales.cellNum_eq_nn hi')) = S.complexAverage i hi' U σ z := by
      rw [hV]
      rfl
    rw [hMcfg, hMcfg]
    refine Mcfg_apply_congr (show i < S.k by omega) _ _ (V := V U) (V' := V 1) b.1 (b.2.cast (Scales.cellNum_eq_nn hi)) fun σ w hw hw' ↦ ?_
    have ew := nn_succ S.blockRadius S.mT S.k i (by omega)
    obtain ⟨z, hz⟩ : ∃ z : Site (S.cellNum i), z = (w.cast ew.symm).cast (Scales.cellNum_eq_nn hi').symm := ⟨_, rfl⟩
    have hwz : w = (z.cast (Scales.cellNum_eq_nn hi')).cast ew := by rw [hz]; simp
    obtain ⟨hz₁, hz₂⟩ := hcone σ w hw hw' i.le_succ
    rw [← hz] at hz₁ hz₂
    have h₁ := ih hi' (by omega) (σ, z) (Scales.mem_bondsWithin.2 ⟨hcells hz₁, hcells hz₂⟩) fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hmiss _ hz₁) (hmiss _ hz₂)
    rw [Scales.complexAverages_of_le _ hi'] at h₁
    have h₂ : S.complexAverage i hi' (1 : Config N S.size) σ z = 1 := congrFun₂ (Scales.complexAverage_one (N := N) hi') σ z
    rw [hwz, Config.cast_apply_cast, Config.cast_apply_cast, hVa, hVa]
    exact h₁.trans h₂.symm

end CoreLean.WilsonLoop

end
