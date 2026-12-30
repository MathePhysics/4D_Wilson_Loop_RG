module

public import CoreLean.WilsonLoop.Core.ComponentCubes
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.SummedFactors

/-!
# The old regions of seeds with one component

Core (`BALABAN_CORE.tex`), `lem:operation-seeds`(iii). The sum in `prop:summed-factors`
fixes the region at the old order. For a fixed component at the new order we allow all
the old boxes in it. This costs at most `100^8 (100 L^(n-h))^4`.
-/

@[expose] public section

open Finset
open scoped Classical ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label

variable {C : CubeSystem} {j n : ℕ}

/-- Possible old regions in the set `S` of sites of a component, according to
`def:treated-components`(ii). -/
def CubeSystem.seedOldRegions (C : CubeSystem) (j : ℕ) (hj : j ≤ C.k) (S : Finset (Site C.size)) :
    Finset (Finset (C.r j hj).Idx) :=
  univ.filter fun U ↦ U.Nonempty ∧ IsBox U ∧ IsSmall 100 U ∧ (C.r j hj).unionSites U ⊆ S

/-- **Counting the old boxes in a component** (Core, `lem:operation-seeds`(iii)).
Choose a cube of the old grid in the component, then a box through that cube. -/
theorem CubeSystem.card_seedOldRegions_le {S : Finset (Site C.size)} (hS : C.InCube n 100 S)
    (hjn : j ≤ n) (hn : n ≤ C.k) :
    #(C.seedOldRegions j (hjn.trans hn) S) ≤ (100 * C.L ^ (n - j)) ^ 4 * 100 ^ 8 := by
  obtain ⟨_, b, hb⟩ := hS
  let g := C.r j (hjn.trans hn)
  let G := C.r n hn
  let B := box b fun _ ↦ 100
  have hd : g.side ∣ G.side := C.r_side_dvd_r_of_le hjn hn
  have hcard : #(refine g G B) ≤ (100 * C.L ^ (n - j)) ^ 4 := by
    have he : G.side / g.side ≤ C.L ^ (n - j) := by
      refine Nat.div_le_of_le_mul ?_
      unfold G g
      rw [C.r_side, C.r_side, mul_assoc (C.M * C.R j), ← pow_add, Nat.add_sub_of_le hjn]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (C.R_anti hjn hn))
    have hsmall : IsSmall 100 B := isSmall_iff_exists_subset_box.2 ⟨b, Subset.rfl⟩
    rw [card_refine hd, mul_pow]
    exact Nat.mul_le_mul hsmall.card_le (Nat.pow_le_pow_left he _)
  let boxes := fun Q : g.Idx ↦ univ.filter fun U : Finset g.Idx ↦
    IsBox U ∧ IsSmall 100 U ∧ Q ∈ U
  have hboxes : ∀ Q : g.Idx, #(boxes Q) ≤ 100 ^ 8 := by
    intro Q
    have h := card_isBox_isSmall_mem_enlargeIter_le (g := g) (G := g) 100 0 Q
    simpa only [boxes, mem_refine, parent_self, enlargeIter_zero, mul_zero, add_zero] using h
  refine (card_le_card (t := (refine g G B).biUnion boxes) ?_).trans
    ((card_biUnion_le_card_mul _ _ _ (fun Q _ ↦ hboxes Q)).trans (Nat.mul_le_mul_right _ hcard))
  intro U hU
  obtain ⟨-, ⟨Q, hQ⟩, hbox, hsmall, hsub⟩ := mem_filter.1 hU
  have hUB : U ⊆ refine g G B := unionSites_subset_unionSites.1
    ((hsub.trans hb).trans_eq (unionSites_refine hd B).symm)
  exact mem_biUnion.2 ⟨Q, hUB hQ, mem_filter.2 ⟨mem_univ _, hbox, hsmall, hQ⟩⟩

namespace StepFrame.Run

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {Φ : StepFrame C G}
  {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {ν : LumpedNumbers} {K : StepConsts G}
  {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData}
  {hk : n < C.k} {𝓡 : Φ.Run op hL ν K n hk.le} {ϱ : IndexedDensity C G (n + 1) hk}

/-- Every seed in a fresh term gives one of the boxes counted in `seedOldRegions`
(Core, `lem:operation-seeds`(iii)). -/
theorem mem_seedOldRegions (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (hnext : 𝓡.IsNext hk ϱ) {i : ϱ.density.Index} {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ ϱ.oldComponents (op (n + 1)) i) :
    let j := (op (n + 1)).oldOrder (n + 1)
    let S := (C.pi (n + 1) hk).unionSites X
    ∃ hj : j ≤ n, ∃ U ∈ C.seedOldRegions j (hj.trans hk.le) S,
      (C.r j (hj.trans hk.le)).unionSites U = (ϱ.density.term i).label.Z j ∩ S := by
  intro j S
  obtain ⟨l, hl, hi⟩ := exists_isLineage hnext i
  obtain ⟨hj, ⟨Y, hY, -⟩, -⟩ := (hasFreshFactors hΦ 𝓡 hnext).old l i hl hi X hX
  have hun := isUnion_r_of_mem_largeComponents
    ((𝓡.after _ hj).density.term (l _ hj)).formation.confinedRelics.isUnion_r_Z_self Y.2
  have hU := hun.unionSites_inner
  rw [hY] at hU
  have hs := mem_smallOldComponents.1 (mem_filter.1 hX).1
  have hjn : j ≤ n + 1 := Nat.le_succ_of_le hj
  refine ⟨hj, _, mem_filter.2 ⟨mem_univ _, ?_, ?_, ?_, hU.trans_subset inter_subset_right⟩, hU⟩
  · obtain ⟨c, hc⟩ := nonempty_of_mem_largeComponents Y.2
    have hx : (C.pi _ (hj.trans hk.le)).centre c ∈ (C.pi _ (hj.trans hk.le)).unionSites Y.1 :=
      mem_unionSites.2 (by rwa [cubeOf_centre])
    rw [hY, ← hU] at hx
    exact ⟨_, mem_unionSites.1 hx⟩
  · apply isBox_of_isBox_unionSites
    rw [hU]
    exact hs.isBox_inter j le_rfl hjn
  · obtain ⟨_, b, hb⟩ := hs.inCube_inter j le_rfl hjn
    exact isSmall_iff_exists_subset_box.2 ⟨b, unionSites_subset_unionSites.1 (hU.trans_subset hb)⟩

/-- **The sum over all old boxes in a fixed component** (Core, `lem:operation-seeds`(iii)).
The product is over the components of the old term, as in `prop:summed-factors`. -/
theorem sum_seedOldRegions_le (hΦ : Φ.IsSummedSystem op hL ν K heM₁ E₁ β' 𝔠)
    (𝓡 : Φ.Run op hL ν K n hk.le) (hj : j ≤ n) {S : Finset (Site C.size)}
    (hS : C.InCube (n + 1) 100 S) :
    ∑ U ∈ C.seedOldRegions j (hj.trans hk.le) S,
      ∑' l : {l // ((𝓡.after j hj).density.term l).label.Z j = (C.r j (hj.trans hk.le)).unionSites U},
        ∏ Y : ((𝓡.after j hj).density.term l.1).label.largeComponents,
          Φ.factor op K heM₁ E₁ β' ((𝓡.after j hj).formed l.1) Y ≤
      ((100 * C.L ^ (n + 1 - j)) ^ 4 * 100 ^ 8 : ℝ≥0∞) *
        ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s (n + 1))) := by
  refine (sum_le_sum (g := fun _ ↦ ENNReal.ofReal (Real.exp (-𝔠.reserve Φ.s (n + 1))))
    (fun U hU ↦ (tsum_prod_factor_le hΦ 𝓡 j hj (mem_filter.1 hU).2.1).trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
        (neg_le_neg (hΦ.reserve_anti j _ (Nat.le_succ_of_le hj) hk)))))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard := CubeSystem.card_seedOldRegions_le hS (Nat.le_succ_of_le hj) hk
  exact mul_le_mul' (by exact_mod_cast hcard) le_rfl

end StepFrame.Run

end CoreLean.WilsonLoop

end
