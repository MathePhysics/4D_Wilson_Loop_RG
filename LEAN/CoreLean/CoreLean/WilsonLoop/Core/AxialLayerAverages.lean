module

public import CoreLean.WilsonLoop.Core.AxialAveragesCompare
public import CoreLean.WilsonLoop.Core.AxialSmallTransports
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.LinkAverages

@[expose] public section

/-!
# Two fields in the axial gauge with equal averages on the layers of a sequence of domains

Core, `cor:axial-straight`, as it is used for the data of a chain of minimisers (`lem:chain-far`, "The domain of the third link"; `def:plain-chain`): two gauge fields which are regular and in the axial gauge for a sequence of domains, and have the same averages on the bonds of its layers, have close averages at every bond of `T^{(i)}` with its two blocks in `Ω_i`.

A bond with both ends in `Ω_{i+1}` is followed to its ancestors, up to the last order `J` at which both ends lie in `Ω_J`. There it is a bond of the layer `J`, or it crosses the boundary of `Ω_{J+1}`, and then its parent is a bond of the layer `J + 1`. In the outer block of a crossing bond the axial gauge does not fix the transports of the order `J`, but the two fields agree on the bonds of this block, and so do their transports.

* `exists_bondDeviation_le_of_transport_eq`: two fields of one order with equal transports and close averages.
* `DomainSeq.exists_ancestor`: the blocks of the last order about a bond.
* `DomainSeq.exists_bondDeviation_averages_le_of_layers_eq`: **the averages of the two fields**.
-/

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open CubeGrid

variable {N : ℕ} {G : GaugeGroup N}

/-- The two ends of a bond of `T^{(j)}` differ. -/
theorem Scales.add_unit_ne (S : Scales) (j : ℕ) (x : Site (S.cellNum j)) (μ : Fin 4) : x + unit (S.cellNum j) μ ≠ x := by
  intro h
  have h₀ : unit (S.cellNum j) μ = 0 := by rwa [add_eq_left] at h
  have h₁ : unit (S.cellNum j) μ μ = 0 := congrFun h₀ μ
  have h₂ : 1 < S.cellNum j := S.two_le_cellNum j
  have : Fact (1 < S.cellNum j) := ⟨h₂⟩
  simp [unit] at h₁

/-- The centre of a point of `T^{(j)}`, moved along an equation of points. -/
theorem Scales.centre_mem_of_eq {S : Scales} {j : ℕ} {hj : j ≤ S.k} {Y : Finset (Site S.size)} {x y : Site (S.cellNum j)} (e : x = y) (h : (S.cells j hj).centre x ∈ Y) : (S.cells j hj).centre y ∈ Y := by
  subst e
  exact h

/-- The block of `T^{(j+1)}` with the centre of a point of `T^{(j)}` is the parent of the point. -/
theorem Scales.cubeOf_centre_succ {S : Scales} {j : ℕ} (hj : j ≤ S.k) (hj₁ : j + 1 ≤ S.k) {x : Site (S.cellNum j)} {y : Site (S.cellNum (j + 1))} (h : parent (S.cells j hj) (S.cells (j + 1) hj₁) x = y) : (S.cells (j + 1) hj₁).cubeOf ((S.cells j hj).centre x) = y :=
  (cubeOf_centre_eq_parent (S.cells_side_dvd_cells hj hj₁ j.le_succ) x).trans h

/-- A bond of `T^{(j)}` with both ends in the two blocks of a bond has the same two ends. -/
theorem Scales.ends_of_mem_bondsWithin_bondCells {S : Scales} {j : ℕ} {hj : j ≤ S.k} {c b : Fin 4 × Site (S.cellNum j)} (h : b ∈ S.bondsWithin j hj (S.bondCells hj c)) :
    (b.2 = c.2 ∧ b.2 + unit _ b.1 = c.2 + unit _ c.1) ∨ (b.2 = c.2 + unit _ c.1 ∧ b.2 + unit _ b.1 = c.2) := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 h
  have h₁ := Scales.mem_bondCells.1 h₁
  have h₂ := Scales.mem_bondCells.1 h₂
  have e₁ : (S.cells j hj).cubeOf ((S.cells j hj).centre b.2) = b.2 := CubeGrid.cubeOf_centre (g := S.cells j hj) b.2
  have e₂ : (S.cells j hj).cubeOf ((S.cells j hj).centre (b.2 + unit _ b.1)) = b.2 + unit _ b.1 := CubeGrid.cubeOf_centre (g := S.cells j hj) (b.2 + unit _ b.1)
  have h₁ : b.2 = c.2 ∨ b.2 = c.2 + unit _ c.1 := h₁.imp e₁.symm.trans e₁.symm.trans
  have h₂ : b.2 + unit _ b.1 = c.2 ∨ b.2 + unit _ b.1 = c.2 + unit _ c.1 := h₂.imp e₂.symm.trans e₂.symm.trans
  have hne := S.add_unit_ne j b.2 b.1
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact absurd (h₂.trans h₁.symm) hne
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨h₁, h₂⟩
  · exact absurd (h₂.trans h₁.symm) hne

section Step

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **Two fields with equal transports and close averages are close** (Core, the proof of `lem:old-tests`(ii), "The function `B`", by `lem:axial-smallness`): `exists_bondDeviation_le_of_stepAverage` after the gauge transformation by the transports of the first field, which are those of the second one. -/
theorem exists_bondDeviation_le_of_transport_eq (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ ⦃i : ℕ⦄ (hi : i + 1 ≤ S.k) ⦃R : Finset (Site S.size)⦄, (S.cells (i + 1) hi).IsUnion R → ∀ (V V' : GField G (S.cellNum i)) ⦃α : ℝ⦄, 0 ≤ α → α ≤ c →
      S.PlaqSmallOn i (Nat.le_of_succ_le hi) R (α * ((S.L : ℝ) ^ 2)⁻¹) V → S.PlaqSmallOn i (Nat.le_of_succ_le hi) R (α * ((S.L : ℝ) ^ 2)⁻¹) V' →
      (∀ z, (S.cells i (Nat.le_of_succ_le hi)).centre z ∈ R → (TransportRule.mean S hr hG).transport i hi V z = (TransportRule.mean S hr hG).transport i hi V' z) →
      (∀ b ∈ S.bondsWithin (i + 1) hi R, stepAverage S hr i hi V b.1 b.2 = stepAverage S hr i hi V' b.1 b.2) →
      ∀ b ∈ S.bondsWithin i (Nat.le_of_succ_le hi) R, bondDeviation V V' b ≤ ENNReal.ofReal (118 * √N * α) := by
  obtain ⟨c, hc, H⟩ := exists_bondDeviation_le_of_stepAverage (N := N) (G := G) hr hG
  refine ⟨c, hc, fun S i hi R hR V V' α hα hαc hV hV' ht hd b hb ↦ ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : Site (S.cellNum i) → G.carrier, u = (TransportRule.mean S hr hG).transport i hi V := ⟨_, rfl⟩
  have hu₁ (y : Site (S.cellNum (i + 1))) : u (S.centreChild i hi y) = 1 := by
    rw [hu]
    exact (TransportRule.mean S hr hG).transport_of_blockCentre_eq i hi V _ (Scales.blockCentre_centreChild hi y)
  have hu₂ (z : Site (S.cellNum i)) : u (S.blockCentre i hi z) = 1 := by
    rw [hu]
    exact (TransportRule.mean S hr hG).transport_of_blockCentre_eq i hi V _ (Scales.blockCentre_blockCentre hi z)
  have hone (g : G.carrier) (hg : g = 1) : ‖((g : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 0 := by
    rw [hg]
    simp
  have htr (V₀ : GField G (S.cellNum i)) (z : Site (S.cellNum i)) (h : (TransportRule.mean S hr hG).transport i hi V z = (TransportRule.mean S hr hG).transport i hi V₀ z) : (TransportRule.mean S hr hG).transport i hi (V₀.gauge u) z = 1 := by
    rw [(TransportRule.mean S hr hG).transport_gauge, hu₂, one_mul, hu, h, mul_inv_cancel]
  have key := H RetainedGauge.TransportRule.mean hi hR (V.gauge u) (V'.gauge u) (α := α) (α' := α) (τ := 0) (τ' := 0) hα hαc hα hαc
    (Scales.plaqSmallOn_iff.2 fun p h₁ h₂ ↦ by rw [plaqDev_gauge]; exact Scales.plaqSmallOn_iff.1 hV p h₁ h₂) (Scales.plaqSmallOn_iff.2 fun p h₁ h₂ ↦ by rw [plaqDev_gauge]; exact Scales.plaqSmallOn_iff.1 hV' p h₁ h₂)
    (fun z _ ↦ hone _ (htr V z rfl)) (fun z hz ↦ hone _ (htr V' z (ht z hz)))
    (d := 0) (fun e he ↦ by
      rw [stepAverage_gauge_of_eq_one hr S hi V hu₁, stepAverage_gauge_of_eq_one hr S hi V' hu₁]
      exact ((bondDeviation_congr rfl (hd e he).symm).trans (bondDeviation_self _ _)).le) b hb
  rw [bondDeviation_gauge] at key
  refine key.trans_eq ?_
  rw [add_zero, mul_zero, zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Step

namespace DomainSeq

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT}

/-- **The blocks of the last order about a bond** (Core, `lem:layer-bonds`): the two blocks of a bond of `T^{(i)}` with both ends in `Ω_i` lie in a union `Y ⊆ Ω_J` of blocks of an order `J ≥ i`, such that no bond of `T^{(J)}` in `Y` has both ends in `Ω_{J+1}`. -/
theorem exists_ancestor (D : DomainSeq S e he R) {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) (hb : b ∈ S.bondsWithin i hi (D.Ω i)) :
    ∃ (J : ℕ) (hJ : J ≤ S.k) (Y : Finset (Site S.size)), i ≤ J ∧ (S.cells J hJ).IsUnion Y ∧ S.bondCells hi b ⊆ Y ∧ Y ⊆ D.Ω J ∧ (1 ≤ J ∨ Y ⊆ S.bondCells hi b) ∧ ∀ c ∈ S.bondsWithin J hJ Y, c ∉ S.bondsWithin J hJ (D.Ω (J + 1)) := by
  obtain ⟨d, hd⟩ : ∃ d, d = S.k - i := ⟨_, rfl⟩
  induction d generalizing i with
  | zero =>
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
    refine ⟨i, hi, S.bondCells hi b, le_rfl, S.isUnion_bondCells hi b, subset_rfl, S.bondCells_subset hi (D.isUnion_cells hi) h₁ h₂, .inr subset_rfl, fun c _ h ↦ ?_⟩
    have h₀ : D.Ω (i + 1) = ∅ := D.Ω_eq_empty (i + 1) (by omega)
    rw [h₀] at h
    exact Finset.notMem_empty _ (Scales.mem_bondsWithin.1 h).1
  | succ d ih =>
    by_cases h : b ∈ S.bondsWithin i hi (D.Ω (i + 1))
    swap
    · obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
      refine ⟨i, hi, S.bondCells hi b, le_rfl, S.isUnion_bondCells hi b, subset_rfl, S.bondCells_subset hi (D.isUnion_cells hi) h₁ h₂, .inr subset_rfl, fun c hc hc' ↦ h ?_⟩
      obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hc'
      rcases Scales.ends_of_mem_bondsWithin_bondCells hc with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact Scales.mem_bondsWithin.2 ⟨Scales.centre_mem_of_eq e₁ k₁, Scales.centre_mem_of_eq e₂ k₂⟩
      · exact Scales.mem_bondsWithin.2 ⟨Scales.centre_mem_of_eq e₂ k₂, Scales.centre_mem_of_eq e₁ k₁⟩
    have hi₁ : i + 1 ≤ S.k := by omega
    have hdvd : (S.cells i hi).side ∣ (S.cells (i + 1) hi₁).side := S.cells_side_dvd_cells hi hi₁ i.le_succ
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 h
    obtain ⟨y, hy⟩ : ∃ y : Site (S.cellNum (i + 1)), y = parent (S.cells i hi) (S.cells (i + 1) hi₁) b.2 := ⟨_, rfl⟩
    have hyΩ : (S.cells (i + 1) hi₁).centre y ∈ D.Ω (i + 1) := by
      rw [hy]
      exact ((D.isUnion_cells hi₁).centre_mem_iff_centre_parent_mem hdvd b.2).1 h₁
    have hyΩ' : (S.cells (i + 1) hi₁).centre (parent (S.cells i hi) (S.cells (i + 1) hi₁) (b.2 + unit _ b.1)) ∈ D.Ω (i + 1) :=
      ((D.isUnion_cells hi₁).centre_mem_iff_centre_parent_mem hdvd _).1 h₂
    rcases parent_add_unit hdvd b.2 b.1 with h' | h'
    · -- the bond lies in one block
      have hU : (S.cells (i + 1) hi₁).IsUnion ((S.cells (i + 1) hi₁).unionSites {y}) := CubeGrid.isUnion_unionSites _
      refine ⟨i + 1, hi₁, (S.cells (i + 1) hi₁).unionSites {y}, i.le_succ, hU, S.bondCells_subset hi (hU.of_dvd hdvd) ?_ ?_, fun x hx ↦ ?_, .inl (Nat.succ_pos i), fun c hc _ ↦ ?_⟩
      · exact CubeGrid.mem_unionSites.2 (Finset.mem_singleton.2 (Scales.cubeOf_centre_succ hi hi₁ hy.symm))
      · exact CubeGrid.mem_unionSites.2 (Finset.mem_singleton.2 (Scales.cubeOf_centre_succ hi hi₁ (h'.trans hy.symm)))
      · have e : (S.cells (i + 1) hi₁).cubeOf x = y := Finset.mem_singleton.1 (CubeGrid.mem_unionSites.1 hx)
        exact ((D.isUnion_cells hi₁).mem_iff_centre x).2 (Scales.centre_mem_of_eq e.symm hyΩ)
      · obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hc
        have k₁ := Finset.mem_singleton.1 (CubeGrid.mem_unionSites.1 k₁)
        have k₂ := Finset.mem_singleton.1 (CubeGrid.mem_unionSites.1 k₂)
        have e₁ : (S.cells (i + 1) hi₁).cubeOf ((S.cells (i + 1) hi₁).centre c.2) = c.2 := CubeGrid.cubeOf_centre (g := S.cells (i + 1) hi₁) c.2
        have e₂ : (S.cells (i + 1) hi₁).cubeOf ((S.cells (i + 1) hi₁).centre (c.2 + unit _ c.1)) = c.2 + unit _ c.1 := CubeGrid.cubeOf_centre (g := S.cells (i + 1) hi₁) (c.2 + unit _ c.1)
        exact S.add_unit_ne (i + 1) c.2 c.1 ((e₂.symm.trans k₂).trans (e₁.symm.trans k₁).symm)
    · -- the bond lies in the two blocks of the bond of the next order
      have hq : ((b.1, y) : Fin 4 × Site (S.cellNum (i + 1))) ∈ S.bondsWithin (i + 1) hi₁ (D.Ω (i + 1)) := by
        have e : parent (S.cells i hi) (S.cells (i + 1) hi₁) (b.2 + unit _ b.1) = y + unit (S.cellNum (i + 1)) b.1 := by
          rw [hy]
          exact h'
        exact Scales.mem_bondsWithin.2 ⟨hyΩ, Scales.centre_mem_of_eq e hyΩ'⟩
      have hU : (S.cells i hi).IsUnion (S.bondCells hi₁ (b.1, y)) := (S.isUnion_bondCells hi₁ (b.1, y)).of_dvd hdvd
      have hcell : S.bondCells hi b ⊆ S.bondCells hi₁ (b.1, y) := by
        have e : parent (S.cells i hi) (S.cells (i + 1) hi₁) (b.2 + unit _ b.1) = y + unit (S.cellNum (i + 1)) b.1 := by
          rw [hy]
          exact h'
        exact S.bondCells_subset hi hU (Scales.mem_bondCells.2 (.inl (Scales.cubeOf_centre_succ hi hi₁ hy.symm))) (Scales.mem_bondCells.2 (.inr (Scales.cubeOf_centre_succ hi hi₁ e)))
      obtain ⟨J, hJ, Y, hiJ, hYu, hsub, hYΩ, -, hc⟩ := ih hi₁ (b.1, y) hq (by omega)
      exact ⟨J, hJ, Y, (Nat.le_succ i).trans hiJ, hYu, hcell.trans hsub, hYΩ, .inl ((Nat.succ_pos i).trans_le hiJ), hc⟩

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of two fields in the axial gauge with equal averages on the layers** (Core, `cor:axial-straight`, in the proof of `lem:chain-far`): there are `c > 0` and `A ≥ 1`, depending on `G`, `r_G`, and `L` only, with the following property. Let `W` have the collar of a sequence of domains, let `U` and `U'` have plaquettes of at most `α (a₀/a_j)²` in `W ∩ Ω_j` for all `j`, `α ≤ c`, and trivial transports along the chains of the points of `W`, and let their averages agree at the bonds of the layers in `W`. Then the averages are within `A α` of each other at every bond of `T^{(i)}` with both ends in `Ω_i` and its blocks in `W`. -/
theorem exists_bondDeviation_averages_le_of_layers_eq (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, S.L = L → ∀ {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {W : Finset (Site S.size)}, D.HasCollar W →
      ∀ {U U' : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c → D.PlaqDevLE W α U → D.PlaqDevLE W α U' →
      (∀ x ∈ W, ∀ m < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr U m x = 1) → (∀ x ∈ W, ∀ m < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr U' m x = 1) →
      (∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W → fieldAverage S hr i hi U b.1 b.2 = fieldAverage S hr i hi U' b.1 b.2) →
      ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, S.bondCells hi b ⊆ W → b ∈ S.bondsWithin i hi (D.Ω i) →
        bondDeviation (fieldAverage S hr i hi U) (fieldAverage S hr i hi U') b ≤ ENNReal.ofReal (A * α) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_bondDeviation_le_of_transport_eq (N := N) (G := G) hr hG
  obtain ⟨Cs, hCs, cs, hcs, H₂⟩ := exists_bondDeviation_fieldAverage_le_of_chainStep_eq_one (N := N) (G := G) hr hG
  have hcr : 0 < regAvgUniformConst G r := regAvgUniformConst_pos G hr.pos
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hΛ₀ : 0 ≤ Λ := hΛ ▸ sq_nonneg _
  have hN : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  have hdA : 0 ≤ 236 * √(N : ℝ) * Λ := mul_nonneg (mul_nonneg (by norm_num) hN) hΛ₀
  refine ⟨min cs (min c₁ (regAvgUniformConst G r) / (2 * Λ + 1)), 2 * Cs + 236 * √(N : ℝ) * Λ, lt_min hcs (div_pos (lt_min hc₁ hcr) (by linarith only [hΛ₀])), by linarith only [hCs, hdA], ?_⟩
  intro S hSL e R he D hRM W hW U U' α hα hαc hU hU' hax hax' hlay i hi b hbW hbΩ
  have hαs : α ≤ cs := hαc.trans (min_le_left _ _)
  have hαm : α * (2 * Λ + 1) ≤ min c₁ (regAvgUniformConst G r) := (le_div_iff₀ (by linarith only [hΛ₀])).1 (hαc.trans (min_le_right _ _))
  have hαΛ : 0 ≤ α * Λ := mul_nonneg hα hΛ₀
  have hα₁ : 2 * (α * Λ) ≤ c₁ := by linarith only [hαm.trans (min_le_left _ _), hα]
  have hα₂ : α * Λ ≤ regAvgUniformConst G r := by linarith only [hαm.trans (min_le_right _ _), hα, hαΛ]
  have hΛS : (S.L : ℝ) ^ 2 = Λ := by rw [hSL, hΛ]
  have hsc {x : Site S.size} {m : ℕ} (hx : x ∈ D.Ω m) : m ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x m).1 (D.mem_toDomSeq_Ω.2 hx)
  -- the bonds of the last order
  have htop (J : ℕ) (hJ : J ≤ S.k) (c : Fin 4 × Site (S.cellNum J)) (hcW : S.bondCells hJ c ⊆ W) (hcΩ : c ∈ S.bondsWithin J hJ (D.Ω J)) (hc : c ∉ S.bondsWithin J hJ (D.Ω (J + 1))) :
      bondDeviation (fieldAverage S hr J hJ U) (fieldAverage S hr J hJ U') c ≤ ENNReal.ofReal (236 * √(N : ℝ) * Λ * α) := by
    obtain ⟨hc₁Ω, hc₂Ω⟩ := Scales.mem_bondsWithin.1 hcΩ
    by_cases hcl : c ∈ D.layerBonds J hJ
    · have e₀ : fieldAverage S hr J hJ U c.1 c.2 = fieldAverage S hr J hJ U' c.1 c.2 :=
        hlay J hJ c hcl (Scales.mem_bondsWithin.2 ⟨hcW (S.centre_mem_bondCells_left hJ c), hcW (S.centre_mem_bondCells_right hJ c)⟩)
      rw [bondDeviation_eq_ofReal_norm_sub, e₀, sub_self, norm_zero, ENNReal.ofReal_zero]
      exact zero_le
    -- the bond crosses the boundary of the next domain
    have hmeet : c ∈ S.bondsMeeting J hJ (D.Ω (J + 1)) := by
      by_contra h
      have h := fun h' ↦ h (Scales.mem_bondsMeeting.2 h')
      exact hcl (D.mem_layerBonds.2 ⟨.inl hc₁Ω, fun h' ↦ h (.inl h'), fun h' ↦ h (.inr h')⟩)
    have hJ₁ : J + 1 ≤ S.k := by
      by_contra h
      have h₀ : D.Ω (J + 1) = ∅ := D.Ω_eq_empty (J + 1) (by omega)
      rw [h₀] at hmeet
      rcases Scales.mem_bondsMeeting.1 hmeet with h' | h'
      · exact Finset.notMem_empty _ h'
      · exact Finset.notMem_empty _ h'
    have hdvd : (S.cells J hJ).side ∣ (S.cells (J + 1) hJ₁).side := S.cells_side_dvd_cells hJ hJ₁ J.le_succ
    obtain ⟨q, hq⟩ : ∃ q : Fin 4 × Site (S.cellNum (J + 1)), q = (c.1, parent (S.cells J hJ) (S.cells (J + 1) hJ₁) c.2) := ⟨_, rfl⟩
    have hqm : q ∈ S.bondsMeeting (J + 1) hJ₁ (D.Ω (J + 1)) := hq ▸ Scales.mem_bondsMeeting_succ_parent (hn := hJ₁) (D.isUnion_cells hJ₁) hmeet
    have hqu : (S.cells (J + 1) hJ₁).IsUnion (S.bondCells hJ₁ q) := S.isUnion_bondCells hJ₁ q
    have hqΩ : S.bondCells hJ₁ q ⊆ D.Ω J := D.bondCells_subset_Ω_of_mem_bondsMeeting hRM hJ₁ le_rfl hqm
    have hqW : S.bondCells hJ₁ q ⊆ W := hW.bondCells_subset hRM hJ₁ (Nat.succ_pos J) le_rfl hqm
    have hcq : c ∈ S.bondsWithin J hJ (S.bondCells hJ₁ q) := by
      have e₁ : parent (S.cells J hJ) (S.cells (J + 1) hJ₁) c.2 = q.2 := by rw [hq]
      have e₂ : parent (S.cells J hJ) (S.cells (J + 1) hJ₁) (c.2 + unit _ c.1) = q.2 ∨ parent (S.cells J hJ) (S.cells (J + 1) hJ₁) (c.2 + unit _ c.1) = q.2 + unit (S.cellNum (J + 1)) q.1 := by
        rw [hq]
        exact parent_add_unit hdvd c.2 c.1
      exact Scales.mem_bondsWithin.2 ⟨Scales.mem_bondCells.2 (.inl (Scales.cubeOf_centre_succ hJ hJ₁ e₁)), Scales.mem_bondCells.2 (e₂.imp (Scales.cubeOf_centre_succ hJ hJ₁) (Scales.cubeOf_centre_succ hJ hJ₁))⟩
    have hcells : S.bondCells hJ c ⊆ S.bondCells hJ₁ q := S.bondCells_subset hJ (hqu.of_dvd hdvd) (Scales.mem_bondsWithin.1 hcq).1 (Scales.mem_bondsWithin.1 hcq).2
    have hqn (d : Fin 4 × Site (S.cellNum (J + 1))) (hd : d ∈ S.bondsWithin (J + 1) hJ₁ (S.bondCells hJ₁ q)) : d ∈ D.layerBonds (J + 1) hJ₁ := by
      have hn : q ∉ S.bondsMeeting (J + 1) hJ₁ (D.Ω (J + 2)) := fun h ↦ by
        have h' : S.bondCells hJ c ⊆ D.Ω (J + 1) := hcells.trans (D.bondCells_subset_Ω_of_mem_bondsMeeting hRM hJ₁ (Nat.le_succ (J + 1)) h)
        exact hc (Scales.mem_bondsWithin.2 ⟨h' (S.centre_mem_bondCells_left hJ c), h' (S.centre_mem_bondCells_right hJ c)⟩)
      have hn := fun h' ↦ hn (Scales.mem_bondsMeeting.2 h')
      have hm := Scales.mem_bondsMeeting.1 hqm
      refine D.mem_layerBonds.2 ?_
      rcases Scales.ends_of_mem_bondsWithin_bondCells hd with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · exact ⟨hm.imp (Scales.centre_mem_of_eq e₁.symm) (Scales.centre_mem_of_eq e₂.symm), fun h' ↦ hn (.inl (Scales.centre_mem_of_eq e₁ h')), fun h' ↦ hn (.inr (Scales.centre_mem_of_eq e₂ h'))⟩
      · exact ⟨hm.symm.imp (Scales.centre_mem_of_eq e₁.symm) (Scales.centre_mem_of_eq e₂.symm), fun h' ↦ hn (.inr (Scales.centre_mem_of_eq e₁ h')), fun h' ↦ hn (.inl (Scales.centre_mem_of_eq e₂ h'))⟩
    have hpl (F : GField G S.size) (hF : D.PlaqDevLE W α F) : S.PlaqSmallOn J (Nat.le_of_succ_le hJ₁) (S.bondCells hJ₁ q) (2 * (α * Λ) * ((S.L : ℝ) ^ 2)⁻¹) (fieldAverage S hr J hJ F) := by
      refine Scales.plaqSmallOn_iff.2 fun p _ hp ↦ (plaqDev_fieldAverage_le_two_mul_pow_of_le hr hJ₁ hqu J.le_succ hαΛ hα₂ (fun x ν ρ hx ↦ ?_) p hp).trans_eq ?_
      · refine (hF.plaqDev_le hα hJ (hx.trans (Finset.subset_inter hqW hqΩ))).trans_eq ?_
        rw [← S.spacing_zero_div_succ_sq_mul J, hΛS]
        ring
      · rw [Nat.succ_sub le_rfl, Nat.sub_self, pow_one]
    have key := H₁ hJ₁ hqu (fieldAverage S hr J hJ U) (fieldAverage S hr J hJ U') (α := 2 * (α * Λ)) (mul_nonneg zero_le_two hαΛ) hα₁ (hpl U hU) (hpl U' hU') (fun z hz ↦ ?_) (fun d hd ↦ ?_) c hcq
    · refine key.trans_eq ?_
      congr 1
      ring
    · -- the transports
      obtain ⟨z', hz'⟩ : ∃ z' : Site (S.cellNum J), z' = z := ⟨_, rfl⟩
      subst hz'
      by_cases hzΩ : (S.cells J hJ).centre z' ∈ D.Ω (J + 1)
      · have h₁ := hax _ (hqW hz) J (hsc hzΩ)
        have h₂ := hax' _ (hqW hz) J (hsc hzΩ)
        rw [TransportRule.chainStep_centre_self (TransportRule.mean S hr hG) hr _ hJ₁ z'] at h₁ h₂
        exact h₁.trans h₂.symm
      · have hpz (w : Site (S.cellNum J)) (hw : parent (S.cells J hJ) (S.cells (J + 1) hJ₁) w = parent (S.cells J hJ) (S.cells (J + 1) hJ₁) z') : (S.cells J hJ).centre w ∈ S.bondCells hJ₁ q ∧ (S.cells J hJ).centre w ∉ D.Ω (J + 1) := by
          refine ⟨?_, fun h ↦ hzΩ ?_⟩
          · exact (hqu.centre_mem_iff_centre_parent_mem hdvd w).2 (Scales.centre_mem_of_eq hw.symm ((hqu.centre_mem_iff_centre_parent_mem hdvd z').1 hz))
          · exact ((D.isUnion_cells hJ₁).centre_mem_iff_centre_parent_mem hdvd z').2 (Scales.centre_mem_of_eq hw (((D.isUnion_cells hJ₁).centre_mem_iff_centre_parent_mem hdvd w).1 h))
        refine (TransportRule.mean S hr hG).transport_congr J hJ₁ _ _ z' ((Scales.eqOnBlock_iff hJ₁).2 fun μ w hw hw' ↦ ?_)
        obtain ⟨k₁, k₂⟩ := hpz w hw
        obtain ⟨k₁', k₂'⟩ := hpz (w + unit _ μ) hw'
        exact hlay J hJ (μ, w) (D.mem_layerBonds.2 ⟨.inl (hqΩ k₁), k₂, k₂'⟩) (Scales.mem_bondsWithin.2 ⟨hqW k₁, hqW k₁'⟩)
    · -- the averages of the next order
      rw [← fieldAverage_succ_eq_stepAverage, ← fieldAverage_succ_eq_stepAverage]
      exact hlay (J + 1) hJ₁ d (hqn d hd) (Scales.bondsWithin_mono hqW hd)
  -- the lower orders
  obtain ⟨J, hJ, Y, hiJ, hYu, hbY, hYΩ, hY, hlast⟩ := D.exists_ancestor hi b hbΩ
  have hYW : Y ⊆ W := by
    rcases hY with h | h
    · intro x hx
      refine hW x x (D.Ω_anti h (hYΩ hx)) ?_
      rw [Blocks.dinf_self]
      exact Nat.zero_le _
    · exact h.trans hbW
  have key := H₂ RetainedGauge.TransportRule.mean hJ hYu U U' (α := α) (α' := α) hα hαs hα hαs (fun x ν ρ hx ↦ hU.plaqDev_le hα hJ (hx.trans (Finset.subset_inter hYW hYΩ))) (fun x ν ρ hx ↦ hU'.plaqDev_le hα hJ (hx.trans (Finset.subset_inter hYW hYΩ)))
    (fun x hx n hn ↦ hax x (hYW hx) n (hn.trans_le (hsc (hYΩ hx)))) (fun x hx n hn ↦ hax' x (hYW hx) n (hn.trans_le (hsc (hYΩ hx)))) (d := ENNReal.ofReal (236 * √(N : ℝ) * Λ * α))
    (fun c hc ↦ by
      obtain ⟨k₁, k₂⟩ := mem_bondsIn.1 hc
      have k₁ := CubeGrid.mem_pointsIn.1 k₁
      have k₂ := CubeGrid.mem_pointsIn.1 k₂
      have hcY : c ∈ S.bondsWithin J hJ Y := Scales.mem_bondsWithin.2 ⟨k₁, k₂⟩
      exact htop J hJ c ((S.bondCells_subset hJ hYu k₁ k₂).trans hYW) (Scales.bondsWithin_mono hYΩ hcY) (hlast c hcY))
    hiJ b (hbY (S.centre_mem_bondCells_left hi b)) (hbY (S.centre_mem_bondCells_right hi b))
  refine key.trans_eq ?_
  have hCα : 0 ≤ Cs * α := mul_nonneg (zero_le_one.trans hCs) hα
  have hdα : 0 ≤ 236 * √(N : ℝ) * Λ * α := mul_nonneg hdA hα
  rw [← ENNReal.ofReal_add hCα hdα, ← ENNReal.ofReal_add (add_nonneg hCα hdα) hCα]
  congr 1
  ring

end DomainSeq

end CoreLean.WilsonLoop

end
