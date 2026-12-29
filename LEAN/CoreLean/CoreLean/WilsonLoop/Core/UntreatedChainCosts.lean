module

public import CoreLean.WilsonLoop.Core.OperationUntreatedCosts
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The costs of an old component along its chain

The Lean form of step (5) of the proof of `lem:untreated-factor` (Core, `BALABAN_CORE.tex`) for the costs `𝖪`, `𝖡`, `𝖤` of the relative factor: an operation which does not treat an old component does not
change them, and a step adds a multiple of the number of the cubes of the component, at most `100⁴`.

* `StepFrame.UntreatedChain.costs_le`: the costs of the component of a term against those of the old region.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

namespace StepFrame.UntreatedChain

variable {Φ : StepFrame C G} {hL : 28 ≤ C.L} {K : StepConsts G} {S : Finset (Site C.size)} {h : ℕ} {t₀ : FormedTerm C G h} {j : ℕ} {t : FormedTerm C G j} {b : t.1.Field → t₀.1.Field}

/-- **The costs of an old component along its chain** (Core, the proof of `lem:untreated-factor`, step (5)), with the bounds `bn m` of the numbers of the steps. -/
theorem costs_le (hc : Φ.UntreatedChain hL K S t₀ t b) {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hSX : S = (C.pi n ℓ.ord_le).unionSites X) (hh : P.oldOrder n ≤ h) (hjn : j ≤ n) (hext : ℓ.ExtendsIn t.1.label ((C.pi n ℓ.ord_le).unionSites X))
    {op : ℕ → ROperationParams} {E₁ β' CE : ℝ} {bn : ℕ → ℝ} (hB₀ : 0 ≤ Φ.c.B₀) (hE₁ : 0 ≤ E₁)
    (hcoef : ∀ i ≤ n, 0 ≤ 1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (C.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 i, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE)
    (hb0 : ∀ m, h ≤ m → m < n → 0 ≤ bn m) (hb : ∀ m (hm : m < C.k), h ≤ m → m < n → ∀ (q : (C.s (m + 1) hm).Idx) (Ω' Λ' : Finset (Site C.size)),
      |stepNumber Φ.c Φ.s.g K.𝔫.F.γr hm q Ω' Λ' - stepNumber Φ.c Φ.s.g K.𝔫.F.γr hm q univ univ| ≤ bn m * #((C.cells (m + 1) hm).pointsIn ((C.s (m + 1) hm).sites q)))
    (Y : t.1.label.largeComponents) (hY : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X)
    (Y₀ : t₀.1.label.largeComponents) (hY₀ : (C.pi h t₀.1.label.ord_le).unionSites Y₀.1 = ℓ.Z h ∩ (C.pi n ℓ.ord_le).unionSites X) :
    t.1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi j t.1.label.ord_le).unionSites Y.1) + t.1.boundaryCost Φ.c ((C.pi j t.1.label.ord_le).unionSites Y.1) +
        t.1.cellCost Φ.c ((C.pi j t.1.label.ord_le).unionSites Y.1) E₁ β' Φ.s.ĝ ≤
      t₀.1.numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi h t₀.1.label.ord_le).unionSites Y₀.1) + t₀.1.boundaryCost Φ.c ((C.pi h t₀.1.label.ord_le).unionSites Y₀.1) +
          t₀.1.cellCost Φ.c ((C.pi h t₀.1.label.ord_le).unionSites Y₀.1) E₁ β' Φ.s.ĝ +
        ∑ m ∈ Ico h j, (81 * bn m + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((C.L * (C.M * C.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 := by
  subst hSX
  induction hc with
  | refl =>
    obtain rfl : Y = Y₀ := Subtype.ext ((C.pi h t₀.1.label.ord_le).unionSites_injective (hY.trans hY₀.symm))
    simp
  | @step j t b hk Dc p d a' ht hc ih =>
    have := d.isWide
    have hhj := hc.le
    have hext' : ℓ.ExtendsIn (stepLabel d.T p.region p.R p.newΛ) ((C.pi n ℓ.ord_le).unionSites X) := hext
    obtain ⟨Z, hZ, huniq, -, -, hcard⟩ := hX.exists_oldIn d.isRegionStep.newΛ_eq (hh.trans hhj) hjn hext' Y hY
    have h1 := d.costs_formed_le (op := op) hB₀ hE₁ (fun i hi ↦ hcoef i (hi.trans hjn)) (hb0 j hhj hjn) (hb j hk hhj hjn) a' Y
    rw [Fintype.sum_eq_single Z fun Z' hZ' ↦ absurd (huniq Z') hZ'] at h1
    have h2 := ih (Nat.le_of_succ_le hjn) hext'.of_step Z.1 hZ
    have hc0 : 0 ≤ (81 * bn j + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((C.L * (C.M * C.R (j + 1)) : ℕ) : ℝ) ^ 4 := by
      have h3 := PolymerGrid.D7_pos.le
      have h4 := hb0 j hhj hjn
      have h5 := (hcoef 0 (Nat.zero_le _)).1.trans (hcoef 0 (Nat.zero_le _)).2
      positivity
    have h3 := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hcard) hc0
    push_cast at h2 h3 h1 ⊢
    rw [sum_Ico_succ_top hhj]
    refine h1.trans ?_
    linarith only [h2, h3]
  | @operation j t b Dc P' s D r ρ w F hF 𝒜 S' hS' ht hrel hρ hS h8 hw hkept hc ih =>
    have hext' : ℓ.ExtendsIn (t.1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL j)) ((C.pi n ℓ.ord_le).unionSites X) := hext
    have hYm : Y.1 ∈ t.1.label.largeComponents := ((Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL j)).1 Y.2).1
    have hYs : (C.pi j t.1.label.ord_le).unionSites Y.1 = ℓ.Z j ∩ (C.pi n ℓ.ord_le).unionSites X := hY
    have hYt : Y.1 ∉ ρ.treated := fun h1 ↦ by
      obtain ⟨c, hc⟩ := Label.nonempty_of_mem_largeComponents hYm
      have h2 : (C.pi j t.1.label.ord_le).centre c ∈ (C.pi j t.1.label.ord_le).unionSites Y.1 := mem_unionSites.2 (by rwa [cubeOf_centre])
      exact disjoint_left.1 hS (mem_inter.1 (hYs ▸ h2)).2 (ρ.unionSites_subset_region h1 h2)
    have hrel' : ∀ q ∈ t.1.label.relics, q.1 < j := fun q hq ↦
      lt_of_le_of_ne (t.1.label.relic_scale q hq).2 fun h1 ↦ notMem_empty q (hrel ▸ Label.mem_relicsAt.2 ⟨hq, h1⟩)
    have h1 := ih hjn (hext'.of_rLabel hS) ⟨Y.1, hYm⟩ hYs
    rw [← ROperationData.numbersCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S') (hQ := hS') hρ h8 hYm hYt hrel',
      ← ROperationData.boundaryCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S') (hQ := hS') hρ h8 hYm hYt,
      ← ROperationData.cellCost_rNewTerm (D := D) (hL := hL) (r := r) (w := w) (F := F) (hF := hF) (𝒜 := 𝒜) (Q := S') (hQ := hS') hρ h8 hYm hYt] at h1
    exact h1

end StepFrame.UntreatedChain

end CoreLean.WilsonLoop

end
