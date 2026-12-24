module

public import CoreLean.RegionalAverageLevels
public import CoreLean.WalkDirichletWidePlaquettes
public import CoreLean.WalkTransLoc
public import CoreLean.WalkDirichletBridge
public import CoreLean.RegionalLevelData

@[expose] public section

/-! The block-average transports in a wide Dirichlet domain. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa WalkLocal
  AverageHolo AxialReference BlockHolonomies LatticePaths SequenceOperators

variable {N : ℕ}

/-- The wide-domain inputs supply the scaled plaquettes on the actual
averaging row. The regional chart and transport conclusions use those
row-local plaquettes. -/
theorem dirichlet_regional_average_levels_lie (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k →
      ∀ μ : Fin 4,
        (0 < j → ∀ z : Fin 4 → ℤ, RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 z →
          let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
          x ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef x ∈ ΩD) →
        let h := SequenceAverages.hS S
        let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
        let V := fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l
        (∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        SFAnalytic.AveragingBoxesGood base j μ V ∧
        Nonempty {d : RelativeAverage.RegionalLevelData base j μ V ε //
          (∀ l < j, IsGField G (d.reference l)) ∧
          (∀ l < j, ∀ i x, d.relative l i x ∈ G.lieC)} := by
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨cRow,hcRow,hRow⟩ :=
    regional_average_levels_lie_of_scaled_plaquettes h₀ hh₀ G hGc hε
  let c := min (cRow/30) (1/320)
  have hc : 0 < c := lt_min (by positivity) (by norm_num)
  have hc₁ : c ≤ cRow/30 := min_le_left _ _
  have hc₂ : c ≤ 1/320 := min_le_right _ _
  have hc₃ : c ≤ cRow := hc₁.trans (div_le_self hcRow.le (by norm_num))
  refine ⟨c,hc,?_⟩
  intro S hSame hRM hn hGG ΩD hWide U₀ α₀ hα₀ hReg hU₀ hSmall X hX α₁ hα₁ hVal hα₁c U hMove
    j y hy hj μ hRegion
  by_cases hz : j = 0
  · subst j
    exact regional_average_levels_zero G S U y hy μ ε
  let D := S.ef ⁻¹' ΩD
  let L : ℝ := S.L
  let e := 30*L^3*L^S.mM*α₀
  have hj₀ : 0 < j := Nat.pos_of_ne_zero hz
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hBase : L*L^S.mM*α₀ ≤ L^5*L^S.mM*α₀ :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_self_pow₀ hL (by decide : 5 ≠ 0)) (by positivity)) hα₀
  have h320 : 320*L*L^S.mM*α₀ ≤ 1 := by
    have h := hBase.trans (hSmall.trans hc₂)
    nlinarith only [h]
  have hFineP : PlaqBoundHS U₀ (S.toDomSeq.Ω (j-1) ∩ D) (e / (L^(j-1))^2) := by
    intro i k x hx
    exact wide_plaquettes_retained hWide hRM hα₀ h320 hReg i k
      ⟨hx.1.1,hx.2.1.1,hx.2.2.1.1,hx.2.2.2.1⟩
      ⟨mem_nearD_of_mem hx.1.2,mem_nearD_of_mem hx.2.1.2,
        mem_nearD_of_mem hx.2.2.1.2,mem_nearD_of_mem hx.2.2.2.2⟩
  have hScaled := regionalScaledPlaquettes_of_row_region S hj₀ y μ U₀
    (S.toDomSeq.Ω (j-1) ∩ D) e (hRegion hj₀) hFineP
  have he : 0 ≤ L^2*e := by dsimp only [e]; positivity
  have hec : L^2*e ≤ cRow := by
    have h := (le_div_iff₀ (by norm_num : (0 : ℝ) < 30)).1 (hSmall.trans hc₁)
    calc
      L^2*e = (L^5*L^S.mM*α₀)*30 := by dsimp only [e]; ring
      _ ≤ _ := h
  exact hRow S hSame hn hGG j y hy hj μ D U₀ U X (L^2*e) α₁ hU₀ hX he hec hScaled
    hα₁ (hα₁c.trans_le hc₃)
    (fun i x hx hx₀ hx₁ =>
      hVal (j-1) i x (S.mem_toDomSeq_Ω.1 hx₀) (S.mem_toDomSeq_Ω.1 hx₁) hx.1 hx.2)
    (fun i x hx => hMove i x hx.1 hx.2) hRegion

/-- Regional level data, logarithm charts and transport bounds from
wide-domain regularity and containment of the fine averaging region. -/
theorem dirichlet_regional_average_levels (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k →
      ∀ μ : Fin 4,
        (0 < j → ∀ z : Fin 4 → ℤ, RelativeAverage.Rg (SequenceAverages.hS S) j μ 0 z →
          let x := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
          x ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef x ∈ ΩD) →
        let h := SequenceAverages.hS S
        let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
        let V := fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
          (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l
        (∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        SFAnalytic.AveragingBoxesGood base j μ V ∧
        Nonempty (RelativeAverage.RegionalLevelData base j μ V ε) := by
  obtain ⟨c, hc, h⟩ := dirichlet_regional_average_levels_lie h₀ hh₀ G hGc hN hε
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hWide U0 α₀ hα₀ hReg hU0 hα A'' hA'' α₁ hα₁ hA hSmall U hU
    j y hLat hj μ hRegion
  obtain ⟨hW, hBoxes, ⟨d⟩⟩ := h S hSL hRM hn hGG hWide U0 α₀ hα₀ hReg hU0 hα
    A'' hA'' α₁ hα₁ hA hSmall U hU j y hLat hj μ hRegion
  exact ⟨hW, hBoxes, ⟨d.val⟩⟩

/-- The scalar transports and logarithm charts on the retained sequence. -/
theorem Wlev_bounds_and_boxes_good_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
        ∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          (∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
        let h := SequenceAverages.hS S
        SFAnalytic.AveragingBoxesGood (LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j) j 0
          (fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
            (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U l) := by
  obtain ⟨c, hc, h⟩ := dirichlet_regional_average_levels h₀ hh₀ G hGc hN
    (ε := 1) (by norm_num)
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
    j y hlat hjk hyΩ x
  have hM : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hRM₂ : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hL : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    nlinarith
  have hRegion (hj : 0 < j) (z : Fin 4 → ℤ)
      (hz : RelativeAverage.Rg (SequenceAverages.hS S) j 0 0 z) :
      let p := y + fun σ => (z σ : ZMod (SequenceAverages.N0 S))
      p ∈ (S.toDomSeq).Ω (j - 1) ∧ S.ef p ∈ ΩD := by
    intro p
    have h1 := region_scale_gen hRM₂ hyΩ z hz
    change j ≤ S.toDomSeq.sc p + 1 at h1
    exact ⟨S.toDomSeq.Ω_anti (by omega) (S.toDomSeq.mem_sc p),
      positive_average_region_retained hwide hRM₂ hj hyΩ z hz⟩
  obtain ⟨hW, hGood, _⟩ :=
    h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc
      U hU j y hlat hjk 0 hRegion
  exact ⟨(hW x).1, (hW x).2, hGood⟩

/-- The regional transport bounds on the retained sequence. -/
theorem Wlev_bounds_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : InLat S.L j y), j ≤ S.k → y ∈ (S.toDomSeq).Ω j →
        ∀ x : Site (SequenceAverages.N0 S), Wlev S U j y hlat x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧
            ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨c, hc, h⟩ := Wlev_bounds_and_boxes_good_dirichlet h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
    j y hlat hjk hyΩ x
  obtain ⟨hMem, hNorm, _⟩ := h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁
    hα₁ hA''v hαc U hU j y hlat hjk hyΩ x
  exact ⟨hMem, hNorm⟩

/-- Regional transport bounds for the global sequence and each retained walk cube. -/
theorem Wf_bounds_dirichlet (h₀ : ℕ) (hh₀ : 1 ≤ h₀) (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      G.carrier ≤ G.complexified →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        (S.toDomSeq).RegWide G S.mM U0 α₀ (dirichletRegularSites S ΩD) →
      (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
      ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ), (∀ μ x, A'' μ x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ →
      (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i →
        S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
      α₁ * S.L < c → ∀ U : Config N (SequenceAverages.N0 S),
      (∀ μ x, S.ef x ∈ ΩD → S.ef (x + unit _ μ) ∈ ΩD →
        U μ x = AverageHolo.moveC U0 A'' μ x) →
      (∀ y ∈ detB S.toDomSeq, ∀ x : Site (SequenceAverages.N0 S), Wf S U y x ∈ G.complexified ∧
        ∀ Z : Matrix (Fin N) (Fin N) ℂ,
          ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) ∧
      (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
          (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (hD : WalkBridge.GridDirichlet S hM hR ΩD)
          {q : (WalkBridge.toScales S hM hR).Idx}
          (hq : (WalkBridge.toDomainsDirichlet S hM hR hD).InD q),
        let T := cubeT hM hR (WalkBridge.inD_of_inDdir S hM hR hD hq) hme heM
        ∀ y ∈ detB T.toDomSeq, ∀ x : Site (SequenceAverages.N0 S), Wf T U y x ∈ G.complexified ∧
          ∀ Z : Matrix (Fin N) (Fin N) ℂ,
            ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖) := by
  obtain ⟨c, hc, h⟩ := Wlev_bounds_dirichlet h₀ hh₀ G hGc hN
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn hGG ΩD hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
  have hW := h S hSL hRM hn hGG hwide U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hA''v hαc U hU
  constructor
  · intro y hy x
    obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
    have he : Wf S U y x = Wlev S U (S.toDomSeq.sc y) y hlat x := dif_pos hlat
    rw [he]
    exact hW _ y hlat hjk (S.toDomSeq.mem_sc y) x
  · intro hM hR e m' hme heM hD q hq
    dsimp only
    intro y hy x
    let hqt := WalkBridge.inD_of_inDdir S hM hR hD hq
    let T := cubeT hM hR hqt hme heM
    change y ∈ detB T.toDomSeq at hy
    obtain ⟨hlat, hjk, -⟩ := detB_facts T hy
    have hlat' : Blocks.InLat S.L (T.toDomSeq.sc y) y := hlat
    have hΩ : y ∈ S.toDomSeq.Ω (T.toDomSeq.sc y) :=
      Ωl_subset hM hR hme heM hqt (r := 0) (by norm_num) _ (T.toDomSeq.mem_sc y)
    change Wf T U y x ∈ G.complexified ∧ _
    rw [WfT_eq_Wlev hM hR hqt hme heM U hlat' x]
    exact hW _ y hlat' hjk hΩ x

end SFBounds
end CoreLean
end