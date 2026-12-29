module

public import CoreLean.WilsonLoop.Core.BlockAverageContinuousAt
public import CoreLean.WilsonLoop.Core.LayerLocality
public import CoreLean.WilsonLoop.Core.RegularDataBridge
public import CoreLean.WilsonLoop.Core.SmallPlaquettesNhds

/-!
# The regularity of data is an open condition

Core (`BALABAN_CORE.tex`), `def:regular-data`, `lem:average-domain`(i): if data are regular on a support `W` with a small constant `ε₀ < ε`, then all data near them are regular on `W` with the constant `ε`.

The data on a plaquette of the layer `Γ_j` are `V_j` on the bonds with an end in `Ω_j`, and the averages of `V_{j-1}` on the others. The blocks of such a bond lie in `Ω_{j-1} ∖ Ω_j` and in `W`, where the plaquettes of `V_{j-1}` are small.
So the loops of the average are in the interior of the ball of the logarithm, and the average is continuous.

* `continuousAt_plaqDev_of_bondsIn`: the plaquettes are continuous if the bonds of the plaquette are.
* `IsRegularData.continuousAt_plaqDev_dataPlaqField`: the plaquettes of regular data are continuous in the data.
* `IsRegularData.eventually_of_small`: regularity is an open condition.
-/

@[expose] public section

open Filter Finset Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The plaquette `V(∂p)` is continuous at a point** at which the field is continuous on the bonds of `p`. -/
theorem continuousAt_plaqDev_of_bondsIn {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X] {F : X → GField G n} {x₀ : X} {p : Site n × Fin 4 × Fin 4}
    (h : ∀ b ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2), ContinuousAt (fun x ↦ F x b.1 b.2) x₀) : ContinuousAt (fun x ↦ plaqDev (F x) p) x₀ := by
  classical
  set F' : X → GField G n := fun x μ y ↦ if (μ, y) ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2) then F x μ y else 1 with hF'
  have hc : ContinuousAt F' x₀ := continuousAt_pi.2 fun μ ↦ continuousAt_pi.2 fun y ↦ by
    by_cases hb : (μ, y) ∈ bondsIn (plaqCorners p.1 p.2.1 p.2.2)
    · simpa only [hF', hb, ↓reduceIte] using h _ hb
    · simpa only [hF', hb, ↓reduceIte] using continuousAt_const
  refine ((continuous_plaqDev p).continuousAt.comp hc).congr (.of_forall fun x ↦ plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_))
  exact ite_eq_left hb

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The block average of gauge fields is continuous at a bond** whose loops lie in the interior of the ball of the logarithm. -/
theorem GField.continuousAt_blockAverage_apply (hr : G.IsLogRadius r) {n L : ℕ} [NeZero (L * n)] {X : Type*} [TopologicalSpace X] {V : X → GField G (L * n)} {x₀ : X} (hV : ContinuousAt V x₀)
    {μ : Fin 4} {y : Site n} (h : (V x₀).toConfig.AvgLoopsLtAt r L μ y) : ContinuousAt (fun x ↦ blockAverage G hr L (V x) μ y) x₀ := by
  have key := Config.continuousAt_blockAverage_apply hr.lt_one.le (U := fun x ↦ (V x).toConfig) (p₀ := x₀) (fun σ w ↦
    Units.continuous_val.continuousAt.comp (continuous_subtype_val.continuousAt.comp (continuousAt_pi.1 (continuousAt_pi.1 hV σ) w))) h
  refine Topology.IsEmbedding.subtypeVal.continuousAt_iff.2 (Units.isOpenEmbedding_val.isEmbedding.continuousAt_iff.2 (key.congr (.of_forall fun x ↦ ?_)))
  exact congrArg Units.val (coe_blockAverage_apply ..).symm

variable {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)} {X : Type*} [TopologicalSpace X] {d : X → Data G S} {x₀ : X}
  {ε₀ : ℝ} {m : ℕ}

/-- **The plaquettes of the data of a layer are continuous in the data** at data which are regular on `W` with a small constant (Core, `def:regular-data`, `lem:average-domain`(i)). -/
theorem IsRegularData.continuousAt_plaqDev_dataPlaqField (h₀ : IsRegularData hr D W (d x₀) ε₀) (hε₀ : 0 ≤ ε₀) (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * ε₀) < r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.ContainsPlaquetteBlocks W) (hΩ : D.Ω (m + 1) = ∅) (hd : ∀ i ≤ m, ContinuousAt (fun x ↦ d x i) x₀)
    {j : ℕ} (hj : j ≤ S.k) {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D.layerPlaquettes j hj) (hpW : DomainSeq.plaqCornerSites j hj p ⊆ W) :
    ContinuousAt (fun x ↦ plaqDev (dataPlaqField hr D (d x) j hj) p) x₀ := by
  obtain ⟨y, μ, ν⟩ := p
  obtain ⟨hlt, ⟨z, hz, hzΩ⟩, -⟩ := D.mem_layerPlaquettes.1 hp
  have hjm : j ≤ m := D.le_of_mem_Ω hΩ hzΩ
  refine continuousAt_plaqDev_of_bondsIn fun b hb ↦ ?_
  obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
  have hc₁ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁
  have hc₂ := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂
  by_cases hbΩ : (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j
  · simp only [dataPlaqField_apply_of_mem hr D _ hj hbΩ]
    exact continuousAt_pi.1 (continuousAt_pi.1 (hd j hjm) b.1) b.2
  · cases j with
    | zero => exact absurd (Or.inl (by rw [D.Ω_zero]; exact mem_univ _)) hbΩ
    | succ i =>
      obtain ⟨q, -, rfl⟩ := DomainSeq.exists_centre_eq_of_mem_plaqCornerSites hz
      have ht₁ : Cubes.Touch b.2 q := DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₁ hz
      have ht₂ : Cubes.Touch (b.2 + unit _ b.1) q := DomainSeq.touch_of_mem_plaqCornerSites hlt.ne hc₂ hz
      have hsub := D.bondCells_subset_sdiff hRM hj (not_or.1 hbΩ).1 (not_or.1 hbΩ).2 hzΩ ht₁ ht₂
      have hsubW := hW i hj b q hzΩ ht₁ ht₂ (hpW hc₁) (hpW hc₂)
      simp only [dataPlaqField_succ_apply_of_not_mem hr D _ hj hbΩ]
      have hloops := S.avgLoopsAt_of_plaqDev_le (V := d x₀ i) hj (S.isUnion_bondCells hj b) le_rfl hε₀ le_rfl b.1 b.2 (S.centre_mem_bondCells_left hj b)
        (S.centre_mem_bondCells_right hj b) fun p' hp' ↦ ?_
      · exact GField.continuousAt_blockAverage_apply hr ((GField.continuous_cast _).continuousAt.comp (hd i (by omega))) (hloops.avgLoopsLtAt hsmall)
      · obtain ⟨y', μ', ν'⟩ := p'
        rcases eq_or_ne μ' ν' with rfl | hne
        · simpa only [coe_plaqDev, LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero] using hε₀
        · rw [← plaqDev_dataPlaqField_of_subset hr D (d x₀) (by omega) (hp'.trans (hsub.trans sdiff_subset))]
          exact h₀.plaqDev_le_of_isDataPlaquette hr (by omega) hne (D.isDataPlaquette_of_subset_sdiff (hp'.trans hsub)) (hp'.trans hsubW)

/-- **Regularity is an open condition** (Core, `def:regular-data`): data near data which are regular on `W` with a small constant `ε₀ < ε` are regular on `W` with the constant `ε`. Only the scales `i ≤ m` with `Ω_{m+1} = ∅` are read. -/
theorem IsRegularData.eventually_of_small (h₀ : IsRegularData hr D W (d x₀) ε₀) (hε₀ : 0 ≤ ε₀) (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * ε₀) < r)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hW : D.ContainsPlaquetteBlocks W) (hΩ : D.Ω (m + 1) = ∅) (hd : ∀ i ≤ m, ContinuousAt (fun x ↦ d x i) x₀) {ε : ℝ} (hε : ε₀ < ε) :
    ∀ᶠ x in 𝓝 x₀, IsRegularData hr D W (d x) ε := by
  have h : ∀ j ∈ range (S.k + 1), ∀ᶠ x in 𝓝 x₀, ∀ hj : j ≤ S.k, ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
      (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε := by
    intro j hj'
    have hj : j ≤ S.k := Nat.lt_succ_iff.1 (mem_range.1 hj')
    refine ((eventually_all_finset _).2 fun p hp ↦ ?_ : ∀ᶠ x in 𝓝 x₀, ∀ p ∈ D.layerPlaquettes j hj, DomainSeq.plaqCornerSites j hj p ⊆ W →
      (plaqDev (dataPlaqField hr D (d x) j hj) p : ℝ) ≤ ε).mono fun _ h _ ↦ h
    by_cases hpW : DomainSeq.plaqCornerSites j hj p ⊆ W
    · exact ((NNReal.continuous_coe.continuousAt.comp (h₀.continuousAt_plaqDev_dataPlaqField hε₀ hsmall hRM hW hΩ hd hj hp hpW)).eventually_lt continuousAt_const
        ((h₀ j hj p hp hpW).trans_lt hε)).mono fun _ h _ ↦ h.le
    · exact .of_forall fun _ h ↦ absurd h hpW
  exact ((eventually_all_finset _).2 h).mono fun _ hV j hj ↦ hV j (mem_range.2 (Nat.lt_succ_of_le hj)) hj

end CoreLean.WilsonLoop

end
