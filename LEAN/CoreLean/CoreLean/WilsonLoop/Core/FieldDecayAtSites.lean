module

public import CoreLean.WilsonLoop.Core.ChainFieldDecay

/-!
# The fields of a chain at the sites away from the treated components

Core, `lem:kept-anchors`(i), in its proof: the fields of a chain decay in the weighted distance from the treated components. Here this is stated for the values of the fields at the sites, in the gauge of their frames. It needs no gauge field near the frame, and no distance from the boundary of the domain.

## Main statements

* `DomainSeq.DecaysFrom.spacingAt_mul_norm_le`: the decay in the norms of the blocks gives one at the sites.
* `Label.AreSmallOld.spacingAt_mul_norm_firstField_le`, `spacingAt_mul_norm_secondField_le`, `spacingAt_mul_norm_thirdField_le`: **the three fields of the chain**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks Lattices SeqDom SequenceAverages SequenceIndex Transports WalkFamilies WalkLocal

open scoped Label

/-- **The decay at the sites** (Core, `lem:kept-anchors`(i), in its proof): a form which decays from `T` in the norms of the blocks, in the gauge of a frame, decays from `T` at every site, in the unit of the site, also for the weighted distance of a sequence with larger domains. -/
theorem DomainSeq.DecaysFrom.spacingAt_mul_norm_le {N : ℕ} {C : CubeSystem} {e e₁ R R₁ : ℕ} {he : e ≤ C.mT} {he₁ : e₁ ≤ C.mT} [NeZero R] [NeZero R₁] {D : DomainSeq C.toScales e he R} {D₁ : DomainSeq C.toScales e₁ he₁ R₁} {T : Finset (Site C.size)} {F : PairFrame N C.size} {H : Form1 N C.size} {β δ b : ℝ}
    (h : D.DecaysFrom T (F.config.cast D.size_eq_N0) β δ b (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 H))) (hD₁ : ∀ i, D.Ω i ⊆ D₁.Ω i) (μ : Fin 4) (x : Site C.size) {t : ℝ} (ht : ∀ v ∈ T, t ≤ D₁.siteDist x v) :
    D.spacingAt x * ‖AdF1 F.gauge⁻¹ H μ x‖ ≤ Real.exp (2 * δ) * b * Real.exp (-(δ * t)) := by
  obtain ⟨H', hH'⟩ : ∃ H' : Form1 N C.size, H' = AdF1 F.gauge⁻¹ H := ⟨_, rfl⟩
  have h₁ : yNorm (F.config.cast D.size_eq_N0) β (AdF1 (F.toGauge D)⁻¹ (Form1.cast D.size_eq_N0 H)) (blkPt (x.cast D.size_eq_N0)) ≤ b * Real.exp (-(δ * (t - 2))) := by
    refine h (blkPt (x.cast D.size_eq_N0)) (t - 2) fun v hv ↦ ?_
    rw [D.dF_blkPt_cast]
    have q₁ : t ≤ D.siteDist x v := (ht v hv).trans (DomainSeq.siteDist_le_of_Ω_subset hD₁ x v)
    have q₂ : D.siteDist x v ≤ D.siteDist x (SmallFieldBlocks.bc D.toDomSeq x) + D.siteDist (SmallFieldBlocks.bc D.toDomSeq x) v := D.siteDist_triangle x (SmallFieldBlocks.bc D.toDomSeq x) v
    have q₃ : D.siteDist x (SmallFieldBlocks.bc D.toDomSeq x) ≤ 2 := D.siteDist_bc_le x
    linarith only [q₁, q₂, q₃]
  rw [← PairFrame.cast_AdF1_gauge_inv, ← hH'] at h₁
  rw [← hH']
  have h₂ : D.spacingAt x * ‖fun i ↦ Form1.cast D.size_eq_N0 H' i (x.cast D.size_eq_N0)‖ ≤ yNorm (F.config.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H') (blkPt (x.cast D.size_eq_N0)) := by
    rw [DomainSeq.spacingAt_eq_vectorBlockSpacing]
    exact (site_le_yNorm (F.config.cast D.size_eq_N0) β (Form1.cast D.size_eq_N0 H') (x.cast D.size_eq_N0)).1
  have h₃ : ‖H' μ x‖ ≤ ‖fun i ↦ Form1.cast D.size_eq_N0 H' i (x.cast D.size_eq_N0)‖ := by
    refine le_trans (le_of_eq ?_) (norm_le_pi_norm (fun i ↦ Form1.cast D.size_eq_N0 H' i (x.cast D.size_eq_N0)) μ)
    rw [Form1.cast_apply_cast]
  have h₄ : b * Real.exp (-(δ * (t - 2))) = Real.exp (2 * δ) * b * Real.exp (-(δ * t)) := by
    rw [show -(δ * (t - 2)) = 2 * δ + -(δ * t) by ring, Real.exp_add]
    ring
  exact (mul_le_mul_of_nonneg_left h₃ (C.toScales.spacing_pos _).le).trans ((h₂.trans h₁).trans_eq h₄)

/-- The constant of the decay at the sites, for the numbers `C₁₉` and `θ` of `prop:parameter-field`. -/
def siteDecayConst (L : ℕ) (C₁₉ θ : ℝ) : ℝ :=
  Real.exp (2 * (θ / 4)) * (C₁₉ * (8 * summationC1 L (1 / 2) (θ / 2) + 1))

theorem siteDecayConst_nonneg (L : ℕ) {C₁₉ : ℝ} (h : 0 ≤ C₁₉) (θ : ℝ) : 0 ≤ siteDecayConst L C₁₉ θ := by
  have h₁ : 0 ≤ summationC1 L (1 / 2) (θ / 2) := summationC1_nonneg L (1 / 2) (θ / 2)
  unfold siteDecayConst
  positivity

namespace Label.AreSmallOld

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

/-- A bond of the layers with an end in a set `Λ X`, which is farther than `a_n` from the complement of the component `X`, begins in a treated component. -/
private theorem centre_mem_treatedRegion_of_far {e R : ℕ} {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} (hD : D.Ω (n + 1) = ∅) {Λ : Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)}
    (hΛ : ∀ X ∈ 𝒳, Λ X ⊆ (C.pi n ℓ.ord_le).unionSites X ∧ DistGE (C.M * C.R n * C.L ^ n) (Λ X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ) {c : LBond D.toSeqDom} (hc : ∃ X ∈ 𝒳, (c.1.2.2, D.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (Λ X)) :
    (C.cells c.scale c.2.1).centre (D.lbondSite c) ∈ ℓ.treatedRegion 𝒳 := by
  obtain ⟨X, hX, hc⟩ := hc
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds hD (D.mem_layerBonds_lbondSite c)
  exact unionSites_subset_treatedRegion hX (Scales.mem_bondsWithin.1 (Scales.bondsMeeting_subset_bondsWithin c.2.1 (hΛ X hX).1 (hΛ X hX).2 ((Nat.pow_le_pow_right C.L_pos hin).trans (C.pow_le_M_mul_R_mul_pow n)) hc)).1

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {κ a : ℝ} {B Y : Finset (C.pi n ℓ.ord_le).Idx} {s : (C.pi n ℓ.ord_le).Idx → ℂ} {F : PairFrame N C.size} {V₀ : ComplexData N C.toScales} {eW : ℕ}

/-- The boxes are far from the complements of the components. -/
private theorem treatedBox_far_compl {P : OperationParams} (h𝒳 : ℓ.AreSmallOld P 𝒳) : ∀ X ∈ 𝒳, ℓ.treatedBox P X ⊆ (C.pi n ℓ.ord_le).unionSites X ∧ DistGE (C.M * C.R n * C.L ^ n) (ℓ.treatedBox P X) ((C.pi n ℓ.ord_le).unionSites X)ᶜ :=
  fun X hX ↦ ⟨(h𝒳 X hX).treatedBox_subset_unionSites, (h𝒳 X hX).distGE_treatedBox_compl.mono (Nat.le_mul_of_pos_left _ (by norm_num)) Subset.rfl Subset.rfl⟩

/-- **The first field of the chain away from the treated components, at the sites** (Core, `lem:kept-anchors`(i), in its proof), if its constraint field is small with the room `a`. -/
theorem spacingAt_mul_norm_firstField_le [CompactSpace G.carrier] {P : ROperationParams} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {hw : eW ≤ C.eM} {𝔫 : StageNumbers C G} {ϱ : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s₀ : ℝ} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {E : ParameterFamilies newWalkSeq[h𝒳, hL, hw].toSeqDom hG C.eM n κ} (h : newWalkSeq[h𝒳, hL, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F B) (ha : 1 ≤ a)
    (h𝔟 : newWalkSeq[h𝒳, hL, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F a (h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig)) (μ : Fin 4) (x : Site C.size) {t : ℝ} (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    newWalkSeq[h𝒳, hL, hw].spacingAt x * ‖AdF1 F.gauge⁻¹ (h𝒳.firstField hL 𝔫 ϱ s₀ z Y s E F) μ x‖ ≤ siteDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a) * Real.exp (-(E.θ / 4 * t)) := by
  have hT : ∀ c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom, (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s) → h𝒳.firstFieldRows hL 𝔫 ϱ s₀ z hw F.pairConfig c ≠ 0 →
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ ℓ.treatedRegion 𝒳 := fun c _ hc ↦ by
    refine centre_mem_treatedRegion_of_far (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) (treatedBox_far_compl h𝒳) (exists_mem_bondsMeeting_treatedBox ?_)
    by_contra hb
    exact hc (firstFieldRows_eq_zero hb)
  refine ((DomainSeq.decaysFrom_paramCubeField h ha h𝔟 hT).spacingAt_mul_norm_le (D₁ := h𝒳.chainNewSeq hL) (fun _ ↦ Subset.rfl) μ x ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hc₁₂ : 0 ≤ E.c₁₂ / a := div_nonneg (h𝔟.c₁₂_nonneg (zero_le_one.trans ha)) (zero_le_one.trans ha)
  have hq : 0 ≤ Real.exp (2 * (E.θ / 4)) * (E.C₁₉ * (E.c₁₂ / a)) := mul_nonneg (Real.exp_nonneg _) (mul_nonneg E.hC hc₁₂)
  unfold siteDecayConst
  linarith only [hq]

/-- **The second field of the chain away from the treated components, at the sites** (Core, `lem:kept-anchors`(i), in its proof), if its constraint field is small with the room `a`. -/
theorem spacingAt_mul_norm_secondField_le [CompactSpace G.carrier] {P : ROperationParams} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hw : eW ≤ 𝔟.eMc} {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ} {W : Config N C.size}
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F B) (ha : 1 ≤ a)
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s F a (h𝒳.secondFieldRows hL 𝔟 hw V₀ W F.pairConfig)) (μ : Fin 4) (x : Site C.size) {t : ℝ} (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    outerWalkSeq[h𝒳, hL, 𝔟, hw].spacingAt x * ‖AdF1 F.gauge⁻¹ (h𝒳.secondField hL 𝔟 Y s E V₀ W F) μ x‖ ≤ siteDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a) * Real.exp (-(E.θ / 4 * t)) := by
  have hS := h𝒳.isSourceRegion_outerWalkSeq hL 𝔟 hw
  have hT : ∀ c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom, (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s) → h𝒳.secondFieldRows hL 𝔟 hw V₀ W F.pairConfig c ≠ 0 →
      (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈ ℓ.treatedRegion 𝒳 := fun c _ hc ↦
    centre_mem_treatedRegion_of_far hS.Ω_succ (treatedBox_far_compl h𝒳) (exists_mem_bondsMeeting_of_secondFieldRows_ne_zero hc)
  refine ((DomainSeq.decaysFrom_paramCubeField h ha h𝔟 hT).spacingAt_mul_norm_le (D₁ := h𝒳.chainNewSeq hL) hS.subset μ x ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hc₁₂ : 0 ≤ E.c₁₂ / a := div_nonneg (h𝔟.c₁₂_nonneg (zero_le_one.trans ha)) (zero_le_one.trans ha)
  have hq : 0 ≤ Real.exp (2 * (E.θ / 4)) * (E.C₁₉ * (E.c₁₂ / a)) := mul_nonneg (Real.exp_nonneg _) (mul_nonneg E.hC hc₁₂)
  unfold siteDecayConst
  linarith only [hq]

/-- **The third field of the chain away from the treated components, at the sites** (Core, `lem:kept-anchors`(i), in its proof), if its constraint field is small with the room `a` and its source decays with the number `ρ` (`eq:cut-source-supposition`). -/
theorem spacingAt_mul_norm_thirdField_le [CompactSpace G.carrier] {P : OperationParams} {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G} {hw : eW ≤ C.eM} {E : ParameterFamilies (ℓ.toDomainSeq.reblock eW hw).toSeqDom hG C.eM n κ} {ρ : ℝ}
    (h : (ℓ.toDomainSeq.reblock eW hw).IsCubeFieldDefined E (ℓ.labelFieldCentre 𝒳 Y) s F B) (ha : 1 ≤ a)
    (h𝔟 : (ℓ.toDomainSeq.reblock eW hw).IsSmallCubeSource E (ℓ.labelFieldCentre 𝒳 Y) s F a (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ))) (ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig)) (hρ : 0 ≤ ρ)
    (h𝔧 : (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.cutSourceNbhd P 𝒳) (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2) ρ ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))))
    (μ : Fin 4) (x : Site C.size) {t : ℝ} (ht : ∀ v ∈ ℓ.treatedRegion 𝒳, t ≤ (h𝒳.chainNewSeq hL).siteDist x v) :
    (ℓ.toDomainSeq.reblock eW hw).spacingAt x * ‖AdF1 F.gauge⁻¹ (h𝒳.thirdField hL 𝔟 Y s E V₀ F) μ x‖ ≤ siteDecayConst C.L E.C₁₉ E.θ * (E.c₁₂ / a + Real.exp (112 * κ) * ρ) * Real.exp (-(E.θ / 4 * t)) := by
  have hsub (i : ℕ) : (ℓ.toDomainSeq.reblock eW hw).Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := by
    rw [chainNewSeq_Ω]
    exact (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i)
  have hT : ∀ c : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom, (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites (CubeSystem.fieldCubes (ℓ.labelFieldCentre 𝒳 Y) s) → ℓ.thirdFieldRows hw 𝒳 V₀ F.pairConfig c ≠ 0 →
      (C.cells c.scale c.2.1).centre ((ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ ℓ.treatedRegion 𝒳 := fun c _ hc ↦ by
    refine centre_mem_treatedRegion_of_far (subset_empty.1 ((hsub _).trans (chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)).subset)) (fun X _ ↦ ⟨componentInterior_subset X, ?_⟩) (exists_mem_bondsMeeting_of_thirdFieldRows_ne_zero hc)
    simpa using distGE_componentInterior X 1
  have h𝔧' : (ℓ.toDomainSeq.reblock eW hw).DecaysFrom (ℓ.treatedRegion 𝒳) (F.config.cast (ℓ.toDomainSeq.reblock eW hw).size_eq_N0) E.β (E.θ / 2) ρ ((ℓ.toDomainSeq.reblock eW hw).cubeForce E (ℓ.labelFieldCentre 𝒳 Y) s F (h𝒳.smoothPairSource 𝔟 hL F.pairConfig (F.pairEntry (C.spacing 0 : ℂ)))) := h𝔧.mono fun v hv ↦ by
    obtain ⟨X, hX, hvX⟩ := h𝒳.exists_mem_of_mem_cutSourceNbhd (Λ := fun X ↦ (C.pi n ℓ.ord_le).unionSites X) (fun X hX ↦ (h𝒳.oldNbhd_three_subset_componentInterior hX le_rfl).trans (componentInterior_subset X)) hv
    exact unionSites_subset_treatedRegion hX hvX
  refine ((DomainSeq.decaysFrom_paramCubeSourceField h ha h𝔟 hT hρ h𝔧').spacingAt_mul_norm_le (D₁ := h𝒳.chainNewSeq hL) hsub μ x ht).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hc₁₂ : 0 ≤ E.c₁₂ / a := div_nonneg (h𝔟.c₁₂_nonneg (zero_le_one.trans ha)) (zero_le_one.trans ha)
  have hc : 0 ≤ summationC1 C.L (1 / 2) (E.θ / 2) := summationC1_nonneg C.L (1 / 2) (E.θ / 2)
  have hr : 0 ≤ Real.exp (112 * κ) * ρ := mul_nonneg (Real.exp_nonneg _) hρ
  have hq₁ : 0 ≤ Real.exp (2 * (E.θ / 4)) * (E.C₁₉ * (E.c₁₂ / a)) := mul_nonneg (Real.exp_nonneg _) (mul_nonneg E.hC hc₁₂)
  have hq₂ : 0 ≤ Real.exp (2 * (E.θ / 4)) * (E.C₁₉ * (8 * summationC1 C.L (1 / 2) (E.θ / 2) * (Real.exp (112 * κ) * ρ))) := mul_nonneg (Real.exp_nonneg _) (mul_nonneg E.hC (mul_nonneg (mul_nonneg (by norm_num) hc) hr))
  unfold siteDecayConst
  linarith only [hq₁, hq₂]

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
