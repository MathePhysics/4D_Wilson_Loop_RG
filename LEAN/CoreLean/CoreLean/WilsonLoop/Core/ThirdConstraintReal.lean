module

public import CoreLean.WilsonLoop.Core.CentralBondClose
public import CoreLean.WilsonLoop.Core.ThirdConstraintMoves

/-!
# The constraint field of the third field at real pairs

Core, `eq:third-constraint`, `prop:chain-membership`(iii): along a family of pairs the constraint field of `𝐇₁` is real at the members near a point at which the data of the label and the averages have values in `G`.

* `Label.exists_eventually_thirdFieldRows_mem_lie`: **the constraint field is real** at these members.

The data at the member are themselves regular inside the layers, as they are near regular data at the point, and for two regular data near each other the constraint field lies in `𝔤` (`lem:landau-constraint`(ii)).
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.Label

open BlockHolonomies Lattices MultiscaleAverages RetainedCloseTransports RetainedGauge RetainedVariational SequenceAverages SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

/-- **The constraint field of `𝐇₁` is real at real members near a point** (Core, `eq:third-constraint`, `lem:landau-constraint`(ii)): there is `c > 0`, depending on `G` and `L` only, with the following property. For ends in a set `X^{∼-1}`, `X ∈ 𝒳`, let the data of the label and the averages of `U₂` be holomorphic at `e₀` on the bonds of the layers in the blocks of the ends, and at `e₀` let them be moves of regular data by at most `c`, within `α ≤ c` of each other. Then the constraint field at `c'` lies in `𝔤` at every member near `e₀` at which these data and averages have values in `G`. -/
theorem exists_eventually_thirdFieldRows_mem_lie [NeZero N] (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {eW : ℕ} {hw : eW ≤ C.eM} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {V₀ : ℂ → ComplexData N C.toScales} {U₂ : ℂ → Config N C.size} {e₀ : ℂ} {α : ℝ}, α ≤ c →
      ∀ c' : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom,
      (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) → (∃ V : Data G C.toScales, ℓ.IsNearMoves (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')) (V₀ e₀) (U₂ e₀) V c α) ∧
        ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')), AnalyticAt ℂ (fun e ↦ (V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (C.complexAverages (U₂ e) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀) →
      ∀ᶠ e in 𝓝 e₀, (∀ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) →
        ∀ i hi, ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c')), V₀ e i b.1 b.2 ∈ G.carrier ∧ C.complexAverages (U₂ e) i b.1 b.2 ∈ G.carrier) →
        ℓ.thirdFieldRows hw 𝒳 (V₀ e) (U₂ e) c' ∈ G.lie := by
  classical
  obtain ⟨c₁, hc₁, H⟩ : ∃ c > (0 : ℝ), ∀ S : SeqDom, S.L = L → ∀ (V V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c' : LBond S) {α : ℝ}, α ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → V b ∈ G.carrier ∧ V₀ b ∈ G.carrier ∧ ‖((V b * (V₀ b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ α) →
      (∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT), (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) → PlaqBoundHS (layerConfig S V n) (block (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S)) c) →
      principalConstraintField S V V₀ c' ∈ G.lie ∧ c'.ac * ‖principalConstraintField S V V₀ c'‖ ≤ 480 * L * α := exists_principalConstraintField_le_of_close G L
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (c₁ / 13) 1 := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact lt_min (by linarith only [hc₁]) one_pos
  have hc13 : 13 * c ≤ c₁ := by
    have h₁ : c ≤ c₁ / 13 := by rw [hc]; exact min_le_left _ _
    linarith only [h₁]
  have hc1 : c ≤ 1 := by rw [hc]; exact min_le_right _ _
  refine ⟨c, hc₀, ?_⟩
  intro C hCL n ℓ eW hw 𝒳 V₀ U₂ e₀ α hα c' hnear
  by_cases hmem : (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ ℓ.interiorBonds 𝒳 c'.scale c'.2.1
  swap
  · refine Eventually.of_forall fun e _ ↦ ?_
    have h₁ : ℓ.thirdFieldRows hw 𝒳 (V₀ e) (U₂ e) c' = 0 := ite_eq_right hmem
    rw [h₁]
    exact G.zero_mem_lie
  obtain ⟨X, hX, hcX⟩ : ∃ X ∈ 𝒳, (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 (ℓ.componentInterior X) := mem_biUnion.1 hmem
  obtain ⟨⟨V, h⟩, han⟩ := hnear X hX hcX
  obtain ⟨Z, hZ⟩ : ∃ Z : Finset (Site C.size), Z = C.bondCells c'.2.1 (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') := ⟨_, rfl⟩
  have hZc : (c'.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite c') ∈ C.bondsWithin c'.scale c'.2.1 Z := by
    rw [hZ]
    exact Scales.mem_bondsWithin.2 ⟨C.centre_mem_bondCells_left c'.2.1 _, C.centre_mem_bondCells_right c'.2.1 _⟩
  have hZu : (C.cells c'.scale c'.2.1).IsUnion Z := by
    rw [hZ]
    exact C.isUnion_bondCells c'.2.1 _
  have huse : ∀ b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom, criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c' b →
      (b.1.2.2, (ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈ ℓ.toDomainSeq.layerBonds b.scale b.2.1 ∩ C.bondsWithin b.scale b.2.1 Z := fun b hb ↦
    mem_inter.2 ⟨(ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite b, (DomainSeq.mem_bondsWithin_of_uses hZu hZc hb).2⟩
  have hRM : 2 * C.L ≤ 27 * C.L ^ (C.eM - eW) * C.L ^ eW := by
    have h₁ : C.eM₂ + 2 ≤ C.eM := C.eM₂_add_two_le
    have h₂ : C.L ^ 1 ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (show 1 ≤ C.eM by omega)
    have h₃ : 27 * C.L ^ (C.eM - eW) * C.L ^ eW = 27 * C.L ^ C.eM := DomainSeq.reblock_mul_pow C.toScales hw 27
    rw [pow_one] at h₂
    rw [h₃]
    omega
  rw [← hZ] at h han
  -- near the point the data are near the regular data, and near the averages
  have hev : ∀ᶠ e in 𝓝 e₀, ∀ i : Fin (C.k + 1), ∀ b ∈ ℓ.toDomainSeq.layerBonds i (Nat.le_of_lt_succ i.2) ∩ C.bondsWithin i (Nat.le_of_lt_succ i.2) Z,
      ‖(V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 3 * c ∧
        ‖((V₀ e i b.1 b.2 * (C.complexAverages (U₂ e) i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * c := by
    refine eventually_all.2 fun i ↦ (Filter.eventually_all_finset _).2 fun b hb ↦ ?_
    obtain ⟨h₁, h₂⟩ : AnalyticAt ℂ (fun e ↦ (V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (C.complexAverages (U₂ e) i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) e₀ := han i (Nat.le_of_lt_succ i.2) b hb
    have h₃ : ‖(V₀ e₀ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ < 3 * c := by
      obtain ⟨Y, -, hY, hYe⟩ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ c ∧ V₀ e₀ i b.1 b.2 = expU (Complex.I • Y) * V.toComplex i b.1 b.2 := h.data_move i (Nat.le_of_lt_succ i.2) b hb
      have h₄ : ‖((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * ‖Y‖ := norm_expU_I_smul_sub_one_le_two_mul (hY.trans hc1)
      have h₅ : (V₀ e₀ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
          (((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
        rw [hYe, Units.val_mul, Data.toComplex_apply, sub_mul, one_mul]
      have h₆ : ‖(((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary (G.unitary _ (V i b.1 b.2).2)).le
      rw [h₅]
      have h₇ : ‖(((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 2 * ‖Y‖ * 1 := (norm_mul_le _ _).trans (mul_le_mul h₄ h₆ (norm_nonneg _) (mul_nonneg two_pos.le (norm_nonneg _)))
      linarith only [h₇, hY, hc₀]
    have h₈ : ‖((V₀ e₀ i b.1 b.2 * (C.complexAverages (U₂ e₀) i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 2 * c := by
      have h₉ : ‖((V₀ e₀ i b.1 b.2 * (C.complexAverages (U₂ e₀) i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ α := h.norm_sub_one_le i (Nat.le_of_lt_succ i.2) b hb
      linarith only [h₉, hα, hc₀]
    have h₁₀ : ContinuousAt (fun e ↦ ‖(V₀ e i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - (((V i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖) e₀ := (h₁.continuousAt.sub continuousAt_const).norm
    have h₁₁ : ContinuousAt (fun e ↦ ‖((V₀ e i b.1 b.2 * (C.complexAverages (U₂ e) i b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖) e₀ := ((h₁.fun_mul h₂.val_units_inv).continuousAt.sub continuousAt_const).norm
    filter_upwards [h₁₀.eventually_lt_const h₃, h₁₁.eventually_lt_const h₈] with e h₁₂ h₁₃
    exact ⟨h₁₂.le, h₁₃.le⟩
  filter_upwards [hev] with e he hreal
  have hGe : ∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi Z, V₀ e i b.1 b.2 ∈ G.carrier ∧ C.complexAverages (U₂ e) i b.1 b.2 ∈ G.carrier := by
    rw [hZ]
    exact hreal X hX hcX
  -- the data at the member as data in `G`
  obtain ⟨V', hV'⟩ : ∃ V' : Data G C.toScales, ∀ i μ y, V₀ e i μ y ∈ G.carrier → ((V' i μ y : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = V₀ e i μ y :=
    ⟨fun i μ y ↦ if h : V₀ e i μ y ∈ G.carrier then ⟨V₀ e i μ y, h⟩ else 1, fun i μ y h ↦ congrArg Subtype.val (dite_eq_left h)⟩
  have hreg : V'.IsInteriorRegular (ℓ.toDomainSeq.reblock eW hw) Z c₁ := fun j hj p hp hpZ ↦ by
    have h₁ : (plaqDev (V' j) p : ℝ) ≤ plaqDev (V j) p + 4 * (3 * c) := plaqDev_le_add_four_mul (U := V' j) (V := V j) (t := 3 * c) (p := p) fun σ w hw₁ hw₂ ↦ by
      have h₂ : (C.cells j hj).centre w ∈ DomainSeq.plaqCornerSites j hj p := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hw₁
      have h₃ : (C.cells j hj).centre (w + unit _ σ) ∈ DomainSeq.plaqCornerSites j hj p := DomainSeq.centre_mem_plaqCornerSites_of_mem hj hw₂
      have hb : (σ, w) ∈ ℓ.toDomainSeq.layerBonds j hj ∩ C.bondsWithin j hj Z :=
        mem_inter.2 ⟨ℓ.toDomainSeq.mem_layerBonds.2 ⟨Or.inl (mem_sdiff.1 (hp h₂)).1, (mem_sdiff.1 (hp h₂)).2, (mem_sdiff.1 (hp h₃)).2⟩, Scales.mem_bondsWithin.2 ⟨hpZ h₂, hpZ h₃⟩⟩
      rw [hV' j σ w (hGe j hj (σ, w) hb).1]
      exact (he ⟨j, Nat.lt_succ_of_le hj⟩ (σ, w) hb).1
    have h₄ : (plaqDev (V j) p : ℝ) ≤ c := h.isInteriorRegular j hj p hp hpZ
    linarith only [h₁, h₄, hc13]
  have hV'e : ∀ b : LBond (ℓ.toDomainSeq.reblock eW hw).toSeqDom, criticalRegularConstraintUses (ℓ.toDomainSeq.reblock eW hw).toSeqDom c' b → V'.toLayer (ℓ.toDomainSeq.reblock eW hw) b = (V₀ e).toLayer (ℓ.toDomainSeq.reblock eW hw) b := fun b hb ↦
    hV' b.scale b.1.2.2 _ (hGe b.scale b.2.1 _ (huse b hb)).1
  have hrow : ℓ.thirdFieldRows hw 𝒳 (V₀ e) (U₂ e) c' = principalConstraintField (ℓ.toDomainSeq.reblock eW hw).toSeqDom (V'.toLayer (ℓ.toDomainSeq.reblock eW hw)) (ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages (U₂ e))) c' :=
    (ite_eq_left hmem).trans (retained_principal_constraint_local _ _ _ _ c' (fun b hb ↦ (hV'e b hb).symm) fun _ _ ↦ rfl)
  rw [hrow]
  refine (H (ℓ.toDomainSeq.reblock eW hw).toSeqDom hCL (V'.toLayer (ℓ.toDomainSeq.reblock eW hw)) (ComplexData.toLayer (ℓ.toDomainSeq.reblock eW hw) (C.complexAverages (U₂ e))) c' (α := c₁) le_rfl (fun b hb ↦ ?_)
    fun m hm p hp hpΩ ↦ (ℓ.toDomainSeq.reblock eW hw).plaqBoundHS_layerConfig_of_isInteriorRegular hRM hreg hZu hZc hm hp hpΩ).1
  obtain ⟨h₁, h₂⟩ : V₀ e b.scale b.1.2.2 ((ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈ G.carrier ∧ C.complexAverages (U₂ e) b.scale b.1.2.2 ((ℓ.toDomainSeq.reblock eW hw).lbondSite b) ∈ G.carrier := hGe b.scale b.2.1 _ (huse b hb)
  rw [hV'e b hb]
  have h₃ : ‖((V₀ e b.scale b.1.2.2 ((ℓ.toDomainSeq.reblock eW hw).lbondSite b) * (C.complexAverages (U₂ e) b.scale b.1.2.2 ((ℓ.toDomainSeq.reblock eW hw).lbondSite b))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * c :=
    (he ⟨b.scale, Nat.lt_succ_of_le b.2.1⟩ _ (huse b hb)).2
  exact ⟨h₁, h₂, h₃.trans (by linarith only [hc13, hc₀])⟩

end CoreLean.WilsonLoop.Label

end
