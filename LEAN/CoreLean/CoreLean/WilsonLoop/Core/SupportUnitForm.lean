module

public import CoreLean.CollarDomain
public import CoreLean.CubeRepCharts
public import CoreLean.LAStepChart
public import CoreLean.RetainedSupportNearbyData
public import CoreLean.RetainedUnitLinearisingStep
public import CoreLean.WilsonLoop.Core.LayerRowsTranslation
public import CoreLean.WilsonLoop.Core.SupportActionExpansion
public import CoreLean.WilsonLoop.Core.UnitLatticeSupport

/-!
# The second derivative of the least action and the form of the unit lattice on a support

Core (`BALABAN_CORE.tex`), `def:unit-form`, `eq:data-expansion`, and `thm:unit-lattice`(i), for a step on a support: the form `𝖰` of the second order of the least action of the old
sequence in the data of its last layer is the first term of the form of the unit lattice, the linear part of the least action at `hC̃^{(2)}(X)` is the second term, and
`𝖰(X) - 2 ℓ(hC̃^{(2)}(X)) + 𝐆^{(2)}(X) ≥ γ₀ ∑_b |B(b)|²` at `X = C B`.

* `UnitFormData.blockOn_self_eq_dataActionForm`: the first term of `eq:unit-form` is the bracket of `eq:data-expansion` at the rows `a_n⁻¹ X`.
* `DomainSeq.layerEmbed_eq_layerConstraint`: these rows are the constraint of a field on the layer.
* `SupportNumbers.exists_le_dataActionBracket`: the lower bound.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices GaugeGroup SequenceIndex SequenceAverages RetainedVariational WalkLocal PairConcrete ConcretePairing RetainedUnit RetainedGauge MultiscaleAverages WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}

omit [CompactSpace G.carrier] in
/-- **The first term of `eq:unit-form` is the bracket of `eq:data-expansion`** at the rows `a_n⁻¹ X`. -/
theorem UnitFormData.blockOn_self_eq_dataActionForm {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) (ΩD : Set (Tor (ellT d.S.L d.S.mT))) (X : Form1 N (L * m)) :
    d.blockOn hG ΩD X X = dataActionForm (S := d.S) hG ΩD d.U d.J (d.embed X) := by
  have h : constraintMul d.S (retainedFunctionalData ΩD d.U d.J) = mulW (fun c : LBond d.S => (((c.ac : ℝ) : ℂ) ^ 2)⁻¹) := by
    unfold constraintMul
    exact congrArg mulW (funext fun c => by simp)
  rw [dataActionForm, h]
  rw [UnitFormData.blockOn, LinearMap.compl₁₂_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]

omit [CompactSpace G.carrier] in
/-- **The right side of `eq:unit-form`** in the terms of `eq:data-expansion`: the bracket at `a_n⁻¹ X`, the linear part at `hC̃^{(2)}(X)`, and `𝐆^{(2)}(X)`. -/
theorem UnitFormData.sumOn_self_eq {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) (ΩD : Set (Tor (ellT d.S.L d.S.mT))) (X : Form1 N (L * m)) :
    d.sumOn hG ΩD X X = dataActionForm (S := d.S) hG ΩD d.U d.J (d.embed X) -
      2 * pairForm1 (aC d.S) (dirichletH1 (S := d.S) hG ΩD d.U d.J (d.embed (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config X)))) d.J +
        unitGaugeForm L d.config d.gaugeSites X X := by
  have h : d.currentOn hG ΩD X X = pairForm1 (aC d.S) (dirichletH1 (S := d.S) hG ΩD d.U d.J (d.embed (unitH d.r L d.config d.sets.coarse (unitC2 d.r L d.config X)))) d.J := by
    rw [← unitC2Bilin_self]
    rfl
  simp only [UnitFormData.sumOn, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply]
  rw [d.blockOn_self_eq_dataActionForm, h, smul_eq_mul]

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The rows `a_n⁻¹ X` of a form of the unit lattice are the constraint of the field on the layer `n`** with the values of `X`. -/
theorem layerEmbed_eq_layerConstraint {n : ℕ} (hn : n + 1 ≤ S.k) (δ : Fin 4 × Site (S.cellNum n) → LieSpace hG) (X : Form1 N (S.L * S.cellNum (n + 1)))
    (hδ : ∀ b, LieSpace.val (δ b) = X b.1 (b.2.cast (S.L_mul_cellNum_succ (by omega)).symm)) :
    layerEmbed D.toSeqDom n (D.nn_toSeqDom_eq_L_mul_cellNum hn) X = D.layerConstraint hG n δ := by
  funext c
  by_cases hc : c.scale = n
  · rw [layerEmbed_apply_of_scale_eq X hc, layerConstraint, _root_.smul_apply, Pi.smul_apply, layerRows_apply_of_scale_eq δ hc, hδ, ← S.sp_eq_spacing n, ← Complex.ofReal_inv, Complex.coe_smul]
    subst hc
    dsimp only
    rw [Site.cast_rfl]
    exact congrArg (fun z ↦ (sp S.L S.k c.scale)⁻¹ • X c.1.2.2 z) (Site.cast_cast _ _ _).symm
  · rw [layerEmbed_apply_of_scale_ne X hc, D.layerConstraint_eq_zero hG δ hc]

end DomainSeq

omit [CompactSpace G.carrier] in
/-- The bracket and the linear part at the rows of a form of the unit lattice, along an equality of the sequences. -/
theorem dataActionForm_layerEmbed_of_eq {T T' : SeqDom} (h : T' = T) {n sz L m : ℕ} (e₁ : sz = SequenceAverages.N0 T') (e₂ : sz = SequenceAverages.N0 T)
    (nn₁ : nn (hS T') T'.mT T'.k n = L * m) (nn₂ : nn (hS T) T.mT T.k n = L * m) (U : Config N sz) (J : Form1 N sz)
    {ΩD' : Set (Tor (ellT T'.L T'.mT))} {ΩD : Set (Tor (ellT T.L T.mT))} (hΩ : HEq ΩD' ΩD) (X : Form1 N (L * m)) :
    dataActionForm (S := T') hG ΩD' (U.cast e₁) (Form1.cast e₁ J) (layerEmbed T' n nn₁ X) = dataActionForm (S := T) hG ΩD (U.cast e₂) (Form1.cast e₂ J) (layerEmbed T n nn₂ X) ∧
      pairForm1 (aC T') (dirichletH1 (S := T') hG ΩD' (U.cast e₁) (Form1.cast e₁ J) (layerEmbed T' n nn₁ X)) (Form1.cast e₁ J) =
        pairForm1 (aC T) (dirichletH1 (S := T) hG ΩD (U.cast e₂) (Form1.cast e₂ J) (layerEmbed T n nn₂ X)) (Form1.cast e₂ J) := by
  subst h
  obtain rfl := eq_of_heq hΩ
  exact ⟨rfl, rfl⟩

/-- **The lower bound of the second order of the least action on a support** (Core, `thm:unit-lattice`(i), in the terms of `eq:data-expansion`): the numbers depend on `L`, `G`, and `r`
only, and the block side `L^{m₁}` of the support has to be large. The fields `δ₁` and `δ₂` on the layer `n` are `X = C B` and `hC̃^{(2)}(X)`. -/
theorem SupportNumbers.exists_le_dataActionBracket [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) (hLo : Odd L) :
    ∃ (mMin : ℕ) (γ₀ a ϱ : ℝ), 0 < γ₀ ∧ 0 < a ∧ ∀ s : SupportNumbers hG L, mMin ≤ s.m₁ →
    ∀ {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {n : ℕ} (hn : n + 1 ≤ S.k), 1 ≤ n →
      s.IsCollared (D.truncate n) W → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → D.Ω (n + 2) = ∅ →
    ∀ {F : SupportField G W} {α : ℝ}, 0 < α → F ∈ regularFields D W hG α → (L : ℝ) ^ s.m₁ * α ≤ a →
    ∀ (B : (D.stepCoordinateSets n hn).starBonds → LieSpace hG) (X : Form1 N (S.L * S.cellNum (n + 1))),
      X = (D.stepData r n hn (F.extend 1).toConfig 0).proj (lieForm hG _ B) →
    ∀ δ₁ δ₂ : Fin 4 × Site (S.cellNum n) → LieSpace hG, (∀ b, LieSpace.val (δ₁ b) = X b.1 (b.2.cast (S.L_mul_cellNum_succ (by omega)).symm)) →
      (∀ b, LieSpace.val (δ₂ b) = unitH r S.L (D.stepData r n hn (F.extend 1).toConfig 0).config (D.stepCoordinateSets n hn).coarse
        (unitC2 r S.L (D.stepData r n hn (F.extend 1).toConfig 0).config X) b.1 (b.2.cast (S.L_mul_cellNum_succ (by omega)).symm)) →
      γ₀ * fluctPairing _ (LieSpace hG) B B ≤
        ((D.truncate n).dataActionBracket hG (retainedSupportInner (D.truncate n).toSeqDom s.m₁ s.R₁ (S.toTorus W)) ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0)
          (current (aC (D.truncate n).toSeqDom) hG ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0)) n δ₁).re -
        2 * (pairForm1 (aC (D.truncate n).toSeqDom) (dirichletH1 (S := (D.truncate n).toSeqDom) hG (retainedSupportInner (D.truncate n).toSeqDom s.m₁ s.R₁ (S.toTorus W))
          ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0) (current (aC (D.truncate n).toSeqDom) hG ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0))
          ((D.truncate n).layerConstraint hG n δ₂)) (current (aC (D.truncate n).toSeqDom) hG ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0))).re +
        (unitGaugeForm S.L (D.stepData r n hn (F.extend 1).toConfig 0).config (D.layer (n + 1) hn) X X).re := by
  have hL3 : 3 ≤ L := by omega
  have hLp : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hrM : 0 < avgHoloRadius r L := div_pos hr.pos (by positivity)
  obtain ⟨M₁, m₁, R₁, ϱ, γ₀, a₉, hγ₀, ha₉, H⟩ := unit_lattice_i_final_support hG G.isClosed_mats G.isConnected_carrier (Nat.one_le_iff_ne_zero.2 (NeZero.ne N))
    (SeqDom.torus L hLo hL3) hrM
  obtain ⟨αul, hαul, -, Hσ⟩ := retained_unit_linearising_step_of_support G G.isClosed_mats hG ((L - 1) / 2) (by omega) (avgHoloRadius r L) hrM
  obtain ⟨cl, hcl, Hl⟩ := retained_support_layerData_mem hG G.isClosed_mats L hL3
  obtain ⟨εr, hεr, Hr⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G G.isClosed_mats ((L - 1) / 2) (by omega)
  have hcp := regAvgSmallConst_pos (G := G) hr.pos (show 0 < L by omega)
  refine ⟨M₁ + (m₁ + (20 + 5 * R₁)), γ₀, min a₉ (min (αul / 2) (min cl (min εr (regAvgSmallConst G r L)))), ϱ, hγ₀,
    lt_min ha₉ (lt_min (half_pos hαul) (lt_min hcl (lt_min hεr hcp))), ?_⟩
  intro s hs S e he R _ D W n hn h1n h hϱ hΩ F α hα hF hαa B X hX δ₁ δ₂ hδ₁ hδ₂
  obtain rfl := h.L_eq
  obtain ⟨h1, h2, h3, h4, h5⟩ : (S.L : ℝ) ^ s.m₁ * α ≤ a₉ ∧ (S.L : ℝ) ^ s.m₁ * α ≤ αul / 2 ∧ (S.L : ℝ) ^ s.m₁ * α ≤ cl ∧ (S.L : ℝ) ^ s.m₁ * α ≤ εr ∧
      (S.L : ℝ) ^ s.m₁ * α ≤ regAvgSmallConst G r S.L := by
    simpa only [le_min_iff] using hαa
  have hS1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hm2 := s.two_le_m₁
  have hα2 : (S.L : ℝ) ^ 2 * α ≤ (S.L : ℝ) ^ s.m₁ * α := by gcongr
  have hα1 : α ≤ (S.L : ℝ) ^ s.m₁ * α := le_mul_of_one_le_left hα.le (one_le_pow₀ hS1)
  have hRM : 2 * S.L ≤ R * S.L ^ e := h.two_mul_L_le
  have hR := h.le_R
  have hLe : S.L ≤ S.L ^ e := Nat.le_self_pow (by have := h.m₁_le; omega) _
  have hRM4 : 4 * S.L ≤ R * S.L ^ e := Nat.mul_le_mul (by omega) hLe
  -- the first domain and the support
  have hΩ1 : (D.truncate n).Ω 1 = D.Ω 1 := D.truncate_Ω_of_le h1n
  have hcolD : RetainedSupportWideCollar D.toSeqDom s.m₁ s.R₂ (S.toTorus W) := fun x hx y hy ↦ h.isCollar x hx y (by rw [DomainSeq.toSeqDom_Ω, hΩ1]; exact hy)
  have hcol : RetainedSupportWideCollar (oldSeq D.toSeqDom n) s.m₁ s.R₂ (S.toTorus W) := fun x hx y hy ↦ hcolD x hx y (by
    have hy' : y ∈ (if 1 ≤ n then D.toSeqDom.Ω 1 else ∅) := hy
    rwa [ite_eq_left h1n] at hy')
  have hold1 : (oldSeq D.toSeqDom n).Ω 1 = D.toSeqDom.Ω 1 := ite_eq_left h1n
  have hWp := D.ef_preimage_toTorus W
  obtain ⟨W', hW'⟩ : ∃ W', W' = Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) := ⟨_, rfl⟩
  have hR₂ := s.collar_le_R₂
  have hR₂1 : 1 ≤ s.R₂ * S.L ^ s.m₁ := Nat.mul_pos (by omega) (pow_pos S.L_pos _)
  have hR₂3 : (3 : ℝ) ≤ (s.R₂ : ℝ) * (S.L : ℝ) ^ s.m₁ := by
    exact_mod_cast (show 3 ≤ s.R₂ by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  have hW3 : ∀ x, ∀ y ∈ D.toSeqDom.Ω 1, dist (D.toSeqDom.ef x) y ≤ 3 * sp D.toSeqDom.L D.toSeqDom.k 1 → x ∈ W' := fun x y hy hxy ↦ by
    by_contra hx
    have h6 := hcolD (D.toSeqDom.ef x) (fun hx' ↦ hx (by rw [hW', ← hWp]; exact hx')) y hy
    exact absurd (h6.trans_le hxy) (not_lt.2 (mul_le_mul_of_nonneg_right hR₂3 (sp_pos D.toSeqDom.Lpos 1).le))
  have hΩW : D.Ω n ⊆ W := (D.Ω_anti h1n).trans (hΩ1 ▸ (DomainSeq.supportCollar_iff.1 h.supportCollar).Ω_one_subset)
  -- the inner domain
  obtain ⟨ΩD, hΩD⟩ : ∃ ΩD, ΩD = retainedSupportInner (oldSeq D.toSeqDom n) s.m₁ s.R₁ (S.toTorus W) := ⟨_, rfl⟩
  have hwide : (oldSeq D.toSeqDom n).IsWide ΩD := hΩD ▸ retained_support_inner_wide_of_collar _ s.m₁ s.R₁ s.R₂ (one_le_two.trans hm2) (s.twentySeven_add_le hL) _ hcol
  have hcells : ∃ C : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT)), C ⊆ Lat (ellT D.toSeqDom.L D.toSeqDom.mT) (((D.toSeqDom.L ^ s.m₁ : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k 0) ∧
      ΩD = ⋃ c ∈ C, cell (((D.toSeqDom.L ^ s.m₁ : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k 0) c := by
    obtain ⟨C, hC, hE⟩ := retained_support_inner_grid (oldSeq D.toSeqDom n) s.m₁ s.R₁ (S.toTorus W)
    have hc : ((D.toSeqDom.L ^ s.m₁ : ℕ) : ℝ) * sp D.toSeqDom.L D.toSeqDom.k 0 = ((oldSeq D.toSeqDom n).L : ℝ) ^ s.m₁ * a0 (oldSeq D.toSeqDom n) := by
      simp [oldSeq, sp, a0]
    rw [hc]
    exact ⟨C, hC, hΩD.trans hE⟩
  have hnb : RetainedBaseNeighbourhood (oldSeq D.toSeqDom n) m₁ R₁ ΩD W' := by
    have hSep : (20 + 5 * (s.R₁ : ℝ)) * (S.L : ℝ) ^ s.m₁ * S.L ≤ ((R * S.L ^ e : ℕ) : ℝ) := by
      have h6 : (20 + 5 * s.R₁) * S.L ^ s.m₁ * S.L ≤ R * S.L ^ e := by
        calc (20 + 5 * s.R₁) * S.L ^ s.m₁ * S.L = S.L * (20 + 5 * s.R₁) * S.L ^ s.m₁ := by ring
          _ ≤ S.L * s.R₂ * S.L ^ s.m₁ := Nat.mul_le_mul_right _ ((Nat.le_of_add_right_le hR₂).trans (Nat.le_mul_of_pos_left _ S.L_pos))
          _ ≤ S.L ^ e := h.collar_le
          _ ≤ R * S.L ^ e := Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast h6
    have h7 := retained_support_inner_neighbourhood (oldSeq D.toSeqDom n) s.m₁ s.R₁ s.R₂ (one_le_two.trans hm2) (show 5 ≤ S.L by omega) hR₂ hSep (S.toTorus W) hcol
    rw [← hΩD] at h7
    have h8 : (20 + 5 * (R₁ : ℝ)) * (S.L : ℝ) ^ m₁ ≤ (20 + 5 * (s.R₁ : ℝ)) * (S.L : ℝ) ^ s.m₁ := by
      have h9 : (20 + 5 * R₁) * S.L ^ m₁ ≤ (20 + 5 * s.R₁) * S.L ^ s.m₁ := by
        calc (20 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ (20 + 5 * R₁) * S.L ^ m₁ := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le
          _ = S.L ^ (m₁ + (20 + 5 * R₁)) := by rw [← pow_add, add_comm]
          _ ≤ S.L ^ s.m₁ := Nat.pow_le_pow_right S.L_pos (by omega)
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      exact_mod_cast h9
    intro j hj y hy hy' hv x hx
    have h10 := h7 j hj y hy hy' hv x (hx.trans (mul_le_mul_of_nonneg_right h8 (sp_pos D.toSeqDom.Lpos j).le))
    rw [hW', ← hWp]
    exact h10
  have hnear : ∀ z, (∃ y ∈ D.toSeqDom.Ω (n + 1), dist z y ≤ 3 * sp D.toSeqDom.L D.toSeqDom.k (n + 1)) → z ∈ ΩD := by
    rintro z ⟨y, hy, hzy⟩
    rcases hwide with h6 | h6
    · exact h6 ▸ Set.mem_univ _
    · refine h6 z ⟨z, hold1 ▸ SeqDom.mem_Ω_one_of_dist h1n (by exact hn) hy (hzy.trans ?_), (dist_self z).le.trans (mul_nonneg (by norm_num) (sp_pos D.toSeqDom.Lpos 1).le)⟩
      rw [SeqDom.sp_succ, ← mul_assoc]
      have h7 : (3 : ℝ) * S.L ≤ ((R * S.L ^ e : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * S.L ≤ R * S.L ^ e)
      exact mul_le_mul_of_nonneg_right h7 (sp_pos D.toSeqDom.Lpos n).le
  -- the field
  obtain ⟨U, hU⟩ : ∃ U, U = (F.extend 1).toConfig.cast D.size_eq_N0 := ⟨_, rfl⟩
  have hUG : LatticeKappa.IsGField G U := hU ▸ (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)
  have hBd : RetainedBaseFieldBounds (S := D.toSeqDom) hG W' U α := by
    have h1 := ((supportedRegularField_toSupported_iff (D := D) hG α _ hα.le).2 hF).2
    rwa [SupportField.supportedConfigValue_toSupported, ← hU, ← hW'] at h1
  have hone : ∀ i x, ¬(x ∈ W' ∧ x + unit _ i ∈ W') → U i x = 1 := by
    rintro μ x' hx'
    subst hU hW'
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    rw [Config.cast_apply_cast]
    have hb : (μ, x) ∉ bondsIn W := fun h => hx' (by
      rw [mem_bondsIn] at h
      refine ⟨⟨x, h.1, rfl⟩, ?_⟩
      rw [← Site.cast_add_unit]
      exact ⟨_, h.2, rfl⟩)
    show ((F.extend 1 μ x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) = 1
    rw [SupportField.extend, dite_eq_right hb]
    rfl
  -- the setting of the coordinates
  have hmT : 2 ≤ D.toSeqDom.mT := (hm2.trans h.m₁_le).trans he
  have hempty : ∀ j, n + 1 < j → D.toSeqDom.Ω j = ∅ := fun j hj ↦
    (congrArg S.toTorus (Finset.subset_empty.1 (hΩ ▸ D.Ω_anti (show n + 2 ≤ j by omega)))).trans Scales.toTorus_empty
  have hdata := Hl D.toSeqDom rfl (fun j _ ↦ RetainedSmallField.level_size_all D.toSeqDom hmT j) hRM W'
    (fun x y hy hxy ↦ hW3 x y hy (hxy.trans (mul_le_mul_of_nonneg_right (by norm_num) (sp_pos D.toSeqDom.Lpos 1).le))) U α hα.le (hα2.trans h3) hUG hBd
  obtain ⟨σ, hcs, hbs, hV, -, -⟩ := Hσ D.toSeqDom rfl (n := n) (Mc := S.L) ⟨hn, hempty, hLe, hR⟩ le_rfl hW3 U hUG hBd hα.le (by linarith only [hα1, h2]) _ hdata rfl
  have hreal : σ.IsReal := vref_isReal D.toSeqDom hG hn U Hr hW3 hUG hBd hα.le (hα2.trans h4) hRM4 σ hV hbs
  have hs' := D.isUnitFormSetting_of_support hr hG hRM hα.le (hα1.trans h5) hF (fun _ ↦ hΩW) hn σ hcs (hU ▸ hV)
  have hlink := D.isFormLink hcs (fun b hb => (hbs b).2 hb) hG hn hs' (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig) ΩD
  set ee := D.nn_toSeqDom_eq_L_mul_cellNum hn
  set X₀ : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n) := ActStep.formOf (S := D.toSeqDom) ee _ B
  have hXc : Form1.cast ee X₀ = lieForm hG _ B := ActStep.cast_formOf (S := D.toSeqDom) ee B
  have hX0 : ∀ b ∉ bStarO D.toSeqDom n, X₀ b.1 b.2 = 0 := fun b hb => ActStep.formOf_of_notMem (S := D.toSeqDom) ee B fun hb' => hb (by
    rwa [D.starBonds_stepCoordinateSets n hn, D.bondsOf_unitStarBonds hn] at hb')
  have hXl : ∀ μ x, X₀ μ x ∈ G.lie := fun μ x => by
    rw [← Form1.cast_apply_cast ee X₀, hXc]
    exact lieForm_apply_mem B _ _
  have hX' : X = Form1.cast ee (σ.Cmap X₀) := by
    rw [hX, ← hXc]
    exact hlink.proj X₀ hX0
  -- the lower bound at the block size of the support
  have hM₁ : M₁ ≤ S.L ^ s.m₁ := (Nat.lt_pow_self (show 1 < S.L by omega)).le.trans (Nat.pow_le_pow_right S.L_pos (by omega))
  have hrad : avgHoloRadius r S.L ≤ r / (16 * Lr (hS D.toSeqDom)) := by
    have h6 : (S.L : ℝ) = Lr (hS D.toSeqDom) := by
      have h7 : S.L = 2 * hS D.toSeqDom + 1 := SequenceAverages.L_eq D.toSeqDom
      rw [Lr]
      exact_mod_cast h7
    rw [avgHoloRadius, h6]
  have key := H (reblockOf D.toSeqDom s.m₁ h.m₁_le) n rfl hn
    hM₁
    (hϱ.trans_eq (congrArg _ (retainedBaseReblock_R_mul_pow_mM D.toSeqDom h.m₁_le (retained_base_cells h.m₁_le)).symm)) (hempty (n + 2) (by omega)) ΩD hwide (Or.inr hcells) hnear W' hnb
    U α hα hUG hone hBd (by exact_mod_cast h1) hr.pos hr.logM_mem_lie hrad σ hV hcs hbs hreal X₀ hXl
  -- the form of the unit lattice in the terms of the bracket
  set d := D.stepData r n hn (F.extend 1).toConfig (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig) with hd
  have hf : (d.formsOn hG ΩD).form X X = RetainedUnit.unitForm hG D.toSeqDom n ΩD U (current (aC D.toSeqDom) hG U) σ (σ.Cmap X₀) := by
    rw [hX']
    refine (hlink.form _ _ (hlink.cmap X₀ hX0) (hlink.cmap X₀ hX0)).trans (((congrArg _ (two_mul _).symm).trans (inv_mul_cancel_left₀ two_ne_zero _)).trans ?_)
    rw [D.cast_current_spacing_zero, hU]
    rfl
  replace hf := (UnitFormData.formsOn_apply (hG := hG) (d := d) (ΩD := ΩD) X X).symm.trans hf
  rw [← two_mul, inv_mul_cancel_left₀ two_ne_zero] at hf
  obtain ⟨X₂, hX₂⟩ : ∃ X₂, X₂ = unitH r S.L d.config d.sets.coarse (unitC2 r S.L d.config X) := ⟨_, rfl⟩
  have hsum : d.sumOn hG ΩD X X = dataActionForm (S := oldSeq D.toSeqDom n) hG ΩD d.U d.J (layerEmbed (oldSeq D.toSeqDom n) n ee X) -
      2 * pairForm1 (aC (oldSeq D.toSeqDom n)) (dirichletH1 (S := oldSeq D.toSeqDom n) hG ΩD d.U d.J (layerEmbed (oldSeq D.toSeqDom n) n ee X₂)) d.J + unitGaugeForm S.L d.config d.gaugeSites X X :=
    hX₂ ▸ d.sumOn_self_eq ΩD X
  have hJ : Form1.cast (D.truncate n).size_eq_N0 (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig) =
      current (aC (D.truncate n).toSeqDom) hG ((F.extend 1).toConfig.cast (D.truncate n).size_eq_N0) := by
    rw [Form1.cast_current, aC, (D.truncate n).a0_toSeqDom]
  have t (Y : Form1 N (S.L * S.cellNum (n + 1))) := dataActionForm_layerEmbed_of_eq (hG := hG) (D.oldSeq_toSeqDom n) (D.size_eq_N0_oldSeq n) (D.truncate n).size_eq_N0 ee
    ((D.truncate n).nn_toSeqDom_eq_L_mul_cellNum hn) (F.extend 1).toConfig (current (S.spacing 0 : ℂ) hG (F.extend 1).toConfig) (ΩD' := ΩD)
    (ΩD := retainedSupportInner (D.truncate n).toSeqDom s.m₁ s.R₁ (S.toTorus W)) (heq_of_eq hΩD) Y
  rw [hJ] at t
  have t1 := (t X).1
  have t2 := (t X₂).2
  rw [(D.truncate n).layerEmbed_eq_layerConstraint hn δ₁ X hδ₁] at t1
  rw [(D.truncate n).layerEmbed_eq_layerConstraint hn δ₂ X₂ (hX₂ ▸ hδ₂)] at t2
  rw [hsum] at hf
  replace key := key.trans_eq (congrArg Complex.re (unitForm_reblock hG D.toSeqDom n s.m₁ h.m₁_le U (current (aC D.toSeqDom) hG U) ΩD σ _))
  replace key := key.trans_eq (congrArg Complex.re hf.symm)
  rw [Complex.add_re, Complex.sub_re] at key
  classical
  have hsq : fluctPairing _ (LieSpace hG) B B = ∑ b ∈ Finset.univ.filter (· ∈ σ.bStar), hs2 (X₀ b.1 b.2) := by
    rw [fluctPairing_self_eq_sum_hs2_lieForm, ← hXc, Form1.sum_cast_apply]
    refine (Finset.sum_filter_of_ne fun b _ hb => ?_).symm
    by_contra hb'
    refine hb ?_
    rw [hX0 b fun h => hb' ⟨(hbs b).2 h.1, fun ⟨c, hc, hcb⟩ => h.2 ⟨c, (hcs c).1 hc, hcb⟩⟩]
    simp [hs2, ntr]
  rw [hsq]
  refine key.trans (le_of_eq ?_)
  have t1' := congrArg Complex.re t1
  have t2' := congrArg Complex.re t2
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (fun a b ↦ a - 2 * b) t1' t2') rfl

end CoreLean.WilsonLoop

end
