module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.ReadingComparison

/-!
# The plaquettes of the continued centre

Core, `lem:third-gauge-regular`, `prop:third-pair-base`.

* `OperationFamily.IsReadingCutoff.isCutoffAt`: the cut-off in the unit of the layer of a site.
* `OperationFamily.IsReadingComparison.continuedCentre_sub_le`: the continued field and the moved gauge field of the argument on the outer reading set.
* `OperationFamily.IsReadingComparison.moved_plaq_le`, `OperationFamily.IsReadingComparison.continuedCentre_plaq_le`: the plaquettes of the two fields.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp LatticePaths OperationFamily

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The cut-off of the reading set near a site**, in the unit of the layer of the site (Core, `lem:third-gauge-regular`): the neighbours of the site lie at least in the layer below. -/
theorem OperationFamily.IsReadingCutoff.isCutoffAt {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) (x : Site C.size) :
    IsCutoffAt C.toScales (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x)) (42 * (C.L : ℝ) ^ 6) χ x := by
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hxi : x ∈ S.ℓ.Ω i := hi ▸ S.ℓ.toDomainSeq.toDomSeq.mem_sc x
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have h₀ : 0 < C.spacing 0 := C.spacing_pos 0
  have hs : C.spacing i = (C.L : ℝ) ^ i * C.spacing 0 := C.toScales.spacing_eq_pow_mul i
  obtain ⟨j, hj, hij, hyj⟩ : ∃ j ≤ n, i ≤ j + 1 ∧ ∀ y, dinf y x ≤ 1 → y ∈ S.ℓ.Ω j := by
    rcases Nat.eq_zero_or_pos i with h0 | h0
    · exact ⟨0, Nat.zero_le _, by omega, fun y _ ↦ (Finset.ext_iff.1 S.ℓ.toDomainSeq.Ω_zero y).2 (Finset.mem_univ y)⟩
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      refine ⟨j, by omega, le_rfl, fun y hy ↦ S.ℓ.mem_Ω_of_dinf_le hin hxi (hy.trans ?_)⟩
      exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pow_pos C.L_pos)) (Nat.pow_pos C.L_pos)
  have hpij : (C.L : ℝ) ^ i ≤ C.L * (C.L : ℝ) ^ j := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ hL₁ hij
  have hp₆ : (C.L : ℝ) * (42 * (C.L : ℝ) ^ 4) ≤ 42 * (C.L : ℝ) ^ 6 := by
    have h' : (C.L : ℝ) ^ 5 ≤ (C.L : ℝ) ^ 6 := pow_le_pow_right₀ hL₁ (by norm_num)
    have e : (C.L : ℝ) * (42 * (C.L : ℝ) ^ 4) = 42 * (C.L : ℝ) ^ 5 := by ring
    rw [e]
    linarith only [h']
  rw [← hi]
  refine ⟨h.mem_Icc, fun y hy p ↦ ?_, fun y hy ν p ↦ ?_⟩
  · have hd := h.diff_le j hj y (hyj y hy) p
    have e : C.spacing i * |(C.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y)| = (C.L : ℝ) ^ i * |χ (y + unit _ p) - χ y| := by
      rw [abs_mul, abs_of_pos (inv_pos.2 h₀), hs]
      field_simp
    change C.spacing i * |(C.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y)| ≤ _
    rw [e]
    calc (C.L : ℝ) ^ i * |χ (y + unit _ p) - χ y| ≤ C.L * (C.L : ℝ) ^ j * |χ (y + unit _ p) - χ y| := mul_le_mul_of_nonneg_right hpij (abs_nonneg _)
      _ = C.L * ((C.L : ℝ) ^ j * |χ (y + unit _ p) - χ y|) := mul_assoc _ _ _
      _ ≤ C.L * (42 * (C.L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hd (zero_le_one.trans hL₁)
      _ ≤ 42 * (C.L : ℝ) ^ 6 := hp₆
  · have hd := h.second_diff_le j hj y (hyj y hy) ν p
    obtain ⟨D, hD⟩ : ∃ D, D = χ (y + unit _ ν + unit _ p) - χ (y + unit _ ν) - (χ (y + unit _ p) - χ y) := ⟨_, rfl⟩
    rw [← hD] at hd
    have e : C.spacing i ^ 2 * |(C.spacing 0)⁻¹ * ((C.spacing 0)⁻¹ * (χ (y + unit _ ν + unit _ p) - χ (y + unit _ ν)) - (C.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y))| = ((C.L : ℝ) ^ i) ^ 2 * |D| := by
      rw [← mul_sub, ← hD, ← mul_assoc, abs_mul, abs_of_pos (mul_pos (inv_pos.2 h₀) (inv_pos.2 h₀)), hs]
      field_simp
    change C.spacing i ^ 2 * |(C.spacing 0)⁻¹ * ((C.spacing 0)⁻¹ * (χ (y + unit _ ν + unit _ p) - χ (y + unit _ ν)) - (C.spacing 0)⁻¹ * (χ (y + unit _ p) - χ y))| ≤ _
    rw [e]
    calc ((C.L : ℝ) ^ i) ^ 2 * |D| ≤ (C.L * (C.L : ℝ) ^ j) ^ 2 * |D| := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpij 2) (abs_nonneg _)
      _ = (C.L : ℝ) ^ 2 * (((C.L : ℝ) ^ j) ^ 2 * |D|) := by ring
      _ ≤ (C.L : ℝ) ^ 2 * (42 * (C.L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 42 * (C.L : ℝ) ^ 6 := by ring

/-- The reading neighbourhood lies in the domain of the argument (Core, `def:term-pieces`). -/
theorem OperationFamily.readingNbhd_subset_argument (S : OperationFamily G K T f c ϖ a C n) : S.A.readingNbhd ⊆ (C.pi n S.ℓ.ord_le).unionSites S.Yp ∩ (S.ℓ.support ∪ S.ℓ.treatedRegion S.ξ.treated) := fun x hx ↦ by
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨hst, hDY⟩ := S.h𝒟 S.D S.hD
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hg.outerStageDomains (D := S.D) hst
  have hx₁ : x ∈ S.A.Y₁ := by_contra fun h ↦ by
    have h' : (4 * C.L ^ S.A.𝔫.toBoundaryParams.eMc + 2) * C.L ^ n < dinf x x := hg.readingMargin hx x h
    rw [dinf_self] at h'
    exact absurd h' (Nat.not_lt_zero _)
  have k₁ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y₂ := h₂ hx₁
  have k₂ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y₃ := h₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ k₁)
  have k₃ : x ∈ (C.pi n S.ℓ.ord_le).unionSites S.D.Y := h₄ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 _ k₂)
  exact Finset.mem_inter.2 ⟨hDY ▸ k₃, (TermPieceChain.mem_readingNbhd.1 hx).2⟩

/-- The radius at a site of the layer `0` outside the components is the smallest one. -/
theorem OperationFamily.siteRadius_le_of_notMem (S : OperationFamily G K T f c ϖ a C n) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) {w : Site C.size} (hw : w ∈ S.A.outerReadingSet) (hw₁ : w ∉ S.ℓ.Ω 1) (x : Site C.size) :
    S.siteRadius w ≤ S.siteRadius x := by
  have hwr : w ∉ S.ξ.region := fun h ↦ hw₁ (S.ℓ.le_sc_iff.1 (S.one_le.trans (oldOrder_le_sc hw h)))
  have hw₀ : S.ℓ.toDomainSeq.toDomSeq.sc w = 0 := by
    by_contra h
    exact hw₁ (S.ℓ.le_sc_iff.1 (Nat.one_le_iff_ne_zero.2 h))
  rw [OperationFamily.siteRadius, ite_eq_right hwr, hw₀, OperationFamily.siteRadius]
  refine mul_le_mul ?_ (hmono 0 _ (Nat.zero_le _)) (S.hΦ.valid.ρ₀_nonneg 0) ?_
  · split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le_sub_left (Nat.zero_le _) _)
  · split_ifs
    · exact zero_le_one
    · positivity

/-- The gauge field of the argument is real. -/
theorem OperationFamily.field_isGField (S : OperationFamily G K T f c ϖ a C n) : LatticeKappa.IsGField G S.field := by
  rw [S.field_eq_base]
  exact S.centre.base.isGField_toConfig

/-- **The continued field and the moved gauge field of the argument** (Core, `lem:third-gauge-regular`): on the outer reading set they are equal at the bonds with an end in `Ω₁`. At the bonds of the layer `0`, where the continued field is the gauge field of the argument, they differ by a small multiple of the radius at the sites. -/
theorem OperationFamily.IsReadingComparison.continuedCentre_sub_le {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hR : ∀ x, S.siteRadius x ≤ 1) {μ : Fin 4} {w : Site C.size} (hb : (μ, w) ∈ bondsIn S.A.outerReadingSet) :
    (¬ (w ∉ S.ℓ.Ω 1 ∧ w + unit _ μ ∉ S.ℓ.Ω 1) → S.continuedCentre χ g 𝔥 μ w = S.cutCentre χ g 𝔥 μ w) ∧
      (w ∉ S.ℓ.Ω 1 → w + unit _ μ ∉ S.ℓ.Ω 1 → ‖(S.continuedCentre χ g 𝔥 μ w : Matrix (Fin N) (Fin N) ℂ) - S.cutCentre χ g 𝔥 μ w‖ ≤ 3 * (κ * S.siteRadius w) + κ * S.siteRadius (w + unit _ μ)) := by
  obtain ⟨hw, hw'⟩ := mem_bondsIn.1 hb
  refine ⟨fun hΩ ↦ ?_, fun hw₁ hw₁' ↦ ?_⟩
  · unfold OperationFamily.continuedCentre
    split_ifs with h₁
    · have e₁ : S.readingGauge χ g w = g w := by
        unfold OperationFamily.readingGauge
        rw [ite_eq_left ⟨by rw [h₁.1]; exact one_ne_zero, hw⟩]
      have e₂ : S.readingGauge χ g (w + unit _ μ) = g (w + unit _ μ) := by
        unfold OperationFamily.readingGauge
        rw [ite_eq_left ⟨by rw [h₁.2]; exact one_ne_zero, hw'⟩]
      have e₃ : expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field μ w = expMul (C.spacing 0 : ℂ) 𝔥 S.field μ w := by
        change expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ w : ℝ) : ℂ) • 𝔥 μ w)) * S.field μ w = _
        rw [h₁.1, Complex.ofReal_one, one_smul]
        rfl
      have e₄ : (g w)⁻¹ * S.link.field.toConfig μ w * ((g (w + unit _ μ))⁻¹)⁻¹ = expMul (C.spacing 0 : ℂ) 𝔥 S.field μ w := H.eqOn (μ, w) hb
      change _ = S.readingGauge χ g w * expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ y : ℂ)) 𝔥) S.field μ w * (S.readingGauge χ g (w + unit _ μ))⁻¹
      rw [e₁, e₂, e₃, ← e₄]
      group
    · rfl
  · have hsub : S.oldSites ⊆ S.nbhd := fun y hy ↦ by
      obtain ⟨X, hX, hyX⟩ := Label.mem_chainNbhd.1 hy
      exact Label.mem_chainNbhd.2 ⟨X, (Label.mem_componentsIn.1 hX).1, Label.oldNbhd_mono (by norm_num) hyX⟩
    have hnot {y : Site C.size} (hy : y ∈ S.A.outerReadingSet) : y ∉ S.oldSites := fun hyo ↦ (Finset.mem_sdiff.1 hy).2 (subset_siteNbhd _ _ (hsub hyo))
    have hP : S.continuedCentre χ g 𝔥 μ w = S.field μ w := by
      unfold OperationFamily.continuedCentre
      rw [ite_eq_left ⟨hw₁, hw₁'⟩, ite_eq_right fun k ↦ k.elim (hnot hw) (hnot hw')]
    have hg {y : Site C.size} (hy : y ∈ S.A.outerReadingSet) (hy₁ : y ∉ S.ℓ.Ω 1) : ‖(S.readingGauge χ g y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ * S.siteRadius y := by
      unfold OperationFamily.readingGauge
      split_ifs
      · exact H.gauge_le y hy hy₁
      · rw [Units.val_one, sub_self, norm_zero]
        exact mul_nonneg hκ₀ (S.siteRadius_nonneg y)
    have hgG (y : Site C.size) : S.readingGauge χ g y ∈ G.carrier := by
      unfold OperationFamily.readingGauge
      split_ifs
      · exact H.gauge_mem y
      · exact G.carrier.one_mem
    have hw₀ : S.ℓ.toDomainSeq.toDomSeq.sc w = 0 := by
      by_contra k
      exact hw₁ (S.ℓ.le_sc_iff.1 (Nat.one_le_iff_ne_zero.2 k))
    obtain ⟨X, hX⟩ : ∃ X : Matrix (Fin N) (Fin N) ℂ, X = (C.spacing 0 : ℂ) • (((χ w : ℝ) : ℂ) • 𝔥 μ w) := ⟨_, rfl⟩
    have hXn : ‖X‖ ≤ κ * S.siteRadius w := by
      have k₁ := H.unitNorm_le w hw w (by rw [Transports.d1_self]; exact Nat.zero_le _)
      rw [hw₀] at k₁
      have k₂ := (mul_norm_le_unitNorm (U := S.field) (c := 𝔥) (x := w) (C.spacing_pos 0).le μ).trans k₁
      have k₃ : |χ w| ≤ 1 := abs_le.2 ⟨by linarith only [(h.mem_Icc w).1], (h.mem_Icc w).2⟩
      rw [hX, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (C.spacing_pos 0).le, Real.norm_eq_abs]
      refine le_trans ?_ k₂
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) k₃) (C.spacing_pos 0).le
    have hE : ‖((expU (Complex.I • X) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (κ * S.siteRadius w) :=
      (norm_expU_I_smul_sub_one_le_two_mul (hXn.trans ((mul_le_of_le_one_right hκ₀ (hR w)).trans hκ₁))).trans (mul_le_mul_of_nonneg_left hXn (by norm_num))
    have hcut : S.cutCentre χ g 𝔥 μ w = S.readingGauge χ g w * (expU (Complex.I • X) * S.field μ w) * (S.readingGauge χ g (w + unit _ μ))⁻¹ := by
      change S.readingGauge χ g w * (expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ w : ℝ) : ℂ) • 𝔥 μ w)) * S.field μ w) * (S.readingGauge χ g (w + unit _ μ))⁻¹ = _
      rw [mul_smul, ← hX]
    obtain ⟨u, hu⟩ : ∃ u, u = S.readingGauge χ g w := ⟨_, rfl⟩
    obtain ⟨v, hv⟩ : ∃ v, v = S.readingGauge χ g (w + unit _ μ) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = S.field μ w := ⟨_, rfl⟩
    obtain ⟨E, hE'⟩ : ∃ E : (Matrix (Fin N) (Fin N) ℂ)ˣ, E = expU (Complex.I • X) := ⟨_, rfl⟩
    have huU : (u : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by rw [hu]; exact G.unitary _ (hgG _)
    have hvU : (v : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by rw [hv]; exact G.unitary _ (hgG _)
    have hWU : (W : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := by rw [hW]; exact G.unitary _ (S.field_isGField μ w)
    have hEW : ‖((E * W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - W‖ ≤ 2 * (κ * S.siteRadius w) := by
      have e : ((E * W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - W = 1 * ((E : Matrix (Fin N) (Fin N) ℂ) - 1) * W := by
        rw [Units.val_mul]
        noncomm_ring
      rw [e, opNorm_unitary_mul _ _ _ (Submonoid.one_mem _) hWU, hE']
      exact hE
    have hk₁ : ‖(u : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ * S.siteRadius w := by rw [hu]; exact hg hw hw₁
    have hk₂ : ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ κ * S.siteRadius (w + unit _ μ) := by rw [hv]; exact hg hw' hw₁'
    rw [hP, hcut, ← hu, ← hv, ← hW, ← hE']
    have hvi : ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := CoreLean.SupportCont.unitary_inv hvU
    have e₀ : (W : Matrix (Fin N) (Fin N) ℂ) - ((u * (E * W) * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) =
        ((W : Matrix (Fin N) (Fin N) ℂ) * ((v : Matrix (Fin N) (Fin N) ℂ) - 1) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 * (((u : Matrix (Fin N) (Fin N) ℂ) - 1)) * (((W * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) -
          (u : Matrix (Fin N) (Fin N) ℂ) * (((E * W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - W) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
      have hvv : (v : Matrix (Fin N) (Fin N) ℂ) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = 1 := Units.mul_inv v
      have e₁ : (W : Matrix (Fin N) (Fin N) ℂ) * ((v : Matrix (Fin N) (Fin N) ℂ) - 1) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = W - W * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := by
        rw [mul_sub, sub_mul, mul_assoc, hvv, mul_one]
      rw [e₁]
      simp only [Units.val_mul]
      noncomm_ring
    have hWv : ((W * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := CoreLean.SupportCont.unitary_mul hWU hvi
    rw [e₀]
    refine (norm_sub_le _ _).trans ?_
    have h₁ := norm_sub_le ((W : Matrix (Fin N) (Fin N) ℂ) * ((v : Matrix (Fin N) (Fin N) ℂ) - 1) * ((v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (1 * (((u : Matrix (Fin N) (Fin N) ℂ) - 1)) * (((W * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))
    rw [opNorm_unitary_mul _ _ _ hWU hvi, opNorm_unitary_mul _ _ _ (Submonoid.one_mem _) hWv] at h₁
    rw [opNorm_unitary_mul _ _ _ huU hvi]
    linarith only [h₁, hk₁, hk₂, hEW]

/-- The moved gauge field of the argument is real at the bonds of the outer reading set. -/
theorem OperationFamily.IsReadingComparison.cutCentre_mem {S : OperationFamily G K T f c ϖ a C n} (χ : Site C.size → ℝ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ) {μ : Fin 4} {w : Site C.size} (hb : (μ, w) ∈ bondsIn S.A.outerReadingSet) :
    S.cutCentre χ g 𝔥 μ w ∈ G.carrier := by
  have hgG (y : Site C.size) : S.readingGauge χ g y ∈ G.carrier := by
    unfold OperationFamily.readingGauge
    split_ifs
    · exact H.gauge_mem y
    · exact G.carrier.one_mem
  have hl : ((χ w : ℝ) : ℂ) • 𝔥 μ w ∈ G.lie := GaugeGroup.smul_mem_lie (G := G) (H.form_mem (μ, w) hb) (χ w)
  have hE : expU ((Complex.I * (C.spacing 0 : ℂ)) • (((χ w : ℝ) : ℂ) • 𝔥 μ w)) ∈ G.carrier := by
    rw [mul_smul]
    exact RetainedSmallField.expU_mem_of_lie (GaugeGroup.smul_mem_lie (G := G) hl (C.spacing 0))
  exact G.carrier.mul_mem (G.carrier.mul_mem (hgG w) (G.carrier.mul_mem hE (S.field_isGField μ w))) (G.carrier.inv_mem (hgG _))

/-- **The plaquettes of the gauge field of the argument moved by a cut form** (Core, `lem:third-gauge-regular`): they exceed those of the argument by a small multiple of the radius at the site. For the cut-off `1` the field is, up to the gauge, the third configuration. -/
theorem OperationFamily.IsReadingComparison.moved_plaq_le {S : OperationFamily G K T f c ϖ a C n} {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ κc : ℝ} (H : S.IsReadingComparison g 𝔥 κ) {χ' : Site C.size → ℝ} {g' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {μ ν : Fin 4} {x : Site C.size}
    (hg' : g' x ∈ G.carrier) (hχ' : IsCutoffAt C.toScales (C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x)) κc χ' x) (hμν : μ ≠ ν) (hx : x ∈ S.A.outerReadingSet) (hc : plaqCorners x μ ν ⊆ S.A.readingNbhd)
    (hreg : ∀ i, Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512) (hE : (1 + κc) * (κ * S.siteRadius x) ≤ 1 / 512) :
    hs ((plaq ((expMul (C.spacing 0 : ℂ) (scaleForm (fun y ↦ (χ' y : ℂ)) 𝔥) S.field).gauge g') μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      hs ((plaq S.field μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) + 10 * ((1 + κc) * κ) * (S.siteRadius x * (C.spacing 0 / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x)) ^ 2) := by
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hin : i ≤ n := hi ▸ S.ℓ.sc_le x
  have hxi : x ∈ S.ℓ.Ω i := hi ▸ S.ℓ.toDomainSeq.toDomSeq.mem_sc x
  have hr : 0 ≤ S.Φ.ρ.reg i := by
    have e : S.Φ.ρ.reg i = ϖ * S.Φ.ρ.ρ₀ i := by
      rw [S.hρ]
      rfl
    rw [e]
    exact mul_nonneg (K.hϖ₀.trans_le S.hϖ).le (S.hΦ.valid.ρ₀_nonneg i)
  have hp : hs ((plaq S.field μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ S.Φ.ρ.reg i * (C.spacing 0 / C.spacing i) ^ 2 := by
    refine (S.argument_plaq_le hin hμν (Label.chainOldΩ_subset_chainNewΩ i (S.A.h𝒳.Ω_subset_chainOldΩ i hxi)) (hc.trans S.readingNbhd_subset_argument)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hr ((S.factor_strict_mem n i).2.trans (by norm_num))) (sq_nonneg _)
  have hu := H.unitNorm_le x hx x (by rw [Transports.d1_self]; exact Nat.zero_le _)
  rw [← hi] at hχ' hu ⊢
  have h := centrePlaquetteAt (S := C.toScales) (U := S.field) (H := 𝔥) (g := g') (χ := χ') (x := x) (μ := μ) (ν := ν) (a := C.spacing i) (E := κ * S.siteRadius x) (t := S.Φ.ρ.reg i) (κ := κc) S.field_isGField hg' hχ' (C.toScales.spacing_monotone (Nat.zero_le i)) hu hp hr (hreg i) hE
  refine h.trans_eq ?_
  ring

/-- **The continued field and the moved gauge field of the argument on one bond near a site** (Core, `lem:third-gauge-regular`): the two fields differ only at the bonds of the layer `0`, hence only near sites of the layers `0` and `1`, whose units are at most `La_0`. -/
theorem OperationFamily.IsReadingComparison.continuedCentre_bond_le {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hR : ∀ x, S.siteRadius x ≤ 1) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) (p : ℕ) {σ : Fin 4} {w x : Site C.size} (hb : (σ, w) ∈ bondsIn S.A.outerReadingSet) (hwx : dinf x w ≤ 2) :
    hs ((S.continuedCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ) - (S.cutCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ)) ≤ 4 * κ * (S.siteRadius x * (C.L * (C.spacing 0 / C.spacing (S.ℓ.toDomainSeq.toDomSeq.sc x))) ^ p) := by
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hR₀ : 0 ≤ S.siteRadius x := S.siteRadius_nonneg x
  have hq₀ : 0 ≤ C.spacing 0 / C.spacing i := (div_pos (C.spacing_pos 0) (C.spacing_pos i)).le
  rw [← hi]
  obtain ⟨hw, hw'⟩ := mem_bondsIn.1 hb
  obtain ⟨k₁, k₂⟩ := H.continuedCentre_sub_le h hκ₀ hκ₁ hR hb
  by_cases hΩ : w ∉ S.ℓ.Ω 1 ∧ w + unit _ σ ∉ S.ℓ.Ω 1
  · refine (hs_le_opNorm (NeZero.pos N) _).trans ((k₂ hΩ.1 hΩ.2).trans ?_)
    have r₁ := mul_le_mul_of_nonneg_left (S.siteRadius_le_of_notMem hmono hw hΩ.1 x) hκ₀
    have r₂ := mul_le_mul_of_nonneg_left (S.siteRadius_le_of_notMem hmono hw' hΩ.2 x) hκ₀
    have hi₁ : i ≤ 1 := by
      by_contra hi₂
      have hx₂ : x ∈ S.ℓ.Ω (1 + 1) := S.ℓ.le_sc_iff.1 (by omega)
      have hsn : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := S.ℓ.sc_le x
      have hn₂ : 1 + 1 ≤ n := by omega
      refine hΩ.1 (S.ℓ.mem_Ω_of_dinf_le hn₂ hx₂ ?_)
      rw [dinf_comm]
      refine hwx.trans ?_
      have hp₁ : 1 ≤ C.M := Nat.one_le_pow _ _ C.L_pos
      have hp₂ : 1 ≤ C.L ^ 1 := Nat.one_le_pow _ _ C.L_pos
      exact (by norm_num : 2 ≤ 27 * 1 * 1).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp₁) hp₂)
    have hs₁ : 1 ≤ (C.L * (C.spacing 0 / C.spacing i)) ^ p := by
      have e : C.spacing 0 / C.spacing i = ((C.L : ℝ) ^ (i - 0))⁻¹ := C.spacing_div_spacing_eq_inv_pow (Nat.zero_le i)
      refine one_le_pow₀ ?_
      rw [e, Nat.sub_zero, ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
      exact (pow_le_pow_right₀ hL₁ hi₁).trans_eq (pow_one _)
    have r₃ : 4 * κ * (S.siteRadius x * 1) ≤ 4 * κ * (S.siteRadius x * (C.L * (C.spacing 0 / C.spacing i)) ^ p) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs₁ hR₀) (by positivity)
    linarith only [r₁, r₂, r₃]
  · rw [k₁ hΩ, sub_self, CoreLean.SupportCont.hs_zero]
    positivity

/-- **The plaquettes of the continued field on the outer reading set** (Core, `lem:third-gauge-regular`): a plaquette with a corner in `Ω₁` has the bounds of the argument with a part of the room. -/
theorem OperationFamily.IsReadingComparison.continuedCentre_plaq_le {S : OperationFamily G K T f c ϖ a C n} {χ : Site C.size → ℝ} (h : S.IsReadingCutoff χ) {g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔥 : Form1 N C.size} {κ : ℝ} (H : S.IsReadingComparison g 𝔥 κ)
    (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1) (hR : ∀ x, S.siteRadius x ≤ 1) (hmono : ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j) (hreg : ∀ i, Real.sqrt N * S.Φ.ρ.reg i ≤ 1 / 512) (hE : (1 + 42 * (C.L : ℝ) ^ 6) * κ ≤ 1 / 512)
    (ht : 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) + 16 * κ * (C.L : ℝ) ^ 2 ≤ K.ϖ₀ / 256) {μ ν : Fin 4} {x : Site C.size} (hμν : μ ≠ ν) (hc : plaqCorners x μ ν ⊆ S.A.outerReadingSet) :
    ∀ l ≤ n, x ∈ S.ℓ.Ω l → hs ((plaq (S.continuedCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ (S.Φ.ρ.factor .strict n l + 2⁻¹ ^ (n - l) / 128) * S.Φ.ρ.reg l * (C.spacing 0 / C.spacing l) ^ 2 := by
  intro l hl hxl
  obtain ⟨i, hi⟩ : ∃ i, i = S.ℓ.toDomainSeq.toDomSeq.sc x := ⟨_, rfl⟩
  have hL₁ : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hR₀ : 0 ≤ S.siteRadius x := S.siteRadius_nonneg x
  have c₁ : x ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c₂ : x + unit _ μ ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c₃ : x + unit _ ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c₄ : x + unit _ μ + unit _ ν ∈ plaqCorners x μ ν := by simp [plaqCorners]
  have c₅ : x + unit _ ν + unit _ μ ∈ plaqCorners x μ ν := by rw [add_right_comm]; exact c₄
  have hread : plaqCorners x μ ν ⊆ S.A.readingNbhd := hc.trans Finset.sdiff_subset
  have hgG : S.readingGauge χ g x ∈ G.carrier := by
    unfold OperationFamily.readingGauge
    split_ifs
    · exact H.gauge_mem x
    · exact G.carrier.one_mem
  have hcut := H.moved_plaq_le (χ' := χ) (g' := S.readingGauge χ g) hgG (h.isCutoffAt x) hμν (hc c₁) hread hreg (by
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) (hR x)).trans hE)
  -- the difference on one bond
  have hbond {σ : Fin 4} {w : Site C.size} (hw : w ∈ plaqCorners x μ ν) (hw' : w + unit _ σ ∈ plaqCorners x μ ν) :
      hs ((S.continuedCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ) - (S.cutCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ)) ≤ 4 * κ * (S.siteRadius x * (C.L * (C.spacing 0 / C.spacing i)) ^ 2) := by
    rw [hi]
    exact H.continuedCentre_bond_le h hκ₀ hκ₁ hR hmono 2 (mem_bondsIn.2 ⟨hc hw, hc hw'⟩) ((dinf_le_one_of_mem_plaqCorners hμν c₁ hw).trans (by norm_num))
  have hUG (σ : Fin 4) (w : Site C.size) : (S.continuedCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ := G.unitary _ (h.continuedCentre_mem H σ w)
  have hWG {σ : Fin 4} {w : Site C.size} (hw : w ∈ plaqCorners x μ ν) (hw' : w + unit _ σ ∈ plaqCorners x μ ν) : (S.cutCentre χ g 𝔥 σ w : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    G.unitary _ (H.cutCentre_mem χ (mem_bondsIn.2 ⟨hc hw, hc hw'⟩))
  have hdiff := CoreLean.SupportCont.hs_plaq_sub_le (S.continuedCentre χ g 𝔥) (S.cutCentre χ g 𝔥) μ ν x (fun W hW ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl <;> exact hUG _ _) (fun W hW ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with rfl | rfl | rfl | rfl
    · exact hWG c₁ c₂
    · exact hWG c₂ c₄
    · exact hWG c₃ c₅
    · exact hWG c₁ c₃)
  have b₁ := hbond c₁ c₂
  have b₂ := hbond c₂ c₄
  have b₃ := hbond c₃ c₅
  have b₄ := hbond c₁ c₃
  have hsum : hs ((plaq (S.continuedCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ hs ((plaq (S.continuedCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ) - (plaq (S.cutCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ)) + hs ((plaq (S.cutCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) :=
    (le_of_eq_of_le (congrArg hs (sub_add_sub_cancel _ _ _).symm) (hs_add_le _ _))
  have hw (i' l' : ℕ) (hil : i' ≤ l') : 16 ^ (l' - i') * (S.Φ.ρ.reg l' * (C.spacing 0 / C.spacing l') ^ 2) ≤ S.Φ.ρ.reg i' * (C.spacing 0 / C.spacing i') ^ 2 := S.reg_mul_pow_le hil
  have hfin := S.add_siteRadius_mul_le (w := fun j ↦ (C.spacing 0 / C.spacing j) ^ 2) (fun j ↦ sq_nonneg _) hw (x := x) (q := hs ((plaq S.field μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1)) (t := 10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) + 16 * κ * (C.L : ℝ) ^ 2)
    (fun l' hl' hx' ↦ S.argument_plaq_le hl' hμν hx' (hread.trans S.readingNbhd_subset_argument)) ht l hl hxl
  refine le_trans ?_ hfin
  rw [← hi] at hcut ⊢
  have e : (10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) + 16 * κ * (C.L : ℝ) ^ 2) * (S.siteRadius x * (C.spacing 0 / C.spacing i) ^ 2) =
      10 * ((1 + 42 * (C.L : ℝ) ^ 6) * κ) * (S.siteRadius x * (C.spacing 0 / C.spacing i) ^ 2) + 4 * (4 * κ * (S.siteRadius x * (C.L * (C.spacing 0 / C.spacing i)) ^ 2)) := by ring
  rw [e]
  change hs ((plaq (S.cutCentre χ g 𝔥) μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ _ at hcut
  linarith only [hsum, hdiff, hcut, b₁, b₂, b₃, b₄]

end CoreLean.WilsonLoop

end
