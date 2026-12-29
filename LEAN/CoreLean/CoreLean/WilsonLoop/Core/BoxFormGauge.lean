module

public import CoreLean.WilsonLoop.Core.BoxQuadraticLower
public import CoreLean.WilsonLoop.Core.WilsonTermsExpansion
public import CoreLean.WilsonLoop.Core.LastStagePair
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.StageInvariance

/-!
# The quadratic form of the box at a gauge transform of the base

The action of the last stage does not change under a gauge transformation of the data. The expansions of the action at a base and at its gauge transform therefore have the same terms of the
first order, and their quadratic forms differ by the error of the expansion.

* `HasSupportMovedMinimiser.exists_abs_boxForm_gauge_sub_le`: the comparison of the quadratic forms.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SequenceIndex RegularAverages GaugeGroup RetainedVariational

/-- Two expansions of the second order of one function with the same constant term, valid for small `t > 0` and at `t = 1`, have quadratic terms which differ by at most four times the error. -/
theorem abs_sub_le_of_two_expansions {f : ℝ → ℂ} {a F F' : ℂ} {Q Q' E t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖f t - a - t * F - ((1 / 2 * (t ^ 2 * Q) : ℝ) : ℂ)‖ ≤ E * t ^ 2) (h' : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖f t - a - t * F' - ((1 / 2 * (t ^ 2 * Q') : ℝ) : ℂ)‖ ≤ E * t ^ 2)
    (h₁ : ‖f 1 - a - F - ((1 / 2 * Q : ℝ) : ℂ)‖ ≤ E) (h₁' : ‖f 1 - a - F' - ((1 / 2 * Q' : ℝ) : ℂ)‖ ≤ E) : |Q - Q'| ≤ 4 * E := by
  have hF : F = F' := by
    by_contra hne
    have hpos : 0 < ‖F - F'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hE : 0 ≤ E := (norm_nonneg _).trans h₁
    have key : ∀ t : ℝ, 0 < t → t ≤ t₀ → ‖F - F'‖ ≤ t * (2 * E + |Q| + |Q'|) := fun t ht htt => by
      have e : (t : ℂ) * (F - F') = (f t - a - t * F' - ((1 / 2 * (t ^ 2 * Q') : ℝ) : ℂ)) - (f t - a - t * F - ((1 / 2 * (t ^ 2 * Q) : ℝ) : ℂ)) + ((1 / 2 * (t ^ 2 * Q') - 1 / 2 * (t ^ 2 * Q) : ℝ) : ℂ) := by
        push_cast; ring
      have h1 : t * ‖F - F'‖ ≤ E * t ^ 2 + E * t ^ 2 + |1 / 2 * (t ^ 2 * Q') - 1 / 2 * (t ^ 2 * Q)| := by
        have h2 : ‖(t : ℂ) * (F - F')‖ = t * ‖F - F'‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        rw [← h2, e]
        refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (h' t ht htt) (h t ht htt))) (le_of_eq ?_))
        rw [Complex.norm_real, Real.norm_eq_abs]
      have h3 : |1 / 2 * (t ^ 2 * Q') - 1 / 2 * (t ^ 2 * Q)| ≤ t ^ 2 * (|Q| + |Q'|) := by
        rw [show 1 / 2 * (t ^ 2 * Q') - 1 / 2 * (t ^ 2 * Q) = t ^ 2 * (1 / 2 * (Q' - Q)) by ring, abs_mul, abs_of_nonneg (sq_nonneg t)]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have := abs_sub Q' Q
        have h5 := abs_nonneg Q; have h6 := abs_nonneg Q'
        linarith only [this, h5, h6]
      refine le_of_mul_le_mul_left ?_ ht
      calc t * ‖F - F'‖ ≤ E * t ^ 2 + E * t ^ 2 + t ^ 2 * (|Q| + |Q'|) := h1.trans (add_le_add_right h3 _)
        _ = _ := by ring
    have hS : 0 < 2 * E + |Q| + |Q'| + 1 := by positivity
    have h7 := key (min t₀ (‖F - F'‖ / (2 * (2 * E + |Q| + |Q'| + 1)))) (lt_min ht₀ (by positivity)) (min_le_left _ _)
    have h8 : min t₀ (‖F - F'‖ / (2 * (2 * E + |Q| + |Q'| + 1))) * (2 * E + |Q| + |Q'|) ≤ ‖F - F'‖ / 2 := by
      refine (mul_le_mul (min_le_right _ _) (by linarith only : 2 * E + |Q| + |Q'| ≤ 2 * E + |Q| + |Q'| + 1) (by positivity) (by positivity)).trans (le_of_eq ?_)
      field_simp
    linarith only [h7, h8, hpos]
  subst hF
  have e : ((1 / 2 * (Q - Q') : ℝ) : ℂ) = (f 1 - a - F - ((1 / 2 * Q' : ℝ) : ℂ)) - (f 1 - a - F - ((1 / 2 * Q : ℝ) : ℂ)) := by push_cast; ring
  have h2 : |1 / 2 * (Q - Q')| ≤ E + E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans (add_le_add h₁' h₁)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h2
  linarith only [h2]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The field `B'` conjugated by the values of a gauge transformation at the first ends of the bonds. -/
def conjField {S : Scales} (v : Site S.size → G.carrier) (B' : ∀ i, Fin 4 × Site (S.cellNum i) → Mat) (i : ℕ) (b : Fin 4 × Site (S.cellNum i)) : Mat :=
  if hi : i ≤ S.k then Ad (v ((S.cells i hi).centre b.2) : GLN) (B' i b) else B' i b

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)

theorem boxFieldRows_smul (t : ℝ) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) : hX.boxFieldRows hL 𝔫 (fun i b => (t : ℂ) • B' i b) = (t : ℂ) • hX.boxFieldRows hL 𝔫 B' := by
  funext c
  change (hX.boxFieldExt hL (fun i b => (t : ℂ) • B' i b)) _ _ = (t : ℂ) • hX.boxFieldExt hL B' _ _
  unfold boxFieldExt
  split_ifs
  · rfl
  · rw [smul_zero]

/-- The quadratic form is homogeneous of the second degree. -/
theorem boxForm_smul (hG : G.LieInput) (V₀ : Data G C.toScales) (U₀ : GField G C.size) (r B₆ t : ℝ) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) :
    hX.boxForm hL 𝔫 hG V₀ U₀ r B₆ (fun i b => (t : ℂ) • B' i b) = t ^ 2 * hX.boxForm hL 𝔫 hG V₀ U₀ r B₆ B' := by
  unfold boxForm
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [boxFieldRows_smul, DomainSeq.supportBackgroundDeriv_smul, D1_smul, hs_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [show C.spacing 0 ^ 2 * (|t| * hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv hG (ℓ.componentSupport X) V₀ U₀ r B₆ (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) =
    |t| * (C.spacing 0 ^ 2 * hs (D1 ((C.spacing 0 : ℝ) : ℂ) U₀.toConfig ((hX.stageLocalSeq hL 𝔫 P.depth).supportBackgroundDeriv hG (ℓ.componentSupport X) V₀ U₀ r B₆ (hX.boxFieldRows hL 𝔫 B')) p.2.1 p.2.2 p.1)) by ring, mul_pow, sq_abs]
  ring

/-- The data moved by the conjugated field at the gauge transform of the base are the gauge transform of the moved data. -/
theorem expMul_conjField (hG : G.LieInput) (v : Site C.size → G.carrier) (W₀ : Data G C.toScales) {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) {i : ℕ} (hi : i ≤ C.k) (μ : Fin 4) (x : Site (C.cellNum i)) :
    Data.expMul hG (hX.boxLieField hL hG (conjField v B')) (W₀.gauge v) i μ x = (Data.expMul hG (hX.boxLieField hL hG B') W₀).gauge v i μ x := by
  have hconj : conjField v B' i (μ, x) = Ad (v ((C.cells i hi).centre x) : GLN) (B' i (μ, x)) := dite_eq_left hi
  rw [Data.gauge_apply_of_le _ _ hi, Data.expMul_apply, Data.gauge_apply_of_le _ _ hi]
  apply Subtype.ext
  change ((LieSpace.expChart (hX.boxLieField hL hG (conjField v B') i (μ, x)) : G.carrier) : GLN) * ((v ((C.cells i hi).centre x) : GLN) * (W₀ i μ x : GLN) * (v ((C.cells i hi).centre (x + unit _ μ)) : GLN)⁻¹) =
    (v ((C.cells i hi).centre x) : GLN) * (((LieSpace.expChart (hX.boxLieField hL hG B' i (μ, x)) : G.carrier) : GLN) * (W₀ i μ x : GLN)) * (v ((C.cells i hi).centre (x + unit _ μ)) : GLN)⁻¹
  have he : ((LieSpace.expChart (hX.boxLieField hL hG (conjField v B') i (μ, x)) : G.carrier) : GLN) =
      (v ((C.cells i hi).centre x) : GLN) * ((LieSpace.expChart (hX.boxLieField hL hG B' i (μ, x)) : G.carrier) : GLN) * (v ((C.cells i hi).centre x) : GLN)⁻¹ := by
    by_cases hb : (μ, x) ∈ hX.boxBonds hL i hi
    · have h1 := hB i hi _ hb
      have h2 : conjField v B' i (μ, x) ∈ G.lie := by rw [hconj]; exact GaugeGroup.Ad_mem_lie (v _).2 h1
      rw [LieSpace.expChart, LieSpace.expChart]
      change expU (Complex.I • LieSpace.val _) = _ * expU (Complex.I • LieSpace.val _) * _
      rw [hX.val_boxLieField hL hb h2, hX.val_boxLieField hL hb h1, hconj, ← Ad_smul, expU_conj]
    · rw [hX.boxLieField_of_notMem hL hb, hX.boxLieField_of_notMem hL hb, LieSpace.expChart_zero]
      simp
  rw [he]
  group

theorem conjField_smul (v : Site C.size → G.carrier) (t : ℝ) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) :
    conjField v (fun i b => (t : ℂ) • B' i b) = fun i b => (t : ℂ) • conjField v B' i b := by
  funext i b
  unfold conjField
  split_ifs
  · rw [Ad_smul]
  · rfl

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {a : ℝ}

/-- **The weighted action of the last stage does not change under a gauge transformation of the data.** -/
theorem plaquetteActionOn_localMinimiser_gauge (hS : 𝔫.MinimiserSetting K hr hG eMc) (ha0 : 0 ≤ a) (ha : a ≤ K.a₁v) {W : Data G C.toScales}
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W a) (v : Site C.size → G.carrier) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.localMinimiser hL 𝔫 P.depth (W.gauge v)).extend 1).toConfig =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig := by
  have H₀ := hS.minimiserHyp_stageLocalSeq hX hL P.depth
  have hmin := H₀.minimalOrbit.isMinimal_of_isCritical H₀.two_mul_L_le H₀.containsLayerBlocks ha0 (ha.trans hS.a₁v_eq.ge) hW (isCritical_localMinimiser hS ha hW).1
  obtain ⟨u, hu⟩ := exists_gauge_eq_localMinimiser (hX := hX) (hL := hL) hS ha ((isRegularData_gauge_iff _ _ _ W v a).2 hW) ((isMinimal_gauge_iff _ _ _ _ _ W _ v).2 hmin)
  have hb : EqOnBondsIn (ℓ.componentSupport X) ((hX.localMinimiser hL 𝔫 P.depth (W.gauge v)).extend 1).toConfig
      (((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig.gauge fun x => ((u * v) x : GLN)) := fun b hb => by
    rw [GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb, hu, SupportField.gauge_gauge, Config.gauge, GField.toConfig_apply, SupportField.extend_of_mem 1 _ hb]
    rfl
  refine sum_congr rfl fun p hp => ?_
  by_cases hζ : ℓ.boxShellActionWeight P.toOperationParams X p = 0
  · rw [hζ, Complex.ofReal_zero, zero_mul, zero_mul]
  have hc : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.componentSupport X := fun c hc => by
    have h1 := mem_sdiff.1 (hX.plaqCorners_subset_boxShellRegion (mem_plaquettesIn.1 hp).1.ne hζ hc)
    exact hX.mem_componentSupport_of_notMem_oldNbhd (componentInterior_subset _ h1.1) h1.2
  rw [← actionTerm_gauge ((hX.localMinimiser hL 𝔫 P.depth W).extend 1).toConfig fun x => ((u * v) x : GLN), actionTerm, actionTerm, plaq_congr_of_bondsIn hb hc]

end Label.IsSmallOld

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {eMc : ℕ}

/-- **The quadratic form of the box at a gauge transform of the base**: in the setting of the expansion of the action of the last stage, let the data `W₀` be regular with a constant `ε₁`,
`C₁ε₁ ≤ ε`, and let the data moved by `B'` be regular with `ε`. Then the quadratic forms for `B'` at `(W₀, U₀)` and for the conjugated field at the gauge transform of `(W₀, U₀)` by any
gauge transformation `v` differ by at most `4C₀(MR_{h+1})⁴N(δ³ + αδ²)`. -/
theorem HasSupportMovedMinimiser.exists_abs_boxForm_gauge_sub_le (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ ε₀ s₀ C₀ C₁ : ℝ, 0 < ε₀ ∧ 0 < s₀ ∧ 0 ≤ C₀ ∧ 1 ≤ C₁ ∧ ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      ∀ ε ε₁ : ℝ, 0 < ε₁ → C₁ * ε₁ ≤ ε → ε ≤ ε₀ → ∀ (W₀ : Data G C.toScales) (U₀ : GField G C.size),
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W₀ ε₁ →
      IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W₀ (SupportField.restrict _ U₀) →
      ∀ (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Mat) (δ : ℝ), 0 < δ → δ ≤ s₀ → (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ δ) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B') W₀) ε →
      ∀ α : ℝ, 0 ≤ α → Real.sqrt N * α ≤ 1 / 512 →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), ℓ.boxShellActionWeight P.toOperationParams X p ≠ 0 →
        (plaqDev U₀ p : ℝ) ≤ α * (C.spacing 0 / C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 2) →
      ∀ v : Site C.size → G.carrier,
      |hX.boxForm hL 𝔫 𝔫.cubeTest.hG W₀ U₀ (Kd.Cd * ε) Kd.B₆ B' - hX.boxForm hL 𝔫 𝔫.cubeTest.hG (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ (conjField v B')| ≤
        4 * (C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (δ ^ 3 + α * δ ^ 2)) := by
  obtain ⟨ε₀, s₀, C₀, hε₀, hs₀, hC₀, h⟩ := hS.exists_norm_boxShellAction_expansion_le hMc
  obtain ⟨c, C₁, hc, hC₁, hdata⟩ := exists_isRegularData_expMul hr hG L
  have ha₁ := K.a₁v_pos
  refine ⟨min ε₀ (min c K.a₁v), s₀, C₀, C₁, lt_min hε₀ (lt_min hc ha₁), hs₀, hC₀, by linarith only [hC₁], ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P X hX ε ε₁ hε₁ hεε₁ hεle W₀ U₀ hW₀ hU₀ B' δ hδ hδs hB' hW₁ α hα hNα hpl v
  have hεε₀ := hεle.trans (min_le_left _ _)
  have hεc := (hεle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεa := (hεle.trans (min_le_right _ _)).trans (min_le_right _ _)
  have h1ε : ε₁ ≤ ε := (le_mul_of_one_le_left hε₁.le (by linarith only [hC₁])).trans hεε₁
  have hε : 0 < ε := hε₁.trans_le h1ε
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  set E := C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * (δ ^ 3 + α * δ ^ 2) with hE
  have hBt (t : ℝ) (ht : 0 < t) : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, (t : ℂ) • B' i b ∈ G.lie ∧ ‖(t : ℂ) • B' i b‖ ≤ t * δ := fun i hi b hb => by
    refine ⟨?_, ?_⟩
    · exact G.smul_mem_lie (hB' i hi b hb).1 t
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]; exact mul_le_mul_of_nonneg_left (hB' i hi b hb).2 ht.le
  have hconj (t : ℝ) (ht : 0 < t) : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, conjField v (fun i b => (t : ℂ) • B' i b) i b ∈ G.lie ∧ ‖conjField v (fun i b => (t : ℂ) • B' i b) i b‖ ≤ t * δ := fun i hi b hb => by
    rw [show conjField v (fun i b => (t : ℂ) • B' i b) i b = Ad (v ((C.cells i hi).centre b.2) : GLN) ((t : ℂ) • B' i b) from dite_eq_left hi]
    exact ⟨GaugeGroup.Ad_mem_lie (v _).2 (hBt t ht i hi b hb).1, (SmallPlaquettes.norm_Ad_unitary G (v _).2 _).le.trans (hBt t ht i hi b hb).2⟩
  -- the two expansions at the data moved by `tB'`
  have key (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) (hreg : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀) ε) :
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X)
          ((hX.localMinimiser hL 𝔫 P.depth (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀)).extend 1).toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) U₀.toConfig -
        t * (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG (ℓ.componentSupport X) W₀ U₀ (Kd.Cd * ε) Kd.B₆ (ℓ.boxShellActionWeight P.toOperationParams X) (hX.boxFieldRows hL 𝔫 B') -
        ((1 / 2 * (t ^ 2 * hX.boxForm hL 𝔫 𝔫.cubeTest.hG W₀ U₀ (Kd.Cd * ε) Kd.B₆ B') : ℝ) : ℂ)‖ ≤ E * t ^ 2 ∧
      ‖plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X)
          ((hX.localMinimiser hL 𝔫 P.depth (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀)).extend 1).toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) U₀.toConfig -
        t * (hX.stageLocalSeq hL 𝔫 P.depth).actionFirstOrder 𝔫.cubeTest.hG (ℓ.componentSupport X) (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ (ℓ.boxShellActionWeight P.toOperationParams X) (hX.boxFieldRows hL 𝔫 (conjField v B')) -
        ((1 / 2 * (t ^ 2 * hX.boxForm hL 𝔫 𝔫.cubeTest.hG (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ (conjField v B')) : ℝ) : ℂ)‖ ≤ E * t ^ 2 := by
    have hδt : t * δ ≤ s₀ := (mul_le_of_le_one_left hδ.le ht1).trans hδs
    have hEt : C₀ * (C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth * ((t * δ) ^ 3 + α * (t * δ) ^ 2) ≤ E * t ^ 2 := by
      have h3 : (t * δ) ^ 3 + α * (t * δ) ^ 2 ≤ (δ ^ 3 + α * δ ^ 2) * t ^ 2 := by
        have h4 : t * (t ^ 2 * δ ^ 3) ≤ 1 * (t ^ 2 * δ ^ 3) := mul_le_mul_of_nonneg_right ht1 (by positivity)
        linarith only [h4]
      rw [hE, mul_assoc _ _ (t ^ 2)]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    constructor
    · have h5 := h C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ W₀ _ U₀ (hW₀.mono h1ε) hreg hU₀ (fun i b => (t : ℂ) • B' i b) (t * δ) (mul_pos ht hδ) hδt (hBt t ht) ⟨fun _ _ _ _ _ _ => rfl⟩ α hα hNα hpl
      rw [← hX.boxForm_smul hL 𝔫 𝔫.cubeTest.hG W₀ U₀ (Kd.Cd * ε) Kd.B₆ t B', ← DomainSeq.actionFirstOrder_smul, ← hX.boxFieldRows_smul hL 𝔫]
      exact h5.trans hEt
    · have h5 := h C hL 𝔫 h𝔫 n ℓ P X hX ε hε hεε₀ (W₀.gauge v) ((Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀).gauge v) (U₀.gauge v)
        ((isRegularData_gauge_iff _ _ _ W₀ v ε).2 (hW₀.mono h1ε)) ((isRegularData_gauge_iff _ _ _ _ v ε).2 hreg)
        ((isMinimal_gauge_iff _ _ _ _ _ W₀ _ v).2 hU₀) (conjField v fun i b => (t : ℂ) • B' i b) (t * δ) (mul_pos ht hδ) hδt (hconj t ht)
        ⟨fun i hi b _ _ _ => (hX.expMul_conjField hL 𝔫.cubeTest.hG v W₀ (fun i hi b hb => (hBt t ht i hi b hb).1) hi b.1 b.2).symm⟩ α hα hNα
        (fun p hp hζ => (plaqDev_gauge U₀ v p).symm ▸ hpl p hp hζ)
      rw [hX.plaquetteActionOn_localMinimiser_gauge hL 𝔫 h𝔫 hε.le hεa hreg v, plaquetteActionOn_eq_of_eqOnBondsIn_gauge (U := (U₀.gauge v).toConfig) (V := U₀.toConfig) (u := fun x => (v x : GLN)) fun b _ => rfl,
        Label.IsSmallOld.conjField_smul] at h5
      rw [← hX.boxForm_smul hL 𝔫 𝔫.cubeTest.hG (W₀.gauge v) (U₀.gauge v) (Kd.Cd * ε) Kd.B₆ t (conjField v B'), ← DomainSeq.actionFirstOrder_smul, ← hX.boxFieldRows_smul hL 𝔫]
      exact h5.trans hEt
  have hsmall (t : ℝ) (ht : 0 < t) (ht0 : t ≤ min 1 (ε₁ / δ)) : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀) ε := by
    have h6 : t * δ ≤ ε₁ := (le_div_iff₀ hδ).1 (ht0.trans (min_le_right _ _))
    refine (hdata rfl _ H.two_mul_L_le (h𝔫.stageSupport hX hL P.depth) (by linarith [K.two_le_eM₁]) (by have := K.twentyOne_mul_le_R₂; omega) hε₁.le (h1ε.trans hεc) hW₀ _ fun i hi b _ _ _ => ?_).mono hεε₁
    by_cases hb : b ∈ hX.boxBonds hL i hi
    · rw [hX.val_boxLieField hL hb (hBt t ht i hi b hb).1]
      exact (hBt t ht i hi b hb).2.trans h6
    · rw [hX.boxLieField_of_notMem hL hb, map_zero, norm_zero]
      exact hε₁.le
  have h1 := key 1 one_pos le_rfl (by simpa only [Complex.ofReal_one, one_smul] using hW₁)
  simp only [Complex.ofReal_one, one_pow, one_mul, mul_one] at h1
  exact abs_sub_le_of_two_expansions (lt_min one_pos (div_pos hε₁ hδ))
    (f := fun t => plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X)
      ((hX.localMinimiser hL 𝔫 P.depth (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG fun i b => (t : ℂ) • B' i b) W₀)).extend 1).toConfig)
    (fun t ht ht0 => (key t ht (ht0.trans (min_le_left _ _)) (hsmall t ht ht0)).1) (fun t ht ht0 => (key t ht (ht0.trans (min_le_left _ _)) (hsmall t ht ht0)).2)
    (by simpa only [Complex.ofReal_one] using h1.1) (by simpa only [Complex.ofReal_one] using h1.2)

end CoreLean.WilsonLoop
