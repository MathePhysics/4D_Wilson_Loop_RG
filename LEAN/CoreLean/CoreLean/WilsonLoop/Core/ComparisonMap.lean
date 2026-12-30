module

public import CoreLean.WilsonLoop.Core.ComplexComparisonExistence
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.RelativeForm

/-!
# The configurations at complex data over one gauge field, as a map of the rows

Core, `prop:comparison`(ii), (iii), `lem:two-moves-comparison`: near regular data the minimiser at complex data is `(e^{ia₀H(b)}V)^{w(b)}` on the support, for the minimiser `V` of the regular data and the rows
`b` of the data. The maps `H` and `w` are holomorphic, real at real rows, and their differences at two rows are bounded by the difference of the rows, with the decay of `eq:comparison`.

* `IsComparisonMap`: these properties of the maps `H` and `w`.
* `MinimiserConstants.IsMinimalOrbit.exists_isComparisonMap`: the maps exist at a regular centre.
* `IsComparisonMap.relative`: **the configurations at two rows are smooth moves of each other, of the size of the difference of the rows**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex Lattices WalkFamilies _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The maps of the comparison** (Core, `prop:comparison`(ii), (iii), `lem:two-moves-comparison`) on the polydisc of the rows of the radius `s`: `U(b) = (e^{ia₀H(b)}V)^{w(b)}` on `W`. -/
structure IsComparisonMap {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (W : Finset (Site S.size)) (V : GField G S.size) (δ C C' s : ℝ)
    (U : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size) (H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size)
    (w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Prop where
  /-- `U(b) = (e^{ia₀H(b)}V)^{w(b)}` with the bounds `eq:comparison`. -/
  isMove : ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s, IsComplexComparisonMove D W V δ C C' b (U b) (H b) (w b)
  /-- The difference of the forms at two rows (`eq:two-moves-comparison`). -/
  sub_le : ∀ b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ (μ ν : Fin 4) (x : Site S.size),
    S.spacing (D.toDomSeq.sc x) * ‖H b₂ μ x - H b₁ μ x‖ + S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig ν (H b₂ μ - H b₁ μ) x‖ ≤
      C * retainedComparisonMoment D.toSeqDom δ univ (b₂ - b₁) (blockPoint (x.cast D.size_eq_N0))
  /-- The quotient of the transformations at two rows. -/
  gauge_sub_le : ∀ b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ x : Site S.size,
    ‖((w b₂ x * (w b₁ x)⁻¹ : GLN) : Mat) - 1‖ ≤ C' * (C * retainedComparisonMoment D.toSeqDom δ univ (b₂ - b₁) (blockPoint (x.cast D.size_eq_N0)))
  /-- `H` is holomorphic. -/
  analyticAt_form : ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ μ x, AnalyticAt ℂ (fun b ↦ H b μ x) b
  /-- `w` is holomorphic. -/
  analyticAt_gauge : ∀ b ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ x, AnalyticAt ℂ (fun b ↦ (w b x : Mat)) b
  /-- At real rows `H` has its values in `𝔤`. -/
  form_mem : ∀ b ∈ rowPolydisc G (LBond D.toSeqDom) s, ∀ μ x, H b μ x ∈ G.lie
  /-- At real rows `w` has its values in `G`. -/
  gauge_mem : ∀ b ∈ rowPolydisc G (LBond D.toSeqDom) s, ∀ x, w b x ∈ G.carrier
  /-- `D^*D` and the Laplacian of the difference of the forms at two rows, with the bound of `sub_le`. -/
  sub_second_le : ∀ b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s, ∀ (μ : Fin 4) (x : Site S.size),
    S.spacing (D.toDomSeq.sc x) ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) V.toConfig (D1 (S.spacing 0 : ℂ) V.toConfig (H b₂ - H b₁)) μ x‖ + S.spacing (D.toDomSeq.sc x) ^ 3 * ‖Lap (S.spacing 0 : ℂ) V.toConfig ((H b₂ - H b₁) μ) x‖ ≤
      C * retainedComparisonMoment D.toSeqDom δ univ (b₂ - b₁) (blockPoint (x.cast D.size_eq_N0))

/-- **The maps of the comparison exist at a regular centre** (Core, `prop:comparison`): for the minimiser at complex data formed at the centre `Z`, over the minimiser of the data of `Z`, at the rows of the
radius `s ≤ a₁/9`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_isComparisonMap [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} (hK : K.IsMinimalOrbit hr hG) (Kd : BackgroundFieldNumbers) :
    ∃ δ C C' ϱ c₀ : ℝ, 0 < δ ∧ 0 ≤ C ∧ 0 ≤ C' ∧ 0 < c₀ ∧
      ∀ ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R] ⦃D : DomainSeq S e he R⦄, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) →
      ∀ ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄ (W : D.Support K.eM₁ heM₁ K.R₂) ⦃a a₁ s : ℝ⦄, a ≤ c₀ → a₁ ≤ a → 0 ≤ s → 9 * s ≤ a₁ →
      ∀ ⦃Z : MinimiserCentre G S⦄, D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → IsRegularData hr D W.sites Z.data a → Z.radius = Kd.Cd * a₁ → Z.bound = Kd.B₆ →
      ∃ H w, IsComparisonMap D W.sites ((axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v Z.data).extend 1) δ C C' s
        (fun b ↦ D.complexAxialMinimiser hG W.sites Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) H w := by
  obtain ⟨Q, ϱ, c₀, hc₀, hc₀Q, hfam⟩ := hK.exists_comparisonFamily Kd
  refine ⟨Q.δ₂, 2 * Q.B₆, Q.Ctm, ϱ, c₀, Q.δ₂_pos, by have := Q.B₆_nonneg; positivity, Q.Ctm_pos.le, hc₀, ?_⟩
  intro S e he R _ D hD hϱ heM₁ W a a₁ s hac ha₁a hs hsa Z hZ hZa hrad hbd
  obtain ⟨Ω, φ, w, hφ, hmove⟩ := hfam hD hϱ W hac ha₁a le_rfl hs (by linarith) hZ hZa hrad hbd hZa (fun c ↦ by simp)
  have hd := D.size_eq_N0
  have hsρ : s ≤ Q.ρ := by linarith
  have hin {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) := rowPolydiscC_mono hsρ hb
  refine ⟨fun b ↦ Form1.cast hd.symm (φ b), fun b (x : Site S.size) ↦ w b (x.cast hd), hmove, fun b₁ hb₁ b₂ hb₂ μ ν x ↦ ?_, fun b₁ hb₁ b₂ hb₂ x ↦ ?_, fun b hb μ x ↦ ?_, fun b hb x ↦ hφ.analyticOnNhd_gauge _ b (hin hb),
    fun b hb μ x ↦ ?_, fun b hb x ↦ hφ.gauge_mem_carrier b ⟨hb.1, hb.2.trans hsρ⟩ _, fun b₁ hb₁ b₂ hb₂ μ x ↦ ?_⟩
  · obtain ⟨H, hH⟩ : ∃ H, H = Form1.cast hd.symm (φ b₂ - φ b₁) := ⟨_, rfl⟩
    have hHc : φ b₂ - φ b₁ = Form1.cast hd H := by rw [hH, Form1.cast_cast, Form1.cast_rfl]
    have hsub (μ) (x) : Form1.cast hd.symm (φ b₂) μ x - Form1.cast hd.symm (φ b₁) μ x = H μ x := by rw [hH]; simp only [Form1.cast_apply_eq, Pi.sub_apply]
    have hsub' : Form1.cast hd.symm (φ b₂) μ - Form1.cast hd.symm (φ b₁) μ = H μ := funext fun x ↦ hsub μ x
    have h := hφ.sub_size_le b₁ (hin hb₁) b₂ (hin hb₂) (x.cast hd)
    rw [D.sc_toSeqDom_cast, D.sp_toSeqDom, hHc] at h
    simp only [retainedBackgroundGradient, PairConcrete.aC, D.a0_toSeqDom, Dfw_cast, Form1.cast_apply_cast] at h
    rw [hsub, hsub']
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ H i x) μ) (S.spacing_pos _).le) (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 ↦ Dfw (S.spacing 0 : ℂ) _ i.1 (H i.2) x) (ν, μ))
      (sq_nonneg _))) h
  · obtain ⟨A, -, hA⟩ := hφ.exists_relative_move b₁ (hin hb₁) b₂ (hin hb₂)
    exact (le_add_of_nonneg_left (mul_nonneg (sp_pos D.toSeqDom.Lpos _).le (norm_nonneg _))).trans (hA (x.cast hd))
  · have h := hφ.analyticOnNhd b (hin hb)
    have h2 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h μ) (x.cast hd)
    simpa only [Form1.cast_apply_eq] using h2
  · rw [Form1.cast_apply_eq]
    exact hφ.mem_lie b ⟨hb.1, hb.2.trans hsρ⟩ _ _
  · obtain ⟨H, hH⟩ : ∃ H, H = Form1.cast hd.symm (φ b₂ - φ b₁) := ⟨_, rfl⟩
    have hHc : φ b₂ - φ b₁ = Form1.cast hd H := by rw [hH, Form1.cast_cast, Form1.cast_rfl]
    have hsub : Form1.cast hd.symm (φ b₂) - Form1.cast hd.symm (φ b₁) = H := by
      rw [hH]
      funext μ x
      simp only [Form1.cast_apply_eq, Pi.sub_apply]
    have h := hφ.sub_second_le b₁ (hin hb₁) b₂ (hin hb₂) (x.cast hd)
    rw [D.sc_toSeqDom_cast, D.sp_toSeqDom, hHc] at h
    simp only [PairConcrete.aC, D.a0_toSeqDom, Ds2_D1_cast, Lap_cast] at h
    rw [hsub]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Ds2 (S.spacing 0 : ℂ) _ (D1 (S.spacing 0 : ℂ) _ H) i x) μ) (pow_nonneg (S.spacing_pos _).le 3))
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ Lap (S.spacing 0 : ℂ) _ (H i) x) μ) (pow_nonneg (S.spacing_pos _).le 3))) h

namespace DomainSeq

variable {S : Scales} {W : Finset (Site S.size)}

/-- The form of the relative move is holomorphic in the forms of the two moves and the transformation of the first, where the forms are small. -/
theorem analyticAt_relativeForm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {H₁ H₂ : E → Form1 N S.size} {w₁ : E → Site S.size → GLN} {p : E} (h₁ : ∀ μ x, AnalyticAt ℂ (fun q ↦ H₁ q μ x) p)
    (h₂ : ∀ μ x, AnalyticAt ℂ (fun q ↦ H₂ q μ x) p) (hw : ∀ x, AnalyticAt ℂ (fun q ↦ (w₁ q x : Mat)) p) (hs : ∀ μ, ∀ x ∈ W, S.spacing 0 * ‖H₂ p μ x‖ + S.spacing 0 * ‖H₁ p μ x‖ ≤ 1 / 16) (μ : Fin 4)
    (x : Site S.size) : AnalyticAt ℂ (fun q ↦ relativeForm S W (H₁ q) (H₂ q) (w₁ q) μ x) p := by
  unfold relativeForm
  split_ifs with hx
  swap
  · exact analyticAt_const
  refine ((hw x).mul (analyticAt_movedForm (A := H₂) (𝔄 := fun q ↦ -H₁ q) (S.spacing_pos 0) (h₂ μ x) (h₁ μ x).neg ?_)).mul (hw x).val_units_inv
  rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
  linarith [hs μ x hx, Real.log_two_gt_d9]

/-- The form of the relative move has its values in `𝔤` for real moves. -/
theorem relativeForm_mem_lie (hG : G.LieInput) {H₁ H₂ : Form1 N S.size} {w₁ : Site S.size → GLN} (h₁ : ∀ μ x, H₁ μ x ∈ G.lie) (h₂ : ∀ μ x, H₂ μ x ∈ G.lie) (hw : ∀ x, w₁ x ∈ G.carrier)
    (hs : ∀ μ, ∀ x ∈ W, S.spacing 0 * ‖H₂ μ x‖ + S.spacing 0 * ‖H₁ μ x‖ ≤ 1 / 16) (μ : Fin 4) (x : Site S.size) : relativeForm S W H₁ H₂ w₁ μ x ∈ G.lie := by
  unfold relativeForm
  split_ifs with hx
  swap
  · exact G.zero_mem_lie
  refine G.Ad_mem_lie (hw x) (movedForm_mem_lie hG (S.spacing_pos 0) (h₂ μ x) (G.neg_mem_lie (h₁ μ x)) ?_)
  rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
  linarith [hs μ x hx]

end DomainSeq

namespace IsComparisonMap

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V : GField G S.size} {δ C C' s : ℝ} {U : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Config N S.size}
  {H : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size} {w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- A configuration at rows of the polydisc is a small smooth move of the gauge field. -/
theorem isSmoothLayerMove (h : IsComparisonMap D W V δ C C' s U H w) (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e) (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ))
    (hs₀ : 0 ≤ s) {b : LBond D.toSeqDom → Mat} (hb : b ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
    D.IsSmoothLayerMove G W V.toConfig (fun _ ↦ (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s))) (H b) (w b) (U b) :=
  (h.isMove b hb).isSmoothLayerMove.mono subset_rfl fun x _ ↦ mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 hs₀ fun c ↦
    ((norm_le_pi_norm b c).trans hb.2).trans (le_mul_of_one_le_right hs₀ (Real.one_le_exp (mul_nonneg (by positivity) (D.siteDist_nonneg _ _))))) hC) (by linarith)

/-- **The configurations at two rows are smooth moves of each other** (Core, `lem:two-moves-comparison`, with the first differences), of the size of the difference of the rows, with its decay. -/
theorem relative [NeZero N] (hG : G.LieInput) (h : IsComparisonMap D W V δ C C' s U H w) (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e)
    (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) (hs₀ : 0 ≤ s) (hs : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256) {b₁ b₂ : LBond D.toSeqDom → Mat}
    (hb₁ : b₁ ∈ rowPolydiscC G (LBond D.toSeqDom) s) (hb₂ : b₂ ∈ rowPolydiscC G (LBond D.toSeqDom) s) {κ : Site S.size → ℝ} (hκ : ∀ x ∈ W, 0 ≤ κ x)
    (hg : ∀ x ∈ W, D.RowGrowthLE (b₂ - b₁) (δ / 2) (κ x) (SmallFieldBlocks.bc D.toDomSeq x)) :
    D.IsSmoothLayerMove G W (U b₁) (fun x ↦ 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * κ x)))) (DomainSeq.relativeForm S W (H b₁) (H b₂) (w b₁)) (fun x ↦ w b₂ x * (w b₁ x)⁻¹) (U b₂) := by
  have hm {x : Site S.size} (hx : x ∈ W) : C * retainedComparisonMoment D.toSeqDom δ univ (b₂ - b₁) (blockPoint (x.cast D.size_eq_N0)) ≤ C * (8 * summationC1 S.L (1 / 2) (δ / 2) * κ x) :=
    mul_le_mul_of_nonneg_left (DomainSeq.retainedComparisonMoment_le_of_rowGrowthLE hδ hRM hr1 (hκ x hx) (hg x hx)) hC
  have hm₀ {x : Site S.size} (hx : x ∈ W) : 0 ≤ C * (8 * summationC1 S.L (1 / 2) (δ / 2) * κ x) := by
    have := hκ x hx; have := summationC1_nonneg S.L (1 / 2) (δ / 2); positivity
  have hle {x : Site S.size} (hx : x ∈ W) : C * (8 * summationC1 S.L (1 / 2) (δ / 2) * κ x) ≤ (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * κ x)) := by nlinarith only [hm₀ hx, hC']
  refine (h.isSmoothLayerMove hδ hC hC' hRM hr1 hs₀ hb₁).relative hG (GField.isGField_toConfig V) (h.isSmoothLayerMove hδ hC hC' hRM hr1 hs₀ hb₂) (fun _ _ ↦ hs) (fun _ _ ↦ hs) (fun x hx μ ↦ ?_) (fun ν μ x hc ↦ ?_) fun x hx ↦ ?_
  · exact ((le_add_of_nonneg_right (by positivity)).trans (h.sub_le b₁ hb₁ b₂ hb₂ μ 0 x)).trans ((hm hx).trans (hle hx))
  · have hx := (mem_bondsIn.1 hc).1
    exact ((le_add_of_nonneg_left (mul_nonneg (S.spacing_pos _).le (norm_nonneg _))).trans (h.sub_le b₁ hb₁ b₂ hb₂ μ ν x)).trans ((hm hx).trans (hle hx))
  · refine (h.gauge_sub_le b₁ hb₁ b₂ hb₂ x).trans ((mul_le_mul_of_nonneg_left (hm hx) hC').trans ?_)
    linarith [hm₀ hx]

end IsComparisonMap

end CoreLean.WilsonLoop

end
