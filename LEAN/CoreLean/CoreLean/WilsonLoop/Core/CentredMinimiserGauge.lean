module

public import CoreLean.CubeCovGc
public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.DataGauge
public import CoreLean.WilsonLoop.Core.StageCellGauge
public import CoreLean.WilsonLoop.Core.VariationalCovariance

/-!
# The minimiser at transformed complex data

Core, `lem:minimiser-function`(iv), `eq:data-covariance`: the minimiser at the data `h𝖣h⁻¹`, for a function `h = eh₀` on the determining set with `h₀` in `G` and `e` near `1` in `G^c`, is the transform of the minimiser at `𝖣` by the
continuation `h̄` of `h` which is constant on the blocks.

* `HasSupportMovedMinimiser.exists_centredMinimiser_gauge_eq`: **the covariance**.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transform of complex data** by a gauge transformation `u` of the fine lattice: on `T^{(i)}`, `i ≤ k`, the transform by the values of `u` at the centres of the cells (Core, `lem:average`(iii), `lem:minimiser-function`(iv)). -/
def ComplexData.gauge {S : Scales} (V : ComplexData N S) (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : ComplexData N S :=
  fun i ↦ if hi : i ≤ S.k then (V i).gauge fun y ↦ u ((S.cells i hi).centre y) else V i

theorem ComplexData.gauge_apply_of_le {S : Scales} (V : ComplexData N S) (u : Site S.size → GLN) {i : ℕ} (hi : i ≤ S.k) : V.gauge u i = (V i).gauge fun y ↦ u ((S.cells i hi).centre y) :=
  dite_eq_left hi

/-- The transform of data with values in `G` by a transformation with values in `G`. -/
theorem Data.toComplex_gauge {S : Scales} (V : Data G S) (u : Site S.size → G.carrier) : (V.gauge u).toComplex = V.toComplex.gauge fun x ↦ (u x : GLN) := by
  funext i
  by_cases hi : i ≤ S.k
  · rw [ComplexData.gauge_apply_of_le _ _ hi]
    funext μ y
    rw [Data.toComplex_apply, Data.gauge_apply_of_le _ _ hi]
    rfl
  · funext μ y
    rw [Data.toComplex_apply, Data.gauge_apply_of_not_le _ _ hi, ComplexData.gauge, dite_eq_right hi, Data.toComplex_apply]

/-- The product of two small exponentials with exponents in `𝔤^c`. -/
theorem exists_expU_mul_expU_eq (hG : G.LieInput) {X Y : Mat} (hX : X ∈ G.lieC) (hY : Y ∈ G.lieC) (h : ‖X‖ + ‖Y‖ ≤ 1 / 16) :
    ∃ Z ∈ G.lieC, ‖Z‖ ≤ 3 / 2 * (‖X‖ + ‖Y‖) ∧ expU (Complex.I • X) * expU (Complex.I • Y) = expU (Complex.I • Z) := by
  have hX₀ := norm_nonneg X
  have hY₀ := norm_nonneg Y
  refine ⟨psi X Y, psi_mem_lieC hG hX hY (by linarith) (by linarith), norm_psi_le_mul (by linarith), ?_⟩
  ext1
  rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi (by linarith [Real.log_two_gt_d9])]

/-- **A transformed move of a bond variable** (Core, the proof of `lem:minimiser-function`(iv)): if `W = e^{iB}V` with `V` in `G`, and `h₁`, `h₂` lie in `G`, then `(e^{il₁}h₁)W(e^{il₂}h₂)⁻¹ = e^{iY}h₁Vh₂⁻¹` with `Y` in `𝔤^c`, of the size
of `l₁`, `B` and `l₂`. -/
theorem exists_gauged_move_eq (hG : G.LieInput) {l₁ l₂ B : Mat} {V h₁ h₂ : GLN} (hl₁ : l₁ ∈ G.lieC) (hl₂ : l₂ ∈ G.lieC) (hB : B ∈ G.lieC) (hV : V ∈ G.carrier) (hh₁ : h₁ ∈ G.carrier) (hh₂ : h₂ ∈ G.carrier) {η : ℝ} (h₁η : ‖l₁‖ ≤ η)
    (h₂η : ‖l₂‖ ≤ η) (hBη : ‖B‖ ≤ η) (hη : η ≤ 1 / 64) :
    ∃ Y ∈ G.lieC, ‖Y‖ ≤ 6 * η ∧ expU (Complex.I • l₁) * h₁ * (expU (Complex.I • B) * V) * (expU (Complex.I • l₂) * h₂)⁻¹ = expU (Complex.I • Y) * (h₁ * V * h₂⁻¹) := by
  have hl₂' : -l₂ ∈ G.lieC := (G.lieCSubmodule hG).neg_mem hl₂
  have hV' : h₁ * V * h₂⁻¹ ∈ G.carrier := mul_mem (mul_mem hh₁ hV) (inv_mem hh₂)
  have hB' := G.opNorm_Ad hh₁ B
  have hl' : ‖Ad (h₁ * V * h₂⁻¹) (-l₂)‖ = ‖l₂‖ := (G.opNorm_Ad hV' _).trans (norm_neg _)
  obtain ⟨Z, hZ, hZn, eZ⟩ := exists_expU_mul_expU_eq hG hl₁ (G.Ad_mem_lieC_of_mem hh₁ hB) (by linarith)
  obtain ⟨Y, hY, hYn, eY⟩ := exists_expU_mul_expU_eq hG hZ (G.Ad_mem_lieC_of_mem hV' hl₂') (by linarith)
  refine ⟨Y, hY, by linarith, ?_⟩
  have e (g : GLN) (X : Mat) : expU (Complex.I • Ad g X) = g * expU (Complex.I • X) * g⁻¹ := by
    rw [expU_conj, Ad_smul]
  have e₂ : expU (Complex.I • -l₂) = (expU (Complex.I • l₂))⁻¹ := by rw [smul_neg, expU_inv]
  rw [← eY, ← eZ, e, e, e₂]
  group

/-- **A transformed move of data** (Core, the proof of `lem:minimiser-function`(iv)): if `V = e^{iB}V₀` with `‖B‖ ≤ η`, and `u = e^{iλ}h₀` with `‖λ‖ ≤ η`, then `V^u` is a move of `V₀^{h₀}` by at most `6η`. -/
theorem _root_.CoreLean.GaugeGroup.IsMoveOn.gauge_data (hG : G.LieInput) {S : Scales} {i : ℕ} (hi : i ≤ S.k) {T : Finset (Fin 4 × Site (S.cellNum i))} {V₀ : Data G S} {V : ComplexData N S} {h₀ : Site S.size → G.carrier}
    {g : Site S.size → GLN} {η : ℝ} (hη : η ≤ 1 / 64) (hV : G.IsMoveOn T (V₀.toComplex i) η (V i)) (hg : ∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) :
    G.IsMoveOn T ((V₀.gauge h₀).toComplex i) (6 * η) (V.gauge (fun x ↦ g x * (h₀ x : GLN)) i) := by
  intro b hb
  obtain ⟨B, hB, hBη, eB⟩ := hV b hb
  obtain ⟨l₁, hl₁, hn₁, e₁⟩ := hg ((S.cells i hi).centre b.2)
  obtain ⟨l₂, hl₂, hn₂, e₂⟩ := hg ((S.cells i hi).centre (b.2 + unit _ b.1))
  obtain ⟨Y, hY, hYn, eY⟩ := exists_gauged_move_eq hG hl₁ hl₂ hB (V₀ i b.1 b.2).2 (h₀ ((S.cells i hi).centre b.2)).2 (h₀ ((S.cells i hi).centre (b.2 + unit _ b.1))).2 hn₁ hn₂ hBη hη
  refine ⟨Y, hY, hYn, ?_⟩
  rw [Data.toComplex_gauge, ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi]
  refine Eq.trans ?_ eY
  rw [← e₁, ← e₂, ← Data.toComplex_apply, ← eB]
  rfl

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The minimiser at transformed data with values in `G`** (Core, `lem:minimiser-function`(iv), `lem:problem-covariance`): the minimiser about the centre `Z'` at the data `V^{ū}` is on `W` the transform by `ū` of the minimiser about `Z` at `V`, for data
`V` with values in `G`, regular on `W`, at which both are defined, and for the continuation `ū` of a transformation with values in `G` which is constant on the blocks. -/
theorem DomainSeq.IsCentreAt.centredMinimiser_gauge_of_real (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hD : K.Fits D)
    (hM : L * K.R₂ * K.M₁ ≤ S.L ^ e) (hR : 27 ≤ R) {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ} (hε : 0 ≤ ε) (hCd' : Kd.Cd' * ε ≤ K.a₁v) {V₀ V₀' : Data G S} {Z Z' : MinimiserCentre G S}
    (hV₀ : IsRegularData hr D W.sites V₀ ε) (hZ : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z) (hV₀' : IsRegularData hr D W.sites V₀' ε) (hZ' : D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀' Z') {V : Data G S}
    (hV : IsRegularData hr D W.sites V K.a₁v) (u : Site S.size → G.carrier) (hdef : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V.toComplex)
    (hdef' : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' (V.gauge (D.cellGauge u)).toComplex) :
    EqOnBondsIn W.sites (D.centredMinimiser hG W.sites Z' (V.gauge (D.cellGauge u)).toComplex) ((D.centredMinimiser hG W.sites Z V.toComplex).gauge fun x ↦ ((D.cellGauge u x : G.carrier) : GLN)) := by
  intro b hb
  obtain ⟨F, hF, hFW⟩ := hZ.exists_centredMinimiser_eq hS hK hD hM hR W hε hCd' hV₀ (V := V.toComplex) (V' := V) (fun _ _ _ _ _ ↦ rfl) hV hdef
  obtain ⟨F', hF', hFW'⟩ := hZ'.exists_centredMinimiser_eq hS hK hD hM hR W hε hCd' hV₀' (V := (V.gauge (D.cellGauge u)).toComplex) (V' := V.gauge (D.cellGauge u)) (fun _ _ _ _ _ ↦ rfl)
    ((isRegularData_gauge_iff hr D W.sites V (D.cellGauge u) _).2 hV) hdef'
  rw [(hK.minimiserHyp hD W).axialMinimiser_gauge hV _ fun F hF ↦ hF.gauge_cellGauge u, ← hFW] at hFW'
  rw [hF, hF']
  exact congrArg (fun U : G.carrier ↦ (U : GLN)) (congrFun hFW' ⟨b, hb⟩)

/-- **The minimiser at transformed data** (Core, `lem:minimiser-function`(iv)): there are `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.
Let `Z` be the centre at data `V₀`, regular on `W` with the constant `ε ≤ c`, let `h₀` have its values in `G`, and `Z'` be the centre at `V₀^{h̄₀}`.  Let `V` be a move of `V₀` by at most `η`, `6η ≤ ε`, and `g = e^{iλ}` with `λ` in `𝔤^c`, `‖λ‖ ≤ η`.
Put `h̄ = (gh₀) ∘ c` with the point `c(x)` of the determining set whose block contains `x`.  Then the data `V^{h̄}` are a move of `V₀^{h̄₀}` by at most `6η`, the minimiser about `Z'` is defined at them, and on `W` it is the transform by `h̄` of the
minimiser about `Z` at `V`. -/
theorem HasSupportMovedMinimiser.exists_centredMinimiser_gauge_eq [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c → ∀ {V₀ : Data G S} {Z Z' : MinimiserCentre G S} {h₀ : Site S.size → G.carrier}, IsRegularData hr D W.sites V₀ ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε (V₀.gauge (D.cellGauge h₀)) Z' → ∀ {η : ℝ}, 0 ≤ η → 6 * η ≤ ε → ∀ {V : ComplexData N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V i)) → (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) ((V₀.gauge (D.cellGauge h₀)).toComplex i) (6 * η) (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN)) i)) ∧
        D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) ∧
        EqOnBondsIn W.sites (D.centredMinimiser hG W.sites Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN)))) ((D.centredMinimiser hG W.sites Z V).gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) := by
  obtain ⟨c₁, C₁, ϱ, hc₁, hC₁, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  have hCd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ := K.a₁v_pos
  refine ⟨min (min c₁ (1 / 64)) (min (K.a₁v / Kd.Cd') (K.a₁v / C₁)), ϱ, by positivity, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hεc V₀ Z Z' h₀ hV₀ hZ hZ' η hη hAη V g hV hg
  simp only [le_min_iff] at hεc
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hεc
  rw [le_div_iff₀' hCd'] at h₃
  rw [le_div_iff₀' (by positivity)] at h₄
  have hηε : η ≤ ε := by linarith
  have hεr : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε hCd
  have H := hK.minimiserHyp hD W
  have hV₀' := (isRegularData_gauge_iff hr D W.sites V₀ (D.cellGauge h₀) ε).2 hV₀
  have P := hpoly hmT hD hϱ hM hR W hε h₁ hV₀ hZ hη (hηε.trans hεr)
  have P' := hpoly hmT hD hϱ hM hR W hε h₁ hV₀' hZ' hε hεr
  obtain rfl := hZ.data_eq
  have hmove {V : ComplexData N S} {g : Site S.size → GLN} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i))
      (hg : ∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) (i) (hi : i ≤ S.k) := (hV i hi).gauge_data hG hi (h₀ := D.cellGauge h₀) (g := D.cellGauge g) (by linarith) fun x ↦ hg _
  have hdef {V : ComplexData N S} {g : Site S.size → GLN} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i))
      (hg : ∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) :=
    P'.defined fun i hi ↦ hZ'.data_eq ▸ (hmove hV hg i hi).mono subset_rfl hAη
  refine ⟨hmove hV hg, hdef hV hg, ?_⟩
  -- the family of the data and of the transformations
  obtain ⟨ι, _, Vf, hVan, hVmove, hVreal, hVall⟩ := Data.exists_moveFamily hG Z.data fun i hi ↦ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites
  obtain ⟨v, hv, hvV⟩ := hVall η hη V hV
  choose l hl hln hgl using hg
  obtain ⟨gf, hgf⟩ : ∃ gf : (ι ⊕ Site S.size → Mat) → Site S.size → GLN, gf = fun q x ↦ expU (Complex.I • q (.inr x)) * (h₀ x : GLN) := ⟨_, rfl⟩
  have hinl {q : ι ⊕ Site S.size → Mat} (hq : q ∈ rowPolydiscC G (ι ⊕ Site S.size) η) : (fun j ↦ q (.inl j)) ∈ rowPolydiscC G ι η :=
    ⟨fun j ↦ hq.1 _, (pi_norm_le_iff_of_nonneg hη).2 fun j ↦ (norm_le_pi_norm q _).trans hq.2⟩
  have hdq {q : ι ⊕ Site S.size → Mat} (hq : q ∈ rowPolydiscC G (ι ⊕ Site S.size) η) : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) := by
    rw [hgf]
    exact hdef (hVmove η hη _ (hinl hq)) fun x ↦ ⟨_, hq.1 (.inr x), (norm_le_pi_norm q _).trans hq.2, rfl⟩
  have hgan (q : ι ⊕ Site S.size → Mat) (x) : AnalyticAt ℂ (fun q ↦ ((D.cellGauge (gf q) x : GLN) : Mat)) q := by
    simp only [hgf, DomainSeq.cellGauge, Units.val_mul, expU_val]
    refine AnalyticAt.mul ((NormedSpace.exp_analytic _).comp_of_eq (AnalyticAt.fun_const_smul ?_) rfl) analyticAt_const
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Site S.size ↦ Mat) _).analyticAt q
  have hinlan (q : ι ⊕ Site S.size → Mat) : AnalyticAt ℂ (fun (q : ι ⊕ Site S.size → Mat) (j : ι) ↦ q (.inl j)) q :=
    analyticAt_pi_iff.2 fun j ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ⊕ Site S.size ↦ Mat) (.inl j)).analyticAt q
  have hVan' (q : ι ⊕ Site S.size → Mat) (i μ y) : AnalyticAt ℂ (fun q ↦ (Vf (fun j ↦ q (.inl j)) i μ y : Mat)) q := (hVan i μ y _).comp_of_eq (hinlan q) rfl
  -- the given data belong to the family
  obtain ⟨q, hqdef⟩ : ∃ q : ι ⊕ Site S.size → Mat, q = Sum.elim v l := ⟨_, rfl⟩
  have hq : q ∈ rowPolydiscC G (ι ⊕ Site S.size) η := by
    rw [hqdef]
    exact ⟨fun j ↦ by cases j with | inl j => exact hv.1 j | inr x => exact hl x, (pi_norm_le_iff_of_nonneg hη).2 fun j ↦ by cases j with | inl j => exact (norm_le_pi_norm v j).trans hv.2 | inr x => exact hln x⟩
  have hql : (fun j ↦ q (.inl j)) = v := by rw [hqdef]; rfl
  have hqg : (fun x ↦ g x * (h₀ x : GLN)) = gf q := by rw [hgf, hqdef]; funext x; simp only [Sum.elim_inr, hgl x]
  have e₁ : D.centredMinimiser hG W.sites Z V = D.centredMinimiser hG W.sites Z (Vf fun j ↦ q (.inl j)) :=
    DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ by rw [hql]; exact (hvV i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)).symm
  have e₂ : D.centredMinimiser hG W.sites Z' (V.gauge (D.cellGauge (gf q))) = D.centredMinimiser hG W.sites Z' ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) :=
    DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ by
      rw [ComplexData.gauge_apply_of_le _ _ hi, ComplexData.gauge_apply_of_le _ _ hi, hql, Config.gauge, Config.gauge, hvV i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)]
  intro b hb
  rw [hqg, e₁, e₂]
  suffices key : Set.EqOn (fun q : ι ⊕ Site S.size → Mat ↦ (D.centredMinimiser hG W.sites Z' ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) b.1 b.2 : Mat))
      (fun q : ι ⊕ Site S.size → Mat ↦ ((D.centredMinimiser hG W.sites Z (Vf fun j ↦ q (.inl j))).gauge (D.cellGauge (gf q)) b.1 b.2 : Mat)) (rowPolydiscC G (ι ⊕ Site S.size) η) by
    have h := key hq
    dsimp only at h
    exact Units.ext h
  refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
      (V := fun q : ι ⊕ Site S.size → Mat ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) Z'.data.toComplex).toLayer D) (hdq hq) P'.Ω_one_subset
      (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ ?_) hb
    simp only [ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, Units.val_mul]
    exact ((hgan q _).mul (hVan' q _ _ _)).mul (hgan q _).val_units_inv
  · have h := DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun q : ι ⊕ Site S.size → Mat ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (Vf fun j ↦ q (.inl j)) Z.data.toComplex).toLayer D)
      (P.defined (hVmove η hη _ (hinl hq))) P.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ hVan' q i b.1 b.2) hb
    simp only [Config.gauge, Units.val_mul]
    exact ((hgan q _).mul h).mul (hgan q _).val_units_inv
  · -- at real rows this is the covariance of the minimal configuration
    have hqC := rowPolydisc_subset_rowPolydiscC hq
    obtain ⟨V₁, hV₁⟩ := hVreal η (fun j ↦ q (.inl j)) ⟨fun j ↦ hq.1 _, (pi_norm_le_iff_of_nonneg hη).2 fun j ↦ (norm_le_pi_norm q _).trans hq.2⟩
    have hmv := hVmove η hη _ (hinl hqC)
    have hdef₁ := P.defined hmv
    have hdef₂ := hdq hqC
    rw [hV₁] at hmv hdef₁ hdef₂
    obtain ⟨u, hu⟩ : ∃ u : Site S.size → G.carrier, u = fun x ↦ ⟨expU (Complex.I • q (.inr x)), _root_.CoreLean.RetainedSmallField.expU_mem_of_lie (hq.1 _)⟩ * h₀ x := ⟨_, rfl⟩
    have hgu : D.cellGauge (gf q) = fun x ↦ ((D.cellGauge u x : G.carrier) : GLN) := by rw [hgf, hu]; rfl
    rw [hgu, ← Data.toComplex_gauge] at hdef₂
    have hreg := P.regular hmv
    have h := hZ.centredMinimiser_gauge_of_real hS hK hD hM hR W hε h₃ hV₀ hV₀' hZ' (hreg.mono h₄) u hdef₁ hdef₂ b hb
    rw [hV₁, hgu, ← Data.toComplex_gauge]
    exact congrArg Units.val h

end CoreLean.WilsonLoop

end
