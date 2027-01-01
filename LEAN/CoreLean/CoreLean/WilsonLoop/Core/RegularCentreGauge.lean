module

public import CoreLean.WilsonLoop.Core.CentredMinimiserGauge
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal

/-!
# The minimiser at transformed data about another centre

The minimiser at complex data is defined with a centre: regular data, a continuation of their minimal configuration, and the radius and the bound of the
background field.  At data with values in `G` near the centre it is the minimal configuration of the data, whatever the centre is.  By holomorphy the minimisers about two
centres therefore agree at complex data near both.  The same argument gives the covariance under `h = gh₀` with `h₀` in `G` and `g` near `1` in `G^c`, and here it is done for
the two together.

`exists_centredMinimiser_gauge_eq` has the second centre at the transformed data `V₀^{h₀}` and the radii and the bounds of `thm:background-field`.  Here the data of the second centre are only
near `V₀^{h₀}`, and the radii and the bounds are arbitrary, as `lem:chain-link` needs them.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_centredMinimiser_gauge_eq_of_isRegularCentre`.

## References

* Core `lem:complex-minimisers`(iii), `lem:minimiser-function`(iv), the proof of `lem:chain-link`, "The minimiser".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The minimiser at transformed data about another centre** (Core, `lem:complex-minimisers`(iii), `lem:minimiser-function`(iv)): for the numbers of `thm:minimiser` and a bound `M` there is `c > 0` with the
following property.  Let `Z` and `Z'` be regular centres with bounds at most `M`, let the data `V₀` of `Z` be regular with the constant `c`, let `h₀` have its values in `G`, and let the data `V₀^{h̄₀}` be a move of those of `Z'` by
at most `η`.  Let `V` be a move of `V₀` by at most `η`, and `g = e^{iλ}` with `λ` in `𝔤^c` and `‖λ‖ ≤ η`, where `12η` is at most `c` and the two radii.  Then the minimiser about `Z'` is defined at `V^{h̄}`, `h = gh₀`, and on the
support it is the transform by `h̄` of the minimiser about `Z` at `V`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_centredMinimiser_gauge_eq_of_isRegularCentre (hK : K.IsMinimalOrbit hr hG) {M : ℝ} (hM : 0 ≤ M) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {Z Z' : MinimiserCentre G S},
      D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z → D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z' → IsRegularData hr D W.sites Z.data c →
      0 ≤ Z.bound → Z.bound ≤ M → 0 ≤ Z'.bound → Z'.bound ≤ M → ∀ {η : ℝ}, 0 ≤ η → 12 * η ≤ c → 12 * η ≤ Z.radius → 12 * η ≤ Z'.radius → ∀ {h₀ : Site S.size → G.carrier},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z'.data.toComplex i) η ((Z.data.gauge (D.cellGauge h₀)).toComplex i)) →
      ∀ {V : ComplexData N S} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i)) → (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) →
        D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) ∧
        EqOnBondsIn W.sites (D.centredMinimiser hG W.sites Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN)))) ((D.centredMinimiser hG W.sites Z V).gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) := by
  obtain ⟨c₁, C₁, hc₁, -, H₁⟩ := DomainSeq.exists_isMovedConfig_centredMinimiser (N := N) hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have hC₂₀ : 0 < C₂ := one_pos.trans_le hC₂
  have ha₁ := K.a₁v_pos
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min (min (c₁ / ((K.B₃ + M + 1) * C₂)) c₂) (min (K.a₁v / C₂) (1 / 16)) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  have hcl := hc.le
  simp only [le_min_iff] at hcl
  obtain ⟨⟨h₁, h₂⟩, h₃, h₅⟩ := hcl
  rw [le_div_iff₀' (by positivity), mul_assoc] at h₁
  rw [le_div_iff₀' hC₂₀] at h₃
  clear hc
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = C₂ * c := ⟨_, rfl⟩
  rw [← hd] at h₁ h₃
  have hcd : c ≤ d := hd ▸ le_mul_of_one_le_left hc₀.le hC₂
  refine ⟨c, hc₀, ?_⟩
  intro S hmT e he R _ D hD heM₁ W Z Z' hZ hZ' hZr hb hbM hb' hbM' η hη hηc hηr hηr' h₀ hZZ' V g hV hg
  have H := hK.minimiserHyp hD W
  have hd₀ : 0 < d := hc₀.trans_le hcd
  have k₁ : 0 ≤ K.B₃ * d := by positivity
  have k₂ : 0 ≤ M * d := by positivity
  have hη₁ : η ≤ 1 / 64 := by linarith only [hηc, h₅, hη]
  -- the minimiser about a centre is defined near its data
  have hdefined {Z : MinimiserCentre G S} (hZ : D.IsRegularCentre hr hG W.sites K.a₀v K.a₁v Z) (hZr : IsRegularData hr D W.sites Z.data d) (hb : 0 ≤ Z.bound) (hbM : Z.bound ≤ M) (hηr : 12 * η ≤ Z.radius)
      {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) (12 * η) (V i)) : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V :=
    (H₁ hD.L_eq hmT H.two_mul_L_le H.hasCollar hZ.isBase hb k₁ (by linarith only [h₁, k₂, hd₀]) (hZ.restrict_field ▸ H.axialMinimiser_mem_regularFields _ hd₀.le h₃ hZr) (by positivity) hηr
      (by linarith only [h₁, k₁, k₂, hηc, hcd]) ((mul_le_mul hbM (hηc.trans hcd) (by positivity) hM).trans (by linarith only [h₁, k₁, hd₀])) hV).1
  -- data with values in `G` near those of a centre are regular
  have hregular {V₀ : Data G S} (hZr : IsRegularData hr D W.sites V₀ c) {V : Data G S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V.toComplex i)) :
      IsRegularData hr D W.sites V d := by
    have heq : (Data.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V V₀).EqOnLayers D W.sites V := ⟨fun i hi b _ h₁ h₂ ↦ Data.piecewise_apply_of_mem hi (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
    have hdev := Data.deviationOnLayersLe_of_isMoveOn (D := D) (η := η) (V := Data.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) V V₀) (V₀ := V₀) (by linarith only [hη₁])
      (fun i hi ↦ by rw [Data.toComplex_piecewise]; exact GaugeGroup.IsMoveOn.piecewise (s := fun i hi ↦ S.bondsWithin i hi W.sites) (hV i hi) hG hη) W.sites
    rw [hd]
    exact ((heq.isRegularData_iff H.two_mul_L_le H.hasCollar).1 (H₂ hD.L_eq D H.two_mul_L_le W (by have := K.two_le_eM₁; omega) (by have := K.twentyOne_mul_le_R₂; have := K.L_pos; omega) hc₀.le h₂ hZr
      (hdev.mono (by linarith only [hηc, hη]) subset_rfl)))
  have hZr' : IsRegularData hr D W.sites Z'.data d := by
    refine hregular ((isRegularData_gauge_iff hr D W.sites Z.data (D.cellGauge h₀) _).2 hZr) fun i hi b hb ↦ ?_
    obtain ⟨Y, hY, hYn, hYE⟩ := hZZ' i hi b hb
    refine ⟨-Y, (G.lieCSubmodule hG).neg_mem hY, (norm_neg Y).trans_le hYn, ?_⟩
    rw [hYE, smul_neg, ← CoreLean.expU_inv, inv_mul_cancel_left]
  have hdef {V : ComplexData N S} {g : Site S.size → GLN} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i))
      (hg : ∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ η ∧ g x = expU (Complex.I • l)) : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z' (V.gauge (D.cellGauge fun x ↦ g x * (h₀ x : GLN))) :=
    hdefined hZ' hZr' hb' hbM' hηr' fun i hi ↦ ((hZZ' i hi).trans hG ((hV i hi).gauge_data hG hi (h₀ := D.cellGauge h₀) (g := D.cellGauge g) hη₁ fun x ↦ hg _) (by linarith only [hηc, h₅])).mono subset_rfl (by linarith only [hη])
  refine ⟨hdef hV hg, ?_⟩
  have hdefZ {V : ComplexData N S} (hV : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V i)) : D.IsCentredMinimiserDefined hG W.sites K.a₀v Z V :=
    hdefined hZ (hZr.mono hcd) hb hbM hηr fun i hi ↦ (hV i hi).mono subset_rfl (by linarith only [hη])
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
  intro b hbb
  rw [hqg, e₁, e₂]
  suffices key : Set.EqOn (fun q : ι ⊕ Site S.size → Mat ↦ (D.centredMinimiser hG W.sites Z' ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) b.1 b.2 : Mat))
      (fun q : ι ⊕ Site S.size → Mat ↦ ((D.centredMinimiser hG W.sites Z (Vf fun j ↦ q (.inl j))).gauge (D.cellGauge (gf q)) b.1 b.2 : Mat)) (rowPolydiscC G (ι ⊕ Site S.size) η) by
    have h := key hq
    dsimp only at h
    exact Units.ext h
  refine eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun q hq ↦ ?_) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
      (V := fun q : ι ⊕ Site S.size → Mat ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) ((Vf fun j ↦ q (.inl j)).gauge (D.cellGauge (gf q))) Z'.data.toComplex).toLayer D) (hdq hq) W.Ω_one_subset
      (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ ?_) hbb
    simp only [ComplexData.gauge_apply_of_le _ _ hi, Config.gauge, Units.val_mul]
    exact ((hgan q _).mul (hVan' q _ _ _)).mul (hgan q _).val_units_inv
  · have h := DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun q : ι ⊕ Site S.size → Mat ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (Vf fun j ↦ q (.inl j)) Z.data.toComplex).toLayer D)
      (hdefZ (hVmove η hη _ (hinl hq))) W.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ hVan' q i b.1 b.2) hbb
    simp only [Config.gauge, Units.val_mul]
    exact ((hgan q _).mul h).mul (hgan q _).val_units_inv
  · -- at real rows both sides are minimal configurations
    have hqC := rowPolydisc_subset_rowPolydiscC hq
    obtain ⟨V₁, hV₁⟩ := hVreal η (fun j ↦ q (.inl j)) ⟨fun j ↦ hq.1 _, (pi_norm_le_iff_of_nonneg hη).2 fun j ↦ (norm_le_pi_norm q _).trans hq.2⟩
    have hmv := hVmove η hη _ (hinl hqC)
    have hdef₁ := hdefZ hmv
    have hdef₂ := hdq hqC
    rw [hV₁] at hmv hdef₁ hdef₂
    obtain ⟨u, hu⟩ : ∃ u : Site S.size → G.carrier, u = fun x ↦ ⟨expU (Complex.I • q (.inr x)), _root_.CoreLean.RetainedSmallField.expU_mem_of_lie (hq.1 _)⟩ * h₀ x := ⟨_, rfl⟩
    have hgu : D.cellGauge (gf q) = fun x ↦ ((D.cellGauge u x : G.carrier) : GLN) := by rw [hgf, hu]; rfl
    rw [hgu, ← Data.toComplex_gauge] at hdef₂
    have hreg := (hregular hZr hmv).mono h₃
    obtain ⟨F, hF, hFW⟩ := hZ.exists_centredMinimiser_eq H.toMinimiserUniquenessHyp H.hasCollar (V := V₁.toComplex) (V' := V₁) (fun _ _ _ _ _ ↦ rfl) hreg hdef₁
    obtain ⟨F', hF', hFW'⟩ := hZ'.exists_centredMinimiser_eq H.toMinimiserUniquenessHyp H.hasCollar (V := (V₁.gauge (D.cellGauge u)).toComplex) (V' := V₁.gauge (D.cellGauge u)) (fun _ _ _ _ _ ↦ rfl)
      ((isRegularData_gauge_iff hr D W.sites V₁ (D.cellGauge u) _).2 hreg) hdef₂
    rw [H.axialMinimiser_gauge hreg _ fun F hF ↦ hF.gauge_cellGauge u, ← hFW] at hFW'
    rw [hV₁, hgu, ← Data.toComplex_gauge, hF, hF']
    exact congrArg (fun U : G.carrier ↦ ((U : GLN) : Mat)) (congrFun hFW' ⟨b, hbb⟩)

end CoreLean.WilsonLoop

end

end
