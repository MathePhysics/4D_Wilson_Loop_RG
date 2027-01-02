module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRestrict
public import CoreLean.WilsonLoop.Core.InterpolatedGauge

/-!
# The minimiser at complex data does not depend on its centre

Core, the remark after `def:chain-pair`: at data with values in `G` the minimiser in the axial gauge does not depend on the regular data about which it is formed, and in general it is the continuation of this configuration as a holomorphic function of the data.

* `HasSupportMovedMinimiser.exists_centredMinimiser_eq_of_centres`: two centres near the same complex data give the same minimiser.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The minimiser at complex data does not depend on the centre** (Core, the remark after `def:chain-pair`): there are `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.
Let `Z` and `Z'` be the centres at data `V₀` and `V₀'`, regular on the support `W` with the constant `ε ≤ c`, and let the complex data `V` be a move of `V₀` and of `V₀'` by at most `η`, `6η ≤ ε`. Then the minimisers about `Z` and `Z'` at `V` are equal on the bonds of `W`.
Every move of `V₀` by at most `η` is a move of `V₀'` by at most `6η`, so that both are holomorphic on the polydisc about `V₀`, and at real data both are the minimal configuration in the axial gauge. -/
theorem HasSupportMovedMinimiser.exists_centredMinimiser_eq_of_centres [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R},
      K.Fits D → ϱ ≤ ((R * S.L ^ e : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      ∀ {V₀ V₀' : Data G S} {Z Z' : MinimiserCentre G S}, IsRegularData hr D W.sites V₀ ε → D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀ Z → IsRegularData hr D W.sites V₀' ε →
      D.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε V₀' Z' → ∀ {η : ℝ}, 0 ≤ η → 6 * η ≤ ε → ∀ {V : ComplexData N S},
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀.toComplex i) η (V i)) →
      (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V₀'.toComplex i) η (V i)) →
        EqOnBondsIn W.sites (D.centredMinimiser hG W.sites Z V) (D.centredMinimiser hG W.sites Z' V) := by
  obtain ⟨c₁, C₁, ϱ, hc₁, hC₁, hpoly⟩ := hS.exists_isMinimiserPolydisc hK
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  refine ⟨min (min c₁ (1 / 32)) (min (K.a₁v / Kd.Cd') (K.a₁v / C₁)), ϱ, by positivity, ?_⟩
  intro S hmT e he R _ D hD hϱ hM hR heM₁ W ε hε hεc V₀ V₀' Z Z' hV₀ hZ hV₀' hZ' η hη hηε V hV hV'
  simp only [le_min_iff] at hεc
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hεc
  rw [le_div_iff₀' hCd'] at h₃
  rw [le_div_iff₀' (by positivity)] at h₄
  have hεr : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε hCd
  have hηr : η ≤ Kd.Cd * ε := by linarith
  have P : D.IsMinimiserPolydisc hr hG W.sites K.a₀v K.a₁v Z η (C₁ * η) (C₁ * ε) := hpoly hmT hD hϱ hM hR W hε h₁ hV₀ hZ hη hηr
  have P' : D.IsMinimiserPolydisc hr hG W.sites K.a₀v K.a₁v Z' ε (C₁ * ε) (C₁ * ε) := hpoly hmT hD hϱ hM hR W hε h₁ hV₀' hZ' hε hεr
  obtain rfl : Z.data = V₀ := hZ.data_eq
  obtain rfl : Z'.data = V₀' := hZ'.data_eq
  -- the data of the first centre are a move of `V`
  have hback (i : ℕ) (hi : i ≤ S.k) : G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (V i) η (Z.data.toComplex i) := fun b hb ↦ by
    obtain ⟨B, hB, hBη, e₁⟩ := hV i hi b hb
    refine ⟨-B, (G.mem_lieCSubmodule hG).1 ((G.lieCSubmodule hG).neg_mem ((G.mem_lieCSubmodule hG).2 hB)), (norm_neg B).trans_le hBη, ?_⟩
    rw [e₁, expU_I_smul_neg, inv_mul_cancel_left]
  have hmove {V₁ : ComplexData N S} (hV₁ : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (V₁ i)) (i : ℕ) (hi : i ≤ S.k) :
      G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z'.data.toComplex i) ε (V₁ i) :=
    (((hV' i hi).trans hG (hback i hi) (by linarith)).trans hG (hV₁ i hi) (by linarith)).mono subset_rfl (by linarith)
  -- the family of the moves of the data of the first centre
  obtain ⟨ι, _, Vf, hVan, hVmove, hVreal, hVall⟩ := Data.exists_moveFamily hG Z.data fun i hi ↦ D.layerBonds i hi ∩ S.bondsWithin i hi W.sites
  obtain ⟨v, hv, hvV⟩ := hVall η hη V hV
  have hcongr (Z₁ : MinimiserCentre G S) : D.centredMinimiser hG W.sites Z₁ V = D.centredMinimiser hG W.sites Z₁ (Vf v) :=
    DomainSeq.centredMinimiser_congr fun i hi b hb hbW ↦ (hvV i hi b (Finset.mem_inter.2 ⟨hb, hbW⟩)).symm
  rw [hcongr Z, hcongr Z']
  have hUan {v : ι → Mat} (hv : v ∈ rowPolydiscC G ι η) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W.sites) : AnalyticAt ℂ (fun v ↦ (D.centredMinimiser hG W.sites Z (Vf v) b.1 b.2 : Mat)) v :=
    DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun v ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (Vf v) Z.data.toComplex).toLayer D)
      (P.defined (hVmove η hη v hv)) P.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ hVan i b.1 b.2 v) hb
  have hUan' {v : ι → Mat} (hv : v ∈ rowPolydiscC G ι η) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W.sites) : AnalyticAt ℂ (fun v ↦ (D.centredMinimiser hG W.sites Z' (Vf v) b.1 b.2 : Mat)) v :=
    DomainSeq.IsComplexAxialMinimiserDefined.analyticAt (V := fun v ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W.sites) (Vf v) Z'.data.toComplex).toLayer D)
      (P'.defined (hmove (hVmove η hη v hv))) P'.Ω_one_subset (DomainSeq.analyticAt_toLayer_piecewise fun i hi b _ _ ↦ hVan i b.1 b.2 v) hb
  intro b hb
  refine Units.ext (eqOn_rowPolydiscC_of_eqOn_rowPolydisc hG (fun v hv ↦ hUan hv hb) (fun v hv ↦ hUan' hv hb) (fun v hv ↦ ?_) hv)
  -- at real rows both are the minimal configuration in the axial gauge
  obtain ⟨V', hV'⟩ := hVreal η v hv
  have hmv : ∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) η (Vf v i) := hVmove η hη v (rowPolydisc_subset_rowPolydiscC hv)
  have hVreg : IsRegularData hr D W.sites V' K.a₁v := (P.regular fun i hi ↦ hV' ▸ hmv i hi).mono h₄
  have hVV' : ∀ i hi, ∀ b ∈ D.layerBonds i hi, b ∈ S.bondsWithin i hi W.sites → Vf v i b.1 b.2 = V' i b.1 b.2 := fun i hi b _ _ ↦ by rw [hV']; rfl
  obtain ⟨F, hF, hFW⟩ := hZ.exists_centredMinimiser_eq hS hK hD hM hR W hε h₃ hV₀ (V := Vf v) (V' := V') hVV' hVreg (P.defined hmv)
  obtain ⟨F', hF', hFW'⟩ := hZ'.exists_centredMinimiser_eq hS hK hD hM hR W hε h₃ hV₀' (V := Vf v) (V' := V') hVV' hVreg (P'.defined (hmove hmv))
  dsimp only
  rw [hF, hF']
  exact congrArg (fun U : G.carrier ↦ ((U : (Mat)ˣ) : Mat)) (congrFun (hFW.trans hFW'.symm) ⟨b, hb⟩)

end CoreLean.WilsonLoop

end
