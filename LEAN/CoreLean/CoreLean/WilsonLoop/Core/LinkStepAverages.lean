module

public import CoreLean.WilsonLoop.Core.AxialLayerAverages
public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.NestedMinimisers
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict

/-!
# The averages of a minimiser for data near the averages of a gauge field

Let `U` be a gauge field with small plaquettes in the axial gauge of a sequence of domains, and let `V'` be data within `δ` of the averages of `U` on the layers. Then `V'` are regular, and the averages of their minimal configuration are near those of `U` at all bonds of `T^{(j)}` in `Ω_j`. This is one link of the plain chain at its centre.

## Main statements

* `DomainSeq.exists_bondDeviation_averages_regular_le`: the averages of the minimal configurations of two regular data near each other.
* `MinimiserConstants.IsMinimalOrbit.exists_linkStep_averages`: the step of one link.

## References

* Core, `def:plain-chain`, `lem:chain-far`, `cor:axial-straight`, `lem:support-moved-minimiser`, `prop:relative-average-order`(vi).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField Finset GaugeGroup
open scoped ENNReal Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The averages of the field of a centre are near those of `F`** (Core, `lem:support-moved-minimiser` with `prop:relative-average-order`(vi)), for data which are regular with small constants: as `DomainSeq.exists_bondDeviation_averages_field_le`, where the condition `B₃a^v_1 ≤ c` is replaced by `B₃ε₀ ≤ c` and `B₃ε₁ ≤ c` for the constants of the data of the centre and of the averages of `F`. -/
theorem DomainSeq.exists_bondDeviation_averages_regular_le (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃ → D.HasCollar W → 0 ≤ B₃ →
      ∀ {F : GField G S.size}, restrict W F = axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v (Data.averages hr F) →
      ∀ {Z : MinimiserCentre G S} {ε₀ ε₁ : ℝ}, D.IsCentreFor hr hG W a₀v a₁v Z F ε₁ → 0 ≤ ε₀ → ε₀ ≤ a₁v → IsRegularData hr D W Z.data ε₀ → B₃ * ε₀ ≤ c → B₃ * ε₁ ≤ c →
      ∀ {δ t : ℝ}, 0 ≤ Z.bound → 0 ≤ δ → δ ≤ 1 / 2 → Z.data.DeviationOnLayersLe D W (Data.averages hr F) δ → Z.bound * (2 * δ) ≤ t → t ≤ c →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W → S.bondCells hj b ⊆ D.Ω j →
        bondDeviation (Data.averages hr Z.field j) (Data.averages hr F j) b ≤ ENNReal.ofReal (C * t) := by
  obtain ⟨c₁, C, hc₁, hC, hdev⟩ := DomainSeq.exists_bondDeviation_averages_le (N := N) (G := G) hr hG L
  obtain ⟨c₂, hc₂, hlink⟩ := DomainSeq.exists_linkMinimiser_eq (G := G) hr L
  refine ⟨min c₁ c₂, C, lt_min hc₁ hc₂, hC, ?_⟩
  intro S hS hmT e he R _ D W a₀v a₁v B₃ H hW hB₃ F hF Z ε₀ ε₁ hZ hε₀ hε₀a hZε hB₀ hB₁ δ t hB₆ hδ hδ₂ hZF htB htc j hj b hbW hbΩ
  have hα : 0 ≤ B₃ * max ε₀ ε₁ := mul_nonneg hB₃ (hε₀.trans (le_max_left _ _))
  have hαc : B₃ * max ε₀ ε₁ ≤ min c₁ c₂ := by
    rcases max_cases ε₀ ε₁ with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]; exact hB₀
    · rw [e]; exact hB₁
  have hreg {V : Data G S} {ε : ℝ} (h₀ : 0 ≤ ε) (h₁ : ε ≤ a₁v) (h₂ : ε ≤ max ε₀ ε₁) (hV : IsRegularData hr D W V ε) : axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V ∈ regularFields D W hG (B₃ * max ε₀ ε₁) :=
    regularFields_mono (mul_le_mul_of_nonneg_left h₂ hB₃) (H.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) h₀ h₁ hV)
  rw [bondDeviation_comm]
  refine hdev hS hmT H.two_mul_L_le hW hZ.isRegularCentre.isBase hα (hαc.trans (min_le_left _ _)) (hZ.isRegularCentre.restrict_field ▸ hreg hε₀ hε₀a (le_max_left _ _) hZε) hZ.dataRows_mem (t := t) ?_
    (htc.trans (min_le_left _ _)) (hF ▸ hreg hZ.nonneg hZ.le (le_max_right _ _) hZ.isRegularData) hbW hbΩ fun b' hb' ↦ ?_
  · refine (mul_le_mul_of_nonneg_left ?_ hB₆).trans htB
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
    have hc := hZF.symm.norm_toLayer_piecewise_sub_one_le hδ c
    exact (DomainSeq.norm_dataRows_le (hc.trans hδ₂)).trans (by linarith only [hc])
  · have h := (hlink hS H hW hZ.isRegularCentre hZ.nonneg hZ.le (hB₁.trans (min_le_right _ _)) hB₃ hZ.isRegularData
      hF hZ.dataRows_mem hZ.norm_lt (D := D) (V := (Data.averages hr F).toComplex) (H := 0)
      (U := F.toConfig) (fun _ _ _ _ _ _ ↦ rfl) (fun _ _ _ h _ h' ↦ absurd h h')).2 b' (bondsIn_mono hbW hb')
    rw [← h, DomainSeq.linkMinimiser_eq_of_eqOn (W := (Data.averages hr F).toComplex) (fun i hi b hb _ ↦ DomainSeq.linkData_of_mem hi hb), ← Data.toComplex_piecewise, ComplexData.toLayer_toComplex]

/-- **One link of the plain chain at its centre** (Core, `def:plain-chain`, and the proof of `lem:chain-far`, "The domain of the third link"): there are `c > 0` and `A ≥ 1`, depending on the numbers of the minimisers only, with the following property. Let `U` have plaquettes of at most `α (a₀/a_j)²` in `W ∩ Ω_j` and trivial transports along the chains of the points of `W`, and let the data `V'` be within `δ` of the averages of `U` on the layers in `W`, `α + δ ≤ c`. Then `V'` are regular with the constant `A(α + δ)`, a continuation `V` of their minimal configuration is regular with this constant, its averages on the layers are moves of those of `U` by at most `A(α + δ)`, and they deviate by at most `A(α + δ)` from those of `U` at every bond of `T^{(j)}` with both ends in `Ω_j` and its blocks in `W`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_linkStep_averages {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}, K.Fits D → L * K.R₂ * K.M₁ ≤ S.L ^ e → 27 ≤ R → ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂),
      ∀ {U : GField G S.size} {α δ : ℝ}, 0 ≤ α → 0 ≤ δ → α + δ ≤ c → D.PlaqDevLE W.sites α U → (∀ x ∈ W.sites, ∀ m < D.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr U m x = 1) →
      ∀ {V' : Data G S} {V : GField G S.size}, V'.DeviationOnLayersLe D W.sites (Data.averages hr U) δ → restrict W.sites V = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' →
        IsRegularData hr D W.sites V' (A * (α + δ)) ∧ restrict W.sites V ∈ regularFields D W.sites hG (A * (α + δ)) ∧
        (∀ i (hi : i ≤ S.k), G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) ((Data.averages hr U).toComplex i) (A * (α + δ)) (S.complexAverages V.toConfig i)) ∧
        ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W.sites → b ∈ S.bondsWithin j hj (D.Ω j) → bondDeviation (Data.averages hr V j) (Data.averages hr U j) b ≤ ENNReal.ofReal (A * (α + δ)) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hfield⟩ := DomainSeq.exists_bondDeviation_averages_regular_le (N := N) (G := G) hr hG L
  obtain ⟨c₂, C₂, hc₂, hC₂, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe (N := N) (G := G) hr hG L
  obtain ⟨c₃, A₃, hc₃, hA₃, haxial⟩ := DomainSeq.exists_bondDeviation_averages_le_of_layers_eq (N := N) (G := G) hr hG L
  obtain ⟨c₄, hc₄, hagree⟩ := DomainSeq.exists_averagesAgree_of_mem_regularFields (N := N) (G := G) hr L
  have hL₀ : 0 < L := K.L_pos
  have hc₅ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL₀
  have hrp : 0 < r := hr.pos
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hB₃ : 1 ≤ K.B₃ := K.one_le_B₃
  have hB₃' : 0 ≤ K.B₃ := K.B₃_nonneg
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 1 ≤ Kd.Cd' := Kd.one_le_Cd'
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = (L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hΛ₁ : 1 ≤ Λ := by rw [hΛ]; exact one_le_pow₀ (by exact_mod_cast hL₀)
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ₁
  -- the constants of the data, of the minimisers, and of the averages of the latter
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * Λ + 2 := ⟨_, rfl⟩
  have hM₀ : 2 ≤ M := by linarith only [hM, hΛ₀]
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = C₂ * M := ⟨_, rfl⟩
  have hME : M ≤ E := by rw [hE]; exact le_mul_of_one_le_left (by linarith only [hM₀]) hC₂
  have hE₀ : 0 ≤ E := by linarith only [hM₀, hME]
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : ℝ, F₁ = K.B₃ * E := ⟨_, rfl⟩
  have hEF : E ≤ F₁ := by rw [hF₁]; exact le_mul_of_one_le_left hE₀ hB₃
  have hF₀ : 0 ≤ F₁ := hE₀.trans hEF
  obtain ⟨E', hE'⟩ : ∃ E' : ℝ, E' = 2 * (Λ * F₁) := ⟨_, rfl⟩
  have hΛF : 0 ≤ Λ * F₁ := mul_nonneg hΛ₀ hF₀
  have hE'₀ : 0 ≤ E' := by linarith only [hE', hΛF]
  have hq₁ : 0 ≤ Kd.Cd' * E := mul_nonneg (zero_le_one.trans hCd') hE₀
  have hq₂ : 0 ≤ K.B₃ * E' := mul_nonneg hB₃' hE'₀
  have hq₃ : 0 ≤ C₁ * (2 * Kd.B₆) := mul_nonneg (zero_le_one.trans hC₁) (by linarith only [hB₆])
  have hq₄ : 0 ≤ A₃ * F₁ := mul_nonneg (zero_le_one.trans hA₃) hF₀
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min (min c₁ c₂) (min c₃ c₄)) (min (min (regAvgSmallConst G r L) K.a₁v) (min r (1 / 2))) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  have hmc₁ : m ≤ c₁ := by rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hmc₂ : m ≤ c₂ := by rw [hm]; exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmc₃ : m ≤ c₃ := by rw [hm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmc₄ : m ≤ c₄ := by rw [hm]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmc₅ : m ≤ regAvgSmallConst G r L := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hma : m ≤ K.a₁v := by rw [hm]; exact (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hmr : m ≤ r := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm₂ : m ≤ 1 / 2 := by rw [hm]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + M + Kd.Cd' * E + F₁ + Λ * F₁ + E' + K.B₃ * E' + 2 * Kd.B₆ := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆]
  refine ⟨m / Q, 2 + F₁ + C₁ * (2 * Kd.B₆) + A₃ * F₁, div_pos hm₀ hQ₀, by linarith only [hF₀, hq₃, hq₄], ?_⟩
  intro S hmT e he R _ D hD hMe hR heM₁ W U α δ hα hδ hαδ hU hax V' V hV' hV
  have H := hK.minimiserHyp hD W
  have Hu := H.toMinimiserUniquenessHyp
  have hRM : 2 * S.L ≤ R * S.L ^ e := Hu.two_mul_L_le
  have hW : D.HasCollar W.sites := H.hasCollar
  have hSL : S.L = L := hD.L_eq
  have hΛS : (S.L : ℝ) ^ 2 = Λ := by rw [hSL, hΛ]
  have hcS : regAvgSmallConst G r S.L = regAvgSmallConst G r L := by rw [hSL]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = α + δ := ⟨_, rfl⟩
  rw [← hT] at hαδ ⊢
  have hT₀ : 0 ≤ T := by linarith only [hT, hα, hδ]
  have hQT : Q * T ≤ m := by rw [mul_comm]; exact (le_div_iff₀ hQ₀).1 hαδ
  have hk (k : ℝ) (h : k ≤ Q) : k * T ≤ m := (mul_le_mul_of_nonneg_right h hT₀).trans hQT
  have k₁ : 1 * T ≤ m := hk 1 (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₂ : M * T ≤ m := hk M (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₃ : Kd.Cd' * E * T ≤ m := hk (Kd.Cd' * E) (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₄ : F₁ * T ≤ m := hk F₁ (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₅ : Λ * F₁ * T ≤ m := hk (Λ * F₁) (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₆ : E' * T ≤ m := hk E' (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₇ : K.B₃ * E' * T ≤ m := hk (K.B₃ * E') (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have k₈ : 2 * Kd.B₆ * T ≤ m := hk (2 * Kd.B₆) (by linarith only [hQ, hM₀, hq₁, hF₀, hΛF, hE'₀, hq₂, hB₆])
  have hαT : α ≤ T := by linarith only [hT, hδ]
  have hδT : δ ≤ T := by linarith only [hT, hα]
  have hMT : 2 * T ≤ M * T := mul_le_mul_of_nonneg_right hM₀ hT₀
  have hMET : M * T ≤ E * T := mul_le_mul_of_nonneg_right hME hT₀
  have hEFT : E * T ≤ F₁ * T := mul_le_mul_of_nonneg_right hEF hT₀
  have hET₀ : 0 ≤ E * T := mul_nonneg hE₀ hT₀
  have hFT₀ : 0 ≤ F₁ * T := mul_nonneg hF₀ hT₀
  have hBE : K.B₃ * (E * T) = F₁ * T := by rw [hF₁, mul_assoc]
  -- the averages of `U` and the data `V'` are regular
  have hΛα : Λ * α ≤ Λ * T := mul_le_mul_of_nonneg_left hαT hΛ₀
  have hMeq : M * T = 2 * (Λ * T) + 2 * T := by rw [hM]; ring
  have hregU₀ : IsRegularData hr D W.sites (Data.averages hr U) (2 * ((S.L : ℝ) ^ 2 * α)) :=
    isRegularData_averages hr D hRM hW hα (by rw [hΛS, hcS]; linarith only [hΛα, hMeq, k₂, hmc₅, hT₀, hm₀]) fun j hj x ν ρ hx ↦ hU.plaqDev_le hα hj hx
  have hregU : IsRegularData hr D W.sites (Data.averages hr U) (M * T) := hregU₀.mono (by rw [hΛS]; linarith only [hΛα, hMeq, hT₀])
  have hregV : IsRegularData hr D W.sites V' (E * T) := by
    have h := hpert hSL D hRM W (one_le_two.trans K.two_le_eM₁) (by have h := K.twentyOne_mul_le_R₂; omega) (V₀ := Data.averages hr U) (V := V') (ε₁ := M * T) (by linarith only [hMT, hT₀]) (k₂.trans hmc₂) hregU (hV'.mono (by linarith only [hδT, hMT, hT₀]) subset_rfl)
    rwa [← mul_assoc, ← hE] at h
  have hregUE : IsRegularData hr D W.sites (Data.averages hr U) (E * T) := hregU.mono hMET
  have hCdE : Kd.Cd' * (E * T) ≤ K.a₁v := by rw [← mul_assoc]; exact k₃.trans hma
  have hEa : E * T ≤ K.a₁v := Kd.le_of_Cd'_mul_le hET₀ hCdE
  -- the minimal configuration of the averages of `U`
  obtain ⟨F, hF⟩ : ∃ F : GField G S.size, F = (axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr U)).extend (Data.averages hr U).background := ⟨_, rfl⟩
  have hminV : axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' ∈ regularFields D W.sites hG (F₁ * T) := by
    rw [← hBE]; exact Hu.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hET₀ hEa hregV
  have hminF : axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr U) ∈ regularFields D W.sites hG (F₁ * T) := by
    rw [← hBE]; exact Hu.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) hET₀ hEa hregUE
  have hVreg : restrict W.sites V ∈ regularFields D W.sites hG (F₁ * T) := by rw [hV]; exact hminV
  have hFreg : restrict W.sites F ∈ regularFields D W.sites hG (F₁ * T) := by rw [hF, restrict_extend]; exact hminF
  have hFavg : IsRegularData hr D W.sites (Data.averages hr F) (E' * T) := by
    have h := isRegularData_averages_extend_of_mem_regularFields hr D hRM hW D (fun _ ↦ subset_rfl) (subset_refl W.sites) hG hFT₀ (by rw [hΛS, hcS, ← mul_assoc]; exact k₅.trans hmc₅) hminF (Data.averages hr U).background
    rw [hΛS, ← hF] at h
    exact h.mono (le_of_eq (by rw [hE']; ring))
  have hE'a : E' * T ≤ K.a₁v := k₆.trans hma
  have hFmin : restrict W.sites F = axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr F) := by
    have h := Hu.restrict_extend_background_eq_axialMinimiser (𝔱 := TransportRule.mean S hr hG) hW Hu hW Hu hW (subset_refl W.sites) (subset_refl W.sites) (fun _ ↦ subset_rfl) (V := Data.averages hr U) (hregUE.mono hEa) (by rw [← hF]; exact hFavg.mono hE'a)
    rwa [← hF] at h
  -- on the layers the averages are the data
  have hdataF (j : ℕ) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) (hbW : b ∈ S.bondsWithin j hj W.sites) : fieldAverage S hr j hj F b.1 b.2 = Data.averages hr U j b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    rw [hF]
    exact (Hu.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hregUE.mono hEa)).1.2 j hj b hb h₁ h₂
  have hdataV (j : ℕ) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) (hb : b ∈ D.layerBonds j hj) (hbW : b ∈ S.bondsWithin j hj W.sites) : Data.averages hr V j b.1 b.2 = V' j b.1 b.2 := by
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    have h := (Hu.isMinimal_axialMinimiser (TransportRule.mean S hr hG) (hregV.mono hEa)).1.2 j hj b hb h₁ h₂
    rw [← h, ← Data.averages_apply_of_le _ _ hj]
    exact Data.averages_apply_congr_of_restrict_eq (hV.trans (restrict_extend _ _).symm) hj (Hu.containsLayerBlocks j hj b hb h₁ h₂)
  have hdevF : V'.DeviationOnLayersLe D W.sites (Data.averages hr F) δ := fun j hj b hb h₁ h₂ ↦ by
    have e : Data.averages hr F j b.1 b.2 = Data.averages hr U j b.1 b.2 := by
      rw [Data.averages_apply_of_le hr F hj]
      exact hdataF j hj b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)
    have h := hV' j hj b hb h₁ h₂
    rw [bondDeviation_eq_ofReal_norm_sub] at h ⊢
    rwa [e]
  refine ⟨hregV.mono ?_, regularFields_mono ?_ hVreg, fun i hi b hb ↦ ?_, fun {j hj b} hbW hbΩ ↦ ?_⟩
  · have h : 0 ≤ C₁ * (2 * Kd.B₆) * T := mul_nonneg hq₃ hT₀
    have h' : 0 ≤ A₃ * F₁ * T := mul_nonneg hq₄ hT₀
    linarith only [h, h', hEFT, hT₀]
  · have h : 0 ≤ C₁ * (2 * Kd.B₆) * T := mul_nonneg hq₃ hT₀
    have h' : 0 ≤ A₃ * F₁ * T := mul_nonneg hq₄ hT₀
    linarith only [h, h', hT₀]
  · obtain ⟨hbl, hbW⟩ := Finset.mem_inter.1 hb
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
    obtain ⟨B, hB, hVB⟩ : ∃ B : LieSpace hG, ‖LieSpace.val B‖ ≤ 2 * δ ∧ V' i b.1 b.2 = LieSpace.expChart B * Data.averages hr U i b.1 b.2 :=
      exists_eq_expChart_mul_of_bondDeviation_le hr hG hδ (by linarith only [hδT, k₁, hmr]) (hV' i hi b hbl h₁ h₂)
    refine ⟨LieSpace.val B, G.lie_subset_lieC (LieSpace.val_mem B), hB.trans ?_, ?_⟩
    · have h : 0 ≤ C₁ * (2 * Kd.B₆) * T := mul_nonneg hq₃ hT₀
      have h' : 0 ≤ A₃ * F₁ * T := mul_nonneg hq₄ hT₀
      linarith only [h, h', hδT, hFT₀]
    · have hag : D.AveragesAgree hr W.sites V := hagree hSL D hRM hFT₀ (k₄.trans hmc₄) hVreg fun i hi b hb hbW ↦ by
        obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
        exact ⟨Scales.mem_bondsMeeting.2 (D.mem_layerBonds.1 hb).1, Hu.containsLayerBlocks i hi b hb h₁ h₂⟩
      rw [Scales.complexAverages_of_le (S := S) V.toConfig hi, hag i hi b hbl hbW, ← Data.averages_apply_of_le hr V hi, hdataV i hi b hbl hbW, hVB]
      rfl
  · obtain ⟨g₁, g₂⟩ := Scales.mem_bondsWithin.1 hbΩ
    have hbΩ' : S.bondCells hj b ⊆ D.Ω j := S.bondCells_subset hj (D.isUnion_cells hj) g₁ g₂
    -- the two minimal configurations
    obtain ⟨Z, hZ⟩ : ∃ Z : MinimiserCentre G S, Z = ⟨V', V, Kd.Cd * (E * T), Kd.B₆⟩ := ⟨_, rfl⟩
    have hcentre : D.IsCentreFor hr hG W.sites K.a₀v K.a₁v Z F (E' * T) := by
      subst hZ
      have hδ₂ : δ ≤ 1 / 2 := by linarith only [hδT, k₁, hm₂]
      have hδρ : 2 * δ ≤ Kd.Cd * (E * T) := le_trans (by linarith only [hδT, hMT, hMET]) (le_mul_of_one_le_left hET₀ hCd)
      exact {
        nonneg := mul_nonneg hE'₀ hT₀
        le := hE'a
        isRegularData := hFavg
        isRegularCentre := hS.isRegularCentre hK hD hMe hR W hET₀ hCdE hregV hV rfl rfl
        dataRows_mem := DomainSeq.dataRows_piecewise_mem_rowPolydisc hr hδ (by linarith only [hδT, k₁, hmr]) hδ₂ hδρ hdevF.symm
        norm_lt := fun c ↦ (hdevF.symm.norm_toLayer_piecewise_sub_one_le hδ c).trans_lt (by linarith only [hδ₂]) }
    have hVF : bondDeviation (Data.averages hr V j) (Data.averages hr F j) b ≤ ENNReal.ofReal (C₁ * (2 * Kd.B₆ * T)) := by
      have h := hfield hSL hmT Hu hW hB₃' hFmin hcentre (ε₀ := E * T) hET₀ hEa (by rw [hZ]; exact hregV) (by rw [hBE]; exact k₄.trans hmc₁) (by rw [← mul_assoc]; exact k₇.trans hmc₁) (δ := δ) (t := 2 * Kd.B₆ * T)
        (by rw [hZ]; exact hB₆) hδ (by linarith only [hδT, k₁, hm₂]) (by rw [hZ]; exact hdevF) (by rw [hZ]; change Kd.B₆ * (2 * δ) ≤ 2 * Kd.B₆ * T; linarith only [mul_le_mul_of_nonneg_left hδT hB₆]) (k₈.trans hmc₁) hbW hbΩ'
      rwa [hZ] at h
    -- the minimal configuration of the averages of `U`, and `U`
    have hplF : D.PlaqDevLE W.sites (F₁ * T) F := ((restrict_mem_regularFields_iff F).1 hFreg).1
    have hplU : D.PlaqDevLE W.sites (F₁ * T) U := hU.mono (fun _ ↦ subset_rfl) subset_rfl (by linarith only [hαT, hMT, hMET, hEFT, hT₀])
    have haxF (x : Site S.size) (_ : x ∈ W.sites) (m' : ℕ) (hm' : m' < D.toDomSeq.sc x) : (TransportRule.mean S hr hG).chainStep hr F m' x = 1 := by
      have h := Hu.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) (hregUE.mono hEa)
      rw [hF]
      exact h x m' hm'
    have hFU : bondDeviation (fieldAverage S hr j hj F) (fieldAverage S hr j hj U) b ≤ ENNReal.ofReal (A₃ * (F₁ * T)) :=
      haxial hSL D hRM hW hFT₀ (k₄.trans hmc₃) hplF hplU haxF hax (fun i hi b hb hbW ↦ by rw [hdataF i hi b hb hbW, Data.averages_apply_of_le hr U hi]) hbW hbΩ
    rw [← Data.averages_apply_of_le hr F hj, ← Data.averages_apply_of_le hr U hj] at hFU
    refine (bondDeviation_le_add (Data.averages hr V j) (Data.averages hr F j) (Data.averages hr U j) b).trans ((add_le_add hVF hFU).trans ?_)
    have h : 0 ≤ C₁ * (2 * Kd.B₆ * T) := mul_nonneg (zero_le_one.trans hC₁) (mul_nonneg (by linarith only [hB₆]) hT₀)
    have h' : 0 ≤ A₃ * (F₁ * T) := mul_nonneg (zero_le_one.trans hA₃) hFT₀
    rw [← ENNReal.ofReal_add h h']
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (2 + F₁ + C₁ * (2 * Kd.B₆) + A₃ * F₁) * T = 2 * T + F₁ * T + C₁ * (2 * Kd.B₆ * T) + A₃ * (F₁ * T) := by ring
    rw [e]
    linarith only [hT₀, hFT₀]

end CoreLean.WilsonLoop

end
