module

public import CoreLean.WilsonLoop.Core.LinkStepAverages
public import CoreLean.WilsonLoop.Core.PlainEvaluation
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The averages of a link centre off the boxes

Core, `lem:chain-link`, `lem:chain-far`, "The domain of the third link": the field of the centre of a link is, up to the gauge transformation of its data, the minimal configuration of data near the averages of the reference field. On a bond at whose cells the transformation is `1`, the averages of the field are therefore near those of the reference field, at every scale of the sequence and not only on the layers.

* `MinimiserConstants.IsMinimalOrbit.exists_linkCentre_bondDeviation`: **the averages of the field of the centre near those of the reference field**.
-/

@[expose] public section

open Finset
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The averages of the field of a link centre off the boxes** (Core, `lem:chain-link`, `lem:chain-far`, "The domain of the third link"): there are `c > 0` and `A ≥ 1`, which depend on the numbers of the minimisers only. Let the reference field `U` have plaquettes of at most `α (a₀/a_j)²` in the layers of the sequence of the link in `W`, and trivial transports along the chains of the points. Let `Z` be the centre of a link over `U` with the transformation `h₀` and the number `ϑ_f`. Then the averages of its field and those of `U` differ by at most `A(α + ϑ_f)` on every bond whose cells lie in `W` and in the domain of the layer, if the transformation is `1` on the cells. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_linkCentre_bondDeviation (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT → ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}, K.Fits 𝔖.D' → L * K.R₂ * K.M₁ ≤ S.L ^ e' → 27 ≤ R' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : 𝔖.D'.Support K.eM₁ heM₁ K.R₂), W.sites ⊆ 𝔖.Y → ∀ {U : GField G S.size} {α ϑf ε : ℝ} {ν : FlowNumbers} {Z : MinimiserCentre G S} {h₀ : Site S.size → G.carrier}, 0 ≤ α → 0 ≤ ϑf → α + ϑf ≤ c → ε ≤ K.a₁v →
      𝔖.D'.PlaqDevLE W.sites α U → (∀ x ∈ W.sites, ∀ m < 𝔖.D'.toDomSeq.sc x, (TransportRule.mean S hr hG).chainStep hr U m x = 1) →
      𝔖.IsLinkCentre hr hG ν ϑf (SupportField.restrict 𝔖.X U) (fun x ↦ (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) Z → IsRegularData hr 𝔖.D' W.sites Z.data ε → 𝔖.D'.IsCentreAt hr hG W.sites K.a₀v K.a₁v Kd ε Z.data Z →
      ∀ {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}, S.bondCells hj b ⊆ W.sites → b ∈ S.bondsWithin j hj (𝔖.D'.Ω j) → (∀ x ∈ S.bondCells hj b, 𝔖.D'.cellGauge h₀ x = 1) →
        bondDeviation (Data.averages hr Z.field j) (Data.averages hr U j) b ≤ ENNReal.ofReal (A * (α + ϑf)) := by
  obtain ⟨c, A, hc, hA, H⟩ := hK.exists_linkStep_averages hS
  refine ⟨min (c / 2) 1, 2 * A, lt_min (half_pos hc) one_pos, by linarith only [hA], ?_⟩
  intro S hmT e e' R R' he he' _ _ 𝔖 hF hMe hR heM₁ W hWY U α ϑf ε ν Z h₀ hα hϑ hαϑ hεa hUp hUax hl hreg hZ j hj b hb hbΩ hone
  have hA₀ : 0 < A := one_pos.trans_le hA
  have hϑ₁ : ϑf ≤ 1 := by linarith only [hα, hαϑ.trans (min_le_right _ _)]
  have HD : 𝔖.D'.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ := hK.minimiserHyp hF W
  obtain ⟨F, hFm, hdata⟩ := hl.exists_data
  -- the data of the centre without the transformation
  obtain ⟨u, hu⟩ : ∃ u : Site S.size → G.carrier, u = 𝔖.D'.cellGauge h₀ := ⟨_, rfl⟩
  obtain ⟨V', hV'⟩ : ∃ V' : Data G S, V' = Z.data.gauge fun x ↦ (u x)⁻¹ := ⟨_, rfl⟩
  have hback : V'.gauge u = Z.data := by
    funext i
    by_cases hi : i ≤ S.k
    · rw [hV', Data.gauge_apply_of_le _ _ hi, Data.gauge_apply_of_le _ _ hi]
      funext μ y
      change u _ * ((u _)⁻¹ * Z.data i μ y * ((u _)⁻¹)⁻¹) * (u _)⁻¹ = Z.data i μ y
      group
    · simp only [hV', Data.gauge, dite_eq_right hi]
  have hreg' : IsRegularData hr 𝔖.D' W.sites V' K.a₁v := by
    rw [hV', isRegularData_gauge_iff]
    exact hreg.mono hεa
  obtain ⟨V, hV⟩ : ∃ V : GField G S.size, V = (axialMinimiser hr 𝔖.D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').extend 1 := ⟨_, rfl⟩
  have hVr : restrict W.sites V = axialMinimiser hr 𝔖.D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V' := by rw [hV, restrict_extend]
  have hfield : restrict W.sites Z.field = restrict W.sites (V.gauge u) := by
    have h₁ : axialMinimiser hr 𝔖.D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v (V'.gauge u) = (axialMinimiser hr 𝔖.D' W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V').gauge u :=
      HD.toMinimiserUniquenessHyp.axialMinimiser_gauge hreg' u fun _ hF' ↦ by rw [hu]; exact hF'.gauge_cellGauge h₀
    rw [hZ.restrict_field, ← hback, h₁, ← hVr]
    rfl
  have hdev : V'.DeviationOnLayersLe 𝔖.D' W.sites (Data.averages hr U) (2 * ϑf) := by
    intro i hi d hd h₁ h₂
    obtain ⟨-, k₁, k₂⟩ := 𝔖.D'.mem_layerBonds.1 hd
    have hdW : d ∈ S.bondsWithin i hi W.sites := Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩
    have e₁ : u ((S.cells i hi).centre d.2) = h₀ ((S.cells i hi).centre d.2) := by rw [hu]; exact DomainSeq.cellGauge_centre_of_notMem h₀ hi k₁
    have e₂ : u ((S.cells i hi).centre (d.2 + unit _ d.1)) = h₀ ((S.cells i hi).centre (d.2 + unit _ d.1)) := by rw [hu]; exact DomainSeq.cellGauge_centre_of_notMem h₀ hi k₂
    have e₃ : Z.data i d.1 d.2 = h₀ ((S.cells i hi).centre d.2) * F i d.1 d.2 * (h₀ ((S.cells i hi).centre (d.2 + unit _ d.1)))⁻¹ := by
      refine Subtype.ext ?_
      have h : Z.data.toComplex i d.1 d.2 = F.toComplex.transform (fun x ↦ (h₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) i d.1 d.2 := hdata i hi d hd (Scales.bondsWithin_mono hWY hdW)
      rw [ComplexData.transform, dite_eq_left hi] at h
      exact h
    have e₄ : V' i d.1 d.2 = F i d.1 d.2 := by
      rw [hV', Data.gauge_apply_of_le _ _ hi]
      change (u ((S.cells i hi).centre d.2))⁻¹ * Z.data i d.1 d.2 * ((u ((S.cells i hi).centre (d.2 + unit _ d.1)))⁻¹)⁻¹ = F i d.1 d.2
      rw [e₁, e₂, e₃]
      group
    have e₅ : Data.averages hr ((restrict 𝔖.X U).extend 1) i d.1 d.2 = Data.averages hr U i d.1 d.2 :=
      Data.averages_apply_congr_of_restrict_eq (restrict_extend 1 (restrict 𝔖.X U)) hi ((HD.containsLayerBlocks i hi d hd h₁ h₂).trans (hWY.trans 𝔖.Y_subset_X))
    have e₆ : bondDeviation (F i) (Data.averages hr ((restrict 𝔖.X U).extend 1) i) d ≤ ENNReal.ofReal (2 * ϑf) :=
      GaugeGroup.IsMoveOn.bondDeviation_le (T := 𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (hFm i hi) hϑ₁ (Finset.mem_inter.2 ⟨hd, Scales.bondsWithin_mono hWY hdW⟩)
    rw [bondDeviation_eq_ofReal_norm_sub] at e₆ ⊢
    rwa [e₄, ← e₅]
  obtain ⟨-, -, -, h₃⟩ := H hmT (D := 𝔖.D') hF hMe hR W (U := U) (α := α) (δ := 2 * ϑf) hα (by positivity) (by linarith only [hα, hαϑ.trans (min_le_left _ _)]) hUp hUax hdev hVr
  have h₄ : bondDeviation (Data.averages hr V j) (Data.averages hr U j) b ≤ ENNReal.ofReal (A * (α + 2 * ϑf)) := h₃ hb hbΩ
  have h₅ : Data.averages hr Z.field j b.1 b.2 = Data.averages hr V j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq hfield hj hb, Data.averages_gauge]
    exact Data.gauge_apply_eq_self (Data.averages hr V) hj (by rw [hu]; exact hone _ (S.centre_mem_bondCells_left hj b)) (by rw [hu]; exact hone _ (S.centre_mem_bondCells_right hj b))
  rw [bondDeviation_eq_ofReal_norm_sub] at h₄ ⊢
  rw [h₅]
  refine h₄.trans (ENNReal.ofReal_le_ofReal ?_)
  linarith only [mul_nonneg hA₀.le hα]

end CoreLean.WilsonLoop

end
