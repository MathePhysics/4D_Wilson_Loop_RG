module

public import CoreLean.WilsonLoop.Core.SecondClassDensitySmall
public import CoreLean.WilsonLoop.Core.SummedFactors

/-!
# The factors of the components of the second class for small couplings

Core (`BALABAN_CORE.tex`), `lem:second-class-factor` and its use in `prop:summed-factors`.

The density of a component of the second class is bounded with the exponent `4r + 2` (see `SecondClassDensitySmall`). The hypothesis on the exponents is the Core's `18r + 1 < 2p₁`, since the gain of the failed test is of the order `ℓ^{2p₀}` and `4r + 2 < p_⋆ + 1 < 2p₀`.

* `HasSupportMovedMinimiser.exists_forSmall_hasSecondClassFactors`: `lem:second-class-factor`.
* `HasSupportMovedMinimiser.exists_forSmall_isSummedSystem_of_termsBound`: the conditions of `prop:summed-factors`, from the bounds of the regular terms and the `𝐑`-terms of the densities.
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The factors of the components of the second class** (Core, `lem:second-class-factor`), for small couplings: a component `X` of the second class of an operation has the factor `e^{-c_⋆ ℓ^{p_⋆}}`, `p_⋆ = 2p₁ - 14r`, times the factor of its old region, for every number `c_⋆`. The couplings have
bounded decrements, and the regular terms and the `𝐑`-terms of the densities before and after the operation are at most the costs of their layers with the factor `E₁`. -/
theorem HasSupportMovedMinimiser.exists_forSmall_hasSecondClassFactors (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q₀ : ComparisonConstants} (hQ₀ : Q₀.ComparesAt hG hr L K.eM₁ K.R₂) (ha₁ : 0 < K.a₁v) :
    ∃ (Cw : ℝ) (eMc₀ : ℕ), 1 ≤ Cw ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ Cd : ℝ⦄ ⦃Mmin : ℕ⦄ ⦃ρmin : ℕ → ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄ ⦃cl Cα δl : ℝ⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin → K.TwoMinimisersComparison hr hG eMc Kd Q → Cw ≤ Q.Cs →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc → K.IsLargePlaqDataConstants hr hG eMc cl Cα δl →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ (Kc : StepConsts G) (D : ThresholdData) (M : ℕ) (ν : LumpedNumbers) (M₀ : ℝ), Mmin ≤ M → 0 < M₀ → 0 ≤ D.q₀ → D.p₁ ≤ D.q₀ → D.q₁ = D.q₀ → 18 * D.r + 1 < 2 * D.p₁ →
      ν.c₉ = c₉ → ν.B₈ = B₈ → ν.Kd = Kd → ν.smallness = c₉ * (M : ℝ)⁻¹ ^ 10 → 0 < ν.εf → 0 ≤ ν.A → 0 < ν.δ₂ → 0 < ν.δ₅ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch b cstar : ℝ, 0 ≤ E₁ → 0 < β' → 0 ≤ B₀ → kappaC + 1 ≤ κ → 8 < κ₀ → 0 ≤ E₀c → 0 ≤ b → 0 ≤ cstar →
    ForSmall D fun s C => ∀ (hL : 28 ≤ C.L) (hCL : C.L = L), C.M = M → s.κs ≤ 1 / 4 → (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
      ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ → Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ →
      (∀ q, Φ.Sp.relicNumber q = relicCount C Φ.s.ĝ q.1) → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op D β M₀ aStar → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (n : ℕ) (hk : n < C.k) (𝓡 : Φ.Run op hL ν Kc n hk.le) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) (w : ℕ),
        𝓡.IsNext hk ϱ → Φ.IsConstructed w ϱ' → ϱ'.density.couplings = ϱ.density.couplings → Φ.HasTermsBound ν.α E₁ β' ϱ.density → Φ.HasTermsBound ν.α E₁ β' ϱ'.density →
          𝓡.HasSecondClassFactors heM₁ E₁ β' cstar (2 * D.p₁ - 14 * D.r) ϱ ϱ' := by
  obtain ⟨Cw, eMc₀, hCw, H⟩ := hS.exists_hasSecondClassDensityBound hL28 hK hQ₀
  refine ⟨Cw, eMc₀, hCw, fun eMc c₉ B₈ c₁₀ C₁₄ Cd Mmin ρmin Q cl Cα δl heMc hMc hc hb hd hQ hCwQ hsum hlog hlp ↦ ?_⟩
  obtain ⟨a₁, ha₁', H⟩ := H heMc hMc hc hb hd hQ hCwQ hsum hlog
  obtain ⟨cst, hcst, hcK⟩ := K.exists_isStageConstant hr hG
  have hR₂ : K.R₂ * K.M₁ ≤ L ^ eMc := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  refine ⟨min a₁ (min cst (min cl K.a₁v) / 2), lt_min ha₁' (half_pos (lt_min hcst (lt_min hlp.1 ha₁))), fun aStar haS haa Kc D M ν M₀ hM hM₀ hq₀ hpq hq₁ hp hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b cstar hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0 hcs ↦ ?_⟩
  have h2a : 2 * aStar ≤ min cst (min cl K.a₁v) := by linarith only [haa.trans (min_le_right _ _)]
  have hr2 := D.two_le_r
  have hp₁ := D.p₁_lt
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  have hap₀ : 0 < a.p₀ := by rw [ha]; show 0 < D.p₀; linarith only [hr2, hp₁, hp]
  have hap : 18 * a.r + 1 < 2 * a.p₁ := by rw [ha]; exact hp
  have haq : 0 ≤ a.q₁ := by rw [ha]; exact hq₀.trans_eq hq₁.symm
  obtain ⟨CR, hCR, g₁, hg₁, G₁⟩ := H aStar haS (haa.trans (min_le_left _ _)) Kc a M ν M₀ hM hM₀ hap₀ (by rw [ha]; exact hpq) (by rw [ha]; exact hq₁.ge) hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0
  obtain ⟨CM, hCM, g₂, hg₂, G₂⟩ := MinimiserConstants.exists_hasSecondClassMass hL28 hK hcst hcK Kc (h2a.trans (min_le_left _ _)) a M hap₀ (cθ := cθ) (ch := ch) (κ := κ) (M₀ := M₀) hE₁ hB₀ hβ' hκ₀ hE₀c (WalkFamilies.gammaGap_pos Kc.hG Kc.R₀ Kc.𝔫.rM) hCR
  obtain ⟨g₃, hg₃, G₃⟩ := MinimiserConstants.exists_hasSecondClassFactors hL28 hK hR₂ hb hlp Kc haS.le (h2a.trans ((min_le_right _ _).trans (min_le_left _ _))) (h2a.trans ((min_le_right _ _).trans (min_le_right _ _))) a M hap₀ haq hap (cθ := cθ) (ch := ch) (κ := κ) hE₁ hB₀ hβ' hκ₀ hE₀c hM₀ hcs hCM
  refine forSmall_of_eventually D ?_
  rw [← ha]
  filter_upwards [Ioc_mem_nhdsGT hg₁, Ioc_mem_nhdsGT hg₂, Ioc_mem_nhdsGT hg₃] with γ h₁ h₂ h₃ S ĝ hadm hγk hL hCL hCM hκs hdec Φ hΦK heMc' hM₂ h𝔱 hΦ hΦB hrc op β hop heM₁ n hk 𝓡 ϱ ϱ' w hnext hcon hcoup hT hT'
  have hop' : Φ.IsOperationNumbers op a.thresholdData β M₀ aStar := by rw [ha]; exact ⟨hop.depth, hop.δ'_eq, hop.β_eq, hop.M₀_eq, hop.aStar_eq, hop.width_eq⟩
  have F₁ := G₁ S ĝ hadm hCM (hγk.trans h₁.2) hdec hL hCL Φ hΦK heMc' hM₂ h𝔱 hκs hΦ hΦB hrc op β hop' heM₁ n hk 𝓡 ϱ ϱ' w hnext hcon hcoup hT hT'
  have F₂ := G₂ S ĝ hadm hCM (hγk.trans h₂.2) hL hCL Φ hΦK hM₂ h𝔱 hκs hΦ hΦB op β hop' heM₁ n hk ν 𝓡 ϱ ϱ' hnext F₁
  have F₃ := G₃ S ĝ hadm hCM (hγk.trans h₃.2) hL hCL Φ hΦK heMc' hM₂ h𝔱 hκs hΦ hΦB op β hop' heM₁ n hk ν 𝓡 ϱ ϱ' w hnext hcon F₂
  rw [ha] at F₃
  exact F₃

/-- **The conditions of `prop:summed-factors` for small couplings** (Core), without a hypothesis on the components of the second class: the system of the frame and the operation has the bounds of `prop:large-field-factors` and `prop:summed-factors`. The regular terms and the `𝐑`-terms of the densities of the
construction are at most the costs of their layers with the factor `E₁`. -/
theorem HasSupportMovedMinimiser.exists_forSmall_isSummedSystem_of_termsBound (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q₀ : ComparisonConstants} (hQ₀ : Q₀.ComparesAt hG hr L K.eM₁ K.R₂) (ha₁ : 0 < K.a₁v) :
    ∃ (Cw : ℝ) (eMc₀ : ℕ), 1 ≤ Cw ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ Cd : ℝ⦄ ⦃Mmin : ℕ⦄ ⦃ρmin : ℕ → ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄ ⦃cl Cα δl : ℝ⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin → K.TwoMinimisersComparison hr hG eMc Kd Q → Cw ≤ Q.Cs →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc → K.IsLargePlaqDataConstants hr hG eMc cl Cα δl → K.IsCriticalClosedConstants hr hG eMc c₉ →
    ∀ ⦃cb δb Cb : ℝ⦄, 0 < cb → 0 < δb → 0 ≤ Cb → K.BondComparison hr hG eMc cb δb Cb → ∀ ⦃cs cc ϱc : ℝ⦄, 0 < cs → 0 < cc → K.IsStageCoerciveConstant hr hG cs cc ϱc → ϱc ≤ ((27 * L ^ eMc : ℕ) : ℝ) →
    ∀ ⦃s' : ℕ⦄ ⦃cB B : ℝ⦄, IsPlaquetteBallConstants hG L s' cB B → s' * L ≤ 27 * L ^ eMc → ∀ ⦃Q' : LocalisedBackgroundConstants⦄ ⦃c₀ Cα' δ' : ℝ⦄, K.IsLayerComparisonConstants hr hG eMc c₀ Cα' δ' → K.IsLocalisedBackgroundConstants hr hG eMc Q' → 0 ≤ Cα' → 0 < δ' → ∀ Kc : StepConsts G,
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → 2 * aStar ≤ c₀ → ∀ (eM : ℕ) (γ₀ C₄ : ℝ), 0 < γ₀ → 0 ≤ C₄ → K.IsDeviationActionBound hr hG Q' γ₀ C₄ aStar eM →
    ∀ (D : ThresholdData) (M : ℕ) (ν : LumpedNumbers) (M₀ : ℝ), 1 ≤ M → Mmin ≤ M → summationR1 L (1 / 2) Q'.δ₂ ≤ 27 * (M : ℝ) → 0 < M₀ → 0 ≤ D.q₀ → D.p₁ ≤ D.q₀ → D.q₁ = D.q₀ → 18 * D.r + 1 < 2 * D.p₁ →
      ν.c₉ = c₉ → ν.B₈ = B₈ → ν.Kd = Kd → ν.smallness = c₉ * (M : ℝ)⁻¹ ^ 10 → 0 < ν.εf → 0 ≤ ν.A → 0 < ν.δ₂ → 0 < ν.δ₅ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ b : ℝ, 0 ≤ E₁ → 0 < β' → 0 ≤ B₀ → kappaC + 1 ≤ κ → 8 < κ₀ → 0 ≤ E₀c → 0 < K₁ → K₁ ≤ 1 → 0 ≤ b →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ CS₀ : ℝ, 0 ≤ CS₀ ∧ ∀ cstar CS : ℝ, 0 < cstar → cstar ≤ c₁ → CS₀ ≤ CS → ForSmall D fun s C => ∀ (hL : 28 ≤ C.L) (hCL : C.L = L), C.M = M → C.eM = eM → s.κs ≤ 1 / 4 → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) →
      (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
      ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ → Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → Φ.K₁ = K₁ →
        (∀ q, Φ.Sp.relicNumber q = relicCount C Φ.s.ĝ q.1) → (∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (s.ε j) (D.admissibleConstants.cascadeThreshold C.L s.ĝ j))) →
        (∀ {m : ℕ} {hm : m ≤ C.k} (w : ℕ) (ϱ : IndexedDensity C G m hm), Φ.IsConstructed w ϱ → Φ.HasTermsBound ν.α E₁ β' ϱ.density) →
        ∀ (op : ℕ → ROperationParams) (β : ℝ), s.κs ≤ β / 4 → Φ.IsOperationNumbers op D β M₀ aStar → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k),
          Φ.IsSummedSystem op hL ν Kc heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ := by
  obtain ⟨Cw, eMc₀, hCw, H⟩ := hS.exists_forSmall_hasSecondClassFactors hL28 hK hQ₀ ha₁
  refine ⟨Cw, eMc₀, hCw, fun eMc c₉ B₈ c₁₀ C₁₄ Cd Mmin ρmin Q cl Cα δl heMc hMc hc hb hd hQ hCwQ hsum hlog hlp hcl cb δb Cb hcb hδb hCb hbond cs cc ϱc hcs hcc hcoer hϱ s' cB B hB hsM Q' c₀ Cα' δ' hcomp hQ' hCα' hδ' Kc ↦ ?_⟩
  obtain ⟨a₁, ha₁', H⟩ := H heMc hMc hc hb hd hQ hCwQ hsum hlog hlp
  obtain ⟨a₂, ha₂, H'⟩ := hS.exists_forSmall_isSummedSystem hL28 hK hMc hc hcl hb hQ hsum hcb hδb hCb hbond hcs hcc hcoer hϱ hB hsM hlp hcomp hQ' hCα' hδ' ha₁ Kc
  refine ⟨min a₁ a₂, lt_min ha₁' ha₂, fun aStar haS haa hac eM γ₀ C₄ hγ₀ hC₄ hdev D M ν M₀ hM1 hM hsum' hM₀ hq₀ hpq hq₁ hp hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ b hE₁ hβ' hB₀ hκ hκ₀ hE₀c hK₁ hK₁1 hb0 ↦ ?_⟩
  obtain ⟨c₁, hc₁, CS₀, hCS₀, H'⟩ := H' aStar haS (haa.trans (min_le_right _ _)) hac eM γ₀ C₄ hγ₀ hC₄ hdev D M hM1 hsum' hq₀ hq₁ (by linarith only [hp]) E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ hE₁ hB₀ hβ' hκ₀ hE₀c hK₁ hK₁1
  refine ⟨c₁, hc₁, CS₀, hCS₀, fun cstar CS hcs0 hcs1 hCS ↦ ?_⟩
  have G₁ := H aStar haS (haa.trans (min_le_left _ _)) Kc D M ν M₀ hM hM₀ hq₀ hpq hq₁ hp hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b cstar hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0 hcs0.le
  refine (G₁.and (H' cstar CS hcs0 hcs1 hCS)).mono fun s C ⟨F₁, F₂⟩ hL hCL hCM hCeM hκs hsize hdec Φ hΦK heMc' hM₂ h𝔱 hΦ hΦB hΦK₁ hrc hδd hT op β hκβ hop heM₁ ↦ ?_
  exact F₂ hL hCL hCM hCeM hκs hsize Φ hΦK heMc' hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op β M₀ hκβ hop ν (hCM ▸ hνs) heM₁ fun n hk 𝓡 ϱ ϱ' w hnext hoper hcon _ ↦
    F₁ hL hCL hCM hκs hdec Φ hΦK heMc' hM₂ h𝔱 hΦ hΦB hrc op β hop heM₁ n hk 𝓡 ϱ ϱ' w hnext hcon hoper.couplings_eq (hT _ ϱ hnext.isConstructed) (hT w ϱ' hcon)

end CoreLean.WilsonLoop

end
