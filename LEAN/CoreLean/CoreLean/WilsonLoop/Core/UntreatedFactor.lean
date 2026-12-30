module

public import CoreLean.WilsonLoop.Core.FreshRIntegrals
public import CoreLean.WilsonLoop.Core.LabelDataOrdersSum
public import CoreLean.WilsonLoop.Core.OperationFailures
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.Core.UntreatedChainCosts
public import CoreLean.WilsonLoop.Core.UntreatedLineage
public import CoreLean.WilsonLoop.Core.UntreatedMass
public import CoreLean.WilsonLoop.Core.UntreatedNumbers
public import CoreLean.WilsonLoop.Core.UntreatedRegular

/-!
# The factor of a component in which the operation fails

Core (`BALABAN_CORE.tex`), `lem:untreated-factor`: the relative factor of a small and old component `X` with the weight `1 - P_X` is at most that of the old region `Z_h ∩ X` with the factor
`exp(-c_⋆ ℓ^{p_⋆})`, `ℓ = log ĝ_n⁻²`.

* `StepFrame.Run.HasUntreatedFactors`: the conclusion, for the fresh density after a sequence of densities of the construction.
* `HasSupportMovedMinimiser.exists_untreatedFactor_le`: the lemma.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The factors of the components in which the operation fails** (Core, `lem:untreated-factor`, `eq:untreated-factor`), for the fresh density `ϱ` of the order `n + 1` after the sequence `𝓡`. Let `X` be a component of the term `i'` on
which the operation may act, and let the terms `i j` of the orders `j ≤ n` be those from which `i'` is formed. Then `Z_h ∩ X` is a component of the region of large fields of `i h`, and
`𝔗^rel(X; 1 - P_X) ≤ 𝔗^rel_h(Z_h ∩ X) exp(-c_⋆ ℓ^{p_⋆})` for every orientation of the box. -/
def StepFrame.Run.HasUntreatedFactors {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} (𝓡 : Φ.Run op hL s₀ K n hk.le)
    (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (E₁ β' cstar pstar : ℝ) (ϱ : IndexedDensity C G (n + 1) hk) : Prop :=
  ∀ (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index), 𝓡.IsLineage i → Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i' →
    ∀ X : (ϱ.density.term i').label.largeComponents, X.1 ∈ ϱ.oldComponents (op (n + 1)) i' → ∀ R : SignedPerm (Fin 4), ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n,
      ∃ Y : ((𝓡.after _ hh).density.term (i _ hh)).label.largeComponents,
        (C.pi _ (hh.trans hk.le)).unionSites Y.1 = (ϱ.density.term i').label.Z ((op (n + 1)).oldOrder (n + 1)) ∩ (C.pi (n + 1) hk).unionSites X.1 ∧
        ENNReal.ofReal (Real.exp ((ϱ.density.term i').numbersCost Φ.c Φ.s.g op K.𝔫.F.γr ((C.pi (n + 1) hk).unionSites X.1) + (ϱ.density.term i').boundaryCost Φ.c ((C.pi (n + 1) hk).unionSites X.1) +
              (ϱ.density.term i').cellCost Φ.c ((C.pi (n + 1) hk).unionSites X.1) E₁ β' Φ.s.ĝ)) *
            weightedMass Φ.c Φ.Sp (ϱ.form i') (op (n + 1)) heM₁ (2 * (op (n + 1)).aStar) Φ.s.g X (fun x ψ ↦
              ENNReal.ofReal (1 - (ϱ.density.term i').operationAverageFactor (op (n + 1)) hL (Φ.c.stageNumbers Φ.s.g) X.1 R s₀ ((ϱ.form i').replace X x ψ))) ≤
          Φ.factor op K heM₁ E₁ β' ((𝓡.after _ hh).formed (i _ hh)) Y * ENNReal.ofReal (Real.exp (-cstar * logInv (Φ.s.ĝ (n + 1)) ^ pstar))

variable [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The factor of a component in which the operation fails** (Core, `lem:untreated-factor`), with the constants of `prop:operation-failures` and the exponent `p_⋆ = 2p₁ - 14r > 4r + 1`. The bounds `δ_j` of the data in the layers
are those of `prop:history-regular`: at most `2L²(1 + κ_s) max(ε_j, δ̄_j)`. -/
theorem HasSupportMovedMinimiser.exists_untreatedFactor_le (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hcl : K.IsCriticalClosedConstants hr hG eMc c₉) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) {cs cc ϱ : ℝ} (hcs : 0 < cs) (hcc : 0 < cc) (hcoer : K.IsStageCoerciveConstant hr hG cs cc ϱ) (hϱ : ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ))
    {s : ℕ} {cB B : ℝ} (hB : IsPlaquetteBallConstants hG L s cB B) (hsM : s * L ≤ 27 * L ^ eMc)
    {cl Cα δl : ℝ} (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) (Kc : StepConsts G) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∀ (a : AdmissibleConstants) (M : ℕ), 1 / 2 < a.p₀ → 0 ≤ a.q₁ → 18 * a.r + 1 < 2 * a.p₁ → ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch : ℝ, 0 ≤ E₁ → 0 ≤ B₀ → 0 < β' → 8 < κ₀ → 0 ≤ E₀c →
    ∃ cStar > (0 : ℝ), ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G),
      (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → ∀ (op : ℕ → ROperationParams) (β M₀ : ℝ), S.κs ≤ β / 4 → Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      (∀ j ≤ S.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (S.ε j) (a.cascadeThreshold S.L ĝ j))) →
      ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (hk : n < S.k) (s₀ : LumpedNumbers) (_ : s₀.smallness = c₉ * (S.M : ℝ)⁻¹ ^ 10) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ : IndexedDensity S.toCubeSystem G (n + 1) hk), 𝓡.IsNext hk ϱ →
        𝓡.HasUntreatedFactors heM₁ E₁ β' cStar (2 * a.p₁ - 14 * a.r) ϱ := by
  classical
  obtain ⟨a₀, ha₀, H₁⟩ := hS.exists_le_action_of_failsFirst hL28 hK hMc hc hb hQ hsum hcb hδb hCb hbond hcs hcc hcoer hϱ hB hsM hlp
  refine ⟨a₀, ha₀, fun aStar haS haa a M hp₀ hq₁ hp E₁ β' B₀ κ κ₀ E₀c cθ ch hE₁ hB₀ hβ' hκ₀ hE₀c ↦ ?_⟩
  have hr2 := a.two_le_r
  have hp₀' : 0 < a.p₀ := one_half_pos.trans hp₀
  have hp₁ : 0 ≤ a.p₁ := by linarith only [hr2, hp]
  have hL1 : 1 < L := by omega
  have hγW := WalkFamilies.gammaGap_pos Kc.hG Kc.R₀ Kc.𝔫.rM
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  obtain ⟨cS, hcS, γ₁, hγ₁, G₁⟩ := H₁ aStar haS haa a M hp₀'.le hp₁ hq₁
  obtain ⟨CE, hCE⟩ : ∃ x, x = max 0 (cellConst L β' a.cg E₀c κ₀) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := hCE ▸ le_max_left _ _
  obtain ⟨Cn, hCn, G₂⟩ := a.exists_untreatedCost_le hr hG hL1 M hp₀' Kc.𝔫.F.γr (WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM) hγW hB₀ hE₁ hCE0 (Module.finrank ℝ (GaugeGroup.LieSpace hG))
  have G₃ := a.exists_depth_mul_le hL1 (e := 4 * a.r + 1) (by linarith only [a.two_le_r]) (by linarith only [hp]) hCn hcS
  have G₄ := a.exists_le_threshold_sq hp (2 * cS) (div_pos hγW (mul_pos (by norm_num : (0 : ℝ) < 8) hN))
  have G₅ := a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1)
  have G₆ := a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min one_pos (Real.exp_pos (-(a.p₀ + a.cascadeExponent L))))))
  obtain ⟨γ₀, hγ₀, hγ₀₁, G₂, G₃, G₄, G₅, G₆⟩ := (eventually_mem_nhdsWithin.and ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT hγ₁)).and (G₂.and (G₃.and (G₄.and (G₅.and G₆)))))).exists
  refine ⟨cS, hcS, γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β M₀ hκβ hop hδd heM₁ n hk s₀ hs₀c 𝓡 ϱ hnext i i' hi hi' X hX R
  subst hSL hSM
  have G₂ := G₂ hadm hγ rfl rfl (n + 1) hk
  have G₃ := G₃ hadm hγ rfl (n + 1) hk
  have G₄ := G₄ hadm hγ (n + 1) hk
  have G₅ := G₅ hadm hγ
  have G₆ := G₆ hadm hγ
  have hs := hΦ.s_eq
  have hg : Φ.s.g = S.coupling := congrArg StepNumbers.g hs
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hs
  have hSs := (Φ.c.minimiserSetting_of_sigma_eq hK hΦK hM₂ Φ.s.g).1
  have hSK := (Φ.c.minimiserSetting_of_sigma_eq hK hΦK hM₂ Φ.s.g).2
  -- the numbers
  have hεr : ∀ j ≤ S.k, (Φ.c.historyTests.ε j).toReal = S.ε j := fun j hj ↦ (congrArg ENNReal.toReal (hΦ.ε_eq j hj)).trans (ENNReal.toReal_ofReal (S.ε_pos j hj).le)
  have hϑr : ∀ j ≤ S.k, (Φ.c.historyTests.ϑ j).toReal = S.ϑ j := fun j hj ↦ (congrArg ENNReal.toReal (hΦ.ϑ_eq j hj)).trans (ENNReal.toReal_ofReal (by
    show 0 ≤ S.ϑ j
    rw [hadm.ϑ_eq j hj]
    exact mul_nonneg (div_nonneg a.A₁_pos.le a.A₀_pos.le) (S.ε_pos j hj).le))
  have hgp : ∀ j ≤ S.k, 0 < Φ.s.g j := fun j hj ↦ hg ▸ hadm.coupling_pos hj
  have hnum : (Φ.c.stageNumbers Φ.s.g).HasSystemNumbers (n + 1) :=
    ⟨hΦ.κs_eq, fun j _ ↦ congrFun hg j, fun j hj ↦ hΦ.ε_eq j (hj.trans hk), fun j hj ↦ hΦ.ϑ_eq j (hj.trans hk)⟩
  -- the component and its chain
  have hXo : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X.1 := Label.mem_smallOldComponents.1 (mem_filter.1 hX).1
  have hw : ∀ j < S.k, 8 ≤ (op (j + 1)).width := fun j hj ↦ by
    rw [hop.width_eq j hj]
    have := le_max_right ⌈(StepFrame.operationWidth op j * S.R j : ℚ) / (S.L * S.R (j + 1))⌉₊ 10
    omega
  obtain ⟨hh, hext, b, hchain⟩ := StepFrame.Run.exists_untreatedChain hi hi' hw hX
  obtain ⟨Y, hYm, hY⟩ := hXo.exists_component le_rfl hXo.oldOrder_lt hext
  refine ⟨hh, ⟨Y, hYm⟩, hY, ?_⟩
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop.depth (n + 1) hk _ _ (hs ▸ ParameterSystem.isDepth_stepNumbers hXo.isActive.isDepthStart (one_pos.trans_le (G₅ (n + 1) hk)))
  have hhd : (op (n + 1)).oldOrder (n + 1) + (op (n + 1)).depth = n + 1 := Nat.sub_add_cancel hXo.isActive.depth_lt.le
  have hhm : ∀ m, (op (n + 1)).oldOrder (n + 1) ≤ m → n + 1 - S.depth a ĝ (n + 1) ≤ m := fun m hm ↦ by
    rw [← hdep]
    exact hm
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hx] at G₂ G₃ G₄
  obtain ⟨B₁, hB₁⟩ : ∃ y, y = Cn * x ^ (4 * a.r + 1) := ⟨_, rfl⟩
  rw [← hB₁] at G₂ G₃
  have hx1 : 1 ≤ x := hx ▸ G₅ (n + 1) hk
  have hB₁0 : 0 ≤ B₁ := hB₁ ▸ mul_nonneg hCn (Real.rpow_nonneg (zero_le_one.trans hx1) _)
  -- the costs
  have hcell : ∀ j ≤ n + 1, 0 ≤ 1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 j, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ∧
      1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 j, (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE := fun j hj ↦ by
    have h := hΦ.cell_le (hadm.stepNumbers.of_ref_le one_pos fun l hl ↦ ((G₆ l hl).2.trans_le (min_le_left _ _)).le) le_rfl hκ₀ hE₀c hβ' hL1 (hj.trans hk)
    exact ⟨h.1, h.2.trans (hCE ▸ le_max_right _ _)⟩
  have hbn : ∀ m, ∃ bn : ℝ, (op (n + 1)).oldOrder (n + 1) ≤ m → m < n + 1 → 0 ≤ bn ∧ (∀ (hm : m < S.k) (q : (S.s (m + 1) hm).Idx) (Ω Λ : Finset (Site S.size)),
        |CoreTerm.stepNumber Φ.c Φ.s.g Kc.𝔫.F.γr hm q Ω Λ - CoreTerm.stepNumber Φ.c Φ.s.g Kc.𝔫.F.γr hm q univ univ| ≤ bn * #((S.cells (m + 1) hm).pointsIn ((S.s (m + 1) hm).sites q))) ∧
      (81 * bn + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4 ≤ B₁ := fun m ↦ by
    by_cases h : (op (n + 1)).oldOrder (n + 1) ≤ m ∧ m < n + 1
    · obtain ⟨bn, h1, h2, h3⟩ := (G₂ m h.2 (hhm m h.1)).1 Φ.c (hΦ.ε_eq m (h.2.le.trans hk))
      exact ⟨bn, fun _ _ ↦ ⟨h1, hg ▸ h2, hΦB ▸ h3⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose bn hbn using hbn
  have hXZ : (S.pi (n + 1) hk).unionSites X.1 = (ϱ.density.term i').label.Z (n + 1) ∩ (S.pi (n + 1) hk).unionSites X.1 := (inter_eq_right.2 (Label.unionSites_subset_Z_of_mem_largeComponents X.2)).symm
  have hself : (ϱ.density.term i').label.ExtendsIn (ϱ.density.term i').label ((S.pi (n + 1) hk).unionSites X.1) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
  have hcosts := hchain.costs_le (op := op) hXo rfl le_rfl le_rfl hself (hΦB ▸ hB₀) hE₁ hcell (fun m h1 h2 ↦ (hbn m h1 h2).1) (fun m hm h1 h2 ↦ (hbn m h1 h2).2.1 hm) X hXZ ⟨Y, hYm⟩ hY
  -- the mass
  have hterm := hnext.isConstructed.isStepDensity.isDensity.term i'
  have hs₀ : 0 ≤ s₀.smallness := hs₀c ▸ mul_nonneg hc.pos.le (by positivity)
  have hmass := hchain.weightedMass_le X hXo rfl (κ := fun _ ↦ ENNReal.ofReal (Real.exp B₁)) (fun m h1 h2 q hq ↦ ENNReal.ofReal_le_ofReal ((G₂ m h2 (hhm m h1)).2.1 q hq)) ⟨Y, hYm⟩ hY
    (Q₀ := op ((op (n + 1)).oldOrder (n + 1))) ((hop.aStar_eq _).trans (hop.aStar_eq _).symm) (heM₁ := heM₁) (hSs.stagesMinimal hXo hL) (R := R) (T := 2 * cS * x ^ (2 * a.p₁ - 14 * a.r))
    ((hXo.isBoxWeightMeasurable (𝔫 := Φ.c.stageNumbers Φ.s.g) (heMc ▸ hSK) hcl hs₀ hs₀c.le R).isBoxMeasurable hSs) (fun m hm ↦ ?_) (fun m hm ↦ hgp _ (hm.le.trans hk)) (fun m hm ↦ ?_) (fun z _ ↦ ?_) fun z ψ hne V' Gj hV' hF U hU ↦ ?_
  · -- the end
    have hprod := prod_cost_le (h := (op (n + 1)).oldOrder (n + 1)) (d := (op (n + 1)).depth) (T := 2 * cS * x ^ (2 * a.p₁ - 14 * a.r)) hB₁0 (κ := fun _ ↦ ENNReal.ofReal (Real.exp B₁)) (fun _ _ ↦ le_rfl)
      (c := fun m ↦ (81 * bn m + 2 * 104 ^ 4 * PolymerGrid.D7 * Φ.c.B₀ * 5 ^ 4 + E₁ * (2 * (CE + 1))) * ((S.L * (S.M * S.R (m + 1)) : ℕ) : ℝ) ^ 4 * 100 ^ 4)
      (fun m hm ↦ (hbn m (mem_Ico.1 hm).1 (hhd ▸ (mem_Ico.1 hm).2)).2.2)
      (z := fun m ↦ (gaugeNormalisation G (Φ.s.g ((op (n + 1)).oldOrder (n + 1) + m)) (Φ.c.historyTests.ε ((op (n + 1)).oldOrder (n + 1) + m)).toReal ^
          ((S.L ^ 4 - 1) * #((ϱ.density.term i').label.stepGaugePoints X.1 (hXo.isActive.oldOrder_add_lt m.2))))⁻¹)
      (b := fun m ↦ (ϱ.density.term i').label.stageGaugeFixingBound (op (n + 1)).toOperationParams X.1 (Φ.c.stageNumbers Φ.s.g) ((op (n + 1)).oldOrder (n + 1) + m) (hXo.isActive.oldOrder_add_lt m.2))
      (fun m ↦ inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G _ _) _))
      (fun m ↦ by
        have hm := hXo.isActive.oldOrder_add_lt m.2
        rw [hεr _ (hm.le.trans hk), hg]
        exact (G₂ _ hm (hhm _ (Nat.le_add_right _ _))).2.2 _ (hXo.card_stepGaugePoints_le (Nat.le_add_right _ _) hm))
      (fun m ↦ by
        have hm := hXo.isActive.oldOrder_add_lt m.2
        have h := (G₂ _ hm (hhm _ (Nat.le_add_right _ _))).2.2 _ (hXo.card_stageGaugePoints_le (Nat.le_add_right _ _) hm)
        rw [← hεr _ (hm.le.trans hk), ← hg] at h
        exact h)
      (((𝓡.after _ hh).density.term (i _ hh)).componentMass Φ.c Φ.Sp ((𝓡.after _ hh).form (i _ hh)) (op ((op (n + 1)).oldOrder (n + 1))) heM₁ (2 * (op ((op (n + 1)).oldOrder (n + 1))).aStar) Φ.s.g ⟨Y, hYm⟩)
    rw [hhd] at hprod
    have hexp : ((op (n + 1)).depth + 1 : ℝ) * (4 * B₁ + 3) - 2 * cS * x ^ (2 * a.p₁ - 14 * a.r) ≤ -cS * logInv (Φ.s.ĝ (n + 1)) ^ (2 * a.p₁ - 14 * a.r) := by
      rw [hĝ, logInv_eq_log_zpow, ← hx, hdep]
      linarith only [G₃]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hcosts)) hmass).trans ?_
    rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
    refine (mul_le_mul' le_rfl (hprod.trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hexp))))).trans (le_of_eq ?_)
    rw [← mul_assoc]
    rfl
  · rw [hεr _ (hm.le.trans hk)]
    exact S.ε_pos _ (hm.le.trans hk)
  · rw [hϑr _ (hm.le.trans hk), hg]
    exact G₄ _ hm.le
  · -- the lower bound of the coupling function
    refine (ϱ.density.term i').formation.isNested.le_invCouplingSq hterm.cutoff z le_rfl fun j hj ↦ ?_
    have hj' := hj.trans hk
    have h1 : Φ.s.g j ≤ Real.sqrt (3 / 2) * Φ.s.g (n + 1) := by
      rw [hg]
      exact (hadm.coupling_le_ref j hj').trans (mul_le_mul_of_nonneg_left ((hadm.ref_mono hj hk).trans (hadm.ref_le_coupling _ hk)) (Real.sqrt_nonneg _))
    have h2 := pow_le_pow_left₀ (hgp j hj').le h1 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
    have h3 := pow_pos (hgp j hj') 2
    have h4 := pow_pos (hgp _ hk) 2
    rw [one_div]
    exact inv_anti₀ h3 (by linarith only [h2, h4])
  · -- the action where a factor of the operation fails first
    obtain ⟨p, hp⟩ : ∃ p, Φ.IsStepTermOf hk Kc _ _ _ p (ϱ.formed i') := ⟨_, hi'.choose_spec.1⟩
    have hne' : (ϱ.formed i').1.bareDensity Φ.c Φ.Sp (ϱ.formed i').2 X ((ϱ.formed i').2.replace X z ψ) (((ϱ.formed i').2.split ((ϱ.formed i').2.replace X z ψ)).2 X) ≠ 0 := by
      have hrep := (ϱ.formed i').2.replace_self X ((ϱ.formed i').2.replace X z ψ)
      have hψ : ((ϱ.formed i').2.split ((ϱ.formed i').2.replace X z ψ)).2 X = ψ :=
        (congrArg (fun q ↦ q.2 X) ((ϱ.formed i').2.split_replace X z ψ)).trans (Function.update_self ..)
      refine fun h0 ↦ hne (Eq.trans ?_ h0)
      unfold CoreTerm.bareDensity
      rw [hrep, hψ]
    obtain ⟨⟨ε, hε, hreg⟩, htest⟩ := hp.data_of_bareDensity_ne_zero X hXo _ hne'
    have hav : (ϱ.formed i').1.HasAveragedData Φ.c.cubeTest.hr := by
      obtain ⟨d, hd⟩ := hp
      rw [hd]
      exact d.hasAveragedData_formed (𝓡.hasAveragedData_after n le_rfl _) _
    -- the constant of the regularity
    have hδ : max (Φ.c.historyTests.newDataConstant ε) (2 * ((1 + Φ.c.historyTests.κs) * (Φ.c.historyTests.ε (n + 1)).toReal)) ≤ 4 * (S.L : ℝ) ^ 2 * a.cascadeThreshold S.L ĝ (n + 1) := by
      have hL2 : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.one_lt_L.le)
      have hκ1 : Φ.c.historyTests.κs = S.κs := hΦ.κs_eq
      have hκ0 := S.κs_pos
      have hε₁ : ∀ j ≤ S.k, S.ε j ≤ a.cascadeThreshold S.L ĝ j := fun j hj ↦ (hadm.ε_eq j hj).trans_le (a.couplingThreshold_le_cascadeThreshold hL1.le (hadm.ref_pos hj) (G₅ j hj))
      have hmono : a.cascadeThreshold S.L ĝ n ≤ a.cascadeThreshold S.L ĝ (n + 1) := a.cascadeThreshold_le_cascadeThreshold hL1.le (hadm.ref_pos hk.le) (hadm.ref_mono (Nat.le_succ n) hk)
        ((G₆ _ hk).2.trans_le (min_le_left _ _)) ((G₆ _ hk).2.trans_le (min_le_right _ _)).le
      have hδ0 : 0 ≤ a.cascadeThreshold S.L ĝ (n + 1) := (S.ε_pos _ hk).le.trans (hε₁ _ hk)
      refine max_le ((hε.trans (hδd n hk.le)).trans ?_) ?_
      · rw [max_eq_right (hε₁ n hk.le), newDataConstant, hκ1]
        have h1 := mul_le_mul (by linarith only [hκs] : 1 + S.κs ≤ 2) hmono ((S.ε_pos n hk.le).le.trans (hε₁ n hk.le)) zero_le_two
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (S.L : ℝ) ^ 2)
        linarith only [h2]
      · rw [hκ1, hεr _ hk]
        have h1 := mul_le_mul (by linarith only [hκs] : 1 + S.κs ≤ 2) (hε₁ _ hk) (S.ε_pos _ hk).le zero_le_two
        have h2 := mul_le_mul_of_nonneg_right hL2 hδ0
        linarith only [h1, h2]
    have hreg' := hXo.isRegularData_stageLocalData_zero hL (Φ.c.stageNumbers Φ.s.g) (mul_nonneg (by positivity) (((S.ε_pos _ hk).le.trans_eq (hadm.ε_eq _ hk)).trans (a.couplingThreshold_le_cascadeThreshold hL1.le (hadm.ref_pos hk) (G₅ _ hk)))) (hreg.mono hδ)
    have hdata : (ϱ.density.term i').label.stageData (op (n + 1)).toOperationParams X.1 Φ.c.hr V' (op (n + 1)).depth (n + 1) = (ϱ.density.term i').toBlock ((ϱ.form i').replace X z ψ) := by
      refine (hV'.apply_eq (F := fun W ↦ (ϱ.density.term i').label.stageData (op (n + 1)).toOperationParams X.1 Φ.c.hr W (op (n + 1)).depth (n + 1)) fun m hm _ ↦ isStageInvariant_stageData_apply_of_lt Φ.c.hr hm _ id).trans ?_
      exact (congrFun ((hav.hasAveragedData _).stageData_eq _ _ _) (n + 1)).trans (hav.data_self _)
    have hfin := G₁ S ĝ hadm rfl (hγ.trans hγ₀₁.2) hL rfl Φ.c hΦK heMc hM₂ h𝔱 Φ.s.g heM₁ (n + 1) (ϱ.density.term i').label (op (n + 1)) X.1 hXo hnum hκs ((hop.β_eq (n + 1)).symm ▸ hκβ) (op (n + 1)).β_le (hop.aStar_eq _) hdep
      (fun j hj ↦ ?_) R V' ((hV'.isRegularData_stageLocalData_zero_iff hXo hL _ _).2 hreg') (hdata ▸ htest) U hU Gj (hs₀c ▸ hF)
    · rw [← hx] at hfin
      exact hfin
    · rw [hop.δ'_eq (n + 1) hk, StepNumbers.δ', AdmissibleConstants.opThreshold, couplingThreshold, hĝ, logInv_eq_log_zpow]
      rfl

end CoreLean.WilsonLoop

end
