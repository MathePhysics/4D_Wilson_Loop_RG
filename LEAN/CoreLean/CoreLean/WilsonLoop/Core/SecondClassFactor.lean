module

public import CoreLean.WilsonLoop.Core.OperationFactor
public import CoreLean.WilsonLoop.Core.SecondClassCosts
public import CoreLean.WilsonLoop.Core.SecondClassGain
public import CoreLean.WilsonLoop.Core.UntreatedFactor

/-!
# The factor of a component of the second class

The relative factor of a component `X` of the second class of an operation is at most `exp(-T (log ĝ_n⁻²)^{p_⋆})` times the least mass of its density without the action, for every `T` and small couplings (Core, `BALABAN_CORE.tex`, the proof
of `lem:second-class-factor`, steps (1)–(3) and the first bound of (5)).

* `CoreTerm.leastMass_const_mul_le`, `CoreTerm.componentMass_le_of_le_componentFactorExponent`: a lower bound of `a_X` is a factor of the mass.
* `MinimiserConstants.exists_secondClass_factor_le`: the bound of the factor.
-/

@[expose] public section

open Filter Topology Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid CoreTerm DensityTerm.ComponentForm.ROperationData

namespace CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} (f : t.ComponentForm)

/-- A factor of a density is one of its least constant. -/
theorem leastMass_const_mul_le (P : ROperationParams) (X : t.label.largeComponents) {r : ℝ≥0∞} (hr : r ≠ 0) (d : t.Field → f.Φ X → ℝ≥0∞) : leastMass f P X (fun x ψ ↦ r * d x ψ) ≤ r * leastMass f P X d := by
  by_cases hp : leastMass f P X d = ∞
  · rw [hp, ENNReal.mul_top hr]
    exact le_top
  obtain ⟨F, hF, h1, h2⟩ := exists_majorant_leastMass f P X d (Or.inl hp)
  refine sInf_le ⟨fun x ψ ↦ r * F x ψ, hF.const_mul _, fun x ψ ↦ mul_le_mul_right (h1 x ψ) _, fun x q hq ↦ ?_⟩
  have hm : Measurable fun ψ ↦ q (freeField f P X x ψ) * F x ψ := (hq.comp (measurable_freeField f P X x)).mul (hF.comp measurable_prodMk_left)
  simp_rw [mul_left_comm _ r]
  rw [lintegral_const_mul _ hm, mul_assoc]
  exact mul_le_mul_right (h2 x q hq) _

/-- **A lower bound of the number `a_X` is a factor of the mass** of the component, if it holds where the density of the component does not vanish. -/
theorem componentMass_le_of_le_componentFactorExponent {c : DensityConstants C G} {Sp : DensitySpaces N C} (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) {b : ℝ}
    (h : ∀ x ψ, t.bareDensity c Sp f X x ψ ≠ 0 → ENNReal.ofReal b ≤ t.label.componentFactorExponent X c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data (f.replace X x ψ))) :
    t.componentMass c Sp f P heM₁ a g X ≤ ENNReal.ofReal (Real.exp (-b)) * leastMass f P X (t.bareDensity c Sp f X) := by
  rw [componentMass_eq_leastMass]
  refine (leastMass_mono f P X fun x ψ ↦ ?_).trans (leastMass_const_mul_le f P X (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' _)
  rw [massDensity_eq]
  by_cases h0 : t.bareDensity c Sp f X x ψ = 0
  · rw [h0, mul_zero, mul_zero]
  refine mul_le_mul' ?_ le_rfl
  rw [← EReal.exp_coe, EReal.coe_neg]
  refine EReal.exp_monotone (EReal.neg_le_neg_iff.2 (le_trans ?_ (EReal.coe_ennreal_le_coe_ennreal_iff.2 (h x ψ h0))))
  rw [EReal.coe_ennreal_ofReal]
  exact EReal.coe_le_coe_iff.2 (le_max_left _ _)

end CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The factor of a component of the second class against the mass of its density** (Core, the proof of `lem:second-class-factor`, steps (1)–(3) and (5)), with the exponent `p_⋆ = 2p₁ - 14r > 4r + 1`: the gain of the failed test exceeds the counts of
the new label and every multiple of `(log ĝ_n⁻²)^{p_⋆ + 1}`, for small couplings, since it is of the order `(log ĝ_n⁻²)^{2p₀}` and `p_⋆ + 1 < 2p₀`. -/
theorem MinimiserConstants.exists_secondClass_factor_le (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {cl Cα δl : ℝ}
    (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) (Kc : StepConsts G) {aStar : ℝ} (haS : 0 ≤ aStar) (hac : 2 * aStar ≤ cl) (haa : 2 * aStar ≤ K.a₁v) (a : AdmissibleConstants) (M : ℕ) (hp₀ : 0 < a.p₀) (hq₁ : 0 ≤ a.q₁)
    (hp : 18 * a.r + 1 < 2 * a.p₁) {E₁ β' B₀ κ κ₀ E₀c cθ ch M₀ T : ℝ} (hE₁ : 0 ≤ E₁) (hB₀ : 0 ≤ B₀) (hβ' : 0 < β') (hκ₀ : 8 < κ₀) (hE₀c : 0 ≤ E₀c) (hM₀ : 0 < M₀) (hT : 0 < T) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G),
      (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ S.mT + S.k) (n : ℕ) (_ : n < S.k) (s₀ : LumpedNumbers) (D₀ : DensityCouplings N S.toCubeSystem) {t u : FormedTerm S.toCubeSystem G (n + 1)} {R : Finset (S.pi (n + 1) t.1.label.ord_le).Idx → SignedPerm (Fin 4)} {ρ : t.1.label.RChoice},
        t.1.HasAveragedData Φ.c.hr → (∀ q ∈ t.1.label.relics, q.1 < n + 1) → ρ.TreatsSmallOld (op (n + 1)).toOperationParams → Φ.IsOperationTermOf hL Kc op s₀ D₀ t R ρ u → u.1.label.AreCutoffs u.1.action.cutoff →
        ∀ X : u.1.label.largeComponents, X.1 ∈ ρ.treated → X.1 ∉ ρ.first →
          Φ.factor op Kc heM₁ E₁ β' u X ≤ ENNReal.ofReal (Real.exp (-(T * Real.log (ĝ (n + 1) ^ (-2 : ℤ)) ^ (2 * a.p₁ - 14 * a.r + 1)))) * leastMass u.2 (op (n + 1)) X (u.1.bareDensity Φ.c Φ.Sp u.2 X) := by
  have hr2 := a.two_le_r
  have hp₁ : 0 ≤ a.p₁ := by linarith only [hr2, hp]
  have hL1 : 1 < L := by omega
  obtain ⟨CE, hCE⟩ : ∃ x, x = max 0 (cellConst L β' a.cg E₀c κ₀) := ⟨_, rfl⟩
  obtain ⟨Cn, hCn, G₁⟩ := a.exists_treatedCost_le hr hG hL1 M hp₀ Kc.𝔫.F.γr hB₀ hE₁ (hCE ▸ le_max_left _ _ : 0 ≤ CE)
  obtain ⟨Cη, hCη⟩ : ∃ x, x = 5 * |B₈| * (M : ℝ) ^ 6 + 5 * M₀ := ⟨_, rfl⟩
  obtain ⟨γ₂, hγ₂, G₂⟩ := hlp |> fun h ↦ MinimiserConstants.exists_le_componentFactorExponent hL28 hK h haS hac haa a M hp₀.le hp₁ hq₁ (Cη := Cη) (T := T + Cn) (p := 2 * a.p₁ - 14 * a.r + 1) (hCη ▸ by positivity) (by positivity)
    (by linarith only [hr2, hp]) (by linarith only [hr2, a.p₁_lt_p₀])
  obtain ⟨γ₃, hγ₃, G₃⟩ := a.exists_box_smallness (L := L) (M := M) hb.pos
  have G₅ := a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1)
  have G₆ := a.eventually_forall_ref (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos))
  obtain ⟨γ₀, hγ₀, hγ₀₂, G₁, G₅, G₆⟩ := (eventually_mem_nhdsWithin.and ((Filter.eventually_mem_set.2 (Ioc_mem_nhdsGT (lt_min hγ₂ hγ₃))).and (G₁.and (G₅.and G₆)))).exists
  refine ⟨γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hL hSL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β hop heM₁ n hk s₀ D₀ t u R ρ hav hrel hρ hu hcut X hX hX1
  subst hSL hSM
  have G₅ := G₅ hadm hγ
  have G₆ := G₆ hadm hγ
  have hs := hΦ.s_eq
  have hg : Φ.s.g = S.coupling := congrArg StepNumbers.g hs
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hs
  have hbox := G₃ hadm rfl rfl (hγ.trans (hγ₀₂.2.trans (min_le_right _ _))) (n + 1) hk
  have hnum : (Φ.c.stageNumbers Φ.s.g).HasSystemNumbers (n + 1) :=
    ⟨hΦ.κs_eq, fun j _ ↦ congrFun hg j, fun j hj ↦ hΦ.ε_eq j (hj.trans hk), fun j hj ↦ hΦ.ϑ_eq j (hj.trans hk)⟩
  have hgp : ∀ j ≤ S.k, 0 < Φ.s.g j := fun j hj ↦ hg ▸ hadm.coupling_pos hj
  have hso := hρ X.1 hX
  have hdep : (op (n + 1)).depth = S.depth a ĝ (n + 1) := hop.depth (n + 1) hk _ _ (hs ▸ ParameterSystem.isDepth_stepNumbers hso.isActive.isDepthStart (one_pos.trans_le (G₅ (n + 1) hk)))
  have hδ' : (op (n + 1)).δ' (n + 1) = a.opThreshold ĝ (n + 1) := by
    rw [hop.δ'_eq (n + 1) hk, StepNumbers.δ', AdmissibleConstants.opThreshold, couplingThreshold, hĝ, logInv_eq_log_zpow]
    rfl
  have hcell : 1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 (n + 1), (ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l) ≤ CE := by
    have h := hΦ.cell_le (hadm.stepNumbers.of_ref_le one_pos fun l hl ↦ (G₆ l hl).2.le) le_rfl hκ₀ hE₀c hβ' hL1 (Nat.succ_le_of_lt hk)
    rw [hĝ] at h
    exact h.2.trans (hCE ▸ le_max_right _ _)
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (ĝ (n + 1) ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := hx ▸ G₅ (n + 1) hk
  have hKc : ∀ (z : Σ r, MinimiserConstants G r S.L) (hr' : G.IsLogRadius z.1), z = ⟨r, K⟩ → z.2.R₂ * z.2.M₁ ≤ S.L ^ eMc ∧ z.2.IsBoxGeneralConstants hr' Φ.c.hG eMc c₉ B₈ c₁₀ C₁₄ := by
    rintro _ hr' rfl
    exact ⟨hMc, hb⟩
  obtain ⟨hMc', hb'⟩ := hKc _ Φ.c.hr hΦK
  rw [← heMc] at hMc' hb'
  have hnest := u.1.formation.isNested
  -- the lower bound of the coupling function
  have hw : ∀ z, 1 / (2 * Φ.s.g (n + 1) ^ 2) ≤ invCouplingSq Φ.s.g u.1.action.cutoff (n + 1) z := fun z ↦ by
    refine hnest.le_invCouplingSq hcut z le_rfl fun j hj ↦ ?_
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
  obtain ⟨D, w, F, hF, 𝒜, Q, hQ, hwt, -, -, rfl⟩ := hu
  -- the counts of the new label
  have hcost := G₁ hadm hγ rfl rfl Φ.c n hk (by rw [← hdep]; have := hso.oldOrder_lt; simp only [OperationParams.oldOrder] at this; omega) (hΦ.ε_eq n hk.le) hΦB D hL R w F hF 𝒜 Q hQ op β' rfl hρ hrel hcell X.1 hX hX1
  rw [← hx, ← hg] at hcost
  -- the gain
  have hmass := componentMass_le_of_le_componentFactorExponent (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) (Sp := Φ.Sp) (op (n + 1)) heM₁ (2 * (op (n + 1)).aStar) Φ.s.g X (b := (T + Cn) * x ^ (2 * a.p₁ - 14 * a.r + 1)) fun z ψ hne ↦ ?_
  · refine (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hĝ ▸ hcost))) hmass).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hx]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl
    have h1 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hp] : 4 * a.r + 1 ≤ 2 * a.p₁ - 14 * a.r + 1)) hCn
    linarith only [h1]
  -- the field at which the density is read
  obtain ⟨y, hy⟩ : ∃ y, y = (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace X z ψ := ⟨_, rfl⟩
  have hψ : y.2 X = ψ := hy ▸ (congrArg (fun q ↦ q.2 X) ((D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).split_replace X z ψ)).trans (Function.update_self ..)
  have hne' : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).bareDensity Φ.c Φ.Sp (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ) X y (y.2 X) ≠ 0 := by
    have hrep : (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace X y (y.2 X) = y := (D.rNewForm hL R Φ.c w F hF 𝒜 Q hQ).replace_self X y
    refine fun h0 ↦ hne (Eq.trans ?_ h0)
    unfold CoreTerm.bareDensity
    rw [hrep, hψ, hy]
  obtain ⟨htest, hplaq⟩ := plaqSmallOn_of_bareDensity_ne_zero hρ (Nat.succ_ne_zero n) hav hwt hMc' hM₂ hb' (hnum.κs_eq ▸ S.κs_pos) (hnum.κs_eq.trans_le hκs) hbox.seven_le_R (S.ε_pos _ hk) (hnum.ε_eq _ le_rfl) hbox.pow_sixteen_mul_ε_le
    hbox.pow_five_mul_R_mul_ε_le X hX hX1 y hne'
  have hdata : (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).data y (n + 1) = D.rBlock y := by
    refine (congrFun (D.data_rNewTerm hL R Φ.c w F hF 𝒜 Q hQ y) (n + 1)).trans <| Label.RChoice.newData_self_eq fun b hb ↦ ?_
    exact (congrFun₂ (hav.data_self _) b.1 b.2).trans (D.toBlock_basePoint_eq_of_notMem_region y hρ hb)
  rw [← hy, hop.aStar_eq, hx]
  refine G₂ S ĝ hadm rfl (hγ.trans (hγ₀₂.2.trans (min_le_left _ _))) hL rfl Φ.c hΦK heMc hM₂ h𝔱 Φ.s.g heM₁ (n + 1) (D.rNewTerm hL R Φ.c w F hF 𝒜 Q hQ).label (op (n + 1)) X.1 hnum hso.oldOrder_lt hdep hδ' hbox.seven_le_R
    (treated_subset_Ω hX le_rfl) hso.isUnion_r _ _ (fun z _ ↦ hw z) ?_ ?_
  · rw [hdata]
    refine hplaq.mono (mul_le_mul_of_nonneg_right ?_ (S.ε_pos _ hk).le)
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self B₈) (by positivity : 0 ≤ 5 * (S.M : ℝ) ^ 6)
    have h2 := mul_le_mul_of_nonneg_right (hnum.κs_eq.trans_le hκs) (by positivity : 0 ≤ 4 * M₀)
    rw [hop.M₀_eq, hCη]
    linarith only [h1, h2]
  · rw [hdata]
    exact htest

end CoreLean.WilsonLoop

end
