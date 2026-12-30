module

public import CoreLean.WilsonLoop.Core.BodyLayerSum
public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxDensityThreshold
public import CoreLean.WilsonLoop.Core.ConstructionSequence
public import CoreLean.WilsonLoop.Core.LumpedRelic
public import CoreLean.WilsonLoop.Core.LumpedTermParts
public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Core.UntreatedRegular
public import CoreLean.WilsonLoop.Core.WilsonComplexSmall
public import CoreLean.WilsonLoop.Core.WilsonPartRealSmall
public import CoreLean.WilsonLoop.Core.WilsonTailComplexBound
public import CoreLean.WilsonLoop.Core.WilsonTailReal

/-!
# The lumped term at a real pair for small couplings

Core (`BALABAN_CORE.tex`), `prop:lumped-real` and `lem:component-cost`: at the configurations of `StepFrame.IsLumpedAt` the parts of the lumped term which are not among the numbers of `X` before the operation are, for small couplings, at most
`C (N + 1) ℓ^{4r+1}`, `N` the depth of the operation and `ℓ = log ĝ_n⁻²`.

* `HasSupportMovedMinimiser.exists_exp_re_lumpedValue_le`: `e^{Re 𝖥_X} ≤ exp(𝖪_n(X) + 𝖡_n(X) + 𝖤_n(X) + C (N + 1) ℓ^{4r+1}) e^{-𝔞} ∏ e^Ĉ`.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The lumped term at a real pair for small couplings** (Core, `prop:lumped-real`, `lem:component-cost`). Let the configurations of the body of `X` satisfy `StepFrame.IsLumpedAt`, let the regular terms and the `𝐑`-terms of the old label in the body be at most the sum of the costs of the
layers with the factor `E₁`, and those of the new label at most the cost of the last layer (`exists_norm_termsIn_le`). Then `e^{Re 𝖥_X} ≤ exp(𝖪_n(X) + 𝖡_n(X) + 𝖤_n(X) + C (N + 1) ℓ^{4r+1}) e^{-𝔞} ∏ e^Ĉ`, with the action `𝔞` of the old region of `X` and the
product over the relic regions in `X`. -/
theorem HasSupportMovedMinimiser.exists_exp_re_lumpedValue_le [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cw : ℝ) (eMc₀ : ℕ), 1 ≤ Cw ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ Cd : ℝ⦄ ⦃Mmin : ℕ⦄ ⦃ρmin : ℕ → ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.IsBoxDenominatorConstants hr hG eMc c₉ Cd Mmin ρmin → K.TwoMinimisersComparison hr hG eMc Kd Q → Cw ≤ Q.Cs →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ →
    ∀ (a : AdmissibleConstants) (M : ℕ) (ν : LumpedNumbers) (M₀ : ℝ), Mmin ≤ M → 0 < M₀ → 0 < a.p₀ → a.p₁ ≤ a.q₀ → a.q₀ ≤ a.q₁ → ν.c₉ = c₉ → ν.B₈ = B₈ → ν.Kd = Kd → ν.smallness = c₉ * (M : ℝ)⁻¹ ^ 10 → 0 < ν.εf → 0 ≤ ν.A → 0 < ν.δ₂ → 0 < ν.δ₅ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch b : ℝ, 0 ≤ E₁ → 0 < β' → 0 ≤ B₀ → kappaC + 1 ≤ κ → 8 < κ₀ → 0 ≤ E₀c → 0 ≤ b →
    ∃ CR : ℝ, 0 ≤ CR ∧ ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ → (∀ j, 1 ≤ j → j ≤ S.k → |(S.coupling (j - 1) ^ 2)⁻¹ - (S.coupling j ^ 2)⁻¹| ≤ b) →
      ∀ (hL : 28 ≤ S.L) (hSL : S.L = L) (Φ : StepFrame S.toCubeSystem G), (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, hSL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ S.eM₂ → Φ.c.historyTests.UsesMeanTransports → S.κs ≤ 1 / 4 →
      Φ.IsFor (S.stepNumbers ĝ) κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → ∀ (op : ℕ → ROperationParams) (β : ℝ), Φ.IsOperationNumbers op a.thresholdData β M₀ aStar →
      ∀ {n : ℕ} {t : CoreTerm S.toCubeSystem G n} {D : DensityCouplings N S.toCubeSystem} (_ : t.IsDensityTerm Φ.c D Φ.Sp) (_ : t.HasCountableBoundaryTerms) (_ : t.label.Separated) {P' : Type*} {T' : TermAction N S.toCubeSystem P'} {ℓ' : Label S.toCubeSystem n} {γr : ℝ}
        {𝒳 : Finset (Finset (S.pi n t.label.ord_le).Idx)} (h𝒳 : t.label.AreSmallOld (op n).toOperationParams 𝒳) {R : Finset (S.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {X : Finset (S.pi n t.label.ord_le).Idx} (hX : X ∈ 𝒳) (hXl : X ∈ t.label.largeComponents)
        {𝒵 : t.label.BodyCentre (op n).toOperationParams G (Φ.c.stageNumbers Φ.s.g).cubeTest.hG} {f : t.ComponentForm} {x : t.Field} (_ : x ∈ t.history) {U c₁ : GField G S.size} {φ : Finset (S.pi n t.label.ord_le).Idx → ComponentFields S.toCubeSystem n (op n).toOperationParams G}
        {H₁ H₂ H₃ : Form1 N S.size} {W : Data G S.toScales} {V : GField G (S.cellNum n)}, Φ.IsLumpedAt ν op hL t R h𝒳 hX T' ℓ' x U 𝒵 c₁ φ H₁ H₂ H₃ W V →
        ‖t.action.regularPartIn D t.label (S.spacing 0) Φ.c.hG (t.label.bodyDomain X 0) c₁.toConfig + t.action.rPartIn t.label (S.spacing 0) Φ.c.hG (t.label.bodyDomain X 0) c₁.toConfig‖ ≤
          ∑ i : Fin n, E₁ * (1 / (1 - (S.L : ℝ) ^ (-β')) + ∑ l ∈ Icc 1 ((i : ℕ) + 1), (Φ.s.ĝ l ^ 2)⁻¹ * (Φ.c.Ec l + Φ.c.ϱ l)) * (t.layerCount (i + 1) (t.label.succ_le_k i) (t.label.bodyDomain X 0) : ℝ) →
        ‖T'.regularPartIn D ℓ' (S.spacing 0) Φ.c.hG (t.label.bodyDomain X 0) U.toConfig + T'.rPartIn ℓ' (S.spacing 0) Φ.c.hG (t.label.bodyDomain X 0) U.toConfig‖ ≤ E₁ * cellConst S.L β' a.cg E₀c κ₀ * (500 * (S.M * S.R n)) ^ 4 →
        ENNReal.ofReal (Real.exp (t.lumpedValue D Φ.c T' ℓ' Φ.s.g op γr h𝒳 hL R ν.smallness hX 𝒵 U c₁ φ H₁ H₂ H₃ (t.fluct x) (t.pending x) W.toComplex V).re) ≤
          ENNReal.ofReal (Real.exp (t.numbersCost Φ.c Φ.s.g op γr ((S.pi n t.label.ord_le).unionSites X) + t.boundaryCost Φ.c ((S.pi n t.label.ord_le).unionSites X) + t.cellCost Φ.c ((S.pi n t.label.ord_le).unionSites X) E₁ β' Φ.s.ĝ +
              CR * ((op n).depth + 1) * Real.log (ĝ n ^ (-2 : ℤ)) ^ (4 * a.r + 1))) *
            ENNReal.ofReal (Real.exp (-(weightedAction ((t.label.oldNbhd X ((op n).oldOrder n) 0 : Set (Site S.size)).indicator (invCouplingSq Φ.s.g t.action.cutoff n))
              ((t.label.boxHalfMinimiser (op n) X (Φ.c.stageNumbers Φ.s.g) (φ X).old).extend (φ X).old.background).toConfig).re)) * ∏ r ∈ t.relicsIn X, t.relicSup Φ.Sp f ⟨X, hXl⟩ r ((f.split x).2 ⟨X, hXl⟩) := by
  have hL1 : 1 < L := by omega
  obtain ⟨Cs, C₁, Cw, cs, eMc₀, hCs, hC₁, hCw, hcs, H⟩ := hS.exists_re_wilsonPart_le hL28 hK hQ'
  refine ⟨Cw, eMc₀, hCw, fun eMc c₉ B₈ c₁₀ C₁₄ Cd Mmin ρmin Q heMc₀ hMc hc hb hd hQ hCwQ hsum hlog ↦ ?_⟩
  obtain ⟨aH, δ, C₀, C₂, c, A, haH, hδ, hC₀, hC₂, hcpos, hA, H⟩ := H heMc₀ hMc hc hb hQ hsum hlog
  obtain ⟨aT, haT, hT⟩ := MinimiserConstants.exists_isWilsonTailNumbers hr K Q Kd eMc hCwQ hcs
  refine ⟨min aH aT, lt_min haH haT, fun aStar haS haa a M ν M₀ hM hM₀ hp₀ hp₁ hq hν₉ hν₈ hνK hνs hεf hνA hνδ₂ hνδ₅ E₁ β' B₀ κ κ₀ E₀c cθ ch b hE₁ hβ' hB₀ hκ hκ₀ hE₀c hb0 ↦ ?_⟩
  subst hν₉ hν₈ hνK
  obtain ⟨c₁₀', cX, hc₁₀', -, hcX, H⟩ := H aStar haS (haa.trans (min_le_left _ _))
  have hB₃ := K.B₃_nonneg
  have hr2 := a.two_le_r
  obtain ⟨T, hTd⟩ : ∃ T, T = 2 * (L : ℝ) ^ 2 * K.B₃ * aStar := ⟨_, rfl⟩
  -- the constants of the errors
  obtain ⟨Cη, hCη, G₁⟩ := a.exists_wilsonPartErrors_le hL1 M hp₁ hq hp₀.le hC₁ (zero_le_one.trans hCs) hC₀ hC₂ hcpos hA hB₃ Q'.δ₂_pos Q.δ₂_pos hεf.le (by positivity : 0 ≤ Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * aStar))) hb0 haS.le T
  obtain ⟨Co, hCo, G₂⟩ := a.exists_bodyOuterErrors_le L M hνA hνδ₂ hνδ₅ hb0 haS.le T
  obtain ⟨Cz, hCz, G₃⟩ := exists_eventually_abs_log_gaugeNormalisation_le (G := G) hG
  obtain ⟨γd, hγd, G₄⟩ := hd.property M hM M₀ hM₀ a (Or.inl hp₀)
  obtain ⟨γs, hγs, G₅⟩ := a.exists_labelDataSize_sqrt_le hL1 M hδ hcX aStar
  have G₆ := a.eventually_wilsonTail_couplings hL1 b
  have G₇ := a.eventually_log_ref_le_two_mul hL1
  have G₈ := a.eventually_forall_log_ref (eventually_ge_atTop 1)
  have G₉ := a.eventually_forall_ref (AdmissibleConstants.eventually_rpow_mul_sqrt_le a.q₀ (A := ν.εf * a.Cα₀) (mul_nonneg hεf.le a.Cα₀_pos.le) one_pos)
  have G₁₀ := a.eventually_forall_ref (((tendsto_couplingThreshold a.Cα₀ a.q₀).const_mul ((M : ℝ) ^ 16 * ν.εf)).eventually (ge_mem_nhds (by rw [mul_zero]; positivity : (M : ℝ) ^ 16 * ν.εf * 0 < 5 * c₁₀')))
  have G₁₁ := a.eventually_forall_ref (eventually_mul_R_mul_couplingThreshold_le L a.r a.q₀ (a := (M : ℝ) ^ 5 * ν.εf) (c := a.Cα₀) (b := 5 * c₁₀') (by positivity) a.Cα₀_pos.le (by positivity))
  have G₀ : ∀ᶠ γ in 𝓝[>] (0 : ℝ), γ ≤ γd ∧ γ ≤ γs := nhdsWithin_le_nhds ((eventually_le_nhds hγd).and (eventually_le_nhds hγs))
  obtain ⟨γ₀, hγ₀, ⟨hγd', hγs'⟩, G₁, G₂, G₃, G₆, G₇, G₈, G₉, G₁₀, G₁₁⟩ := (eventually_mem_nhdsWithin.and (G₀.and
    (G₁.and (G₂.and ((G₃ a).and (G₆.and (G₇.and (G₈.and (G₉.and (G₁₀.and G₁₁)))))))))).exists
  -- the constant
  obtain ⟨CE, hCE⟩ : ∃ y, y = |E₁ * cellConst L β' a.cg E₀c κ₀| * (500 * (M * L)) ^ 4 := ⟨_, rfl⟩
  obtain ⟨CG, hCG⟩ : ∃ y, y = (100 * (L * M * (L * 2 ^ a.r))) ^ 4 * (Cz * 2) := ⟨_, rfl⟩
  have hCE0 : 0 ≤ CE := hCE ▸ by positivity
  have hCG0 : 0 ≤ CG := hCG ▸ by positivity
  refine ⟨2 * CE + Cη + Co + CG + |Cd| * M ^ 5, by positivity, γ₀, hγ₀, ?_⟩
  intro S ĝ hadm hSM hγ hdec hL hSL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β hop n t D ht hcount hsep P' T' ℓ' γr 𝒳 h𝒳 R X hX hXl 𝒵 f x hx U c₁ φ H₁ H₂ H₃ W V hl hold hnew
  subst hSL hSM heMc
  have hso := h𝒳 X hX
  have hn := t.label.ord_le
  have hs := hΦ.s_eq
  have hg : Φ.s.g = S.coupling := congrArg StepNumbers.g hs
  have hĝ : Φ.s.ĝ = ĝ := congrArg StepNumbers.ĝ hs
  have hα : Φ.s.α₀ n = S.α₀ n := congrFun (congrArg StepNumbers.α₀ hs) n
  have hBK : Φ.c.minimiser.B₃ = K.B₃ := congrArg (fun s : Σ r, MinimiserConstants G r S.L ↦ s.2.B₃) hΦK
  have hset := (Φ.c.minimiserSetting_of_sigma_eq hK hΦK hM₂ Φ.s.g).2
  have hx1 := G₈ hadm hγ n hn
  have ha := hop.aStar_eq n
  have hdep : (op n).depth = S.depth a ĝ n := hop.depth n hn _ _ (hs ▸ ParameterSystem.isDepth_stepNumbers hso.isActive.isDepthStart (one_pos.trans_le hx1))
  have hδ' : ∀ i, (op n).δ' i = a.opThreshold ĝ i := fun i ↦ by
    rw [hop.δ'_eq n hn, AdmissibleConstants.opThreshold, couplingThreshold, ← logInv_eq_log_zpow, ← hĝ]
    rfl
  have hnpos : 1 ≤ n := by have := hso.oldOrder_lt; omega
  have hsm : (S.stepNumbers ĝ).IsAdmissible (a.withGamma (Real.exp (-(9 * b))) (Real.exp_pos _)).thresholdData S.toCubeSystem := (hadm.withGamma (Real.exp_pos _) (G₆ hadm hγ rfl n hn).2).stepNumbers
  have hcut : t.label.AreCutoffs t.action.cutoff := ht.cutoff
  have hβn : ∀ i, (op n).oldOrder n ≤ i → i ≤ n → |(Φ.s.g (i - 1) ^ 2)⁻¹ - (Φ.s.g i ^ 2)⁻¹| ≤ b := fun i hi hin ↦ by
    rw [hg]
    exact hdec i (hso.isActive.1.trans hi) (hin.trans hn)
  -- the powers of the logarithm
  have G₁ := G₁ hadm hγ rfl rfl (op n) ha n hn hso.oldOrder_lt hdep (hδ' n) hb0 le_rfl (𝒩 := t.label.wilsonCount (op n).toOperationParams X (t.label.labelSeqOn (Φ.c.stageNumbers Φ.s.g).toBoundaryParams (t.label.bodyDomain X 0)).toDomSeq.sc)
    (sum_nonneg fun _ _ ↦ by have := S.spacing_pos; positivity) (hso.wilsonCount_bodyDomain_le hL _)
  have G₂ := G₂ hadm hγ rfl rfl n hn hb0 le_rfl
  have G₇ := G₇ hadm hγ rfl n hn
  have hR := hadm.R_le_mul_log_rpow hn (Real.one_le_rpow hx1 (by linarith only [hr2]))
  have G₅ := G₅ hadm rfl rfl (hγ.trans hγs') (op n) ha n hn hso.oldOrder_lt hdep fun i _ ↦ hδ' i
  have G₉ := G₉ hadm hγ n hn
  have G₁₀ := G₁₀ hadm hγ n hn
  have G₁₁ := G₁₁ hadm hγ n hn _ hR
  have G₆ := (G₆ hadm hγ rfl n hn).1
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hy] at G₁ G₂ G₇ G₉ hR hx1 ⊢
  have hy0 : 0 < y := one_pos.trans_le hx1
  have hy4 : (y ^ a.r) ^ 4 * y = y ^ (4 * a.r + 1) := by
    rw [Real.rpow_add hy0, Real.rpow_one, show 4 * a.r = a.r * (4 : ℕ) by push_cast; ring, Real.rpow_mul_natCast hy0.le]
  have hy4' : (y ^ a.r) ^ 4 ≤ y ^ (4 * a.r + 1) := hy4 ▸ le_mul_of_one_le_right (by positivity) hx1
  have hye : 0 ≤ y ^ (4 * a.r + 1) := Real.rpow_nonneg hy0.le _
  -- the cells
  have hcell := (hΦ.cell_le hsm (Real.exp_le_one_iff.2 (by linarith only [hb0])) hκ₀ hE₀c hβ' (by omega) hn).2
  have hcellR : E₁ * cellConst S.L β' a.cg E₀c κ₀ * (500 * (S.M * S.R n) : ℝ) ^ 4 ≤ CE * y ^ (4 * a.r + 1) := by
    rw [hCE]
    calc _ ≤ |E₁ * cellConst S.L β' a.cg E₀c κ₀| * (500 * (S.M * (S.L * y ^ a.r))) ^ 4 := by gcongr; exact le_abs_self _
      _ = |E₁ * cellConst S.L β' a.cg E₀c κ₀| * (500 * (S.M * S.L)) ^ 4 * (y ^ a.r) ^ 4 := by ring
      _ ≤ _ := by gcongr
  have h₁ := hold.trans ((t.sum_cost_bodyDomain_le Φ.c hso (by omega) hβ' hE₁ (fun l hl ↦ by
    rw [hΦ.Ec_eq l (hl.trans hn), hΦ.ϱ_eq l (hl.trans hn)]
    exact add_nonneg (mul_nonneg hE₀c (Real.rpow_nonneg (hadm.ref_pos (hl.trans hn)).le _)) (Real.rpow_nonneg (hadm.ref_pos (hl.trans hn)).le _)) hcell).trans (add_le_add_right hcellR _))
  have h₂ := hnew.trans hcellR
  -- the Wilson part
  have hεS : ν.εf * Φ.s.α₀ n = ν.εf * S.α₀ n := by rw [hα]
  have hthr : S.α₀ n = couplingThreshold a.Cα₀ a.q₀ (ĝ n) := hadm.α₀_eq n hn
  have hnum : K.IsWilsonTailNumbers Q ν.Kd S.toCubeSystem Φ.c.eMc (Φ.c.stageNumbers Φ.s.g).cubeTest.M₁ Cw cs (op n).aStar 0 := by
    rw [ha]
    exact (hT rfl hL ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc) hset.toUsesMinimiserConstants.cubeTest_M₁_pos hM₂ haS.le (haa.trans (min_le_right _ _))).mono_aStar haS.le le_rfl haS.le
  have h₃ := H S.toCubeSystem hL (Φ.c.stageNumbers Φ.s.g) hset h𝔱 n t.label (op n) 𝒳 h𝒳 X hX ha hnum (ν.εf * Φ.s.α₀ n) (by rw [hα]; exact mul_pos hεf (S.α₀_pos n hn))
    (by rw [hα, hthr]; linarith only [G₁₀]) (by rw [hα, hthr]; linarith only [G₁₁])
    ((Label.labelDataSize_mono_eps (by
      rw [hα, hthr, couplingThreshold, ← hy]
      calc _ = ν.εf * a.Cα₀ * y ^ a.q₀ * √(ĝ n) * √(ĝ n) := by rw [mul_assoc _ √(ĝ n), Real.mul_self_sqrt (hadm.ref_pos hn).le]; ring
        _ ≤ 1 * √(ĝ n) := mul_le_mul_of_nonneg_right G₉ (Real.sqrt_nonneg _)
        _ = _ := one_mul _)).trans G₅)
    hsep hcut (hs ▸ hsm) rfl hβn (by rw [hdep, hĝ]; exact G₆) le_rfl (R := R) (𝒵 := 𝒵) (f := φ) (F := U) (H₁ := H₁) (H₂ := H₂) (H₃ := H₃) (V' := V) (W := W) (a' := 2 * (op n).aStar) (t := T)
  rw [← hνs] at h₃
  have htT : 2 * (S.L : ℝ) ^ 2 * Φ.c.minimiser.B₃ * (op n).aStar = T := by rw [hBK, ha, hTd]
  have hΦK' : (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = ⟨r, K⟩ := hΦK
  have htail : h𝒳.HasWilsonTailAt hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness X 𝒵 U φ H₁ H₂ H₃ 0 T := by rw [← htT]; exact hl.tail
  have hdata : ∀ s : Σ r, MinimiserConstants G r S.L, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.L) = s →
      W.toComplex = hso.lastStageDataAt hL (Φ.c.stageNumbers Φ.s.g) s.2 ν.Kd ν.c₉ ν.B₈ (ν.εf * Φ.s.α₀ n) (R X) V V.toConfig (φ X).box (φ X).old.toComplex := by
    rintro _ rfl
    exact hl.data_eq
  have h₃ := h₃ hl.isRealFields (hdata ⟨r, K⟩ hΦK') hl.isRealLabelAt htail
  have hgn : (Φ.c.stageNumbers Φ.s.g).g n = S.coupling n := congrFun hg n
  dsimp only at h₃ G₁
  rw [hgn, hα, ha] at h₃
  rw [ha] at G₁
  have h₃ : (h𝒳.wilsonPart hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness X t.action.cutoff 𝒵 U.toConfig φ H₁ H₂ H₃).re ≤
      -(weightedAction ((t.label.oldNbhd X ((op n).oldOrder n) 0 : Set (Site S.size)).indicator (invCouplingSq (Φ.c.stageNumbers Φ.s.g).g t.action.cutoff n))
        ((t.label.boxHalfMinimiser (op n) X (Φ.c.stageNumbers Φ.s.g) (φ X).old).extend (φ X).old.background).toConfig).re + Cη * y ^ (4 * a.r + 1) :=
    h₃.trans (by linear_combination G₁)
  -- the action outside the inner part
  have h₄ := h𝒳.norm_bodyOuterAction_le hL (Φ.c.stageNumbers Φ.s.g) R ν.smallness hX 𝒵 U.toConfig φ H₁ H₂ H₃ hνA (ha ▸ haS.le) hl.outer hsep hcut (hβn n (Nat.sub_le _ _) le_rfl)
  rw [hgn, ha, ← ha, htT, ha] at h₄
  have h₄ := h₄.trans G₂
  -- the gauge fixings
  have hεj : ∀ j ≤ S.k, (Φ.c.historyTests.ε j).toReal = S.ε j := fun j hj ↦ by
    change (Φ.c.ε j).toReal = _
    rw [hΦ.ε_eq j hj]
    exact ENNReal.toReal_ofReal (S.ε_pos j hj).le
  have h₅ := hso.re_stageGaugeLog_le hL (Φ.c.stageNumbers Φ.s.g) (𝒵.label X) (𝒵.label X).coord (ε := fun j ↦ (Φ.c.historyTests.ε j).toReal) W.toComplex hl.stage_mem hl.norm_stage_sub_one_le (z := Cz * (2 * y)) (R := S.L * (2 ^ a.r * y ^ a.r))
    (fun m ↦ by
      have hm : (op n).oldOrder n + m ≤ n := (hso.isActive.oldOrder_add_lt m.2).le
      show |Real.log (gaugeNormalisation G (Φ.s.g _) _)| ≤ _
      rw [hεj _ (hm.trans hn), hg]
      exact (G₃ hadm hγ _ (hm.trans hn)).trans (mul_le_mul_of_nonneg_left (G₇ _ hm (by rw [← hdep]; exact Nat.le_add_right _ _)) hCz))
    fun m ↦ by
      have hm : (op n).oldOrder n + m ≤ n := (hso.isActive.oldOrder_add_lt m.2).le
      have hxm := G₈ hadm hγ _ (hm.trans hn)
      refine (hadm.R_le_mul_log_rpow (hm.trans hn) (Real.one_le_rpow hxm (by linarith only [hr2]))).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← Real.mul_rpow two_pos.le hy0.le]
      exact Real.rpow_le_rpow (zero_le_one.trans hxm) (G₇ _ hm (by rw [← hdep]; exact Nat.le_add_right _ _)) (by linarith only [hr2])
  have h₅ : (hso.stageGaugeLog hL (Φ.c.stageNumbers Φ.s.g) (𝒵.label X) (𝒵.label X).coord (fun j ↦ (Φ.c.historyTests.ε j).toReal) W.toComplex).re ≤ (op n).depth * (CG * y ^ (4 * a.r + 1)) :=
    h₅.trans_eq (by rw [hCG, ← hy4]; ring)
  -- the denominator of the box
  have h₆ := (G₄ S ĝ (Φ.c.stageNumbers Φ.s.g) n t.label (op n) X V rfl (hop.M₀_eq n)
    { isAdmissible := hadm
      ref_le := hγ.trans hγd'
      κs_le := hκs
      minimiserSetting := hset
      κs_eq := hΦ.κs_eq
      g_eq := hgn
      ε_eq := hΦ.ε_eq n hn
      toIsBoxTested := hl.isBoxTested
      isSmallOld := hso } (R X)).abs_boxRemainder_le
  rw [← hνs] at h₆
  -- the sum
  refine (CoreTerm.exp_re_lumpedValue_le ht hcount (hΦB ▸ hB₀) (hΦ.κ_eq ▸ hκ) h𝒳 hL hX hXl hx hl.boundary hl.relic h₁ h₂ h₃ h₄ h₅ h₆).trans (mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) le_rfl) le_rfl)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (op n).depth := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hd ▸ Nat.cast_nonneg _
  have h₇ : Cd * (S.M : ℝ) ^ 5 ≤ |Cd| * (S.M : ℝ) ^ 5 * y ^ (4 * a.r + 1) := (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith only [hr2])))
  rw [← hd]
  have h₈ : 0 ≤ (2 * CE + Cη + Co + |Cd| * (S.M : ℝ) ^ 5) * d * y ^ (4 * a.r + 1) := by positivity
  have h₉ : 0 ≤ CG * y ^ (4 * a.r + 1) := by positivity
  linarith only [h₇, h₈, h₉]

end CoreLean.WilsonLoop

end
