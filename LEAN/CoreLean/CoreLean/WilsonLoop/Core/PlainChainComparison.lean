module

public import CoreLean.WilsonLoop.Core.PlainChainMembers
public import CoreLean.WilsonLoop.Core.PlainEvaluation
public import CoreLean.WilsonLoop.Core.PlainOuterBonds
public import CoreLean.WilsonLoop.Core.PlainStepNext

/-!
# The chain of an operation against its plain chain

Core, `lem:chain-far`: the three configurations of the chain and those of the plain chain are values of the minimiser functions of the three links in common charts. Their data agree at the inner bonds which start outside of the treated components, and at the outer bonds they are averages of the configurations of the link before, moved by the field of the chain. The differences therefore decay in the weighted distance from the components, and every link halves the rate.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.exists_plainChain_comparison`: **the third configuration against that of the plain chain**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

omit [NeZero N] [CompactSpace G.carrier] in
/-- A decaying form on a smaller set, with a larger number and a smaller rate. -/
theorem DomainSeq.IsDecayingForm.mono {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D : DomainSeq S e he R} {D₀ : DomainSeq S e₀ he₀ R₀} {E E' T : Finset (Site S.size)} {A A' γ γ' : ℝ} {H : Form1 N S.size} (h : D.IsDecayingForm G D₀ E T A γ H) (hE : E' ⊆ E) (hA : 0 ≤ A) (hA' : A ≤ A') (hγ : 0 ≤ γ') (hγ' : γ' ≤ γ) :
    D.IsDecayingForm G D₀ E' T A' γ' H := by
  intro b hb
  obtain ⟨h₁, h₂⟩ := h b (bondsIn_mono hE hb)
  refine ⟨h₁, fun r hr ↦ (h₂ (max r 0) fun v hv ↦ max_le (hr v hv) (D₀.siteDist_nonneg b.2 v)).trans (mul_le_mul hA' (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le (hA.trans hA'))⟩
  exact (mul_le_mul_of_nonneg_left (le_max_left r 0) hγ).trans (mul_le_mul_of_nonneg_right hγ' (le_max_right r 0))

omit [NeZero N] [CompactSpace G.carrier] in
/-- A decaying move on a smaller set, between configurations which agree there with the given ones. -/
theorem DomainSeq.IsDecayingMove.congr {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] {D : DomainSeq S e he R} {D₀ : DomainSeq S e₀ he₀ R₀} {E E' T : Finset (Site S.size)} {A γ : ℝ} {V V' U U' : Config N S.size} {F : Form1 N S.size} {w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (h : D.IsDecayingMove G D₀ E T A γ V F w U) (hE : E' ⊆ E) (hV : EqOnBondsIn E' V V') (hU : EqOnBondsIn E' U U') :
    D.IsDecayingMove G D₀ E' T A γ V' F w U' := by
  obtain ⟨p, hp, hpr⟩ := h
  exact ⟨p, (hp.mono hE fun _ _ ↦ le_rfl).congr hV hU, fun x hx ↦ hpr x (hE hx)⟩

/-- **The gauge field of a chart** (Core, `lem:chain-far`, "The links as moved minimisers"): the comparison map of a chart is formed over one gauge field with small plaquettes, and every configuration which is evaluated in the chart is a small move of it. -/
theorem DomainSeq.HasPlainChart.exists_base {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {U : GField G S.size} {a s δ C C' : ℝ} (h : D.HasPlainChart hr hG W U K.a₀v K.a₁v a (Kd.Cd * a) Kd.B₆ δ C C' s) (HW : D.MinimiserHyp hr W hG K.a₀v K.a₁v K.B₃)
    (ha : 0 ≤ a) (ha₁ : a ≤ K.a₁v) (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hRM : S.L ≤ R * S.L ^ e) (hr1 : summationR1 S.L (1 / 2) (δ / 2) ≤ ((R * S.L ^ e : ℕ) : ℝ)) (hs : 0 ≤ s) :
    letI Z := D.plainChartCentre hr hG W K.a₀v K.a₁v Kd a U
    ∃ (B : GField G S.size) (Φ : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size) (w : (LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      IsComparisonMap D W B δ C C' s (fun b ↦ D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D) b)) Φ w ∧ D.PlaqDevLE W (K.B₃ * a) B ∧
      ∀ (V : ComplexData N S) (M : Config N S.size), D.IsPlainEvaluation hG W Z s V M → ∃ (H : Form1 N S.size) (k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D.IsLayerMove G W B.toConfig (fun _ ↦ (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s))) H k M := by
  obtain ⟨hreg, -, Φ, w, hm⟩ := h
  refine ⟨_, Φ, w, hm, (HW.axialMinimiser_mem_regularFields (TransportRule.mean S hr hG) ha ha₁ hreg).1, fun V M hM ↦ ⟨_, _, ((hm.isSmoothLayerMove hδ hC hC' hRM hr1 hs hM.2.1).toIsLayerMove).congr (fun _ _ ↦ rfl) hM.2.2.symm⟩⟩

/-- **The chain against its plain chain** (Core, `lem:chain-far`, `eq:chain-far-configuration`, `eq:chain-far-configuration-bound`): there are numbers, which depend on those of the minimisers only, with the following property. Let `U` be a reference field of the first two links and regular on a set which contains the domain without the interiors of the components. Let the data of the six links be moves of the averages of `U` as in `IsPlainInput`, let the configuration of the pair be a small move of a gauge field with small plaquettes, and let the three fields of the chain be small and decay from the components with a rate `γ ≤ q`. Then on this domain the third configuration of the chain is a move of the third configuration of the plain chain which decays with the rate `γ/8`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainChain_comparison [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (ha₀ : K.a₀v ≤ averageRadius hr hG L) :
    ∃ q c A ϱ Kc : ℝ, 0 < q ∧ 0 < c ∧ 1 ≤ A ∧ 0 ≤ Kc ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁) →
      ∀ (U : GField G C.size) (Zp Za : ℓ.ChainCentre G) (I : ℓ.ChainArguments N) (h₃ h₂ : Site C.size → G.carrier),
      letI 𝔟 := 𝔫.toBoundaryParams
      letI T := ℓ.treatedRegion 𝒳
      letI Λ := ℓ.treatedBoxRegion P.toOperationParams 𝒳
      letI Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
      letI Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
      letI Y₁ := ℓ.plainCut 𝒳 J.Y₁
      letI D₃ := h𝒳.newSeqOn 𝔟 hL Y₃
      letI D₂ := h𝒳.outerSeqOn 𝔟 hL Y₂
      letI D₁ := ℓ.labelSeqOn 𝔟 Y₁
      letI W₃ := Y₃ ∩ (ℓ.linkSupport ∪ T)
      letI W₂ := Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)
      letI W₁ := Y₁ ∩ ℓ.linkSupport
      letI W := J.Y₁ ∩ ℓ.linkSupport
      letI N₃ := h𝒳.chainNewSeq hL
      letI N₂ := outerSeq[h𝒳, hL, 𝔟]
      letI N₁ := ℓ.toDomainSeq
      letI V := C.complexAverages I.config
      letI F₃ := h𝒳.firstConfig 𝔟 hL ℓ.linkSupport Y₃ Za I
      letI F₂ := h𝒳.secondConfig 𝔟 hL ℓ.linkSupport Y₂ Y₃ Za I
      ∀ ⦃t a η η' s θ γ : ℝ⦄, 0 ≤ t → 2 * ((C.L : ℝ) ^ 2 * t) ≤ a → a ≤ c → 0 ≤ η → 0 ≤ η' → A * (η + η') ≤ s → 9 * s ≤ a → 0 ≤ θ → θ ≤ c → 0 ≤ γ → γ ≤ q →
      IsReferenceField (h𝒳.firstSetting 𝔟 hL Y₃) 𝔟.hG t (SupportField.restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U) →
      IsReferenceField (h𝒳.secondSetting 𝔟 hL Y₂) 𝔟.hG t (SupportField.restrict (h𝒳.secondSetting 𝔟 hL Y₂).X U) →
      (∃ X₁ : Finset (Site C.size), Y₁ ⊆ X₁ ∧ SupportField.restrict X₁ U ∈ regularFields ℓ.toDomainSeq X₁ 𝔟.hG t) →
      -- the data of the plain chain and of the chain
      D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K.a₀v K.a₁v Kd a η η' U (N₃.plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound) (N₃.linkData V 0 I.config) 1 →
      D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K.a₀v K.a₁v Kd a η η' U (h𝒳.firstLink 𝔟 hL Za) (N₃.linkData (ℓ.pairBoxData P.toOperationParams 𝒳 I.boxField I.config) I.form₃ I.config) h₃ →
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K.a₀v K.a₁v Kd a η η' U (N₂.plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound) (N₂.linkData V 0 (h𝒳.plainFirst hL 𝔟 J Zp I.config)) 1 →
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K.a₀v K.a₁v Kd a η η' U (h𝒳.secondLink 𝔟 hL Za) (N₂.linkData (ℓ.pairCutData P.toOperationParams 𝒳 I.cutReference I.config) I.form₂ F₃) h₂ →
      (ℓ.labelSeqOn 𝔟 J.Y₁).IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd a η η' U (N₁.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound) (N₁.linkData V 0 (h𝒳.plainSecond hL 𝔟 J Zp I.config)) 1 →
      (ℓ.labelSeqOn 𝔟 J.Y₁).IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd a η η' U (ℓ.thirdLink P.toOperationParams 𝒳 𝔟 J.Y₁ Za) (N₁.linkData (Za.pairLabelData P.toOperationParams 𝒳 I J.Y₁) I.form₁ F₂) 1 →
      -- the gauges of the boxes
      (∀ x ∈ Y₃ \ Λ, D₃.cellGauge (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) x = 1) → (∀ x ∈ Y₂ \ Λ, D₂.cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) x = 1) →
      -- the configuration of the pair, and the fields of the chain
      (∃ (V₀ : GField G C.size) (A₀ : Form1 N C.size) (k₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), N₃.IsLayerMove G W₃ V₀.toConfig (fun _ ↦ θ) A₀ k₀ I.config ∧ N₃.PlaqDevLE W₃ θ V₀) →
      N₃.IsDecayingForm G N₃ W₃ T θ γ I.form₃ → N₂.IsDecayingForm G N₃ (W₃ \ Λ) T θ γ I.form₂ → N₁.IsDecayingForm G N₃ (W₂ \ Λ) T θ γ I.form₁ →
      ∃ (H : Form1 N C.size) (ω : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D₁.IsDecayingMove G N₃ W₁ T Kc (γ / 8) (h𝒳.plainThird hL 𝔟 J Zp I.config) H ω (h𝒳.thirdConfig 𝔟 hL ℓ.linkSupport J.Y₁ Y₂ Y₃ Za I) := by
  obtain ⟨δ, C₀, C₀', ϱ₁, c₁, hδ, hC₀, hC₀', hc₁, hchart⟩ := hK.exists_plainOperationCharts hS
  obtain ⟨c₂, A, ϱ₂, hc₂, hA, heval⟩ := hK.exists_plainOperationEvaluation hS
  obtain ⟨c₃, ϱ₃, K₁, hc₃, hK₁, hnext⟩ := exists_plainStep_next (N := N) hG L hδ hC₀ hC₀'
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = (1 + C₀') * (C₀ * (8 * summationC1 L (1 / 2) (δ / 2))) := ⟨_, rfl⟩
  have hc1 : 0 ≤ summationC1 L (1 / 2) (δ / 2) := summationC1_nonneg L (1 / 2) (δ / 2)
  have hM₀₀ : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hCd' : 0 < Kd.Cd' := zero_lt_one.trans_le Kd.one_le_Cd'
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  have hK₁₀ : 0 < K₁ := zero_lt_one.trans_le hK₁
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀ : ℝ, Λ₀ = M₀ + K.B₃ + 1 := ⟨_, rfl⟩
  have hΛ₀₀ : 0 < Λ₀ := by rw [hΛ₀]; positivity
  refine ⟨min δ 1, min (min c₁ c₂) (min (K.a₁v / Kd.Cd') (min (c₃ / Λ₀) (c₃ / (3 * K₁ ^ 2)))), A, max (max ϱ₁ ϱ₂) (max ϱ₃ (summationR1 L (1 / 2) (δ / 2))), 2 * K₁ * c₃, lt_min hδ one_pos, by positivity, hA, by positivity, ?_⟩
  intro eMc hMc hϱ C 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 hL J Y' hdom hY₁ U Zp Za I h₃ h₂ t a η η' s θ γ ht hta hac hη hη' hAs hsa hθ hθc hγ hγq hr₃ hr₂ hX₁ p₃ x₃ p₂ x₂ p₁ x₁ g₃ g₂ hcfg H₃ H₂ H₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  obtain ⟨hgY, hgYu⟩ := hY₁
  obtain ⟨X₁, hXY, hXreg⟩ := hX₁
  obtain ⟨V₀, A₀, k₀, hI, hV₀⟩ := hcfg
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  simp only [max_le_iff] at hϱ
  obtain ⟨⟨hϱ₁, hϱ₂⟩, hϱ₃, hϱ₄⟩ := hϱ
  simp only [le_min_iff] at hac hθc hγq
  obtain ⟨⟨hac₁, hac₂⟩, hacd, hacΛ, hacK⟩ := hac
  obtain ⟨⟨-, -⟩, -, hθΛ, hθK⟩ := hθc
  obtain ⟨hγδ, hγ₁⟩ := hγq
  -- the numbers
  have hs : 0 ≤ s := (mul_nonneg (zero_le_one.trans hA) (add_nonneg hη hη')).trans hAs
  have ha : 0 ≤ a := by linarith only [hs, hsa]
  have hsa' : s ≤ a := by linarith only [hs, hsa]
  have hCda : Kd.Cd' * a ≤ K.a₁v := (le_div_iff₀' hCd').1 hacd
  have haa : a ≤ K.a₁v := (le_mul_of_one_le_left ha Kd.one_le_Cd').trans hCda
  have hΛa : Λ₀ * a ≤ c₃ := (le_div_iff₀' hΛ₀₀).1 hacΛ
  have hΛθ : Λ₀ * θ ≤ c₃ := (le_div_iff₀' hΛ₀₀).1 hθΛ
  have hΛ₁ : 1 ≤ Λ₀ := by linarith only [hΛ₀, hM₀₀, hB₃]
  have hθ₃ : θ ≤ c₃ := (le_mul_of_one_le_left hθ hΛ₁).trans hΛθ
  have hs₃ : s ≤ c₃ := hsa'.trans ((le_mul_of_one_le_left ha hΛ₁).trans hΛa)
  have hu₀ : 0 ≤ Λ₀ * a := mul_nonneg hΛ₀₀.le ha
  have hMs : (1 + C₀') * (C₀ * (8 * summationC1 C.L (1 / 2) (δ / 2) * s)) ≤ Λ₀ * a := by
    have k₁ : (1 + C₀') * (C₀ * (8 * summationC1 C.L (1 / 2) (δ / 2) * s)) = M₀ * s := by rw [hM₀]; ring
    have k₂ : M₀ * s ≤ M₀ * a := mul_le_mul_of_nonneg_left hsa' hM₀₀
    have k₃ : 0 ≤ (K.B₃ + 1) * a := by positivity
    rw [k₁, hΛ₀]
    linarith only [k₂, k₃, show (M₀ + K.B₃ + 1) * a = M₀ * a + (K.B₃ + 1) * a by ring]
  have hBa : K.B₃ * a ≤ Λ₀ * a := mul_le_mul_of_nonneg_right (by linarith only [hΛ₀, hM₀₀]) ha
  have hKa : 3 * K₁ ^ 2 * a ≤ c₃ := (le_div_iff₀' (by positivity)).1 hacK
  have hKθ : 3 * K₁ ^ 2 * θ ≤ c₃ := (le_div_iff₀' (by positivity)).1 hθK
  obtain ⟨A₃, hA₃⟩ : ∃ A₃ : ℝ, A₃ = K₁ * (s + θ) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = K₁ * (s + A₃) := ⟨_, rfl⟩
  have hA₃₀ : 0 ≤ A₃ := by rw [hA₃]; positivity
  have hA₂₀ : 0 ≤ A₂ := by rw [hA₂]; positivity
  have hK₂ : K₁ ≤ K₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hK₁₀.le hK₁
  have hθA₃ : θ ≤ A₃ := by
    rw [hA₃]
    exact (le_add_of_nonneg_left hs).trans (le_mul_of_one_le_left (add_nonneg hs hθ) hK₁)
  have hA₃₂ : A₃ ≤ A₂ := by
    rw [hA₂]
    exact (le_add_of_nonneg_left hs).trans (le_mul_of_one_le_left (add_nonneg hs hA₃₀) hK₁)
  have hA₂c : A₂ ≤ c₃ := by
    have k₁ : K₁ * s ≤ K₁ ^ 2 * s := mul_le_mul_of_nonneg_right hK₂ hs
    have k₂ : K₁ ^ 2 * (9 * s) ≤ K₁ ^ 2 * a := mul_le_mul_of_nonneg_left hsa (sq_nonneg K₁)
    have k₃ : 0 ≤ K₁ ^ 2 * s := by positivity
    have k₄ : 0 ≤ K₁ ^ 2 * θ := by positivity
    have k₅ : A₂ = K₁ * s + K₁ ^ 2 * s + K₁ ^ 2 * θ := by rw [hA₂, hA₃]; ring
    linarith only [k₁, k₂, k₃, k₄, k₅, hKa, hKθ]
  have hA₃c : A₃ ≤ c₃ := hA₃₂.trans hA₂c
  -- the sizes of the blocks
  have he₁ : 1 ≤ 𝔫.toBoundaryParams.eMc := 𝔫.one_le_eMc
  have he₂ : 𝔫.toBoundaryParams.eMc + 2 ≤ C.eM := 𝔫.toBoundaryParams.eMc_add_two_le
  have hLe : C.L ≤ C.L ^ 𝔫.toBoundaryParams.eMc := Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 he₁) C.L
  have hLM : C.L * C.L ≤ C.L ^ C.eM := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right C.L_pos (by omega)
  have hRe : 2 * C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := Nat.mul_le_mul (by norm_num) hLe
  have hRe' : C.L ≤ 27 * C.L ^ 𝔫.toBoundaryParams.eMc := hLe.trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hRM : 2 * C.L ≤ 27 * C.L ^ C.eM := Nat.mul_le_mul (by norm_num) ((Nat.le_mul_of_pos_left C.L C.L_pos).trans hLM)
  have hRM₀ : (2 * C.L + 1) * C.L ≤ 27 * C.L ^ C.eM := by
    refine le_trans ?_ (Nat.mul_le_mul_left 27 hLM)
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right C.L (by omega)
  have hpow (ϱ : ℝ) (h : ϱ ≤ (C.L : ℝ) ^ 𝔫.toBoundaryParams.eMc) : ϱ ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := h.trans (by exact_mod_cast Nat.le_mul_of_pos_left (C.L ^ 𝔫.toBoundaryParams.eMc) (by norm_num : 0 < 27))
  have h11 : 11 ≤ C.L := by omega
  -- the charts and the evaluations
  obtain ⟨ch₃, ch₂, ch₁⟩ := hchart hMc hϱ₁ h𝔫 (t := t) (a := a) (s := s) ht hta hac₁ hCda hs hsa h𝒳 hL J hgYu U hr₃ hr₂ hXY hXreg
  obtain ⟨e₃, f₃, e₂, f₂, e₁, f₁⟩ := heval ha₀ hMc hϱ₂ h𝔫 C.two_le_mT (ε := a) (η := η) (η' := η') (s := s) (δ := δ) (B := C₀) (B' := C₀') ha hac₂ hη hη' hAs (by linarith only [hsa]) h𝒳 hL J hgYu U Zp Za I h₃ h₂ ch₃ ch₂ ch₁ p₃ x₃ p₂ x₂ p₁ x₁
  obtain ⟨⟨S₃, hS₃⟩, ⟨S₂, hS₂⟩, ⟨S₁, hS₁⟩⟩ := h𝔟.plainOperationSupports h𝒳 hL J hgYu
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : (h𝒳.chainNewSeq hL).Support K.eM₁ h𝔟.eM₁_le K.R₂, S₀.sites = ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := by
    obtain ⟨S', hS'⟩ := h𝔟.exists_support_toDomainSeq_eq_linkSupport ℓ
    exact ⟨h𝒳.chainNewUnionSupport hL h𝔟.eM₁_le_eM (h𝔟.R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos 𝔫.toBoundaryParams.eMc_le_eM)) S', congrArg (· ∪ ℓ.treatedRegion 𝒳) hS'⟩
  have HW₃ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S₃
  have HW₂ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S₂
  have HW₁ := hK.minimiserHyp (h𝔫.fits le_rfl (by norm_num) _) S₁
  have hΩ₃ := S₃.Ω_one_subset
  have hΩ₂ := S₂.Ω_one_subset
  have hΩ₀ := S₀.Ω_one_subset
  rw [hS₃] at HW₃ hΩ₃
  rw [hS₂] at HW₂ hΩ₂
  rw [hS₁] at HW₁
  rw [hS₀] at hΩ₀
  obtain ⟨B₃, Φ₃, w₃, hmap₃, hpl₃, hmv₃⟩ := ch₃.exists_base HW₃ ha haa hδ hC₀ hC₀' hRe' (hpow _ hϱ₄) hs
  obtain ⟨B₂, Φ₂, w₂, hmap₂, hpl₂, hmv₂⟩ := ch₂.exists_base HW₂ ha haa hδ hC₀ hC₀' hRe' (hpow _ hϱ₄) hs
  obtain ⟨B₁, Φ₁, w₁, hmap₁, -, -⟩ := ch₁.exists_base HW₁ ha haa hδ hC₀ hC₀' hRe' (hpow _ hϱ₄) hs
  -- the sequences
  have hΛu : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := h𝒳.isUnion_treatedBoxRegion
  have hN₂₃ (i : ℕ) : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := h𝒳.chainOuterSeq_Ω_subset_chainNewSeq_Ω hL 𝔫.toBoundaryParams.M₁_le he₂ i
  have hN₁₃ (i : ℕ) : ℓ.toDomainSeq.Ω i ⊆ (h𝒳.chainNewSeq hL).Ω i := fun x hx ↦ by
    rw [AreSmallOld.chainNewSeq_Ω]
    exact chainOldΩ_subset_chainNewΩ i (h𝒳.Ω_subset_chainOldΩ i hx)
  have hN₁e : ℓ.toDomainSeq.Ω (n + 1) = ∅ := ℓ.Ω_of_lt (n + 1) n.lt_succ_self
  have hY₂₃ : (C.pi n ℓ.ord_le).unionSites J.Y₂ ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₃ := (CubeGrid.subset_enlargeSites _ 1 _).trans hdom.second
  have hoff₂ {x : Site C.size} (hx : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳) : x ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳 :=
    mem_compl.2 fun h ↦ hx (h𝒳.chainReducedRegion_subset_treatedBoxRegion (h𝒳.chainNbhd_three_subset_chainReducedRegion (chainNbhd_mono (by norm_num) h)))
  have hgauge {V : ComplexData N C.toScales} {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (k₁ : u ((C.cells i hi).centre b.2) = 1) (k₂ : u ((C.cells i hi).centre (b.2 + unit _ b.1)) = 1) :
      V.gauge u i b.1 b.2 = V i b.1 b.2 := by
    rw [ComplexData.gauge_apply_of_le _ _ hi]
    change u ((C.cells i hi).centre b.2) * V i b.1 b.2 * (u ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ = V i b.1 b.2
    rw [k₁, k₂, inv_one, one_mul, mul_one]
  -- the first link
  have step₃ := hnext rfl h11 C.two_le_mT (h𝒳.chainNewSeq hL) (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)) (h𝒳.chainNewSeq hL) (h𝒳.chainNewSeq hL) hRM hRM₀ hRe' (hpow _ hϱ₃) (fun _ ↦ Subset.rfl) (fun i ↦ DomainSeq.localisedSeq_Ω_subset i)
    (E := (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (T := ℓ.treatedRegion 𝒳) (B := V₀) (u := θ) (A := θ) (γ := γ) hmap₃ hs hs₃ hθ hθ₃ hθ hθ₃ hγ hγδ hγ₁ (P := I.config) (U := I.config) (H := I.form₃) (F' := 0) (w' := fun _ ↦ 1) e₃ f₃ hV₀ hI hI
    ⟨fun _ ↦ 0, ⟨⟨fun b _ ↦ by rw [smul_zero, moveC_zero]; exact (congrFun (congrFun (Config.gauge_one I.config) b.1) b.2).symm, fun _ _ ↦ (G.lieCSubmodule 𝔫.toBoundaryParams.hG).zero_mem, fun _ ↦ one_mem _⟩, fun x _ ↦ by simp⟩, fun x _ r _ ↦ by positivity⟩ H₃ (fun _ ↦ inter_subset_right) ?_
  swap
  · intro i hi b hb hbT
    obtain ⟨hbl, hbW⟩ := mem_inter.1 hb
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hbl
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbΛ (x : Site C.size) (hx : x ∈ C.bondCells hi b) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := h𝒳.notMem_treatedBoxRegion_of_mem_bondCells hin hbT hx
    have hu₁ := g₃ _ (mem_sdiff.2 ⟨(mem_inter.1 k₁).1, hbΛ _ (C.centre_mem_bondCells_left hi b)⟩)
    have hu₂ := g₃ _ (mem_sdiff.2 ⟨(mem_inter.1 k₂).1, hbΛ _ (C.centre_mem_bondCells_right hi b)⟩)
    by_cases hbD : b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi
    · left
      rw [hgauge hi hu₁ hu₂, DomainSeq.linkData_of_mem hi hbD, DomainSeq.linkData_of_mem hi hbD]
      exact (h𝒳.plainInnerData I (hi := hi) hin hbT).1
    right
    have hcW := HW₃.containsLayerBlocks i hi b hbl k₁ k₂
    have hcΩ : C.bondCells hi b ⊆ (h𝒳.chainNewSeq hL).Ω i := (DomainSeq.bondCells_subset_of_notMem_layerBonds hRM (DomainSeq.hasCollar_univ (D := h𝒳.chainNewSeq hL)) h𝒳.chainNewSeq_Ω_succ hbl hbD).2
    refine ⟨hbD, Scales.mem_bondsMeeting.2 (Or.inl (hcΩ (C.centre_mem_bondCells_left hi b))), hcW, fun x hx y hy ↦ ?_, ?_, ?_⟩
    · have hxW : x ∈ (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := by rcases hx with rfl | rfl; exacts [k₁, k₂]
      have hsc : (h𝒳.chainNewSeq hL).toDomSeq.sc x ≤ n := DomainSeq.sc_le_of_notMem (by rw [AreSmallOld.chainNewSeq_Ω_succ]; exact notMem_empty x)
      have hun := (ℓ.isUnion_cells_unionSites J.Y₃).of_dvd (g := C.cells _ ((h𝒳.chainNewSeq hL).toDomSeq.sc_le x)) (Nat.pow_dvd_pow C.L hsc)
      exact mem_inter.2 ⟨hun x (mem_inter.1 hxW).1 hy, ((h𝒳.chainNewSeq hL).cell_subset_of_mem (h𝒳.chainNewSeq hL) hΩ₀ (mem_inter.1 hxW).2 (fun _ h ↦ h) y hy).1⟩
    · rw [DomainSeq.linkData_of_notMem hi hbD, DomainSeq.gaugedMove_zero]
    · rw [hgauge hi hu₁ hu₂, DomainSeq.linkData_of_notMem hi hbD]
  have hone {u : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {E : Finset (Site C.size)} {M : Config N C.size} (hu : ∀ x ∈ E, u x = 1) : EqOnBondsIn E (M.gauge u) M := by
    intro b hb
    obtain ⟨k₁, k₂⟩ := mem_bondsIn.1 hb
    rw [Config.gauge, hu _ k₁, hu _ k₂, inv_one, one_mul, mul_one]
  have hγ₂ : 0 ≤ γ / 2 := by linarith only [hγ]
  have hγ₄ : 0 ≤ γ / 2 / 2 := by linarith only [hγ]
  -- the second link
  obtain ⟨Q₃, ω₃, d₃⟩ := step₃
  rw [← hA₃] at d₃
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : Finset (Site C.size), E₂ = outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].outerZone (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)) ((C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := ⟨_, rfl⟩
  have hE₂m {x : Site C.size} (hx : x ∈ E₂) := DomainSeq.mem_outerZone.1 (hE₂ ▸ hx)
  have hE₂W : E₂ ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) := fun x hx ↦ (hE₂m hx).1.1
  have hE₂Λ : E₂ ⊆ ((C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) \ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun x hx ↦ mem_sdiff.2 (hE₂m hx).1
  have q₃ := hone (M := h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I) (E := E₂) fun x hx ↦ g₃ x (mem_sdiff.2 ⟨(mem_inter.1 (hE₂W hx)).1, (hE₂m hx).1.2⟩)
  obtain ⟨Q, k, m₃⟩ := hmv₃ _ _ e₃
  obtain ⟨Q', k', m₃'⟩ := hmv₃ _ _ f₃
  have step₂ := hnext rfl h11 C.two_le_mT outerSeq[h𝒳, hL, 𝔫.toBoundaryParams] (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)) (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₃)) (h𝒳.chainNewSeq hL) hRe hRM₀ hRe' (hpow _ hϱ₃) hN₂₃ (fun i ↦ (DomainSeq.localisedSeq_Ω_subset i).trans (hN₂₃ i))
    (E := E₂) (T := ℓ.treatedRegion 𝒳) (B := B₃) (u := Λ₀ * a) (A := A₃) (γ := γ / 2) hmap₂ hs hs₃ hu₀ hΛa hA₃₀ hA₃c hγ₂ (by linarith only [hγ, hγδ]) (by linarith only [hγ, hγ₁]) (P := h𝒳.plainFirst hL 𝔫.toBoundaryParams J Zp I.config) (U := h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I) (H := I.form₂)
    e₂ f₂ (hpl₃.mono (fun _ ↦ Subset.rfl) hE₂W hBa) (m₃.mono hE₂W fun _ _ ↦ hMs) ((m₃'.mono hE₂W fun _ _ ↦ hMs).congr (fun _ _ ↦ rfl) q₃) (d₃.congr hE₂W (fun _ _ ↦ rfl) q₃) (H₂.mono hE₂Λ hθ hθA₃ hγ₂ (by linarith only [hγ])) (fun j x hx ↦ (hE₂m (mem_inter.1 hx).1).2 j (mem_inter.1 hx).2) ?_
  swap
  · intro i hi b hb hbT
    obtain ⟨hbl, hbW⟩ := mem_inter.1 hb
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hbl
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbΛ (x : Site C.size) (hx : x ∈ C.bondCells hi b) : x ∉ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := h𝒳.notMem_treatedBoxRegion_of_mem_bondCells hin hbT hx
    have hu₁ := g₂ _ (mem_sdiff.2 ⟨(mem_inter.1 k₁).1, hbΛ _ (C.centre_mem_bondCells_left hi b)⟩)
    have hu₂ := g₂ _ (mem_sdiff.2 ⟨(mem_inter.1 k₂).1, hbΛ _ (C.centre_mem_bondCells_right hi b)⟩)
    by_cases hbD : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi
    · left
      rw [hgauge hi hu₁ hu₂, DomainSeq.linkData_of_mem hi hbD, DomainSeq.linkData_of_mem hi hbD]
      exact (h𝒳.plainInnerData I (hi := hi) hin hbT).2
    right
    have hcW : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₃ ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳) :=
      (HW₂.containsLayerBlocks i hi b hbl k₁ k₂).trans (inter_subset_inter hY₂₃ (inter_subset_right.trans subset_union_left))
    have hcE : C.bondCells hi b ⊆ E₂ := hE₂ ▸ h𝒳.bondCells_subset_outerZone_second hL 𝔫.toBoundaryParams hdom.second hin hbT (mem_inter.1 k₁).1 hcW
    have hcΩ : C.bondCells hi b ⊆ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i := (DomainSeq.bondCells_subset_of_notMem_layerBonds hRe (DomainSeq.hasCollar_univ (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams])) (AreSmallOld.chainOuterSeq_Ω_succ _ _) hbl hbD).2
    refine ⟨hbD, Scales.mem_bondsMeeting.2 (Or.inl (hcΩ (C.centre_mem_bondCells_left hi b))), hcE, fun x hx ↦ ?_, ?_, ?_⟩
    · have hxE : x ∈ E₂ := by
        rcases hx with rfl | rfl
        exacts [hcE (C.centre_mem_bondCells_left hi b), hcE (C.centre_mem_bondCells_right hi b)]
      rw [hE₂] at hxE ⊢
      exact outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].cell_subset_outerZone _ ℓ.ord_le hΩ₃ (AreSmallOld.chainOuterSeq_Ω_succ _ _) hΛu hxE
    · rw [DomainSeq.linkData_of_notMem hi hbD, DomainSeq.gaugedMove_zero]
    · rw [hgauge hi hu₁ hu₂, DomainSeq.linkData_of_notMem hi hbD]
  -- the third link
  obtain ⟨Q₂, ω₂, d₂⟩ := step₂
  rw [← hA₂] at d₂
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : Finset (Site C.size), E₁ = ℓ.toDomainSeq.outerZone (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)) ((C.pi n ℓ.ord_le).unionSites J.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (ℓ.treatedBoxRegion P.toOperationParams 𝒳) := ⟨_, rfl⟩
  have hE₁m {x : Site C.size} (hx : x ∈ E₁) := DomainSeq.mem_outerZone.1 (hE₁ ▸ hx)
  have hE₁W : E₁ ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := fun x hx ↦ (hE₁m hx).1.1
  have hE₁Λ : E₁ ⊆ ((C.pi n ℓ.ord_le).unionSites J.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) \ ℓ.treatedBoxRegion P.toOperationParams 𝒳 := fun x hx ↦ mem_sdiff.2 (hE₁m hx).1
  have q₂ := hone (M := h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I) (E := E₁) fun x hx ↦ g₂ x (mem_sdiff.2 ⟨(mem_inter.1 (hE₁W hx)).1, (hE₁m hx).1.2⟩)
  obtain ⟨R, l, m₂⟩ := hmv₂ _ _ e₂
  obtain ⟨R', l', m₂'⟩ := hmv₂ _ _ f₂
  have step₁ := hnext rfl h11 C.two_le_mT ℓ.toDomainSeq (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.plainCut 𝒳 J.Y₁)) (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites J.Y₂)) (h𝒳.chainNewSeq hL) hRM hRM₀ hRe' (hpow _ hϱ₃) hN₁₃ (fun i ↦ (DomainSeq.localisedSeq_Ω_subset i).trans (hN₁₃ i))
    (E := E₁) (T := ℓ.treatedRegion 𝒳) (B := B₂) (u := Λ₀ * a) (A := A₂) (γ := γ / 2 / 2) hmap₁ hs hs₃ hu₀ hΛa hA₂₀ hA₂c hγ₄ (by linarith only [hγ, hγδ]) (by linarith only [hγ, hγ₁]) (P := h𝒳.plainSecond hL 𝔫.toBoundaryParams J Zp I.config) (U := h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I) (H := I.form₁)
    e₁ f₁ (hpl₂.mono (fun _ ↦ Subset.rfl) hE₁W hBa) (m₂.mono hE₁W fun _ _ ↦ hMs) ((m₂'.mono hE₁W fun _ _ ↦ hMs).congr (fun _ _ ↦ rfl) q₂) (d₂.congr hE₁W (fun _ _ ↦ rfl) q₂) (H₁.mono hE₁Λ hθ (hθA₃.trans hA₃₂) hγ₄ (by linarith only [hγ])) (fun j x hx ↦ (hE₁m (mem_inter.1 hx).1).2 j (mem_inter.1 hx).2) ?_
  swap
  · intro i hi b hb hbT
    obtain ⟨hbl, hbW⟩ := mem_inter.1 hb
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hbl
    obtain ⟨k₁, k₂⟩ := Scales.mem_bondsWithin.1 hbW
    have hbY : b ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams J.Y₁).layerBonds i hi := (plainCut_layerBonds hL hbT).1 hbl
    have hdat (B : ComplexData N C.toScales) (H : Form1 N C.size) (V V' : Config N C.size) : ℓ.plainCutDatum 𝔫.toBoundaryParams J.Y₁ B H V V' i b.1 b.2 = ℓ.toDomainSeq.linkData B H V i b.1 b.2 := ComplexData.piecewise_apply_of_mem hi hbY
    rw [hdat, hdat]
    by_cases hbD : b ∈ ℓ.toDomainSeq.layerBonds i hi
    · left
      rw [DomainSeq.linkData_of_mem hi hbD, DomainSeq.linkData_of_mem hi hbD]
      exact h𝒳.plainCut_data I (Scales.bondsWithin_mono inter_subset_left hbW)
    right
    have hcW : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites J.Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) := fun x hx ↦ by
      obtain ⟨hxY, hxW⟩ := mem_inter.1 (HW₁.containsLayerBlocks i hi b hbl k₁ k₂ hx)
      exact mem_inter.2 ⟨hdom.subset₁₂ (mem_sdiff.1 hxY).1, mem_inter.2 ⟨hoff₂ (h𝒳.notMem_treatedBoxRegion_of_mem_bondCells hin hbT hx), hxW⟩⟩
    have hcE : C.bondCells hi b ⊆ E₁ := hE₁ ▸ h𝒳.bondCells_subset_outerZone_third hL 𝔫.toBoundaryParams hdom.toHasChainCollars hin hbT (mem_sdiff.1 (mem_inter.1 k₁).1).1 hcW
    have hcΩ : C.bondCells hi b ⊆ ℓ.toDomainSeq.Ω i := (DomainSeq.bondCells_subset_of_notMem_layerBonds hRM (DomainSeq.hasCollar_univ (D := ℓ.toDomainSeq)) hN₁e hbl hbD).2
    refine ⟨hbD, Scales.mem_bondsMeeting.2 (Or.inl (hcΩ (C.centre_mem_bondCells_left hi b))), hcE, fun x hx ↦ ?_, ?_, DomainSeq.linkData_of_notMem hi hbD⟩
    · have hxE : x ∈ E₁ := by
        rcases hx with rfl | rfl
        exacts [hcE (C.centre_mem_bondCells_left hi b), hcE (C.centre_mem_bondCells_right hi b)]
      rw [hE₁] at hxE ⊢
      exact ℓ.toDomainSeq.cell_subset_outerZone _ ℓ.ord_le hΩ₂ hN₁e hΛu hxE
    · rw [DomainSeq.linkData_of_notMem hi hbD, DomainSeq.gaugedMove_zero]
  obtain ⟨Q₁, ω₁, p, hp, hpr⟩ := step₁
  have hrate : γ / 2 / 2 / 2 = γ / 8 := by ring
  rw [hrate] at hpr
  refine ⟨Q₁, ω₁, p, hp, fun x hx r hr ↦ (hpr x hx r hr).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)⟩
  have k₁ : K₁ * (s + A₂) ≤ K₁ * (c₃ + c₃) := mul_le_mul_of_nonneg_left (add_le_add hs₃ hA₂c) hK₁₀.le
  linarith only [k₁]

end CoreLean.WilsonLoop

end
