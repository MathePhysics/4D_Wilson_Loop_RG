module

public import CoreLean.WilsonLoop.Core.CentredMinimiserRadius
public import CoreLean.WilsonLoop.Core.PlainChainComparison

/-!
# The comparison of the chain and its plain chain at inputs of one size

Core, `lem:chain-far`, "The domain of the third link": the configurations of the two chains do not change when the radii of their centres are enlarged, so that the comparison holds for data which are moves of those of the centres by the constant `ε` of the regular data itself.

* `MinimiserConstants.IsMinimalOrbit.exists_plainChain_comparison_of_inputs`: **the comparison at inputs of the size `ε`**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- **The chain against its plain chain, at inputs of one size** (Core, `lem:chain-far`, `eq:chain-far-configuration`, `eq:chain-far-configuration-bound`): as in `exists_plainChain_comparison`, where the data of the six links are moves of those of the centres by at most the constant `ε` of the regular data, and the averages of the fields of the centres are moves of those of the base by at most `A₀ε`. The numbers depend on those of the minimisers and on `A₀` only. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_plainChain_comparison_of_inputs [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) (ha₀ : K.a₀v ≤ averageRadius hr hG L) {A₀ : ℝ} (hA₀ : 0 ≤ A₀) :
    ∃ q c ϱ Kc : ℝ, 0 < q ∧ 0 < c ∧ 0 ≤ Kc ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C : CubeSystem⦄ ⦃𝔫 : StageNumbers C G⦄, 𝔫.MinimiserSetting K hr hG eMc →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C n⦄ ⦃P : ROperationParams⦄ ⦃ξ : ℓ.RChoice⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams ξ.treated) (hL : 28 ≤ C.L) ⦃J : ℓ.ChainDomains⦄ ⦃Y' : Finset (Site C.size)⦄,
      ℓ.IsChainDomains 𝔫.toBoundaryParams ξ.treated J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Y' → (∃ hg, (C.grid (𝔫.toBoundaryParams.eMc + 1) hg).IsUnion J.Y₁) →
      ∀ (U : GField G C.size) (Zp Za : ℓ.ChainCentre G) (I : ℓ.ChainArguments N) (h₃ h₂ : Site C.size → G.carrier),
      letI 𝔟 := 𝔫.toBoundaryParams
      letI T := ℓ.treatedRegion ξ.treated
      letI Λ := ℓ.treatedBoxRegion P.toOperationParams ξ.treated
      letI Y₃ := (C.pi n ℓ.ord_le).unionSites J.Y₃
      letI Y₂ := (C.pi n ℓ.ord_le).unionSites J.Y₂
      letI Y₁ := ℓ.plainCut ξ.treated J.Y₁
      letI D₃ := h𝒳.newSeqOn 𝔟 hL Y₃
      letI D₂ := h𝒳.outerSeqOn 𝔟 hL Y₂
      letI D₁ := ℓ.labelSeqOn 𝔟 Y₁
      letI W₃ := Y₃ ∩ (ℓ.linkSupport ∪ T)
      letI W₂ := Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams ξ.treated ∩ ℓ.linkSupport)
      letI W₁ := Y₁ ∩ ℓ.linkSupport
      letI W := J.Y₁ ∩ ℓ.linkSupport
      letI N₃ := h𝒳.chainNewSeq hL
      letI N₂ := outerSeq[h𝒳, hL, 𝔟]
      letI N₁ := ℓ.toDomainSeq
      letI V := C.complexAverages I.config
      letI F₃ := h𝒳.firstConfig 𝔟 hL ℓ.linkSupport Y₃ Za I
      letI F₂ := h𝒳.secondConfig 𝔟 hL ℓ.linkSupport Y₂ Y₃ Za I
      ∀ ⦃ε t θ γ : ℝ⦄, 0 < ε → ε ≤ c → 0 ≤ t → 2 * ((C.L : ℝ) ^ 2 * t) ≤ ε → 0 ≤ θ → θ ≤ c → 0 ≤ γ → γ ≤ q →
      IsReferenceField (h𝒳.firstSetting 𝔟 hL Y₃) 𝔟.hG t (SupportField.restrict (h𝒳.firstSetting 𝔟 hL Y₃).X U) →
      IsReferenceField (h𝒳.secondSetting 𝔟 hL Y₂) 𝔟.hG t (SupportField.restrict (h𝒳.secondSetting 𝔟 hL Y₂).X U) →
      (∃ X₁ : Finset (Site C.size), W₁ ⊆ X₁ ∧ SupportField.restrict X₁ U ∈ regularFields ℓ.toDomainSeq X₁ 𝔟.hG t) →
      -- the data of the plain chain and of the chain
      D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (N₃.plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound) (N₃.linkData V 0 I.config) 1 →
      D₃.IsPlainInput D₃ 𝔟.hr 𝔟.hG W₃ W₃ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (h𝒳.firstLink 𝔟 hL Za) (N₃.linkData (ℓ.pairBoxData P.toOperationParams ξ.treated I.boxField I.config) I.form₃ I.config) h₃ →
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (N₂.plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound) (N₂.linkData V 0 (h𝒳.plainFirst hL 𝔟 J Zp I.config)) 1 →
      D₂.IsPlainInput D₂ 𝔟.hr 𝔟.hG W₂ W₂ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (h𝒳.secondLink 𝔟 hL Za) (N₂.linkData (ℓ.pairCutData P.toOperationParams ξ.treated I.cutReference I.config) I.form₂ F₃) h₂ →
      (ℓ.labelSeqOn 𝔟 J.Y₁).IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (N₁.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound) (N₁.linkData V 0 (h𝒳.plainSecond hL 𝔟 J Zp I.config)) 1 →
      (ℓ.labelSeqOn 𝔟 J.Y₁).IsPlainInput D₁ 𝔟.hr 𝔟.hG W W₁ K.a₀v K.a₁v Kd ε ε (A₀ * ε) U (ℓ.thirdLink P.toOperationParams ξ.treated 𝔟 J.Y₁ Za) (N₁.linkData (Za.pairLabelData P.toOperationParams ξ.treated I J.Y₁) I.form₁ F₂) 1 →
      -- the gauges of the boxes
      (∀ x ∈ Y₃ \ Λ, D₃.cellGauge (fun x ↦ (h₃ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) x = 1) → (∀ x ∈ Y₂ \ Λ, D₂.cellGauge (fun x ↦ (h₂ x : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹) x = 1) →
      -- the configuration of the pair, and the fields of the chain
      (∃ (V₀ : GField G C.size) (B₀ : Form1 N C.size) (k₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), N₃.IsLayerMove G W₃ V₀.toConfig (fun _ ↦ θ) B₀ k₀ I.config ∧ N₃.PlaqDevLE W₃ θ V₀) →
      N₃.IsDecayingForm G N₃ W₃ T θ γ I.form₃ → N₂.IsDecayingForm G N₃ ((W₃ \ Λ) ∩ Y₂) T θ γ I.form₂ → N₁.IsDecayingForm G N₃ (W₂ \ Λ) T θ γ I.form₁ →
      ∃ (H : Form1 N C.size) (ω : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D₁.IsDecayingMove G N₃ W₁ T Kc (γ / 8) (h𝒳.plainThird hL 𝔟 J Zp I.config) H ω (h𝒳.thirdConfig 𝔟 hL ℓ.linkSupport J.Y₁ Y₂ Y₃ Za I) := by
  obtain ⟨q, c₁, A, ϱ₁, Kc, hq, hc₁, hA, hKc, H₁⟩ := hK.exists_plainChain_comparison hS ha₀
  obtain ⟨c₂, ϱ₂, hc₂, H₂⟩ := hS.exists_centredMinimiser_radius hK
  obtain ⟨κ, hκe⟩ : ∃ κ : ℝ, κ = max 1 (9 * A * (1 + A₀)) := ⟨_, rfl⟩
  have hκ₁ : 1 ≤ κ := by rw [hκe]; exact le_max_left _ _
  have hκA : 9 * A * (1 + A₀) ≤ κ := by rw [hκe]; exact le_max_right _ _
  have hκ₀ : 0 < κ := one_pos.trans_le hκ₁
  refine ⟨q, min c₁ (min (c₁ / κ) (c₂ / κ)), max ϱ₁ ϱ₂, Kc, hq, by positivity, hKc, ?_⟩
  intro eMc hMc hϱ C 𝔫 h𝔫 n ℓ P ξ h𝒳 hL J Y' hdom hY₁ U Zp Za I h₃ h₂ ε t θ γ hε hεc ht htε hθ hθc hγ hγq href₃ href₂ href₁ p₃ a₃ p₂ a₂ p₁ a₁ hh₃ hh₂ hV f₃ f₂ f₁
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  simp only [le_min_iff] at hεc
  obtain ⟨-, hε₁, hε₂⟩ := hεc
  obtain ⟨a, hae⟩ : ∃ a : ℝ, a = κ * ε := ⟨_, rfl⟩
  have haε : ε ≤ a := by rw [hae]; exact le_mul_of_one_le_left hε.le hκ₁
  have ha₁ : a ≤ c₁ := by rw [hae]; exact (le_div_iff₀' hκ₀).1 hε₁
  have ha₂ : a ≤ c₂ := by rw [hae]; exact (le_div_iff₀' hκ₀).1 hε₂
  have hCd : ε ≤ Kd.Cd * ε := le_mul_of_one_le_left hε.le Kd.one_le_Cd
  have hϱ₂ : ϱ₂ ≤ ((27 * C.toScales.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ) := by
    have h : (1 : ℝ) * (C.L : ℝ) ^ 𝔫.toBoundaryParams.eMc ≤ 27 * (C.L : ℝ) ^ 𝔫.toBoundaryParams.eMc := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    change ϱ₂ ≤ ((27 * C.L ^ 𝔫.toBoundaryParams.eMc : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h' : ϱ₂ ≤ (C.L : ℝ) ^ 𝔫.toBoundaryParams.eMc := (le_max_right ϱ₁ ϱ₂).trans hϱ
    linarith only [h, h']
  -- a link with the larger radius
  have hup {D D' : DomainSeq C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.heMc 27} (W : D.Support K.eM₁ h𝔟.eM₁_le K.R₂) {W₀ W' : Finset (Site C.size)} (hW : W.sites = W₀) {Z : MinimiserCentre G C.toScales} {V : ComplexData N C.toScales} {h₀ : Site C.size → G.carrier}
      (h : D.IsPlainInput D' 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₀ W' K.a₀v K.a₁v Kd ε ε (A₀ * ε) U Z V h₀) :
      D.IsPlainInput D' 𝔫.cubeTest.hr 𝔫.cubeTest.hG W₀ W' K.a₀v K.a₁v Kd a ε (A₀ * ε) U { Z with radius := Kd.Cd * a } V h₀ ∧
        D.centredMinimiser 𝔫.cubeTest.hG W₀ { Z with radius := Kd.Cd * a } V = D.centredMinimiser 𝔫.cubeTest.hG W₀ Z V := by
    subst hW
    obtain ⟨k₁, k₂⟩ := H₂ (S := C.toScales) C.two_le_mT (D := D) (h𝔫.fits le_rfl (by norm_num) D) hϱ₂ hMc le_rfl W hε.le haε ha₂ (V₀ := Z.data) (Z := Z) h.regular h.centre
    exact ⟨⟨h.regular.mono haε, k₁, h.averages, h.move⟩, (k₂ hε.le hCd h.move).symm⟩
  obtain ⟨S₃, S₂, S₁, hS₃, hS₂, hS₁, -, -⟩ := h𝔟.exists_plainChain_supports hK h𝒳 hL hdom hY₁
  obtain ⟨p₃', ep₃⟩ := hup S₃ hS₃ p₃
  obtain ⟨a₃', ea₃⟩ := hup S₃ hS₃ a₃
  obtain ⟨p₂', ep₂⟩ := hup S₂ hS₂ p₂
  obtain ⟨a₂', ea₂⟩ := hup S₂ hS₂ a₂
  obtain ⟨p₁', ep₁⟩ := hup S₁ hS₁ p₁
  obtain ⟨a₁', ea₁⟩ := hup S₁ hS₁ a₁
  -- the chains with the larger radius
  obtain ⟨Zp', hZp'⟩ : ∃ Zp' : ℓ.ChainCentre G, Zp' = { Zp with radius := Kd.Cd * a } := ⟨_, rfl⟩
  obtain ⟨Za', hZa'⟩ : ∃ Za' : ℓ.ChainCentre G, Za' = { Za with radius := Kd.Cd * a } := ⟨_, rfl⟩
  have gp₃ : h𝒳.plainFirst hL 𝔫.toBoundaryParams J Zp' I.config = h𝒳.plainFirst hL 𝔫.toBoundaryParams J Zp I.config := by
    rw [hZp']
    exact ep₃
  have gp₂ : h𝒳.plainSecond hL 𝔫.toBoundaryParams J Zp' I.config = h𝒳.plainSecond hL 𝔫.toBoundaryParams J Zp I.config := by
    unfold AreSmallOld.plainSecond
    rw [gp₃, hZp']
    exact ep₂
  have gp₁ : h𝒳.plainThird hL 𝔫.toBoundaryParams J Zp' I.config = h𝒳.plainThird hL 𝔫.toBoundaryParams J Zp I.config := by
    unfold AreSmallOld.plainThird
    rw [gp₂, hZp']
    exact ep₁
  have ga₃ : h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za' I = h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I := by
    rw [hZa']
    exact ea₃
  have ga₂ : h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za' I = h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I := by
    unfold AreSmallOld.secondConfig
    rw [ga₃, hZa']
    exact ea₂
  have ga₁ : h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za' I = h𝒳.thirdConfig 𝔫.toBoundaryParams hL ℓ.linkSupport J.Y₁ ((C.pi n ℓ.ord_le).unionSites J.Y₂) ((C.pi n ℓ.ord_le).unionSites J.Y₃) Za I := by
    unfold AreSmallOld.thirdConfig
    rw [ga₂, hZa']
    exact ea₁
  have hs : 9 * (A * (ε + A₀ * ε)) ≤ a := by
    rw [hae, show 9 * (A * (ε + A₀ * ε)) = 9 * A * (1 + A₀) * ε by ring]
    exact mul_le_mul_of_nonneg_right hκA hε.le
  have hmain := H₁ hMc ((le_max_left ϱ₁ ϱ₂).trans hϱ) h𝔫 h𝒳 hL hdom hY₁ U Zp' Za' I h₃ h₂ (t := t) (a := a) (η := ε) (η' := A₀ * ε) (s := A * (ε + A₀ * ε)) (θ := θ) (γ := γ) ht (htε.trans haε) ha₁ hε.le (mul_nonneg hA₀ hε.le) le_rfl hs hθ (hθc.trans (min_le_left _ _)) hγ hγq href₃ href₂ href₁
    (by rw [hZp']; exact p₃') (by rw [hZa']; exact a₃') (by rw [gp₃, hZp']; exact p₂') (by rw [ga₃, hZa']; exact a₂') (by rw [gp₂, hZp']; exact p₁') (by rw [ga₂, hZa']; exact a₁') hh₃ hh₂ hV f₃ f₂ f₁
  rw [gp₁, ga₁] at hmain
  exact hmain

end CoreLean.WilsonLoop

end
