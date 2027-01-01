module

public import CoreLean.WilsonLoop.Core.FlowHolomorphicInputs
public import CoreLean.WilsonLoop.Core.OperationFlowBase
public import CoreLean.WilsonLoop.Core.OperationLinkPoint

/-!
# The first two links along a family of arguments of an operation

Core, `prop:membership-operation`, `def:chain-base`(iii), `lem:frame-base`(ii): along the family which joins a pair of an argument to real pairs, the bases, the moves, and the transformations of the bases of both links are holomorphic at the points of the segment and real at the real members near zero, and the pairs near the segment have the properties of the first two links at all parameters of the pieces.

* `OperationSetting.IsLinkFamily`: these properties for one stage.
* `forSmall_argumentLinks`: **they hold for small couplings**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The first two links along a family of pairs** (Core, `prop:membership-operation`, `def:chain-base`(iii)): `W`, `form` are the configurations and the forms of the bases of the pairs `Pz`, `𝔄` are the moves of the pairs over them, `g₀`, `g₂` the transformations of the bases for the two links, and `F₃` the first frames. -/
structure OperationSetting.IsLinkFamily (S : OperationSetting G K T f c ϖ a C n) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (D : S.t.1.label.ChainDomains) (ν : LinkNumbers (N := N)) (m : S.LinkMaps) (b₀ ε t tΛ τ₀ ς : ℝ) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx)
    (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (W : ℂ → Config N C.size) (form 𝔄 : ℂ → Form1 N C.size) (g₀ g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size) : Prop where
  form_eq : ∀ z, form z = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz z).X) (Fz z).base)
  config_eq : ∀ z, W z = expMul (C.spacing 0 : ℂ) (form z) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig
  move_eq : ∀ z, 𝔄 z = logForm (S := C.toScales) (W z) ((Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm)
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ form z μ x) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) (y * Complex.I)) ∧
    ∀ x, AnalyticAt ℂ (fun z ↦ (g₀ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ (g₂ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)
  /-- The pairs near the segment have the properties of the first two links, at all parameters of the pieces. -/
  point : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ u : S.A.TermPiecePoint, u.F = S.firstFrame Yp (Pz z) (Fz z) → u.f = fc → u.frame₃ D = F₃ z →
    ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), S.IsLinkPoint fc D ν m b₀ ε t tΛ τ₀ ς ⟨W z, form z, g₀ z⟩ (g₂ z) (𝔄 z) u s
  /-- The transformations of the bases are near `1`. -/
  gauge_le : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ x, ‖(g₀ z x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀ ∧ ‖(g₂ z x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀
  real : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, form x μ y ∈ G.lie ∧ W x μ y ∈ G.carrier ∧ 𝔄 x μ y ∈ G.lie) ∧ ∀ y, g₀ x y ∈ G.carrier ∧ g₂ x y ∈ G.carrier

/-- The radius of the logarithm enters the numbers of `LocalisedSetting.exists_family_isFlowBase` only. -/
private theorem familyNumbers_eq {r r' : ℝ} (hr : G.IsLogRadius r) (hr' : G.IsLogRadius r') (hG : G.LieInput) (L : ℕ) (h : r' = r) :
    (LocalisedSetting.exists_family_isFlowBase (N := N) hr' hG L).choose = (LocalisedSetting.exists_family_isFlowBase (N := N) hr hG L).choose ∧
      (LocalisedSetting.exists_family_isFlowBase (N := N) hr' hG L).choose_spec.choose = (LocalisedSetting.exists_family_isFlowBase (N := N) hr hG L).choose_spec.choose := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **The first two links along the family of an argument** (Core, `prop:membership-operation`, `def:chain-base`(iii), `lem:frame-base`(ii)): for small couplings the pairs near the segment which joins a pair of an argument to real pairs have the properties of the first two links at every stage, with numbers `t`, `t_Λ`, `τ₀` of the reference field, of the boxes, and of the bases which are below any number chosen before the thresholds, and with a multiple `ς` of `ρ_{0,n}`. The data of the links are holomorphic along the segment, and real at the real members near zero. The gauge field is a base of both links over itself, with the form zero (Core, `lem:layer-base`(i)). -/
theorem forSmall_argumentLinks [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) (b₀ : OperationConstants G B → ℝ) (Cρ : ℝ) :
    ∃ (ν : OperationConstants G B → LinkNumbers (N := N)) (w₀ m₀ : ℕ) (ε₀ ϱ₀ : ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → K.nb.η ≤ ε₀ * K.nb.ε → ϱ₀ ≤ K.nb.ϱ →
      ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 15 * c ≤ K.cb → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ Cρ * T.Cα₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ ∧
          ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz →
          ∃ t tΛ τ₀ : ℝ, (0 ≤ t ∧ t ≤ ϑ K) ∧ 0 ≤ tΛ ∧ (0 < τ₀ ∧ τ₀ ≤ ϑ K) ∧ ∀ D ∈ 𝒟, ∃ m : S.LinkMaps, (m.Zr.radius = B.Kd.Cd * K.nb.ε ∧ m.Zr₂.radius = B.Kd.Cd * K.nb.ε) ∧ S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m ∧
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t ∧
            S.A.h𝒳.IsSecondCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t tΛ ∧
            -- the gauge field is a base of both flows over itself, with the form zero and with transformations in `G`
            (∃ gc₀ gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, gc₀ x ∈ G.carrier ∧ gc₂ x ∈ G.carrier) ∧ (∀ x, ‖(gc₀ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀ ∧ ‖(gc₂ x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ τ₀) ∧
              (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀⟩ ∧
              (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τ₀ ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂⟩) ∧
            ∃ (W : ℂ → Config N C.size) (form 𝔄 : ℂ → Form1 N C.size) (g₀ g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (F₃ : ℂ → ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size),
              S.IsLinkFamily fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) Yp Pz Fz W form 𝔄 g₀ g₂ F₃ := by
  obtain ⟨m₁, ε₁, ν, hε₁, H₁⟩ := forSmall_linkMaps B
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (LocalisedSetting.exists_family_isFlowBase (N := N) B.hr B.hG B.L).choose := ⟨_, rfl⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = (LocalisedSetting.exists_family_isFlowBase (N := N) B.hr B.hG B.L).choose_spec.choose := ⟨_, rfl⟩
  have hc₀' : 0 < c₀ := hc₀ ▸ (LocalisedSetting.exists_family_isFlowBase (N := N) B.hr B.hG B.L).choose_spec.choose_spec.1
  have hK₀' : 1 ≤ K₀ := hK₀ ▸ (LocalisedSetting.exists_family_isFlowBase (N := N) B.hr B.hG B.L).choose_spec.choose_spec.2.1
  have hK₀₀ : 0 < K₀ := one_pos.trans_le hK₀'
  obtain ⟨ϑ', hϑ'⟩ : ∃ ϑ' : OperationConstants G B → ℝ, ϑ' = fun K ↦ min (min (ϑ K) c₀) (min (K.ν.radius / K₀) (ν K.sizeFree).ϑ₁) / (3 * K₀) := ⟨_, rfl⟩
  have hϑ₀' (K : OperationConstants G B) : 0 < ϑ' K := by
    rw [hϑ']
    exact div_pos (lt_min (lt_min (hϑ K) hc₀') (lt_min (div_pos K.hνZ.1 hK₀₀) (ν K.sizeFree).pos.1)) (mul_pos three_pos hK₀₀)
  obtain ⟨m₂, e₂, ε₂, ϱ₀, A, KΛ, hε₂, hA, hKΛ, H₂⟩ := forSmall_linkBases B hϑ₀'
  have hA₀' : 0 < A := one_pos.trans_le hA
  obtain ⟨κ, hκ⟩ : ∃ κ : OperationConstants G B → ℝ → ℝ, κ = fun _ Cb ↦ |B.CR * Cb| + KΛ * |Cb| + 3 * K₀ * (A * (|B.CR * Cb| + 1)) := ⟨_, rfl⟩
  obtain ⟨w₀, m₃, ε₃, e₃, Cr, Cs, hε₃, H₃⟩ := forSmall_linkPoint B hβ hA₀ b₀ ν κ Cρ
  have hd₀ : 0 < (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) := by positivity
  refine ⟨ν, w₀, max (max m₁ m₂) (max m₃ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1)), min (min ε₁ ε₂) (min ε₃ (c₀ / ((|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1)))), ϱ₀, fun K Cb ↦ max e₂ (e₃ K Cb), fun K ↦ max (Cr K) 1, Cs,
    lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (div_pos hc₀' hd₀)), fun K hW hm hε hη hϱ Cb hCb he T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ hρ ↦ ?_⟩
  have hCb₁ : 1 ≤ Cb := (le_max_right _ _).trans hCb
  have hCb₀ : 0 < Cb := one_pos.trans_le hCb₁
  have hε₀ : 0 < K.nb.ε := K.hε.1
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  have hpow : B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L ^ K.eMc := by
    have e₁ : B.Kₘ.R₂ + 1 ≤ B.L ^ B.Kₘ.R₂ := Nat.lt_pow_self ((by norm_num : 1 < 28).trans_le B.hL)
    calc B.L * (B.Kₘ.R₂ + 1) * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ ((le_max_right _ _).trans ((le_max_right _ _).trans hm))
  obtain ⟨cR, hR⟩ := B.href K.eMc hpow
  have hCR : 0 ≤ B.CR := hR.nonneg
  have hMc : B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hm)))
  have hτ : 0 < 1 / (16 * c) := by positivity
  have G₁ := H₁ K ((le_max_left _ _).trans ((le_max_left _ _).trans hm)) (hε.trans ((min_le_left _ _).trans (min_le_left _ _))) Cb hCb₀ T f c ϖ hf hϖ h₁ h₂ h₃
  have G₂ := H₂ K ((le_max_right _ _).trans ((le_max_left _ _).trans hm)) ((le_max_left _ _).trans he) (hε.trans ((min_le_left _ _).trans (min_le_right _ _))) (hη.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hε₀.le)) hϱ Cb hCb₀.le T f c ϖ hf hϖ h₁ h₂ h₃
  have G₃ := H₃ K hW ((le_max_left _ _).trans ((le_max_right _ _).trans hm)) (hε.trans ((min_le_right _ _).trans (min_le_left _ _))) Cb ((le_max_left _ _).trans hCb) ((le_max_right _ _).trans he) T f c ϖ hf hc.le hc' hϖ h₁ h₂ h₃ hρ
  refine ((G₁.and G₂).and (G₃.and (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8))).mono fun a C hall n S ↦ ?_
  obtain ⟨⟨g₁, g₂⟩, g₃, hpos, hsm, -, -, hRw⟩ := hall
  obtain ⟨hς, g₃⟩ := g₃ n S
  refine ⟨hς, fun 𝒟 Yp fc p Pz Fz hArg ↦ ?_⟩
  obtain ⟨ht, hτb, g₂⟩ := g₂ n S 𝒟 Yp fc p Pz Fz hArg
  -- the numbers
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hρ₀ (i : ℕ) : 0 < S.Φ.ρ.ρ₀ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.1 hf₀
  have hρ₁ (i : ℕ) : 0 < S.Φ.ρ.ρ₁ i := by
    rw [S.hρ]
    exact div_pos (hpos (min i C.k) (min_le_right _ _)).2.2.2.2.2 hf₀
  have hρ₀' : S.Φ.ρ.ρ₀ n ≤ 1 / (16 * c) := by
    rw [S.hρ]
    exact (div_le_self (hpos (min n C.k) (min_le_right _ _)).2.2.2.2.1.le hf).trans (hsm (min n C.k) (min_le_right _ _)).2.2.2.1
  have hcρ : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have e₁ : c * S.Φ.ρ.ρ₀ n ≤ c * (1 / (16 * c)) := mul_le_mul_of_nonneg_left hρ₀' hc.le
    have e₂ : c * (1 / (16 * c)) = 1 / 16 := by field_simp
    linarith only [e₁, e₂]
  obtain ⟨t, htd⟩ : ∃ t : ℝ, t = B.CR * (Cb * S.Φ.ρ.ρ₁ n) := ⟨_, rfl⟩
  obtain ⟨tΛ, htΛd⟩ : ∃ tΛ : ℝ, tΛ = KΛ * (B.L : ℝ) ^ K.e * (Cb * S.Φ.ρ.ρ₁ n) := ⟨_, rfl⟩
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = A * (B.CR * (Cb * S.Φ.ρ.ρ₁ n) + S.Φ.ρ.ρ₁ n) := ⟨_, rfl⟩
  have hα₀ : 0 ≤ Cb * S.Φ.ρ.ρ₁ n := mul_nonneg hCb₀.le (hρ₁ n).le
  have ht₀ : 0 ≤ t := htd ▸ mul_nonneg hCR hα₀
  have htΛ₀ : 0 ≤ tΛ := by rw [htΛd]; positivity
  have hρτ : S.Φ.ρ.ρ₁ n ≤ τ := by
    rw [hτd, ← htd]
    exact (le_add_of_nonneg_left ht₀).trans (le_mul_of_one_le_left (add_nonneg ht₀ (hρ₁ n).le) hA)
  have hτ₀ : 0 < τ := (hρ₁ n).trans_le hρτ
  rw [← htd] at ht
  rw [← hτd] at hτb
  have hb : 3 * K₀ * ϑ' K ≤ ϑ K ∧ 3 * K₀ * ϑ' K ≤ c₀ ∧ K₀ * (3 * K₀ * ϑ' K) ≤ K.ν.radius ∧ 3 * K₀ * ϑ' K ≤ (ν K.sizeFree).ϑ₁ := by
    have e₁ : 3 * K₀ * ϑ' K = min (min (ϑ K) c₀) (min (K.ν.radius / K₀) (ν K.sizeFree).ϑ₁) := by
      rw [hϑ']
      exact mul_div_cancel₀ _ (mul_pos three_pos hK₀₀).ne'
    rw [e₁]
    refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    exact (le_div_iff₀' hK₀₀).1 ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hb₁, hb₂, hb₃, hb₄⟩ := hb
  have hϑK : ϑ' K ≤ K₀ * ϑ' K := le_mul_of_one_le_left (hϑ₀' K).le hK₀'
  have ht3 : t ≤ 3 * K₀ * ϑ' K := by linarith only [ht, hϑ₀' K, hϑK]
  have hτ3 : 3 * τ ≤ 3 * K₀ * ϑ' K := by linarith only [hτb, hϑK]
  -- the constant of the bases, which bounds their transformations too
  obtain ⟨τs, hτs⟩ : ∃ τs : ℝ, τs = K₀ * (3 * τ) := ⟨_, rfl⟩
  have hττs : 3 * τ ≤ τs := by
    rw [hτs]
    exact le_mul_of_one_le_left (by linarith only [hτ₀]) hK₀'
  have hτs3 : τs ≤ 3 * K₀ * ϑ' K := by
    have e₁ : K₀ * τ ≤ K₀ * ϑ' K := mul_le_mul_of_nonneg_left hτb hK₀₀.le
    linarith only [e₁, hτs]
  refine ⟨t, tΛ, τs, ⟨ht₀, ht3.trans hb₁⟩, htΛ₀, ⟨by linarith only [hτ₀, hττs], hτs3.trans hb₁⟩, fun D hD ↦ ?_⟩
  -- the numbers relative to `L^eρ₁`
  have hLe : 1 ≤ (B.L : ℝ) ^ K.e := one_le_pow₀ (by exact_mod_cast hL₀)
  have hκ' : κ K.sizeFree Cb = B.CR * Cb + KΛ * Cb + 3 * K₀ * (A * (B.CR * Cb + 1)) := by rw [hκ]; beta_reduce; rw [abs_of_nonneg (mul_nonneg hCR hCb₀.le), abs_of_pos hCb₀]
  have hx₁ : 0 ≤ B.CR * Cb := mul_nonneg hCR hCb₀.le
  have hx₂ : 0 ≤ KΛ * Cb := mul_nonneg hKΛ hCb₀.le
  have hx₃ : 0 ≤ 3 * K₀ * (A * (B.CR * Cb + 1)) := by positivity
  have hLρ : S.Φ.ρ.ρ₁ n ≤ (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n := le_mul_of_one_le_left (hρ₁ n).le hLe
  have hLρ₀ : 0 ≤ (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n := (hρ₁ n).le.trans hLρ
  have hκt : t ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n := by
    calc t = B.CR * Cb * S.Φ.ρ.ρ₁ n := by rw [htd]; ring
      _ ≤ B.CR * Cb * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_left hLρ hx₁
      _ ≤ κ K.sizeFree Cb * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_right (by linarith only [hκ', hx₂, hx₃]) hLρ₀
      _ = _ := by ring
  have hκΛ : tΛ ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n := by
    calc tΛ = KΛ * Cb * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := by rw [htΛd]; ring
      _ ≤ κ K.sizeFree Cb * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_right (by linarith only [hκ', hx₁, hx₃]) hLρ₀
      _ = _ := by ring
  have hκτ : τs ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n := by
    calc τs = 3 * K₀ * (A * (B.CR * Cb + 1)) * S.Φ.ρ.ρ₁ n := by rw [hτs, hτd]; ring
      _ ≤ 3 * K₀ * (A * (B.CR * Cb + 1)) * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_left hLρ hx₃
      _ ≤ κ K.sizeFree Cb * ((B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n) := mul_le_mul_of_nonneg_right (by linarith only [hκ', hx₁, hx₂]) hLρ₀
      _ = _ := by ring
  -- the centres and the maps
  obtain ⟨Zr, Zr₂, ⟨hr₁, hr₂⟩, hZ, hZ₂, hseg, hself₁, hself₂⟩ := g₂ D hD
  rw [← htd] at hZ
  rw [← htd, ← htΛd] at hZ₂
  rw [← hτd] at hself₁ hself₂
  obtain ⟨m, hm₁', hm₂', hlm⟩ := g₁ n S 𝒟 Yp fc hArg.toIsArgumentChain D hD Zr Zr₂ t tΛ hr₁ (ht3.trans hb₄) htΛ₀ hZ hZ₂
  subst hm₁' hm₂'
  refine ⟨m, ⟨hr₁, hr₂⟩, hlm, hZ, hZ₂, ?_⟩
  -- the bases
  obtain ⟨form, hform⟩ : ∃ form : ℂ → Form1 N C.size, form = fun z ↦ Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz z).X) (Fz z).base) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℂ → Config N C.size, W = fun z ↦ expMul (C.spacing 0 : ℂ) (form z) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig := ⟨_, rfl⟩
  obtain ⟨𝔄, h𝔄⟩ : ∃ 𝔄 : ℂ → Form1 N C.size, 𝔄 = fun z ↦ logForm (S := C.toScales) (W z) ((Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm) := ⟨_, rfl⟩
  have hformz (z : ℂ) : form z = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom (Pz z).X) (Fz z).base) := by rw [hform]
  have hWz (z : ℂ) : W z = expMul (C.spacing 0 : ℂ) (form z) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig := by rw [hW]
  have h𝔄z (z : ℂ) : 𝔄 z = logForm (S := C.toScales) (W z) ((Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm) := by rw [h𝔄]
  have hmem {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) := hArg.isMember hc.le hcρ hy
  have hmemz {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) := hArg.eventually_isMember hc hcρ (fun i _ ↦ hρ₀ i) (fun i _ ↦ hρ₁ i) hy
  have hmove {σ : PairSize} {z : ℂ} (h : S.IsMember σ Cb 𝒟 Yp fc (Pz z) (Fz z)) := (h.move_le (W z) (𝔄 z) (by rw [hWz, hformz]) (h𝔄z z)).2.1
  have hforma {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ form z μ x) (y * Complex.I) := by
    by_cases hx : x.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
    · refine ((hArg.analytic y hy).2.2.base μ _ hx).congr (.of_forall fun z ↦ ?_)
      beta_reduce
      rw [hformz, Form1.cast_apply_eq, (hArg.fixed z).2.2.1]
      exact (Form1.restrictOn_apply_of_mem (P := fun w ↦ w ∈ fineSet S.Φ.D₀.toSeqDom p.X) (Fz z).base hx).symm
    · refine (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr (.of_forall fun z ↦ ?_)
      beta_reduce
      rw [hformz, Form1.cast_apply_eq, (hArg.fixed z).2.2.1]
      exact (Form1.restrictOn_apply_of_notMem (P := fun w ↦ w ∈ fineSet S.Φ.D₀.toSeqDom p.X) (Fz z).base hx).symm
  have hWa {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [hWz]
    exact analyticAt_expMul (A := form) (U := fun _ ↦ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (hforma hy μ x) analyticAt_const
  have hUa {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ ((Pz z).Ub.cast S.Φ.D₀.size_eq_N0.symm μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    simp only [Config.cast_apply_eq]
    exact (hArg.analytic y hy).1 μ _
  have h𝔄a {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ : Fin 4) (x : Site C.size) : AnalyticAt ℂ (fun z ↦ 𝔄 z μ x) (y * Complex.I) := by
    simp only [h𝔄z]
    exact analyticAt_logForm (S := C.toScales) (hWa hy μ x) (hUa hy μ x) (hmove (hmem hy) (μ, x)).2.2
  -- the real members
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx₀ : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hreal : ∀ᶠ x : ℝ in 𝓝 0, ∀ μ y, form x μ y ∈ G.lie ∧ W x μ y ∈ G.carrier ∧ 𝔄 x μ y ∈ G.lie := by
    filter_upwards [hArg.real, hx₀.eventually (hmemz h0)] with x hx hxm μ y
    have e₁ : form x μ y ∈ G.lie := by
      by_cases hy : y.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (fineSet S.Φ.D₀.toSeqDom p.X) μ
      · rw [hformz, Form1.cast_apply_eq, (hArg.fixed x).2.2.1]
        exact (Form1.restrictOn_apply_of_mem (P := fun w ↦ w ∈ fineSet S.Φ.D₀.toSeqDom p.X) (Fz x).base hy).symm ▸ hx.2.base μ _ hy
      · rw [hformz, Form1.cast_apply_eq, (hArg.fixed x).2.2.1]
        exact (Form1.restrictOn_apply_of_notMem (P := fun w ↦ w ∈ fineSet S.Φ.D₀.toSeqDom p.X) (Fz x).base hy).symm ▸ G.zero_mem_lie
    have e₂ : W x μ y ∈ G.carrier := by
      rw [hWz]
      exact G.carrier.mul_mem (e₁.2 (C.spacing 0)) (GField.isGField_toConfig _ μ y)
    have e₃ : (Pz x).Ub.cast S.Φ.D₀.size_eq_N0.symm μ y ∈ G.carrier := by
      rw [Config.cast_apply_eq]
      exact (hx.1 μ _).1
    obtain ⟨e₄, -, e₅⟩ := hmove hxm (μ, y)
    refine ⟨e₁, e₂, GaugeGroup.mem_lie_of_mem_lieC_of_conjTranspose_eq e₄ ?_⟩
    have e₆ := isSelfAdjoint_neg_I_smul_logM (G.unitary _ (G.carrier.mul_mem e₃ (G.carrier.inv_mem e₂))) e₅
    have e₇ : 𝔄 x μ y = ((C.spacing 0)⁻¹ : ℝ) • ((-Complex.I) • LogM (((Pz x).Ub.cast S.Φ.D₀.size_eq_N0.symm μ y * (W x μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [h𝔄z, ← Complex.coe_smul, Complex.ofReal_inv]
      rfl
    rw [e₇]
    exact (IsSelfAdjoint.smul (IsSelfAdjoint.all _) e₆)
  -- the domains
  obtain ⟨-, hY₂, hY₃, -, hu₂, -, -⟩ := (S.isPieceGeometry (hRw n hn)).outerStageDomains (D := D) (hArg.stage D hD).1
  have hY₂₀ : D.Y₂.Nonempty := by
    obtain ⟨d, hd⟩ := hArg.nonempty
    obtain ⟨x, hx⟩ : ((C.pi n S.t.1.label.ord_le).unionSites (pieceBase (fun X : S.ξ.treated ↦ X.val) S.A.D)).Nonempty := CubeGrid.unionSites_nonempty.2 ⟨d, subset_pieceBase hd⟩
    have hx₁ : x ∈ S.A.Y₁ := by
      rw [S.hY₁]
      exact CubeGrid.subset_enlargeSites _ 1 _ hx
    exact CubeGrid.unionSites_nonempty.1 ⟨x, hY₂ hx₁⟩
  -- the transformations of the bases
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [huse.cubeTest_eq]; rfl
  have hmT : 2 ≤ C.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  obtain ⟨hnum₁, hnum₂⟩ := familyNumbers_eq (N := N) B.hr S.A.𝔫.cubeTest.hr B.hG B.L hr𝔫
  rw [← hc₀] at hnum₁
  rw [← hK₀] at hnum₂
  have hspec := (LocalisedSetting.exists_family_isFlowBase (N := N) S.A.𝔫.cubeTest.hr B.hG B.L).choose_spec.choose_spec
  rw [hnum₂, hnum₁] at hspec
  obtain ⟨-, -, hfam⟩ := hspec
  have hmin₁ : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D'.MinimiserHyp S.A.𝔫.cubeTest.hr (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).Y S.A.𝔫.cubeTest.hG K.ν.a₀v K.ν.a₁v B.Kₘ.B₃ := by
    rw [K.hν.1, K.hν.2.1]
    exact B.hKₘ.minimiserHyp_firstSetting huse hMc S.A.h𝒳 S.A.hL D.Y₃
  have hmin₂ : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D'.MinimiserHyp S.A.𝔫.cubeTest.hr (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).Y S.A.𝔫.cubeTest.hG K.ν.a₀v K.ν.a₁v B.Kₘ.B₃ := by
    rw [K.hν.1, K.hν.2.1]
    exact B.hKₘ.minimiserHyp_secondSetting huse hMc S.A.h𝒳 S.A.hL S.one_le S.lt hY₂₀ hu₂
  have ha₀ : 0 ≤ K.ν.a₀v := by rw [K.hν.1]; exact B.Kₘ.a₀v_pos.le
  have ha₁ : K.ν.a₀v ≤ c₀ := by
    rw [K.hν.1, hc₀]
    exact B.ha₀''.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεc : |B.Kd.B₆| * (|B.Kd.Cd| * K.nb.ε) ≤ c₀ := by
    have e₁ : (|B.Kd.B₆| + 1) * (|B.Kd.Cd| + 1) * K.nb.ε ≤ c₀ := (mul_le_mul_of_nonneg_left (hε.trans ((min_le_right _ _).trans (min_le_right _ _))) hd₀.le).trans (mul_div_cancel₀ c₀ hd₀.ne').le
    have e₂ : 0 ≤ |B.Kd.B₆| * K.nb.ε := by positivity
    have e₃ : 0 ≤ |B.Kd.Cd| * K.nb.ε := by positivity
    linarith only [e₁, e₂, e₃, hε₀]
  have hbound {Z : MinimiserCentre G C.toScales} (hb : Z.bound = K.ν.bound) (hr : Z.radius = B.Kd.Cd * K.nb.ε) : 0 ≤ Z.bound ∧ Z.bound * Z.radius ≤ c₀ := by
    have e₁ : K.ν.bound = B.Kd.B₆ := K.hKd ▸ K.hνZ.2.2
    have e₂ : 0 ≤ K.ν.bound := K.hν.2.2.2.1
    have e₃ : 0 ≤ B.Kd.B₆ := e₁ ▸ e₂
    have e₄ : 0 ≤ B.Kd.Cd * K.nb.ε := K.hνZ.1.le.trans (K.hKd ▸ K.hνZ.2.1)
    rw [hb, hr, e₁]
    exact ⟨e₃, (mul_le_mul (le_abs_self _) (mul_le_mul_of_nonneg_right (le_abs_self _) hε₀.le) e₄ (abs_nonneg _)).trans hεc⟩
  have hττ : τ < 3 * τ := by linarith only [hτ₀]
  have hana : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun z ↦ form z μ x) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := fun y hy μ x ↦ ⟨hforma hy μ x, hWa hy μ x⟩
  have hseg' : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν
        (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τ ⟨W (y * Complex.I), form (y * Complex.I), g₀⟩) ∧
      ∃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν
        (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τ ⟨W (y * Complex.I), form (y * Complex.I), g₂⟩ := fun y hy ↦ by
    have h := hseg y hy
    rw [← hτd] at h
    rw [hWz, hformz]
    exact h
  obtain ⟨g₀, hg₀, hg₀r⟩ := hfam (S := C.toScales) S.hCL hmT (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) K.ν (B₃ := B.Kₘ.B₃) ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans hmin₁.four_mul_L_le)
    hmin₁.toMinimiserUniquenessHyp hmin₁.hasCollar ha₀ ha₁ hZ.isReferenceField ht₀ (ht3.trans hb₂) hZ.chainStep_eq_one hZ.isReferenceCentre (hbound hZ.isReferenceCentre.bound_eq hr₁).1 (hbound hZ.isReferenceCentre.bound_eq hr₁).2 hτ₀.le hττ (hτ3.trans hb₂) ((mul_le_mul_of_nonneg_left hτ3 hK₀₀.le).trans hb₃)
    (A := form) (W := W) (fun y hy ↦ (hseg' y hy).1) hana (hreal.mono fun x hx b _ ↦ (hx b.1 b.2).1)
  obtain ⟨g₂', hg₂, hg₂r⟩ := hfam (S := C.toScales) S.hCL hmT (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) K.ν (B₃ := B.Kₘ.B₃) ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans hmin₂.four_mul_L_le)
    hmin₂.toMinimiserUniquenessHyp hmin₂.hasCollar ha₀ ha₁ hZ₂.isReferenceField ht₀ (ht3.trans hb₂) (hZ.chainStep_secondSetting_eq_one hY₃) hZ₂.isReferenceCentre (hbound hZ₂.isReferenceCentre.bound_eq hr₂).1 (hbound hZ₂.isReferenceCentre.bound_eq hr₂).2 hτ₀.le hττ (hτ3.trans hb₂) ((mul_le_mul_of_nonneg_left hτ3 hK₀₀.le).trans hb₃)
    (A := form) (W := W) (fun y hy ↦ (hseg' y hy).2) hana (hreal.mono fun x hx b _ ↦ (hx b.1 b.2).1)
  have hup₁ {B' : FlowBase N C.toScales} (h : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr (3 * τ) B') :
      (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τs B' := { h with isBaseRep := h.isBaseRep.mono hττs }
  have hup₂ {B' : FlowBase N C.toScales} (h : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ (3 * τ) B') :
      (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τs B' := { h with isBaseRep := h.isBaseRep.mono hττs }
  -- the first frames
  have hF (z : ℂ) : ∃ F₃ : ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size, S.IsMember .large Cb 𝒟 Yp fc (Pz z) (Fz z) →
      (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τs ⟨W z, form z, g₀ z⟩ →
      (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τs ⟨W z, form z, g₂' z⟩ →
      ∀ u : S.A.TermPiecePoint, u.F = S.firstFrame Yp (Pz z) (Fz z) → u.f = fc → u.frame₃ D = F₃ → ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁),
        S.IsLinkPoint fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τs (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W z, form z, g₀ z⟩ (g₂' z) (𝔄 z) u s := by
    by_cases h₁ : S.IsMember .large Cb 𝒟 Yp fc (Pz z) (Fz z)
    swap
    · exact ⟨fun _ ↦ S.firstFrame Yp (Pz z) (Fz z), fun h ↦ absurd h h₁⟩
    by_cases h₂ : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τs ⟨W z, form z, g₀ z⟩
    swap
    · exact ⟨fun _ ↦ S.firstFrame Yp (Pz z) (Fz z), fun _ h ↦ absurd h h₂⟩
    by_cases h₃ : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τs ⟨W z, form z, g₂' z⟩
    swap
    · exact ⟨fun _ ↦ S.firstFrame Yp (Pz z) (Fz z), fun _ _ h ↦ absurd h h₃⟩
    obtain ⟨F₃, h⟩ := g₃ 𝒟 Yp fc .large (Pz z) (Fz z) h₁ D hD t tΛ τs hκt htΛ₀ hκΛ (by linarith only [hρτ, hττs]) hκτ m hlm hZ (W z) (form z) (𝔄 z) (g₀ z) (g₂' z) (hformz z) (hWz z) (h𝔄z z) h₂ h₃
    exact ⟨F₃, fun _ _ _ ↦ h⟩
  choose F₃ hF₃ using hF
  -- the gauge field over itself
  have h00 : ((0 : ℝ) : ℂ) * Complex.I = ((0 : ℝ) : ℂ) := by rw [Complex.ofReal_zero, zero_mul]
  obtain ⟨gc₀, hgc₀, hgc₀r⟩ := hfam (S := C.toScales) S.hCL hmT (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)) K.ν (B₃ := B.Kₘ.B₃) ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans hmin₁.four_mul_L_le)
    hmin₁.toMinimiserUniquenessHyp hmin₁.hasCollar ha₀ ha₁ hZ.isReferenceField ht₀ (ht3.trans hb₂) hZ.chainStep_eq_one hZ.isReferenceCentre (hbound hZ.isReferenceCentre.bound_eq hr₁).1 (hbound hZ.isReferenceCentre.bound_eq hr₁).2 hτ₀.le hττ (hτ3.trans hb₂) ((mul_le_mul_of_nonneg_left hτ3 hK₀₀.le).trans hb₃)
    (A := fun _ ↦ 0) (W := fun _ ↦ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (fun _ _ ↦ hself₁) (fun _ _ _ _ ↦ ⟨analyticAt_const, analyticAt_const⟩) (.of_forall fun _ _ _ ↦ G.zero_mem_lie)
  obtain ⟨gc₂, hgc₂, hgc₂r⟩ := hfam (S := C.toScales) S.hCL hmT (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)) K.ν (B₃ := B.Kₘ.B₃) ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans hmin₂.four_mul_L_le)
    hmin₂.toMinimiserUniquenessHyp hmin₂.hasCollar ha₀ ha₁ hZ₂.isReferenceField ht₀ (ht3.trans hb₂) (hZ.chainStep_secondSetting_eq_one hY₃) hZ₂.isReferenceCentre (hbound hZ₂.isReferenceCentre.bound_eq hr₂).1 (hbound hZ₂.isReferenceCentre.bound_eq hr₂).2 hτ₀.le hττ (hτ3.trans hb₂) ((mul_le_mul_of_nonneg_left hτ3 hK₀₀.le).trans hb₃)
    (A := fun _ ↦ 0) (W := fun _ ↦ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig) (fun _ _ ↦ hself₂) (fun _ _ _ _ ↦ ⟨analyticAt_const, analyticAt_const⟩) (.of_forall fun _ _ _ ↦ G.zero_mem_lie)
  have e₀ : (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr (3 * τ) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₀ ((0 : ℝ) : ℂ)⟩ ∧ ∀ x, ‖(gc₀ ((0 : ℝ) : ℂ) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K₀ * (3 * τ) := by
    have h := (hgc₀ 0 h0).2.self_of_nhds
    rwa [h00] at h
  have e₂ : (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase B.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ (3 * τ) ⟨(S.A.centre.chainOf S.ξ.treated fc).base.toConfig, 0, gc₂ ((0 : ℝ) : ℂ)⟩ ∧ ∀ x, ‖(gc₂ ((0 : ℝ) : ℂ) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ K₀ * (3 * τ) := by
    have h := (hgc₂ 0 h0).2.self_of_nhds
    rwa [h00] at h
  refine ⟨⟨gc₀ ((0 : ℝ) : ℂ), gc₂ ((0 : ℝ) : ℂ), fun x ↦ ⟨hgc₀r.self_of_nhds x, hgc₂r.self_of_nhds x⟩, fun x ↦ ⟨(e₀.2 x).trans_eq hτs.symm, (e₂.2 x).trans_eq hτs.symm⟩, hup₁ e₀.1, hup₂ e₂.1⟩, ?_⟩
  refine ⟨W, form, 𝔄, g₀, g₂', F₃, hformz, hWz, h𝔄z, fun y hy ↦ ⟨fun μ x ↦ ⟨hforma hy μ x, hWa hy μ x, h𝔄a hy μ x⟩, fun x ↦ ⟨(hg₀ y hy).1 x, (hg₂ y hy).1 x⟩⟩, fun y hy ↦ ?_, fun y hy ↦ ?_, ?_⟩
  · filter_upwards [hmemz hy, (hg₀ y hy).2, (hg₂ y hy).2] with z e₁ e₂ e₃
    exact hF₃ z e₁ (hup₁ e₂.1) (hup₂ e₃.1)
  · filter_upwards [(hg₀ y hy).2, (hg₂ y hy).2] with z e₂ e₃ x
    exact ⟨(e₂.2 x).trans_eq hτs.symm, (e₃.2 x).trans_eq hτs.symm⟩
  · filter_upwards [hreal, hg₀r, hg₂r] with x e₁ e₂ e₃
    exact ⟨e₁, fun y ↦ ⟨e₂ y, e₃ y⟩⟩

end CoreLean.WilsonLoop

end

end
