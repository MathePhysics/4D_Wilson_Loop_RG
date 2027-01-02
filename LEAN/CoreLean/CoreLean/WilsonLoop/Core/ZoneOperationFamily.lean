module

public import CoreLean.WilsonLoop.Core.AnchoredFamily
public import CoreLean.WilsonLoop.Core.ChainJoined
public import CoreLean.WilsonLoop.Core.OperationLinkData
public import CoreLean.WilsonLoop.Core.OuterOperationFamily
public import CoreLean.WilsonLoop.Core.ZoneOperationParts
public import CoreLean.WilsonLoop.Core.OperationInner
public import CoreLean.WilsonLoop.Core.OperationZone

/-!
# The third configuration of an operation as one family

Core, `prop:third-pair`, `prop:membership-operation`, `prop:chain-membership`(iii).

* `forSmall_thirdFamily`: for small couplings the third configuration along the points of the chain of an operation is, on the reading set of the old terms, one holomorphic family over one gauge field, which satisfies the conditions
  of the pairs with three quarters of the room, in a gauge which is trivial at the anchors. The proof composes the parts of `ZoneOperationParts` and changes the gauge near the anchors by `forSmall_anchoredFamily`.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The third configuration of an operation as one family** (Core, `prop:third-pair`, `prop:membership-operation`, `prop:chain-membership`(iii)): there are a gauge field `U`, which is critical and regular on the reading set, a
holomorphic family `W`, `F` over `U`, and a transformation `w`, such that `W` is the transform of the third configuration by `w` on the reading set along the segment. The family has the explicit conditions and the Hölder bound with the
radii `ρ.narrow (3/4)`, and the condition on a base for the scale `n` of the old label. The transformation is close to the gauge of the argument, and it is `1` up to the radius of the anchors at the anchors of the relic regions. -/
theorem forSmall_thirdFamily (B : OperationBase G) {κr : OperationConstants G B → ℝ} (hκr : ∀ K, 0 < κr K) (hκrb : OperationConstants.IsBoundaryFree κr) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K T _ _ ϖ _ C _} S ↦ T.Cα₁ ≤ K.Cρ * T.Cα₀ → 32 * K.CJ * ϖ ≤ 1 → S.HasFirstCentre S.D (ϑc K) → S.HasCentreComponents → S.HasThirdField →
    ∀ (Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))) (Y : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT))), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) → Y = C.toScales.toTorus (S.A.readSites ∩ S.ℓ.support) →
    ∃ (U : Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (W : ℂ → Config N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)) (F : ℂ → BaseForms N S.Φ.D₀.toSeqDom) (w : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
      -- the gauge field
      selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom S.n Ω Y U ∈ criticalRoots S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.αr S.Φ.bases ∧
      IsLayerRegular S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.ρ.Kreg (fun i ↦ S.Φ.ρ.factor .large S.n i * S.Φ.ρ.reg i) (selfRoot S.Φ.c.hG S.Φ.D₀.toSeqDom S.n Ω Y U).P ∧
      (∀ j ≤ S.n, ∀ Z ⊆ WalkFamilies.latSupport S.Φ.D₀.toSeqDom (Site.cast S.Φ.D₀.size_eq_N0 '' (S.ℓ.supportPlus : Set (Site C.size))),
        IsRegularIn S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.τr j (fun l ↦ C.toScales.toTorus (S.ℓ.Ω l)) Z S.p.U → IsRegularIn S.Φ.c.hG S.Φ.D₀.toSeqDom S.Φ.τr j (fun l ↦ C.toScales.toTorus (S.ℓ.Ω l)) Z U) ∧
      -- the family
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧ FormsAnalyticAt (S := S.Φ.D₀.toSeqDom) Y F (y * Complex.I) ∧
        ∀ x, AnalyticAt ℂ (fun z ↦ (w z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, (∀ μ b, W x μ b ∈ G.carrier) ∧ FormsReal (S := S.Φ.D₀.toSeqDom) G Y (F x) ∧ ∀ b, w x b ∈ G.carrier) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (S.A.readSites ∩ S.ℓ.support) ((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm) ((S.config (y * Complex.I)).gauge (w (y * Complex.I))) ∧
        ExplicitConditions S.Φ.D₀.toSeqDom G S.Φ.Q₀.βd Ω S.n Y ((S.Φ.ρ.narrow (3 / 4)).factor .large S.n) (S.Φ.ρ.narrow (3 / 4)).ρ₀ (S.Φ.ρ.narrow (3 / 4)).ρ₁ S.Φ.ρ.CJ (W (y * Complex.I)) (current (aC S.Φ.D₀.toSeqDom) S.Φ.c.hG (W (y * Complex.I)))
          U (F (y * Complex.I)).A (F (y * Complex.I)).K (F (y * Complex.I)).ψ (F (y * Complex.I)).p ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n Y (fun i ↦ (S.Φ.ρ.narrow (3 / 4)).factor .large S.n i * (S.Φ.ρ.narrow (3 / 4)).ρ₁ i) U (F (y * Complex.I)).A ∧
        S.Φ.bases.holds S.n Ω Y U (W (y * Complex.I)) ∧
        -- the condition on a base for nearby parameters and members, in the same gauge
        ∀ᶠ q : (Fin 3 → (C.pi S.n S.ℓ.ord_le).Idx → ℂ) × ℂ in 𝓝 (S.s, (y : ℂ) * Complex.I),
          ∀ t : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ S.A.readSites ∩ S.ℓ.support, t x = w q.2 x) → S.Φ.bases.holds S.n Ω Y U ((((S.v q.2).pieceThird S.D (pieceParameterLine q.1 q.2)).gauge t).cast S.Φ.D₀.size_eq_N0)) ∧
      -- the transformation
      ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.A.readSites ∩ S.ℓ.support, S.IsNearArgument (κr K) (y * Complex.I) x (w (y * Complex.I) x) := by
  obtain ⟨κ, hκ, hκb, hzone⟩ := forSmall_zone B
  -- the change of gauge at the anchors, and the closeness which it needs
  obtain ⟨κs, hκs, hκsb, hanchored⟩ := forSmall_anchoredFamily B hκr hκrb
  obtain ⟨κg, hκg⟩ : ∃ κg : OperationConstants G B → ℝ, ∀ K, κg K = min (κs K / 128) (min (1 / 64) (B.r / 8)) := ⟨_, fun _ ↦ rfl⟩
  have hκgb : OperationConstants.IsBoundaryFree κg := fun K ↦ by rw [hκg, hκg, hκsb K]
  have hκg₀ (K : OperationConstants G B) : 0 < κg K := by
    rw [hκg]
    exact lt_min (div_pos (hκs K) (by norm_num)) (lt_min (by norm_num) (div_pos B.hr.pos (by norm_num)))
  obtain ⟨ϑc, hϑc, houter⟩ := forSmall_outerFamily B (κ := fun K ↦ κ K / 8) (κr := κg) (fun K ↦ div_pos (hκ K).1 (by norm_num)) (fun K ↦ congrArg (fun v : ℝ ↦ v / 8) (hκb K)) hκg₀ hκgb
  obtain ⟨ϑr, hϑr, hread⟩ := forSmall_readingField B
  refine ⟨fun K ↦ min (ϑc K) (ϑr K), fun K ↦ lt_min (hϑc K) (hϑr K), ((((forSmall_linkData B).and hzone).and ((forSmall_innerFamily B (fun K ↦ (hκ K).1) hκg₀).and houter)).and (((forSmall_readingRegular B).and hread).and hanchored)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hdat, hzon⟩, ⟨hinn, hout⟩⟩, ⟨⟨hrin, hrea⟩, hanch⟩⟩ hCρ hϖ hfirst₀ hcomp hthird Ω Y hΩ hY
  have hfirst : S.HasFirstCentre S.D (ϑc K) := hfirst₀.mono (min_le_left _ _)
  have hdat := hdat hthird
  have hout := hout hfirst hcomp hthird
  have hinn := hinn hcomp hthird
  obtain ⟨hroom, hread, hN, hd, hfit, hM, hϱ, hCd, ⟨heM₁, V, hV⟩, hreg, hcen, hmove⟩ := hdat
  obtain ⟨P, w, θb, Kν, s, M, roomE, scale, T₁, T₂, T', hP, ⟨Bs⟩, hnum, ⟨hOs, hT₁, hT₂, hT', hE, hEc, hcov⟩, hfar, hsh, hne, hin, hlz, hroomE, hlay⟩ := hzon hCρ hϖ
  obtain ⟨F, k, hFr, hF⟩ := hinn
  obtain ⟨W, F₀, u, k₂, g, v, 𝔥, p, m, l, m₂, l₂, r₀, r₁, v₀, m', l', hWa, hWr, hW, ⟨hUr, hU₁, hg, hHr, hHe, hHp⟩, ⟨hq₁, hq₂⟩, hl, hl₁, hl₂, hl₃, ⟨hv₀, hl', hm', hr₀, hr₁, hr₀', hr₁', hvl⟩, hgv, hku, hun⟩ :=
    hout Ω T₁ T₂ T' hΩ hT₁ hT₂ hT' hfar hsh hne _ _ _ rfl rfl rfl
  have hrin := hrin hcomp hthird Ω hΩ
  obtain ⟨U, hUe, hUl, hUl', hUτ⟩ := hrea (hfirst₀.mono (min_le_right _ _)) hcomp hthird Ω Y hΩ hY
  have hsm : S.small (κ K / 8) = S.small (κ K) / 8 := by
    change κ K / 8 * S.radii.ρ₁ S.old = κ K * S.radii.ρ₁ S.old / 8
    ring
  have hqs : S.small (κ K / 8) ≤ S.small (κ K) := by
    have h : 0 ≤ S.small (κ K) := mul_nonneg (hκ K).1.le ((S.hΦ.valid.narrow (σ := 1 / 2) (by rw [S.hρ]; change (0 : ℝ) < 1 / 8; norm_num) (by norm_num) (by norm_num)).ρ₁_nonneg _)
    rw [hsm]
    linarith only [h]
  have hβ₀ : 0 < S.Φ.ρ.β := by
    rw [S.hρ]
    change (0 : ℝ) < 1 / 8
    norm_num
  have hLs : S.Φ.D₀.toSeqDom.L = C.L := rfl
  have hv₀' : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  have hv : S.radii.IsValid N S.Φ.D₀.toSeqDom.L := hv₀'.narrow hβ₀ (by norm_num) (by norm_num)
  have hv₂ : (S.radii.narrow (1 / 2)).IsValid N S.Φ.D₀.toSeqDom.L := hv.narrow hβ₀ (by norm_num) (by norm_num)
  have hβ : S.Φ.Q₀.βd ∈ Set.Icc 0 1 := hP.exponent ▸ P.exponent
  have hβm : 0 ≤ S.βm ∧ S.βm ≤ 1 := by
    change 0 ≤ (1 + S.Φ.Q₀.βd) / 2 ∧ (1 + S.Φ.Q₀.βd) / 2 ≤ 1
    constructor
    · linarith only [hβ.1]
    · linarith only [hβ.2]
  have hOu : S.A.outerReadingSet ∪ T' = S.A.outerReadingSet := Finset.union_eq_left.2 hT'
  have hsub : C.toScales.toTorus T' ⊆ C.toScales.toTorus S.A.outerReadingSet := C.toScales.toTorus_mono hT'
  have small (i : ℕ) (hi : i ≤ S.n) : Real.sqrt N * ((S.radii.narrow (1 / 2)).factor .large S.n i * (S.radii.narrow (1 / 2)).ρ₀ i) ≤ 1 / 512 ∧ (S.radii.narrow (1 / 2)).factor .large S.n i * (S.radii.narrow (1 / 2)).ρ₁ i ≤ 1 / 64 := by
    have h₁ : (S.radii.narrow (1 / 2)).factor .large S.n i ≤ 1 := (hv₂.factor_mem (S := S.Φ.D₀.toSeqDom) .large hi).2
    have h₂ : 0 ≤ (S.radii.narrow (1 / 2)).ρ₀ i := hv₂.ρ₀_nonneg i
    have h₃ : 0 ≤ (S.radii.narrow (1 / 2)).ρ₁ i := hv₂.ρ₁_nonneg i
    have h₄ : (784 : ℝ) ≤ (S.Φ.D₀.toSeqDom.L : ℝ) ^ 2 := by
      have h : (28 : ℝ) ≤ (C.L : ℝ) := by exact_mod_cast S.A.hL
      calc (784 : ℝ) = 28 ^ 2 := by norm_num
        _ ≤ (C.L : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
    have h₅ : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    have h₆ : (S.radii.narrow (1 / 2)).ρ₀ i + (S.radii.narrow (1 / 2)).ρ₁ i ≤ 1 / (512 * Real.sqrt N) :=
      (le_mul_of_one_le_left (add_nonneg h₂ h₃) (by linarith only [h₄])).trans (hv₂.small i)
    have h₇ : (512 * Real.sqrt N) * ((S.radii.narrow (1 / 2)).ρ₀ i + (S.radii.narrow (1 / 2)).ρ₁ i) ≤ 1 := by
      have h := (le_div_iff₀ (show (0 : ℝ) < 512 * Real.sqrt N by linarith only [h₅])).1 h₆
      linarith only [h]
    have h₈ : 0 ≤ Real.sqrt N * (S.radii.narrow (1 / 2)).ρ₀ i := mul_nonneg (Real.sqrt_nonneg _) h₂
    have h₉ : (S.radii.narrow (1 / 2)).ρ₁ i ≤ Real.sqrt N * (S.radii.narrow (1 / 2)).ρ₁ i := le_mul_of_one_le_left h₃ h₅
    constructor
    · refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₂ h₁) (Real.sqrt_nonneg _)).trans ?_
      linarith only [h₇, h₈, h₉, h₃]
    · refine (mul_le_of_le_one_left h₃ h₁).trans ?_
      linarith only [h₇, h₈, h₉, h₃]
  have room (i : ℕ) : zoneReserve S.radii S.n i ≤ 1 / 8 := by
    have h₁ : S.radii.room ≤ S.radii.β * S.radii.θ / 2 := min_le_left _ _
    have h₂ : S.radii.β * S.radii.θ ≤ S.radii.β := mul_le_of_le_one_right hv.β_nonneg hv.lt_one.le
    have h₃ : S.radii.room * 2⁻¹ ^ (S.n - i) ≤ S.radii.room := mul_le_of_le_one_right hv.room_nonneg (pow_le_one₀ (by norm_num) (by norm_num))
    unfold zoneReserve
    linarith only [h₁, h₂, h₃, hv.β_le]
  -- the family over the real centre outside the old region
  obtain ⟨A, E, ho, hH, hao, hro⟩ : ∃ (A : ℂ → Form1 N C.size) (E : ℂ → SecondEntryForms N C.size),
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Holds P.O P.dO (((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧
        P.Holds P.E P.dOZ (((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm).gauge g) (A (y * Complex.I)) (E (y * Complex.I)) ∧ ∀ x ∈ P.E, unitNorm P.U (A (y * Complex.I)) (C.spacing P.h) x ≤ 2 * S.small (κ K)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n (C.toScales.toTorus P.O) (fun i ↦ S.radii.factor .large S.n i * S.radii.ρ₁ i) (P.U.cast S.Φ.D₀.size_eq_N0) (Form1.cast S.Φ.D₀.size_eq_N0 (A (y * Complex.I))) ∧
        HasHolderBound S.Φ.D₀.toSeqDom S.βm Ω S.n (C.toScales.toTorus P.E) (fun i ↦ (S.radii.factor .large S.n i - roomE i) * S.radii.ρ₁ i) (P.U.cast S.Φ.D₀.size_eq_N0) (Form1.cast S.Φ.D₀.size_eq_N0 (A (y * Complex.I)))) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ μ x, AnalyticAt ℂ (fun z ↦ (((W z).cast S.Φ.D₀.size_eq_N0.symm).gauge g μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
        (∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z b.1 b.2) (y * Complex.I)) ∧ SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (E z).offDiag) (y * Complex.I)) ∧
      ∀ᶠ x : ℝ in 𝓝 0, LatticeKappa.IsGField G (((W x).cast S.Φ.D₀.size_eq_N0.symm).gauge g) ∧ (∀ b ∈ bondsIn P.O, A x b.1 b.2 ∈ G.lie) ∧ (E x).offDiag.IsRealOn G P.O := by
    have outer := hP.centreOuterInputs (D₀ := S.Φ.D₀) (D := S.common) (σ := 1 / 2) (β' := S.βm) (m := m) (l := l) (m₂ := m₂) (l₂ := l₂) (room := zoneReserve S.radii S.n) (roomE := roomE) (T := S.A.outerReadingSet) (T₁ := T₁) (T₂ := T₂) (T' := T')
      (Ω := Ω) (U := S.field) (𝔥 := 𝔥) (p := p) (g := g) (r₀ := r₀) (r₁ := r₁) (m' := m') (v := v₀) (l' := l') (W := W) (F := F₀)
      S.hΦ.complex hv hβ₀ hq₁ hq₂ (fun i _ ↦ ⟨le_rfl, room i⟩) S.lt.le hΩ rfl rfl rfl rfl rfl hT₁ hT₂ hcov hβm.2 hβm.1 (fun i hi ↦ (small i hi).1) (fun i hi ↦ (small i hi).2) hUr hU₁ hg
      (by rw [hOu]; exact hHr) (by rw [hOu]; exact hHe) (by rw [hOu]; exact hHp) (fun x hx i hi ↦ hl x hx i hi) (fun x hx i hi ↦ (hl₁ x hx i hi).2) (fun x hx i hi ↦ (hl₂ x hx i hi).2)
      (fun x hx i hi ↦ (hl₁ x hx i hi).1) (fun x hx i hi ↦ (hl₂ x hx i hi).1) hv₀ hl' hm' (hr₀.trans hqs) (hr₁.trans hqs) hr₀' hr₁' (fun x hx ↦ ⟨(hl₃ x hx).1, (hl₃ x hx).2.2⟩) hOs hE hEc hlz (fun x hx ↦ (hl₃ x hx).2.1)
      (fun i hi hne ↦ hvl.trans (hqs.trans (hroomE i hi hne))) (fun y hy ↦ (hWa y hy).1) (fun y hy ↦ ⟨(hWa y hy).2.1, (hWa y hy).2.1.mono_set hsub⟩) (hWr.mono fun _ hx ↦ ⟨hx.1, hx.2.1, hx.2.1.mono_set hsub⟩)
      (fun y hy ↦ (hW y hy).2.1) (fun y hy ↦ (hW y hy).2.2.1) (fun y hy ↦ (hW y hy).2.2.2.1) (fun y hy ↦ (hW y hy).2.2.2.2.1) (fun y hy ↦ (hW y hy).2.2.2.2.2.1) (fun y hy ↦ (hW y hy).2.2.2.2.2.2.1)
      (fun y hy ↦ (hW y hy).2.2.2.2.2.2.2)
    let F' : ℂ → BaseForms N S.Φ.D₀.toSeqDom := fun z ↦ (F₀ z).thirdChanged (S.field.cast S.Φ.D₀.size_eq_N0) ((S.link.field.toConfig.gauge g⁻¹).cast S.Φ.D₀.size_eq_N0) (Form1.cast S.Φ.D₀.size_eq_N0 𝔥)
      (fun x ↦ g (Site.cast S.Φ.D₀.size_eq_N0.symm x))
    exact ⟨fun z ↦ Form1.cast S.Φ.D₀.size_eq_N0.symm (F' z).A,
      fun z ↦ (⟨(F' z).K, (F' z).ψ, (F' z).p⟩ : SecondEntryForms N (SequenceAverages.N0 S.Φ.D₀.toSeqDom)).cast S.Φ.D₀.size_eq_N0.symm, outer⟩
  have hinB : P.I ∪ P.E ⊆ S.near := fun x hx ↦ (mem_bondsIn.1 (hin x hx 0)).1
  have hIs : P.I ⊆ S.near ∩ S.A.readingNbhd := fun x hx ↦ Finset.mem_inter.2 ⟨hinB (Finset.mem_union_left _ hx), (Finset.mem_inter.1 (hP.inner hx)).1⟩
  have hreg' : IsRegularData S.Φ.c.hr S.seq V.sites S.link.data S.Φ.nb.ε := by rw [hV]; exact hreg
  have hcen' : S.seq.IsCentreAt S.Φ.c.hr P.lie V.sites S.Φ.c.minimiser.a₀v S.Φ.c.minimiser.a₁v S.Φ.nb.Kd S.Φ.nb.ε S.link.data S.link := by rw [hV]; exact hcen
  have hmove' (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (i : ℕ) (hi : i ≤ C.k) : G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi V.sites) (S.link.data.toComplex i) S.Φ.nb.η (S.data (y * Complex.I) i) := by
    rw [hV]
    exact (hmove y hy).self_of_nhds i hi
  have hconf (z : ℂ) : S.config z = S.seq.centredMinimiser P.lie V.sites S.link (S.data z) := by
    rw [hV]
    exact S.config_eq z
  have hK₀ : S.Φ.c.minimiser.IsMinimalOrbit S.Φ.c.hr P.lie := S.hmin.isMinimalOrbit (hr := B.hr) (hG := B.hG) B.hKₘ
  have hε₀ : 0 ≤ S.Φ.nb.ε := by rw [S.hnb]; exact K.hε.1.le
  have hη₀ : 0 ≤ S.Φ.nb.η := by rw [S.hnb]; exact K.hη.le
  have hc₀ : P.U = S.link.field.toConfig := hP.centre
  have hi (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : S.seq.IsCurrentMove P.lie S.near P.U (fun x ↦ S.small (κ K) * oldLayerDecay C.L S.old (S.seq.toDomSeq.sc x)) (F (y * Complex.I)) (k (y * Complex.I)) (S.config (y * Complex.I)) := by
    rw [hc₀]
    exact (hF y hy).2.2.1
  have hcube (x : Site C.size) (hx : x ∈ P.X) (hx' : x ∈ P.I ∪ P.E) : S.seq.unitCube x ⊆ S.sites := by
    have hD₁ : S.D.Y₁ = S.A.Y₁ := (S.hv.geometry.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1).1
    have hxs : x ∈ S.ℓ.support := (Finset.mem_inter.1 (hP.domain ▸ hx)).2
    have hxn : x ∈ S.A.readingNbhd := by
      rcases Finset.mem_union.1 hx' with h | h
      · exact (Finset.mem_inter.1 (hP.inner h)).1
      · exact (Finset.mem_sdiff.1 (hP.outer ▸ (Finset.mem_inter.1 (hP.transition ▸ h)).1)).1
    have h : (S.ℓ.labelSeqOn S.A.𝔫.toBoundaryParams S.A.Y₁).unitCube x ⊆ S.A.Y₁ ∩ S.ℓ.linkSupport := S.hv.geometry.unitCube_subset_sites hxn hxs
    rwa [← hD₁] at h
  have hlink (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (i : ℕ) (hij : i ≤ P.j) (x : Site C.size) (hx : x ∈ layerOf P.Ω P.j P.X i) (hx' : x ∈ P.I ∪ P.E) :
      IsLinkBound P.U (C.spacing i) i S.βm x (F (y * Complex.I)) (roomE i / 2 * S.radii.ρ₁ i) := by
    rw [hc₀]
    exact (((hF y hy).2.2.2.1 x (hinB hx') (hcube x (layerOf_subset P.Ω P.j P.X i hx) hx')).smallerUnit hβm.1 (hlay i hij x hx hx').1).mono (hlay i hij x hx hx').2
  simp only [hsm] at hgv hku
  have fam := ZoneSetup.IsThirdZone.zoneReadFamily (hϱ := B.hr) (N := N) (G := G) (C := C) (D₀ := S.Φ.D₀) (P := P) (n := S.n) (w := w) (h := S.old) (ρ := S.radii) (θb := θb) (K := Kν) (b := S.small (κ K)) (q := S.small (κ K)) (s := s) (β := S.Φ.Q₀.βd)
    (M := M) (a := 8 * κ K) (p := fun x ↦ if x ∈ T' then S.small (κ K) / 8 else κ K / 8) (d := fun x ↦ if x ∈ T' then S.small (κ K) / 8 else κ K / 8) (room := roomE) (scale := scale) (W := S.nbhd) (X := S.A.readSites) (Y := S.D.Y₁) (Y' := S.A.readingNbhd) (T := S.near)
    (U := U) (hr := S.Φ.c.hr) (L := C.L) (K₀ := S.Φ.c.minimiser) (nb := S.Φ.nb) (ℓ := S.ℓ) (𝔟 := S.A.𝔫.toBoundaryParams) (Z := S.link) hP Bs hv hN (Ω := Ω) (J := Y) hΩ hY rfl rfl rfl hread hd S.moved hK₀ hfit hM hϱ V hV hreg' hcen' hε₀ hCd hη₀
    hUe hUl' (hrin P.I _ rfl hIs) hnum (V := fun z ↦ (W z).cast S.Φ.D₀.size_eq_N0.symm) (c := S.config) (A := A) (E := E) (F := F) (k := k) (g := g) (v := v) (data := S.data) (u := u) (k₂ := k₂) hconf hmove' hin hi hlink ho hH (fun y hy ↦ (hW y hy).1.mono hOs) hg
    (fun x hx ↦ hgv x (hOs hx)) (fun y hy x hx ↦ (hku y hy x (hOs hx)).1) (fun y hy x hx ↦ (hku y hy x (hOs hx)).2) (fun y hy ↦ ⟨(hF y hy).1, (hF y hy).2.1⟩)
    (fun y hy ↦ ⟨(hao y hy).1, (hao y hy).2.1, (hao y hy).2.2, fun x hx ↦ (hWa y hy).2.2 x (hOs hx)⟩) hFr ((hro.and hWr).mono fun _ hx ↦ ⟨hx.1.1, hx.1.2.1, hx.1.2.2, fun y hy ↦ hx.2.2.2 y (hOs hy)⟩) S.Φ.αr
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆, f₇, f₈, f₉, f₁₀, f₁₂, f₁₁⟩ := fam
  have hbase (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := (continuous_snd.tendsto (S.s, (y : ℂ) * Complex.I)).eventually (f₁₁ y hy)
  have hηe : S.Φ.nb.η = K.nb.η := by rw [S.hnb]
  -- the transformation is close to the gauge of the argument, in the radii of the site
  have hnsite (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) (hx : x ∈ S.A.readSites ∩ S.ℓ.support) : S.IsNearSite (κs K) (y * Complex.I) x (Bs.setup.readingGauge (P.thirdPairValues ((W (y * Complex.I)).cast S.Φ.D₀.size_eq_N0.symm) (A (y * Complex.I)) (F (y * Complex.I)) (E (y * Complex.I)) (k (y * Complex.I)) (u (y * Complex.I)) g) (k (y * Complex.I)) (u (y * Complex.I)) g x) := by
    obtain ⟨⟨hr₀, hr₁⟩, hs₀, hs₁⟩ := hroom x
    have hin' (h : x ∈ P.I ∪ P.E) : S.IsNearSite (κg K) (y * Complex.I) x (k (y * Complex.I) x)⁻¹ := (hF y hy).2.2.2.2 x (hinB h)
    have hout' (h : x ∈ P.O) : S.IsNearSite (κg K) (y * Complex.I) x (g x * (u (y * Complex.I) x)⁻¹) := hun y hy x (hOs h)
    have num {q : ℝ} (hq₀ : 0 < q) (hq₁ : q ≤ 1) : κg K * q ≤ 1 / 64 ∧ 8 * (κg K * q) ≤ B.r ∧ 128 * (κg K * q) ≤ κs K * q := by
      have h₁ : κg K * q ≤ κg K := mul_le_of_le_one_right (hκg₀ K).le hq₁
      have h₂ : κg K ≤ 1 / 64 := (hκg K).trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have h₃ : κg K ≤ B.r / 8 := (hκg K).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have h₄ : κg K * q ≤ κs K / 128 * q := mul_le_mul_of_nonneg_right ((hκg K).trans_le (min_le_left _ _)) hq₀.le
      exact ⟨h₁.trans h₂, by linarith only [h₁, h₃], by linarith only [h₄]⟩
    obtain ⟨l₁, l₂, l₃⟩ := num hr₀ hr₁
    obtain ⟨s₁, s₂, s₃⟩ := num hs₀ hs₁
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun o ho hx' ↦ ?_⟩
    · exact ((f₁₂ y hy x hx _ s₁ s₂).1 _ (fun h' ↦ (hin' h').outer h) fun h' ↦ (hout' h').outer h).mono s₃
    · have h' := (f₁₂ y hy x hx _ l₁ l₂).1 1 (fun h' ↦ by rw [mul_one]; exact (hin' h').inner h) fun h' ↦ by rw [mul_one]; exact (hout' h').inner h
      rw [mul_one] at h'
      exact h'.mono l₃
    · exact ((f₁₂ y hy x hx _ s₁ s₂).2 (fun h' ↦ (hin' h').anchor o ho hx') fun h' ↦ (hout' h').anchor o ho hx').mono s₃
  -- the family in the gauge which is trivial at the anchors
  obtain ⟨W', F', w', g₁, g₂, g₃, g₄⟩ := hanch hthird Ω Y hΩ hY (U.cast S.Φ.D₀.size_eq_N0) (fun z ↦ (Bs.setup.joined (P.thirdPairValues ((W z).cast S.Φ.D₀.size_eq_N0.symm) (A z) (F z) (E z) (k z) (u z) g)).cast S.Φ.D₀.size_eq_N0)
    (fun z ↦ Bs.setup.joinedBaseForms (P.thirdPairValues ((W z).cast S.Φ.D₀.size_eq_N0.symm) (A z) (F z) (E z) (k z) (u z) g))
    (fun z ↦ Bs.setup.readingGauge (P.thirdPairValues ((W z).cast S.Φ.D₀.size_eq_N0.symm) (A z) (F z) (E z) (k z) (u z) g) (k z) (u z) g) hUl (fun y hy ↦ ⟨f₂ y hy, f₃ y hy, f₈ y hy⟩) ((f₄.and f₉).mono fun _ hx ↦ ⟨hx.1.1, hx.1.2, hx.2⟩)
    (fun y hy ↦ ⟨f₁₀ y hy, f₅ y hy, f₆ y hy, by
      filter_upwards [hbase y hy, hmove y hy] with q h₁ h₂ t ht
      rw [S.third_eq (pieceParameterLine q.1 q.2) q.2, ← hV]
      refine h₁ _ (by rw [hV]; exact h₂) t fun x hx ↦ ?_
      rw [hηe]
      exact ht x hx⟩) hnsite
  exact ⟨U.cast S.Φ.D₀.size_eq_N0, W', F', w', f₁, hUl, hUτ, g₁, g₂, g₃, g₄⟩

end CoreLean.WilsonLoop

end
