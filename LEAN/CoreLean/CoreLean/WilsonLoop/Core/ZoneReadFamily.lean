module

public import CoreLean.WilsonLoop.Core.CentreBase
public import CoreLean.WilsonLoop.Core.CentredMinimiserHolomorphic
public import CoreLean.WilsonLoop.Core.NearGroup
public import CoreLean.WilsonLoop.Core.ThirdPairFamilyInputs
public import CoreLean.WilsonLoop.Core.ZoneReadGauge
public import CoreLean.WilsonLoop.Core.ZoneReadSegment

/-!
# One family over the continued centre

Core `prop:third-pair`, `prop:membership-chain` and `prop:third-pair-base`.
The two charts represent a single centred minimiser. Read the smoothed
family on the intersection of the reading set with the support.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {R : ℕ} [NeZero R] {D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R}
  {P : ZoneSetup D₀ G} {n w h : ℕ} {ρ : StepRadii}
  {θb K b q s β M a : ℝ} {p d : Site C.size → ℝ} {room scale : ℕ → ℝ}
  {W X Y Y' T : Finset (Site C.size)} {U : Config N C.size}
  {r : ℝ} {hr : G.IsLogRadius r} {L : ℕ} {K₀ : MinimiserConstants G r L} {nb : BaseNumbers}
  {ℓ : Label C n} {𝔟 : BoundaryParams C G} {Z : MinimiserCentre G C.toScales}

/-- The numbers used in addition to the zone of `exists_zoneSmooth`. Here `a` bounds the two gauge factors, and `ϱ` is a radius of the logarithm on `G`. -/
structure ZoneReadFamilyNumbers (P : ZoneSetup D₀ G)
    {e : ℕ} {he : e ≤ C.mT} (D : DomainSeq C.toScales e he 27)
    (ρ : StepRadii) (h : ℕ) (θb K b q : ℝ) (p d : Site C.size → ℝ)
    (M a η α ϱ : ℝ) (room scale : ℕ → ℝ) : Prop where
  /-- Inner excess and the two factors on the transition. -/
  charts : ThirdPairFamilyNumbers P D ρ h θb K b q p d
  /-- Hölder costs in the old and the reading units. -/
  holder : ZoneReadNumbers P ρ M room scale
  /-- Bounds on the two forms in the transition. -/
  forms : b ≤ q ∧ 2 * q ≤ M
  /-- The gauge of the inner move. -/
  inner : b ≤ a
  /-- The outer gauge relative to its value at zero. -/
  outer : ∀ x ∈ P.O, let u := (1 + p x) * (1 + 2 * d x) - 1
    d x ≤ 1 ∧ u < 1 ∧ (u + u) / (1 - u) ≤ a
  /-- The logarithm of the joining gauge in the base chart, with a margin for a further change of gauge. -/
  log : 2 * (2 * P.c₀ + a) ≤ Classical.choose (exists_zoneReadGaugeLog G) ∧
    4 * (2 * P.c₀ + a) < η ∧ 4 * (2 * P.c₀ + a) ≤ 1 / 4 ∧ 4 * (2 * P.c₀ + a) < min (η / 4) (1 / 512)
  /-- The transition within the radius of the logarithm. -/
  radius : 4 * P.c₀ ≤ ϱ
  /-- The exponent of the first differences. -/
  exponent : 0 < α ∧ α < 1

/-- **The glued family over the continued centre** (Core, `prop:third-pair`, `prop:membership-chain`): the clauses of `StepFrame.readsOldTerms_of_family`, the condition on a base, and the transformation of `eq:third-pair` along the
segment. The modulus of the inner form is bounded in the unit of the reading layer. -/
theorem IsThirdZone.zoneReadFamily {ϱ : ℝ} (hϱ : G.IsLogRadius ϱ)
    (H : P.IsThirdZone W (X ∩ ℓ.support) Y' w n n h ρ θb K b q s β ℓ.Ω Z.field.toConfig)
    (B : P.SmoothBand) (hv : ρ.IsValid N D₀.toSeqDom.L)
    (hN : 4 * D₀.toSeqDom.L ^ n < SequenceAverages.N0 D₀.toSeqDom)
    {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {J I O OE : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    (hΩ : ∀ i, Ω i = C.toScales.toTorus (ℓ.Ω i))
    (hJ : J = C.toScales.toTorus (X ∩ ℓ.support))
    (hI : I = C.toScales.toTorus P.I) (hO : O = C.toScales.toTorus P.O) (hOE : OE = C.toScales.toTorus P.E)
    (hXY : X ⊆ Y)
    (hd : ∀ i ≤ n, ∀ x ∈ siteNbhd X (2 + 4 * C.L ^ n),
      DistGE (minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ i) Yᶜ {x})
    (hS : HasSupportMovedMinimiser K₀ hr P.lie nb.Kd) (hK : K₀.IsMinimalOrbit hr P.lie)
    (hD : K₀.Fits (ℓ.labelSeqOn 𝔟 Y)) (hM : L * K₀.R₂ * K₀.M₁ ≤ C.L ^ 𝔟.eMc)
    (hsize : nb.ϱ ≤ ((27 * C.L ^ 𝔟.eMc : ℕ) : ℝ))
    {heM₁ : K₀.eM₁ ≤ C.mT + C.k}
    (S : (ℓ.labelSeqOn 𝔟 Y).Support K₀.eM₁ heM₁ K₀.R₂) (hsites : S.sites = Y ∩ ℓ.linkSupport)
    (hdata : IsRegularData hr (ℓ.labelSeqOn 𝔟 Y) S.sites Z.data nb.ε)
    (hZ : (ℓ.labelSeqOn 𝔟 Y).IsCentreAt hr P.lie S.sites K₀.a₀v K₀.a₁v nb.Kd nb.ε Z.data Z)
    (hε : 0 ≤ nb.ε) (hCd : nb.Kd.Cd' * nb.ε ≤ K₀.a₁v) (hη : 0 ≤ nb.η)
    (hU : EqOnBondsIn (X ∩ ℓ.support) U Z.field.toConfig)
    (hUl : IsLayerRegular P.lie D₀.toSeqDom ρ.Kreg (fun i ↦ ρ.factor .large n i * ρ.reg i)
      (selfRoot P.lie D₀.toSeqDom n Ω J (U.cast D₀.size_eq_N0)).P)
    (hreg : IsRegularIn P.lie D₀.toSeqDom (fun i ↦ ρ.reg i / 16) n Ω I
      (Z.field.toConfig.cast D₀.size_eq_N0))
    (hn : ZoneReadFamilyNumbers P (ℓ.labelSeqOn 𝔟 Y) ρ h θb K b q p d M a nb.η
      ((1 + β) / 2) ϱ room scale)
    {V c : ℂ → Config N C.size} {A F : ℂ → Form1 N C.size}
    {E : ℂ → SecondEntryForms N C.size}
    {k u k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {g v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {data : ℂ → ComplexData N C.toScales}
    (hc : ∀ z, c z = (ℓ.labelSeqOn 𝔟 Y).centredMinimiser P.lie S.sites Z (data z))
    (hmove : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k),
      G.IsMoveOn ((ℓ.labelSeqOn 𝔟 Y).layerBonds i hi ∩ C.bondsWithin i hi S.sites)
        (Z.data.toComplex i) nb.η (data (y * Complex.I) i))
    (hT : ∀ x ∈ P.I ∪ P.E, ∀ μ, (μ,x) ∈ bondsIn T)
    (hi : ∀ y ∈ Set.Icc (-1 : ℝ) 1, (ℓ.labelSeqOn 𝔟 Y).IsCurrentMove P.lie T P.U
      (fun x ↦ b * oldLayerDecay C.L h ((ℓ.labelSeqOn 𝔟 Y).toDomSeq.sc x))
      (F (y * Complex.I)) (k (y * Complex.I)) (c (y * Complex.I)))
    (hlink : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i ≤ P.j, ∀ x ∈ layerOf P.Ω P.j P.X i, x ∈ P.I ∪ P.E →
      IsLinkBound P.U (C.spacing i) i ((1 + β) / 2) x (F (y * Complex.I)) (room i / 2 * ρ.ρ₁ i))
    (ho : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      P.Holds P.O P.dO ((V z).gauge g) (A z) (E z) ∧
      P.Holds P.E P.dOZ ((V z).gauge g) (A z) (E z) ∧
      ∀ x ∈ P.E, unitNorm P.U (A z) (C.spacing P.h) x ≤ 2 * q)
    (hH : ∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom ((1 + β) / 2) Ω n O
        (fun i ↦ ρ.factor .large n i * ρ.ρ₁ i) (P.U.cast D₀.size_eq_N0)
        (Form1.cast D₀.size_eq_N0 (A (y * Complex.I))) ∧
      HasHolderBound D₀.toSeqDom ((1 + β) / 2) Ω n OE
        (fun i ↦ (ρ.factor .large n i - room i) * ρ.ρ₁ i) (P.U.cast D₀.size_eq_N0)
        (Form1.cast D₀.size_eq_N0 (A (y * Complex.I))))
    (heq : ∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn P.O (c (y * Complex.I))
      ((V (y * Complex.I)).gauge (u (y * Complex.I))))
    (hg : ∀ x, g x ∈ G.carrier)
    (hg₀ : ∀ x ∈ P.O, ∃ a ∈ G.complexified, ∃ l ∈ G.lieC, ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p x ∧ ‖l‖ ≤ d x ∧ g x = a * expU (Complex.I • l) * v x)
    (hu : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ P.O, ∃ a ∈ G.complexified,
      ‖(a : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ p x ∧ u (y * Complex.I) x = a * k₂ (y * Complex.I) x)
    (h₂ : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ P.O, ∃ l ∈ G.lieC,
      ‖l‖ ≤ d x ∧ k₂ (y * Complex.I) x = expU (Complex.I • l) * v x)
    (hai : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ μ x, AnalyticAt ℂ (fun z ↦ F z μ x) (y * Complex.I)) ∧
      ∀ x, AnalyticAt ℂ (fun z ↦ (k z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hao : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      (∀ μ x, AnalyticAt ℂ (fun z ↦ ((V z).gauge g μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ e ∈ bondsIn P.O, AnalyticAt ℂ (fun z ↦ A z e.1 e.2) (y * Complex.I)) ∧
      SecondEntryForms.IsAnalyticOn P.O (fun z ↦ (E z).offDiag) (y * Complex.I) ∧
      ∀ x ∈ P.O, AnalyticAt ℂ (fun z ↦ (u z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hri : ∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, F x μ y ∈ G.lie) ∧ ∀ y, k x y ∈ G.carrier)
    (hro : ∀ᶠ x : ℝ in 𝓝 0, IsGField G ((V x).gauge g) ∧
      (∀ e ∈ bondsIn P.O, A x e.1 e.2 ∈ G.lie) ∧ (E x).offDiag.IsRealOn G P.O ∧
      ∀ y ∈ P.O, u x y ∈ G.carrier) (αr : ℕ → ℝ) :
    let Q := B.setup
    let R := fun z ↦ P.thirdPairValues (V z) (A z) (F z) (E z) (k z) (u z) g
    let t := fun z ↦ Q.readingGauge (R z) (k z) (u z) g
    let W' := fun z ↦ (Q.joined (R z)).cast D₀.size_eq_N0
    let F' := fun z ↦ Q.joinedBaseForms (R z)
    let U' := U.cast D₀.size_eq_N0
    let 𝔅 := rootBases K₀ hr P.lie nb ρ.Kreg ρ.reg D₀
    selfRoot P.lie D₀.toSeqDom n Ω J U' ∈ criticalRoots P.lie D₀.toSeqDom αr 𝔅 ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W' z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, FormsAnalyticAt (S := D₀.toSeqDom) J F' (y * Complex.I)) ∧
    (∀ᶠ r : ℝ in 𝓝 0, (∀ μ x, W' r μ x ∈ G.carrier) ∧ FormsReal (S := D₀.toSeqDom) G J (F' r)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      ExplicitConditions D₀.toSeqDom G β Ω n J (ρ.factor .large n) ρ.ρ₀ ρ.ρ₁ ρ.CJ (W' z)
        (current (aC D₀.toSeqDom) P.lie (W' z)) U' (F' z).A (F' z).K (F' z).ψ (F' z).p) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, HasHolderBound D₀.toSeqDom ((1 + β) / 2) Ω n J
      (fun i ↦ ρ.factor .large n i * ρ.ρ₁ i) U' (F' (y * Complex.I)).A) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, 𝔅.holds n Ω J U' (W' (y * Complex.I))) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x, AnalyticAt ℂ
      (fun z ↦ (t z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ᶠ a : ℝ in 𝓝 0, ∀ x, t a x ∈ G.carrier) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, EqOnBondsIn (X ∩ ℓ.support) ((W' (y * Complex.I)).cast D₀.size_eq_N0.symm)
      ((c (y * Complex.I)).gauge (t (y * Complex.I)))) ∧
    -- the transformation is close to the group, and to `1`, where the two transformations are
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ X ∩ ℓ.support, ∀ τ : ℝ, τ ≤ 1 / 64 → 8 * τ ≤ ϱ →
      (∀ r : (Matrix (Fin N) (Fin N) ℂ)ˣ, (x ∈ P.I ∪ P.E → G.NearGroup ((k (y * Complex.I) x)⁻¹ * r) τ) → (x ∈ P.O → G.NearGroup (g x * (u (y * Complex.I) x)⁻¹ * r) τ) →
        G.NearGroup (t (y * Complex.I) x * r) (128 * τ)) ∧
      ((x ∈ P.I ∪ P.E → AnchorBound (k (y * Complex.I) x)⁻¹ τ) → (x ∈ P.O → AnchorBound (g x * (u (y * Complex.I) x)⁻¹) τ) → AnchorBound (t (y * Complex.I) x) (128 * τ))) ∧
    -- the condition on a base for all data near those of the family, with a margin for the gauge
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ V' : ComplexData N C.toScales,
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((ℓ.labelSeqOn 𝔟 Y).layerBonds i hi ∩ C.bondsWithin i hi S.sites) (Z.data.toComplex i) nb.η (V' i)) →
      ∀ t' : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x ∈ X ∩ ℓ.support, ∃ e ∈ G.lieC, ‖e‖ ≤ min (nb.η / 8) (1 / 512) ∧ t' x = expU (Complex.I • e) * t z x) → 𝔅.holds n Ω J U' ((((ℓ.labelSeqOn 𝔟 Y).centredMinimiser P.lie S.sites Z V').gauge t').cast D₀.size_eq_N0) := by
  intro Q R t W' F' U' 𝔅
  have hv' : ρ.IsValid N D₀.toSeqDom.L := hv
  let D := ℓ.labelSeqOn 𝔟 Y
  have hE : P.E ⊆ P.O := by rw [H.transition]; exact Finset.inter_subset_left
  have hreal : IsGField G P.U := H.centre.symm ▸ Z.field.isGField_toConfig
  have hcont : IsGField G U := (isGField_cast D₀.size_eq_N0).1 hUl.real
  have hUU : EqOnBondsIn (X ∩ ℓ.support) Z.field.toConfig U :=
    hU.symm
  have hΩ' (i) : Ω i = C.toScales.toTorus (P.Ω i) := by rw [H.layers, hΩ]
  have hJ' : J = C.toScales.toTorus P.X := by rw [H.domain,hJ]
  let inp := H.thirdPairInputs (D' := D) (T := T) (V := V) (c := c)
    (A := A) (B := F) (F := E) (k := k) (u := u) (k₂ := k₂) (g := g) (v := v)
    (p := p) (d := d) hv' hn.charts hreal
    (by rw [H.scale,H.centre,← hI,← funext hΩ']; exact hreg) hT hi ho heq hg
    (fun x hx ↦ hg₀ x (hE hx)) (fun y hy x hx ↦ hu y hy x (hE hx))
    (fun y hy x hx ↦ h₂ y hy x (hE hx)) hai
    (fun y hy ↦ ⟨(hao y hy).1,(hao y hy).2.1,(hao y hy).2.2.1,
      fun x hx ↦ (hao y hy).2.2.2 x (hE hx)⟩) hri
    (hro.mono fun _ hx ↦ ⟨hx.1,hx.2.1,hx.2.2.1,fun y hy ↦ hx.2.2.2 y (hE hy)⟩)
  let seg := H.zoneReadSegment (V := R) (Ω := Ω) (J := J) (U' := U) B hv' hN hΩ hJ
    hcont hUU inp.1 inp.2.1 inp.2.2.1 inp.2.2.2.1
  let base := centreBase (ℓ := ℓ) (𝔟 := 𝔟) (X := X) (Y := Y) (U := U) (Z := Z)
    (Ω := Ω) (J := J) (ρ := ρ) (nb := nb) hS hK D₀ hΩ hJ hXY hd hD hM hsize S hsites
    hdata hZ hU hε hCd hη hv' αr hUl
  have inputs (y) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : Q.Inputs (R (y * Complex.I)) :=
    B.inputs (inp.1 y hy)
  let gauge := zoneReadGauge (P := Q) (F := R) (k := k) (u := u) (g := g)
    inputs (fun y hy ↦ by
      let h := inp.2.1 y hy
      exact ⟨h.v,h.Ao,h.Ai,h.Fo,h.Fi⟩)
    (inp.2.2.2.1.mono fun _ hx ↦
      ⟨hx.2.2.v,hx.2.2.Ao,hx.2.2.Ai,hx.2.2.Fo,hx.2.2.Fi⟩)
    (fun y hy ↦ (hai y hy).2) (fun y hy ↦ (hao y hy).2.2.2)
    (hri.mono fun _ hx ↦ hx.2) (hro.mono fun _ hx ↦ hx.2.2.2) hg
  have hIT : P.I ⊆ T := fun x hx ↦ (mem_bondsIn.1
    (hT x (Finset.mem_union_left _ hx) 0)).1
  have identity (y) (hy : y ∈ Set.Icc (-1 : ℝ) 1) :
      EqOnBondsIn (X ∩ ℓ.support) (Q.joined (R (y * Complex.I)))
        ((c (y * Complex.I)).gauge (t (y * Complex.I))) := by
    let z := (y : ℂ) * Complex.I
    have hin : EqOnBondsIn Q.I (c z) ((R z).Wi.gauge (k z)) := by
      intro a ha
      change c z a.1 a.2 = (expMul (C.spacing 0 : ℂ) (F z) P.U).gauge (k z) a.1 a.2
      rw [(hi y hy).eq_gauge_moveC a (bondsIn_mono hIT ha), Config.gauge,Config.gauge,
        moveC,Pi.smul_apply,Pi.smul_apply,expMul,mul_smul]
    let hjoin := (inputs y hy).joined_eq_gauge (c₁ := c z) (W := V z) (k := k z)
      (w := u z) (h₀ := g) hin (heq y hy) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    intro a ha
    have haQ : a ∈ bondsIn Q.X := by change a ∈ bondsIn P.X; rwa [H.domain]
    rw [hjoin a haQ,Config.gauge,Config.gauge]
    simp only [t,readingGauge,ite_eq_left (mem_bondsIn.1 haQ).1,ite_eq_left (mem_bondsIn.1 haQ).2,z]
  have hb (x) (hx : x ∈ T) : b * oldLayerDecay C.L h (D.toDomSeq.sc x) ≤ b := by
    have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num,by norm_num⟩
    have hpos : 0 ≤ b * oldLayerDecay C.L h (D.toDomSeq.sc x) :=
      (hi 0 h0).bound_nonneg hx
    have hL : (1 : ℝ) ≤ C.L := Nat.one_le_cast.2 C.L_pos
    have hdec : 0 < oldLayerDecay C.L h (D.toDomSeq.sc x) := by unfold oldLayerDecay; positivity
    exact mul_le_of_le_one_right (nonneg_of_mul_nonneg_left hpos hdec)
      (by rw [oldLayerDecay, inv_le_one₀ (by positivity)]; exact one_le_pow₀ hL)
  have hn0 : 0 ≤ P.c₀ := by
    rw [H.value]
    obtain ⟨_,_,_,_,nums,_⟩ : ∃ t p, w ≤ 12 * p ∧
        ZoneBand C h w (5 * w * C.L ^ h) t p W P.θ P.χ ∧
        ThirdZoneNumbers C N n n h ρ θb K b q s p ∧ P.I = Y' ∩ siteNbhd W t := H.band
    exact mul_nonneg (by norm_num) nums.twist.1
  have hc₀ : P.c₀ ≤ 1 / 4096 := hn.holder.size.2.2.1.trans hn.holder.size.2.1
  -- the transformation is an exponential on the reading set
  have tlog (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (x : Site C.size) (hx : x ∈ X ∩ ℓ.support) :
      ∃ l ∈ G.lieC, ‖l‖ ≤ 4 * (2 * P.c₀ + a) ∧ t (y * Complex.I) x = expU (Complex.I • l) := by
    have hxQ : x ∈ Q.X := by change x ∈ P.X; rwa [H.domain]
    exact (Classical.choose_spec (exists_zoneReadGaugeLog G)).2 (inputs y hy)
      hn0 (hc₀.trans (by norm_num)) hn.log.1 le_rfl (fun v hv ↦ ⟨(hi y hy).gauge_mem_complexified v,
        ((hi y hy).norm_gauge_sub_one_le (hIT hv)).trans ((hb v (hIT hv)).trans hn.inner)⟩)
      (thirdCentreTransition (E := P.O) (w := u) (k := k₂) (g := g) (u := v)
        (b := p) (d := d) (q := fun _ ↦ a) hg₀ hu h₂ hn.outer y hy) x hxQ
  refine ⟨base.1,seg.1,seg.2.1,seg.2.2.1,seg.2.2.2,?_,?_,gauge.1,gauge.2,?_,?_,?_⟩
  · intro y hy
    let z := (y : ℂ) * Complex.I
    have hsz (x) (hx : x ∈ P.E) :
        unitNorm P.U (A z) (C.spacing P.h) x ≤ M ∧ unitNorm P.U (F z) (C.spacing P.h) x ≤ M := by
      have ht (μ) : (μ,x) ∈ bondsIn T := hT x (Finset.mem_union_right _ hx) μ
      have hxT : x ∈ T := (mem_bondsIn.1 (ht 0)).1
      let mv := hi y hy
      have hp : 0 ≤ b * oldLayerDecay C.L h (D.toDomSeq.sc x) := mv.bound_nonneg hxT
      have ha : 0 ≤ D.spacingAt x := (D.spacingAt_pos x).le
      refine ⟨((ho y hy).2.2 x hx).trans hn.forms.2,
        (unitNorm_mono_unit (S := C.toScales) (U := P.U) (c := F z) (x := x)
          (C.spacing_pos P.h).le (C.spacing_monotone (hn.charts.scale x hx))).trans
          ((unitNorm_le_add (S := C.toScales) (U := P.U) (c := F z) (x := x) ha hp hp
            (fun μ ↦ ?_) (fun i ↦ mv.gradient_le i.1 i.2 x (ht i.1))).trans ?_)⟩
      · exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ F z μ x) μ) ha).trans
          (mv.mul_norm_form_le hxT)
      · rw [← two_mul]
        exact (mul_le_mul_of_nonneg_left ((hb x hxT).trans hn.forms.1) (by norm_num)).trans hn.forms.2
    have nums : ZoneReadNumbers Q ρ M room scale :=
      ⟨hn.holder.size,hn.holder.reserve,hn.holder.factor,hn.holder.cost⟩
    have hho : HasHolderBound D₀.toSeqDom ((1 + β) / 2) Ω P.j O
          (fun i ↦ ρ.factor .large P.j i * ρ.ρ₁ i)
          (P.U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (A z)) ∧
        HasHolderBound D₀.toSeqDom ((1 + β) / 2) Ω P.j OE
          (fun i ↦ (ρ.factor .large P.j i - room i) * ρ.ρ₁ i)
          (P.U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (A z)) := by
      rw [H.scale]
      exact hH y hy
    let res := (inputs y hy).zoneReadHolder (Ω := Ω) (X := J) (O := O) (V := OE)
      (α := (1 + β) / 2) (ρ := ρ) (M := M) (room := room) (T := scale)
      hΩ' hJ' hO hOE hE B.holder B.small B.active
      hv' nums hn.exponent.1 hn.exponent.2 rfl hsz (hlink y hy) hho.1 hho.2
    have he : EqOnBondsIn (X ∩ ℓ.support) Q.U U := by
      change EqOnBondsIn _ P.U U
      rw [H.centre]
      exact hUU
    rw [← H.scale]
    exact zoneReadCongr (S := D₀.toSeqDom) (Ω := Ω) (J := J) res
      (zoneReadCastBonds (X := X ∩ ℓ.support) D₀ hJ he)
  · intro y hy
    let z := (y : ℂ) * Complex.I
    refine base.2.2 (V := data z) (W := Q.joined (R z)) (t := t z) (hmove y hy)
      (fun x hx ↦ (tlog y hy x hx).imp fun _ h ↦ ⟨h.1, h.2.1.trans hn.log.2.1.le, h.2.2⟩) ?_
    rw [← hc z]
    exact identity y hy
  · intro y hy e he
    have h := identity y hy e he
    rw [← h]
    have h' := Config.cast_apply_cast D₀.size_eq_N0.symm (W' (y * Complex.I)) e.1 (e.2.cast D₀.size_eq_N0)
    rw [Site.cast_symm_cast] at h'
    exact h'.trans (Config.cast_apply_cast D₀.size_eq_N0 (Q.joined (R (y * Complex.I))) e.1 e.2)
  · -- the transformation against the two parts
    intro y hy x hx τ hτ hτr
    let z := (y : ℂ) * Complex.I
    have hxP : x ∈ P.X := by rwa [H.domain]
    have mono' {ε : ℝ} (h : 0 ≤ ε) : ε ≤ 128 * ε := by linarith only [h]
    by_cases hxI : x ∈ P.I
    · have ht : t z x = (k z x)⁻¹ := by
        change (if x ∈ P.X then (if x ∈ P.I then (k z x)⁻¹ else _) else _) = _
        rw [ite_eq_left hxP, ite_eq_left hxI]
      have hxU : x ∈ P.I ∪ P.E := Finset.mem_union_left _ hxI
      rw [ht]
      exact ⟨fun r' h _ ↦ (h hxU).mono (mono' ((norm_nonneg _).trans (h hxU).choose_spec.2.1)), fun h _ ↦ (h hxU).mono (mono' ((norm_nonneg _).trans (h hxU).1))⟩
    have hxO : x ∈ P.O := zoneReadOutside (P := P) hxP hxI
    have ht : t z x = zoneTransition (Q.exponentForm (R z)) x * (g x * (u z x)⁻¹) := by
      rw [← mul_assoc]
      change (if x ∈ P.X then (if x ∈ P.I then (k z x)⁻¹ else _) else _) = _
      rw [ite_eq_left hxP, ite_eq_right hxI]
    by_cases hxE : x ∈ P.E
    · have hxU : x ∈ P.I ∪ P.E := Finset.mem_union_right _ hxE
      have hv₁ : (R z).v x = (k z x)⁻¹ * (g x * (u z x)⁻¹)⁻¹ := by
        change (k z x)⁻¹ * u z x * (g x)⁻¹ = _
        group
      have hclose : ‖((R z).v x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * P.c₀ := by
        have h₁ : ‖zoneLog P.E (R z).v x‖ ≤ P.c₀ := (inputs y hy).bounds.norm_le x hxE
        have h₃ : expU (Complex.I • zoneLog P.E (R z).v x) = (R z).v x := by
          rw [zoneLog, ite_eq_left hxE]
          exact expU_I_smul_logM (((inputs y hy).close x hxE).2.trans_le P.chart.1)
        have h₄ := norm_expU_I_smul_sub_one_le_two_mul (B := zoneLog P.E (R z).v x) (h₁.trans (hc₀.trans (by norm_num)))
        rw [h₃] at h₄
        exact h₄.trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
      rw [hv₁] at hclose
      have hχ : Q.χ x ∈ Set.Icc (0 : ℝ) 1 := Q.gaugeCut.mem_Icc x
      have ht' : t z x = expU (Complex.I • ((Q.χ x : ℂ) • ((1 / Complex.I : ℂ) • LogM (((k z x)⁻¹ * (g x * (u z x)⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) * (g x * (u z x)⁻¹) := by
        rw [ht, ← hv₁]
        congr 1
        change expU (Complex.I • ((Q.χ x : ℂ) • zoneLog P.E (R z).v x)) = _
        rw [zoneLog, ite_eq_left hxE]
      rw [ht']
      exact ⟨fun r' h h' ↦ GaugeGroup.NearGroup.interpolate (G := G) hϱ (h hxU) (h' hxO) hχ (hclose.trans (by linarith only [hc₀])) (by linarith only [hclose, hn.radius]) hτ hτr,
        fun h h' ↦ AnchorBound.interpolate (h hxU) (h' hxO) hχ (hclose.trans (by linarith only [hc₀])) hτ⟩
    · have ht' : t z x = g x * (u z x)⁻¹ := by
        have h₁ : zoneTransition (Q.exponentForm (R z)) x = 1 := by
          change expU (Complex.I • ((Q.χ x : ℂ) • zoneLog P.E (R z).v x)) = 1
          rw [zoneLog, ite_eq_right hxE, smul_zero, smul_zero, expU_zero]
        rw [ht, h₁, one_mul]
      rw [ht']
      exact ⟨fun r' _ h ↦ (h hxO).mono (mono' ((norm_nonneg _).trans (h hxO).choose_spec.2.1)), fun _ h ↦ (h hxO).mono (mono' ((norm_nonneg _).trans (h hxO).1))⟩
  · -- the condition on a base for nearby data
    intro y hy
    have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hpt (x : Site C.size) (hx : x ∈ X ∩ ℓ.support) : ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∃ l ∈ G.lieC, ‖l‖ ≤ min (nb.η / 4) (1 / 512) ∧ t z x = expU (Complex.I • l) := by
      obtain ⟨f, hf⟩ : ∃ f : ℂ → Matrix (Fin N) (Fin N) ℂ, ∀ z, f z = (1 / Complex.I : ℂ) • LogM (t z x : Matrix (Fin N) (Fin N) ℂ) := ⟨_, fun _ ↦ rfl⟩
      have seg' (y' : ℝ) (hy' : y' ∈ Set.Icc (-1 : ℝ) 1) : f (y' * Complex.I) ∈ G.lieC ∧ ‖f (y' * Complex.I)‖ ≤ 4 * (2 * P.c₀ + a) ∧ ‖(t (y' * Complex.I) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
        obtain ⟨l, hl, hln, e⟩ := tlog y' hy' x hx
        have hl' : ‖l‖ ≤ 1 / 4 := hln.trans hn.log.2.2.1
        have e' : f (y' * Complex.I) = l := by
          rw [hf, e, expU_val, LogM_exp (by rw [norm_smul, Complex.norm_I, one_mul]; exact hl'.trans_lt hlog2), smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
        rw [e', e]
        exact ⟨hl, hln, (norm_expU_I_smul_sub_one_le_two_mul (hl'.trans (by norm_num))).trans_lt (by linarith only [hl'])⟩
      have hta : AnalyticAt ℂ (fun z ↦ (t z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := gauge.1 y hy x
      have hfa : AnalyticAt ℂ f (y * Complex.I) := by
        rw [funext hf]
        exact ((analyticOnNhd_LogM _ (seg' y hy).2.2).comp_of_eq hta rfl).fun_const_smul
      have h₁ := eventually_mem_lieC (G := G) P.lie (f := f) hy hfa fun y' hy' ↦ (seg' y' hy').1
      have h₃ := hfa.continuousAt.norm.eventually_lt_const ((seg' y hy).2.1.trans_lt hn.log.2.2.2)
      have h₄ := (hta.continuousAt.sub_const 1).norm.eventually_lt_const (seg' y hy).2.2
      filter_upwards [h₁, h₃, h₄] with z k₁ k₃ k₄
      refine ⟨f z, k₁, k₃.le, ?_⟩
      rw [hf]
      exact (expU_I_smul_logM k₄).symm
    filter_upwards [(Filter.eventually_all_finset (X ∩ ℓ.support)).2 hpt] with z hz V' hV' t' ht'
    refine base.2.2 (V := V') (W := ((ℓ.labelSeqOn 𝔟 Y).centredMinimiser P.lie S.sites Z V').gauge t') (t := t') hV' (fun x hx ↦ ?_) fun _ _ ↦ rfl
    -- the product of the two exponentials
    obtain ⟨l, hl, hln, hlt⟩ : ∃ l ∈ G.lieC, ‖l‖ ≤ min (nb.η / 4) (1 / 512) ∧ t z x = expU (Complex.I • l) := hz x hx
    obtain ⟨e, he, hen, het⟩ : ∃ e ∈ G.lieC, ‖e‖ ≤ min (nb.η / 8) (1 / 512) ∧ t' x = expU (Complex.I • e) * t z x := ht' x hx
    have h₁ : ‖e‖ ≤ nb.η / 8 ∧ ‖e‖ ≤ 1 / 512 := le_min_iff.1 hen
    have h₂ : ‖l‖ ≤ nb.η / 4 ∧ ‖l‖ ≤ 1 / 512 := le_min_iff.1 hln
    obtain ⟨k₁, k₂⟩ : expU (Complex.I • e) * expU (Complex.I • l) = expU (Complex.I • psi e l) ∧ ‖psi e l‖ ≤ ‖e‖ + ‖l‖ + 256 * ‖e‖ * ‖l‖ :=
      RelativeAverage.expU_mul_psi (G := e) (S := l) (h₁.2.trans (by norm_num)) (h₂.2.trans (by norm_num))
    have k₃ : ‖e‖ * ‖l‖ ≤ 1 / 512 * ‖l‖ := mul_le_mul_of_nonneg_right h₁.2 (norm_nonneg l)
    refine ⟨psi e l, CoreLean.psi_mem P.lie (X := e) (Y := l) he hl (by linarith only [h₁.2, h₂.2]), k₂.trans ?_, by rw [het, hlt, k₁]⟩
    linarith only [h₁.1, h₂.1, k₃, hη]

end CoreLean.WilsonLoop.ZoneSetup
