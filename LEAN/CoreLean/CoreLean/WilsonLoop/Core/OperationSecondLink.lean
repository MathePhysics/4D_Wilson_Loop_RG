module

public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The second link of an operation

Core, `prop:second-configuration`, `lem:third-exists`: the maps and the values of the second link along the points of the chain of an operation, and at the real centre, for one stage and one point of the polydisc.

* `OperationFamily.SecondLink`: these data. The reference transformations and the cut-offs are common to all members and to the centre.
* `OperationFamily.nonempty_secondLink`: they exist (`StepFrame.IsPointFamily`).
* `OperationFamily.HasThirdField`: the third field at the points of the family (`StepFrame.IsThirdFamily`), which is formed with the second link.
* `OperationFamily.ThirdLink`, `OperationFamily.HasThirdField.nonempty_thirdLink`: the second link with the third field.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

/-- The setting of the second link. -/
abbrev setting₂ (S : OperationFamily G K T f c ϖ a C n) := S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi S.n S.ℓ.ord_le).unionSites S.D.Y₂)

/-- The second configuration along the family. -/
abbrev config₂ (S : OperationFamily G K T f c ϖ a C n) (z : ℂ) : Config N C.size :=
  S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport ((C.pi S.n S.ℓ.ord_le).unionSites S.D.Y₂) ((C.pi S.n S.ℓ.ord_le).unionSites S.D.Y₃) S.centre (S.args z)

/-- **The second link along the family and at the real centre** (Core, `prop:second-configuration`, `lem:third-exists`). -/
structure SecondLink (S : OperationFamily G K T f c ϖ a C n) where
  /-- The data common to all members. -/
  Zr : MinimiserCentre G C.toScales
  h₀ : Finset (C.pi S.n S.ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum S.n)
  v₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  A₀ : Form1 N C.size
  θ : Site C.size → ℝ
  χ₂ : Site C.size → ℝ
  /-- The values along the family. -/
  Bf : ℂ → FlowBase N C.toScales
  𝔄 : ℂ → Form1 N C.size
  y₃ : ℂ → Form1 N C.size
  𝒜 : ℂ → Form1 N C.size
  y₂ : ℂ → Form1 N C.size
  J : ℂ → LinkArgument N C.toScales
  E : ℂ → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  /-- The transformation `u₀[𝐔]` of the boxes. -/
  u₀ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  k₃ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  h : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  υ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  near : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς (Bf z) (𝔄 z)
    (S.args z) h₀ v₀ A₀ θ (u₀ z) (y₃ z) (k₃ z) χ₂ (J z) (h z) (𝒜 z) (E z) (υ z) (y₂ z) (g₂ z) (k₂ z) ∧
    S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς (Bf z) (𝔄 z) (S.args z) (y₃ z) (k₃ z) (J z) ∧
    -- the argument is the pair, and the base is that of its root, with the form which the pair carries on its domain
    (S.v z).F.pairConfig = expMul (C.spacing 0 : ℂ) (𝔄 z) (J z).config ∧ (J z).form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) (S.Fz z).base)
  centre_le : 0 ≤ Zr.bound ∧ Zr.bound * Zr.radius ≤ flowGaugeRadius B.hr B.hG B.L
  /-- The data of the reference centre are the averages of the base. -/
  reference_centre : S.setting₂.IsReferenceCentre S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict S.setting₂.X S.centre.base) Zr
  gauge_eq : ∀ z, k₂ z = fun x ↦ h z (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * υ z (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (g₂ z x)⁻¹
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.IsHolomorphicAt (fun z ↦ (⟨(J z).toFlowBase, 𝒜 z, E z⟩ : FlowArgument N C.toScales)) (y * Complex.I) ∧
    (∀ b ∈ bondsIn S.setting₂.X, AnalyticAt ℂ (fun z ↦ y₂ z b.1 b.2) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (y * Complex.I)) ∧ ∀ x ∈ S.setting₂.Y, AnalyticAt ℂ (fun z ↦ (k₂ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn S.setting₂.X, (J x).config b.1 b.2 ∈ G.carrier ∧ y₂ x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ S.setting₂.Y, k₂ x y ∈ G.carrier
  /-- The move of the argument and the boundary fields have the profile of the layers. -/
  profile : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.centre S.Φ.ρ.ρ₀ K.cb (𝔄 (y * Complex.I)) (S.args (y * Complex.I)) (J (y * Complex.I)) χ₂ (𝒜 (y * Complex.I))
  /-- The second configuration near the old region. -/
  frame : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς v₀ A₀ (Bf (y * Complex.I)) (𝒜 (y * Complex.I)) (E (y * Complex.I)) (y₂ (y * Complex.I)) (h (y * Complex.I))
  /-- Outside the components the transformation `h` is close to `1` (Core, `lem:kept-anchors`(ii)). -/
  near_one : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre K.m.Cfl K.m.Cl S.e₃ (2 * K.m.cg) (𝔄 (y * Complex.I)) (S.args (y * Complex.I)).form₃ (h (y * Complex.I))
  /-- Near the boundary of `Y₁` the transformation of the second frame is `k₂` where the third field is not zero. -/
  frame_gauge : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ siteNbhd S.D.Y₁ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)), x ∈ siteNbhd S.D.Y₁ᶜ (9 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) → ∀ μ, Ad (k₂ (y * Complex.I) x)⁻¹ ((S.args (y * Complex.I)).form₁ μ x) = Ad (((S.v (y * Complex.I)).pieceFrames S.D (pieceParameterLine S.s (y * Complex.I))).second.gauge x)⁻¹ ((S.args (y * Complex.I)).form₁ μ x)
  /-- The values at the real centre. -/
  Bc : FlowBase N C.toScales
  yc₃ : Form1 N C.size
  𝒜c : Form1 N C.size
  yc₂ : Form1 N C.size
  Jc : LinkArgument N C.toScales
  Ec : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  uc₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  kc₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  hc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  υc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  kc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  output_centre : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς Bc 0
    S.centre.arguments h₀ v₀ A₀ θ uc₀ yc₃ kc₃ χ₂ Jc hc 𝒜c Ec υc yc₂ gc₂ kc₂
  input_centre : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς Bc 0 S.centre.arguments yc₃ kc₃ Jc
  gauge_centre : kc₂ = fun x ↦ hc (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * υc (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (gc₂ x)⁻¹
  real_centre : (∀ b ∈ bondsIn S.setting₂.X, Jc.config b.1 b.2 ∈ G.carrier ∧ yc₂ b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ S.setting₂.Y, kc₂ y ∈ G.carrier
  profile_centre : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.centre S.Φ.ρ.ρ₀ K.cb 0 S.centre.arguments Jc χ₂ 𝒜c
  frame_centre : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς v₀ A₀ Bc 𝒜c Ec yc₂ hc
  /-- The base of the real centre is the gauge field, with vanishing form. -/
  base_centre : Bc.config = S.centre.base.toConfig
  form_centre : Bc.form = 0
  near_one_centre : S.A.h𝒳.IsNearOneOutside S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre K.m.Cfl K.m.Cl S.e₃ (2 * K.m.cg) 0 S.centre.arguments.form₃ hc

/-- The second link at the members of the family. -/
theorem SecondLink.output {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς
    (L.Bf (y * Complex.I)) (L.𝔄 (y * Complex.I)) (S.args (y * Complex.I)) L.h₀ L.v₀ L.A₀ L.θ (L.u₀ (y * Complex.I)) (L.y₃ (y * Complex.I)) (L.k₃ (y * Complex.I)) L.χ₂ (L.J (y * Complex.I)) (L.h (y * Complex.I)) (L.𝒜 (y * Complex.I)) (L.E (y * Complex.I)) (L.υ (y * Complex.I)) (L.y₂ (y * Complex.I))
    (L.g₂ (y * Complex.I)) (L.k₂ (y * Complex.I)) :=
  (L.near y hy).self_of_nhds.1

theorem SecondLink.argument_eq {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (S.v (y * Complex.I)).F.pairConfig = expMul (C.spacing 0 : ℂ) (L.𝔄 (y * Complex.I)) (L.J (y * Complex.I)).config :=
  (L.near y hy).self_of_nhds.2.2.1

theorem SecondLink.form_eq {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (L.J (y * Complex.I)).form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) (S.Fz (y * Complex.I)).base) :=
  (L.near y hy).self_of_nhds.2.2.2

/-- The second link of an operation exists. -/
theorem nonempty_secondLink (S : OperationFamily G K T f c ϖ a C n) : Nonempty S.SecondLink := by
  obtain ⟨Zr, h₀, v₀, A₀, θ, χ₂, Bf, 𝔄, y₃, 𝒜, y₂, J, E, u₀, k₃, h, υ, g₂, k₂, HZ, Hk, H, Hp, Hr, Bc, yc₃, 𝒜c, yc₂, Jc, Ec, uc₀, kc₃, hc, υc, gc₂, kc₂, Hc, Hi, Hk', Hc₁, Hc₂, Hpc, Hfc, Hbc, Hb0, Hnc⟩ := S.hv.second S.D S.hD S.s S.hs_mem
  exact ⟨{ Zr := Zr, h₀ := h₀, v₀ := v₀, u₀ := u₀, A₀ := A₀, θ := θ, χ₂ := χ₂, Bf := Bf, 𝔄 := 𝔄, y₃ := y₃, 𝒜 := 𝒜, y₂ := y₂, J := J, E := E, k₃ := k₃, h := h, υ := υ, g₂ := g₂, k₂ := k₂, centre_le := ⟨HZ.1, HZ.2.1⟩, reference_centre := HZ.2.2, profile := fun y hy ↦ (Hp y hy).1, frame := fun y hy ↦ (Hp y hy).2.1, near_one := fun y hy ↦ (Hp y hy).2.2.1, frame_gauge := fun y hy ↦ (Hp y hy).2.2.2, gauge_eq := Hk, gauge_centre := Hk',
           near := fun y hy ↦ (H y hy).1, input_centre := Hi, analytic := fun y hy ↦ ⟨(H y hy).2.1, (H y hy).2.2.1, (H y hy).2.2.2⟩, real := Hr.mono fun _ hx ↦ hx.2, Bc := Bc, yc₃ := yc₃, 𝒜c := 𝒜c, yc₂ := yc₂, Jc := Jc, Ec := Ec, uc₀ := uc₀, kc₃ := kc₃, hc := hc, υc := υc, gc₂ := gc₂, kc₂ := kc₂,
           output_centre := Hc, real_centre := ⟨Hc₁, Hc₂⟩, profile_centre := Hpc, frame_centre := Hfc, base_centre := Hbc, form_centre := Hb0, near_one_centre := Hnc }⟩

/-- The points of the family have the third field (Core, `prop:chain-membership`(iii)). -/
abbrev HasThirdField (S : OperationFamily G K T f c ϖ a C n) : Prop :=
  S.Φ.IsThirdFamily S.A S.𝒟 (Real.exp K.κ₁) K.ν K.cb S.t₁ S.v

/-- **The second link with the third field**, whose boundary field has the profile of the layers in the gauge `k₂` (Core, `eq:boundary-field-condition`). -/
structure ThirdLink (S : OperationFamily G K T f c ϖ a C n) extends S.SecondLink where
  third : S.HasThirdField
  third_le : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂)).Y, x ∈ siteNbhd S.D.Y₁ 1 → x ∈ siteNbhd S.D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂)).X S.centre.base).extend 1).toConfig (AdF1 (fun x ↦ (k₂ (y * Complex.I) x)⁻¹) (S.args (y * Complex.I)).form₁) ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).D.spacingAt x) x +
      (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.ℓ.ord_le).unionSites S.D.Y₂)).X S.centre.base).extend 1).toConfig (AdF1 (fun x ↦ (k₂ (y * Complex.I) x)⁻¹) (S.args (y * Complex.I)).form₁) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x

/-- The second link and the third field give the third link: near the boundary of `Y₁` the transformation of the second frame is `k₂` where the third field is not zero. -/
theorem HasThirdField.nonempty_thirdLink {S : OperationFamily G K T f c ϖ a C n} (h : S.HasThirdField) : Nonempty S.ThirdLink := by
  obtain ⟨L⟩ := S.nonempty_secondLink
  refine ⟨{ toSecondLink := L, third := h, third_le := fun y hy x hx hx₁ hx₂ ↦ ?_ }⟩
  have hsc : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ n := S.ℓ.sc_le x
  have hM : C.L ^ n ≤ C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  have hn₀ : 0 < C.L ^ n := pow_pos C.L_pos _
  have hk (μ : Fin 4) (w : Site C.size) (hw : dinf x w ≤ C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x + 1) :
      AdF1 (fun x ↦ (L.k₂ (y * Complex.I) x)⁻¹) (S.args (y * Complex.I)).form₁ μ w = AdF1 (fun x ↦ (((S.v (y * Complex.I)).pieceFrames S.D (pieceParameterLine S.s (y * Complex.I))).second.gauge x)⁻¹) (S.args (y * Complex.I)).form₁ μ w := by
    have hpow : C.L ^ S.ℓ.toDomainSeq.toDomSeq.sc x ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hsc
    rw [dinf_comm] at hw
    obtain ⟨u, hu, hxu⟩ := mem_siteNbhd.1 hx₁
    obtain ⟨u', hu', hxu'⟩ := mem_siteNbhd.1 hx₂
    have h₁ := dinf_triangle w x u
    have h₂ := dinf_triangle w x u'
    exact L.frame_gauge y hy w (mem_siteNbhd.2 ⟨u, hu, by omega⟩) (mem_siteNbhd.2 ⟨u', hu', by omega⟩) μ
  rw [unitNorm_congr_form fun μ w hw ↦ hk μ w (hw.trans (Nat.le_add_left _ _)), LocalisedSetting.unitHolder_congr_form (𝔖 := (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁)) hk]
  exact h.profile S.D S.hD S.s S.hs_mem y hy x hx hx₁ hx₂

end OperationFamily

end CoreLean.WilsonLoop

end
