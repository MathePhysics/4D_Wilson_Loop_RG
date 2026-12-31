module

public import CoreLean.WilsonLoop.Core.OperationFields

/-!
# The second link of an operation

Core, `prop:second-configuration`, `lem:third-exists`: the maps and the values of the second link along the points of the chain of an operation, and at the real centre, for one stage and one point of the polydisc.

* `OperationFamily.SecondLink`: these data. The reference transformations and the cut-offs are common to all members and to the centre.
* `OperationFamily.nonempty_secondLink`: they exist (`StepFrame.IsPointFamily`).
-/

@[expose] public section

open Filter Topology Metric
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
  u₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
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
  k₃ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  h : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  υ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  k₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  near : ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς (Bf z) (𝔄 z)
    (S.args z) h₀ v₀ A₀ θ u₀ (y₃ z) (k₃ z) χ₂ (J z) (h z) (𝒜 z) (E z) (υ z) (y₂ z) (g₂ z) (k₂ z) ∧
    S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς (Bf z) (𝔄 z) (S.args z) (y₃ z) (k₃ z) (J z) ∧
    -- the argument is the pair, and the base is that of its root, with the form which the pair carries on its domain
    (S.v z).F.pairConfig = expMul (C.spacing 0 : ℂ) (𝔄 z) (J z).config ∧ (J z).form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) (S.Fz z).base)
  centre_le : 0 ≤ Zr.bound ∧ Zr.bound * Zr.radius ≤ flowGaugeRadius B.hr B.hG B.L
  gauge_eq : ∀ z, k₂ z = fun x ↦ h z (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * υ z (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (g₂ z x)⁻¹
  analytic : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.setting₂.IsHolomorphicAt (fun z ↦ (⟨(J z).toFlowBase, 𝒜 z, E z⟩ : FlowArgument N C.toScales)) (y * Complex.I) ∧
    (∀ b ∈ bondsIn S.setting₂.X, AnalyticAt ℂ (fun z ↦ y₂ z b.1 b.2) (y * Complex.I) ∧ AnalyticAt ℂ (fun z ↦ 𝔄 z b.1 b.2) (y * Complex.I)) ∧ ∀ x ∈ S.setting₂.Y, AnalyticAt ℂ (fun z ↦ (k₂ z x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)
  real : ∀ᶠ x : ℝ in 𝓝 0, (∀ b ∈ bondsIn S.setting₂.X, (J x).config b.1 b.2 ∈ G.carrier ∧ y₂ x b.1 b.2 ∈ G.lie ∧ 𝔄 x b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ S.setting₂.Y, k₂ x y ∈ G.carrier
  /-- The move of the argument and the boundary fields have the profile of the layers. -/
  profile : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.D.Y₁ S.centre S.Φ.ρ.ρ₀ K.cb (𝔄 (y * Complex.I)) (S.args (y * Complex.I)) (J (y * Complex.I)) (k₂ (y * Complex.I)) χ₂ (𝒜 (y * Complex.I))
  /-- The second configuration near the old region. -/
  frame : ∀ y ∈ Set.Icc (-1 : ℝ) 1, S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς v₀ A₀ (Bf (y * Complex.I)) (𝒜 (y * Complex.I)) (E (y * Complex.I)) (y₂ (y * Complex.I)) (h (y * Complex.I))
  /-- The values at the real centre. -/
  Bc : FlowBase N C.toScales
  yc₃ : Form1 N C.size
  𝒜c : Form1 N C.size
  yc₂ : Form1 N C.size
  Jc : LinkArgument N C.toScales
  Ec : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales
  kc₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  hc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  υc : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  gc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  kc₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ
  output_centre : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς Bc 0
    S.centre.arguments h₀ v₀ A₀ θ u₀ yc₃ kc₃ χ₂ Jc hc 𝒜c Ec υc yc₂ gc₂ kc₂
  input_centre : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς Bc 0 S.centre.arguments yc₃ kc₃ Jc
  gauge_centre : kc₂ = fun x ↦ hc (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * υc (SmallFieldBlocks.bc S.setting₂.D'.toDomSeq x) * (gc₂ x)⁻¹
  real_centre : (∀ b ∈ bondsIn S.setting₂.X, Jc.config b.1 b.2 ∈ G.carrier ∧ yc₂ b.1 b.2 ∈ G.lie) ∧ ∀ y ∈ S.setting₂.Y, kc₂ y ∈ G.carrier
  profile_centre : S.A.h𝒳.HasProfile S.A.hL S.A.𝔫 K.ν.βd S.D.Y₃ S.D.Y₂ S.D.Y₁ S.centre S.Φ.ρ.ρ₀ K.cb 0 S.centre.arguments Jc kc₂ χ₂ 𝒜c
  frame_centre : S.A.h𝒳.HasSecondFrame S.A.hL S.A.𝔫 K.ν S.D.Y₂ S.centre.base K.m.C₄₀ S.t₀ S.τ₀ S.ς v₀ A₀ Bc 𝒜c Ec yc₂ hc

/-- The second link at the members of the family. -/
theorem SecondLink.output {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς
    (L.Bf (y * Complex.I)) (L.𝔄 (y * Complex.I)) (S.args (y * Complex.I)) L.h₀ L.v₀ L.A₀ L.θ L.u₀ (L.y₃ (y * Complex.I)) (L.k₃ (y * Complex.I)) L.χ₂ (L.J (y * Complex.I)) (L.h (y * Complex.I)) (L.𝒜 (y * Complex.I)) (L.E (y * Complex.I)) (L.υ (y * Complex.I)) (L.y₂ (y * Complex.I))
    (L.g₂ (y * Complex.I)) (L.k₂ (y * Complex.I)) :=
  (L.near y hy).self_of_nhds.1

theorem SecondLink.argument_eq {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (S.v (y * Complex.I)).F.pairConfig = expMul (C.spacing 0 : ℂ) (L.𝔄 (y * Complex.I)) (L.J (y * Complex.I)).config :=
  (L.near y hy).self_of_nhds.2.2.1

theorem SecondLink.form_eq {S : OperationFamily G K T f c ϖ a C n} (L : S.SecondLink) (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (L.J (y * Complex.I)).form = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) (S.Fz (y * Complex.I)).base) :=
  (L.near y hy).self_of_nhds.2.2.2

/-- The second link of an operation exists. -/
theorem nonempty_secondLink (S : OperationFamily G K T f c ϖ a C n) : Nonempty S.SecondLink := by
  obtain ⟨Zr, h₀, v₀, u₀, A₀, θ, χ₂, Bf, 𝔄, y₃, 𝒜, y₂, J, E, k₃, h, υ, g₂, k₂, HZ, Hk, H, Hp, Hr, Bc, yc₃, 𝒜c, yc₂, Jc, Ec, kc₃, hc, υc, gc₂, kc₂, Hc, Hi, Hk', Hc₁, Hc₂, Hpc, Hfc⟩ := S.hv.second S.D S.hD S.s S.hs_mem
  exact ⟨{ Zr := Zr, h₀ := h₀, v₀ := v₀, u₀ := u₀, A₀ := A₀, θ := θ, χ₂ := χ₂, Bf := Bf, 𝔄 := 𝔄, y₃ := y₃, 𝒜 := 𝒜, y₂ := y₂, J := J, E := E, k₃ := k₃, h := h, υ := υ, g₂ := g₂, k₂ := k₂, centre_le := HZ, profile := fun y hy ↦ (Hp y hy).1, frame := fun y hy ↦ (Hp y hy).2, gauge_eq := Hk, gauge_centre := Hk',
           near := fun y hy ↦ (H y hy).1, input_centre := Hi, analytic := fun y hy ↦ ⟨(H y hy).2.1, (H y hy).2.2.1, (H y hy).2.2.2⟩, real := Hr.mono fun _ hx ↦ hx.2, Bc := Bc, yc₃ := yc₃, 𝒜c := 𝒜c, yc₂ := yc₂, Jc := Jc, Ec := Ec, kc₃ := kc₃, hc := hc, υc := υc, gc₂ := gc₂, kc₂ := kc₂,
           output_centre := Hc, real_centre := ⟨Hc₁, Hc₂⟩, profile_centre := Hpc, frame_centre := Hfc }⟩

end OperationFamily

end CoreLean.WilsonLoop

end
