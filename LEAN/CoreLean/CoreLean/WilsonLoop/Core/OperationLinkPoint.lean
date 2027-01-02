module

public import CoreLean.WilsonLoop.Core.BodyFirstConfigReal
public import CoreLean.WilsonLoop.Core.OperationFirstArgument
public import CoreLean.WilsonLoop.Core.OperationFirstField
public import CoreLean.WilsonLoop.Core.OperationLinkMaps
public import CoreLean.WilsonLoop.Core.OperationPairMove
public import CoreLean.WilsonLoop.Core.OperationSecondArgument
public import CoreLean.WilsonLoop.Core.OperationSecondField
public import CoreLean.WilsonLoop.Core.OuterOperationParameters

/-!
# The first two links of an operation at one pair

Core, `prop:membership-operation`, `prop:chain-membership`(i): at a pair of an argument, with a base for the first two links, the first two fields of the chain are defined with small data at all parameters of the pieces, the first configuration has a frame which depends on the parameters of the first field only, and the pair has the hypotheses of the first and of the second configuration.

* `OperationSetting.IsLinkPoint`: these properties at a point of the chain.
* `forSmall_linkPoint`: **they hold for small couplings**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField Lattices SeqDom SequenceAverages PairConcrete Cubes Label Label.TermPieceChain Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

/-- **The first two links at a point of the chain of an operation** (Core, `prop:membership-operation`, `prop:first-configuration`, `prop:second-configuration`, `prop:boundary-fields`): `u` is the point, `s` are the parameters of the pieces, `B₀` is the base of the pair, `g` its transformation for the refinement, and `𝔄` the move of the pair over the base.
The number `b₀` bounds the factor in the smallness of the constraint fields, and `ς` is the number of `eq:second-smallness`. -/
structure OperationSetting.IsLinkPoint (S : OperationSetting G K T f c ϖ a C n) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (D : S.t.1.label.ChainDomains) (ν : LinkNumbers (N := N)) (m : S.LinkMaps) (b₀ ε t tΛ τ₀ ς : ℝ)
    (B₀ : FlowBase N C.toScales) (g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 : Form1 N C.size) (u : S.A.TermPiecePoint) (s : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) : Prop where
  /-- The first field is defined, with a small constraint field. -/
  first : ∀ b : ℝ, 1 ≤ b → b ≤ b₀ →
    newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsCubeFieldDefined S.A.E.new.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ u.F (shrink 1 D.Y) ∧
    newWalkSeq[S.A.h𝒳, S.A.hL, S.A.E.eW_le_eM].IsSmallCubeData S.A.E.new (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y) (pieceParameters D s).s₃ u.F b (S.A.h𝒳.firstFieldRows S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre.box S.A.E.eW_le_eM u.F.pairConfig)
  first_mem : ∀ μ x, (u.outerPieceArguments D s).form₃ μ x ∈ G.lieC
  first_le : ∀ x ∈ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (u.outerPieceArguments D s).form₃ ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).D.spacingAt x) x +
      (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (u.outerPieceArguments D s).form₃ x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x
  /-- The first frame is a frame of the pair `(c₃, J(c₃))`, with the transformation `k₃` of the first link (Core, `def:chain-entries`(i)). -/
  frame_gauge : (u.pieceFrames D s).first.gauge = m.firstGauge D B₀ 𝔄 (u.outerPieceArguments D s).form₃
  frame_config : (u.pieceFrames D s).first.pairConfig = S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (u.outerPieceArguments D s)
  frame_entry : ∀ μ x, (u.pieceFrames D s).first.pairEntry (C.spacing 0 : ℂ) μ x = current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (u.outerPieceArguments D s)) μ x
  frame_mem : ∀ μ x, (u.pieceFrames D s).first.config μ x ∈ G.complexified
  /-- The second field is defined in the first frame, with a small constraint field. -/
  second : ∀ b : ℝ, 1 ≤ b → b ≤ b₀ →
    outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsCubeFieldDefined S.A.E.outer.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ (u.pieceFrames D s).first (shrink 1 D.Y₃) ∧
    outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsSmallCubeData S.A.E.outer (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ (u.pieceFrames D s).first b
      (S.A.h𝒳.secondFieldRows S.A.hL S.A.𝔫.toBoundaryParams S.A.E.eW_le (u.outerPieceArguments D s).cutReference u.F.pairConfig (u.pieceFrames D s).first.pairConfig)
  second_mem : ∀ μ x, (u.outerPieceArguments D s).form₂ μ x ∈ G.lieC
  second_le : ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (AdF1 (fun x ↦ (m.firstGauge D B₀ 𝔄 (u.outerPieceArguments D s).form₃ x)⁻¹) (u.outerPieceArguments D s).form₂) ((S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D.spacingAt x) x +
      (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig (AdF1 (fun x ↦ (m.firstGauge D B₀ 𝔄 (u.outerPieceArguments D s).form₃ x)⁻¹) (u.outerPieceArguments D s).form₂) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x
  /-- The hypotheses of the two configurations. -/
  firstArgument : ∃ A' : Form1 N C.size, S.A.h𝒳.IsFirstArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) B.hr K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ν.C₃ t τ₀ ε ν.ϑ₁ B₀ 𝔄 A' (u.outerPieceArguments D s)
  secondArgument : S.A.h𝒳.IsSecondArgument S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ D.Y₂ S.A.centre.box m.Zr₂ (S.A.centre.chainOf S.ξ.treated fc) t τ₀ tΛ (ν.C₂₄ * (C.M : ℝ) ^ 7 * ε) (32000 * K.B₈ * (C.M : ℝ) ^ 7 * ε) ς B₀ g 𝔄 (u.outerPieceArguments D s) (m.firstGauge D B₀ 𝔄 (u.outerPieceArguments D s).form₃)

/-- **The first two links at the pairs of an argument** (Core, `prop:membership-operation`, `prop:boundary-fields`, `prop:chain-membership`(i)): let `m` be maps of the first two links for the numbers `t`, `t_Λ`, which are with `τ₀` at most a multiple of `Mρ_{1,n}`, with a factor which is chosen before the block size `M`. For small couplings, at every pair of an argument with a base for the two links with the constant `τ₀`, there is a frame of the first configuration, as a function of the parameters of the first field, such that the point of the chain over the pair
with this frame has the properties `OperationSetting.IsLinkPoint` at all parameters of the pieces, with `ς` a multiple of `ρ_{0,n}` and `Mς ≤ ϑ₄`. The constants have the order of `eq:boundary-constants`: `C_b` before `M`, and `M` before the factor of `ς`. -/
theorem forSmall_linkPoint [ConnectedSpace G.carrier] (B : OperationBase G) (hβ : B.βd = 1 / 2) {A₀ : ArgumentNumbers} (hA₀ : A₀.Supplies B.hG B.L) (b₀ : OperationConstants G B → ℝ) (ν : OperationConstants G B → LinkNumbers (N := N)) (κ : OperationConstants G B → ℝ → ℝ) :
    ∃ (w₀ m₀ : ℕ) (ε₀ : ℝ) (e₀ : OperationConstants G B → ℝ → ℕ) (Cr : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, K.AreWalkNumbers w₀ → m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, Cr K.sizeFree ≤ Cb → e₀ K.sizeFree Cb ≤ K.e →
      ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 ≤ c → 15 * c ≤ K.cb → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ K.Cρ * T.Cα₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), C.M * (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ≤ (ν K.sizeFree).ϑ₄ ∧
          ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G) (q : PairSize) (p : PairData S.Φ.D₀.toSeqDom N) (Fp : BaseForms N S.Φ.D₀.toSeqDom), S.IsMember q Cb 𝒟 Yp fc p Fp →
          ∀ D ∈ 𝒟, ∀ (t tΛ τ₀ : ℝ), t ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n → 0 ≤ tΛ → tΛ ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n → 3 * S.Φ.ρ.ρ₁ n ≤ τ₀ → τ₀ ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * S.Φ.ρ.ρ₁ n →
          ∀ m : S.LinkMaps, S.IsLinkMaps fc D (ν K.sizeFree) (Cb * S.Φ.ρ.ρ₁ n) t tΛ m →
            S.A.h𝒳.IsFirstCentre S.A.hL S.A.𝔫 S.A.R S.A.size K.ν D.Y₃ S.A.centre.box m.Zr (S.A.centre.chainOf S.ξ.treated fc) t →
          ∀ (W₀ : Config N C.size) (form₀ 𝔄 : Form1 N C.size) (g₀ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), form₀ = Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.base) → W₀ = expMul (C.spacing 0 : ℂ) form₀ (S.A.centre.chainOf S.ξ.treated fc).base.toConfig →
            𝔄 = logForm (S := C.toScales) W₀ (p.Ub.cast S.Φ.D₀.size_eq_N0.symm) →
            (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr τ₀ ⟨W₀, form₀, g₀⟩ →
            (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).IsFlowBase S.A.𝔫.cubeTest.hG K.ν (SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base) m.Zr₂ τ₀ ⟨W₀, form₀, g₂⟩ →
            ∃ F₃ : ((C.pi n S.t.1.label.ord_le).Idx → ℂ) → PairFrame N C.size, ∀ u : S.A.TermPiecePoint, u.F = S.firstFrame Yp p Fp → u.f = fc → u.frame₃ D = F₃ →
              ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), S.IsLinkPoint fc D (ν K.sizeFree) m (b₀ K) (Cb * S.Φ.ρ.ρ₁ n) t tΛ τ₀ (Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n) ⟨W₀, form₀, g₀⟩ g₂ 𝔄 u s := by
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le B.hL
  obtain ⟨w₁, e₁, Cr₁, Ch₁, H₁⟩ := forSmall_firstField B hβ hA₀ b₀
  obtain ⟨KΛ, hKΛ, H₂⟩ := forSmall_secondField B hβ hA₀
  obtain ⟨Cm, hCm⟩ : ∃ Cm : OperationConstants G B → ℝ → ℝ, Cm = fun K Cb ↦ 3 * (|κ K Cb| * |K.Cρ|) + 2 * K.cb + (32000 * |K.B₈| + (ν K).C₂₄ + KΛ) * (|Cb| * |K.Cρ|) := ⟨_, rfl⟩
  obtain ⟨w₂, m₂, ε₂, e₂, Ch₂, hε₂, H₂⟩ := H₂ b₀ (fun K ↦ (ν K).K₁) Cm fun K ↦ (ν K).one_le.2.2.2
  obtain ⟨Cs, hCs⟩ : ∃ Cs : OperationConstants G B → ℝ → ℝ, Cs = fun K Cb ↦ 3 * (|κ K.sizeFree Cb| * (B.L : ℝ) ^ K.e * |K.Cρ|) + 3 * K.cb + (32000 * |K.B₈| + (ν K.sizeFree).C₂₄) * ((B.L : ℝ) ^ K.e) ^ 7 * (|Cb| * |K.Cρ|) + |K.Cρ| + |Ch₁ K Cb| * |K.Cρ| + |Ch₂ K Cb| := ⟨_, rfl⟩
  refine ⟨max w₁ w₂, m₂, ε₂, fun K Cb ↦ max (e₁ K Cb) (e₂ K Cb), fun K ↦ max (Cr₁ K) (max (2 * K.Cα) (2 * (ν K).C₃)), Cs, hε₂, fun K hW hm hε Cb hCb he T f c ϖ hf hc hc' hϖ h₁ h₂ h₃ hρ ↦ ?_⟩
  have hW₁ : K.AreWalkNumbers w₁ := ⟨(le_max_left _ _).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hW₂ : K.AreWalkNumbers w₂ := ⟨(le_max_right _ _).trans hW.cutoff, hW.radius, hW.blockSize⟩
  have hCb₁ : Cr₁ K.sizeFree ≤ Cb := (le_max_left _ _).trans hCb
  have hCbα : 2 * K.Cα ≤ Cb := (le_max_left _ _).trans ((le_max_right _ _).trans hCb)
  have hCb₃ : 2 * (ν K.sizeFree).C₃ ≤ Cb := (le_max_right _ _).trans ((le_max_right _ _).trans hCb)
  have hCb₀ : 0 < Cb := by linarith only [hCbα, K.hCα]
  obtain ⟨hϑ₁, hϑ₄⟩ := (ν K.sizeFree).pos
  obtain ⟨hC₃, hC₂₄, -, hK₁⟩ := (ν K.sizeFree).one_le
  have hB₈ : 1 ≤ K.B₈ := K.hfree.one_le
  have hcb := K.hcb
  have hf₀ : 0 < f := one_pos.trans_le hf
  -- the numbers
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₁ : 1 ≤ M := hM ▸ one_le_pow₀ (Nat.one_le_cast.2 hL₀)
  have hM₀ : 0 < M := one_pos.trans_le hM₁
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = |κ K.sizeFree Cb| := ⟨_, rfl⟩
  have hk₀ : 0 ≤ k := hk ▸ abs_nonneg _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = |K.Cρ| := ⟨_, rfl⟩
  have hr₀ : 0 ≤ r := hr ▸ abs_nonneg _
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = |Ch₁ K.sourceFree Cb| := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ, x₂ = |Ch₂ K.sourceFree Cb| := ⟨_, rfl⟩
  have hx₁₀ : 0 ≤ x₁ := hx₁ ▸ abs_nonneg _
  have hx₂₀ : 0 ≤ x₂ := hx₂ ▸ abs_nonneg _
  obtain ⟨Z, hZe⟩ : ∃ Z : ℝ, Z = Cs K.sourceFree Cb := ⟨_, rfl⟩
  have hB₈a : |K.B₈| = K.B₈ := abs_of_pos (one_pos.trans_le hB₈)
  have hCba : |Cb| = Cb := abs_of_pos hCb₀
  have hZ : Z = 3 * (k * M * r) + 3 * K.cb + (32000 * |K.B₈| + (ν K.sizeFree).C₂₄) * M ^ 7 * (|Cb| * r) + r + x₁ * r + x₂ := by
    rw [hZe, hCs, hk, hM, hr, hx₁, hx₂]
    rfl
  rw [hB₈a, hCba] at hZ
  obtain ⟨Y, hYe⟩ : ∃ Y : ℝ, Y = Cm K.sizeFree Cb := ⟨_, rfl⟩
  have hY : Y = 3 * (k * r) + 2 * K.cb + (32000 * |K.B₈| + (ν K.sizeFree).C₂₄ + KΛ) * (|Cb| * r) := by
    rw [hYe, hCm, hk, hr]
    rfl
  rw [hB₈a, hCba] at hY
  have hB₈₀ : 0 ≤ K.B₈ := zero_le_one.trans hB₈
  have hC₂₄₀ : 0 ≤ (ν K.sizeFree).C₂₄ := zero_le_one.trans hC₂₄
  have y₁ : 0 ≤ k * M * r := by positivity
  have y₂ : 0 ≤ 32000 * K.B₈ * M ^ 7 * (Cb * r) := by positivity
  have y₃ : 0 ≤ (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) := by positivity
  have y₄ : 0 ≤ x₁ * r := mul_nonneg hx₁₀ hr₀
  have hZ' : Z = 3 * (k * M * r) + 3 * K.cb + 32000 * K.B₈ * M ^ 7 * (Cb * r) + (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) + r + x₁ * r + x₂ := by rw [hZ]; ring
  have hZ₀ : 0 < Z := by linarith only [hZ', y₁, y₂, y₃, y₄, hcb, hr₀, hx₂₀]
  have hY₀ : 0 ≤ Y := by rw [hY]; positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + M * Z + Z + Y * M ^ 7 := ⟨_, rfl⟩
  have q₁ : 0 ≤ M * Z := mul_nonneg hM₀.le hZ₀.le
  have q₂ : 0 ≤ Y * M ^ 7 := mul_nonneg hY₀ (pow_nonneg hM₀.le _)
  have hQ₀ : 0 < Q := by linarith only [hQ, q₁, q₂, hZ₀]
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = min (min (ν K.sizeFree).ϑ₁ (ν K.sizeFree).ϑ₄) (regAvgSmallConst G B.r B.L) := ⟨_, rfl⟩
  have hd₀ : 0 < d := hd ▸ lt_min (lt_min hϑ₁ hϑ₄) (regAvgSmallConst_pos G B.hr.pos hL₀)
  have hd₁ : d ≤ (ν K.sizeFree).ϑ₁ := hd ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ (ν K.sizeFree).ϑ₄ := hd ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d ≤ regAvgSmallConst G B.r B.L := hd ▸ min_le_right _ _
  have hτ : 0 < d / Q := div_pos hd₀ hQ₀
  have hle {x e : ℝ} (hx : x ≤ d / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ d :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ d hQ₀.ne').le)
  refine (((forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8).and ((forSmall_layerRadii T (by linarith only [h₁, h₂]) (by linarith only [h₂]) hτ).and (forSmall_secondRadius T (by linarith only [h₁]) (by linarith only [h₁, h₂]) (by linarith only [h₂]) h₃))).and
    ((H₁ K hW₁ Cb hCb₁ ((le_max_left _ _).trans he) T f c ϖ hf hϖ h₁ h₂ h₃ hρ).and (H₂ K hW₂ hm hε Cb hCb₀.le ((le_max_right _ _).trans he) T f c ϖ hf hϖ h₁ h₂ h₃))).mono fun a C hnum n S ↦ ?_
  obtain ⟨⟨⟨hpos, hsm, -, -, hR⟩, ⟨hmα₀, -⟩, hmα₁, hrat⟩, H₁, H₂⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hv : S.Φ.ρ.IsValid N S.Φ.D₀.toSeqDom.L := S.hΦ.valid
  -- the radii
  have hρ₀e (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₀ i = a.α₀ i / f := by rw [S.hρ]; change a.α₀ (min i C.k) / f = _; rw [min_eq_left (hi.trans hn)]
  have hρ₁e (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₁ i = a.α₁ i / f := by rw [S.hρ]; change a.α₁ (min i C.k) / f = _; rw [min_eq_left (hi.trans hn)]
  have hmono₀ (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ n := by rw [hρ₀e i hi, hρ₀e n le_rfl]; exact div_le_div_of_nonneg_right (hmα₀ i n hi hn) hf₀.le
  have hmono₁ (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₁ i ≤ S.Φ.ρ.ρ₁ n := by rw [hρ₁e i hi, hρ₁e n le_rfl]; exact div_le_div_of_nonneg_right (hmα₁ i n hi hn) hf₀.le
  obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  obtain ⟨ρ'', hρ''⟩ : ∃ ρ'' : ℝ, ρ'' = S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hρ₀ : 0 ≤ ρ' := hρ' ▸ hv.ρ₀_nonneg n
  have hρ₁ : 0 ≤ ρ'' := hρ'' ▸ hv.ρ₁_nonneg n
  have hρr : ρ'' ≤ r * ρ' := by
    have j₁ : a.α₁ n ≤ K.Cρ * a.α₀ n := hrat K.Cρ hρ n hn
    have j₂ : a.α₁ n ≤ r * a.α₀ n := j₁.trans (mul_le_mul_of_nonneg_right (hr ▸ le_abs_self _) (hpos n hn).2.2.2.2.1.le)
    rw [hρ'', hρ', hρ₁e n le_rfl, hρ₀e n le_rfl, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right j₂ hf₀.le
  have hρs : ρ' ≤ d / Q := by
    rw [hρ', hρ₀e n le_rfl]
    exact (div_le_self (hpos n hn).2.2.2.2.1.le hf).trans (hsm n hn).2.2.2.1
  -- the bounds of the sums
  have s₁ : Z * ρ' ≤ d := hle hρs hZ₀.le (by linarith only [hQ, q₁, q₂])
  have s₂ : M * (Z * ρ') ≤ d := by
    rw [← mul_assoc]
    exact hle hρs q₁ (by linarith only [hQ, q₂, hZ₀])
  have s₃ : Y * M ^ 7 * ρ' ≤ d := hle hρs q₂ (by linarith only [hQ, q₁, hZ₀])
  have s₄ : ρ' ≤ d := by
    have j := hle hρs zero_le_one (by linarith only [hQ, q₁, q₂, hZ₀])
    rwa [one_mul] at j
  rw [← hZe, ← hρ', ← hρ'', hCM]
  refine ⟨s₂.trans hd₂, fun 𝒟 Yp fc q p Fp hA D hD t tΛ τ₀ ht htΛ₀ htΛ hτ hτ' m hm hcen W₀ form₀ 𝔄 g₀ g₂ hform hWe h𝔄 hB hB₂ ↦ ?_⟩
  have hτ₀ : 0 ≤ τ₀ := (mul_nonneg (by norm_num) hρ₁).trans hτ
  have ht₀ : 0 ≤ t := hcen.nonneg
  -- the single summands
  have hkM {x : ℝ} (hx : x ≤ κ K.sizeFree Cb * (B.L : ℝ) ^ K.e * ρ'') : x ≤ k * M * r * ρ' := by
    rw [← hM] at hx
    calc x ≤ κ K.sizeFree Cb * M * ρ'' := hx
      _ ≤ k * M * ρ'' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hk ▸ le_abs_self _) hM₀.le) hρ₁
      _ ≤ k * M * (r * ρ') := mul_le_mul_of_nonneg_left hρr (mul_nonneg hk₀ hM₀.le)
      _ = k * M * r * ρ' := by ring
  have t₁ := hkM ht
  have t₂ := hkM htΛ
  have t₃ := hkM hτ'
  obtain ⟨ε, hε'⟩ : ∃ ε : ℝ, ε = Cb * ρ'' := ⟨_, rfl⟩
  rw [← hε'] at hm ⊢
  have hε₀ : 0 ≤ ε := hε' ▸ mul_nonneg hCb₀.le hρ₁
  have hεr : ε ≤ Cb * r * ρ' := by
    rw [hε', mul_assoc]
    exact mul_le_mul_of_nonneg_left hρr hCb₀.le
  have t₄ : 32000 * K.B₈ * M ^ 7 * ε ≤ 32000 * K.B₈ * M ^ 7 * (Cb * r) * ρ' := by
    rw [mul_assoc (32000 * K.B₈ * M ^ 7)]
    exact mul_le_mul_of_nonneg_left hεr (by positivity)
  have t₅ : (ν K.sizeFree).C₂₄ * M ^ 7 * ε ≤ (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) * ρ' := by
    rw [mul_assoc ((ν K.sizeFree).C₂₄ * M ^ 7)]
    exact mul_le_mul_of_nonneg_left hεr (by positivity)
  have t₆ : Ch₁ K.sourceFree Cb * ρ'' ≤ x₁ * r * ρ' := by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hx₁ ▸ le_abs_self _) hρ₁).trans (mul_le_mul_of_nonneg_left hρr hx₁₀)
  have t₇ : Ch₂ K.sourceFree Cb * ρ' ≤ x₂ * ρ' := mul_le_mul_of_nonneg_right (hx₂ ▸ le_abs_self _) hρ₀
  have hZρ : Z * ρ' = 3 * (k * M * r * ρ') + 3 * (K.cb * ρ') + 32000 * K.B₈ * M ^ 7 * (Cb * r) * ρ' + (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) * ρ' + r * ρ' + x₁ * r * ρ' + x₂ * ρ' := by rw [hZ']; ring
  have u₁ : 0 ≤ k * M * r * ρ' := mul_nonneg y₁ hρ₀
  have u₂ : 0 ≤ K.cb * ρ' := mul_nonneg hcb.le hρ₀
  have u₃ : 0 ≤ 32000 * K.B₈ * M ^ 7 * (Cb * r) * ρ' := mul_nonneg y₂ hρ₀
  have u₄ : 0 ≤ (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) * ρ' := mul_nonneg y₃ hρ₀
  have u₅ : 0 ≤ r * ρ' := mul_nonneg hr₀ hρ₀
  have u₆ : 0 ≤ x₁ * r * ρ' := mul_nonneg y₄ hρ₀
  have u₇ : 0 ≤ x₂ * ρ' := mul_nonneg hx₂₀ hρ₀
  -- the number of the first link
  obtain ⟨ς, hς⟩ : ∃ ς : ℝ, ς = Y * M ^ 7 * ρ' := ⟨_, rfl⟩
  have hMM : M ≤ M ^ 7 := le_self_pow₀ hM₁ (by norm_num)
  have hM7 : 1 ≤ M ^ 7 := one_le_pow₀ hM₁
  have v₁ : k * M * r * ρ' ≤ k * r * M ^ 7 * ρ' := by
    refine mul_le_mul_of_nonneg_right ?_ hρ₀
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_left hMM (mul_nonneg hk₀ hr₀)
  have v₂ : K.cb * ρ' ≤ K.cb * M ^ 7 * ρ' := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hcb.le hM7) hρ₀
  have v₃ : KΛ * M * ε ≤ KΛ * M ^ 7 * (Cb * r) * ρ' := by
    calc KΛ * M * ε ≤ KΛ * M ^ 7 * ε := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMM hKΛ) hε₀
      _ ≤ KΛ * M ^ 7 * (Cb * r * ρ') := mul_le_mul_of_nonneg_left hεr (mul_nonneg hKΛ (zero_le_one.trans hM7))
      _ = _ := by ring
  have v₄ : 0 ≤ KΛ * M * ε := mul_nonneg (mul_nonneg hKΛ hM₀.le) hε₀
  have hςe : ς = 3 * (k * r * M ^ 7 * ρ') + 2 * (K.cb * M ^ 7 * ρ') + 32000 * K.B₈ * M ^ 7 * (Cb * r) * ρ' + (ν K.sizeFree).C₂₄ * M ^ 7 * (Cb * r) * ρ' + KΛ * M ^ 7 * (Cb * r) * ρ' := by rw [hς, hY]; ring
  have v₅ : 0 ≤ 32000 * K.B₈ * M ^ 7 * ε := by positivity
  have v₆ : 0 ≤ (ν K.sizeFree).C₂₄ * M ^ 7 * ε := by positivity
  have hsum : t + tΛ + τ₀ + 2 * (K.cb * ρ') + 32000 * K.B₈ * M ^ 7 * ε + (ν K.sizeFree).C₂₄ * M ^ 7 * ε + KΛ * M * ε ≤ ς := by linarith only [hςe, t₁, t₂, t₃, t₄, t₅, v₁, v₂, v₃]
  have hςϑ : ς ≤ (ν K.sizeFree).ϑ₁ := (hς ▸ s₃).trans hd₁
  -- the pair
  have hR' : 8 ≤ C.R n := hR n hn
  obtain ⟨-, hmv₂, -, hmv₄⟩ := hA.move hR' hc hc' hD (W₀ := W₀) (𝔄₀ := 𝔄) (by rw [hWe, hform]) h𝔄
  obtain ⟨X, hX⟩ : ∃ X : Config N C.size, X = (S.firstFrame Yp p Fp).pairConfig := ⟨_, rfl⟩
  have hXp : X = p.Ub.cast S.Φ.D₀.size_eq_N0.symm := by
    funext μ x
    rw [Config.cast_apply_eq, hX, congrFun (congrFun (S.pair_firstFrame Yp p Fp).1 μ) (x.cast S.Φ.D₀.size_eq_N0.symm.symm), Config.cast_apply_eq, Site.cast_cast, Site.cast_rfl]
  obtain ⟨H₃, hH₃⟩ : ∃ H₃ : (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) → Form1 N C.size, H₃ = fun s ↦ S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s) := ⟨_, rfl⟩
  obtain ⟨A, hAe⟩ : ∃ A : Form1 N C.size → Form1 N C.size → (Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) → S.t.1.label.ChainArguments N, A = fun H₁' H₂' s ↦ S.A.h𝒳.pairArguments S.A.hL S.A.𝔫 S.A.R S.A.size S.A.centre X fc H₁' H₂' (H₃ s) := ⟨_, rfl⟩
  have hAc (H₁' H₂' s) : (A H₁' H₂' s).config = X := by rw [hAe]; rfl
  have hA₃ (H₁' H₂' s) : (A H₁' H₂' s).form₃ = H₃ s := by rw [hAe]; rfl
  have hA₂ (H₁' H₂' s) : (A H₁' H₂' s).form₂ = H₂' := by rw [hAe]; rfl
  have hAV (H₁' H₂' s) (X' : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX' : X' ∈ S.ξ.treated) (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ S.t.1.label.treatedBoxBonds (S.op n) X') :
      (A H₁' H₂' s).cutReference n b.1 b.2 = S.t.1.label.boxPairReferenceAt (S.op n) X' S.A.𝔫 (S.A.R X') S.A.size (S.A.centre.box X') (C.complexAverages (A H₁' H₂' s).config n) n b.1 b.2 := by
    rw [hAe]
    exact Label.AreSmallOld.cutReference_pairArguments hX' hb
  have hAb (H₁' H₂' s) (X' : Finset (C.pi n S.t.1.label.ord_le).Idx) (hX' : X' ∈ S.ξ.treated) (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ S.t.1.label.treatedBoxBonds (S.op n) X') :
      (A H₁' H₂' s).boxField b.1 b.2 = S.t.1.label.boxPairBackgroundAt (S.op n) X' S.A.𝔫 (S.A.R X') S.A.size (S.A.centre.box X') (C.complexAverages (A H₁' H₂' s).config n) b.1 b.2 := by
    rw [hAe]
    simp only [Label.AreSmallOld.pairArguments]
    exact S.A.h𝒳.glueBoxes_of_mem hX' hb
  -- the first field
  have hone (s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) := H₁ n S 𝒟 Yp fc q p Fp hA D hD s hs
  have hfm (s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) (μ x) : H₃ s μ x ∈ G.lieC ∧ C.spacing 0 * ‖H₃ s μ x‖ ≤ Ch₁ K.sourceFree Cb * ρ'' := by
    rw [hH₃, hρ'']
    exact (hone s hs).2.1 μ x
  have hfl (s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) := (hone s hs).2.2
  have hH₃' (s) : S.A.h𝒳.domainFirstField S.A.hL S.A.𝔫 S.A.R S.A.size D S.A.centre S.A.E (S.firstFrame Yp p Fp) (pieceParameters D s) = H₃ s := by rw [hH₃]
  simp only [hH₃'] at hfl
  -- the hypotheses of the first configuration
  have hfa (H₁' H₂' s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) := hA.isFirstArgument (C₃ := (ν K.sizeFree).C₃) (ε := ε) (Zr := m.Zr) (t := t) (τ₀ := τ₀) (h := Ch₁ K.sourceFree Cb * ρ'') (ϑ₁ := (ν K.sizeFree).ϑ₁) (g₀ := g₀) (A := A H₁' H₂' s) (A' := Form1.cast S.Φ.D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet S.Φ.D₀.toSeqDom p.X) Fp.A)) hR' hc hc' hmono₀ hmono₁
    (zero_le_one.trans hC₃) hCb₃ hCbα (by rw [hε', hρ'']) (hρ' ▸ s₄.trans hd₃) hD hform hWe h𝔄 rfl hτ₀ hB ((hAc H₁' H₂' s).trans hXp) (fun X' hX' _ b hb ↦ hAb H₁' H₂' s X' hX' b hb) (by rw [hA₃]; exact hfm s hs) (by rw [hA₃]; exact hfl s hs)
    (by rw [hCM, ← hρ']; linarith only [hsum, hςϑ, htΛ₀, v₄, v₆]) (by rw [← hρ', ← hρ'']; linarith only [s₁, hd₁, hZρ, hρr, t₆, u₁, u₂, u₃, u₄, u₇])
  have hsrc (s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) := S.isSourceBound (Y := D.Y₃) (Z := S.A.centre.chainOf S.ξ.treated fc) (𝔄 := 𝔄) (H := H₃ s) hmono₀ hmv₄ (hfl s hs)
  rw [← hρ'] at hsrc
  have hout (s) (hs : s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁)) := hm.firstOutput τ₀ ς ⟨W₀, form₀, g₀⟩ 𝔄 _ (A 0 0 s) (hfa 0 0 s hs) (fun X' hX' _ b hb ↦ hAV 0 0 s X' hX' b hb) (2 * (K.cb * ρ')) (by linarith only [u₂]) (by rw [hA₃]; exact hsrc s hs)
    (by rw [hCM]; linarith only [hsum, ht₀, htΛ₀, v₄, v₆]) hςϑ
  simp only [hA₃] at hout
  have hςm : ς = Cm K.sizeFree Cb * ((B.L : ℝ) ^ K.e) ^ 7 * S.Φ.ρ.ρ₀ n := by rw [hς, hYe, hM, hρ']
  -- the frame of the first configuration
  have key (σ : (C.pi n S.t.1.label.ord_le).Idx → ℂ) : ∃ F : PairFrame N C.size, ∀ s ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), (pieceParameters D s).s₃ = σ →
      F.gauge = m.firstGauge D ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s) ∧
      F.pairConfig = S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (A 0 0 s) ∧
      (∀ μ x, F.pairEntry (C.spacing 0 : ℂ) μ x = current (C.spacing 0 : ℂ) S.A.𝔫.cubeTest.hG (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated fc) (A 0 0 s)) μ x) ∧
      (∀ μ x, F.config μ x ∈ G.complexified) ∧
      (∀ b : ℝ, 1 ≤ b → b ≤ b₀ K →
        outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsCubeFieldDefined S.A.E.outer.shrink (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ F (shrink 1 D.Y₃) ∧
        outerWalkSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams, S.A.E.eW_le].IsSmallCubeData S.A.E.outer (S.t.1.label.chainFieldCentre (S.op n).toOperationParams S.ξ.treated D.Y₃) (pieceParameters D s).s₂ F b
          (S.A.h𝒳.secondFieldRows S.A.hL S.A.𝔫.toBoundaryParams S.A.E.eW_le (A 0 0 s).cutReference (A 0 0 s).config F.pairConfig)) ∧
      (∀ μ x, S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer (A 0 0 s).cutReference (A 0 0 s).config F μ x ∈ G.lieC) ∧
      (∀ μ x, C.spacing 0 * ‖AdF1 (m.firstGauge D ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s))⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer (A 0 0 s).cutReference (A 0 0 s).config F) μ x‖ ≤ Ch₂ K.sourceFree Cb * ρ') ∧
      ∀ x ∈ (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).plusSites, x ∈ siteNbhd ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
        unitNorm ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
            (AdF1 (m.firstGauge D ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s))⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer (A 0 0 s).cutReference (A 0 0 s).config F)) ((S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).D.spacingAt x) x +
          (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).unitHolder K.ν.βd ((SupportField.restrict (S.A.h𝒳.secondSetting S.A.𝔫.toBoundaryParams S.A.hL ((C.pi n S.t.1.label.ord_le).unionSites D.Y₂)).X (S.A.centre.chainOf S.ξ.treated fc).base).extend 1).toConfig
            (AdF1 (m.firstGauge D ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s))⁻¹ (S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer (A 0 0 s).cutReference (A 0 0 s).config F)) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x := by
    by_cases hσ : ∃ s₀ ∈ ball (0 : Fin 3 → (C.pi n S.t.1.label.ord_le).Idx → ℂ) (Real.exp K.κ₁), (pieceParameters D s₀).s₃ = σ
    · obtain ⟨s₀, hs₀, hσ₀⟩ := hσ
      obtain ⟨F, f₁, f₂, f₃, f₄, f₅⟩ := H₂ n S 𝒟 Yp fc q p Fp hA D hD m.Zr (A 0 0 s₀) W₀ form₀ 𝔄 (m.firstForm ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s₀)) g₀ (m.firstGauge D ⟨W₀, form₀, g₀⟩ 𝔄 (H₃ s₀)) m.h₀ K.m.Cfl K.m.Cl (6400 * K.B₈ * (C.M : ℝ) ^ 7 * ε) t ((ν K.sizeFree).C₂₄ * (C.M : ℝ) ^ 7 * ε) τ₀ ς
        hform hWe hcen (hout s₀ hs₀) (fun X' hX' _ b hb ↦ hAV 0 0 s₀ X' hX' b hb) (by rw [hCM]; exact v₆) hτ₀ (by linarith only [hsum, htΛ₀, hτ₀, u₂, v₄, v₅, v₆]) (by rw [hCM]; linarith only [hsum, ht₀, htΛ₀, hτ₀, u₂, v₄, v₅]) (by linarith only [hsum, ht₀, htΛ₀, u₂, v₄, v₅, v₆])
        (by rw [← hρ'', ← hε', ← hM]; linarith only [hsum, ht₀, htΛ₀, hτ₀, u₂, v₅, v₆]) hςm.le
      rw [← hρ'] at f₅
      refine ⟨F, fun s hs hσs ↦ ?_⟩
      have hHH : H₃ s = H₃ s₀ := by
        rw [hH₃]
        simp only [AreSmallOld.domainFirstField]
        rw [hσs, hσ₀]
      have hAA : A 0 0 s = A 0 0 s₀ := by
        rw [hAe]
        simp only [hHH]
      rw [hAA, hHH]
      exact ⟨f₁, f₂, f₃, f₄, f₅ s hs⟩
    · exact ⟨S.firstFrame Yp p Fp, fun s hs h ↦ absurd ⟨s, hs, h⟩ hσ⟩
  choose F₃ hF₃ using key
  refine ⟨F₃, ?_⟩
  rintro ⟨uF, uf, ui, φ₃, φ₂⟩ huF huf hφ₃ s hs
  dsimp only at huF huf hφ₃
  subst huF
  subst huf
  obtain ⟨j₁, j₂, j₃, j₄, j₅, j₆, j₇, j₈⟩ := hF₃ _ s hs rfl
  obtain ⟨u, hu⟩ : ∃ u : S.A.TermPiecePoint, u = ⟨S.firstFrame Yp p Fp, uf, ui, φ₃, φ₂⟩ := ⟨_, rfl⟩
  rw [← hu]
  have huF : u.F = S.firstFrame Yp p Fp := by rw [hu]
  have hfirst : (u.pieceFrames D s).first = F₃ (pieceParameters D s).s₃ := by
    rw [hu, ← hφ₃]
    rfl
  obtain ⟨H₁', H₂', huA, hH₂⟩ : ∃ H₁' H₂' : Form1 N C.size, u.outerPieceArguments D s = A H₁' H₂' s ∧
      H₂' = S.A.h𝒳.secondField S.A.hL S.A.𝔫.toBoundaryParams D.Y₃ (pieceParameters D s).s₂ S.A.E.outer (A 0 0 s).cutReference (A 0 0 s).config (F₃ (pieceParameters D s).s₃) := by
    refine ⟨(u.outerPieceArguments D s).form₁, (u.outerPieceArguments D s).form₂, ?_, ?_⟩
    · rw [hAe, hX, hH₃, hu]
      rfl
    · rw [hAe, hX, ← hfirst, hu]
      rfl
  have hcfg : S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated uf) (A H₁' H₂' s) =
      S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.t.1.label.linkSupport ((C.pi n S.t.1.label.ord_le).unionSites D.Y₃) (S.A.centre.chainOf S.ξ.treated uf) (A 0 0 s) := by
    rw [hAe]
    rfl
  have hcut : (A H₁' H₂' s).cutReference = (A 0 0 s).cutReference := by
    rw [hAe]
    rfl
  exact {
    first := by rw [huF]; exact (hone s hs).1
    first_mem := by rw [huA, hA₃]; exact fun μ x ↦ (hfm s hs μ x).1
    first_le := by rw [huA, hA₃]; exact hfl s hs
    frame_gauge := by rw [hfirst, huA, hA₃]; exact j₁
    frame_config := by rw [hfirst, huA, hcfg]; exact j₂
    frame_entry := by rw [hfirst, huA, hcfg]; exact j₃
    frame_mem := by rw [hfirst]; exact j₄
    second := by rw [hfirst, huA, hcut, huF, ← hX, ← hAc 0 0 s]; exact j₅
    second_mem := by rw [huA, hA₂, hH₂]; exact j₆
    second_le := by rw [huA, hA₂, hA₃, hH₂]; exact j₈
    firstArgument := ⟨_, by rw [huA]; exact hfa H₁' H₂' s hs⟩
    secondArgument := by
      rw [huA, hA₃]
      refine hA.isSecondArgument (A := A H₁' H₂' s) (g₂ := g₂) (Zr₂ := m.Zr₂) (h := Ch₁ K.sourceFree Cb * ρ'') (h' := Ch₂ K.sourceFree Cb * ρ') hR' hc hc' hmono₀ hmono₁ hD hform hWe h𝔄 (by rw [← hρ'']; exact hτ) hB₂ (fun X' hX' _ b hb ↦ hAV H₁' H₂' s X' hX' b hb) (by rw [hA₃]; exact fun μ x ↦ (hfm s hs μ x).2) (by rw [hA₃]; exact hfl s hs)
        (by rw [hA₂, hH₂]; exact fun b _ ↦ j₆ b.1 b.2) (by rw [hA₂, hH₂]; exact j₇) (by rw [hA₂, hH₂]; exact j₈) ?_ ?_
      · rw [hCM, ← hρ']
        linarith only [hZρ, t₁, t₂, t₃, t₄, t₅, u₅, u₆, u₇]
      · rw [← hρ', ← hρ'']
        linarith only [hZρ, hρr, t₆, t₇, u₁, u₂, u₃, u₄] }

end CoreLean.WilsonLoop

end
