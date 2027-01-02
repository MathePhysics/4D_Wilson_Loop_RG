module

public import CoreLean.WilsonLoop.Core.ChainBoundaryFieldDifference
public import CoreLean.WilsonLoop.Core.OperationFirstFamily
public import CoreLean.WilsonLoop.Core.OperationThirdAverages
public import CoreLean.WilsonLoop.Core.PlainChainAtCentre
public import CoreLean.WilsonLoop.Core.PlainChainCentre
public import CoreLean.WilsonLoop.Core.PlainChainMembers
public import CoreLean.WilsonLoop.Core.PlainEvaluation
public import CoreLean.WilsonLoop.Core.PlainOperationRows

@[expose] public section

/-!
# The plain chain of an operation at the members of the family

Core, `def:plain-chain`, `prop:chain-membership`(iii): the plain chain over the base of the chain of an operation, its real centre, and its configurations along the family.

* `OperationFamily.plainConfig`: the third configuration of the plain chain at a member of the family.
* `forSmall_plainCentres`: the real centre of the plain chain.
* `forSmall_plainMembers`: the plain chain at the members.
-/

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Label ParamExp Label.TermPieceChain

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The third configuration of the plain chain** (Core, `def:plain-chain`) at the member `z` of the family of an operation, about its own centre over the base of the chain. It does not depend on the parameters. -/
def OperationFamily.plainConfig {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) (z : ℂ) : Config N C.size :=
  S.A.h𝒳.plainThird S.A.hL S.A.𝔫.toBoundaryParams S.D (S.A.h𝒳.plainChainCentre S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε S.D S.centre) (S.v z).F.pairConfig

/-- The centre of the plain chain of an operation, over the base of its chain. -/
abbrev OperationFamily.plainCentre {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) : S.ℓ.ChainCentre G :=
  S.A.h𝒳.plainChainCentre S.A.hL S.A.𝔫.toBoundaryParams K.nb.Kd K.nb.ε S.D S.centre

/-- **The real centre of the plain chain** (Core, `def:plain-chain`, `lem:chain-far`, "The domain of the third link"): the data of its three links are regular, and the averages of its three configurations on the layers of their sequences are close to those of the base. -/
theorem forSmall_plainCentres [ConnectedSpace G.carrier] (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ S.HasFirstCentre S.D (ϑc K) →
    letI 𝔟 := S.A.𝔫.toBoundaryParams
    letI Zp := S.plainCentre
    letI W₃ := S.Y₃ ∩ (S.ℓ.linkSupport ∪ S.ξ.region)
    letI W₂ := S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)
    (IsRegularData 𝔟.hr (S.A.h𝒳.newSeqOn 𝔟 S.A.hL S.Y₃) W₃ ((S.A.h𝒳.chainNewSeq S.A.hL).plainCentre 𝔟.hr Zp.base Zp.base Zp.field₃ Zp.radius Zp.bound).data K.nb.ε ∧
      ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.newSeqOn 𝔟 S.A.hL S.Y₃).layerBonds i hi ∩ C.bondsWithin i hi W₃) ((Data.averages 𝔟.hr Zp.base).toComplex i) (ϑ K) (C.complexAverages Zp.field₃.toConfig i)) ∧
    (IsRegularData 𝔟.hr (S.A.h𝒳.outerSeqOn 𝔟 S.A.hL S.Y₂) W₂ (outerSeq[S.A.h𝒳, S.A.hL, 𝔟].plainCentre 𝔟.hr Zp.base Zp.field₃ Zp.field₂ Zp.radius Zp.bound).data K.nb.ε ∧
      ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn 𝔟 S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi W₂) ((Data.averages 𝔟.hr Zp.base).toComplex i) (ϑ K) (C.complexAverages Zp.field₂.toConfig i)) ∧
    IsRegularData 𝔟.hr S.seq S.sites (S.ℓ.toDomainSeq.plainCentre 𝔟.hr Zp.base Zp.field₂ Zp.field₁ Zp.radius Zp.bound).data K.nb.ε ∧
      ∀ i (hi : i ≤ C.k), G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) ((Data.averages 𝔟.hr Zp.base).toComplex i) (ϑ K) (C.complexAverages Zp.field₁.toConfig i) := by
  have hϑ' (K : OperationConstants G B) : 0 < min (ϑ K) K.nb.ε := lt_min (hϑ K) K.hε.1
  choose ϑc hϑc H using fun K : OperationConstants G B ↦ B.hKₘ.exists_plainChain_centres B.moved (hϑ' K)
  refine ⟨ϑc, hϑc, (OperationFamily.forSmall_constants B 0 (one_pos : (0 : ℝ) < 1)).mono ?_⟩
  intro K T f c ϖ a C n S ⟨hMc, _, _⟩ ⟨Zr, t, ht, hZr, _⟩
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  rw [← hD₁] at hdom hgr
  obtain ⟨⟨d₃, m₃⟩, ⟨d₂, m₂⟩, d₁, m₁⟩ := H K hMc (S.minimiserSetting hMc) S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ K.nb.Kd K.nb.ε (Z := S.centre) ht hZr.nonneg hZr.isReferenceField hZr.chainStep_eq_one
  exact ⟨⟨d₃.mono (min_le_right _ _), fun i hi ↦ (m₃ i hi).mono subset_rfl (min_le_left _ _)⟩, ⟨d₂.mono (min_le_right _ _), fun i hi ↦ (m₂ i hi).mono subset_rfl (min_le_left _ _)⟩, d₁.mono (min_le_right _ _), fun i hi ↦ (m₁ i hi).mono subset_rfl (min_le_left _ _)⟩

/-- **The plain chain at the members** (Core, `def:plain-chain`, `prop:chain-membership`(iii)): its third configuration is a small move of a regular gauge field, and its averages at a bond with its two cells in the reading set are holomorphic along the family and real at the real members. -/
theorem forSmall_plainMembers [ConnectedSpace G.carrier] (B : OperationBase G) {τ : ℝ} (hτ : 0 < τ) : ∃ ϑc : OperationConstants G B → ℝ, (∀ K, 0 < ϑc K) ∧ ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ S.HasFirstCentre S.D (ϑc K) → S.HasThirdField →
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ V : GField G C.size, SupportField.restrict S.sites V ∈ regularFields S.seq S.sites B.hG τ ∧ S.seq.IsMovedConfig V τ τ (S.plainConfig (y * Complex.I))) ∧
    ∀ m (hm : m ≤ C.k), ∀ b ∈ C.bondsMeeting m hm (S.ℓ.Ω m), C.bondCells hm b ⊆ S.A.readSites ∩ S.ℓ.linkSupport →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (C.complexAverages (S.plainConfig z) m b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      ∀ᶠ x : ℝ in 𝓝 0, C.complexAverages (S.plainConfig x) m b.1 b.2 ∈ G.carrier := by
  obtain ⟨c₀, ϱ, A, hc₀, hA, H⟩ := B.hKₘ.exists_plainChain_members B.moved
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  obtain ⟨ϑ₁, hϑ₁, H₁⟩ := forSmall_plainCentres B (ϑ := fun _ ↦ 1) fun _ ↦ one_pos
  obtain ⟨ϑ₂, hϑ₂, H₂⟩ := forSmall_firstFamily B (ρ := fun K ↦ K.nb.ε / A) fun K ↦ div_pos K.hε.1 hA₀
  refine ⟨fun K ↦ min (ϑ₁ K) (ϑ₂ K), fun K ↦ lt_min (hϑ₁ K) (hϑ₂ K), (((OperationFamily.forSmall_constants B ϱ (c₀ := min c₀ (τ / A)) (lt_min hc₀ (div_pos hτ hA₀))).and H₁).and H₂).mono ?_⟩
  intro K T f c ϖ a C n S ⟨⟨⟨hMc, hϱ, hε⟩, hcen⟩, hfam⟩ hfc _
  obtain ⟨⟨d₃, -⟩, ⟨d₂, -⟩, d₁, -⟩ := hcen (hfc.mono (min_le_left _ _))
  obtain ⟨U₀, A₀, hU₀, hmv⟩ := hfam (hfc.mono (min_le_right _ _))
  obtain ⟨hε₁, hε₂⟩ := le_min_iff.1 hε
  have hετ : A * K.nb.ε ≤ τ := (le_div_iff₀' hA₀).1 hε₂
  have hAρ : A * (K.nb.ε / A) = K.nb.ε := mul_div_cancel₀ K.nb.ε hA₀.ne'
  have hετ' : A * (K.nb.ε / A) ≤ τ := hAρ.trans_le ((le_mul_of_one_le_left K.hε.1.le hA).trans hετ)
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  have hD₁ : S.D.Y₁ = S.A.Y₁ := (hg.outerStageDomains (D := S.D) hpst).1
  obtain ⟨hdom, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  rw [← hD₁] at hdom hgr
  rw [← K.hKd] at H
  obtain ⟨r₁, m₁, f₁, -⟩ := H hMc hϱ (S.minimiserSetting hMc) S.A.h𝒳 S.A.hL hdom ⟨he₁, hgr⟩ (Z := S.centre) (ε := K.nb.ε) K.hε.1 hε₁ d₃ d₂ d₁ (U := fun z ↦ (S.v z).F.pairConfig) (U₀ := U₀) (A₀ := A₀) (ρ := K.nb.ε / A) (div_pos K.hε.1 hA₀).le hAρ.le hU₀ hmv
  refine ⟨fun y hy ↦ ⟨S.plainCentre.field₁, regularFields_mono hετ r₁, (m₁ y hy).mono hετ' hετ'⟩, fun m hm b hb hbc ↦ ?_⟩
  obtain ⟨hbs, hbW⟩ := S.mem_bondsMeeting_seq m hm b hb hbc
  exact ⟨fun y hy ↦ f₁.analytic y hy m hm b hbs hbW, f₁.real.mono fun x hx ↦ hx m hm b hbs hbW⟩

end CoreLean.WilsonLoop

end
