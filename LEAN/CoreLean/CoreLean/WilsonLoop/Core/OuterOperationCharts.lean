module

public import CoreLean.WilsonLoop.Core.FamilyMoveField
public import CoreLean.WilsonLoop.Core.LinkDomains
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.SecondLinkCharts
public import CoreLean.WilsonLoop.Core.SecondOutputBounds
public import CoreLean.WilsonLoop.Core.ThirdLinkCharts

/-!
# The charts of the family of an operation

Core, `def:chain-pair`, `prop:second-configuration`, `prop:third-configuration`, `lem:third-exists`.

* `forSmall_linkCharts`: the same for an arbitrary second link of the operation, each statement under its own hypothesis on the third field.
* `forSmall_outerCharts`: the data of the second and the third link along the family are moves of those of the centres, and the second configuration has charts over the gauge field of the centre.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- **The charts of a second link** (Core, `def:chain-pair`, `lem:third-exists`): for small couplings, at a member of the segment at which the third field has values in `𝔤^c` and is at most `t₁` in the units of the layers, the data of the third link are moves of those of the centre, and the second configuration has charts over the gauge field of the centre. The data of the second link are moves of those of its centre, and the pairs are a family of moves of the gauge field. If the third field is holomorphic along the family and real at the real members, then the second configurations are a family of moves too. The second field of the centre is a move of the gauge field as well, and the transformations at the centre and at the members are close to one transformation `q` with values in `G`. -/
theorem forSmall_linkCharts (B : OperationBase G) {rF : ℝ} (hrF : 0 < rF) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.SecondLink,
    ∀ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) → ∀ TX : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), TX = C.toScales.toTorus S.pairSites₂ → ∃ (U₀ U₁ : GField G C.size) (Bf A₁ : ℂ → Form1 N C.size),
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args (y * Complex.I)).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args (y * Complex.I)).form₁ b.1 b.2‖ ≤ S.t₁) →
        (∀ i (hi : i ≤ C.k), G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) (ϑ K) (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) i)) ∧
        (∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, C.PlaqLeOnBlocks hi b S.centre.base (ϑ K) ∧ (b ∉ S.ℓ.toDomainSeq.layerBonds i hi → ∃ u : Site C.size → G.carrier, IsBaseStepChart (S := C.toScales) hi b S.centre.base u S.centre.field₂.toConfig (ϑ K) ∧ IsBaseStepChart (S := C.toScales) hi b S.centre.base u (S.ℓ.toDomainSeq.gaugedMove (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I))) (ϑ K)) ∧ (b ∈ S.ℓ.toDomainSeq.layerBonds i hi → b ∉ C.bondsMeeting i hi (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1) → (∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, b ∈ C.bondsWithin i hi (S.ℓ.componentInterior X) → G.IsMoveOn {b} ((S.centre.labelData X).toComplex i) (ϑ K) ((S.args (y * Complex.I)).labelData X i)) ∧ ((∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, b ∉ C.bondsWithin i hi (S.ℓ.componentInterior X)) → EqOnBondsIn (C.bondCells hi b) (S.args (y * Complex.I)).config (L.argument (y * Complex.I)) ∧ EqOnBondsIn (C.bondCells hi b) S.centre.base.toConfig S.realField ∧ ∀ a ∈ bondsIn (C.bondCells hi b), (a.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TX) a.1 ∧ ∃ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (a.2.cast S.Φ.D₀.size_eq_N0) ∧ i ≤ m + 1) ∨ L.argument (y * Complex.I) a.1 a.2 = S.realField a.1 a.2))) ∧
        ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G (ϑ K) (ϑ K) (C.spacing j) (S.outerSites ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F (S.args (y * Complex.I)).form₁ (L.k₂ (y * Complex.I)) (S.config₂ (y * Complex.I))) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) (ϑ K) (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args (y * Complex.I)).cutReference (S.args (y * Complex.I)).config) (S.args (y * Complex.I)).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args (y * Complex.I))) i)) ∧
      (((∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (S.args z).form₁ b.1 b.2) (y * Complex.I)) ∧
          ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args z).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args z).form₁ b.1 b.2‖ ≤ S.t₁) ∧
        ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args x).form₁ b.1 b.2 ∈ G.lie) →
        S.ℓ.toDomainSeq.IsFamilyMoveOn G rF S.outerSites U₀ Bf (fun z ↦ (S.args z).form₁) L.k₂ S.config₂) ∧
      S.ℓ.toDomainSeq.IsFamilyMoveOn G rF S.sites U₁ A₁ (fun _ ↦ 0) (fun _ _ ↦ 1) (fun z ↦ (S.args z).config) ∧
      -- the second field of the centre, and the transformations at the centre and at the members
      ∃ (q : Site C.size → G.carrier) (Fc : Form1 N C.size), (∀ x, (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x)) ∧
        (∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G (ϑ K) (ϑ K) (C.spacing j) (S.outerSites ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base Fc S.centre.arguments.form₁ L.kc₂ S.centre.field₂.toConfig) ∧
        (∀ x ∈ S.outerSites, ∃ l ∈ G.lieC, ‖l‖ ≤ ϑ K ∧ L.kc₂ x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) ∧
        ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ S.outerSites, ∃ l ∈ G.lieC, ‖l‖ ≤ ϑ K ∧ L.k₂ (y * Complex.I) x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  -- the constants
  obtain ⟨c₁, K₁, hc₁, hK₁, H₂⟩ := Label.AreSmallOld.exists_isMoveOn_secondLink B.hr B.hG B.L
  obtain ⟨c₂, K₂, hc₂, hK₂, H₃⟩ := Label.AreSmallOld.exists_isMoveOn_thirdLink B.hr B.hG B.L
  obtain ⟨r₀, hr₀, hexp⟩ := G.exists_lieC_eq_expU_of_near
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
  have hK₂' : 0 < K₂ := one_pos.trans_le hK₂
  have hBL : (0 : ℝ) ≤ B.L := Nat.cast_nonneg _
  choose D hD hbd using fun K : OperationConstants G B ↦ Label.AreSmallOld.exists_secondOutput_bounds (G := G) (Cfl := K.m.Cfl) (Cl := K.m.Cl) (C₂₈ := K.m.C₂₈) (cg := K.m.cg) (F := K.ν.boundFactor B.L K.m.Cfl) K.hcol.nonneg K.hlink.nonneg K.hm.2.2 K.hm.1 (FlowNumbers.boundFactor_nonneg K.hcol.nonneg)
  obtain ⟨M, hM₀, hMe⟩ : ∃ M : OperationConstants G B → ℝ, (∀ K, 0 ≤ M K) ∧ ∀ K, M K = (B.L : ℝ) ^ K.e := ⟨_, fun K ↦ pow_nonneg hBL _, fun _ ↦ rfl⟩
  have hD₀ (K) : 0 ≤ D K := zero_le_one.trans (hD K)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : OperationConstants G B → ℝ, ∀ K, Λ K = 41 + 22 * (D K * M K) + (B.L : ℝ) ^ 2 + 2 * (B.L * K.m.C₂₈) + 4 * K.m.C₂₈ + 2 * (K.m.C₂₈ * M K) + 41 * B.L := ⟨_, fun _ ↦ rfl⟩
  have hΛ₀ (K) : 0 < Λ K := by
    have h₁ := mul_nonneg (hD₀ K) (hM₀ K)
    have h₂ := mul_nonneg hBL K.hm.2.2
    have h₃ := mul_nonneg K.hm.2.2 (hM₀ K)
    have h₄ := K.hm.2.2
    rw [hΛ]
    positivity
  obtain ⟨σ, hσ⟩ : ∃ σ : OperationConstants G B → ℝ, ∀ K, σ K = min (min c₁ c₂) (min (min r₀ rF) (min (1 / (1024 * (√N + 1))) (ϑ K / (K₁ + K₂)))) := ⟨_, fun _ ↦ rfl⟩
  have hσ₀ (K) : 0 < σ K := by
    have := hϑ K
    rw [hσ]
    positivity
  have hδ (K : OperationConstants G B) : 0 < σ K / 2 / (Λ K * (K.Cς + 1)) := div_pos (half_pos (hσ₀ K)) (mul_pos (hΛ₀ K) (by linarith only [K.hCς]))
  refine (((forSmall_constants B 0 one_pos).and (forSmall_sizes B hδ)).and (forSmall_thirdNumber B fun K ↦ half_pos (hσ₀ K))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hM, _, _⟩, _, _, hρn⟩, ht₁σ⟩ L Ω hΩ TX hTX
  have hεn := (hρn n le_rfl).1.2
  -- the common bound `X = C_ς ρ₀(n)` of the sources, and the size `s` of the charts
  obtain ⟨X, hX⟩ : ∃ X, X = K.Cς * S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  have he₃ : 0 ≤ S.e₃ ∧ S.e₃ ≤ X := hX ▸ S.he₃
  have hςX : S.ς ≤ X := hX ▸ S.hς
  have hX₀ : 0 ≤ X := he₃.1.trans he₃.2
  obtain ⟨s, hs⟩ : ∃ s, s = Λ K * X + S.t₁ := ⟨_, rfl⟩
  have ht₁ : 0 ≤ S.t₁ := S.ht₀.trans S.ht₁
  have hΛX : 0 ≤ Λ K * X := mul_nonneg (hΛ₀ K).le hX₀
  have hs₀ : 0 ≤ s := hs ▸ add_nonneg hΛX ht₁
  have ht₁s : S.t₁ ≤ s := hs ▸ le_add_of_nonneg_left hΛX
  have hsσ : s ≤ σ K := by
    have h₁ : K.Cς + 1 ≠ 0 := by linarith only [K.hCς]
    have h₂ : X ≤ (K.Cς + 1) * (σ K / 2 / (Λ K * (K.Cς + 1))) := by
      rw [hX]
      exact (mul_le_mul_of_nonneg_left hεn K.hCς).trans (mul_le_mul_of_nonneg_right (by linarith only []) (hδ K).le)
    have h₃ : Λ K * X ≤ σ K / 2 := by
      refine (mul_le_mul_of_nonneg_left h₂ (hΛ₀ K).le).trans_eq ?_
      field_simp [(hΛ₀ K).ne']
    rw [hs]
    linarith only [h₃, ht₁σ]
  rw [hσ, le_min_iff, le_min_iff, le_min_iff, le_min_iff, le_min_iff] at hsσ
  obtain ⟨⟨hsc₁, hsc₂⟩, ⟨hsr, hsF⟩, hsN, hsϑ⟩ := hsσ
  have hϑs : (K₁ + K₂) * s ≤ ϑ K := (le_div_iff₀' (by linarith only [hK₁', hK₂'])).1 hsϑ
  have hsϑ₁ : K₁ * s ≤ ϑ K := by linarith only [hϑs, mul_nonneg hK₂'.le hs₀, show (K₁ + K₂) * s = K₁ * s + K₂ * s by ring]
  have hsϑ₂ : K₂ * s ≤ ϑ K := by linarith only [hϑs, mul_nonneg hK₁'.le hs₀, show (K₁ + K₂) * s = K₁ * s + K₂ * s by ring]
  have hsϑ₃ : s ≤ ϑ K := (le_mul_of_one_le_left hs₀ hK₂).trans hsϑ₂
  have hCL : C.L = B.L := S.hCL
  have hCM : (C.M : ℝ) = M K := by rw [hMe, ← S.hCL, ← S.hCe]; exact_mod_cast rfl
  obtain ⟨m, hm⟩ : ∃ m, m = D K * (C.M * X) := ⟨_, rfl⟩
  have hMX : 0 ≤ (C.M : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX₀
  have hm₀ : 0 ≤ m := hm ▸ mul_nonneg (hD₀ K) hMX
  have hC₂₈ : 0 ≤ K.m.C₂₈ := K.hm.2.2
  have hsum : 41 * X + 22 * m + (C.L : ℝ) ^ 2 * X + 2 * (C.L * (K.m.C₂₈ * X)) + 4 * (K.m.C₂₈ * X) + 2 * (K.m.C₂₈ * (C.M * X)) + 41 * (C.L * X) ≤ s := by
    have h₁ : 41 * X + 22 * m + (C.L : ℝ) ^ 2 * X + 2 * (C.L * (K.m.C₂₈ * X)) + 4 * (K.m.C₂₈ * X) + 2 * (K.m.C₂₈ * (C.M * X)) + 41 * (C.L * X) = Λ K * X := by
      rw [hΛ, hm, hCM, hCL]
      ring
    rw [h₁, hs]
    exact le_add_of_nonneg_right ht₁
  have p₁ : 0 ≤ (C.L : ℝ) ^ 2 * X := mul_nonneg (sq_nonneg _) hX₀
  have p₂ : 0 ≤ K.m.C₂₈ * X := mul_nonneg hC₂₈ hX₀
  have p₃ : 0 ≤ (C.L : ℝ) * (K.m.C₂₈ * X) := mul_nonneg (Nat.cast_nonneg _) p₂
  have p₄ : 0 ≤ K.m.C₂₈ * (C.M * X) := mul_nonneg hC₂₈ hMX
  have p₅ : 0 ≤ (C.L : ℝ) * X := mul_nonneg (Nat.cast_nonneg _) hX₀
  have hNs : √N * s ≤ 1 / 1024 ∧ s ≤ 1 / 1024 := by
    have h₁ : (√N + 1) * s ≤ 1 / 1024 := by
      have h₂ := (le_div_iff₀' (by positivity)).1 hsN
      linarith only [h₂, show 1024 * (√N + 1) * s = 1024 * ((√N + 1) * s) by ring]
    have h₂ : (√N + 1) * s = √N * s + s := by ring
    have h₃ : 0 ≤ √N * s := mul_nonneg (Real.sqrt_nonneg _) hs₀
    exact ⟨by linarith only [h₁, h₂, hs₀], by linarith only [h₁, h₂, h₃]⟩
  -- the numbers of the input of the second link
  have hin {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) :
      S.t₀ ≤ X ∧ S.τ₀ ≤ X ∧ 0 ≤ S.ς ∧ S.A.h𝒳.IsSourceBound S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.centre 𝔄 A.form₃ X ∧ ∀ x ∈ S.setting₂.Y, S.setting₂.unitNormOn (S.setting₂.boundarySites n S.Y₂) K.ν.rate S.realField J.outer x ≤ X := by
    obtain ⟨m₃, m₂, h₃, h₃₀, h₂₀, h₂, hle⟩ := I.exists_le
    have h₀ := I.base_nonneg
    have ht := S.ht₀
    exact ⟨by linarith only [h₃₀, h₂₀, hle, h₀, hςX], by linarith only [h₃₀, h₂₀, hle, ht, hςX], by linarith only [h₃₀, h₂₀, hle, ht, h₀], fun x hx ↦ (h₃ x hx).trans (by linarith only [h₂₀, hle, ht, h₀, hςX]), fun x hx ↦ (h₂ x hx).trans (by linarith only [h₃₀, hle, ht, h₀, hςX])⟩
  obtain ⟨htX, hτX, hς₀, -, -⟩ := hin L.input_centre
  have hτ₀ : 0 ≤ S.τ₀ := L.input_centre.base_nonneg
  have ht₀ : 0 ≤ S.t₀ := S.ht₀
  have hts : S.t₀ ≤ s := by linarith only [htX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]
  have hLt : (C.L : ℝ) ^ 2 * S.t₀ ≤ s := by
    have := mul_le_mul_of_nonneg_left htX (sq_nonneg (C.L : ℝ))
    linarith only [this, hsum, hX₀, hm₀, p₂, p₃, p₄, p₅]
  -- the domains
  have hn : n ≤ C.k := S.ℓ.ord_le
  have hL : 28 ≤ C.L := S.A.hL
  have h𝔫 := S.minimiserSetting hM
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  have hpst : S.A.IsPieceStage S.D := (S.h𝒟 S.D S.hD).1
  obtain ⟨hD₁, hD₁₂, hD₂₃, hD₃, hYu₂, -, -⟩ := hg.outerStageDomains (D := S.D) hpst
  obtain ⟨-, he₁, hgr⟩ := hg.outerStageCollars S.hY₁ (D := S.D) hpst
  have hY₁ : ∃ hg, (C.grid (S.A.𝔫.toBoundaryParams.eMc + 1) hg).IsUnion S.D.Y₁ := by rw [hD₁]; exact ⟨he₁, hgr⟩
  have hYu : (C.cells n S.ℓ.ord_le).IsUnion S.D.Y₁ := by rw [hD₁]; exact hg.cells
  have hYX : ∀ X ∈ S.ξ.treated, ((C.pi n S.ℓ.ord_le).unionSites X ∩ S.D.Y₁).Nonempty → (C.pi n S.ℓ.ord_le).unionSites X ⊆ S.D.Y₁ := by rw [hD₁]; exact hg.outerPieceSaturated
  have hY₁₂ : S.D.Y₁ ⊆ S.Y₂ := by rw [hD₁]; exact hD₁₂
  obtain ⟨heMc, G₁, G₂, G₃, G₄, G₅⟩ := h𝔫.linkDomains hM hL S.A.h𝒳 (P := S.ops) (Y₁ := S.D.Y₁) (Y₂ := S.Y₂) hY₁ hYu hYX (CubeGrid.isUnion_unionSites _)
  have hcen := (S.hcentre S.D S.hD).1.isChainCentre
  have hY₂X {x : Site C.size} (hx : x ∈ S.Y₂) (hxW : x ∈ S.ℓ.linkSupport) : x ∈ S.setting₂.X :=
    Finset.mem_inter.2 ⟨(C.pi n S.ℓ.ord_le).subset_enlargeSites 1 S.Y₂ hx, Finset.mem_union_left _ (S.ℓ.linkSupport_subset_supportPlus hxW)⟩
  have hTY : S.outerSites ⊆ S.setting₂.Y := fun _ hz ↦ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hY₁₂ (Finset.mem_inter.1 hz).1, Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hz).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 hz).2).2⟩
  have hTX₂ : S.outerSites ⊆ S.setting₂.X := hTY.trans S.setting₂.Y_subset_X
  have hSX : S.sites ⊆ S.setting₂.X := fun _ hx ↦ hY₂X (hY₁₂ (Finset.mem_inter.1 hx).1) (Finset.mem_inter.1 hx).2
  -- the distance from the complement of `Y₂`
  have hfar (x) (hx : x ∈ S.D.Y₁) : ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w := by
    rw [hD₁, S.hY₁] at hx
    exact TermPieceChain.outerStageDeep hpst hx
  -- the gauge field of the centre
  have href := L.input_centre.isReferenceField
  have hbX : EqOnBondsIn S.setting₂.X S.realField S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1
  have hpl {e R : ℕ} {he : e ≤ C.mT} (D₀ : DomainSeq C.toScales e he R) (hD₀ : ∀ j, D₀.Ω j ⊆ S.setting₂.D.Ω j) {T' : Finset (Site C.size)} (hT' : T' ⊆ S.setting₂.X) : D₀.PlaqDevLE T' S.t₀ S.centre.base ∧ D₀.PlaqDevLE T' S.t₀ (S.base₂.extend 1) := by
    have key : D₀.PlaqDevLE T' S.t₀ (S.base₂.extend 1) := fun j hj p hp ↦ href.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter hT' (hD₀ j)) hp)
    refine ⟨fun j hj p hp ↦ ?_, key⟩
    rw [← plaqDev_congr (V := S.base₂.extend 1) (V' := S.centre.base) (p := p) (hbX.mono ((mem_plaquettesIn.1 hp).2.trans (Finset.inter_subset_left.trans hT')))]
    exact key j hj p hp
  have hℓΩ (j) : S.ℓ.toDomainSeq.Ω j ⊆ S.setting₂.D.Ω j := S.A.h𝒳.Ω_subset_chainOldΩ j
  -- the reference transformation
  obtain ⟨q, hq⟩ : ∃ q : Site C.size → G.carrier, ∀ x, (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x) := ⟨fun x ↦ ⟨_, L.output_centre.source.reference_mem _⟩, fun _ ↦ rfl⟩
  have hm1 : m ≤ 1 / 4 ∧ m ≤ 1 ∧ S.τ₀ + m ≤ 1 / 1024 ∧ S.t₀ + 20 * (S.τ₀ + m) ≤ s ∧ 2 * m ≤ s := by
    have h₁ := hNs.2
    exact ⟨by linarith only [h₁, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [h₁, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [h₁, hτX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [hτX, htX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]⟩
  -- the second configuration of a pair and of the centre
  have hsec {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ 𝒜 y₂ : Form1 N C.size} {u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς B' 𝔄 A L.h₀ L.v₀ L.A₀ L.θ u₀ y₃ k₃ L.χ₂ J h 𝒜 E υ y₂ g₂ k₂)
      (hk : k₂ = fun x ↦ h (bc S.setting₂.D'.toDomSeq x) * υ (bc S.setting₂.D'.toDomSeq x) * (g₂ x)⁻¹) (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) :
      (∀ x ∈ S.setting₂.Y, unitNorm S.realField y₂ (S.setting₂.D.spacingAt x) x ≤ m) ∧ ∀ x ∈ S.outerSites, ∃ w ∈ G.complexified ⊔ G.carrier, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ m ∧ k₂ x = w * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    obtain ⟨-, -, -, h₁, h₂⟩ := hin I
    obtain ⟨h₃, h₄, -⟩ := hbd K (by rw [S.hCL]) O hk I.fluctuation_eq I.norm_second_gauge_le h₁ h₂ hD₂₃ K.hν.2.2.1 he₃.1 he₃.2 hς₀ hςX (by rw [← hm]; exact hm1.2.1)
    rw [← hm] at h₃ h₄
    refine ⟨h₃, fun x hx ↦ ?_⟩
    rw [hq x]
    exact h₄ x (hTY hx) (hfar x (Finset.mem_inter.1 hx).1)
  have hgauge {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hk : ∀ x ∈ S.outerSites, ∃ w ∈ G.complexified ⊔ G.carrier, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ m ∧ k₂ x = w * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
      (∀ x ∈ S.outerSites, k₂ x ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (k₂ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k₂ x)⁻¹ X‖ ≤ 2 * ‖X‖) ∧ ∀ x ∈ S.outerSites, ∃ l ∈ G.lieC, ‖l‖ ≤ s ∧ k₂ x = expU (Complex.I • l) * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    all_goals obtain ⟨w, hw, hwn, e⟩ := hk x hx
    · rw [e]
      exact ⟨mul_mem hw (Subgroup.mem_sup_right (q x).2), fun X ↦ norm_Ad_mul_le_two (hwn.trans hm1.1) (q x).2 X⟩
    · obtain ⟨l, hl, hln, e'⟩ := hexp hm₀ (by linarith only [hm1.2.2.2.2, hm₀, hsr]) hw hwn
      exact ⟨l, hl, hln.trans hm1.2.2.2.2, by rw [e, e']⟩
  have hsc {x : Site C.size} : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.setting₂.D.toDomSeq.sc x := (S.setting₂.D.toDomSeq.mem_iff x _).1 (S.setting₂.D.mem_toDomSeq_Ω.2 (hℓΩ _ (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (S.ℓ.toDomainSeq.toDomSeq.mem_sc x))))
  have hNt : √N * S.t₀ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_left hts (Real.sqrt_nonneg (N : ℝ))
    linarith only [this, hNs.1]
  have hmove {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ 𝒜 y₂ : Form1 N C.size} {u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς B' 𝔄 A L.h₀ L.v₀ L.A₀ L.θ u₀ y₃ k₃ L.χ₂ J h 𝒜 E υ y₂ g₂ k₂)
      (hk : k₂ = fun x ↦ h (bc S.setting₂.D'.toDomSeq x) * υ (bc S.setting₂.D'.toDomSeq x) * (g₂ x)⁻¹) (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J)
      (hF : ∀ b ∈ bondsIn S.outerSites, A.form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖A.form₁ b.1 b.2‖ ≤ s) :
      ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G s s (C.spacing j) (S.outerSites ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F A.form₁ k₂ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre A) := by
    obtain ⟨h₁, h₂⟩ := hsec O hk I
    refine ⟨_, fun j hj ↦ (DomainSeq.isComplexMoveOn_of_isBaseRep B.hG (𝔖 := S.setting₂) (D₀ := S.ℓ.toDomainSeq) (T := S.outerSites) (U := S.base₂.extend 1) (βd := K.ν.βd) (α := S.t₀) (τ := S.τ₀) (m := m) (ρ := s) (A := J.form) (y := y₂) (H := A.form₁) (W₀ := J.config) (k := k₂) hTY (fun _ _ ↦ hsc) ht₀ hτ₀ hm₀ hm1.2.2.1 hm1.2.2.2.1
      (hpl S.ℓ.toDomainSeq hℓΩ hTX₂).2 O.linkArgument.isFlowBase.isBaseRep (fun x hx ↦ h₁ x (hTY hx)) (fun b hb ↦ O.secondConfig.form_mem b (bondsIn_mono hTX₂ hb)) hF (hgauge h₂).1 (O.secondConfig.eq_gauge.mono hTY) j hj).congr_base (hbX.mono (Finset.inter_subset_left.trans hTX₂))⟩
  -- the real parameters near zero
  have hI₀ : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : ((0 : ℝ) : ℂ) * Complex.I = 0 := by rw [Complex.ofReal_zero, zero_mul]
  have hofReal : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [h0]
    exact Complex.continuous_ofReal.tendsto' (0 : ℝ) (0 : ℂ) Complex.ofReal_zero
  -- the forms of the links
  have hTB : bondsIn S.outerSites ⊆ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) := bondsIn_mono (Finset.inter_subset_inter_right hY₁₂)
  have hform₂ := S.hv.second_form S.D S.hD S.s S.hs_mem
  -- the transformations and the moves along the family
  have hnear (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := (L.near y hy).self_of_nhds
  have hF₁ (y : ℝ) (hF : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args (y * Complex.I)).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args (y * Complex.I)).form₁ b.1 b.2‖ ≤ S.t₁) :
      ∀ b ∈ bondsIn S.outerSites, (S.args (y * Complex.I)).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args (y * Complex.I)).form₁ b.1 b.2‖ ≤ s :=
    fun b hb ↦ (hF b (hTB hb)).imp_right fun h ↦ h.trans ht₁s
  have hcZ : S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre S.centre.arguments = S.centre.field₂.toConfig := Label.AreSmallOld.secondConfig_centre hcen
  have hcZ₃ : S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre S.centre.arguments = S.centre.field₃.toConfig := Label.AreSmallOld.firstConfig_centre hcen
  obtain ⟨Fc, hFc⟩ := hmove L.output_centre L.gauge_centre L.input_centre fun b _ ↦ by
    change (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ s
    rw [norm_zero, mul_zero]
    exact ⟨(G.lieCSubmodule B.hG).zero_mem, hs₀⟩
  rw [hcZ] at hFc
  have hkc := (hgauge (hsec L.output_centre L.gauge_centre L.input_centre).2).2
  -- the pair over the gauge field on the sites of the third link
  have hSX₁ : S.sites ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y := fun _ hx ↦ Finset.mem_inter.2 ⟨hD₂₃ ((C.pi n S.ℓ.ord_le).subset_enlargeSites 1 S.Y₂ (hY₁₂ (Finset.mem_inter.1 hx).1)), Finset.mem_union_left _ (Finset.mem_inter.1 hx).2⟩
  have hU₃ : EqOnBondsIn (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict _ S.centre.base 1
  have hX₁ : S.sites ⊆ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X := hSX₁.trans (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y_subset_X
  have hscn {x : Site C.size} : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.toDomSeq.sc x :=
    ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.toDomSeq.mem_iff x _).1 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.mem_toDomSeq_Ω.2 (Label.chainOldΩ_subset_chainNewΩ _ (hℓΩ _ (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (S.ℓ.toDomainSeq.toDomSeq.mem_sc x)))))
  have hplS : S.ℓ.toDomainSeq.PlaqDevLE S.sites S.t₀ S.centre.base := (hpl S.ℓ.toDomainSeq hℓΩ hSX).1
  have hplS' : S.ℓ.toDomainSeq.PlaqDevLE S.sites S.t₀ ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1) := fun j hj p hp ↦ by
    rw [plaqDev_congr (V := (SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1) (V' := S.centre.base) (p := p) (hU₃.mono ((mem_plaquettesIn.1 hp).2.trans (Finset.inter_subset_left.trans hX₁)))]
    exact hplS j hj p hp
  have hX1024 : S.τ₀ + X ≤ 1 / 1024 := by linarith only [hNs.2, hτX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]
  -- the form of the base along the family
  have hJan (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) (b : Fin 4 × Site C.size) : AnalyticAt ℂ (fun z ↦ (L.J z).form b.1 b.2) (t * Complex.I) := by
    by_cases h : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1
    · exact ((S.hv.analytic t ht).2.2.base b.1 _ h).congr ((L.near t ht).mono fun z hz ↦ ((congrFun (congrFun hz.2.2.2 b.1) b.2).trans (S.castBase_apply _ h)).symm)
    · exact (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr ((L.near t ht).mono fun z hz ↦ ((congrFun (congrFun hz.2.2.2 b.1) b.2).trans (S.castBase_apply_of_notMem _ h)).symm)
  have hJr : ∀ᶠ x : ℝ in 𝓝 0, ∀ b : Fin 4 × Site C.size, (L.J x).form b.1 b.2 ∈ G.lie := by
    filter_upwards [hofReal.eventually (L.near 0 hI₀), S.hv.real] with x h₁ h₂ b
    by_cases h : b.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom S.p.X) b.1
    · rw [(congrFun (congrFun h₁.2.2.2 b.1) b.2).trans (S.castBase_apply _ h)]
      exact h₂.2.base b.1 _ h
    · rw [(congrFun (congrFun h₁.2.2.2 b.1) b.2).trans (S.castBase_apply_of_notMem _ h)]
      exact G.zero_mem_lie
  -- the pairs are a family of moves of the gauge field
  have hbound {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ : Form1 N C.size} {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) (x : Site C.size) (hx : x ∈ S.sites) :
      unitNorm ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig 𝔄 ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).D.spacingAt x) x ≤ X := by
    obtain ⟨-, -, -, hsrc, -⟩ := hin I
    have h₁ := LocalisedSetting.le_weightedUnitNorm (𝔖 := (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃)) (δ := K.ν.rate) (U := ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1).toConfig) (c := 𝔄) (x := x) ((S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).Y_subset_plusSites (hSX₁ hx))
    rw [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] at h₁
    exact h₁.trans ((le_add_of_nonneg_right LocalisedSetting.unitNormOn_nonneg).trans (hsrc x (hSX₁ hx)))
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℂ → Form1 N C.size, S.ℓ.toDomainSeq.IsFamilyMoveOn G (41 * X) S.sites ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1) A₁ (fun _ ↦ 0) (fun _ _ ↦ 1) (fun z ↦ (S.args z).config) :=
    ⟨_, DomainSeq.isFamilyMoveOn_of_isBaseRep B.hG (𝔖 := (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃)) (D₀ := S.ℓ.toDomainSeq) (T := S.sites) (U := ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1)) (βd := K.ν.βd) (α := S.t₀) (τ := S.τ₀) (m := X) (ρ := 41 * X) hSX₁ (fun _ _ ↦ hscn) ht₀ hNt hτ₀ hX₀ hX1024 (by linarith only [htX, hτX]) hplS'
      (A := fun z ↦ (L.Bf z).form) (y := L.𝔄) (H := fun _ ↦ 0) (W₀ := fun z ↦ (L.Bf z).config) (W := fun z ↦ (S.args z).config) (k := fun _ _ ↦ 1)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ hz.2.1.isBaseRep)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ ⟨fun x hx ↦ hbound hz.2.1 x hx, fun b hb ↦ hz.2.1.move_mem b (bondsIn_mono hX₁ hb)⟩)
      (fun t _ ↦ .of_forall fun z b _ ↦ by
        change (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 41 * X
        rw [norm_zero, mul_zero]
        exact ⟨(G.lieCSubmodule B.hG).zero_mem, mul_nonneg (by norm_num) hX₀⟩)
      (fun t _ ↦ .of_forall fun z x _ ↦ ⟨one_mem _, fun Z ↦ by
        have h₁ : ‖Z‖ ≤ 2 * ‖Z‖ := by linarith only [norm_nonneg Z]
        simpa only [inv_one, Ad_one] using And.intro h₁ h₁⟩)
      (fun t ht ↦ (L.near t ht).mono fun z hz b _ ↦ by
        have e : (S.args z).config = expMul (C.spacing 0 : ℂ) (L.𝔄 z) (L.J z).config := hz.2.2.1
        rw [e, hz.2.1.config_eq]
        simp only [Config.gauge, one_mul, inv_one, mul_one])
      (fun t ht b _ ↦ (hJan t ht b).congr ((L.near t ht).mono fun z hz ↦ congrFun (congrFun hz.2.1.form_eq b.1) b.2))
      (fun t ht b hb ↦ ((L.analytic t ht).2.1 b (bondsIn_mono hSX hb)).2) (fun _ _ _ _ ↦ analyticAt_const) (fun _ _ _ _ ↦ analyticAt_const)
      (by
        filter_upwards [hJr, L.real, hofReal.eventually (L.near 0 hI₀)] with x h₁ h₂ h₃
        refine ⟨fun b hb ↦ ⟨?_, (h₂.1 b (bondsIn_mono hSX hb)).2.2, G.zero_mem_lie⟩, fun _ _ ↦ one_mem _⟩
        rw [← h₃.2.1.form_eq]
        exact h₁ b)⟩
  have hpairF (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) : ∃ F₀ : Form1 N C.size, EqOnBondsIn S.sites (S.args (y * Complex.I)).config (expMul (C.spacing 0 : ℂ) F₀ S.centre.base.toConfig) ∧
      ∀ j ≤ C.k, ∀ d ∈ bondsIn (S.sites ∩ S.ℓ.toDomainSeq.Ω j), F₀ d.1 d.2 ∈ G.lieC ∧ C.spacing j * ‖F₀ d.1 d.2‖ ≤ 41 * X := by
    have H := (hA₁.isComplexMoveOn y hy).self_of_nhds
    refine ⟨A₁ (y * Complex.I), fun b hb ↦ ?_, fun j hj ↦ (H j hj).base_le⟩
    have h₁ := (H 0 (Nat.zero_le _)).eqOn b (by rwa [DomainSeq.Ω_zero, Finset.inter_univ])
    rw [h₁]
    simp only [Config.gauge, moveC, expMul, one_mul, inv_one, mul_one]
    rw [hU₃ b (bondsIn_mono hX₁ hb), Pi.smul_apply, Pi.smul_apply, smul_smul]
  -- the third link along the family
  have hlabel (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := S.hv.label S.D S.hD S.s S.hs_mem y hy
  have hthird (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (hF₂ : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args (y * Complex.I)).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args (y * Complex.I)).form₁ b.1 b.2‖ ≤ S.t₁) (i : ℕ) (hi : i ≤ C.k) :
      (∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, C.PlaqLeOnBlocks hi b S.centre.base ((C.L : ℝ) ^ 2 * S.t₀) ∧
        (b ∉ S.ℓ.toDomainSeq.layerBonds i hi → IsBaseStepChart (S := C.toScales) hi b S.centre.base q S.centre.field₂.toConfig (K₂ * s) ∧ IsBaseStepChart (S := C.toScales) hi b S.centre.base q (S.ℓ.toDomainSeq.gaugedMove (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I))) (K₂ * s))) ∧
      G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) (K₂ * s) (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) i) := by
    obtain ⟨O, I, -, -⟩ := hnear y hy
    obtain ⟨F, hF⟩ := hmove O (L.gauge_eq _) I (hF₁ y hF₂)
    obtain ⟨F₀, hF₀, hF₀'⟩ := hpairF y hy
    exact H₃ (C := C) hCL hL (n := n) (ℓ := S.ℓ) (P := S.ops) (𝒳 := S.ξ.treated) S.A.h𝒳 (𝔟 := S.A.𝔫.toBoundaryParams) (Z := S.centre) (Y₁ := S.D.Y₁) (Y := S.sites) (T := S.outerSites) (α := S.t₀) h𝔫.r_eq G₁ G₂ G₃ ht₀ hplS hcen.averages₁ hcen.averages_field₂
      (s := s) (s₀ := 41 * X) (F := F) (Fc := Fc) (F₀ := F₀) (k := L.k₂ (y * Complex.I)) (kc := L.kc₂) (q := q) (c₂ := S.config₂ (y * Complex.I)) (A := S.args (y * Complex.I)) hF (hgauge (hsec O (L.gauge_eq _) I).2).2 hFc hkc hF₀ hF₀'
      (fun X hX i hi b hb ↦ (hlabel y hy X hX i hi b hb).mono subset_rfl ht₁s) hs₀ hsc₂ (hLt.trans hsc₂) (by linarith only [hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]) i hi
  -- the base of the family is that of the pair
  -- the second configuration over the gauge field of the centre
  obtain ⟨Bf, hBf⟩ : ∃ Bf : ℂ → Form1 N C.size, ((∀ y ∈ Set.Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), AnalyticAt ℂ (fun z ↦ (S.args z).form₁ b.1 b.2) (y * Complex.I)) ∧
        ∀ᶠ z in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args z).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args z).form₁ b.1 b.2‖ ≤ S.t₁) ∧ ∀ᶠ x : ℝ in 𝓝 0, ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args x).form₁ b.1 b.2 ∈ G.lie) →
      S.ℓ.toDomainSeq.IsFamilyMoveOn G s S.outerSites (S.base₂.extend 1) Bf (fun z ↦ (S.args z).form₁) L.k₂ S.config₂ :=
    ⟨_, fun ⟨hform, hformr⟩ ↦ DomainSeq.isFamilyMoveOn_of_isBaseRep B.hG (𝔖 := S.setting₂) (D₀ := S.ℓ.toDomainSeq) (T := S.outerSites) (U := S.base₂.extend 1) (βd := K.ν.βd) (α := S.t₀) (τ := S.τ₀) (m := m) (ρ := s) hTY (fun _ _ ↦ hsc) ht₀ hNt hτ₀ hm₀ hm1.2.2.1 hm1.2.2.2.1 (hpl S.ℓ.toDomainSeq hℓΩ hTX₂).2
      (A := fun z ↦ (L.J z).form) (y := L.y₂) (H := fun z ↦ (S.args z).form₁) (W₀ := fun z ↦ (L.J z).config) (W := S.config₂) (k := L.k₂)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ hz.1.linkArgument.isFlowBase.isBaseRep)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ ⟨fun x hx ↦ (hsec hz.1 (L.gauge_eq z) hz.2.1).1 x (hTY hx), fun b hb ↦ hz.1.secondConfig.form_mem b (bondsIn_mono hTX₂ hb)⟩)
      (fun t ht ↦ (hform t ht).2.mono fun z hz b hb ↦ (hz b (hTB hb)).imp_right fun h ↦ h.trans ht₁s)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ (hgauge (hsec hz.1 (L.gauge_eq z) hz.2.1).2).1)
      (fun t ht ↦ (L.near t ht).mono fun z hz ↦ hz.1.secondConfig.eq_gauge.mono hTY)
      (fun t ht b _ ↦ hJan t ht b) (fun t ht b hb ↦ ((L.analytic t ht).2.1 b (bondsIn_mono hTX₂ hb)).1) (fun t ht b hb ↦ (hform t ht).1 b (hTB hb)) (fun t ht x hx ↦ (L.analytic t ht).2.2 x (hTY hx))
      (by
        filter_upwards [hJr, hformr, L.real] with x h₂ h₃ h₄
        exact ⟨fun b hb ↦ ⟨h₂ b, (h₄.1 b (bondsIn_mono hTX₂ hb)).2.1, h₃ b (hTB hb)⟩, fun x' hx' ↦ h₄.2 x' (hTY hx')⟩)⟩
  -- the cells of a bond of the third link
  have hcells (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) : C.bondCells hi b ⊆ S.setting₂.X :=
    (G₁ i hi b (Finset.mem_inter.1 hb).1 (Scales.mem_bondsWithin.1 (Finset.mem_inter.1 hb).2).1 (Scales.mem_bondsWithin.1 (Finset.mem_inter.1 hb).2).2).trans hSX
  refine ⟨S.base₂.extend 1, ((SupportField.restrict (S.A.h𝒳.firstSetting S.A.𝔫.toBoundaryParams S.A.hL S.Y₃).X S.centre.base).extend 1), Bf, A₁, fun y hy hF₂ ↦ ⟨fun i hi ↦ (hthird y hy hF₂ i hi).2.mono subset_rfl hsϑ₂, fun i hi b hb ↦ ⟨?_, fun hbℓ ↦ ⟨q, ?_, ?_⟩, fun hbℓ _ ↦ ⟨fun X hX hbX ↦ ?_, fun _ ↦ ⟨?_, ?_, ?_⟩⟩⟩, ?_⟩, fun y hy i hi ↦ ?_, fun h ↦ (hBf h).mono hsF, hA₁.mono ?_, q, Fc, hq, fun j hj ↦ (hFc j hj).mono subset_rfl hsϑ₃ hsϑ₃, fun x hx ↦ (hkc x hx).imp fun _ h ↦ ⟨h.1, h.2.1.trans hsϑ₃, h.2.2⟩, fun y hy x hx ↦ ((hgauge (hsec (hnear y hy).1 (L.gauge_eq _) (hnear y hy).2.1).2).2 x hx).imp fun _ h ↦ ⟨h.1, h.2.1.trans hsϑ₃, h.2.2⟩⟩
  · exact ((hthird y hy hF₂ i hi).1 b hb).1.mono (hLt.trans hsϑ₃)
  · exact (((hthird y hy hF₂ i hi).1 b hb).2 hbℓ).1.mono hsϑ₂
  · exact (((hthird y hy hF₂ i hi).1 b hb).2 hbℓ).2.mono hsϑ₂
  · exact (hlabel y hy X hX i hi b (Finset.mem_inter.2 ⟨hbℓ, hbX⟩)).mono subset_rfl (ht₁s.trans hsϑ₃)
  · intro d _
    exact congrArg (fun U : Config N C.size ↦ U d.1 d.2) (L.argument_eq y hy)
  · exact fun d hd ↦ (hbX d (bondsIn_mono (hcells i hi b hb) hd)).symm
  · intro d hd
    have hdX : d ∈ bondsIn S.setting₂.X := bondsIn_mono (hcells i hi b hb) hd
    by_cases hdp : d ∈ bondsIn S.pairSites₂
    swap
    · exact Or.inr (SecondLink.argument_eq_realField S L hy hdX hdp)
    refine Or.inl ⟨(cast_mem_bondsOf_fineSet_iff (hTX ▸ S.Φ.D₀.ef_preimage_toTorus S.pairSites₂)).2 hdp, ?_⟩
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
    have hp₀ : S.p.Ω 0 = Set.univ := by
      rw [S.hpΩ, DomainSeq.Ω_zero]
      exact C.toScales.toTorus_univ
    obtain ⟨m', hm', hmax⟩ := exists_inLayer (S := S.Φ.D₀.toSeqDom) hp₀ n (d.2.cast S.Φ.D₀.size_eq_N0)
    refine ⟨m', hm', ?_⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0i
    · exact Nat.zero_le _
    · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
      have h₁ : d.2 ∈ S.ℓ.toDomainSeq.Ω l := DomainSeq.bondCells_subset_Ω_of_mem_bondsMeeting (D := S.ℓ.toDomainSeq) C.two_mul_L_le_mul_pow_eM hi le_rfl (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds S.ℓ.toDomainSeq).1 hbℓ).1) (mem_bondsIn.1 hd).1
      refine Nat.succ_le_succ (hmax l (by omega) ?_)
      rw [S.hpΩ]
      exact S.Φ.D₀.ef_cast_mem_toTorus_iff.2 (Label.chainOldΩ_subset_chainNewΩ _ (hℓΩ l h₁))
  · -- the second configuration at the member
    obtain ⟨O, I, -, -⟩ := hnear y hy
    obtain ⟨F, hF⟩ := hmove O (L.gauge_eq _) I (hF₁ y hF₂)
    exact ⟨F, fun j hj ↦ (hF j hj).mono subset_rfl hsϑ₃ hsϑ₃⟩
  · -- the second link
    obtain ⟨O, I, -, -⟩ := hnear y hy
    have hT₂ : S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) ⊆ S.setting₂.X := fun _ hx ↦ hY₂X (Finset.mem_inter.1 hx).1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2
    have hfc := L.output_centre.frame
    rw [hcZ₃] at hfc
    have q₁ : K.m.C₂₈ * S.ς ≤ K.m.C₂₈ * X := mul_le_mul_of_nonneg_left hςX hC₂₈
    have q₂ : K.m.C₂₈ * (S.τ₀ + S.ς) ≤ 2 * (K.m.C₂₈ * X) := by
      have h₁ : K.m.C₂₈ * S.τ₀ ≤ K.m.C₂₈ * X := mul_le_mul_of_nonneg_left hτX hC₂₈
      rw [mul_add]
      linarith only [h₁, q₁]
    have q₃ : (C.L : ℝ) * (K.m.C₂₈ * (S.τ₀ + S.ς)) ≤ 2 * (C.L * (K.m.C₂₈ * X)) := by
      have h₁ := mul_le_mul_of_nonneg_left q₂ (Nat.cast_nonneg C.L : (0 : ℝ) ≤ C.L)
      linarith only [h₁, show (C.L : ℝ) * (2 * (K.m.C₂₈ * X)) = 2 * (C.L * (K.m.C₂₈ * X)) by ring]
    have q₄ : K.m.C₂₈ * (C.M * S.ς) ≤ K.m.C₂₈ * (C.M * X) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hςX (Nat.cast_nonneg _)) hC₂₈
    exact (H₂ (C := C) hCL (n := n) (ℓ := S.ℓ) (P := S.op S.n) (𝒳 := S.ξ.treated) (h𝒳 := S.A.h𝒳) (hL := S.A.hL) (𝔫 := S.A.𝔫) (ν := K.ν) (Y := S.D.Y₃) (Y₂ := S.D.Y₂) (Z := S.centre) (h₀ := L.h₀) (v := L.v₀) (T := S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)) (α := S.t₀)
      h𝔫.r_eq heMc hYu₂ hD₂₃ (fun _ hx ↦ Finset.mem_inter.2 ⟨(Finset.mem_inter.1 hx).1, Finset.mem_union_left _ (Finset.mem_inter.1 (Finset.mem_inter.1 hx).2).2⟩) (Finset.inter_subset_right.trans Finset.inter_subset_left) G₅ G₄ ht₀ (hpl outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams] (S.A.h𝒳.chainOuterSeq_Ω_subset_chainOldΩ S.A.hL S.A.𝔫.toBoundaryParams.M₁_le S.A.𝔫.toBoundaryParams.eMc_add_two_le) hT₂).1 hcen.averages₂ hcen.averages_field₃
      (s := s) O.firstFrame O.frame (fun x hx ↦ I.norm_gauge_le x hx) (fun b hb ↦ (hform₂ y hy b hb).imp_right fun h ↦ h.trans ht₁s) L.output_centre.firstFrame hfc (fun x hx ↦ L.input_centre.norm_gauge_le x hx) hC₂₈ hς₀ (mul_nonneg hC₂₈ (mul_nonneg (Nat.cast_nonneg _) hς₀)) (hLt.trans hsc₁) hts
      (by linarith only [q₃, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]) (by linarith only [q₁, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅, show K.m.C₂₈ * (S.ς + S.ς) = 2 * (K.m.C₂₈ * S.ς) by ring]) (by linarith only [q₄, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]) hsc₁ i hi).mono subset_rfl hsϑ₁
  · linarith only [hsF, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]

/-- **The charts of the family** (Core, `def:chain-pair`, `lem:third-exists`): the data of the second and the third link are moves of those of the centres, and the second configuration has charts over the gauge field of the centre. -/
theorem forSmall_outerCharts (B : OperationBase G) (Q : OuterConstants) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.ThirdLink,
    ∀ Ω : ℕ → Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), (∀ i, Ω i = C.toScales.toTorus (S.ℓ.Ω i)) → ∀ TX : Set (Tor (ellT S.Φ.D₀.toSeqDom.L S.Φ.D₀.toSeqDom.mT)), TX = C.toScales.toTorus S.pairSites₂ → ∃ (U₀ : GField G C.size) (Bf : ℂ → Form1 N C.size),
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) (ϑ K) (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.D.Y₁) (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I)) i)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) (ϑ K) (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args (y * Complex.I)).cutReference (S.args (y * Complex.I)).config) (S.args (y * Complex.I)).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args (y * Complex.I))) i)) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, b ∈ S.ℓ.toDomainSeq.layerBonds i hi → AnalyticAt ℂ (fun z ↦ (S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.D.Y₁ i b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, ∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, b ∈ S.ℓ.toDomainSeq.layerBonds i hi → S.centre.pairLabelData S.ops S.ξ.treated (S.args x) S.D.Y₁ i b.1 b.2 ∈ G.carrier) ∧
      (S.ℓ.toDomainSeq.IsFamilyMoveOn G Q.rF S.outerSites U₀ Bf (fun z ↦ (S.args z).form₁) L.k₂ S.config₂) ∧
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), ∀ b ∈ S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites, C.PlaqLeOnBlocks hi b S.centre.base (ϑ K) ∧ (b ∉ S.ℓ.toDomainSeq.layerBonds i hi → ∃ u : Site C.size → G.carrier, IsBaseStepChart (S := C.toScales) hi b S.centre.base u S.centre.field₂.toConfig (ϑ K) ∧ IsBaseStepChart (S := C.toScales) hi b S.centre.base u (S.ℓ.toDomainSeq.gaugedMove (S.args (y * Complex.I)).form₁ (S.config₂ (y * Complex.I))) (ϑ K)) ∧ (b ∈ S.ℓ.toDomainSeq.layerBonds i hi → b ∉ C.bondsMeeting i hi (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.D.Y₁) 1) → (∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, b ∈ C.bondsWithin i hi (S.ℓ.componentInterior X) → G.IsMoveOn {b} ((S.centre.labelData X).toComplex i) (ϑ K) ((S.args (y * Complex.I)).labelData X i)) ∧ ((∀ X ∈ S.ℓ.componentsIn S.ξ.treated S.D.Y₁, b ∉ C.bondsWithin i hi (S.ℓ.componentInterior X)) → EqOnBondsIn (C.bondCells hi b) (S.args (y * Complex.I)).config (L.argument (y * Complex.I)) ∧ EqOnBondsIn (C.bondCells hi b) S.centre.base.toConfig S.realField ∧ ∀ a ∈ bondsIn (C.bondCells hi b), (a.2.cast S.Φ.D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S.Φ.D₀.toSeqDom TX) a.1 ∧ ∃ m, InLayer S.Φ.D₀.toSeqDom S.p.Ω S.n m (a.2.cast S.Φ.D₀.size_eq_N0) ∧ i ≤ m + 1) ∨ L.argument (y * Complex.I) a.1 a.2 = S.realField a.1 a.2))) := by
  refine (forSmall_linkCharts B Q.pos.2.2.2.2.2.2.1 hϑ).mono ?_
  intro K T f c ϖ a C n S H L Ω hΩ TX hTX
  obtain ⟨U₀, -, Bf, -, h₁, h₂, h₃, -⟩ := H L.toSecondLink Ω hΩ TX hTX
  have hform := L.third.form S.D S.hD S.s S.hs_mem
  have hF (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := (hform.1 y hy).2.self_of_nhds
  refine ⟨U₀, Bf, fun y hy ↦ (h₁ y hy (hF y hy)).1, h₂, fun y hy i hi b hb hbℓ ↦ ?_, L.third.joint_real S.D S.hD S.s S.hs_mem, h₃ hform, fun y hy ↦ (h₁ y hy (hF y hy)).2.1⟩
  have k₁ := (L.third.joint S.D S.hD S.s S.hs_mem y hy i hi b hb).1
  have k₂ : AnalyticAt ℂ (fun z : ℂ ↦ (pieceParameterLine S.s z, z)) ((y : ℂ) * Complex.I) := (AnalyticAt.pi fun j ↦ AnalyticAt.pi fun a ↦ analyticAt_pieceParameterLine S.s _ j a).prod analyticAt_id
  refine (AnalyticAt.comp_of_eq (f := fun z : ℂ ↦ (pieceParameterLine S.s z, z)) (x := (y : ℂ) * Complex.I) k₁ k₂ rfl).congr (.of_forall fun z ↦ ?_)
  exact congrArg Units.val (DomainSeq.linkData_of_mem hi hbℓ)

end CoreLean.WilsonLoop

end
