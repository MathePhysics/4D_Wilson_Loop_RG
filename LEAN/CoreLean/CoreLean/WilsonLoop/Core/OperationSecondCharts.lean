module

public import CoreLean.WilsonLoop.Core.FamilyMoveField
public import CoreLean.WilsonLoop.Core.LinkDomains
public import CoreLean.WilsonLoop.Core.OperationSizes
public import CoreLean.WilsonLoop.Core.OuterRowRadii
public import CoreLean.WilsonLoop.Core.OuterOperationCollars
public import CoreLean.WilsonLoop.Core.OuterOperationMargins
public import CoreLean.WilsonLoop.Core.SecondLinkCharts
public import CoreLean.WilsonLoop.Core.SecondOutputBounds

/-!
# The charts of the second link of an operation

Core, `prop:second-configuration`, `lem:third-exists`. The third field is formed at the second configuration, so that these charts do not use it.

* `forSmall_secondCharts`: the data of the second link along the family are moves of those of the centre, and the second configuration is a small complex move of the gauge field of the centre on every set in `Y₂ ∖ 𝒲₂` which is far from the complement of `Y₂`.
-/

@[expose] public section

open Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp Transports SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

open OperationFamily

/-- **The charts of the second link along the family** (Core, `prop:second-configuration`, `lem:third-exists`): for small couplings the data of the second link are moves of those of the centre, and on every set of sites in `Y₂ ∖ 𝒲₂` farther than `(6M_c + 3)L^n` from the complement of `Y₂` the second configuration is, in the gauge `k₂`, a move of the gauge field of the centre, by at most any number which is chosen before the couplings. -/
theorem forSmall_secondCharts (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ C _} S ↦ ∀ L : S.SecondLink,
  (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) (ϑ K) (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated (S.args (y * Complex.I)).cutReference (S.args (y * Complex.I)).config) (S.args (y * Complex.I)).form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre (S.args (y * Complex.I))) i)) ∧
    ∀ T' : Finset (Site C.size), T' ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) → (∀ x ∈ T', ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n) + 3 * C.L ^ S.n < dinf x w) →
      (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G (ϑ K) (ϑ K) (C.spacing j) (T' ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F 0 (L.k₂ (y * Complex.I)) (S.config₂ (y * Complex.I))) ∧
      ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G (ϑ K) (ϑ K) (C.spacing j) (T' ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F 0 L.kc₂ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre S.centre.arguments) := by
  -- the constants
  obtain ⟨c₁, K₁, hc₁, hK₁, H₂⟩ := Label.AreSmallOld.exists_isMoveOn_secondLink B.hr B.hG B.L
  have hK₁' : 0 < K₁ := one_pos.trans_le hK₁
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
  obtain ⟨σ, hσ⟩ : ∃ σ : OperationConstants G B → ℝ, ∀ K, σ K = min c₁ (min (1 / (1024 * (√N + 1))) (ϑ K / K₁)) := ⟨_, fun _ ↦ rfl⟩
  have hσ₀ (K) : 0 < σ K := by
    have := hϑ K
    rw [hσ]
    positivity
  have hδ (K : OperationConstants G B) : 0 < σ K / 2 / (Λ K * (K.Cς + 1)) := div_pos (half_pos (hσ₀ K)) (mul_pos (hΛ₀ K) (by linarith only [K.hCς]))
  refine (((forSmall_constants B 0 one_pos).and (forSmall_sizes B hδ)).and (forSmall_thirdNumber B fun K ↦ half_pos (hσ₀ K))).mono ?_
  intro K T f c ϖ a C n S ⟨⟨⟨hM, _, _⟩, _, _, hρn⟩, ht₁σ⟩ L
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
  rw [hσ, le_min_iff, le_min_iff] at hsσ
  obtain ⟨hsc₁, hsN, hsϑ⟩ := hsσ
  have hsϑ₁ : K₁ * s ≤ ϑ K := (le_div_iff₀' hK₁').1 hsϑ
  have hsϑ₃ : s ≤ ϑ K := (le_mul_of_one_le_left hs₀ hK₁).trans hsϑ₁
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
  -- the gauge field of the centre
  have href := L.input_centre.isReferenceField
  have hbX : EqOnBondsIn S.setting₂.X S.realField S.centre.base.toConfig := SupportField.eqOnBondsIn_toConfig_extend_restrict S.setting₂.X S.centre.base 1
  have hpl {e R : ℕ} {he : e ≤ C.mT} (D₀ : DomainSeq C.toScales e he R) (hD₀ : ∀ j, D₀.Ω j ⊆ S.setting₂.D.Ω j) {T' : Finset (Site C.size)} (hT' : T' ⊆ S.setting₂.X) : D₀.PlaqDevLE T' S.t₀ S.centre.base ∧ D₀.PlaqDevLE T' S.t₀ (S.base₂.extend 1) := by
    have key : D₀.PlaqDevLE T' S.t₀ (S.base₂.extend 1) := fun j hj p hp ↦ href.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter hT' (hD₀ j)) hp)
    refine ⟨fun j hj p hp ↦ ?_, key⟩
    rw [← plaqDev_congr (V := S.base₂.extend 1) (V' := S.centre.base) (p := p) (hbX.mono ((mem_plaquettesIn.1 hp).2.trans (Finset.inter_subset_left.trans hT')))]
    exact key j hj p hp
  have hℓΩ (j : ℕ) : S.ℓ.toDomainSeq.Ω j ⊆ S.setting₂.D.Ω j := S.A.h𝒳.Ω_subset_chainOldΩ j
  -- the reference transformation
  obtain ⟨q, hq⟩ : ∃ q : Site C.size → G.carrier, ∀ x, (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = S.A.h𝒳.secondReference S.A.𝔫.toBoundaryParams S.A.hL S.Y₃ L.h₀ L.v₀ (bc S.setting₂.D'.toDomSeq x) := ⟨fun x ↦ ⟨_, L.output_centre.source.reference_mem _⟩, fun _ ↦ rfl⟩
  have hm1 : m ≤ 1 / 4 ∧ m ≤ 1 ∧ S.τ₀ + m ≤ 1 / 1024 ∧ S.t₀ + 20 * (S.τ₀ + m) ≤ s ∧ 2 * m ≤ s := by
    have h₁ := hNs.2
    exact ⟨by linarith only [h₁, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [h₁, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [h₁, hτX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [hτX, htX, hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅], by linarith only [hsum, hX₀, hm₀, p₁, p₂, p₃, p₄, p₅]⟩
  -- the second configuration of a pair and of the centre
  have hsec {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ 𝒜 y₂ : Form1 N C.size} {u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς B' 𝔄 A L.h₀ L.v₀ L.A₀ L.θ u₀ y₃ k₃ L.χ₂ J h 𝒜 E υ y₂ g₂ k₂)
      (hk : k₂ = fun x ↦ h (bc S.setting₂.D'.toDomSeq x) * υ (bc S.setting₂.D'.toDomSeq x) * (g₂ x)⁻¹) (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J) {T' : Finset (Site C.size)} (hTY : T' ⊆ S.setting₂.Y) (hfar : ∀ x ∈ T', ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w) :
      (∀ x ∈ S.setting₂.Y, unitNorm S.realField y₂ (S.setting₂.D.spacingAt x) x ≤ m) ∧ ∀ x ∈ T', ∃ w ∈ G.complexified ⊔ G.carrier, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ m ∧ k₂ x = w * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
    obtain ⟨-, -, -, h₁, h₂⟩ := hin I
    obtain ⟨h₃, h₄, -⟩ := hbd K (by rw [S.hCL]) O hk I.fluctuation_eq I.norm_second_gauge_le h₁ h₂ hD₂₃ K.hν.2.2.1 he₃.1 he₃.2 hς₀ hςX (by rw [← hm]; exact hm1.2.1)
    rw [← hm] at h₃ h₄
    refine ⟨h₃, fun x hx ↦ ?_⟩
    rw [hq x]
    exact h₄ x (hTY hx) (hfar x hx)
  have hgauge {k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {T' : Finset (Site C.size)} (hk : ∀ x ∈ T', ∃ w ∈ G.complexified ⊔ G.carrier, ‖(w : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ m ∧ k₂ x = w * (q x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) :
      ∀ x ∈ T', k₂ x ∈ G.complexified ⊔ G.carrier ∧ ∀ X, ‖Ad (k₂ x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k₂ x)⁻¹ X‖ ≤ 2 * ‖X‖ := fun x hx ↦ by
    obtain ⟨w, hw, hwn, e⟩ := hk x hx
    rw [e]
    exact ⟨mul_mem hw (Subgroup.mem_sup_right (q x).2), fun X ↦ norm_Ad_mul_le_two (hwn.trans hm1.1) (q x).2 X⟩
  have hsc {x : Site C.size} : S.ℓ.toDomainSeq.toDomSeq.sc x ≤ S.setting₂.D.toDomSeq.sc x := (S.setting₂.D.toDomSeq.mem_iff x _).1 (S.setting₂.D.mem_toDomSeq_Ω.2 (hℓΩ _ (S.ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (S.ℓ.toDomainSeq.toDomSeq.mem_sc x))))
  have hNt : √N * S.t₀ ≤ 1 / 512 := by
    have := mul_le_mul_of_nonneg_left hts (Real.sqrt_nonneg (N : ℝ))
    linarith only [this, hNs.1]
  have hmove {B' : FlowBase N C.toScales} {𝔄 : Form1 N C.size} {A : S.ℓ.ChainArguments N} {y₃ 𝒜 y₂ : Form1 N C.size} {u₀ k₃ h υ g₂ k₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {J : LinkArgument N C.toScales} {E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
      (O : S.A.h𝒳.IsSecondOutput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ L.Zr S.centre S.ℓ.linkSupport K.m.Cfl K.m.Cl S.e₃ K.m.C₂₈ K.m.ϑcol K.m.ϑf K.m.ϑ K.m.cg K.m.Cβ S.t₀ S.τ₀ S.ς B' 𝔄 A L.h₀ L.v₀ L.A₀ L.θ u₀ y₃ k₃ L.χ₂ J h 𝒜 E υ y₂ g₂ k₂)
      (hk : k₂ = fun x ↦ h (bc S.setting₂.D'.toDomSeq x) * υ (bc S.setting₂.D'.toDomSeq x) * (g₂ x)⁻¹) (I : S.A.h𝒳.IsSecondInput S.A.hL S.A.𝔫 K.ν S.D.Y₃ S.D.Y₂ S.centre S.t₀ S.τ₀ S.ς B' 𝔄 A y₃ k₃ J)
      {T' : Finset (Site C.size)} (hTY : T' ⊆ S.setting₂.Y) (hfar : ∀ x ∈ T', ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n) + 3 * C.L ^ n < dinf x w) :
      ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G s s (C.spacing j) (T' ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F 0 k₂ (S.A.h𝒳.secondConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₂ S.Y₃ S.centre A) := by
    obtain ⟨h₁, h₂⟩ := hsec O hk I hTY hfar
    have hTX₂ : T' ⊆ S.setting₂.X := hTY.trans S.setting₂.Y_subset_X
    refine ⟨_, fun j hj ↦ (DomainSeq.isComplexMoveOn_of_isBaseRep B.hG (𝔖 := S.setting₂) (D₀ := S.ℓ.toDomainSeq) (T := T') (U := S.base₂.extend 1) (βd := K.ν.βd) (α := S.t₀) (τ := S.τ₀) (m := m) (ρ := s) (A := J.form) (y := y₂) (H := 0) (W₀ := J.config) (k := k₂) hTY (fun _ _ ↦ hsc) ht₀ hτ₀ hm₀ hm1.2.2.1 hm1.2.2.2.1
      (hpl S.ℓ.toDomainSeq hℓΩ hTX₂).2 O.linkArgument.isFlowBase.isBaseRep (fun x hx ↦ h₁ x (hTY hx)) (fun b hb ↦ O.secondConfig.form_mem b (bondsIn_mono hTX₂ hb)) (fun b _ ↦ by
        change (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ s
        rw [norm_zero, mul_zero]
        exact ⟨(G.lieCSubmodule B.hG).zero_mem, hs₀⟩) (hgauge h₂) (O.secondConfig.eq_gauge.mono hTY) j hj).congr_base (hbX.mono (Finset.inter_subset_left.trans hTX₂))⟩
  -- the forms and the values along the family
  have hform₂ := S.hv.second_form S.D S.hD S.s S.hs_mem
  have hnear (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) := (L.near y hy).self_of_nhds
  have hcZ₃ : S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre S.centre.arguments = S.centre.field₃.toConfig := Label.AreSmallOld.firstConfig_centre hcen
  refine ⟨fun y hy i hi ↦ ?_, fun T' hT' hfar ↦ ?_⟩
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
  · have hTY : T' ⊆ S.setting₂.Y := fun _ hz ↦ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨(Finset.mem_inter.1 (hT' hz)).1, Finset.mem_compl.1 (Finset.mem_inter.1 (Finset.mem_inter.1 (hT' hz)).2).1⟩, (Finset.mem_inter.1 (Finset.mem_inter.1 (hT' hz)).2).2⟩
    refine ⟨fun y hy ↦ ?_, ?_⟩
    · obtain ⟨O, I, -, -⟩ := hnear y hy
      obtain ⟨F, hF⟩ := hmove O (L.gauge_eq _) I hTY hfar
      exact ⟨F, fun j hj ↦ (hF j hj).mono subset_rfl hsϑ₃ hsϑ₃⟩
    · obtain ⟨F, hF⟩ := hmove L.output_centre L.gauge_centre L.input_centre hTY hfar
      exact ⟨F, fun j hj ↦ (hF j hj).mono subset_rfl hsϑ₃ hsϑ₃⟩

end CoreLean.WilsonLoop

end
