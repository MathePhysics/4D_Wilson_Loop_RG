module

public import CoreLean.WilsonLoop.Core.ChainArgumentFamily
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.FamilyMoveField

/-!
# The second configuration over a family of pairs

Core, `prop:second-configuration`, `prop:chain-membership`(iii): for a family of pairs which satisfy the hypotheses of the proposition near the segment from `-i` to `i`, and are holomorphic on the segment and real at the real parameters near zero, the second configurations `(e^{ia₀𝔶₂(z)}W₀(z))^{k₂(z)}` are a family before the third link.

## Main statements

* `Label.AreSmallOld.exists_isFamilyMoveOn_secondConfig`: **the second configuration over a family**.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks AverageHolo Lattices PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
  {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A₀ : Form1 N C.size} {θ : Site C.size → ℝ}

/-- The setting of the first link. -/
local notation "𝔖₃" => firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **The second configuration over a family of pairs** (Core, `prop:second-configuration`, `prop:chain-membership`(iii)): let `𝔶₃`, `k₃` and `𝔶₂`, `k₂` be the maps of the first two configurations for the pairs with the properties `p₁` and `p₂`.  Let the pairs of a family have these properties near the segment from `-i` to `i`, with a base of the constant `τ` over the reference
field, let `𝐒₀`, `W₀`, `𝔄`, and the forms of the links be holomorphic on the segment and real at the real `z` near zero, and let near the segment `eq:second-configuration` hold with `N(𝔶₂; x) ≤ m` on `T`.  Then for `t + 20(τ + m) ≤ ρ` the second configurations are a family `IsFamilyMoveOn` before the third link on `T`. -/
theorem exists_isFamilyMoveOn_secondConfig (hG : G.LieInput) {t τ m ρ : ℝ} {Wp Y₁ : Finset (Site C.size)} (hY : ℓ.AreConfigDomains 𝒳 Wp Y₂ Y) (hT : Y₁ ⊆ (𝔖₂).Y) (href : IsReferenceField 𝔖₂ hG t (SupportField.restrict (𝔖₂).X Z.base))
    (ht : 0 ≤ t) (htN : √N * t ≤ 1 / 512) (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hτm : τ + m ≤ 1 / 1024) (hρ : t + 20 * (τ + m) ≤ ρ)
    -- the maps of the first two configurations
    {p₁ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Prop} {p₂ : FlowBase N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Form1 N C.size → ℓ.ChainArguments N → Prop} {y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size}
    {k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {y₂ : LinkArgument N C.toScales → Form1 N C.size} {k₂ : LinkArgument N C.toScales → (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hmap₁ : h𝒳.IsFirstConfigMap hL 𝔫 Y p₁ y₃ k₃) (hmap₂ : h𝒳.IsSecondConfigMap hL 𝔫 R s Y Y₂ z v A₀ θ p₂ y₃ k₃ y₂ k₂)
    -- the family
    {B : ℂ → FlowBase N C.toScales} {g₂ : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 : ℂ → Form1 N C.size} {A : ℂ → ℓ.ChainArguments N} {J : ℂ → LinkArgument N C.toScales} {h : ℂ → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hJ : ∀ w, J w = ℓ.secondPairArgument P 𝒳 𝔫 R s z Y₂ v A₀ θ (B w) (g₂ w) (A w) (y₃ (B w) (𝔄 w) (A w).form₃) (k₃ (B w) (𝔄 w) (A w).form₃)) (hh : ∀ w, h w = ℓ.secondPairTransform P 𝒳 𝔫 R s z v (A w) (k₃ (B w) (𝔄 w) (A w).form₃))
    -- the properties near the segment
    (hadm : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ w in 𝓝 ((y : ℂ) * Complex.I), p₁ (B w) (𝔄 w) (A w).form₃ ∧ p₂ (B w) (g₂ w) (𝔄 w) (A w))
    (hbase : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ w in 𝓝 ((y : ℂ) * Complex.I), IsBaseRep 𝔖₂ hG ν.βd τ ((SupportField.restrict (𝔖₂).X Z.base).extend 1).toConfig (B w).form (B w).config)
    (hform : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ w in 𝓝 ((y : ℂ) * Complex.I), ∀ b ∈ bondsIn Y₁, (A w).form₁ b.1 b.2 ∈ G.lieC ∧ ℓ.toDomainSeq.spacingAt b.2 * ‖(A w).form₁ b.1 b.2‖ ≤ ρ)
    (hout : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ᶠ w in 𝓝 ((y : ℂ) * Complex.I), (∀ b ∈ bondsIn (𝔖₂).X, y₂ (J w) b.1 b.2 ∈ G.lieC) ∧ (∀ x ∈ (𝔖₂).Y, k₂ (J w) (h w) x ∈ G.carrier ⊔ G.complexified) ∧
      EqOnBondsIn (𝔖₂).Y (h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z (A w)) ((expMul (C.spacing 0 : ℂ) (y₂ (J w)) (B w).config).gauge (k₂ (J w) (h w))) ∧
      (∀ x ∈ Y₁, unitNorm ((SupportField.restrict (𝔖₂).X Z.base).extend 1).toConfig (y₂ (J w)) ((𝔖₂).D.spacingAt x) x ≤ m) ∧ ∀ x ∈ Y₁, ∀ X, ‖Ad (k₂ (J w) (h w) x) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (k₂ (J w) (h w) x)⁻¹ X‖ ≤ 2 * ‖X‖)
    -- the data are holomorphic on the segment
    (hBc : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ ((B w).config μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hBf : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ (B w).form μ x) (y * Complex.I))
    (h𝔄 : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ 𝔄 w μ x) (y * Complex.I)) (h₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ (A w).form₁ μ x) (y * Complex.I))
    (h₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ (A w).form₂ μ x) (y * Complex.I)) (h₃ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ μ x, AnalyticAt ℂ (fun w ↦ (A w).form₃ μ x) (y * Complex.I))
    -- and real at the real parameters near zero
    (hreal : ∀ᶠ x : ℝ in 𝓝 0, ((∀ μ y, (B x).config μ y ∈ G.carrier) ∧ (∀ y, (B x).gauge y ∈ G.carrier ∧ g₂ x y ∈ G.carrier) ∧ ∀ μ y, (B x).form μ y ∈ G.lie) ∧ ∀ μ y, 𝔄 x μ y ∈ G.lie ∧ (A x).form₁ μ y ∈ G.lie ∧ (A x).form₂ μ y ∈ G.lie ∧ (A x).form₃ μ y ∈ G.lie) :
    ∃ (U₀ : GField G C.size) (F : ℂ → Form1 N C.size), ℓ.toDomainSeq.IsFamilyMoveOn G ρ Y₁ U₀ F (fun w ↦ (A w).form₁) (fun w ↦ k₂ (J w) (h w)) (fun w ↦ h𝒳.secondConfig 𝔫.toBoundaryParams hL Wp ((C.pi n ℓ.ord_le).unionSites Y₂) ((C.pi n ℓ.ord_le).unionSites Y) Z (A w)) := by
  have hTX : Y₁ ⊆ (𝔖₂).X := hT.trans (𝔖₂).Y_subset_X
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.ofReal_zero, zero_mul]
    exact Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hX₂ : (𝔖₂).X ⊆ (𝔖₃).Y := hY.enlargeSites_subset
  -- the maps are holomorphic along the family
  have hol : ∀ y ∈ Icc (-1 : ℝ) 1, (∀ b ∈ bondsIn (𝔖₂).X, AnalyticAt ℂ (fun w ↦ y₂ (J w) b.1 b.2) (y * Complex.I)) ∧ ∀ x ∈ (𝔖₂).Y, AnalyticAt ℂ (fun w ↦ (k₂ (J w) (h w) x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    intro y hy
    have k₃a := (hmap₁.holomorphic ℂ B 𝔄 (fun w ↦ (A w).form₃) _ ((hadm y hy).mono fun _ hw ↦ hw.1) (fun b _ ↦ hBc y hy b.1 b.2) (fun b _ ↦ h𝔄 y hy b.1 b.2) fun b _ ↦ h₃ y hy b.1 b.2).2
    have key := hmap₂.holomorphic ℂ B g₂ 𝔄 A _ ((hadm y hy).mono fun _ hw ↦ hw.2) (fun b _ ↦ hBc y hy b.1 b.2) (fun b _ ↦ h𝔄 y hy b.1 b.2) (fun b _ ↦ h₃ y hy b.1 b.2)
      (fun b hb ↦ analyticAt_Ad_inv (k₃a b.2 (hX₂ (mem_bondsIn.1 hb).1)) (h₂ y hy b.1 b.2)) J h hJ hh
    exact ⟨key.2.2.2.2.1, key.2.2.2.2.2⟩
  refine ⟨(SupportField.restrict (𝔖₂).X Z.base).extend 1, _, DomainSeq.isFamilyMoveOn_of_isBaseRep hG (𝔖 := 𝔖₂) (βd := ν.βd) (α := t) (τ := τ) (m := m) (A := fun w ↦ (B w).form) (y := fun w ↦ y₂ (J w)) (W₀ := fun w ↦ (B w).config) hT (fun x _ ↦ ?_) ht htN hτ hm hτm hρ (fun j hj p hp ↦ ?_) hbase
    (fun y hy ↦ (hout y hy).mono fun w hw ↦ ⟨hw.2.2.2.1, fun b hb ↦ hw.1 b (bondsIn_mono hTX hb)⟩) hform (fun y hy ↦ (hout y hy).mono fun w hw x hx ↦ ⟨sup_comm G.carrier G.complexified ▸ hw.2.1 x (hT hx), hw.2.2.2.2 x hx⟩) (fun y hy ↦ (hout y hy).mono fun w hw ↦ hw.2.2.1.mono hT)
    (fun y hy b _ ↦ hBf y hy b.1 b.2) (fun y hy b hb ↦ (hol y hy).1 b (bondsIn_mono hTX hb)) (fun y hy b _ ↦ h₁ y hy b.1 b.2) (fun y hy x hx ↦ (hol y hy).2 x (hT hx)) ?_⟩
  · exact ((𝔖₂).D.toDomSeq.mem_iff x _).1 ((𝔖₂).D.mem_toDomSeq_Ω.2 (h𝒳.Ω_subset_chainOldΩ _ (ℓ.toDomainSeq.mem_toDomSeq_Ω.1 (ℓ.toDomainSeq.toDomSeq.mem_sc x))))
  · exact href.mem_regularFields.1 j hj p (plaquettesIn_mono (Finset.inter_subset_inter hTX (h𝒳.Ω_subset_chainOldΩ j)) hp)
  · -- the values at a real parameter
    filter_upwards [hreal, hx.eventually (hadm 0 h0)] with x ⟨⟨b₁, b₂, b₃⟩, b₄⟩ hp
    have key := hmap₂.real (B x) (g₂ x) (𝔄 x) (A x) hp.2 (fun b _ ↦ b₁ b.1 b.2) (fun y _ ↦ (b₂ y).1) (fun y _ ↦ (b₂ y).2) (fun b _ ↦ ⟨(b₄ b.1 b.2).1, (b₄ b.1 b.2).2.2.2⟩) (fun b _ ↦ (b₄ b.1 b.2).2.2.1) (J x) (h x) (hJ x) (hh x)
    exact ⟨fun b hb ↦ ⟨b₃ b.1 b.2, key.2.2.2.2.1 b (bondsIn_mono hTX hb), (b₄ b.1 b.2).2.1⟩, fun y hy ↦ key.2.2.2.2.2 y (hT hy)⟩

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
