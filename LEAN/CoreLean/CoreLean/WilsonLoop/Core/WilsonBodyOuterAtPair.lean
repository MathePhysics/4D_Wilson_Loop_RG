module

public import CoreLean.WilsonLoop.Core.BodyChainReal
public import CoreLean.WilsonLoop.Core.WilsonTailAtPair

/-!
# The bound of `ω'_T` from the hypotheses of the Wilson tail

The terms of the cubes `Δ` of (K4) outside the inner part of a component `X` have the bound `ω'_T`
(Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:lumped-real`, `def:left-behind`(K4)).
`MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal` gives it for the real
minimisers of `lem:wilson-tail` and with a number `t₁` which bounds the plaquettes of `c₁` near the
cubes.  Here both are taken from `Label.AreSmallOld.HasWilsonTailAt`: no minimiser is given, and
`t₁` is the number `t` of the Wilson tail, which bounds the plaquettes of `c₁` on the whole body
outside the old region, as in the Core.

## Main statements

* `Label.AreSmallOld.IsWilsonTailAt.plaqDev_le_of_enlargeSites_subset_bodyDomain`: the
  plaquettes of `c₁` on the body outside `X`, in the unit `a_n`.
* `MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_hasWilsonTailAt`: the bound.

## References

* Core, `prop:lumped-real`, `def:left-behind`(K4), `lem:component-hypotheses`(ii),
  `lem:wilson-tail`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] in
/-- **The plaquettes of `c₁` on the body outside `X`** (Core, `lem:wilson-tail`,
`prop:lumped-real`): based in a set `Y` outside `X` with `Y^{∼1} ⊆ 𝖻_X`, for instance a cube `Δ` of
`def:left-behind`(K4) outside `X^{∼1}`, they lie in the layer `n` of the sequence localised to
`𝖻_X`, so that their bound in `Label.AreSmallOld.IsWilsonTailAt` is `t (a₀/a_n)²`. -/
theorem Label.AreSmallOld.IsWilsonTailAt.plaqDev_le_of_enlargeSites_subset_bodyDomain
    {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
    {h𝒳 : ℓ.AreSmallOld P 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
    {X : Finset (C.pi n ℓ.ord_le).Idx} {a b t : ℝ} {F c₁ c₃ c₀ U₀ Uₙ : GField G C.size}
    {V₁ V₀ : Data G C.toScales} {V : GField G (C.cellNum n)} {body full box free : Config N C.size}
    (h : h𝒳.IsWilsonTailAt hL 𝔟 X a b t F c₁ c₃ c₀ U₀ Uₙ V₁ V₀ V body full box free)
    {Y : Finset (Site C.size)} (hY : (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0)
    (hYX : Disjoint Y ((C.pi n ℓ.ord_le).unionSites X)) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p.2.1 < p.2.2) (hpY : p.1 ∈ Y) :
    (plaqDev c₁ p : ℝ) ≤ t * (C.spacing 0 / C.spacing n) ^ 2 := by
  have hX := h𝒳 X h.mem
  have hpX := disjoint_left.1 hYX hpY
  have hz {z : Site C.size} (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) :=
    mem_minimalDomain_bodyDomain_and_le_dinf 𝔟 hL hY hYX hp hpY hz
  have hS := hX.isBodySeq_labelSeqOn 𝔟 (Nat.zero_le 3)
  have hsc : (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).toDomSeq.sc p.1 = n :=
    Blocks.DomSeq.sc_eq_of_mem_of_succ_eq_empty _ (hS.subset_Ω (mem_sdiff.2
      ⟨(hz (by simp [plaqCorners])).1, fun hi ↦ hpX (componentInterior_subset X hi)⟩))
      (coe_eq_empty.2 hS.Ω_succ)
  have key := h.body_plaq p (mem_plaquettesIn.2 ⟨hp, fun z h' ↦ by
    have hz₀ := minimalDomain_subset (Nat.zero_lt_of_lt hX.oldOrder_lt) (hz h').1
    -- the corners lie off `X^{∼-2}`, so in `Ω_n ⊆ W⁺`
    refine mem_inter.2 ⟨hz₀, ((ℓ.toDomainSeq.Ω_anti (Nat.one_le_of_lt hX.oldOrder_lt)).trans
      ℓ.hasCollar_supportPlus.Ω_one_subset) (hX.bodyDomain_sdiff_subset_Ω (Nat.zero_le 3)
        (mem_sdiff.2 ⟨hz₀, fun hzi ↦ ?_⟩))⟩
    have h₀ := (hz h').2 z hzi
    have h₁ := C.one_le_M_mul_R_mul_pow n
    rw [Blocks.dinf_self, mul_zero] at h₀
    omega⟩)
    fun ho ↦ hpX (hX.oldNbhd_subset_unionSites le_rfl hX.oldOrder_lt (by norm_num) ho)
  rwa [hsc] at key

/-- **The terms of the cubes outside the inner part of a component, at a pair with the hypotheses of
the Wilson tail** (Core, `prop:lumped-real`, the bound of `ω'_T` in its proof): the theorem
`exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal` with `Label.AreSmallOld.HasWilsonTailAt` in the
place of its hypotheses on the real minimisers.  Let `Y` lie outside `X`, `Y^{∼1} ⊆ 𝖻_X`, and let
`w` be a weight with values in `[0, 1]` of plaquettes based in `Y`, for instance the indicator
of the plaquettes based in the union `Y` of the cubes `Δ` of (K4).  Then

`|-A(g''(·)⁻² w, c₁) + g_n⁻² A(w, c₃^full)| ≤
  A g_n⁻² 𝒩 (a_⋆² e^{-δ₂MR_n/8} + a_⋆ b_out) + 3 β 𝒩 t²`, `b_out = K_o (K₁ h + a e^{-δ₂MR_n/8})`,

with the numbers `a_⋆` and `t` of the Wilson tail.  The hypotheses on the centres, on the links and
on the Wilson tail are the conclusion of
`MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument`.  The bound `h` of the forms off
`X^{∼1}` is a multiple of `e^{-½δ₅MR_n}` for the fields of the chain
(`Label.AreSmallOld.spacing_mul_norm_le_of_unitDecaysFrom`).

The constants come in the order of `exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal`. -/
theorem MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_hasWilsonTailAt {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ K : MinimiserConstants G r L,
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ (Q : LocalisedBackgroundConstants) {cA : ℝ}, 0 < cA →
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Ko : ℝ, 1 ≤ Ko ∧ ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.TwoMinimisersComparison hr hG eMc Kd Q → K.TwoAveragesComparison hr hG eMc Kd Q cA →
    ∀ {n : ℕ} {P : ROperationParams} {a α h : ℝ}
      (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs P.aStar
        (Ko * (K₁ * h + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8))))),
      K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs a 0 → a ≤ c₀ → P.aStar ≤ a →
      0 ≤ α → (L : ℝ) ^ 2 * α ≤ a → 0 ≤ h → K₁ * h ≤ c₀ →
    ∀ {ℓ : Label C n} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
      (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) {g : ℕ → ℝ} {β : ℝ} {φ : ℕ → Site C.size → ℝ},
      ℓ.Separated → ℓ.AreCutoffs φ → |(g (n - 1) ^ 2)⁻¹ - (g n ^ 2)⁻¹| ≤ β →
    ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {s : ℝ} {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
      {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G},
      h𝒳.AreBodyCentresRegular hnum.le_L 𝔫 X 𝒵 f c →
    ∀ {F F₃ F₂ : GField G C.size} {H₁ H₂ H₃ : Form1 N C.size},
      h𝒳.AreBodyLinksReal hnum.le_L 𝔫 R s X 𝒵 f H₁ H₂ H₃ F F₃ F₂ α →
      ℓ.AreBodyFormsSmall X H₁ H₂ H₃ h →
    ∀ {b t : ℝ}, h𝒳.HasWilsonTailAt hnum.le_L 𝔫 R s X 𝒵 F f H₁ H₂ H₃ b t →
    ∀ {Y : Finset (Site C.size)}, (C.pi n ℓ.ord_le).enlargeSites 1 Y ⊆ ℓ.bodyDomain X 0 →
      Disjoint Y ((C.pi n ℓ.ord_le).unionSites X) →
    ∀ {w : Site C.size × Fin 4 × Fin 4 → ℝ},
      (∀ p, p.2.1 < p.2.2 → w p ≠ 0 → p.1 ∈ Y ∧ w p ∈ Set.Icc (0 : ℝ) 1) →
      ‖-plaquetteAction (fun p ↦ invCouplingSq g φ n p.1 * w p)
            (h𝒳.bodyConfig hnum.le_L 𝔫 R s X 𝒵 F.toConfig f H₁ H₂ H₃) +
          ((g n ^ 2)⁻¹ : ℝ) * plaquetteAction w (h𝒳.fullConfig hnum.le_L 𝔫 X 𝒵 F.toConfig)‖ ≤
        A * ((g n ^ 2)⁻¹ * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) *
          (P.aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
            P.aStar * (Ko * (K₁ * h + a * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)))))) +
        3 * β * (∑ _x ∈ Y, (C.spacing 0 / C.spacing n) ^ 4) * t ^ 2 := by
  obtain ⟨c, hc, K₁, hK₁, H⟩ :=
    MinimiserConstants.exists_norm_wilsonBodyOuter_le_of_areBodyLinksReal (N := N) hr hG L
  refine ⟨c, hc, K₁, hK₁, fun K ↦ ?_⟩
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := H K
  refine ⟨Cs, hCs, cs, hcs, fun Q cA hcA ↦ ?_⟩
  obtain ⟨A, hA, Ko, hKo, c₀, hc₀, H⟩ := H Q hcA
  refine ⟨A, hA, Ko, hKo, c₀, hc₀, ?_⟩
  intro C 𝔫 eMc Kd hS hMc hmin hav n P a α h hnum hnum₂ hac haa hα hαa hh hhc ℓ 𝒳 h𝒳 g β φ hsep
    hφ hβ X R s 𝒵 f hZ F F₃ F₂ H₁ H₂ H₃ hl hfm b t hW Y hY hYX w hw
  obtain ⟨c₁, c₃, c₀, U₀, Uₙ, V₁, V₀, V, hW, -⟩ := hW
  refine H 𝔫 hS hMc hmin hav hnum hnum₂ hac haa hα hαa hh hhc h𝒳 hsep hφ hβ hZ hl hfm hW hY hYX
    fun p hp hne ↦ ?_
  obtain ⟨hpY, hwp⟩ := hw p hp hne
  exact ⟨hpY, hwp, hW.plaqDev_le_of_enlargeSites_subset_bodyDomain hY hYX hp hpY⟩

end CoreLean.WilsonLoop
