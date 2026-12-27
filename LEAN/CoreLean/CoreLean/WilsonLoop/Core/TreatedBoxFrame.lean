module

public import CoreLean.WilsonLoop.Core.BodyCentreReference
public import CoreLean.WilsonLoop.Core.BoxGaugeRegular

/-!
# The gauge of the box of a treated component at the new background

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the remark after `prop:second-configuration`: the
hypothesis (b) of that proposition, the gauge of the box `Λ_X` in which the field is small, holds at
the restriction of a minimal configuration, by `lem:box-gauge` on a cube `□ ⊇ Λ_X` of side
`100 M a_n`.  This file proves it at the new background `U_n` of an operation, and with it the
conditions of the first two configurations of the body without a hypothesis on the box.

## Implementation notes

* **The cube.**  `Λ_X` lies in a cube of `100` cubes of `π_n` on a side
  (`Label.IsSmallOld.inCube_treatedBox`).  On a small torus this cube may be the whole torus, where
  a gauge field with small plaquettes has no small gauge.  As `Λ_X` does not wrap around the torus
  (`Label.IsSmallOld.inShortBox_treatedBox`), it then lies in a cube with one cube of `π_n` less
  than the torus on a side (`CubeGrid.exists_box_of_inShortBox`).
* **The number `R_n`.**  As in the Core, the neighbourhood of `□` lies in `X` because `R_n ≥ L`
  (`γ < e^{-1/2}`, `def:admissible`(iii); `StepNumbers.IsAdmissible.L_le_R`).
* **The block size.**  `M ≥ L^{m₀}` with a number `m₀` of `G` and `L` (`lem:box-gauge` with the
  constants of `Core/BoxGaugeRegular.lean`); it holds in the regime of the parameters, where the
  exponent `eM₁ ≤ e_M` is above every given number of `r_G`, `G` and `L`
  (`ZeroCouplingSetting.eventually_le_eM₁`).

## Main statements

* `CubeGrid.exists_box_of_inShortBox`: the cube `□` around a union of cubes of a grid.
* `Label.IsSmallOld.exists_box_treatedBox`: the cube around `Λ_X`, with its neighbourhood in `X`.
* `Label.RChoice.ChainHyp.exists_isBoxFrame_treatedBox`: the gauge of `Λ_X` at `U_n`.
* `Label.RChoice.exists_isFirstCentre_isSecondCentre_of_boxGauge`: the conditions of the two
  configurations on the centre of the body, with the gauge of the box.

## References

* Core, `prop:second-configuration` and the remark after it, `lem:box-gauge`,
  `lem:reduced-regions`(ii), `def:treated-components`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Lattices LatticePaths

/-! ### Frames on smaller sets -/

section Frame

variable {N : ℕ} {S : Scales} {G : GaugeGroup N} {n : ℕ} {β t : ℝ} {Λ Λ' : Finset (Site S.size)}
  {U U' : Config N S.size} {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N S.size}

/-- An inner site of a set is one of every larger set. -/
theorem IsInnerSite.mono {m : ℕ} [NeZero m] {Λ Λ' : Finset (Site m)} {x : Site m}
    (h : IsInnerSite Λ' x) (hΛ : Λ' ⊆ Λ) : IsInnerSite Λ x := fun ν ↦
  ⟨bondsIn_mono hΛ (h ν).1, fun μ ↦ bondsIn_mono hΛ ((h ν).2 μ)⟩

/-- A frame of a set is one of every smaller set. -/
theorem IsBoxFrame.mono (h : IsBoxFrame S G n β t Λ U v A) (hΛ : Λ' ⊆ Λ) :
    IsBoxFrame S G n β t Λ' U v A :=
  ⟨fun x hx ↦ h.gauge_mem x (hΛ hx), fun b hb ↦ h.form_mem b (bondsIn_mono hΛ hb),
    fun b hb ↦ h.gauge_eq b (bondsIn_mono hΛ hb), fun b hb ↦ h.norm_le b (bondsIn_mono hΛ hb),
    fun x hx ↦ h.unitNorm_le x (hx.mono hΛ),
    fun x z γ hx hz ↦ h.gradIncrement_le x z γ (hx.mono hΛ) (hz.mono hΛ)⟩

/-- A frame reads the field on the bonds of the set only. -/
theorem IsBoxFrame.congr_field (h : IsBoxFrame S G n β t Λ U v A)
    (hU : EqOnBondsIn Λ U U') : IsBoxFrame S G n β t Λ U' v A :=
  { h with
    gauge_eq := fun b hb ↦ by
      rw [← h.gauge_eq b hb, Config.gauge, Config.gauge, hU b hb] }

end Frame

/-! ### The cube around a union of cubes of a grid -/

/-- **A cube around a union of cubes of a grid**: a nonempty union `A` of cubes of a grid of side
`s`, which lies in a cube of `w` cubes on a side and does not wrap around the torus, lies in a cube
of side `q ≤ w s` which is smaller than the torus by at least `s`. -/
theorem CubeGrid.exists_box_of_inShortBox {n : ℕ} [NeZero n] {g : CubeGrid n} {A : Finset (Site n)}
    (hA : g.IsUnion A) (hne : A.Nonempty) (hs : Cubes.InShortBox A) {c : g.Idx} {w : ℕ}
    (hc : A ⊆ g.unionSites (Cubes.box c fun _ ↦ w)) :
    ∃ (x₀ : Site n) (q : ℕ), 0 < q ∧ q ≤ w * g.side ∧ q + g.side ≤ n ∧
      A ⊆ Cubes.box x₀ fun _ ↦ q := by
  obtain ⟨x, hx⟩ := hne
  have key : ∀ {b : g.Idx} {t : ℕ}, A ⊆ g.unionSites (Cubes.box b fun _ ↦ t) → t < g.num →
      t ≤ w → ∃ (x₀ : Site n) (q : ℕ), 0 < q ∧ q ≤ w * g.side ∧ q + g.side ≤ n ∧
        A ⊆ Cubes.box x₀ fun _ ↦ q := by
    intro b t hb ht htw
    obtain ⟨a, ha⟩ := CubeGrid.exists_unionSites_box_eq b fun _ ↦ t
    refine ⟨a, g.side * t, ?_, ?_, ?_, ha ▸ hb⟩
    · have := Cubes.mem_arc.1 (Cubes.mem_box.1 ((ha ▸ hb) hx) 0)
      omega
    · rw [mul_comm]
      exact Nat.mul_le_mul_right _ htw
    · calc g.side * t + g.side = g.side * (t + 1) := by ring
        _ ≤ g.side * g.num := Nat.mul_le_mul_left _ ht
        _ = n := g.side_mul_num
  rcases lt_or_ge w g.num with hw | hw
  · exact key hc hw le_rfl
  · obtain ⟨Y, rfl⟩ := CubeGrid.isUnion_iff_exists.1 hA
    obtain ⟨b, hb⟩ := Cubes.isSmall_iff_exists_subset_box.1
      (Cubes.inShortBox_iff_isSmall.1 (CubeGrid.inShortBox_of_inShortBox_unionSites hs))
    have hnum := NeZero.pos g.num
    exact key (CubeGrid.unionSites_mono hb) (by omega) (by omega)

namespace Label

/-- **The cube around the box of a component** (Core, the remark after
`prop:second-configuration`): `Λ_X` lies in a cube of side at most `100 M a_n`, smaller than the
torus by at least `M a_n`, whose points and those within `M a_n` of it lie in `X`, if `R_n ≥ L`. -/
theorem IsSmallOld.exists_box_treatedBox {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (hR : C.L ≤ C.R n) :
    ∃ (x₀ : Site C.size) (q : ℕ), 0 < q ∧ q ≤ 100 * (C.M * C.L ^ n) ∧
      q + C.M * C.L ^ n ≤ C.size ∧ ℓ.treatedBox P X ⊆ Cubes.box x₀ (fun _ ↦ q) ∧
      siteNbhd (Cubes.box x₀ fun _ ↦ q) (C.M * C.L ^ n) ⊆ (C.pi n ℓ.ord_le).unionSites X := by
  obtain ⟨hj, c, hc⟩ := hX.inCube_treatedBox
  have hside : (C.r (P.baseOrder C n + 1) hj).side = C.M * C.L ^ n :=
    (hX.isActive.r_side_baseOrder ℓ.ord_le).trans (CubeSystem.pi_side _)
  have hun : (C.r (P.baseOrder C n + 1) hj).IsUnion (ℓ.treatedBox P X) :=
    hX.isUnion_treatedBox.of_dvd (dvd_of_eq (hX.isActive.r_side_baseOrder ℓ.ord_le))
  obtain ⟨x, hx⟩ := hX.treatedBox_nonempty
  obtain ⟨x₀, q, hq, hq', hqn, hsub⟩ :=
    CubeGrid.exists_box_of_inShortBox hun ⟨x, hx⟩ hX.inShortBox_treatedBox hc
  rw [hside] at hq' hqn
  refine ⟨x₀, q, hq, hq', hqn, hsub, fun y hy ↦ ?_⟩
  by_contra hyX
  obtain ⟨z, hz, hyz⟩ := mem_siteNbhd.1 hy
  have h₁ := hX.distGE_treatedBox_compl x hx y (mem_compl.2 hyX)
  have h₂ : dinf x z ≤ q := (dinf_le_iff.2 (Cubes.near_iff.1
    (Cubes.near_of_mem_box (fun _ ↦ le_rfl) (hsub hx) hz))).trans (Nat.sub_le _ _)
  have h₃ : dinf x y ≤ q + C.M * C.L ^ n :=
    (dinf_triangle x z y).trans (add_le_add h₂ (dinf_comm y z ▸ hyz))
  have h₄ : 280 * (C.M * C.L ^ n) ≤ 10 * (C.M * C.R n * C.L ^ n) := by
    calc 280 * (C.M * C.L ^ n) = 10 * (C.M * 28 * C.L ^ n) := by ring
      _ ≤ _ := by gcongr; exact hL.trans hR
  have h₅ : 0 < C.M * C.L ^ n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos n)
  omega

namespace RChoice

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The gauge of the box of a component at the new background** (Core, the remark after
`prop:second-configuration`, by `lem:box-gauge`).  There are `m₀`, `c > 0` and `B'(β)`, depending
on `G` and `L` only, such that for `M ≥ L^{m₀}`, `R_n ≥ L` and `M B₃ε₁ ≤ c` every continuation `U`
of the new background `U_n` has a gauge on the box `Λ_X` of a treated component, which is a frame
with the constant `B'(β) M B₃ε₁` for every `0 < β < 1`. -/
theorem ChainHyp.exists_isBoxFrame_treatedBox (hG : G.LieInput) {L : ℕ} (hL₅ : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c : ℝ) (B' : ℝ → ℝ), 0 < c ∧ (∀ β, 0 ≤ B' β) ∧ ∀ {C : CubeSystem}, C.L = L →
      m₀ ≤ C.eM → ∀ {n : ℕ}, C.L ≤ C.R n → ∀ {ℓ : Label C n} {P : OperationParams}
        {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P}
        {K' : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
        {K : CriticalExpansionNumbers} {ε₁ α₀ α₁ : ℝ} {V W₀ : Data G C.toScales}
        {VΛ Vn : GField G (C.cellNum n)},
      ρ.ChainHyp 𝔟 hL hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn → K'.IsMinimalOrbit 𝔟.hr 𝔟.hG →
      C.M * (K'.B₃ * ε₁) ≤ c →
      ∀ {U : GField G C.size},
        SupportField.restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔟 hL hρ V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      ∃ (v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N C.size), ∀ β : ℝ, 0 < β →
        β < 1 → IsBoxFrame C.toScales G n β (B' β * (C.M * (K'.B₃ * ε₁))) (ℓ.treatedBox P X)
          U.toConfig v A := by
  obtain ⟨m₀, c, B, B', hc, hB, hB', H⟩ := exists_boxGauge_of_mem_regularFields (G := G) hG hL₅
  refine ⟨m₀, c, B', hc, fun β ↦ hB.trans (hB' β), ?_⟩
  intro C hCL hm₀ n hR ℓ P 𝔟 hL ρ hρ K' Kd K ε₁ α₀ α₁ V W₀ VΛ Vn hH hK hεc U hU X hX
  obtain ⟨x₀, q, hq, hq', hqn, hsub, hnbhd⟩ := (hρ X hX).exists_box_treatedBox hL hR
  have hM : L ^ m₀ ≤ C.M := hCL ▸ Nat.pow_le_pow_right C.L_pos hm₀
  have hLn : C.L ^ n ≤ C.M * C.L ^ n := Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  obtain ⟨v, A, h⟩ := H (S := C.toScales) hCL (hρ.chainNewSeq hL) hM le_rfl le_rfl ℓ.ord_le hq
    (hq'.trans (Nat.mul_le_mul_right _ (by norm_num))) ((Nat.add_le_add_left hLn q).trans hqn)
    (W := ℓ.chainNewSupport ρ.treated)
    (fun x hx ↦ hρ.hasCollar_chainNewSupport hL x x hx (by simp))
    (hnbhd.trans (subset_inter ((unionSites_subset_treatedRegion hX).trans subset_union_right)
      (hρ.unionSites_subset_chainNewSeq_Ω hL hX)))
    (mul_nonneg K'.B₃_nonneg hH.ε₁_pos.le) hεc
    (hH.restrict_mem_regularFields_of_eq_chainNewMember hK hU)
  refine ⟨v, A, fun β hβ hβ₁ ↦ ((h.isBoxFrame β hβ hβ₁).mono hsub).congr_field
    ((SupportField.eqOnBondsIn_toConfig_extend_restrict _ U 1).mono
      ((hρ X hX).treatedBox_subset_unionSites.trans
        ((unionSites_subset_treatedRegion hX).trans subset_union_right)))⟩

/-- **The hypotheses of the first two configurations on the reference field hold at the new
background** (Core, `prop:first-configuration`, `prop:second-configuration` and the remark after
it): `exists_isFirstCentre_isSecondCentre` with the gauge of the box of `X`, which `lem:box-gauge`
gives (`ChainHyp.exists_isBoxFrame_treatedBox`).  There are moreover `m₀`, `c_Λ > 0` and `B_Λ(β)`,
depending on `G` and `L` only, such that for `M ≥ L^{m₀}`, `R_n ≥ L` and `M B₃ε₁ ≤ c_Λ` the
hypotheses of `prop:second-configuration` hold with `t_Λ = B_Λ(β) M B₃ε₁`, the Core's
`K_Λ M B₃ε₁`, for the exponent `β = (1 + β_d)/2`. -/
theorem exists_isFirstCentre_isSecondCentre_of_boxGauge {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL₅ : 5 ≤ L) :
    ∃ (m₀ : ℕ) (c A cΛ : ℝ) (BΛ : ℝ → ℝ), 0 < c ∧ 1 ≤ A ∧ 0 < cΛ ∧ (∀ β, 0 ≤ BΛ β) ∧
      ∀ {C : CubeSystem}, C.L = L → m₀ ≤ C.eM → ∀ {n : ℕ}, C.L ≤ C.R n → ∀ {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' → 15 * N ≤ Kd.Cd' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {cR CR : ℝ}, K'.IsLocalReferenceConstants 𝔫.cubeTest.hG eMc cR CR → K'.B₃ * ε₁ ≤ cR →
      ∀ {ε : ℝ}, A * ((K'.B₃ + Kd.B₆ * Kd.Cd * (1 + Kd.B₆)) * ε₁) ≤ ε → Kd.Cd' * ε ≤ K'.a₁v →
      C.M * (K'.B₃ * ε₁) ≤ cΛ →
      ∀ {ν : FlowNumbers}, ν.a₀v = K'.a₀v → ν.a₁v = K'.a₁v → ν.radius ≤ Kd.Cd * ε →
      ν.bound = Kd.B₆ → -1 < ν.βd → ν.βd < 1 →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ ρ.treated →
      ∀ {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}, 𝒵.box = z →
      ρ.IsNewBackgroundCentre 𝔫.toBoundaryParams hL hρ Kd ε
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀
        (ρ.boxesBackground 𝔫 R s P Vt) Vn (ℓ.bodyDomain X 1) (ℓ.bodyDomain X 2) 𝒵.chain →
      ∀ f : ComponentFields C n P.toOperationParams G,
      hρ.IsFirstCentre hL 𝔫 R s ν (ℓ.bodyCubes X 2) 𝒵.box
        ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ (𝒵.chainAt f)
          (CR * (K'.B₃ * ε₁)) ∧
        hρ.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X 1) 𝒵.box
          ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩
            (𝒵.chainAt f) (CR * (K'.B₃ * ε₁))
              (BΛ ((1 + ν.βd) / 2) * (C.M * (K'.B₃ * ε₁))) ∧
      ∀ {aᵥ : ℝ}, K'.a₀v ≤ aᵥ → Kd.Cd * ε ≤ aᵥ → Kd.B₆ * (Kd.Cd * ε) ≤ aᵥ →
        (𝒵.chainAt f).HasSmallNumbers
          ⟨Data.averages 𝔫.cubeTest.hr 𝒵.chain.base, 𝒵.chain.base, Kd.Cd * ε, Kd.B₆⟩ ν.a₀v aᵥ := by
  obtain ⟨c, A, hc, hA, H⟩ := exists_isFirstCentre_isSecondCentre (G := G) hr L
  obtain ⟨m₀, cΛ, BΛ, hcΛ, hBΛ, HΛ⟩ := ChainHyp.exists_isBoxFrame_treatedBox (G := G) hG hL₅
  refine ⟨m₀, c, A, cΛ, BΛ, hc, hA, hcΛ, hBΛ, ?_⟩
  intro C hCL hm₀ n hR ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ
    hT PN hN hCd hO hsmall cR CR hRf hεc ε hAε hε hεΛ ν hν₀ hν₁ hνr hνb hβ hβ₁ Vn hVn X hX 𝒵 hbox
    hchain f
  obtain ⟨h₁, h₂, h₃⟩ := H hCL h𝔫 hT hN hCd hO hsmall hRf hεc hAε hε hν₀ hν₁ hνr hνb hVn hX hbox
    hchain f
  obtain ⟨w, A', hw⟩ := HΛ hCL hm₀ hR (hT.chainHyp hsmall hVn) hO.minimiserSetting.isMinimalOrbit
    hεΛ hchain.restrict_base hX
  exact ⟨h₁, h₂ ⟨w, A', hw _ (by linarith) (by linarith)⟩, h₃⟩

end RChoice

end Label

end CoreLean.WilsonLoop
