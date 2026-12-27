module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.ChainSecondExists
public import CoreLean.WilsonLoop.Core.SecondConfigReal
public import CoreLean.WilsonLoop.Core.WilsonPartFields

/-!
# The second configuration of the body at a real pair — `lem:component-hypotheses`(ii)

The data of the third configuration `c₁` of the chain of the body are on the outer bonds of the
localisation the averages of a gauged move of the second configuration `c₂` (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `def:chain-pair`(v)).  This file applies `prop:second-configuration` on
the domains `𝖻_X^{∼1}`, `𝖻_X^{∼2}` of the body at a real pair: there `c₂` is a gauge field with
small plaquettes, so that the data of `c₁` outside the component are near regular data
(`Label.AreSmallOld.IsBodyDataNear`).

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.areConfigDomains_bodyCubes`: the domains of the body are
  domains of the second and of the first configuration.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isBodyDataNear_of_isSecondConfig`: the data of `c₁`
  outside the component, from the conclusions of `prop:second-configuration` at real data.

## References

* Core, `lem:component-hypotheses`(ii), `prop:second-configuration`, `def:chain-pair`,
  `def:wilson-part`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace Label.AreSmallOld

/-! ### The domains of the body -/

section Domains

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
include h𝒳 hX

/-- **The domains of the body are domains of the chain** (Core, `def:chain-pair`,
`def:wilson-part`): they are connected and contain the components with which they share a cube. -/
theorem isConfigDomain_bodyCubes {k : ℕ} (hk : k ≤ 3) :
    ℓ.IsConfigDomain 𝒳 (ℓ.bodyCubes X k) where
  isConn := by
    rw [bodyCubes, componentNbhd, ← (h𝒳 X hX).unionSites_cover, CubeGrid.enlargeSites_unionSites,
      ← CubeGrid.unionSites_refine (C.pi_side_dvd_r ℓ.ord_le), CubeGrid.meeting_unionSites]
    exact (CubeGrid.IsConn.refine (C.pi_side_dvd_r ℓ.ord_le) ((CubeGrid.IsConn.cover
      (C.pi_side_dvd_r ℓ.ord_le) (isConn_of_mem_largeComponents
        (h𝒳 X hX).mem_largeComponents)).enlargeIter 2)).enlargeIter k
  subset_of_nonempty_inter := h𝒳.subset_bodyCubes hX hk

/-- **`𝖻_X^{∼1}` and `𝖻_X^{∼2}` are the domains of the second and of the first configuration**
(Core, `def:chain-pair`, `def:wilson-part`), for a pair given on `W⁺`. -/
theorem areConfigDomains_bodyCubes :
    ℓ.AreConfigDomains 𝒳 ℓ.supportPlus (ℓ.bodyCubes X 1) (ℓ.bodyCubes X 2) where
  second := h𝒳.isConfigDomain_bodyCubes hX (by norm_num)
  first := h𝒳.isConfigDomain_bodyCubes hX (by norm_num)
  enlargeSites_subset := (enlargeSites_bodyDomain (l := 1) (k := 1)).subset
  subset_union_treatedRegion := h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num)

/-- **The domains of the body off `𝒲₂` lie in `W⁺`** (Core, `def:chain-pair`(iv)): a site of the
treated components off the old regions lies in `Ω₁`. -/
theorem bodyDomain_sdiff_chainNbhd_subset {k : ℕ} (hk : k ≤ 3) :
    ℓ.bodyDomain X k \ ℓ.chainNbhd P 𝒳 2 ⊆ ℓ.supportPlus := fun x hx ↦ by
  obtain ⟨hxY, hxW⟩ := mem_sdiff.1 hx
  rcases mem_union.1 (h𝒳.bodyDomain_subset_chainNewSupport hX hk hxY) with h | h
  · exact h
  · refine ℓ.support_subset_supportPlus (ℓ.Ω_one_subset_support
      ((Nat.zero_le _).trans_lt (h𝒳 X hX).oldOrder_lt) (by_contra fun hΩ ↦ hxW ?_))
    exact chainNbhd_mono (Nat.zero_le 2)
      (h𝒳.treatedRegion_sdiff_Ω_one_subset (mem_sdiff.2 ⟨h, hΩ⟩))

end Domains

/-! ### The data of `c₁` -/

variable [NeZero N] [CompactSpace G.carrier]

/-- **The data of `c₁` outside the component, from the second configuration at real data** (Core,
the proof of `lem:component-hypotheses`(ii), with `prop:second-configuration`): there are `c > 0`
and `K₁ ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let
`𝔶₂`, `k₂` and `J` be as in the conclusion of `prop:second-configuration` for the pair and the forms
on the domains `𝖻_X^{∼1}`, `𝖻_X^{∼2}`, over a reference field with the constant `t`, at centres with
small polydiscs, let the base `W₀ = e^{ia₀𝐒₀}U` with the constant `τ₀` and `k₂` have values in `G`
and `𝔶₂` in `𝔤`, and let `N(𝔶₂; x) ≤ m`.  Let `𝐇₁` have values in `𝔤` with `a_n‖𝐇₁‖ ≤ s ≤ c` on the
bonds of `𝖻_X ∖ X^{∼-2}`.  Then the data of `c₁` are outside `X^{∼-2}` within `ε` of data regular
with `ε`, for every `ε ≥ 2L²(t + 20(τ₀ + m)), K₁s`.  Here `L²α` and `2L²B₃α` are at most `c` for
`α = t + 20(τ₀ + m)`. -/
theorem exists_isBodyDataNear_of_isSecondConfig {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    (L : ℕ) :
    ∃ c K₁ : ℝ, 0 < c ∧ 1 ≤ K₁ ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G},
      𝔫.toBoundaryParams.r = r → ∀ {K : MinimiserConstants G 𝔫.toBoundaryParams.r C.L},
      𝔫.toBoundaryParams.IsOfMinimiser K → K.IsMinimalOrbit 𝔫.cubeTest.hr 𝔫.cubeTest.hG →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {ν : FlowNumbers} {Zr : MinimiserCentre G C.toScales} {t tΛ : ℝ},
      ν.a₀v = 𝔫.cubeTest.a₀v → ν.a₁v = 𝔫.cubeTest.a₁v →
      h𝒳.IsSecondCentre hL 𝔫 R s ν (ℓ.bodyCubes X 1) 𝒵.box Zr (𝒵.chainAt (f X)) t tΛ →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
      ∀ {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size} {Cfl Cl e βd τ₀ m : ℝ}
        {𝔄 y : Form1 N C.size} {J : LinkArgument N C.toScales} {k : Site C.size → GLN},
      h𝒳.IsSecondConfig hL 𝔫 ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) (𝒵.chainAt (f X)) ℓ.supportPlus
        Cfl Cl e 𝔄 (h𝒳.pairArguments hL 𝔫 R s 𝒵 U f H₁ H₂ H₃) J y k →
      IsBaseRep (h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)) 𝔫.cubeTest.hG βd τ₀
        ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).X
          𝒵.chain.base).extend 1).toConfig J.form J.config →
      (∀ b ∈ bondsIn (h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).X,
        J.config b.1 b.2 ∈ G.carrier ∧ y b.1 b.2 ∈ G.lie) →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).Y, k x ∈ G.carrier ∧
        unitNorm ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL
          (ℓ.bodyDomain X 1)).X 𝒵.chain.base).extend 1).toConfig y ((h𝒳.secondSetting
            𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).D.spacingAt x) x ≤ m) →
      0 ≤ t → 0 ≤ τ₀ → 0 ≤ m → (C.L : ℝ) ^ 2 * (t + 20 * (τ₀ + m)) ≤ c →
      2 * ((C.L : ℝ) ^ 2 * (t + 20 * (τ₀ + m))) ≤ 𝔫.cubeTest.a₁v →
      K.B₃ * (2 * ((C.L : ℝ) ^ 2 * (t + 20 * (τ₀ + m)))) ≤ c →
      ∀ {s₁ : ℝ}, 0 ≤ s₁ → s₁ ≤ c →
      (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2),
        H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ s₁) →
      ∀ {A : Data G C.toScales},
      (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
        b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
          C.complexAverages U i b.1 b.2 = A i b.1 b.2) →
      ∀ {ε : ℝ}, 2 * ((C.L : ℝ) ^ 2 * (t + 20 * (τ₀ + m))) ≤ ε → K₁ * s₁ ≤ ε →
      h𝒳.IsBodyDataNear hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ A ε := by
  obtain ⟨c, K₁, hc, hK₁, H⟩ := exists_isBodyDataNear (N := N) hr hG L
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min c (min (1 / 1024) (1 / (512 * √(N : ℝ)))), K₁, by positivity, hK₁, ?_⟩
  intro C hCL 𝔫 hrr K h𝔟 hK n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f ν Zr t tΛ hν₀ hν₁ hZ hB₆ hpoly U H₁ H₂ H₃
    Cfl Cl e βd τ₀ m 𝔄 y J k hc₂ hbase hreal hk ht hτ₀ hm hα hαa hαB s₁ hs₁ hs₁c hH₁ A hA ε hε hεs
  have hL₁ : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hα₀ : 0 ≤ t + 20 * (τ₀ + m) := by positivity
  have hαα := (le_mul_of_one_le_left hα₀ hL₁).trans hα
  have hα' := hα
  simp only [le_min_iff] at hα' hαB hs₁c hαα
  obtain ⟨-, hα₁, hα₂⟩ := hαα
  have hsupp := inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
    (h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 1) (by norm_num))
  have hcentre := hZ.isRegularCentre
  have hdef := hc₂.isDefined
  rw [hν₀, hν₁] at hcentre
  rw [hν₀] at hdef
  obtain ⟨F, hF, hFp⟩ := hc₂.exists_gField hZ.isReferenceField hbase (fun x hx ↦ (hk x hx).2) ht
    (by
      rw [le_div_iff₀ (by positivity)] at hα₂
      nlinarith) (by linarith) (fun b hb ↦ (hreal b hb).1) (fun b hb ↦ (hreal b hb).2)
        fun x hx ↦ (hk x hx).1
  refine H hCL hrr h𝔟 hK hX (hsupp.symm ▸ hcentre) hB₆ (hpoly.mono (min_le_left _ _)) hdef
    (F₂ := F) (hsupp.symm ▸ hF) hα₀ hα'.1 hαa hαB.1 (fun i hi p hp ↦ hFp i (hi.trans ℓ.ord_le) p
      (by rwa [hsupp] at hp)) hs₁ hs₁c.1 hH₁ hA hε hεs

end Label.AreSmallOld

end CoreLean.WilsonLoop
