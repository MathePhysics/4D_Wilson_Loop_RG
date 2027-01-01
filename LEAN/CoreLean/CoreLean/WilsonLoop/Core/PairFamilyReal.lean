module

public import CoreLean.WilsonLoop.Core.CutSourceReal
public import CoreLean.WilsonLoop.Core.PairFamilySource

/-!
# The pair and the source of the third field at real second configurations

Core, `def:chain-fields`, `eq:cut-source`, `prop:chain-membership`(iii): where the second configuration and the inner configuration have values in `G`, the pair of the third field has values in `G` and `𝔤`, and the projection of its source has values in `𝔤`.

* `Label.AreSmallOld.cutPairConfig_mem_carrier`, `cutPairEntry_mem_lie`: **the pair is real**.
* `Label.AreSmallOld.exists_eventually_smoothPairSource_mem_lie`: **the source is real on `Y₂`**.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

omit [NeZero N] in
/-- **The configuration of the pair is real** (Core, `def:chain-fields`), on the bonds of a set `X` of sites with both ends in `W' ∪ 𝒲₂`, if `c₂` has values in `G` on the bonds of `X ∩ 𝒴 ∩ W'`, and the inner configuration has values in `G`. -/
theorem cutPairConfig_mem_carrier {X : Finset (Site C.size)} {c₂ U₂ : Config N C.size} (hc : ∀ b ∈ bondsIn (X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), c₂ b.1 b.2 ∈ G.carrier) (hU₂ : ∀ μ x, U₂ μ x ∈ G.carrier)
    {b : Fin 4 × Site C.size} (hb : b ∈ bondsIn (X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2))) : ℓ.cutPairConfig P 𝒳 c₂ U₂ b.1 b.2 ∈ G.carrier := by
  obtain ⟨h₁, h₂⟩ : b.2 ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) ∧ b.2 + unit _ b.1 ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) := mem_bondsIn.1 hb
  rw [cutPairConfig]
  split_ifs with hbY
  · obtain ⟨h₃, h₄⟩ : b.2 ∈ ℓ.chainOuterRegion P 𝒳 ∧ b.2 + unit _ b.1 ∈ ℓ.chainOuterRegion P 𝒳 := mem_bondsIn.1 hbY
    have hsub {x : Site C.size} (hx : x ∈ X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) (hxY : x ∈ ℓ.chainOuterRegion P 𝒳) : x ∈ X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) :=
      mem_inter.2 ⟨(mem_inter.1 hx).1, mem_inter.2 ⟨hxY, (mem_union.1 (mem_inter.1 hx).2).resolve_right (mem_compl.1 hxY)⟩⟩
    exact hc b (mem_bondsIn.2 ⟨hsub h₁ h₃, hsub h₂ h₄⟩)
  · exact hU₂ b.1 b.2

/-- **The second entry of the pair is real** (Core, `def:chain-fields`), at an inner bond of `X` whose neighbours lie in `W' ∪ 𝒲₂`: within `5M_c a_h` of `𝒲₂` the function `θ` is `1`, and beyond the current of `c₂` is read in `𝒴` only. -/
theorem cutPairEntry_mem_lie (hG : G.LieInput) {eMc : ℕ} {X : Finset (Site C.size)} {c₂ U₂ : Config N C.size} (hc : ∀ b ∈ bondsIn (X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)), c₂ b.1 b.2 ∈ G.carrier) (hU₂ : ∀ μ x, U₂ μ x ∈ G.carrier)
    {b : Fin 4 × Site C.size} (hb : b ∈ innerBondsIn X) (hbT : siteNbhd {b.2} 1 ⊆ ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) :
    ℓ.cutPairEntry P 𝒳 hG (ℓ.chainCutoff P 𝒳 eMc (11 / 2)) c₂ U₂ (current (C.spacing 0 : ℂ) hG c₂) b.1 b.2 ∈ G.lie := by
  have hinter {T : Finset (Site C.size)} (hT : siteNbhd {b.2} 1 ⊆ T) : b ∈ innerBondsIn (X ∩ T) := by
    have h₁ : b ∈ innerBondsIn T := innerBondsIn_mono hT (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self b.2) b.1)
    exact mem_innerBondsIn.2 fun ν hν ↦ ⟨subset_inter (mem_innerBondsIn.1 hb ν hν).1 (mem_innerBondsIn.1 h₁ ν hν).1, subset_inter (mem_innerBondsIn.1 hb ν hν).2 (mem_innerBondsIn.1 h₁ ν hν).2⟩
  have h₁ : current (C.spacing 0 : ℂ) hG (ℓ.cutPairConfig P 𝒳 c₂ U₂) b.1 b.2 ∈ G.lie :=
    current_mem_lie_of_bondsIn (C.spacing 0) hG (X := X ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) (fun d hd ↦ cutPairConfig_mem_carrier hc hU₂ hd) (hinter hbT)
  have hρ : 1 ≤ C.L ^ eMc * C.L ^ P.oldOrder n := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  rw [cutPairEntry]
  by_cases hx : b.2 ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ eMc * C.L ^ P.oldOrder n))
  · have hθ : ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 = 1 := chainCutoff_eq_one (k := 5) (by norm_num) hx
    rw [hθ, Complex.ofReal_one, one_smul, sub_self, zero_smul, add_zero]
    exact h₁
  · have hY : siteNbhd {b.2} 1 ⊆ ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport := fun z hz ↦ by
      have hzW : z ∉ ℓ.chainNbhd P 𝒳 2 := fun h ↦ hx (by
        have h₂ : Blocks.dinf z b.2 ≤ 1 := by simpa [mem_siteNbhd] using hz
        exact mem_siteNbhd.2 ⟨z, h, (Blocks.dinf_comm b.2 z).trans_le (h₂.trans (hρ.trans (Nat.le_mul_of_pos_left _ (by norm_num))))⟩)
      exact mem_inter.2 ⟨mem_compl.2 hzW, (mem_union.1 (hbT hz)).resolve_right hzW⟩
    have h₂ : current (C.spacing 0 : ℂ) hG c₂ b.1 b.2 ∈ G.lie := current_mem_lie_of_bondsIn (C.spacing 0) hG (X := X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) hc (hinter hY)
    have h₃ : (1 - ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 : ℂ) = ((1 - ℓ.chainCutoff P 𝒳 eMc (11 / 2) b.2 : ℝ) : ℂ) := by rw [Complex.ofReal_sub, Complex.ofReal_one]
    rw [h₃]
    exact hG.add_mem _ (G.smul_mem_lie h₁ _) _ (G.smul_mem_lie h₂ _)

/-- **The source of the third field is real on `Y₂`** at the real members of a family of pairs near a point (Core, `eq:cut-source`, `prop:chain-membership`(iii)): for `L ≥ 3` there is `a > 0`, depending on `G` and `L` only, with the following property. Let the configuration at `z₀` be the transform by a `k` with values in `G` on `Y₂` of a configuration which is `e^{ia₀A}` with `a_h‖A‖ ≤ a` near the surface of `𝒲₂`, and let the
configurations be continuous at `z₀` on the bonds of `Y₂` with both ends in `W' ∪ 𝒲₂`. Then at the members near `z₀` with values in `G` on these bonds the projection of the source onto `𝔤ᶜ` has values in `𝔤` at every bond at which the second entry has. -/
theorem exists_eventually_smoothPairSource_mem_lie (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) :
    ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}, (∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) → ∀ {W₀ : Config N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, k x ∈ G.carrier) →
      (∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), W₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      ∀ {U : ℂ → Config N C.size} {J : ℂ → Form1 N C.size} {z₀ : ℂ}, U z₀ = W₀.gauge k →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), ContinuousAt (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₂, ∀ μ : Fin 4, ∀ᶠ z in 𝓝 z₀, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)), U z b.1 b.2 ∈ G.carrier) → J z μ x ∈ G.lie →
        piProj 𝔟.hG (h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x) ∈ G.lie := by
  obtain ⟨a, ha, H⟩ : ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {θ θ₁ : Site C.size → ℝ} {U : ℂ → Config N C.size} {J : ℂ → Form1 N C.size} {z₀ : ℂ} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size} {μ : Fin 4},
      (∀ y ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), v y ∈ G.carrier) →
      (∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) → ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
        U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), ContinuousAt (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) →
      ∀ᶠ z in 𝓝 z₀, (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), U z b.1 b.2 ∈ G.carrier) → J z μ x ∈ G.lie → piProj 𝔟.hG (h𝒳.pairSource 𝔟 hL θ θ₁ (U z) (J z) μ x) ∈ G.lie := exists_eventually_pairSource_mem_lie G hL₃
  refine ⟨a, ha, fun {C} hCL {n ℓ P 𝒳 h𝒳 𝔟 hL} he {Y₂} hY {W₀ k} hk hS {U J z₀} hU₀ hUa x hx μ ↦ ?_⟩
  by_cases hxW : x ∈ siteNbhd (ℓ.chainNbhd P 𝒳 2) (9 * (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))
  swap
  · refine Eventually.of_forall fun z _ _ ↦ ?_
    have e : h𝒳.smoothPairSource 𝔟 hL (U z) (J z) μ x = 0 := pairSource_apply_eq_zero (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) (U := U z) (J := J z) isChainCut_chainCutoff he hxW μ
    rw [e, RelativeAverage.piProj_self 𝔟.hG (G.lie_subset_lieC G.zero_mem_lie)]
    exact G.zero_mem_lie
  have hxS : x ∈ ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc := mem_inter.2 ⟨hx, hxW⟩
  have hsub : siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) ⊆ (C.pi n ℓ.ord_le).unionSites Y₂ := h𝒳.siteNbhd_subset_unionSites 𝔟 hL hY hxS
  obtain ⟨A, hA⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2), W₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hS
  have hmem {z : Site C.size} (hz : z ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) : z ∈ (C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2) := by
    refine mem_inter.2 ⟨hsub hz, ?_⟩
    by_cases hzW : z ∈ ℓ.chainNbhd P 𝒳 2
    · exact mem_union_right _ hzW
    · exact mem_union_left _ (h𝒳.mem_linkSupport_of_near_surfaceSites 𝔟 hL hxS hz hzW)
  have hbonds : bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) ⊆ bondsIn ((C.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.linkSupport ∪ ℓ.chainNbhd P 𝒳 2)) := bondsIn_mono fun z hz ↦ hmem hz
  refine (H hCL (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he (θ := ℓ.chainCutoff P 𝒳 𝔟.eMc (11 / 2)) (θ₁ := ℓ.chainCutoff P 𝒳 𝔟.eMc (15 / 2)) (U := U) (J := J) (z₀ := z₀) (v := k) (x := x) (μ := μ) (fun y hy ↦ hk y (hsub hy)) (fun c hc hxc ↦ ⟨A, fun b hb ↦ ?_⟩) fun b hb ↦ hUa b (hbonds hb)).mono fun z hz h₁ h₂ ↦ hz (fun b hb ↦ h₁ b (hbonds hb)) h₂
  have hcells : C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ⊆ ℓ.surfaceSites P 𝒳 Y₂ 𝔟.eMc \ ℓ.chainNbhd P 𝒳 2 := bondCells_subset_surfaceSites (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL) he hY hc hx hxc
  obtain ⟨h₁, h₂⟩ : W₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA b (bondsIn_mono hcells hb)
  refine ⟨?_, h₂⟩
  rw [hU₀, Config.gauge, Config.gauge, h₁]

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
