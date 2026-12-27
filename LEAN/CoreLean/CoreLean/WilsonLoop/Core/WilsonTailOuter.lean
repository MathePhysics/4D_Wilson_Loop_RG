module

public import CoreLean.WilsonLoop.Core.BoxTests
public import CoreLean.WilsonLoop.Core.WilsonTailFree

/-!
# The outer plaquettes of the Wilson tail — `lem:wilson-tail`(4)

## Main statements

* `MinimiserConstants.exists_norm_wilsonOuter_sub_le` compares the full and body configurations.

## Implementation notes

Use the top minimal domain of the body minus the second shrink of the component. It is a
union of blocks of side `M_c a_n`, so its free sequence is supported there, and both original
sequences have the top layer throughout. All shrinks are on the grid `𝗋_n`.

## References

Core, `lem:wilson-tail`(4), `def:chain-pair`(i),(v), `def:label-data`(i),(iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

local notation "W" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "R" => C.r n ℓ.ord_le
local notation "width" => C.M * C.R n * C.L ^ n

/-- **The two margins of the outer plaquettes** (Core, `lem:wilson-tail`(4)).
The base is a full width from the exterior of the body. Some corner is less than half
a width from the exterior of `X`, hence far from the second shrink. -/
private theorem Label.IsSmallOld.wilsonOuter_margin (hX : ℓ.IsSmallOld P X)
    (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (p : Site C.size × Fin 4 × Fin 4)
    (hp : p.2.1 < p.2.2) (hn : ℓ.wilsonOuterWeight X p ≠ 0) :
    p.1 ∈ ℓ.componentNbhd X 1 ∧ ℓ.wilsonOuterWeight X p = 1 ∧
    ∀ z ∈ plaqCorners p.1 p.2.1 p.2.2, ∀ y ∈
      (minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ (ℓ.bodyDomain X 0) n \ ℓ.componentInterior X 2)ᶜ,
      width ≤ 2 * dinf z y := by
  obtain ⟨hx, -, hi⟩ := hX.mem_sdiff_of_indicator_sub_wilsonInnerWeight_ne_zero (p := p)
    (A := p.1 ∈ ℓ.componentNbhd X 1)
    (fun h ↦ ℓ.unionSites_subset_componentNbhd X (h (mem_plaqCorners_self _ _ _))) hp
    (by simpa [wilsonOuterWeight, Set.indicator] using hn)
  refine ⟨hx, by simp [wilsonOuterWeight, hx, hi], ?_⟩
  have hb := (R).distGE_enlargeSites_compl 1 (ℓ.componentNbhd X 1)
  rw [one_mul, CubeSystem.r_side, componentNbhd, CubeGrid.enlargeSites_enlargeSites] at hb
  have hsh := Label.distGE_componentInterior (ℓ := ℓ) X 1
  rw [one_mul] at hsh
  have hm : 32 * C.L ^ 𝔟.eMc * C.L ^ n ≤ width := by
    refine le_trans ?_ (C.two_mul_pow_mul_pow_le_M_mul_R_mul_pow
      (show 𝔟.eMc + 1 < C.eM from 𝔟.eMc_add_two_le) n n)
    rw [pow_succ', ← mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  rw [mul_assoc] at hm
  have hpos := Nat.mul_pos (pow_pos C.L_pos 𝔟.eMc) (pow_pos C.L_pos n)
  have near (u) (hu : u ∈ plaqCorners p.1 p.2.1 p.2.2) : dinf p.1 u ≤ 1 :=
    dinf_le_iff.2 (Cubes.near_iff.1 (touch_of_corners hp.ne (.inl rfl)
      (by simpa [plaqCorners] using hu)))
  have ho : p.1 ∉ ℓ.componentInterior X := by
    intro h
    unfold wilsonInnerWeight at hi
    split_ifs at hi with hnear
    · exact one_ne_zero hi
    push Not at hnear
    obtain ⟨u, hu, v, hv, huv⟩ := hnear
    have h₁ := hsh p.1 h v hv
    have h₂ := dinf_triangle p.1 u v
    have := near u hu
    omega
  intro z hz y hy
  have h₁ := dinf_triangle p.1 z y
  have h₃ := near z hz
  by_contra! hd
  apply mem_compl.1 hy
  refine mem_sdiff.2 ⟨mem_minimalDomain_of_distGE (Nat.add_le_add 𝔟.heMc ℓ.ord_le) ?_, ?_⟩
  · intro u hu v hv
    obtain rfl := (mem_singleton.1 hv).symm
    have hd' := hb p.1 hx u (mem_compl.2 fun h ↦
      mem_compl.1 hu (componentNbhd_two_subset_bodyDomain h))
    have h₂ := dinf_triangle p.1 y u
    rw [dinf_comm y u] at h₂
    have h₄ := minimalDepth_le_four_mul (S := C.toScales) (by omega) 𝔟.M₁_le n
    rw [mul_assoc 4] at h₄
    omega
  · exact fun h ↦ ho (Label.mem_componentInterior_of_dinf_le h (by rw [dinf_comm]; omega))

open Label

variable [CompactSpace G.carrier] {r : ℝ}

/-- **The fourth bracket of the Wilson tail** (Core, `lem:wilson-tail`(4)).
On the original layer `n` in the body, away from `W_h^{∼1}`, the data `V` of the third link
read the label datum `V₀` on bonds of the first shrink and the averages of `F` elsewhere
(`def:chain-pair`(i),(v)). Assume the agreement of `V₀` with those averages outside the
second shrink (`def:label-data`(i),(iii)). No data on the outer bonds of the localisation
are identified. -/
theorem MinimiserConstants.exists_norm_wilsonOuter_sub_le [NeZero N] (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (K : MinimiserConstants G r L) (Q : LocalisedBackgroundConstants) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧
    ∀ {C : CubeSystem} (𝔟 : BoundaryParams C G), C.L = L → ∀ (hL : 28 ≤ C.L),
      K.R₂ * K.M₁ ≤ C.L ^ 𝔟.eMc → 0 < 𝔟.M₁ → 𝔟.eMc ≤ C.eM₂ →
    ∀ {Kd : BackgroundFieldNumbers}, K.IsMinimalOrbit hr hG →
      K.TwoMinimisersComparison hr hG 𝔟.eMc Kd Q → Cs ≤ Q.Cs →
    ∀ {aStar b : ℝ}, 0 ≤ aStar → 2 * aStar ≤ K.a₁v → 2 * K.B₃ * aStar ≤ cs →
      K.IsOperationClass Kd 𝔟.eMc (2 * K.B₃ * aStar) →
      b + 4 * Q.Cs * K.B₃ * aStar ≤ 4 * Q.Cs * K.B₃ * Q.aCirc →
      4 * Q.Cs * K.B₃ * aStar + b ≤ r →
    ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳), X ∈ 𝒳 →
    ∀ {F : GField G C.size} {V : Data G C.toScales} {V₀ : GField G (C.cellNum n)},
      (∀ c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le, c ∈ C.bondsWithin n ℓ.ord_le (ℓ.bodyDomain X 0) →
        c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.oldNbhd X (P.oldOrder n) 1) →
        V n c.1 c.2 = if c ∈ C.bondsWithin n ℓ.ord_le (ℓ.componentInterior X)
        then V₀ c.1 c.2 else Data.averages hr F n c.1 c.2) →
      (∀ c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le,
        c ∈ C.bondsWithin n ℓ.ord_le (ℓ.componentInterior X) →
        c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.componentInterior X 2) →
        V₀ c.1 c.2 = Data.averages hr F n c.1 c.2) →
      ℓ.IsWilsonData X hr hG aStar b (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2))
        (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳)
        (Data.averages hr F) V →
    ∀ {U U' : GField G C.size} {t t' : RetainedGauge.TransportRule},
      IsMinimal hr (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)) (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        hG K.a₀v (Data.averages hr F) (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      IsMinimal hr (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0))
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) hG K.a₀v V
        (restrict (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) U') →
      (h𝒳.newSeqOn 𝔟 hL (ℓ.bodyDomain X 2)).IsAxialGaugeOn (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳)
        (TransportRule.ofRetained C.toScales hr hG t) hr (Data.averages hr F)
        (restrict (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) U) →
      (ℓ.labelSeqOn 𝔟 (ℓ.bodyDomain X 0)).IsAxialGaugeOn
        (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) (TransportRule.ofRetained C.toScales hr hG t') hr
        V (restrict (ℓ.bodyDomain X 0 ∩ ℓ.chainNewSupport 𝒳) U') →
    ∀ (j : Site C.size → ℕ), (∀ x, j x ≤ n) → ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteAction (ℓ.wilsonOuterWeight X) U.toConfig -
        plaquetteAction (ℓ.wilsonOuterWeight X) U'.toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * ℓ.wilsonCount P X j * (aStar + b) ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  obtain ⟨A, hA, Cs, hCs, cs, hcs, H⟩ := exists_norm_wilsonTop_sub_le hr hG K Q
  refine ⟨A, hA, Cs, hCs, cs, hcs, ?_⟩
  intro C 𝔟 hCL hL hMc hM₁ hM₂ Kd hK hcomp hCsQ a b ha ha₁ hac hα hroom hrb
    n ℓ P X 𝒳 h𝒳 hX F V V₀ hglue hlabel hdata U U' t t' hU hU' hax hax' j hj g
  rw [inter_eq_left.2 (h𝒳.bodyDomain_subset_chainNewSupport hX (by norm_num : 0 ≤ 3))]
    at hdata hU' hax'
  have hs := h𝒳 X hX
  have hn := hs.oldOrder_lt
  let B := ℓ.bodyDomain X 0
  let I := ℓ.componentInterior X 2
  let Z := minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ B n \ I
  have hZ : Z ⊆ B := sdiff_subset.trans (minimalDomain_subset (by omega))
  have hZI : Disjoint Z I := disjoint_left.2 fun _ h ↦ (mem_sdiff.1 h).2
  have hXΩ : (C.pi n ℓ.ord_le).unionSites X \ ℓ.Ω n ⊆ I :=
    hs.unionSites_sdiff_Ω_eq_componentInterior_two.subset
  have hΩ : Z ⊆ ℓ.Ω n := by
    intro x hx
    by_cases hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X
    · exact by_contra fun h ↦ disjoint_left.1 hZI hx (hXΩ (mem_sdiff.2 ⟨hxX, h⟩))
    apply ℓ.Λ_subset_Ω
    have hxZ : x ∉ ℓ.Z n := by
      intro h
      obtain ⟨X', hX', hx'⟩ := ℓ.exists_mem_largeComponents_of_mem_Z h
      exact disjoint_left.1 (hs.disjoint_bodyDomain hX' (fun he ↦ hxX (he ▸ hx'))
        (by norm_num : 0 ≤ 3)) (hZ hx) hx'
    simpa [Label.Z] using hxZ
  have hgrid := Nat.add_le_add 𝔟.heMc ℓ.ord_le
  have hU₀ : (C.grid (𝔟.eMc + n) hgrid).IsUnion Z := by
    refine (isUnion_minimalDomain hgrid).sdiff
      (((C.r n ℓ.ord_le).isUnion_shrinkSites _ 2).of_dvd ?_)
    exact (Scales.grid_side_dvd hgrid (Nat.add_le_add C.eM_le_mT ℓ.ord_le)
      (Nat.add_le_add_right 𝔟.eMc_le_eM n)).trans (C.pi_side_dvd_r ℓ.ord_le)
  have hsub := bodyDomain_mono (ℓ := ℓ) (X := X) (by norm_num : 0 ≤ 2)
  refine H 𝔟 hCL hL hMc hM₁ hM₂ hK hcomp hCsQ ha ha₁ hac hα hroom hrb h𝒳 hX
    isUnion_bodyDomain hU₀ (DomainSeq.localisedSeq_Ω_subset_minimalSeq 1)
    (DomainSeq.localisedSeq_Ω_of_lt (Nat.lt_succ_self n)) (hZ.trans hsub) hZ ?_ (.inl ?_) ?_
    (hs.wilsonOuter_margin 𝔟 hL) hdata hU hU' hax hax' j hj g
  · rw [AreSmallOld.newSeqOn, DomainSeq.localisedSeq_Ω_of_le le_rfl]
    exact subset_inter (hΩ.trans ((h𝒳.Ω_subset_chainOldΩ n).trans (chainOldΩ_subset_chainNewΩ n)))
      (sdiff_subset.trans (minimalDomain_mono hsub n))
  · rw [DomainSeq.localisedSeq_Ω_of_le le_rfl]
    exact subset_inter hΩ sdiff_subset
  · intro c hc
    have hcΩ := Scales.mem_bondsWithin.1 (Scales.bondsWithin_mono hΩ hc)
    have hcL : c ∈ ℓ.toDomainSeq.layerBonds n ℓ.ord_le := by
      rw [DomainSeq.mem_layerBonds]
      refine ⟨Or.inl hcΩ.1, ?_⟩
      change _ ∉ ℓ.Ω _ ∧ _ ∉ ℓ.Ω _
      simp [ℓ.Ω_of_lt _ (Nat.lt_succ_self n)]
    have ho : c ∉ C.bondsMeeting n ℓ.ord_le I := by
      obtain ⟨hl, hr⟩ := Scales.mem_bondsWithin.1 hc
      exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (disjoint_left.1 hZI hl)
        (disjoint_left.1 hZI hr)
    have hW : ℓ.oldNbhd X (P.oldOrder n) 1 ⊆ I := by
      have := hs.isActive.oldOrder_lt_baseOrder
      have := hs.isActive.baseOrder_add_one_lt
      rw [hs.unionSites_sdiff_Ω_eq_oldNbhd] at hXΩ
      exact (hs.oldNbhd_subset_oldNbhd le_rfl (by omega) (by omega) (by norm_num)).trans
        ((oldNbhd_mono (by norm_num)).trans hXΩ)
    rw [hglue c hcL (Scales.bondsWithin_mono hZ hc) (fun h ↦ ho (Scales.bondsMeeting_mono hW h))]
    split_ifs with h
    · exact hlabel c hcL h ho
    · rfl

end CoreLean.WilsonLoop
