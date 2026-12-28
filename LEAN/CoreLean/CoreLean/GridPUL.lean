module

public import CoreLean.GridLayerInD
public import CoreLean.GridPU

@[expose] public section

/-! # `lem:walk-locality-layers`: the partition of unity under a grid map, cubes of every level

Step (a) of the proof of `lem:walk-locality-layers`: a cube of `𝒟` which contains a point `x` has a side of at most
`2M_wa_n` and lies in the box of the radius `2L^{m_M+n}` about `x`, so that, where the domains of the two settings
correspond on the set of the grid map (`GridMap.LayersCorr`), the cubes which enter the partition of unity at `x`
correspond to those at `τx` (`GridMap.inD_cubeMap_iff` in place of the argument by the region of the step), and
`N'²(τx) = N²(x)` (`N2_map_L`), `h'_{τ□}(τx) = h_□(x)` (`hpu_map_L`). The cubes need not have the level `n`: a cube of
`𝒟` has a level at most `n` (`index_le_of_InD`), and its `□̃⁰` lies within `L^{m_M+n}` of its centre
(`enl0_vma_le`).
* `enl0_vma_le`, `N2_map_L`, `hpu_map_L`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal WalkBridge PartitionUnity RetainedUnit GridMaps

/-- **The sites of `□̃⁰` of a cube of a level at most `n` lie within `L^{m_M+n}` of the site below its centre.** -/
lemma enl0_vma_le {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {n : ℕ}
    (q : (WalkBridge.toScales T hM hR).Idx) (hq : (q.1 : ℕ) ≤ n) {z : Site (SequenceAverages.N0 T)}
    (hz : z ∈ enl q 0) (ν : Fin 4) : |(z ν - ciSite q ν).valMinAbs| ≤ ((T.L ^ (T.mM + n) : ℕ) : ℤ) := by
  rw [mem_enl_iff_vma] at hz
  obtain ⟨h1, h2⟩ := hz ν
  simp only [zero_add, Nat.cast_one, one_mul] at h1 h2
  have hle : ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) ≤ ((T.L ^ (T.mM + n) : ℕ) : ℤ) := by
    exact_mod_cast Nat.pow_le_pow_right T.Lpos (by omega)
  rw [abs_le]
  constructor <;> omega

/-- **A grid map carries `N²` for cubes of every level**: `N'²(τx) = N²(x)` for `x ∈ X` with the box of the radius
`2L^{m_M + n}` around `x` in `X`, `8L^{m_M + n} < N₀`, where the domains correspond on `X`. -/
theorem N2_map_L (S S' : SeqDom) {n : ℕ} (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))} (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X) (hcorr : τ.LayersCorr)
    (hDcorr : ∀ x ∈ X, (walkSeq S' n mw hmw' hC').ef (τ.map x) ∈ ΩD' ↔ (walkSeq S n mw hmw hC).ef x ∈ ΩD)
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx : x ∈ X)
    (hbox : ∀ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ 2 * ((S.L ^ (mw + n) : ℕ) : ℤ)) → z ∈ X)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC')) :
    (toDomainsDirichlet _ hM' hR' hD').N2 (WalkBridge.lift _ (τ.map x)) =
      (toDomainsDirichlet _ hM hR hD).N2 (WalkBridge.lift _ x) := by
  have hLT : (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L := hL
  have hmT : (walkSeq S' n mw hmw' hC').mM = (walkSeq S n mw hmw hC).mM := rfl
  set P : ℤ := ((S.L ^ (mw + n) : ℕ) : ℤ) with hP
  have hP1 : (1 : ℤ) ≤ P := by
    have : 1 ≤ S.L ^ (mw + n) := Nat.one_le_pow _ _ S.Lpos
    simp only [hP]
    exact_mod_cast this
  have hsmZ : 8 * P < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by simp only [hP]; exact_mod_cast hsm
  have hsmZ' : 8 * P < (SequenceAverages.N0 (walkSeq S' n mw hmw' hC') : ℤ) := by simp only [hP]; exact_mod_cast hsm'
  -- the sizes of the cubes of a level at most `n`
  have h2P : ∀ j : ℕ, j ≤ n → 2 * S.L ^ (mw + j) < SequenceAverages.N0 (walkSeq S n mw hmw hC) ∧
      2 * S.L ^ (mw + j) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by
    intro j hj
    have : S.L ^ (mw + j) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
    omega
  -- `□̃⁰` of a cube of `𝒟` whose profile does not vanish at `x` lies in `X`
  have hsub_of : ∀ q : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).Idx, (q.1 : ℕ) ≤ n →
      x ∈ enl q 0 → enl q 0 ⊆ X := by
    intro q hqn hxq z hz
    refine hbox z fun ν => ?_
    have hz1 : |(z ν - ciSite q ν).valMinAbs| ≤ P := enl0_vma_le q hqn hz ν
    have hx1 : |(x ν - ciSite q ν).valMinAbs| ≤ P := enl0_vma_le q hqn hxq ν
    have hx2 : |(-(x ν - ciSite q ν)).valMinAbs| ≤ P := by
      rw [vma_neg_of_small _ (by omega), abs_neg]; exact hx1
    have e : z ν - x ν = (z ν - ciSite q ν) + -(x ν - ciSite q ν) := by ring
    rw [e, vma_add_of_small _ _ hz1 hx2 (by omega)]
    exact (abs_add_le _ _).trans (by omega)
  have near : ∀ q : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).Idx,
      (toDomainsDirichlet (walkSeq S n mw hmw hC) hM hR hD).InD q →
      (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift (walkSeq S n mw hmw hC) x) ≠ 0 →
        (q.1 : ℕ) ≤ n ∧ enl q 0 ⊆ X := by
    intro q hq hφ
    have hlev : (q.1 : ℕ) ≤ n := index_le_of_InD S mw hmw hC hD q hq
    exact ⟨hlev, hsub_of q hlev (mem_enl_of_phi_ne q hφ)⟩
  symm
  unfold PartitionUnity.Domains.N2
  refine Finset.sum_bij_ne_zero (fun q _ _ => τ.cubeMap (hM' := hM') (hR' := hR') hk q)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · -- injectivity
    intro q₁ _ h₁ q₂ _ h₂ h
    obtain ⟨hq₁, hφ₁⟩ := ite_sq_ne_zero h₁
    obtain ⟨hq₂, hφ₂⟩ := ite_sq_ne_zero h₂
    obtain ⟨hl₁, hs₁⟩ := near q₁ hq₁ hφ₁
    obtain ⟨hl₂, hs₂⟩ := near q₂ hq₂ hφ₂
    exact τ.cubeMap_injOn hk hLT hmT (by omega) (by omega) (hs₁ (refSite_mem_enl q₁ 0)) (hs₁ (ciSite_mem_enl q₁ 0))
      (hs₂ (refSite_mem_enl q₂ 0)) (hs₂ (ciSite_mem_enl q₂ 0)) h
  · -- surjectivity
    intro q'' _ h''
    obtain ⟨hq'', hφ''⟩ := ite_sq_ne_zero h''
    have h0 := mem_enl_of_phi_ne q'' hφ''
    have hlev'' : (q''.1 : ℕ) ≤ n := index_le_of_InD S' mw hmw' hC' hD' q'' hq''
    -- the site below the centre of `q''` is within `P` of `τx`
    have hc'' : ∀ ν, |(ciSite q'' ν - τ.map x ν).valMinAbs| ≤ (P.toNat : ℤ) := by
      intro ν
      have h1 : |(τ.map x ν - ciSite q'' ν).valMinAbs| ≤ P := by
        have h1' := enl0_vma_le q'' hlev'' h0 ν
        have e : ((((walkSeq S' n mw hmw' hC').L ^ ((walkSeq S' n mw hmw' hC').mM + n) : ℕ)) : ℤ) = P := by
          rw [hLT]; rfl
        rwa [e] at h1'
      have e : ciSite q'' ν - τ.map x ν = -(τ.map x ν - ciSite q'' ν) := by ring
      rw [e, vma_neg_of_small _ (by omega), abs_neg, Int.toNat_of_nonneg (by omega)]
      exact h1
    obtain ⟨y, hyx, hyc⟩ := τ.box_image hx P.toNat
      (fun z hz => hbox z fun ν => (hz ν).trans (by rw [Int.toNat_of_nonneg (by omega)]; omega))
      (by have := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P by omega); omega) hc''
    rw [Int.toNat_of_nonneg (show (0 : ℤ) ≤ P by omega)] at hyx
    -- the sites within `P` of `y` lie in `X`
    have hboxy : ∀ z, (∀ ν, |(z ν - y ν).valMinAbs| ≤ P) → z ∈ X := fun z hz => hbox z fun ν => by
      have e : z ν - x ν = (z ν - y ν) + (y ν - x ν) := by ring
      have h1 := hz ν
      have h2 := hyx ν
      rw [e, vma_add_of_small _ _ h1 h2 (by omega)]
      exact (abs_add_le _ _).trans (by omega)
    have hy : y ∈ X := hboxy y fun ν => by rw [sub_self, ZMod.valMinAbs_zero, abs_zero]; omega
    have hPq : (((walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q''.1 : ℕ)) : ℕ) : ℤ) ≤ P := by
      simp only [hP]
      exact_mod_cast Nat.pow_le_pow_right S.Lpos (by show mw + (q''.1 : ℕ) ≤ mw + n; omega)
    obtain ⟨q, hqq, hcq⟩ := τ.cubeMap_preimage hk hLT hmT q'' (by omega) hy hyc
      (fun z hz => hboxy z fun ν => (hz ν).trans hPq)
    have hlev : (q.1 : ℕ) ≤ n := by
      have := congrArg (fun p : (WalkBridge.toScales (walkSeq S' n mw hmw' hC') hM' hR').Idx => (p.1 : ℕ)) hqq
      exact this ▸ hlev''
    have hsubq : enl q 0 ⊆ X := fun z hz => hboxy z fun ν => by
      have h1 : |(z ν - ciSite q ν).valMinAbs| ≤ P := enl0_vma_le q hlev hz ν
      rwa [hcq] at h1
    have href := hsubq (refSite_mem_enl q 0)
    have hci : ciSite q ∈ X := by rw [hcq]; exact hy
    have hInD := (τ.inD_cubeMap_iff hk hLT hmT hD hD' hcorr hDcorr q (by omega) hsubq (h2P _ hlev).1 (h2P _ hlev).2).1
      (by rw [hqq]; exact hq'')
    have hφ : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift (walkSeq S n mw hmw hC) x) ≠ 0 := by
      rw [← τ.phi_map hk hLT hmT q (by omega) href hci hx, hqq]
      exact hφ''
    refine ⟨q, Finset.mem_univ _, ?_, hqq⟩
    simp only [hInD, ite_true]
    exact pow_ne_zero 2 hφ
  · -- the terms agree
    intro q _ h
    obtain ⟨hq, hφ⟩ := ite_sq_ne_zero h
    obtain ⟨hl, hs⟩ := near q hq hφ
    have hq' := (τ.inD_cubeMap_iff hk hLT hmT hD hD' hcorr hDcorr q (by omega) hs (h2P _ hl).1 (h2P _ hl).2).2 hq
    simp only [hq, hq', ite_true]
    rw [τ.phi_map hk hLT hmT q (by omega) (hs (refSite_mem_enl q 0))
      (hs (ciSite_mem_enl q 0)) hx]

/-- **A grid map carries the partition of unity for cubes of every level**: `h'_{τ□}(τx) = h_□(x)` for a cube of level
at most `n + 1` with its reference site and the site below its centre in `X`, and `x ∈ X` as in `N2_map_L`. -/
theorem hpu_map_L (S S' : SeqDom) {n : ℕ} (hk : S'.k = S.k) (hL : S'.L = S.L)
    (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hmw' : mw ≤ (oldSeq S' n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (hC' : RetainedBaseCells (oldSeq S' n) mw)
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {hM' : 12 ≤ (walkSeq S' n mw hmw' hC').L ^ (walkSeq S' n mw hmw' hC').mM}
    {hR' : 12 * (walkSeq S' n mw hmw' hC').L ≤ (walkSeq S' n mw hmw' hC').R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    {ΩD' : Set (Tor (ellT (walkSeq S' n mw hmw' hC').L (walkSeq S' n mw hmw' hC').mT))} (hD' : GridDirichlet (walkSeq S' n mw hmw' hC') hM' hR' ΩD')
    {X : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}
    (τ : GridMap (walkSeq S n mw hmw hC) (walkSeq S' n mw hmw' hC') n X) (hcorr : τ.LayersCorr)
    (hDcorr : ∀ x ∈ X, (walkSeq S' n mw hmw' hC').ef (τ.map x) ∈ ΩD' ↔ (walkSeq S n mw hmw hC).ef x ∈ ΩD)
    {x : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hx : x ∈ X)
    (hbox : ∀ z, (∀ ν, |(z ν - x ν).valMinAbs| ≤ 2 * ((S.L ^ (mw + n) : ℕ) : ℤ)) → z ∈ X)
    (hsm : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S n mw hmw hC))
    (hsm' : 8 * S.L ^ (mw + n) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (q.1 : ℕ) ≤ n + 1)
    (href : refSite (N := SequenceAverages.N0 (walkSeq S n mw hmw hC)) S.L mw q.1 q.2 ∈ X)
    (hci : ciSite (T := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) q ∈ X) :
    (toDomainsDirichlet _ hM' hR' hD').hpu (τ.cubeMap (hM' := hM') (hR' := hR') hk q)
        (WalkBridge.lift _ (τ.map x)) =
      (toDomainsDirichlet _ hM hR hD).hpu q (WalkBridge.lift _ x) := by
  have hLT : (walkSeq S' n mw hmw' hC').L = (walkSeq S n mw hmw hC).L := hL
  have hN := N2_map_L S S' hk hL mw hmw hmw' hC hC' hD hD' τ hcorr hDcorr hx hbox hsm hsm'
  have hφ := τ.phi_map (hM' := hM') (hR' := hR') hk hL rfl q hq href hci hx
  unfold PartitionUnity.Domains.hpu
  rw [hN, hφ]
  by_cases h0 : (WalkBridge.toScales (walkSeq S n mw hmw hC) hM hR).φ q (WalkBridge.lift _ x) = 0
  · simp only [h0, zero_div, ite_self]
  · -- the membership in `𝒟` is carried
    have hxq := mem_enl_of_phi_ne q h0
    set P : ℤ := ((S.L ^ (mw + n) : ℕ) : ℤ) with hP
    have hsmZ : 8 * P < (SequenceAverages.N0 (walkSeq S n mw hmw hC) : ℤ) := by simp only [hP]; exact_mod_cast hsm
    -- `□̃⁰` lies in `X` once the level is at most `n`
    have hsub_of : (q.1 : ℕ) ≤ n → enl q 0 ⊆ X := fun hqn z hz => hbox z fun ν => by
      have hz1 : |(z ν - ciSite q ν).valMinAbs| ≤ P := enl0_vma_le q hqn hz ν
      have hx1 : |(x ν - ciSite q ν).valMinAbs| ≤ P := enl0_vma_le q hqn hxq ν
      have hx2 : |(-(x ν - ciSite q ν)).valMinAbs| ≤ P := by
        rw [vma_neg_of_small _ (by omega), abs_neg]; exact hx1
      have e : z ν - x ν = (z ν - ciSite q ν) + -(x ν - ciSite q ν) := by ring
      rw [e, vma_add_of_small _ _ hz1 hx2 (by omega)]
      exact (abs_add_le _ _).trans (by omega)
    have h2P : (q.1 : ℕ) ≤ n → 2 * S.L ^ (mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq S n mw hmw hC) ∧
        2 * S.L ^ (mw + (q.1 : ℕ)) < SequenceAverages.N0 (walkSeq S' n mw hmw' hC') := by
      intro hqn
      have : S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (mw + n) := Nat.pow_le_pow_right S.Lpos (by omega)
      omega
    have hiff : (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) ↔
        (toDomainsDirichlet _ hM hR hD).InD q := by
      constructor
      · intro h
        have hqn : (q.1 : ℕ) ≤ n := index_le_of_InD S' mw hmw' hC' hD' _ h
        exact (τ.inD_cubeMap_iff hk hLT rfl hD hD' hcorr hDcorr q hq (hsub_of hqn) (h2P hqn).1 (h2P hqn).2).1 h
      · intro h
        have hqn : (q.1 : ℕ) ≤ n := index_le_of_InD S mw hmw hC hD q h
        exact (τ.inD_cubeMap_iff hk hLT rfl hD hD' hcorr hDcorr q hq (hsub_of hqn) (h2P hqn).1 (h2P hqn).2).2 h
    by_cases hI : (toDomainsDirichlet _ hM hR hD).InD q
    · simp only [hI, hiff.2 hI, ite_true]
    · have hI' : ¬ (toDomainsDirichlet _ hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) :=
        fun h => hI (hiff.1 h)
      simp only [hI, hI', ite_false]

end WalkFamilies
end CoreLean
