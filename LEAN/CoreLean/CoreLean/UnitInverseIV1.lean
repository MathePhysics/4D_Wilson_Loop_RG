module

public import CoreLean.UnitInverseII2

@[expose] public section

/-! # `lem:unit-inverse-walks`(iii), (iv): the family of the parametrix

BALABAN_CORE.tex, l. 10768, with the shift of `UnitInverseWalksT`. The parametrix runs with the family
`𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)`: the terms of `Γ_S` composed with `π` on the right (`walkFamily_diag`, `‖πZ‖ ≤ √N‖Z‖`) and the
shift terms `𝒵^U_□ = h_□²(1 − π1_S)` (`zopU_family`). Its sum is `Γ_Sπ + 1 − π1_S` at the pairs where `(𝒦_ι)` is an
expansion of `Γ_S` (`zsumU_apply`). The constants are `(√NC_U + 1 + √N, 0, δ_U)`, at most `A_U = NC_U + 1 + √N`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

/-- **The terms of the parametrix family**: `𝒦_ιπ` and `𝒵^U_□`. -/
def termA {I : Type} (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond S → Matrix (Fin N) (Fin N) ℂ)) (Sbs : Set (LBond S)) :
    I ⊕ DCube hD → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ) :=
  Sum.elim (fun ι Φ => (ContinuousLinearMap.id ℂ _).comp ((K ι Φ).comp (projD hG S)))
    (fun q _ => zopU hG hD Sbs q.1)

/-- **The parametrix family** `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` with `(√NC_U + 1 + √N, 0, δ)`. -/
theorem termA_family (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {CU δ : ℝ} (hδ : 0 ≤ δ) {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δ ω b K) (Sbs : Set (LBond S)) :
    IsWalkFamily G (dataKind S) (dataKind S) 𝔔 (1 * Real.sqrt N * CU + (1 + Real.sqrt N)) 0 δ
      (Sum.elim ω (walkZ hD RW)) (Sum.elim (fun ι => 1 * Real.sqrt N * b ι) fun _ => 1 + Real.sqrt N)
      (termA hG hD K Sbs) := by
  have h1 := walkFamily_diag hK (ContinuousLinearMap.id ℂ _) (projD hG S) zero_le_one (Real.sqrt_nonneg N) 0
    (fun g c => by simp) (fun f c => by rw [projD_apply]; exact opNorm_proj_le hG _)
    (fun X f => by
      funext c
      simp only [projD_apply, dataKind]
      split_ifs
      · rfl
      · exact proj_of_mem hG ((GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)))
    (fun u _ g => rfl) (fun u hu f => projD_act hG u hu f)
  have h2 := zopU_family hG hD hRM Sbs 𝔔 (walkZ hD RW) (fun q => walkZ_cubes (hD := hD) (RW := RW) q) hδ
  exact IsWalkFamily.sum h1 h2

/-- **A shift term whose walk is not in `□̃^{32L}` vanishes at the bonds with `c₋ ∈ □̃⁰`.** -/
lemma zopU_off (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) (Sbs : Set (LBond S)) {q q' : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hq' : (toDomainsDirichlet S hM hR hD).InD q')
    (hout : ¬ enl q' 9 ⊆ enl q (32 * S.L)) {c : LBond S} (hc : cm c ∈ enl q 0)
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) : zopU hG hD Sbs q' f c = 0 := by
  have h0 : hWDir S hM hR hD q' (cm c) = 0 := by
    by_contra hne
    exact hout (CoreLean.WalkFamilies.zop_walk_sub hD (RW := RW) hsepR hq hq' hc hne)
  rw [zopU_apply, h0]
  simp

/-- **(b) of `lem:parametrix-walks` for `𝒜`**: the terms outside `I_□ = {X ⊂ □̃^{K_Γ}}` on `S'_□`. -/
theorem termA_long (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {CU δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {b : I → ℝ}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 CU 0 δ ω b K) (Sbs : Set (LBond S))
    (hKS : ∀ ι Φ, (restrBonds Sbs).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds Sbs) = K ι Φ)
    {KΓ : ℕ} (h32 : 32 * S.L ≤ KΓ) (Ssq : Cube S hM hR → Set (LBond S))
    (hSsq : ∀ q c, c ∈ Ssq q → (toDomainsDirichlet S hM hR hD).InD q ∧ cm c ∈ enl q 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hlongK : ∀ q ι, ¬ (ω ι).X ⊆ enl q KΓ → ∀ Φ, Admissible hD RW 𝔔 (ω ι).X Φ →
      ∀ c ∈ Ssq q, ∀ c' ∈ Ssq q, c ∈ Sbs → c' ∈ Sbs → ∀ Z, ‖entry (K ι Φ) c c' Z‖ ≤
        b ι * τ * Real.exp (-(δ / 2 * (ω ι).dist (cm c) (cm c'))) * ‖Z‖)
    (q : Cube S hM hR) (ι : I ⊕ DCube hD) (hι : ι ∉ {ι | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl q KΓ})
    (Φ : Quad S N) (hΦ : Admissible hD RW 𝔔 (Sum.elim ω (walkZ hD RW) ι).X Φ)
    (c c' : LBond S) (Z : Matrix (Fin N) (Fin N) ℂ) :
    ‖entry ((restrBonds (Ssq q)).comp ((termA hG hD K Sbs ι Φ).comp (restrBonds (Ssq q)))) c c' Z‖ ≤
      τ * Sum.elim (fun ι => 1 * Real.sqrt N * b ι) (fun _ => 1 + Real.sqrt N) ι *
        vectorBlockSpacing S (cm c) ^ (0 : ℤ) *
        Real.exp (-(δ / 2 * (Sum.elim ω (walkZ hD RW) ι).dist (cm c) (cm c'))) * ‖Z‖ := by
  have hb : 0 ≤ Sum.elim (fun ι => 1 * Real.sqrt N * b ι) (fun _ => 1 + Real.sqrt N) ι := by
    rcases ι with i | q'
    · exact mul_nonneg (by positivity) (hK.b_nonneg i)
    · show (0 : ℝ) ≤ 1 + Real.sqrt N
      positivity
  have h0 : 0 ≤ τ * Sum.elim (fun ι => 1 * Real.sqrt N * b ι) (fun _ => 1 + Real.sqrt N) ι *
      vectorBlockSpacing S (cm c) ^ (0 : ℤ) *
      Real.exp (-(δ / 2 * (Sum.elim ω (walkZ hD RW) ι).dist (cm c) (cm c'))) * ‖Z‖ := by
    rw [zpow_zero]
    positivity
  rw [entry_restr]
  split_ifs with hc hc'
  · rcases ι with i | q'
    · -- `𝒦_ιπ`: the entries of `𝒦_ι` at `πZ`, which vanish off the bonds of `S`
      have e : entry (termA hG hD K Sbs (Sum.inl i) Φ) c c' Z = entry (K i Φ) c c' (piProj hG Z) := by
        show entry ((ContinuousLinearMap.id ℂ _).comp ((K i Φ).comp (projD hG S))) c c' Z = _
        unfold entry
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, projD_single hG]
      rw [e]
      by_cases hS : c ∈ Sbs ∧ c' ∈ Sbs
      · have h1 := hlongK q i hι Φ hΦ c hc c' hc' hS.1 hS.2 (piProj hG Z)
        have h2 := opNorm_proj_le hG Z
        refine h1.trans ?_
        rw [zpow_zero, mul_one]
        have he : 0 ≤ b i * τ * Real.exp (-(δ / 2 * (ω i).dist (cm c) (cm c'))) :=
          mul_nonneg (mul_nonneg (hK.b_nonneg i) hτ) (Real.exp_pos _).le
        calc b i * τ * Real.exp (-(δ / 2 * (ω i).dist (cm c) (cm c'))) * ‖piProj hG Z‖ ≤
            b i * τ * Real.exp (-(δ / 2 * (ω i).dist (cm c) (cm c'))) * (Real.sqrt N * ‖Z‖) :=
              mul_le_mul_of_nonneg_left h2 he
          _ = _ := by simp only [Sum.elim_inl]; ring
      · have hz : entry (K i Φ) c c' (piProj hG Z) = 0 := by
          rcases not_and_or.mp hS with hcS | hcS
          · rw [← (hKS i Φ).1]
            unfold entry
            rw [ContinuousLinearMap.comp_apply, restr_apply, if_neg hcS]
          · rw [← (hKS i Φ).2]
            unfold entry
            have hs0 : restrBonds Sbs (Pi.single c' (piProj hG Z)) = 0 := by
              funext c''
              rw [restr_apply]
              split_ifs with h
              · have hne : c'' ≠ c' := fun he => hcS (he ▸ h)
                rw [Pi.single_eq_of_ne hne]
                rfl
              · rfl
            rw [ContinuousLinearMap.comp_apply, hs0, map_zero]
            rfl
        rw [hz, norm_zero]
        exact h0
    · -- the shift terms outside `I_□` vanish on `S'_□`
      obtain ⟨hq, hc0⟩ := hSsq q c hc
      have hout : ¬ enl q'.1 9 ⊆ enl q (32 * S.L) := fun h => hι (by
        show (walkZ hD RW q').X ⊆ enl q KΓ
        rw [X_single (walkZ_cubes (hD := hD) (RW := RW) q')]
        exact h.trans (enl_mono q h32))
      have e : entry (termA hG hD K Sbs (Sum.inr q') Φ) c c' Z = 0 := by
        show entry (zopU hG hD Sbs q'.1) c c' Z = 0
        unfold entry
        exact zopU_off hG hD hsepR Sbs hq q'.2 hout hc0 _
      rw [e, norm_zero]
      exact h0
  · rw [norm_zero]
    exact h0
  · rw [norm_zero]
    exact h0

end WalkFamilies
end CoreLean

end
