module

public import CoreLean.UnitInverseIV1

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the local operator of the parametrix on `S'_□`

BALABAN_CORE.tex, l. 10768. The local operator of `lem:parametrix-walks` for the family `𝒜 = (𝒦_ιπ) ⊕ (𝒵^U_□)` is
`F''_□ = 1_{S'_□}(x + Σ_{ι ∈ I_□}𝒜_ι)1_{S'_□}`, `I_□ = {X ⊂ □̃^{K_Γ}}`. The indices of `I_□` split into those of the
terms `𝒦_ιπ` and those of the shift terms (`eIsqA`); the shift terms of `I_□` add up on `S'_□` to all the shift terms
(`restr_zsumU_eq`, `zopU_off`, `32L ≤ K_Γ`), so `F''_□ = 1_{S'_□}(x + (Σ_{I_□}𝒦_ι)π + Σ𝒵^U)1_{S'_□}` (`FA_eq_split`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

/-- The indices of `{X ⊂ Y}` in `I ⊕ 𝒟` split into those in `I` and those in `𝒟`. -/
def eIsqA {I : Type} (ω : I → RWalk hD RW) (Y : Set (Site (SequenceAverages.N0 S))) :
    (↥{ι : I | (ω ι).X ⊆ Y}) ⊕ (↥{q' : DCube hD | (walkZ hD RW q').X ⊆ Y}) ≃
      ↥{ι : I ⊕ DCube hD | (Sum.elim ω (walkZ hD RW) ι).X ⊆ Y} where
  toFun := Sum.elim (fun t => ⟨Sum.inl t.1, t.2⟩) (fun t => ⟨Sum.inr t.1, t.2⟩)
  invFun := fun ι => match ι with
    | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, h⟩
    | ⟨Sum.inr j, h⟩ => Sum.inr ⟨j, h⟩
  left_inv := by rintro (⟨i, h⟩ | ⟨j, h⟩) <;> rfl
  right_inv := by rintro ⟨(i | j), h⟩ <;> rfl

/-- **`1_T(Σ_{I_□}𝒵^U)1_T = 1_T(Σ𝒵^U)1_T`** on a set `T` of bonds with the first ends in `□̃⁰`. -/
theorem restr_zsumU_eq (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) (Sbs : Set (LBond S)) {KΓ : ℕ}
    (h32 : 32 * S.L ≤ KΓ) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : Set (LBond S))
    (hT : ∀ c ∈ T, cm c ∈ enl q 0) :
    (restrBonds T).comp ((∑ q' ∈ Finset.univ.filter (fun q' : DCube hD => enl q'.1 9 ⊆ enl q KΓ),
        zopU hG hD Sbs q'.1).comp (restrBonds T)) =
      (restrBonds T).comp ((zsumU hG hD Sbs).comp (restrBonds T)) := by
  ext1 f
  funext c
  simp only [ContinuousLinearMap.comp_apply, restr_apply]
  split_ifs with hc
  · rw [zsumU, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q' _ hq' => ?_)
    have hout : ¬ enl q'.1 9 ⊆ enl q (32 * S.L) := fun h =>
      hq' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (enl_mono q h32)⟩)
    exact zopU_off hG hD (RW := RW) hsepR Sbs hq q'.2 hout (hT c hc) _
  · rfl

/-- **The split of `F''_□`** at a pair where the terms `𝒦_ι`, `ι ∈ I_□`, are summable. -/
theorem FA_eq_split (hsepR : (27 * ((20 + 2 * RW) * S.L) : ℝ) ≤ S.R) {I : Type}
    (K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ω : I → RWalk hD RW) (Sbs : Set (LBond S)) {KΓ : ℕ} (h32 : 32 * S.L ≤ KΓ) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (T : Set (LBond S)) (hT : ∀ c ∈ T, cm c ∈ enl q 0) (x : ℂ)
    (Φ : Quad S N) (hsum : Summable fun t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ} => K t.1 Φ) :
    (restrBonds T).comp ((x • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
        ∑' ι : ↥{ι : I ⊕ DCube hD | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl q KΓ},
          termA hG hD K Sbs ι.1 Φ).comp (restrBonds T)) =
      (restrBonds T).comp ((x • ContinuousLinearMap.id ℂ (LBond S → Matrix (Fin N) (Fin N) ℂ) +
        ((∑' t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ}, K t.1 Φ).comp (projD hG S) + zsumU hG hD Sbs)).comp
          (restrBonds T)) := by
  set IqZ := {q' : DCube hD | (walkZ hD RW q').X ⊆ enl q KΓ} with hIqZ
  have hsum' : Summable fun t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ} =>
      (ContinuousLinearMap.id ℂ _).comp ((K t.1 Φ).comp (projD hG S)) :=
    (hsum.mapL (rcompD hG)).congr fun t => by rw [rcompD_apply, ContinuousLinearMap.id_comp]
  have h2 : HasSum (fun t : IqZ => zopU hG hD Sbs t.1.1) (∑ t : IqZ, zopU hG hD Sbs t.1.1) := hasSum_fintype _
  have hsplit : ∑' ι : ↥{ι : I ⊕ DCube hD | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl q KΓ},
      termA hG hD K Sbs ι.1 Φ = (∑' t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ},
        (ContinuousLinearMap.id ℂ _).comp ((K t.1 Φ).comp (projD hG S))) + ∑ t : IqZ, zopU hG hD Sbs t.1.1 := by
    have h := HasSum.sum (f := (fun ι : ↥{ι : I ⊕ DCube hD | (Sum.elim ω (walkZ hD RW) ι).X ⊆ enl q KΓ} =>
      termA hG hD K Sbs ι.1 Φ) ∘ eIsqA hD ω (enl q KΓ)) hsum'.hasSum h2
    exact ((eIsqA hD ω (enl q KΓ)).hasSum_iff.mp h).tsum_eq
  have hπ : ∑' t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ}, (ContinuousLinearMap.id ℂ _).comp ((K t.1 Φ).comp (projD hG S)) =
      (∑' t : ↥{ι : I | (ω ι).X ⊆ enl q KΓ}, K t.1 Φ).comp (projD hG S) := by
    simp only [ContinuousLinearMap.id_comp]
    have h := (rcompD hG).map_tsum hsum
    simp only [rcompD_apply] at h
    exact h.symm
  have hZ : ∑ t : IqZ, zopU hG hD Sbs t.1.1 = ∑ q' ∈ Finset.univ.filter
      (fun q' : DCube hD => enl q'.1 9 ⊆ enl q KΓ), zopU hG hD Sbs q'.1 := by
    rw [Finset.sum_subtype (Finset.univ.filter (fun q' : DCube hD => enl q'.1 9 ⊆ enl q KΓ))
      (p := fun q' => q' ∈ IqZ) (fun q' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hIqZ, Set.mem_setOf_eq,
          X_single (walkZ_cubes (hD := hD) (RW := RW) q')]) (fun q' => zopU hG hD Sbs q'.1)]
  have hz := restr_zsumU_eq hG hD (RW := RW) hsepR Sbs h32 hq T hT
  rw [hsplit, hπ, hZ]
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  rw [hz]

end WalkFamilies
end CoreLean

end
