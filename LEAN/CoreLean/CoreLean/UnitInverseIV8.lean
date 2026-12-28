module

public import CoreLean.UnitInverseIV7

@[expose] public section

/-! # `lem:unit-inverse-walks`(iv): the family on `S`

BALABAN_CORE.tex, l. 10768. The family of `unit_inverse_par_walks` expands the inverse of `x + 𝒜op` on all the bonds;
`1_S(⋯)1_S` is a family with the same walks, numbers, and constants (`walkFamily_diag`, `‖1_S‖ ≤ 1`), continuous in
`x`, and at every pair where `(𝒦_ι)` expands `Γ_S` (so that `𝒜` expands `Γ_Sπ + Σ𝒵^U`, `expansion_termA`) it expands
`1_S(x + 𝒜op)^{-1}1_S`, the inverse of `x1_S + Γ_S` on the `𝔤^c`-valued functions on `S` (`restrict_inverse`)
(`restrict_family`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal WalkBridge PartitionUnity BlockFormDirichlet SFBounds
open scoped Classical

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {RW : ℕ}

/-- **The sum of an expansion inherits `1_S(⋅) = (⋅) = (⋅)1_S` and `π(⋅) = (⋅)` from its terms.** -/
lemma expansion_props {I : Type} {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)} (Sbs : Set (LBond S))
    (hKS : ∀ ι Φ, (restrBonds Sbs).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds Sbs) = K ι Φ)
    (hπK : ∀ ι Φ, (projD hG S).comp (K ι Φ) = K ι Φ) {Φ : Quad S N}
    {Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hexp : IsWalkExpansion K Φ Γs) :
    (restrBonds Sbs).comp Γs = Γs ∧ Γs.comp (restrBonds Sbs) = Γs ∧ (projD hG S).comp Γs = Γs := by
  refine ⟨?_, ?_, ?_⟩
  · ext1 f
    have h := (hexp f).mapL (restrBonds Sbs)
    simp only [← ContinuousLinearMap.comp_apply, (hKS _ Φ).1] at h
    exact h.unique (hexp f)
  · ext1 f
    have h := hexp (restrBonds Sbs f)
    simp only [← ContinuousLinearMap.comp_apply, (hKS _ Φ).2] at h
    exact h.unique (hexp f)
  · ext1 f
    have h := (hexp f).mapL (projD hG S)
    simp only [← ContinuousLinearMap.comp_apply, hπK _ Φ] at h
    exact h.unique (hexp f)

/-- **`𝒜` expands `Γ_Sπ + Σ𝒵^U`** where `(𝒦_ι)` expands `Γ_S`. -/
lemma expansion_termA {I : Type} {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond S → Matrix (Fin N) (Fin N) ℂ)} (Sbs : Set (LBond S)) {Φ : Quad S N}
    {Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hexp : IsWalkExpansion K Φ Γs) :
    IsWalkExpansion (termA hG hD K Sbs) Φ (Γs.comp (projD hG S) + zsumU hG hD Sbs) :=
  IsWalkExpansion.sum (K₁ := fun ι Φ => (ContinuousLinearMap.id ℂ _).comp ((K ι Φ).comp (projD hG S)))
    (fun f => hexp (projD hG S f)) (zopU_expansion hG hD Sbs Φ)

lemma restr_rest (Sbs : Set (LBond S)) (X : Set (Site (SequenceAverages.N0 S)))
    (f : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    restrBonds Sbs ((dataKind S).rest X f) = (dataKind S).rest X (restrBonds Sbs f) := by
  funext c
  simp only [dataKind, restr_apply]
  split_ifs <;> rfl

/-- **The family on `S`** (`lem:unit-inverse-walks`(iv)): from a family on all the bonds which expands the inverse
of `x + 𝒜op`, the family `1_S(⋯)1_S` with the same walks, numbers, and constants, continuous in `x`, which expands
the inverse of `x1_S + Γ_S` on the `𝔤^c`-valued functions on `S`. -/
theorem restrict_family {𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B θ' : ℝ} {X : Set ℝ} (hX : ∀ x ∈ X, 0 ≤ x)
    (Sbs : Set (LBond S)) (hSR : Sbs ⊆ retainedLayerBonds S ΩD) {I : Type}
    {K : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hKS : ∀ ι Φ, (restrBonds Sbs).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrBonds Sbs) = K ι Φ)
    (hπK : ∀ ι Φ, (projD hG S).comp (K ι Φ) = K ι Φ)
    {J : Type} {ω' : J → RWalk hD RW} {b' : J → ℝ}
    {K' : ℝ → J → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hfam : ∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔' B 0 θ' ω' b' (K' x))
    (hcont : ∀ j Φ, ContinuousOn (fun x => K' x j Φ) X)
    (hinv : ∀ x ∈ X, ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ →
      ∀ Aop : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
        IsWalkExpansion (termA hG hD K Sbs) Φ Aop →
        ∃ Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
          ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ + Aop).comp
            (restrBonds (retainedLayerBonds S ΩD)))).comp Inv = restrBonds (retainedLayerBonds S ΩD) ∧
          Inv.comp ((restrBonds (retainedLayerBonds S ΩD)).comp ((((x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ + Aop).comp
            (restrBonds (retainedLayerBonds S ΩD)))) = restrBonds (retainedLayerBonds S ΩD) ∧
          Inv = (restrBonds (retainedLayerBonds S ΩD)).comp (Inv.comp (restrBonds (retainedLayerBonds S ΩD))) ∧
          IsWalkExpansion (K' x) Φ Inv) :
    (∀ x ∈ X, IsWalkFamily G (dataKind S) (dataKind S) 𝔔' B 0 θ' ω' b'
      (fun j Φ => (restrBonds Sbs).comp ((K' x j Φ).comp (restrBonds Sbs)))) ∧
    (∀ j Φ, ContinuousOn (fun x => (restrBonds Sbs).comp ((K' x j Φ).comp (restrBonds Sbs))) X) ∧
    ∀ Φ, Admissible hD RW 𝔔' Set.univ Φ →
      ∀ Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
      IsWalkExpansion K Φ Γs → ∀ x ∈ X,
      ∃ Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
        Inv = (restrBonds Sbs).comp (Inv.comp (restrBonds Sbs)) ∧
        (∀ μ : LBond S → Matrix (Fin N) (Fin N) ℂ, (∀ c, μ c ∈ G.lieC) → (∀ c, Inv μ c ∈ G.lieC) ∧
          ((x : ℂ) • restrBonds Sbs + Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            (LBond S → Matrix (Fin N) (Fin N) ℂ)) (Inv μ) = restrBonds Sbs μ ∧
          Inv (((x : ℂ) • restrBonds Sbs + Γs : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            (LBond S → Matrix (Fin N) (Fin N) ℂ)) μ) = restrBonds Sbs μ) ∧
        IsWalkExpansion (fun j Φ => (restrBonds Sbs).comp ((K' x j Φ).comp (restrBonds Sbs))) Φ Inv := by
  refine ⟨fun x hx => ?_, fun j Φ => contOn_sandwich _ _ (hcont j Φ), fun Φ hΦ Γs hexp x hx => ?_⟩
  · have h := walkFamily_diag (hfam x hx) (restrBonds Sbs) (restrBonds Sbs) zero_le_one zero_le_one 0
      (fun g c => by
        rw [zpow_zero, mul_one, one_mul, restr_apply]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _)
      (fun f c => by
        rw [one_mul, restr_apply]
        split_ifs
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _)
      (fun X f => restr_rest Sbs X f) (fun u _ g => restr_act Sbs u g) (fun u _ f => restr_act Sbs u f)
    have e : (fun j => 1 * 1 * b' j) = b' := funext fun j => by ring
    rw [e] at h
    exact h.congr_params (by ring) (by simp) rfl
  · obtain ⟨hΓl, hΓr, hπ⟩ := expansion_props hG Sbs hKS hπK hexp
    obtain ⟨Inv, i1, i2, i3, i4⟩ := hinv x hx Φ hΦ _ (expansion_termA hG hD Sbs hexp)
    obtain ⟨j1, j2⟩ := restrict_inverse_retained hG hD Sbs hSR Γs hΓl hΓr hπ (hX x hx) Inv i1 i2 i3
    exact ⟨_, j1, j2, walkExpansion_diag i4 (restrBonds Sbs) (restrBonds Sbs)⟩

end WalkFamilies
end CoreLean

end
