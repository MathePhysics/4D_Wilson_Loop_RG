module

public import CoreLean.WalkLemmaStatements
public import CoreLean.GridFam

@[expose] public section

/-! # The operators with parameters under a grid map

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The operators with parameters whose parameters
vanish outside a union `Y₀ ⊂ Y` are the sums of the terms whose sets `X⁺(ω)` lie in `Y^∼ ⊂ Z`, and Lemma
`lem:walk-locality` carries these terms". For two families related by a grid map `τ` (`FamTransport`: a bijection `e` of
the walks in `X` and of those in `τ(X)`, with the image walks and the transported terms), an operator with parameters
`K(s) = Σ_ι s_ιK_ι` whose parameters vanish on the walks outside `X` (`hsupp`, `hsupp'`) is carried, when the parameter
of an image walk is that of the walk (`hpar`): the sum over the image family is the sum over the walks in `τ(X)`, which
the bijection reindexes, and the transport `T₂` is linear and continuous, so it commutes with the sum
(`opParam_transport`).
* `coefSum_transport`, for any coefficients; `opParam_transport`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}

/-- **A sum of terms with coefficients is carried by a grid map**, the coefficients of corresponding walks equal and those
of the walks outside `X`, respectively `τ(X)`, zero. -/
theorem coefSum_transport (τ : GridMap T T' n X) (hk : T'.k = T.k) {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [CompleteSpace E₂] (T₁ : E₁ → E₁') (T₂ : E₂ →L[ℂ] E₂')
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))}
    {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))} {I I' : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (c : I → ℂ) (c' : I' → ℂ)
    (hsupp : ∀ ι, c ι ≠ 0 → supp (ω ι) ⊆ X) (hsupp' : ∀ ι', c' ι' ≠ 0 → supp' (ω' ι') ⊆ τ.map '' X)
    (hpar : ∀ ι ι', supp (ω ι) ⊆ X → WalkImage τ hk (ω ι) (ω' ι') → c' ι' = c ι) (Φ : Quad T N) (Φ' : Quad T' N)
    (hadm : ∀ ι, c ι ≠ 0 → WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ)
    (hEq : ∀ ι, c ι ≠ 0 → τ.QuadCorr (ω ι).X Φ Φ')
    (f : E₁) (hsum : Summable fun ι => c ι • K ι Φ f) :
    ∑' ι', c' ι' • K' ι' Φ' (T₁ f) = T₂ (∑' ι, c ι • K ι Φ f) := by
  obtain ⟨e, he⟩ := h
  -- the sum over the image family is the sum over the walks in `τ(X)`
  have hL : (∑' ι', c' ι' • K' ι' Φ' (T₁ f)) =
      ∑' ι' : {ι' : I' // supp' (ω' ι') ⊆ τ.map '' X}, c' ι'.1 • K' ι'.1 Φ' (T₁ f) := by
    refine (tsum_subtype_eq_of_support_subset (s := {ι' : I' | supp' (ω' ι') ⊆ τ.map '' X})
      (f := fun ι' => c' ι' • K' ι' Φ' (T₁ f)) fun ι' hι' => ?_).symm
    by_contra hns
    have h0 : c' ι' = 0 := by
      by_contra hne
      exact hns (hsupp' ι' hne)
    exact hι' (by simp only [h0, zero_smul])
  have hR0 : (∑' ι, c ι • K ι Φ f) = ∑' ι : {ι : I // supp (ω ι) ⊆ X}, c ι.1 • K ι.1 Φ f := by
    refine (tsum_subtype_eq_of_support_subset (s := {ι : I | supp (ω ι) ⊆ X})
      (f := fun ι => c ι • K ι Φ f) fun ι hι => ?_).symm
    by_contra hns
    have h0 : c ι = 0 := by
      by_contra hne
      exact hns (hsupp ι hne)
    exact hι (by simp only [h0, zero_smul])
  rw [hL, hR0, ← e.tsum_eq]
  -- term by term
  have hterm : ∀ ι : {ι : I // supp (ω ι) ⊆ X}, c' (e ι).1 • K' (e ι).1 Φ' (T₁ f) = T₂ (c ι.1 • K ι.1 Φ f) := by
    intro ι
    obtain ⟨himg, hK⟩ := he ι
    rw [hpar ι.1 (e ι).1 ι.2 himg, map_smul]
    by_cases h0 : c ι.1 = 0
    · rw [h0, zero_smul, zero_smul]
    · rw [hK Φ Φ' (hadm ι.1 h0) (hEq ι.1 h0) f]
  simp only [hterm]
  exact (T₂.map_tsum (hsum.subtype _)).symm

/-- **An operator with parameters is carried by a grid map** (see the module documentation). -/
theorem opParam_transport (τ : GridMap T T' n X) (hk : T'.k = T.k) {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
    [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] [CompleteSpace E₂] (T₁ : E₁ → E₁') (T₂ : E₂ →L[ℂ] E₂')
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))}
    {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))} {I I' : Type*} {ω : I → RWalk hD RW}
    {K : I → Quad T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk hD' RW} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' ω K ω' K') (m m' n' : ℕ) (Yc : Set (Tor (ellT T.L T.mT)))
    (Yc' : Set (Tor (ellT T'.L T'.mT))) (s : Tor (ellT T.L T.mT) → ℂ) (s' : Tor (ellT T'.L T'.mT) → ℂ)
    (hsupp : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → supp (ω ι) ⊆ X)
    (hsupp' : ∀ ι', walkParam m' n' Yc' s' (ω' ι') ≠ 0 → supp' (ω' ι') ⊆ τ.map '' X)
    (hpar : ∀ (w : RWalk hD RW) (w' : RWalk hD' RW), supp w ⊆ X → WalkImage τ hk w w' →
      walkParam m' n' Yc' s' w' = walkParam m n' Yc s w)
    (Φ : Quad T N) (Φ' : Quad T' N)
    (hadm : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → WalkFamilies.Admissible hD RW 𝔔 (ω ι).X Φ)
    (hEq : ∀ ι, walkParam m n' Yc s (ω ι) ≠ 0 → τ.QuadCorr (ω ι).X Φ Φ')
    (f : E₁) (hsum : Summable fun ι => walkParam m n' Yc s (ω ι) • K ι Φ f) :
    opParam m' n' Yc' ω' K' s' Φ' (T₁ f) = T₂ (opParam m n' Yc ω K s Φ f) := by
  exact coefSum_transport τ hk T₁ T₂ h _ _ hsupp hsupp' (fun ι ι' => hpar (ω ι) (ω' ι')) Φ Φ' hadm hEq f hsum

end GridMaps
end CoreLean
