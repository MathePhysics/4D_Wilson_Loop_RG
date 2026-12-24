module

public import CoreLean.GridDom2
public import CoreLean.GridX0

@[expose] public section

/-! # `lem:walk-locality` (core l. 11060): the terms of a walk are determined near the walk

`WalkLocalityConcl`: the conclusion of the lemma for a family `(K_ι)` formed in the first setting and the same family
`(K'_ι')` formed in the second: a bijection `ι ↦ ι'` of the indices with `X⁺(ω(ι)) ⊂ X` onto those with
`X⁺(ω(ι')) ⊂ τ(X)` (`xplusF`, the points within the `ℓ^∞`-distance `a_n` of `X(ω)`), with `ω(ι') = τω(ι)`, such that
for each of these indices a quadruple `q` on the bonds of `X(ω(ι))` is admissible for the local domains of the first
family if and only if `τ_*q` is admissible for those of the second (stated for every quadruple of the second setting
which agrees with `τ_*q` on `τ(X(ω(ι)))`), and then `K'_ι'(τ_*q) = τ_*(K_ι(q))` (`eq:walk-locality`).

`walkLocality_of`: the conclusion follows from the term-level transport of the two families on the grid map restricted
to `X₀ = {x | the ℓ^∞-ball of the radius a_n about x lies in X}` (`WGrid.inner`), for corresponding families of local
domains: the indices with `X(ω) ⊂ X₀` are those with `X⁺(ω) ⊂ X` (`xplus_sub_iff`), and `τ(X₀)` is the set `X₀'` of
`τ(X)` (`image_inner`); the transports on `X₀` and on `X` agree on the sets in `X₀` (`transportQuad_restrict`); the
walk of `ι'` is the image of that of `ι` (`walkImage_X`), and admissibility is carried in both directions
(`admissible_push`, `admissible_pull`). On `X₀` the hypothesis of the lemma on the sets of bonds, for the bonds with
both ends in `X`, is the one which the transports use (`lbS_iff`), and the radii of the proofs are those of
`WGrid.ofSetting`. The transports of the families of the lemma on `X₀` are the theorems `famTransport_*` (`Grid*`),
with the hypotheses of the lemmata discharged in `GridClose1`–`GridClose3`, `GridSupp`, `GridMk`.
* `GridMap.transport_restrict`, `GridMap.transportQuad_restrict`, `WGrid.WalkLocalityConcl`,
  `WGrid.walkLocality_of`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity

variable {N : ℕ}

/-- **The transports on a subset agree** with those on the whole set, on the sets inside the subset. -/
lemma GridMap.transport_restrict {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))} (τ : GridMap S S' n X)
    {X₀ : Set (Site (SequenceAverages.N0 S))} (h : X₀ ⊆ X) {Y : Set (Site (SequenceAverages.N0 S))} (hY : Y ⊆ X₀)
    {α : Type*} (d : α) (f : Site (SequenceAverages.N0 S) → α) :
    (τ.restrict h).transport Y d f = τ.transport Y d f := by
  classical
  funext y
  by_cases hy : ∃ x, x ∈ Y ∩ X ∧ τ.map x = y
  · obtain ⟨x, ⟨hxY, hxX⟩, rfl⟩ := hy
    have h0 := (τ.restrict h).transport_map (Y := Y) d f hxY (hY hxY)
    have h1 := τ.transport_map (Y := Y) d f hxY hxX
    exact h0.trans h1.symm
  · have hy0 : ¬ ∃ x, x ∈ Y ∩ X₀ ∧ (τ.restrict h).map x = y :=
      fun ⟨x, ⟨hxY, hx0⟩, hxy⟩ => hy ⟨x, ⟨hxY, h hx0⟩, hxy⟩
    unfold GridMap.transport
    rw [dif_neg hy0, dif_neg hy]

lemma GridMap.transportQuad_restrict {S S' : SeqDom} {n : ℕ} {X : Set (Site (SequenceAverages.N0 S))}
    (τ : GridMap S S' n X) {X₀ : Set (Site (SequenceAverages.N0 S))} (h : X₀ ⊆ X)
    {Y : Set (Site (SequenceAverages.N0 S))} (hY : Y ⊆ X₀) (Φ : Quad S N) :
    (τ.restrict h).transportQuad Y Φ = τ.transportQuad Y Φ := by
  have hσ : (τ.restrict h).σ = τ.σ := rfl
  unfold GridMap.transportQuad
  simp only [τ.transport_restrict h hY, hσ]

namespace WGrid

variable (G : WGrid)

/-- **The conclusion of `lem:walk-locality`** for a family formed in the first setting and the same family formed in
the second, with the transports `T₁`, `T₂` of the objects on `X₀` and the families of local domains `𝔔`, `𝔔'`. -/
def WalkLocalityConcl {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    (T₁ : E₁ → E₁') (T₂ : E₂ → E₂') {RW : ℕ} (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)) {I I' : Type*} (ω : I → RWalk G.hD RW)
    (K : I → Quad G.T N → E₁ →L[ℂ] E₂) (ω' : I' → RWalk G.hD' RW) (K' : I' → Quad G.T' N → E₁' →L[ℂ] E₂') : Prop :=
  ∃ e : {ι : I // xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X} ≃
      {ι' : I' // xplusF (G.S.L ^ G.n) (ω' ι').X ⊆ G.τ.map '' G.X},
    ∀ ι, WalkImage G.τ G.hk (ω ι.1) (ω' (e ι).1) ∧
      ∀ (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.τ.QuadCorr (ω ι.1).X Φ Φ' →
        (WalkFamilies.Admissible G.hD RW 𝔔 (ω ι.1).X Φ ↔ WalkFamilies.Admissible G.hD' RW 𝔔' (ω' (e ι).1).X Φ') ∧
        (WalkFamilies.Admissible G.hD RW 𝔔 (ω ι.1).X Φ → ∀ f, K' (e ι).1 Φ' (T₁ f) = T₂ (K ι.1 Φ f))

/-- The bundled setting with the grid map restricted to `X₀`. -/
abbrev inn : WGrid := G.restrict G.inner G.inner_sub

/-- **`lem:walk-locality` from the transport on `X₀`**, for corresponding families of local domains, the cubes
`□̃^{R_W+9}` less than half of both periods. -/
theorem walkLocality_of {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁'] [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂']
    {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'} {RW : ℕ}
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : DomCorr 𝔔 𝔔') (h𝔔' : DomCorr 𝔔' 𝔔)
    {I I' : Type*} {ω : I → RWalk G.hD RW} {K : I → Quad G.T N → E₁ →L[ℂ] E₂} {ω' : I' → RWalk G.hD' RW}
    {K' : I' → Quad G.T' N → E₁' →L[ℂ] E₂'}
    (hF : FamTransport G.inn.τ G.inn.hk T₁ T₂ 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K') :
    G.WalkLocalityConcl T₁ T₂ 𝔔 𝔔' ω K ω' K' := by
  obtain ⟨e, he⟩ := hF
  let e1 : {ι : I // xplusF (G.S.L ^ G.n) (ω ι).X ⊆ G.X} ≃ {ι : I // (ω ι).X ⊆ G.inn.X} :=
    Equiv.subtypeEquivRight fun ι => xplus_sub_iff _ _ _
  let e2 : {ι' : I' // xplusF (G.S.L ^ G.n) (ω' ι').X ⊆ G.τ.map '' G.X} ≃
      {ι' : I' // (ω' ι').X ⊆ G.inn.τ.map '' G.inn.X} :=
    Equiv.subtypeEquivRight fun ι' => by
      rw [xplus_sub_iff]
      show _ ↔ (ω' ι').X ⊆ G.τ.map '' G.inner
      rw [G.image_inner]
  refine ⟨e1.trans (e.trans e2.symm), fun ι => ?_⟩
  have hY : (ω ι.1).X ⊆ G.inner := (xplus_sub_iff _ _ _).1 ι.2
  obtain ⟨hW, hK⟩ := he (e1 ι)
  refine ⟨hW, fun Φ Φ' hE => ?_⟩
  have hE₀ : G.inn.τ.QuadCorr (ω ι.1).X Φ Φ' := by
    refine ⟨?_, hE.2.imp_right fun h x hx => (h x hx).mono_set G.inner_sub⟩
    show Φ'.EqOn ((G.τ.restrict G.inner_sub).transportQuad (ω ι.1).X Φ) (G.τ.map '' (ω ι.1).X)
    rw [G.τ.transportQuad_restrict G.inner_sub hY]
    exact hE.1
  have himg : (ω' (e (e1 ι)).1).X = G.inn.τ.map '' (ω ι.1).X := G.inn.walkImage_X hW hY hsm
  refine ⟨⟨fun hΦ => ?_, fun hΦ' => ?_⟩, fun hΦ f => hK Φ Φ' hΦ hE₀ f⟩
  · show WalkFamilies.Admissible G.hD' RW 𝔔' (ω' (e (e1 ι)).1).X Φ'
    rw [himg]
    exact G.inn.admissible_push h𝔔 hY hsm (by rw [mul_assoc]; exact hsm') hΦ hE₀
  · have h' : WalkFamilies.Admissible G.hD' RW 𝔔' (ω' (e (e1 ι)).1).X Φ' := hΦ'
    rw [himg] at h'
    exact G.inn.admissible_pull h𝔔' hY hsm h' hE₀

end WGrid

end GridMaps
end CoreLean
