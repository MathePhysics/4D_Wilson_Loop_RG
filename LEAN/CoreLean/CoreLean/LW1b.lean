module

public import CoreLean.BlockWalksI
public import CoreLean.DW2a

@[expose] public section

/-! # `lem:landau-walks`: the walks of concatenated and chained walks; (i)

BALABAN_CORE.tex, proof of `lem:landau-walks`(i) (l. 10231). The ends of a walk whose cubes are those of two walks one
after the other, or those of a nonempty list of walks one after the other, are the first end of the first and the last
end of the last (`RWalk.first_of_append`, `RWalk.last_of_append`, `RWalk.last_of_flatten`); so two such walks are
linked iff the last of the first and the first of the second are (`RWalk.linked_congr`). The family `(ℛ_ι)` of the
products, for the linked indices, of the terms of the family of `s ↦ Gf_s` (constants `(C_G, 1, 2^{-10}δ₀)`) and of
those of the family of `A ↦ 𝔰_A` (constants `(C_vxγ, -1, 2^{-15}δ₀)`), from fields to fields, has the constants
`(θ_γ, 0, 2^{-16}δ₀)`, `θ_γ = c₁(2^{-15}δ₀)LN''C_GC_vxγ` (`lem:walk-expansion-product`(i) at the rate `2^{-15}δ₀`).
* `RWalk.first_of_append`, `RWalk.last_of_append`, `RWalk.last_of_flatten`, `RWalk.linked_congr`, `lw_R`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

lemma RWalk.first_of_append {ω a b : RWalk hD RW} (h : ω.cubes = a.cubes ++ b.cubes) : ω.first = a.first := by
  unfold RWalk.first
  simp only [h]
  exact List.head_append_of_ne_nil a.ne

lemma RWalk.last_of_append {ω a b : RWalk hD RW} (h : ω.cubes = a.cubes ++ b.cubes) : ω.last = b.last := by
  unfold RWalk.last
  simp only [h]
  exact List.getLast_append_of_ne_nil _ b.ne

lemma RWalk.last_of_flatten {X : Type*} (f : X → RWalk hD RW) {ω : RWalk hD RW} {l : List X} (hl : l ≠ [])
    (h : ω.cubes = (l.map fun x => (f x).cubes).flatten) : ω.last = (f (l.getLast hl)).last := by
  obtain ⟨l', x, rfl⟩ : ∃ l' x, l = l' ++ [x] := ⟨l.dropLast, l.getLast hl, (List.dropLast_append_getLast hl).symm⟩
  unfold RWalk.last
  simp only [h, List.map_append, List.map_cons, List.map_nil, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.getLast_append_singleton]
  exact List.getLast_append_of_ne_nil _ (f x).ne

lemma RWalk.linked_congr {ω ω' a b : RWalk hD RW} (h1 : ω.last = a.last) (h2 : ω'.first = b.first) :
    ω.Linked ω' ↔ a.Linked b := by
  unfold RWalk.Linked
  rw [h1, h2]

variable [NeZero N] {G : GaugeGroup N}

/-- A family is a family with any walks of the same cubes (for any Dirichlet domain). -/
theorem IsWalkFamily.congr_walks' {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁} {κ₂ : ObjKind (N := N) (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω ω' : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hω : ∀ ι, (ω ι).cubes = (ω' ι).cubes) :
    IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω' b K := by
  have : ω = ω' := funext fun ι => RWalk.ext_cubes (hω ι)
  subst this
  exact h

local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`lem:landau-walks`(i)**: the family `(ℛ_ι)`. -/
theorem lw_R (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hr : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 15) ≤ RM) (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 15 * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {CG Cvx γ : ℝ} {IW' IV : Type}
    {ωW' : IW' → RWalk hD RW} {bW' : IW' → ℝ} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {bV : IV → ℝ} {KV : IV → Quad S N → F1 →L[ℂ] E3}
    (hW' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 CG 1 (δ₀ / 2 ^ 10) ωW' bW' KW')
    (hV : IsWalkFamily G (fieldKind1 β) (divKind β) 𝔔 (Cvx * γ) (-1) (δ₀ / 2 ^ 15) ωV bV KV) :
    ∃ ωR : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)} → RWalk hD RW,
      (∀ t, (ωR t).cubes = (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes) ∧
      (∃ bR, IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔
        ((S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 15) * S.L * countN2 S.L RW * CG * Cvx * γ) 0 (δ₀ / 2 ^ 16) ωR bR
        (fun t Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ))) ∧
      ∀ (Φ : Quad S N) (Kop : E3 →L[ℂ] F1) (Kop' : F1 →L[ℂ] E3), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KW' Φ Kop → IsWalkExpansion KV Φ Kop' →
        IsWalkExpansion (fun (t : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}) Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ))
          Φ (Kop.comp Kop') := by
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dk := divKind_isBlockNorm (N := N) (S := S) β
  obtain ⟨Pi, -⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  have hW'' := hW'.mono_rate dk.nonneg (show δ₀ / 2 ^ 15 ≤ δ₀ / 2 ^ 10 by
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))
  obtain ⟨-, ωR, hc, hfam, hexp⟩ := Pi (fieldKind1 β) (divKind β) (fieldKind1 β) fk1 dk fk1 𝔔 CG (Cvx * γ) 1 (-1)
    (δ₀ / 2 ^ 15) ωW' bW' KW' ωV bV KV hW'' hV (by positivity) hr (by
      have : |((-1 : ℤ) : ℝ)| = 1 := by norm_num
      rw [this, mul_one]
      exact hlog)
  refine ⟨ωR, hc, ⟨_, hfam.congr_params ?_ (by norm_num) (by ring)⟩, hexp⟩
  simp only [Int.natAbs_neg, Int.natAbs_one, pow_one]
  ring

end WalkFamilies
end CoreLean

end
