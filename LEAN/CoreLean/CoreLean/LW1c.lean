module

public import CoreLean.WalkProdIdx
public import CoreLean.WalkFamilySum
public import CoreLean.LW1b

@[expose] public section

/-! # `lem:landau-walks`(ii): the series of `(ℛ_ι)` and its products with a family

BALABAN_CORE.tex, proof of `lem:landau-walks`(ii) (l. 10233). `lem:walk-expansion-product`(ii), at the rate
`2^{-16}δ₀` of `(ℛ_ι)` and under `c₁(½, 2^{-17}δ₀)N''θ_γ ≤ ½` (FINDINGS 9 Dec, 06:57), gives the family of the products
`ℛ_{ι₁}⋯ℛ_{ιₙ}`, `n ≥ 1`, consecutive indices linked, with the constants `(2θ_γ, 0, 2^{-17}δ₀)`; its products with a
family `(F_κ)` with the exponent `1` (the family of `G`, or of `s ↦ Gf_s`), at the rate `2^{-17}δ₀`, have the constants
`(θ_π, 1, 2^{-18}δ₀)`, `θ_π = 2c₁(2^{-17}δ₀)LN''θ_γB`; with the family itself, the constant `B + θ_π`. The indices are
the nonempty chains of `(ℛ_ι)` whose consecutive terms have linked walks `ω_V`, `ω_{W'}`, with a last term linked to
the index of `F` (`RWalk.linked_congr` and the ends of the composed walks). Where `(ℛ_ι)` and `(F_κ)` are expansions of
`ℛ` and `F`, `1 - ℛ` is invertible with an inverse `Inv`, the products are an expansion of `(Inv - 1)F` and the union
one of `F + (Inv - 1)F`.
* `lw_chain_linked`, `lwJP`, `lwChainW`, `lwChainW_linked`, `lwJPW`, `lwJPW_cubes`, `lw_series_prod`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N}

local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "E3" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The chains of `(ℛ_ι)`: consecutive walks `ω_V`, `ω_{W'}` linked, read as chains of the walks `ω_{W'}ω_V`. -/
lemma lw_chain_linked {IW' IV : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW)
    {l : List (ProdIdx ωW' ωV)} (h : l.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)) :
    l.IsChain fun a b => (prodW ωW' ωV a).Linked (prodW ωW' ωV b) :=
  h.imp fun a b hab => (RWalk.linked_congr (RWalk.last_of_append (prodW_cubes ωW' ωV a))
    (RWalk.first_of_append (prodW_cubes ωW' ωV b))).2 hab

/-- **The indices of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`**: the nonempty chains of `(ℛ_ι)` with a last term linked to the
index `κ` of `F`. -/
abbrev lwJP {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW) (ωF : IF → RWalk hD RW) : Type :=
  {w : List (ProdIdx ωW' ωV) × IF // (w.1 ≠ [] ∧ w.1.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)) ∧
    (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωF w.2))}

/-- The chain of the walks of `(ℛ_ι)` of an index of the products. -/
def lwChainW {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW) (ωF : IF → RWalk hD RW)
    (w : lwJP ωW' ωV ωF) : RWalk hD RW :=
  chainRW (prodW ωW' ωV) w.1.1 w.2.1.1 (lw_chain_linked ωW' ωV w.2.1.2)

lemma lwChainW_linked {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW)
    (ωF : IF → RWalk hD RW) (w : lwJP ωW' ωV ωF) : (lwChainW ωW' ωV ωF w).Linked (ωF w.1.2) := by
  have hl : (lwChainW ωW' ωV ωF w).last = (ωV (w.1.1.getLast w.2.1.1).1.2).last :=
    (chainRW_last (prodW ωW' ωV) w.1.1 w.2.1.1 _).trans
      (RWalk.last_of_append (prodW_cubes ωW' ωV (w.1.1.getLast w.2.1.1)))
  refine (RWalk.linked_congr hl rfl).2 ?_
  have h := w.2.2
  rw [List.getLast?_eq_getLast w.2.1.1] at h
  exact h

/-- **The walks of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`**: the chain of the walks of `(ℛ_ι)` composed with the walk of
`F_κ`. -/
def lwJPW {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW) (ωF : IF → RWalk hD RW)
    (w : lwJP ωW' ωV ωF) : RWalk hD RW :=
  RWalk.compose (lwChainW_linked ωW' ωV ωF w)

lemma lwJPW_cubes {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW) (ωF : IF → RWalk hD RW)
    (w : lwJP ωW' ωV ωF) :
    (lwJPW ωW' ωV ωF w).cubes = (w.1.1.map fun t => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes).flatten ++
      (ωF w.1.2).cubes := rfl

/-- **`lem:landau-walks`(ii)** for one family `(F_κ)`. -/
theorem lw_series_prod (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (β : ℝ) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hr17 : (S.toContSeq).r1 (1 / 4) (δ₀ / 2 ^ 17) ≤ RM) (hr17' : (S.toContSeq).r1 (1 / 2) (δ₀ / 2 ^ 17) ≤ RM)
    (hlog : 4 * Real.log S.L ≤ δ₀ / 2 ^ 17 * RM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {θ B : ℝ} {IW' IV : Type}
    {ωW' : IW' → RWalk hD RW} {KW' : IW' → Quad S N → E3 →L[ℂ] F1}
    {ωV : IV → RWalk hD RW} {KV : IV → Quad S N → F1 →L[ℂ] E3}
    {ωR : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)} → RWalk hD RW}
    (hcR : ∀ t, (ωR t).cubes = (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes)
    {bR : {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)} → ℝ}
    (hRf : IsWalkFamily G (fieldKind1 β) (fieldKind1 β) 𝔔 θ 0 (δ₀ / 2 ^ 16) ωR bR
      (fun t Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)))
    (hθ : (S.toContSeq).c1 (1 / 2) (δ₀ / 2 ^ 17) * countN2 S.L RW * θ ≤ 1 / 2)
    {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [FiniteDimensional ℂ E₀]
    {κ₀ : ObjKind (N := N) (S := S) E₀} (hκ₀ : κ₀.IsBlockNorm) {IF : Type}
    {ωF : IF → RWalk hD RW} {bF : IF → ℝ} {KF : IF → Quad S N → E₀ →L[ℂ] F1}
    (hF : IsWalkFamily G κ₀ (fieldKind1 β) 𝔔 B 1 (δ₀ / 2 ^ 17) ωF bF KF) :
    let JR := {t : IW' × IV // (ωW' t.1).Linked (ωV t.2)}
    let ωRc := fun t : JR => (ωW' t.1.1).cubes ++ (ωV t.1.2).cubes
    let Rchain := fun l : List JR => l ≠ [] ∧ l.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)
    let JP := {w : List JR × IF // Rchain w.1 ∧ (w.1.getLast?.elim True fun t => (ωV t.1.2).Linked (ωF w.2))}
    let prodR := fun (l : List JR) (Φ : Quad S N) =>
      l.foldr (fun t T => ((KW' t.1.1 Φ).comp (KV t.1.2 Φ)).comp T) (ContinuousLinearMap.id ℂ F1)
    let θπ := 2 * (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * S.L * countN2 S.L RW * θ * B
    (∃ b₁ : IF ⊕ JP → ℝ, IsWalkFamily G κ₀ (fieldKind1 β) 𝔔 (B + θπ) 1 (δ₀ / 2 ^ 18)
        (Sum.elim ωF (lwJPW ωW' ωV ωF)) b₁
        (Sum.elim (fun w Φ => KF w Φ) (fun w Φ => (prodR w.1.1 Φ).comp (KF w.1.2 Φ)))) ∧
      (∃ b₂ : JP → ℝ, IsWalkFamily G κ₀ (fieldKind1 β) 𝔔 θπ 1 (δ₀ / 2 ^ 18) (lwJPW ωW' ωV ωF) b₂
        (fun w Φ => (prodR w.1.1 Φ).comp (KF w.1.2 Φ))) ∧
      ∀ (Φ : Quad S N) (Rop : F1 →L[ℂ] F1) (Fop : E₀ →L[ℂ] F1), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion (fun (t : JR) Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)) Φ Rop → IsWalkExpansion KF Φ Fop →
        ∃ Inv : F1 →L[ℂ] F1, (ContinuousLinearMap.id ℂ F1 - Rop).comp Inv = ContinuousLinearMap.id ℂ F1 ∧
          Inv.comp (ContinuousLinearMap.id ℂ F1 - Rop) = ContinuousLinearMap.id ℂ F1 ∧
          IsWalkExpansion (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KF w.1.2 Φ)) Φ
            ((Inv - ContinuousLinearMap.id ℂ F1).comp Fop) ∧
          IsWalkExpansion (Sum.elim (fun w Φ => KF w Φ) (fun (w : JP) Φ => (prodR w.1.1 Φ).comp (KF w.1.2 Φ))) Φ
            (Fop + (Inv - ContinuousLinearMap.id ℂ F1).comp Fop) := by
  intro JR ωRc Rchain JP prodR θπ
  have fk1 := fieldKind1_isBlockNorm (N := N) (S := S) β
  obtain ⟨Pi, Pii⟩ := walk_expansion_product (hD := hD) (RW := RW) G h28 hsep
  -- the series of `(ℛ_ι)`
  obtain ⟨ω₃, hc3, hf3, hx3⟩ := Pii (fieldKind1 β) fk1 𝔔 θ (δ₀ / 2 ^ 16) ωR bR
    (fun t Φ => (KW' t.1.1 Φ).comp (KV t.1.2 Φ)) hRf (by positivity)
    (by rw [show δ₀ / 2 ^ 16 / 2 = δ₀ / 2 ^ 17 by ring]; exact hr17')
    (by rw [show δ₀ / 2 ^ 16 / 2 = δ₀ / 2 ^ 17 by ring]; exact hθ)
  -- its products with `(F_κ)`
  obtain ⟨-, ωP, hcP, hfP, hxP⟩ := Pi κ₀ (fieldKind1 β) (fieldKind1 β) hκ₀ fk1 fk1 𝔔 (2 * θ) B 0 1
    (δ₀ / 2 ^ 17) ω₃ _ _ ωF bF KF (hf3.congr_params rfl rfl (by ring)) hF (by positivity) hr17 (by
      rw [show |((1 : ℤ) : ℝ)| = 1 by norm_num, mul_one]; exact hlog)
  -- the linked chains
  have hRL : ∀ t t' : JR, (ωR t).Linked (ωR t') ↔ (ωV t.1.2).Linked (ωW' t'.1.1) := fun t t' =>
    RWalk.linked_congr (RWalk.last_of_append (hcR t)) (RWalk.first_of_append (hcR t'))
  have hchain : ∀ l : List JR, l.IsChain (fun t t' => (ωR t).Linked (ωR t')) ↔
      l.IsChain (fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1)) := fun l =>
    ⟨fun h => h.imp fun t t' => (hRL t t').1, fun h => h.imp fun t t' => (hRL t t').2⟩
  have hlast : ∀ (l : List JR) (hl : l ≠ []) (hl' : l ≠ [] ∧ l.IsChain fun t t' => (ωR t).Linked (ωR t')) (w : IF),
      (ω₃ ⟨l, hl'⟩).Linked (ωF w) ↔ (l.getLast?.elim True fun t => (ωV t.1.2).Linked (ωF w)) := by
    intro l hl hl' w
    rw [List.getLast?_eq_getLast hl]
    show _ ↔ (ωV (l.getLast hl).1.2).Linked (ωF w)
    refine RWalk.linked_congr ?_ rfl
    rw [RWalk.last_of_flatten ωR hl (hc3 ⟨l, hl'⟩)]
    exact RWalk.last_of_append (hcR _)
  let e : JP ≃ {q : {l : List JR // l ≠ [] ∧ l.IsChain fun t t' => (ωR t).Linked (ωR t')} × IF //
      (ω₃ q.1).Linked (ωF q.2)} :=
    { toFun := fun w => ⟨(⟨w.1.1, w.2.1.1, (hchain _).2 w.2.1.2⟩, w.1.2),
        (hlast w.1.1 w.2.1.1 ⟨w.2.1.1, (hchain _).2 w.2.1.2⟩ w.1.2).2 w.2.2⟩
      invFun := fun q => ⟨(q.1.1.1, q.1.2), ⟨q.1.1.2.1, (hchain _).1 q.1.1.2.2⟩,
        (hlast q.1.1.1 q.1.1.2.1 q.1.1.2 q.1.2).1 q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfE := hfP.equiv e
  have hθπ : (S.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 17) * (S.L : ℝ) ^ (1 : ℤ).natAbs * countN2 S.L RW * (2 * θ) * B =
      θπ := by
    simp only [θπ, Int.natAbs_one, pow_one]
    ring
  have hF' := hF.mono_rate hκ₀.nonneg (show δ₀ / 2 ^ 18 ≤ δ₀ / 2 ^ 17 by
    exact div_le_div_of_nonneg_left hδ₀.le (by norm_num) (by norm_num))
  have hcube : ∀ w : JP, (ωP (e w)).cubes = (w.1.1.map ωRc).flatten ++ (ωF w.1.2).cubes := fun w => by
    rw [hcP, hc3]
    congr 2
    exact List.map_congr_left fun t _ => hcR t
  have hfE' := hfE.congr_params hθπ (show (0 : ℤ) + 1 = 1 by norm_num) (show δ₀ / 2 ^ 17 / 2 = δ₀ / 2 ^ 18 by ring)
  have hcube' : ∀ w : JP, (ωP (e w)).cubes = (lwJPW ωW' ωV ωF w).cubes := fun w =>
    (hcube w).trans (lwJPW_cubes ωW' ωV ωF w).symm
  have hfE'' := hfE'.congr_walks' hcube'
  refine ⟨⟨_, hF'.sum hfE''⟩, ⟨_, hfE''⟩, ?_⟩
  · intro Φ Rop Fop hΦ hRx hFx
    obtain ⟨Inv, h1, h2, hxs⟩ := hx3 Φ Rop hΦ hRx
    have hxp := (hxP Φ _ Fop hΦ hxs hFx).equiv e
    exact ⟨Inv, h1, h2, hxp, hFx.sum hxp⟩

end WalkFamilies
end CoreLean

end
