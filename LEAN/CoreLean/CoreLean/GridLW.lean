module

public import CoreLean.LW2a
public import CoreLean.GridVWFam2
public import CoreLean.GridDW

@[expose] public section

/-! # The families of `lem:landau-walks` under grid maps

`eq:walk-locality` for the families of `lem:landau-walks` on a wide Dirichlet domain `Ω_D` on the domains `𝔔^γ_v`:
(i) `(ℛ_ι) = (W'_ι₁𝒱_ι₂)` (`lwTRW`, `lwTRK`), the products of the families of `lem:divergence-walks` and of
`lem:vertex-walks`(ii);
(ii) the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ` (`lwJPW`, `lwKP`) and their unions with `(F_κ)` (`lwKU`), for the families `F`
of `G` and of `lem:divergence-walks`. The index of a product is a chain of `(ℛ_ι)` with a last term linked to `κ`;
reindexed as a linked pair of a chain of the walks `ω_{W'}ω_V` and `κ` (`lwEquiv`), the family is the product of the
chains of `(ℛ_ι)` (`FamTransport.chains`) with `F`.
* `lw_chain_linked_rev`, `lwEquiv`, `WGrid.famTransport_lwR`, `WGrid.famTransport_lwP`, `WGrid.famTransport_lwU`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge LatticePaths

variable {N : ℕ}

section Reindex

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

/-- The chains of the walks `ω_{W'}ω_V` are the chains of `(ℛ_ι)`. -/
lemma lw_chain_linked_rev {IW' IV : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW)
    {l : List (ProdIdx ωW' ωV)} (h : l.IsChain fun a b => (prodW ωW' ωV a).Linked (prodW ωW' ωV b)) :
    l.IsChain fun t t' => (ωV t.1.2).Linked (ωW' t'.1.1) :=
  h.imp fun a b hab => (RWalk.linked_congr (RWalk.last_of_append (prodW_cubes ωW' ωV a))
    (RWalk.first_of_append (prodW_cubes ωW' ωV b))).1 hab

/-- The last walk of a chain of `ω_{W'}ω_V` is the last walk `ω_V` of its last pair. -/
lemma lw_chain_last {IW' IV : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW)
    (j : gwChainIdx (prodW ωW' ωV)) : (gwChainW (prodW ωW' ωV) j).last = (ωV (j.1.getLast j.2.1).1.2).last :=
  (chainRW_last (prodW ωW' ωV) j.1 j.2.1 j.2.2).trans
    (RWalk.last_of_append (prodW_cubes ωW' ωV (j.1.getLast j.2.1)))

/-- **The indices of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ` as linked pairs** of a chain of `ω_{W'}ω_V` and an index of
`F`. -/
def lwEquiv {IW' IV IF : Type} (ωW' : IW' → RWalk hD RW) (ωV : IV → RWalk hD RW) (ωF : IF → RWalk hD RW) :
    lwJP ωW' ωV ωF ≃ ProdIdx (gwChainW (prodW ωW' ωV)) ωF where
  toFun w := ⟨(⟨w.1.1, w.2.1.1, lw_chain_linked ωW' ωV w.2.1.2⟩, w.1.2), lwChainW_linked ωW' ωV ωF w⟩
  invFun q := ⟨(q.1.1.1, q.1.2), ⟨q.1.1.2.1, lw_chain_linked_rev ωW' ωV q.1.1.2.2⟩, by
    have h := q.2
    rw [RWalk.linked_congr (lw_chain_last ωW' ωV q.1.1) rfl] at h
    show (q.1.1.1.getLast? ).elim True fun t => (ωV t.1.2).Linked (ωF q.1.2)
    rw [List.getLast?_eq_getLast q.1.1.2.1]
    exact h⟩
  left_inv w := rfl
  right_inv q := rfl

end Reindex

namespace WGrid

variable (G : WGrid) [NeZero N] {GG : GaugeGroup N} (hG : GG.LieInput)
  {RW : ℕ} (hRW : 2 ≤ RW) {c γ β : ℝ}

local notation "QQ" => QvT (S := G.T) (hM := G.hM) (hR := G.hR) (N := N) GG c γ β

/-- **`eq:walk-locality` for `(ℛ_ι) = (W'_ι₁𝒱_ι₂)`** (`lem:landau-walks`(i)). -/
theorem famTransport_lwR (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j) :
    FamTransport G.τ G.hk (G.τ.transportF1 (N := N) G.X) (G.τ.transportF1 (N := N) G.X) QQ
      (fun ω => ω.X) (fun ω => ω.X) (lwTRW G.hD RW hRW) (lwTRK hG G.hme G.heM G.hD RW hRW) (lwTRW G.hD' RW hRW)
      (lwTRK hG G.hme G.heM' G.hD' RW hRW) := by
  have h := G.famTransport_prodW (G.famTransport_dw hG hρd QQ hRW) (G.famTransport_vwII_QvT hG hRW hρd hγ)
  exact h

/-- **`eq:walk-locality` for the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`** (`lem:landau-walks`(ii)) of the chains of `(ℛ_ι)`
with a family `F`. -/
theorem famTransport_lwP (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    {E₀ E₀' : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₀'] [NormedSpace ℂ E₀']
    {T₀ : E₀ → E₀'} {IF IF' : Type} {ωF : IF → RWalk G.hD RW} {ωF' : IF' → RWalk G.hD' RW}
    {KF : IF → Quad G.T N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {KF' : IF' → Quad G.T' N → E₀' →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    (hF : FamTransport G.τ G.hk T₀ (G.τ.transportF1 (N := N) G.X) QQ (fun ω => ω.X) (fun ω => ω.X) ωF KF ωF' KF') :
    FamTransport G.τ G.hk T₀ (G.τ.transportF1 (N := N) G.X) QQ (fun ω => ω.X) (fun ω => ω.X)
      (lwJPW (dwTW G.hD RW hRW) (vwTIIW G.hD RW hRW) ωF)
      (lwKP (ωW' := dwTW G.hD RW hRW) (ωV := vwTIIW G.hD RW hRW) (ωF := ωF) (dwTK G.hme G.heM G.hD GG hG RW hRW)
        (vwTIIK hG G.hme G.heM G.hD RW hRW) KF)
      (lwJPW (dwTW G.hD' RW hRW) (vwTIIW G.hD' RW hRW) ωF')
      (lwKP (ωW' := dwTW G.hD' RW hRW) (ωV := vwTIIW G.hD' RW hRW) (ωF := ωF') (dwTK G.hme G.heM' G.hD' GG hG RW hRW)
        (vwTIIK hG G.hme G.heM' G.hD' RW hRW) KF') := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hS := FamTransport.chains (G.famTransport_lwR hG hRW (c := c) (β := β) hγ hρd) (gwChainW _) (fun _ => rfl) (gwChainW _)
    (fun _ => rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  have h := (G.famTransport_prodW hS hF).equiv (lwEquiv _ _ _) (lwEquiv _ _ _)
  exact h

/-- **`eq:walk-locality` for the union of `(F_κ)` and of the products `ℛ_{ι₁}⋯ℛ_{ιₙ}F_κ`** (`lem:landau-walks`(ii)). -/
theorem famTransport_lwU (hγ : 0 < γ) (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    {E₀ E₀' : Type} [NormedAddCommGroup E₀] [NormedSpace ℂ E₀] [NormedAddCommGroup E₀'] [NormedSpace ℂ E₀']
    {T₀ : E₀ → E₀'} {IF IF' : Type} {ωF : IF → RWalk G.hD RW} {ωF' : IF' → RWalk G.hD' RW}
    {KF : IF → Quad G.T N → E₀ →L[ℂ] Form1 N (SequenceAverages.N0 G.T)}
    {KF' : IF' → Quad G.T' N → E₀' →L[ℂ] Form1 N (SequenceAverages.N0 G.T')}
    (hF : FamTransport G.τ G.hk T₀ (G.τ.transportF1 (N := N) G.X) QQ (fun ω => ω.X) (fun ω => ω.X) ωF KF ωF' KF') :
    FamTransport G.τ G.hk T₀ (G.τ.transportF1 (N := N) G.X) QQ (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim ωF (lwJPW (dwTW G.hD RW hRW) (vwTIIW G.hD RW hRW) ωF))
      (lwKU (ωW' := dwTW G.hD RW hRW) (ωV := vwTIIW G.hD RW hRW) (ωF := ωF) (dwTK G.hme G.heM G.hD GG hG RW hRW)
        (vwTIIK hG G.hme G.heM G.hD RW hRW) KF)
      (Sum.elim ωF' (lwJPW (dwTW G.hD' RW hRW) (vwTIIW G.hD' RW hRW) ωF'))
      (lwKU (ωW' := dwTW G.hD' RW hRW) (ωV := vwTIIW G.hD' RW hRW) (ωF := ωF') (dwTK G.hme G.heM' G.hD' GG hG RW hRW)
        (vwTIIK hG G.hme G.heM' G.hD' RW hRW) KF') :=
  hF.sumElim (G.famTransport_lwP hG hRW hγ hρd hF)

end WGrid

end GridMaps
end CoreLean
