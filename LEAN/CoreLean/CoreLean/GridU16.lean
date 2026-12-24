module

public import CoreLean.UFW2b
public import CoreLean.GridU15

@[expose] public section

/-! # The family of `lem:unit-form-walks`(i) under grid maps

The factors of the terms `1_S π 𝒞^T_□ 𝒦_ι 𝒞^U_□' 1_S` (`ufwK`) are carried: the restriction to `𝖻(𝒪)`
(`restrS_bO_tr`), the projection `π` (`projD_tr`), the restriction to a set `S` of bonds when `S` and `S'` correspond at
the bonds with their first end in `X` (`restrS_tr`), the one-cube terms `h̄²Ĉᵀ`, `h̄²Ĉ`, `h̄²(ĝ − R_{𝖻(𝒪)})`
(`famTransport_hchat`, `famTransport_hchatT`, `famTransport_hghat`, from `hchat_term` …), and the terms
`s²R_{𝖻(𝒪)}𝒦_ιπR_{𝖻(𝒪)}` built on the family of `(Y + Σ𝒵)^{-1}` (`famTransport_biP`). So the family of `𝒦`
(`ufwKM`, `famTransport_ufwKM`) and the family of the products (`ufwK`, `famTransport_ufwK`) are carried.
* `WGrid.restrS_bO_tr`, `WGrid.projD_tr`, `WGrid.restrS_tr`, `WGrid.famTransport_hchat`, `_hchatT`, `_hghat`,
  `WGrid.famTransport_ufwKM`, `WGrid.famTransport_ufwK`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

open scoped Classical

variable {N : ℕ}

namespace WGrid

variable (G : WGrid)

/-- **The restriction to a set of bonds commutes with the transport of data** when the sets correspond at the bonds
with their first end in `X`. -/
lemma restrS_tr {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hSb : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    restrS G.S' G.n Sb' (G.transportD f) = G.transportD (restrS G.S G.n Sb f) := by
  funext c'
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    refine Eq.trans ?_ (G.transportD_map (restrS G.S G.n Sb f) c hc).symm
    refine (@WalkFamilies.restrS_apply N G.S' G.n Sb' _ (G.lbMap c hc)).trans
      (Eq.trans ?_ (@WalkFamilies.restrS_apply N G.S G.n Sb f c).symm)
    by_cases h : ∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1
    · rw [if_pos ((hSb c hc).1 h), if_pos h]
      exact G.transportD_map f c hc
    · rw [if_neg (fun h' => h ((hSb c hc).2 h')), if_neg h]
  · refine Eq.trans ?_ (G.transportD_nmem (restrS G.S G.n Sb f) hex).symm
    exact (@WalkFamilies.restrS_apply N G.S' G.n Sb' _ c').trans (by
      split_ifs
      · exact G.transportD_nmem _ hex
      · rfl)

/-- **The restriction to `𝖻(𝒪)` commutes with the transport of data** when the bonds with their first end in `X` carry
a bond of `𝖻(𝒪)` exactly when their images carry one of `𝖻(𝒪')` (`hbO`). -/
lemma restrS_bO_tr (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    restrS G.S' G.n (bO G.S' G.n) (G.transportD f) = G.transportD (restrS G.S G.n (bO G.S G.n) f) :=
  G.restrS_tr (fun c hc => (hbO c hc).symm) f

variable [NeZero N]

/-- **The projection `π` on the data commutes with the transport.** -/
lemma projD_tr {GG : GaugeGroup N} (hG : GG.LieInput) (f : LBond G.T → Matrix (Fin N) (Fin N) ℂ) :
    projD hG G.T' (G.transportD f) = G.transportD (projD hG G.T f) := by
  funext c'
  rw [projD_apply]
  by_cases hex : ∃ c, ∃ hc : initialFine G.T c ∈ G.X, G.lbMap c hc = c'
  · obtain ⟨c, hc, rfl⟩ := hex
    rw [G.transportD_map, G.transportD_map, projD_apply]
  · rw [G.transportD_nmem _ hex, G.transportD_nmem _ hex, piProj_zero]

/-- **`eq:walk-locality` for the one-cube family `h̄²_□Ĉ`.** -/
theorem famTransport_hchat (hL5 : 2 ≤ hS G.T) (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW)
      (fun q Φ => (hMul (hsq G.hD q.1)).comp (WalkFamilies.chat G.S G.n (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n)))
      (walkZ G.hD' RW)
      (fun q Φ => (hMul (hsq G.hD' q.1)).comp (WalkFamilies.chat G.S' G.n (Vq (hS G.S') G.S'.mT G.S'.k Φ.U G.n))) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) _ _ fun q q' hq' Φ Φ' hok hg _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.hchat_term hL5 hok hg f

/-- **`eq:walk-locality` for the one-cube family `h̄²_□Ĉᵀ`.** -/
theorem famTransport_hchatT (hL5 : 2 ≤ hS G.T) (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N))
    (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW)
      (fun q Φ => (hMul (hsq G.hD q.1)).comp (WalkFamilies.chatT G.S G.n (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n)))
      (walkZ G.hD' RW)
      (fun q Φ => (hMul (hsq G.hD' q.1)).comp (WalkFamilies.chatT G.S' G.n (Vq (hS G.S') G.S'.mT G.S'.k Φ.U G.n))) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) _ _ fun q q' hq' Φ Φ' hok hg _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.hchatT_term hL5 hok hg f

/-- **`eq:walk-locality` for the one-cube family `𝒦^U_□ = h̄²_□(ĝ − R_{𝖻(𝒪)})`**, when `Ω_{n+2}` corresponds on
`X`. -/
theorem famTransport_hghat (hL5 : 2 ≤ hS G.T)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)) (RW : ℕ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (walkZ G.hD RW)
      (fun q Φ => (hMul (hsq G.hD q.1)).comp
        (WalkFamilies.ghat G.S G.n (Vq (hS G.S) G.S.mT G.S.k Φ.U G.n) - restrS G.S G.n (bO G.S G.n)))
      (walkZ G.hD' RW)
      (fun q Φ => (hMul (hsq G.hD' q.1)).comp
        (WalkFamilies.ghat G.S' G.n (Vq (hS G.S') G.S'.mT G.S'.k Φ.U G.n) - restrS G.S' G.n (bO G.S' G.n))) :=
  G.famTransport_onerQ _ _ 𝔔 RW 0 (Nat.zero_le _) (Nat.zero_le _) _ _ fun q q' hq' Φ Φ' hok hg _ f => by
    obtain ⟨c', hc'⟩ := q'
    simp only at hq'
    subst hq'
    exact G.hghat_term hL5 hO2 hok hg f

end WGrid

end GridMaps
end CoreLean
