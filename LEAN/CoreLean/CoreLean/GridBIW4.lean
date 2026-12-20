import CoreLean.GridBIW3

/-! # The family of `(Y + 𝒵)^{-1}` of `lem:block-inverse-walks` under grid maps

The family of `(Y + 𝒵)^{-1}` (`biPW`, `biPK`) is indexed by a cube `□` of `𝒟` and a chain of linked error terms, the
first linked to the walk `(□, R_X)`; its term is `h̄_□Γ_□h̄_□` followed by the product of the error terms of the chain.
The head family `h̄_□Γ_□h̄_□` on the walks `(□, R_X)` is a family of one cube (`famTransport_biHead`, from
`famTransport_onerBig`); its products with the chains of the error terms (`FamTransport.chains` of
`famTransport_biErr`) and the head family itself make up the family, reindexed by `parSplit`
(`famTransport_biP`).
* `WGrid.famTransport_biHead`, `WGrid.famTransport_biP`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid)

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW RX : ℕ} (hRXW : RX ≤ RW) (m : ℝ) {I I' : Type}
  {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
  {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the head terms `h̄_□Γ_□h̄_□`** on the walks `(□, R_X)`. -/
theorem famTransport_biHead (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG m KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG m KY'))
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (biW1 G.hD RW RX hRXW)
      (fun q Φ => (biHop G.hD q.1).comp ((biGam hG G.hD RW m KY ωY q.1 Φ).comp (biHop G.hD q.1)))
      (biW1 G.hD' RW RX hRXW)
      (fun q Φ => (biHop G.hD' q.1).comp ((biGam hG G.hD' RW m KY' ωY' q.1 Φ).comp (biHop G.hD' q.1))) := by
  have hsmR : 2 * (RX + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T :=
    (Nat.mul_le_mul_right _ (by omega)).trans hsm
  have hsmR' : 2 * ((RX + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T' :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) hsm'
  refine G.famTransport_onerBig _ _ 𝔔 RW RX hRXW hsmR hsmR' _ _ fun q q' hq' Φ Φ' hok hg hsub hΦ hE f => ?_
  obtain ⟨c', hc'⟩ := q'
  simp only at hq'
  subst hq'
  have h32 : enl q.1 (32 * G.T.L) ⊆ enl q.1 (RX + 9) := enl_mono _ (by omega)
  have hE32 : Φ'.EqOn (G.τ.transportQuad (enl q.1 (32 * G.T.L)) Φ) (G.τ.map '' enl q.1 (32 * G.T.L)) :=
    Quad.EqOn.trans' (hE.mono (Set.image_mono h32)) (G.τ.transportQuad_eqOn h32 (h32.trans hsub) Φ)
  have hΦ32 := admissible_mono hΦ h32
  have hsq' : enl (G.cm q.1) (32 * G.T.L) ⊆ G.τ.map '' G.X :=
    (enl_mono _ (by omega)).trans (G.enl_img_big hg hsmR hsub)
  show biHop G.hD' (G.cm q.1) (biGam hG G.hD' RW m KY' ωY' (G.cm q.1) Φ' (biHop G.hD' (G.cm q.1) (G.transportD f))) =
    G.transportD (biHop G.hD q.1 (biGam hG G.hD RW m KY ωY q.1 Φ (biHop G.hD q.1 f)))
  rw [show biGam hG G.hD' RW m KY' ωY' (G.cm q.1) Φ' = Γsh G.hD' RW hG m KY' ωY' (G.cm q.1) Φ' from if_pos hok.2.1,
    show biGam hG G.hD RW m KY ωY q.1 Φ = Γsh G.hD RW hG m KY ωY q.1 Φ from if_pos hok.1,
    G.biHop_transport hok, G.Γsh_transport hG m hsm hA hok hg (h32.trans hsub) hsq' hΦ32 hE32 (hs _ Φ hg hΦ32)
      (hs' _ Φ Φ' hg (h32.trans hsub) hΦ32 hE32), G.biHop_transport hok]

/-- **`eq:walk-locality` for the family of `(Y + 𝒵)^{-1}`** (`lem:block-inverse-walks`, `biPW`, `biPK`), from the
transport of the shifted family `𝒜`, at quadruples at which the series `Σ_{I_□}𝒜_ι` converge in both settings, for
`32L ≤ R_X ≤ R_W` and `2(R_W + 10)P` below the sides of the tori. -/
theorem famTransport_biP (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG m KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG m KY'))
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (biPW G.hD hRXW ωY)
      (biPK hG G.hD hRXW m KY ωY) (biPW G.hD' hRXW ωY') (biPK hG G.hD' hRXW m KY' ωY') := by
  have hl : ∀ {I₁ I₂ I₁' I₂' : Type} {ω₁ : I₁ → RWalk G.hD RW} {ω₂ : I₂ → RWalk G.hD RW}
      {ω₁' : I₁' → RWalk G.hD' RW} {ω₂' : I₂' → RWalk G.hD' RW} (a b a' b'), (ω₁ a).X ⊆ G.X → (ω₂ b).X ⊆ G.X →
      (ω₁' a').X ⊆ G.τ.map '' G.X → (ω₂' b').X ⊆ G.τ.map '' G.X → WalkImage G.τ G.hk (ω₁ a) (ω₁' a') →
      WalkImage G.τ G.hk (ω₂ b) (ω₂' b') → ((ω₁ a).Linked (ω₂ b) ↔ (ω₁' a').Linked (ω₂' b')) :=
    fun _ _ _ _ ha hb ha' _ h₁ h₂ => G.linked_corr ha hb ha' h₁ h₂
  have hH := G.famTransport_biHead hG hRXW m hsm hsm' hRX hA hs hs'
  have hErr := G.famTransport_biErr hG hRXW m hsm hsm' hRX hA hs hs'
  have hS := FamTransport.chains hErr (gwChainW _) (fun _ => rfl) (gwChainW _) (fun _ => rfl)
    (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun j => RWalk.X_of_flatten _ j.1 rfl) (fun _ h => h) hl
  have hU := (hH.comp_right (ContinuousLinearMap.id ℂ (LBond G.T → Matrix (Fin N) (Fin N) ℂ))
    (ContinuousLinearMap.id ℂ (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)) fun g => rfl).sumElim
      (G.famTransport_prodW hH hS)
  let eJ := (Equiv.ofBijective _ (parSplit_bijective (biW1 G.hD RW RX hRXW) (biErrW G.hD hRXW ωY))).symm
  let eJ' := (Equiv.ofBijective _ (parSplit_bijective (biW1 G.hD' RW RX hRXW) (biErrW G.hD' hRXW ωY'))).symm
  have hV := hU.equiv eJ eJ'
  have hw : (Sum.elim (biW1 G.hD RW RX hRXW) (prodW (biW1 G.hD RW RX hRXW) (gwChainW (biErrW G.hD hRXW ωY))))
      ∘ eJ = biPW G.hD hRXW ωY := by
    funext w
    obtain ⟨x, rfl⟩ := (parSplit_bijective (biW1 G.hD RW RX hRXW) (biErrW G.hD hRXW ωY)).2 w
    show Sum.elim _ _ (eJ (parSplit _ _ x)) = _
    rw [show eJ (parSplit _ _ x) = x from (Equiv.ofBijective _ _).symm_apply_apply x]
    rcases x with d | x
    · exact (parWalk_inl (biW1 G.hD RW RX hRXW) (biErrW G.hD hRXW ωY) d).symm
    · exact (parWalk_inr _ _ x).symm
  have hw' : (Sum.elim (biW1 G.hD' RW RX hRXW) (prodW (biW1 G.hD' RW RX hRXW) (gwChainW (biErrW G.hD' hRXW ωY'))))
      ∘ eJ' = biPW G.hD' hRXW ωY' := by
    funext w
    obtain ⟨x, rfl⟩ := (parSplit_bijective (biW1 G.hD' RW RX hRXW) (biErrW G.hD' hRXW ωY')).2 w
    show Sum.elim _ _ (eJ' (parSplit _ _ x)) = _
    rw [show eJ' (parSplit _ _ x) = x from (Equiv.ofBijective _ _).symm_apply_apply x]
    rcases x with d | x
    · exact (parWalk_inl (biW1 G.hD' RW RX hRXW) (biErrW G.hD' hRXW ωY') d).symm
    · exact (parWalk_inr _ _ x).symm
  rw [hw, hw'] at hV
  refine hV.congr (fun w Φ => ?_) (fun w Φ => ?_)
  · obtain ⟨x, rfl⟩ := (parSplit_bijective (biW1 G.hD RW RX hRXW) (biErrW G.hD hRXW ωY)).2 w
    rw [show eJ (parSplit _ _ x) = x from (Equiv.ofBijective _ _).symm_apply_apply x]
    rcases x with d | x <;> rfl
  · obtain ⟨x, rfl⟩ := (parSplit_bijective (biW1 G.hD' RW RX hRXW) (biErrW G.hD' hRXW ωY')).2 w
    rw [show eJ' (parSplit _ _ x) = x from (Equiv.ofBijective _ _).symm_apply_apply x]
    rcases x with d | x <;> rfl

end WGrid

end GridMaps
end CoreLean
