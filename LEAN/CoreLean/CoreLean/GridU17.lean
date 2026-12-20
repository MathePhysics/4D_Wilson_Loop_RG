import CoreLean.GridU16

/-! # The families `𝒦` and `1_Sπ𝒞^T𝒦𝒞^U1_S` of `lem:unit-form-walks`(i) under grid maps

`famTransport_ufwKM`: the family of `𝒦 = s²R_{𝖻(𝒪)}(Y + Σ𝒵)^{-1}πR_{𝖻(𝒪)} ∪ h̄²(ĝ − R_{𝖻(𝒪)})` (`ufwKM`) from the
family of `(Y + Σ𝒵)^{-1}` (`famTransport_biP`, with its hypotheses) and the one-cube family `famTransport_hghat`.
`famTransport_ufwK`: the family of the products `1_Sπ𝒞^T_□𝒦_ι𝒞^U_□'1_S` (`ufwK`, `ufwW`) from these, for sets of
bonds `S`, `S'` corresponding at the bonds with their first end in `X`.
* `WGrid.sp_eq`, `WGrid.famTransport_ufwKM`, `WGrid.famTransport_ufwK`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages


section SumCongr

variable {N n : ℕ} {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {X : Set (Site (SequenceAverages.N0 T))}
  {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} {RW : ℕ}
  {hD : GridDirichlet T hM hR ΩD} {hD' : GridDirichlet T' hM' hR' ΩD'}
  {τ : GridMap T T' n X} {hk : T'.k = T.k} {E₁ E₂ E₁' E₂' : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedAddCommGroup E₁'] [NormedSpace ℂ E₁']
  [NormedAddCommGroup E₂'] [NormedSpace ℂ E₂'] {T₁ : E₁ → E₁'} {T₂ : E₂ → E₂'}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
  {supp : RWalk hD RW → Set (Site (SequenceAverages.N0 T))} {supp' : RWalk hD' RW → Set (Site (SequenceAverages.N0 T'))}

/-- **Equal terms on a union**: the relation for `Sum.elim K L` passes to a family on the union with the same terms
on each summand. -/
theorem FamTransport.sum_congr {I J I' J' : Type*} {ω : I → RWalk hD RW} {ν : J → RWalk hD RW}
    {ω' : I' → RWalk hD' RW} {ν' : J' → RWalk hD' RW} {K : I → Quad T N → E₁ →L[ℂ] E₂}
    {L : J → Quad T N → E₁ →L[ℂ] E₂} {K' : I' → Quad T' N → E₁' →L[ℂ] E₂'} {L' : J' → Quad T' N → E₁' →L[ℂ] E₂'}
    {M : I ⊕ J → Quad T N → E₁ →L[ℂ] E₂} {M' : I' ⊕ J' → Quad T' N → E₁' →L[ℂ] E₂'}
    (h : FamTransport τ hk T₁ T₂ 𝔔 supp supp' (Sum.elim ω ν) (Sum.elim K L) (Sum.elim ω' ν') (Sum.elim K' L'))
    (h₁ : ∀ i Φ, M (Sum.inl i) Φ = K i Φ) (h₂ : ∀ j Φ, M (Sum.inr j) Φ = L j Φ)
    (h₁' : ∀ i Φ, M' (Sum.inl i) Φ = K' i Φ) (h₂' : ∀ j Φ, M' (Sum.inr j) Φ = L' j Φ) :
    FamTransport τ hk T₁ T₂ 𝔔 supp supp' (Sum.elim ω ν) M (Sum.elim ω' ν') M' :=
  h.congr (fun ι Φ => by rcases ι with i | j; exacts [h₁ i Φ, h₂ j Φ])
    (fun ι Φ => by rcases ι with i | j; exacts [h₁' i Φ, h₂' j Φ])

end SumCongr

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid)

omit [NeZero N] in
/-- The spacing `s_n` of the two sequences. -/
lemma sp_eq : sp G.S'.L G.S'.k G.n = sp G.S.L G.S.k G.n := by rw [G.hL, G.hk]

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ) {I I' : Type}
  {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW}
  {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
  {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
  {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}

/-- **`eq:walk-locality` for the family `𝒦` of `lem:unit-form-walks`** (`ufwKM`), from the family of `Y`, at
quadruples at which the local series of `(Y + Σ𝒵)^{-1}` converge in both settings. -/
theorem famTransport_ufwKM (hL5 : 2 ≤ hS G.T)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG γb KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG γb KY'))
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG γb KY ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG γb KY' ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Sum.elim (biPW G.hD hRXW ωY) (walkZ G.hD RW)) (ufwKM hG G.hD hRXW γb ωY KY)
      (Sum.elim (biPW G.hD' hRXW ωY') (walkZ G.hD' RW)) (ufwKM hG G.hD' hRXW γb ωY' KY') := by
  have hB := G.famTransport_biP hG hRXW γb hsm hsm' hRX hA hs hs'
  have hB1 := hB.comp_left (T₃ := G.transportD) ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n))
    ((((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S' G.n (bO G.S' G.n)) fun g => by
      show (((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S' G.n (bO G.S' G.n) (G.transportD g) =
        G.transportD ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n) g)
      rw [G.sp_eq, G.restrS_bO_tr hbO]
      exact (G.transportDl.map_smul _ _).symm
  have hB2 := hB1.comp_right (T₁ := G.transportD) ((projD hG G.T).comp (restrS G.S G.n (bO G.S G.n)))
    ((projD hG G.T').comp (restrS G.S' G.n (bO G.S' G.n))) fun g => by
      show projD hG G.T' (restrS G.S' G.n (bO G.S' G.n) (G.transportD g)) =
        G.transportD (projD hG G.T (restrS G.S G.n (bO G.S G.n) g))
      rw [G.restrS_bO_tr hbO]
      exact G.projD_tr hG _
  have hB3 : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (biPW G.hD hRXW ωY)
      (fun j Φ => ((((sp G.S.L G.S.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S G.n (bO G.S G.n)).comp
        ((biPK hG G.hD hRXW γb KY ωY j Φ).comp ((projD hG G.T).comp (restrS G.S G.n (bO G.S G.n)))))
      (biPW G.hD' hRXW ωY')
      (fun j Φ => ((((sp G.S'.L G.S'.k G.n) ^ 2 : ℝ) : ℂ) • restrS G.S' G.n (bO G.S' G.n)).comp
        ((biPK hG G.hD' hRXW γb KY' ωY' j Φ).comp ((projD hG G.T').comp (restrS G.S' G.n (bO G.S' G.n))))) :=
    hB2.congr (fun j Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm)
      (fun j Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm)
  have h4 := hB3.sumElim (G.famTransport_hghat hL5 hO2 𝔔 RW)
  exact FamTransport.sum_congr h4 (fun j Φ => rfl) (fun q Φ => rfl) (fun j Φ => rfl) (fun q Φ => rfl)

/-- **`eq:walk-locality` for the family of `lem:unit-form-walks`(i)** (`ufwK` on `ufwW`), for sets of bonds `S`, `S'`
corresponding at the bonds with their first end in `X`, at quadruples at which the local series of
`(Y + Σ𝒵)^{-1}` converge in both settings. -/
theorem famTransport_ufwK (hL5 : 2 ≤ hS G.T)
    (hO2 : ∀ x ∈ G.X, (G.S.ef x ∈ G.S.Ω (G.n + 2) ↔ G.S'.ef (G.τ.map x) ∈ G.S'.Ω (G.n + 2)))
    (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hSb : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (hRX : 32 * G.T.L ≤ RX)
    (hA : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (Awalk G.hD RW ωY) (Aterm G.hD hG γb KY) (Awalk G.hD' RW ωY') (Aterm G.hD' hG γb KY'))
    (hs : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG γb KY ι.1 Φ)
    (hs' : ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG γb KY' ι'.1 Φ') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (ufwW G.hD hRXW ωY) (ufwK hG G.hD hRXW γb ωY KY Sb)
      (ufwW G.hD' hRXW ωY') (ufwK hG G.hD' hRXW γb ωY' KY' Sb') := by
  have hP := G.famTransport_prodW (G.famTransport_hchatT hL5 𝔔 RW)
    (G.famTransport_prodW (G.famTransport_ufwKM hG hRXW γb hL5 hO2 hbO hsm hsm' hRX hA hs hs')
      (G.famTransport_hchat hL5 𝔔 RW))
  have hP1 := hP.comp_left (T₃ := G.transportD) ((restrS G.S G.n Sb).comp (projD hG G.T))
    ((restrS G.S' G.n Sb').comp (projD hG G.T')) fun g => by
      show restrS G.S' G.n Sb' (projD hG G.T' (G.transportD g)) = G.transportD (restrS G.S G.n Sb (projD hG G.T g))
      rw [G.projD_tr hG, G.restrS_tr hSb]
  have hP2 := hP1.comp_right (T₁ := G.transportD) (restrS G.S G.n Sb) (restrS G.S' G.n Sb') fun g =>
    G.restrS_tr hSb g
  exact hP2.congr (K₂ := ufwK hG G.hD hRXW γb ωY KY Sb) (K₂' := ufwK hG G.hD' hRXW γb ωY' KY' Sb')
    (fun ι Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm) (fun ι Φ => (ContinuousLinearMap.comp_assoc _ _ _).symm)

end WGrid

end GridMaps
end CoreLean
