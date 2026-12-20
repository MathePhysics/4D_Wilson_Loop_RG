import CoreLean.GridX0

/-! # The convergence hypotheses of the local inverses, discharged

The local inverses `Γ_□ = F_□^{-1}1_{S_□}` of `lem:block-inverse-walks`, `lem:unit-form-walks`, `lem:minimiser-walks`
and `lem:unit-inverse-walks` contain series of terms of an earlier family over the walks in a cube; the transports
assumed them convergent at the admissible quadruples in both settings. They converge by the bounds of the earlier
family, in the first setting at the quadruples admissible on the cube and in the second at the transports, which are
admissible by `admissible_push` (`isq_pair`, `uip_summable`); and admissibility on `□̃^{R_W+9}` is carried by
`admissible_push` (`uip_adm`). The families of `lem:unit-form-walks`(i), `lem:minimiser-walks`(iii), and
`lem:unit-inverse-walks` are then carried under the hypotheses of the lemmata alone, the bounds of the earlier families
in each setting and their transports (`famTransport_ufwKc`, `famTransport_mwTc`, `famTransport_uipKc`).
* `WGrid.isq_pair`, `WGrid.uip_adm`, `WGrid.famTransport_ufwKc`, `WGrid.famTransport_mwTc`,
  `WGrid.famTransport_uipKc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

namespace WGrid

variable (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput)

/-- **The series of `F_□` converge in both settings**: at a quadruple admissible on `□̃^{32L}` for a family inside
that of `(𝒴_ι)`, and at its transports, by the bounds of `(𝒴_ι)` and `(𝒴'_ι)` and `admissible_push`. -/
theorem isq_pair {RW : ℕ} (m : ℝ) (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T') (h32 : 32 * G.T.L ≤ RW + 9)
    {𝔔u 𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔u' 𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, 𝔔' q r ⊆ 𝔔u' q r) (hC : DomCorr 𝔔 𝔔') (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW} {b : I → ℝ} {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔u B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔u' B' p' δ' ωY' b' KY') :
    (∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N), G.Good q →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Summable fun ι : Isq G.hD RW ωY q => Aterm G.hD hG m KY ι.1 Φ) ∧
    (∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.Good q → enl q (32 * G.T.L) ⊆ G.X →
      WalkFamilies.Admissible G.hD RW 𝔔 (enl q (32 * G.T.L)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (32 * G.T.L)) Φ) (G.τ.map '' enl q (32 * G.T.L)) →
      Summable fun ι' : Isq G.hD' RW ωY' (G.cm q) => Aterm G.hD' hG m KY' ι'.1 Φ') := by
  refine ⟨fun q Φ _ hΦ => isq_summable G.hD hG m hRM h𝔔 hδ hY q Φ hΦ, fun q Φ Φ' hg h32X hΦ hE => ?_⟩
  have hadm := G.admissible_push hC h32X (RW := RW) hsm (by rw [mul_assoc]; exact hsm') hΦ hE
  have e : 32 * G.T'.L = 32 * G.T.L := by rw [show G.T'.L = G.T.L from G.hL]
  have hsub : enl (G.cm q) (32 * G.T'.L) ⊆ G.τ.map '' enl q (32 * G.T.L) := by
    rw [e]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := G.pre_exists hg h32X (le_trans (Nat.mul_le_mul_right _ (by omega)) hsm) hy
    exact ⟨x, hx, rfl⟩
  exact isq_summable G.hD' hG m hRM' h𝔔' hδ' hY' (G.cm q) Φ' (admissible_mono hadm hsub)

/-- **Admissibility on `□̃^{R_W+9}` passes to the transport** (the hypothesis `hAdm` of the unit-inverse transports). -/
theorem uip_adm {RW : ℕ} (hsm : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T)
    (hsm' : 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T')
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔₂ : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (hC : DomCorr 𝔔 𝔔₂) :
    ∀ (q : Cube G.T G.hM G.hR) (Φ : Quad G.T N) (Φ' : Quad G.T' N), G.CubeOK Φ.U Φ'.U q → G.Good q →
      enl q (RW + 9) ⊆ G.X → WalkFamilies.Admissible G.hD RW 𝔔 (enl q (RW + 9)) Φ →
      Φ'.EqOn (G.τ.transportQuad (enl q (RW + 9)) Φ) (G.τ.map '' enl q (RW + 9)) →
      WalkFamilies.Admissible G.hD' RW 𝔔₂ (enl (G.cm q) (RW + 9)) Φ' := by
  intro q Φ Φ' _ hg hX hΦ hE
  have hadm := G.admissible_push hC hX (RW := RW) hsm (by rw [mul_assoc]; exact hsm') hΦ hE
  refine admissible_mono hadm fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := G.pre_exists hg hX hsm hy
  exact ⟨x, hx, rfl⟩

variable {RW RX : ℕ} (hRXW : RX ≤ RW) (γb : ℝ)

/-- **`lem:walk-locality` for `lem:unit-form-walks`(i)**: the family `𝒦` formed from a family `(𝒴_ι)` with bounds on
a family inside which `𝔔` lies, in each setting, carried by the grid map, is carried, the step settings with
`Ω_{n+2} = ∅`, on the bonds of `S` with the first end in `X` corresponding. -/
theorem famTransport_ufwKc (hL5 : 2 ≤ hS G.T) (hΩ : G.S.Ω (G.n + 2) = ∅) (hΩ' : G.S'.Ω (G.n + 2) = ∅)
    {Sb : Set (Fin 4 × Site (nn (hS G.S) G.S.mT G.S.k G.n))}
    {Sb' : Set (Fin 4 × Site (nn (hS G.S') G.S'.mT G.S'.k G.n))}
    (hSb : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      ((∃ b ∈ Sb, ((G.n, RetainedGauge.levelPoint G.S G.n b.2, b.1) : ℕ × Tor (ellT G.S.L G.S.mT) × Fin 4) = c.1) ↔
        ∃ b' ∈ Sb', ((G.n, RetainedGauge.levelPoint G.S' G.n b'.2, b'.1) : ℕ × Tor (ellT G.S'.L G.S'.mT) × Fin 4) =
          (G.lbMap c hc).1))
    (hbO : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X),
      RetainedUnit.FromBO G.S' G.n (G.lbMap c hc) ↔ RetainedUnit.FromBO G.S G.n c)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX)
    {𝔔u 𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔u' 𝔔' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, 𝔔' q r ⊆ 𝔔u' q r) (hC : DomCorr 𝔔 𝔔') (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM)
    (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ')
    {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW} {b : I → ℝ} {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔u B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔u' B' p' δ' ωY' b' KY')
    (hYt : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ωY KY ωY' KY') :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X)
      (ufwW G.hD hRXW ωY) (ufwK hG G.hD hRXW γb ωY KY Sb)
      (ufwW G.hD' hRXW ωY') (ufwK hG G.hD' hRXW γb ωY' KY' Sb') := by
  have hsm := G.hsm_of hsz hT
  have hsm' := G.hsm_of' hsz' hT'
  obtain ⟨hs, hs'⟩ := G.isq_pair hG γb hsm hsm' (by omega) h𝔔 h𝔔' hC hRM hRM' hδ hδ' hY hY'
  exact G.famTransport_ufwK hG hRXW γb hL5 (fun x _ => by rw [hΩ, hΩ']; exact Iff.rfl) hbO hSb hsm hsm' hRX
    (hYt.sumElim (G.famTransport_zop hG γb 𝔔 RW)) hs hs'

/-- **`lem:walk-locality` for `lem:unit-inverse-walks`**: the family of `(x + Γ_S)^{-1}` formed from a family `𝒦` with
bounds in each setting (on `𝔔` and on `𝔔₂`), carried by the grid map, is carried, on the bonds of `S` with the first
end in `X` corresponding. -/
theorem famTransport_uipKc (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) {Sbs : Set (LBond G.T)} {Sbs' : Set (LBond G.T')}
    (hSbs : ∀ (c : LBond G.T) (hc : initialFine G.T c ∈ G.X), G.lbMap c hc ∈ Sbs' ↔ c ∈ Sbs)
    {𝔔 : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔₂ : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)} (hC : DomCorr 𝔔 𝔔₂)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ω : I → RWalk G.hD RW} {ω' : I' → RWalk G.hD' RW}
    {b : I → ℝ} {b' : I' → ℝ}
    {K : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {K' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hK : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔 B p δ ω b K)
    (hK' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔₂ B' p' δ' ω' b' K')
    (hKt : FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) ω K ω' K')
    {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (x : ℝ) :
    FamTransport G.τ G.hk G.transportD G.transportD 𝔔 (fun ω => ω.X) (fun ω => ω.X) (uipW G.hD ω KΓ)
      (uipK hG G.hD 𝔔 K ω KΓ Sbs x) (uipW G.hD' ω' KΓ) (uipK hG G.hD' 𝔔₂ K' ω' KΓ Sbs' x) := by
  have hsm := G.hsm_of hsz hT
  have hsm' := G.hsm_of' hsz' hT'
  exact G.famTransport_uipK hG hsm hsm' hSbs hKt hKW (G.uip_adm hsm hsm' hC)
    (fun q Φ hΦ => trunc_summable hRM hδ hK {ι | (ω ι).X ⊆ enl q KΓ} (enl q KΓ) (fun ι h => h) Φ hΦ)
    (fun q' Φ' hΦ' => trunc_summable hRM' hδ' hK' {ι' | (ω' ι').X ⊆ enl q' KΓ} (enl q' KΓ) (fun ι h => h) Φ' hΦ') x

/-- **`lem:walk-locality` for `lem:minimiser-walks`(iii)**: the family of the minimiser on `𝔔_X`, the family of `Y`
having bounds in each setting on a family which contains `𝔔_Y`. -/
theorem famTransport_mwTc (hRW : 2 ≤ RW) {ccube cE γ β : ℝ} (hγ : 0 < γ)
    (hρd : ∀ j ≤ G.n, (G.Rd j : ℤ) + 2 * ((G.S.L ^ (G.mw + j) : ℕ) : ℤ) ≤ G.ρB j)
    (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM) (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT)
    (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX)
    {𝔔u : DomFamily (S := G.T) (hM := G.hM) (hR := G.hR) (N := N)}
    {𝔔u' : DomFamily (S := G.T') (hM := G.hM') (hR := G.hR') (N := N)}
    (h𝔔 : ∀ q r, QY (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX q r ⊆ 𝔔u q r)
    (h𝔔' : ∀ q r, QY (hM := G.hM') (hR := G.hR') (N := N) GG ccube cE RX q r ⊆ 𝔔u' q r)
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ}
    {δ δ' : ℝ} (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {b : TripleIdx (walkZ G.hD RW) (mwωGr G.hD RW hRW) (walkZ G.hD RW) → ℝ}
    {b' : TripleIdx (walkZ G.hD' RW) (mwωGr G.hD' RW hRW) (walkZ G.hD' RW) → ℝ}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) 𝔔u B p δ (mwωYB G.hD RW hRW) b
      (mwKYB G.hme G.heM G.hD GG hG RW hRW))
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') 𝔔u' B' p' δ' (mwωYB G.hD' RW hRW) b'
      (mwKYB G.hme G.heM' G.hD' GG hG RW hRW)) :
    FamTransport G.τ G.hk (G.τ.transportSrc G.X) G.transportD
      (QXT (hM := G.hM) (hR := G.hR) (N := N) GG ccube cE RX γ β) (fun ω => ω.X) (fun ω => ω.X)
      (trip3W (mwωM G.hD RW hRW hRXW) (walkZ G.hD RW) (mwωW G.hD RW hRW))
      (mwKT G.hme G.heM G.hD GG hG RW hRW hRXW γb)
      (trip3W (mwωM G.hD' RW hRW hRXW) (walkZ G.hD' RW) (mwωW G.hD' RW hRW))
      (mwKT G.hme G.heM' G.hD' GG hG RW hRW hRXW γb) := by
  have hsm := G.hsm_of hsz hT
  have hsm' := G.hsm_of' hsz' hT'
  obtain ⟨hs, hs'⟩ := G.isq_pair hG γb hsm hsm' (by omega) h𝔔 h𝔔'
    (QY_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL GG ccube cE RX) hRM hRM' hδ hδ' hY hY'
  exact G.famTransport_mwT hG hRW hRXW γb hγ hρd hsm hsm' hRX hs hs'

end WGrid

end GridMaps
end CoreLean
