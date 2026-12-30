module

public import CoreLean.GridMW1
public import CoreLean.GridDom2

@[expose] public section

/-! # The hypotheses of the transports: sizes and convergence

The transports of the families of `lem:walk-locality` were proved under three kinds of hypotheses which the lemma does
not state: the sizes of the cubes `□̃^{R_W+10}` against the periods, the convergence of the local series which the local
inverses contain, in both settings, and the admissibility of the transported quadruples. The sizes follow from the
block size of the step setting, `M ≥ (20 + 2R_W)LM_w` (`eq:block-size`), and `10M < L^{m_𝕋}` (`hsm_of`); the convergence
from the bounds of the walk families which the lemmata assume, at the quadruples admissible on the cube, in the first
setting directly (`isq_summable`) and in the second through the admissibility of the transport (`admissible_push`).
The family of `lem:block-inverse-walks` is the first instance (`famTransport_biPc`).
* `WalkFamilies.admissible_fam_mono`, `isq_summable`, `WGrid.hsm_of`, `WGrid.hsm_of'`, `WGrid.famTransport_biPc`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge PartitionUnity RetainedUnit LatticePaths SmallFieldDecay
  CompressedInverse SmallFieldBlocks Blocks SequenceIndex BlockFormDirichlet.LayerBump MultiscaleAverages
  SequenceAverages

variable {N : ℕ} [NeZero N]

section Gen

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- Admissibility for a family of local domains gives admissibility for a larger family. -/
lemma admissible_fam_mono {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}
    {𝔔 𝔔' : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r)
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N} (h : WalkFamilies.Admissible hD RW 𝔔 Y Φ) :
    WalkFamilies.Admissible hD RW 𝔔' Y Φ :=
  fun q r h1 h2 h3 => h𝔔 q r (h q r h1 h2 h3)

/-- **The terms of `I_□` are summable** at a quadruple admissible on `□̃^{32L}` for a family of local domains inside
that of `(𝒴_ι)`: the terms `𝒴_ι` by the bounds of their family (`trunc_summable`), the complement terms being
finitely many. -/
theorem isq_summable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {GG : GaugeGroup N}
    (hG : GG.LieInput) {RW : ℕ} (m : ℝ) (hRM : S.L ≤ S.R * S.L ^ S.mM) {𝔔u 𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔u q r) {B : ℝ} {p : ℤ} {δ : ℝ} (hδ : 0 ≤ δ) {I : Type} {ωY : I → RWalk hD RW} {b : I → ℝ}
    {KY : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind S) (dataKind S) 𝔔u B p δ ωY b KY) (q : Cube S hM hR) (Φ : Quad S N)
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (enl q (32 * S.L)) Φ) :
    Summable fun ι : Isq hD RW ωY q => Aterm hD hG m KY ι.1 Φ := by
  have h1 := trunc_summable hRM hδ hY {ι | (ωY ι).X ⊆ enl q (32 * S.L)} (enl q (32 * S.L)) (fun ι h => h) Φ
    (admissible_fam_mono h𝔔 hΦ)
  have h2 : Summable fun t : ↥{q' : DCube hD | (walkZ hD RW q').X ⊆ enl q (32 * S.L)} =>
      Aterm hD hG m KY (Sum.inr t.1) Φ := by
    have : Finite (Cube S hM hR) := inferInstance
    exact Summable.of_finite
  have h3 := HasSum.sum (f := fun x => Aterm hD hG m KY ((eIsq (hD := hD) ωY q) x).1 Φ) h1.hasSum h2.hasSum
  exact (Equiv.summable_iff (f := fun ι : Isq hD RW ωY q => Aterm hD hG m KY ι.1 Φ) (eIsq (hD := hD) ωY q)).1
    h3.summable

end Gen

namespace WGrid

variable (G : WGrid)

/-- **The cubes `□̃^{R_W+10}` are less than half of the first period**, by `eq:block-size` and `10M < L^{m_𝕋}`. -/
lemma hsm_of {RW : ℕ} (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) :
    2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) ≤ SequenceAverages.N0 G.T := by
  have h := box_half_size (m := RW + 9) (j := G.n) G.S.Lpos le_rfl G.hn.le (by omega) hsz hT
  have e : SequenceAverages.N0 G.T = 2 * G.S.L ^ (G.S.mT + G.S.k) := SequenceAverages.N0_eq G.T
  rw [e]
  have : 2 * (RW + 9 + 1) * G.S.L ^ (G.mw + G.n) = 2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) := by ring
  omega

/-- **The cubes `□̃^{R_W+10}` are less than half of the second period**. -/
lemma hsm_of' {RW : ℕ} (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) :
    2 * ((RW + 9 + 1) * G.S.L ^ (G.mw + G.n)) < SequenceAverages.N0 G.T' := by
  have h := box_half_size (m := RW + 9) (j := G.n) G.S'.Lpos le_rfl G.hn'.le (by omega) hsz' hT'
  have e : SequenceAverages.N0 G.T' = 2 * G.S'.L ^ (G.S'.mT + G.S'.k) := SequenceAverages.N0_eq G.T'
  rw [e, ← G.hL]
  omega

variable {GG : GaugeGroup N} (hG : GG.LieInput) {RW RX : ℕ} (hRXW : RX ≤ RW) (m : ℝ)

/-- **`lem:walk-locality` for `lem:block-inverse-walks`**: the family `h̄_□Γ_□h̄_□` and the products of the perturbed
inverse, formed from a family `(𝒴_ι)` with the bounds of the lemma (on `𝔔_u`) in each setting and carried by the grid
map, is carried by the grid map, on `𝔔_Y`. -/
theorem famTransport_biPc (hsz : (20 + 2 * RW) * G.S.L * G.S.L ^ G.mw ≤ G.S.L ^ G.S.mM)
    (hT : 10 * G.S.L ^ G.S.mM < G.S.L ^ G.S.mT) (hsz' : (20 + 2 * RW) * G.S'.L * G.S'.L ^ G.mw ≤ G.S'.L ^ G.S'.mM)
    (hT' : 10 * G.S'.L ^ G.S'.mM < G.S'.L ^ G.S'.mT) (hRX : 32 * G.T.L ≤ RX) {ccube cE : ℝ}
    (hRM : G.T.L ≤ G.T.R * G.T.L ^ G.T.mM) (hRM' : G.T'.L ≤ G.T'.R * G.T'.L ^ G.T'.mM) {B B' : ℝ} {p p' : ℤ} {δ δ' : ℝ}
    (hδ : 0 ≤ δ) (hδ' : 0 ≤ δ') {I I' : Type} {ωY : I → RWalk G.hD RW} {ωY' : I' → RWalk G.hD' RW} {b : I → ℝ}
    {b' : I' → ℝ}
    {KY : I → Quad G.T N → (LBond G.T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond G.T → Matrix (Fin N) (Fin N) ℂ)}
    {KY' : I' → Quad G.T' N → (LBond G.T' → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond G.T' → Matrix (Fin N) (Fin N) ℂ)}
    (hY : IsWalkFamily GG (dataKind G.T) (dataKind G.T) (Qu (hM := G.hM) (hR := G.hR) GG ccube) B p δ ωY b KY)
    (hY' : IsWalkFamily GG (dataKind G.T') (dataKind G.T') (Qu (hM := G.hM') (hR := G.hR') GG ccube) B' p' δ' ωY' b'
      KY')
    (hYt : FamTransport G.τ G.hk G.transportD G.transportD (QY (hM := G.hM) (hR := G.hR) GG ccube cE RX)
      (fun ω => ω.X) (fun ω => ω.X) ωY KY ωY' KY') :
    FamTransport G.τ G.hk G.transportD G.transportD (QY (hM := G.hM) (hR := G.hR) GG ccube cE RX) (fun ω => ω.X)
      (fun ω => ω.X) (biPW G.hD hRXW ωY) (biPK hG G.hD hRXW m KY ωY) (biPW G.hD' hRXW ωY')
      (biPK hG G.hD' hRXW m KY' ωY') := by
  have hsm := G.hsm_of hsz hT
  have hsm' := G.hsm_of' hsz' hT'
  have hQ : ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) q r,
      QY (hM := hM) (hR := hR) (N := N) GG ccube cE RX q r ⊆ Qu (hM := hM) (hR := hR) GG ccube q r := by
    intro S hM hR q r Φ hΦ
    unfold QY at hΦ
    unfold Qu
    by_cases hr : r = 0
    · rw [if_pos hr] at hΦ ⊢; exact hΦ.1
    · rw [if_neg hr]; exact Set.mem_univ _
  refine G.famTransport_biP hG hRXW m hsm hsm' hRX
    (hYt.sumElim (G.famTransport_zop hG m _ RW)) (fun q Φ _ hΦ => isq_summable G.hD hG m hRM (hQ _ _ _) hδ hY q Φ hΦ)
    fun q Φ Φ' hg h32 hΦ hE => ?_
  -- the transport is admissible on `(τ□)̃^{32L}`
  have hadm := G.admissible_push (QY_corr (hM := G.hM) (hR := G.hR) (hM' := G.hM') (hR' := G.hR') G.hL GG ccube cE RX)
    h32 (RW := RW) hsm (by rw [mul_assoc]; exact hsm') hΦ hE
  have e : 32 * G.T'.L = 32 * G.T.L := by rw [show G.T'.L = G.T.L from G.hL]
  have hsub : enl (G.cm q) (32 * G.T'.L) ⊆ G.τ.map '' enl q (32 * G.T.L) := by
    rw [e]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := G.pre_exists hg h32 (le_trans (Nat.mul_le_mul_right _ (by omega)) hsm) hy
    exact ⟨x, hx, rfl⟩
  exact isq_summable G.hD' hG m hRM' (hQ _ _ _) hδ' hY' (G.cm q) Φ' (admissible_mono hadm hsub)

end WGrid

end GridMaps
end CoreLean
