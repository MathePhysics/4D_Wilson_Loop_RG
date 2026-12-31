module

public import CoreLean.GridDom1
public import CoreLean.UnitFormLocal
public import CoreLean.USE0

/-!
# Admissibility for the old sequence, and on the cubes of the walks

The walks of a step run on the old sequence of the order `n`, whose domains above the order `n` are
empty.  A sequence which has no domain above the order `n` is its own old sequence, but its type is
another one, so admissibility for the walks has to be carried over.

## Main statements

* `WalkFamilies.admissible_QGamXT_of_oldSeq`: admissibility for the old sequence gives
  admissibility for the sequence, if `Ω_j = ∅` for `j > n`.
* `WalkFamilies.admissible_QGamXT_eqOn_cubes`: admissibility for the local domains `𝔔_{ΓX}` reads a
  quadruple on the enlargements of the cubes of the walks only.

## References

* Core `lem:argument-admissible`, `def:walk-cubes`, `lem:unit-second-entry`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom WalkBridge WalkLocal RetainedUnit

variable {N : ℕ} [NeZero N]

/-- **Admissibility does not distinguish a sequence from its old sequence** when there is no domain
above the order `n`: the walks and the local domains of the old sequence of the order `n` are then
those of the sequence. -/
theorem admissible_QGamXT_of_oldSeq {S : SeqDom} {n mw : ℕ} (hmw : mw ≤ S.mM)
    (hΩ : ∀ j, n < j → S.Ω j = ∅) (G : GaugeGroup N)
    {hM : 12 ≤ (retainedBaseReblock S mw hmw (retained_base_cells hmw)).L ^
      (retainedBaseReblock S mw hmw (retained_base_cells hmw)).mM}
    {hR : 12 * (retainedBaseReblock S mw hmw (retained_base_cells hmw)).L ≤
      (retainedBaseReblock S mw hmw (retained_base_cells hmw)).R}
    {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet (retainedBaseReblock S mw hmw (retained_base_cells hmw)) hM hR ΩD)
    {RW RX : ℕ} {ccube cE cΓ cΓ' γ β : ℝ} {Y : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (H : ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      (hM' : 12 ≤ (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM)
      (hR' : 12 * (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R)
      (hD' : GridDirichlet (walkSeq S n mw hmw' hC) hM' hR' ΩD),
      Admissible hD' RW (QGamXT (S := walkSeq S n mw hmw' hC) (hM := hM') (hR := hR') (N := N) G
        ccube cE RX cΓ RW n cΓ' γ β) Y ⟨U, K, ψ, p⟩) :
    Admissible hD RW (QGamXT (S := retainedBaseReblock S mw hmw (retained_base_cells hmw))
      (hM := hM) (hR := hR) (N := N) G ccube cE RX cΓ RW n cΓ' γ β) Y ⟨U, K, ψ, p⟩ := by
  obtain ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω, h0, hs, ht, hc, hsep⟩ := S
  have e : (fun j ↦ if j ≤ n then Ω j else ∅) = Ω := by
    funext j
    split_ifs with hj
    · rfl
    · exact (hΩ j (by omega)).symm
  have key : ∀ (Ω' : ℕ → Set (Tor (ellT L mT))) (_ : (fun j ↦ if j ≤ n then Ω j else ∅) = Ω')
      h0' hs' ht' hc' hsep' hC hM' hR'
      (hD' : GridDirichlet (retainedBaseReblock
        ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω', h0', hs', ht', hc', hsep'⟩ mw hmw hC)
          hM' hR' ΩD),
      Admissible hD' RW (QGamXT (S := retainedBaseReblock
        ⟨L, hodd, h3, k, mT, h1, mM, hmM, R, hR1, Ω', h0', hs', ht', hc', hsep'⟩ mw hmw hC)
        (hM := hM') (hR := hR') (N := N) G ccube cE RX cΓ RW n cΓ' γ β) Y ⟨U, K, ψ, p⟩ := by
    intro Ω' hΩ'
    subst hΩ'
    intro _ _ _ _ _ hC hM' hR' hD'
    exact H hmw hC hM' hR' hD'
  exact key Ω e h0 hs ht hc hsep _ hM hR hD

/-- **Admissibility for `𝔔_{ΓX}` reads the quadruple on the enlargements of the cubes of the
walks.** -/
theorem admissible_QGamXT_eqOn_cubes {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} (G : GaugeGroup N)
    {ccube cE cΓ cΓ' γ β : ℝ} {RX RW' n : ℕ} {Y : Set (Site (SequenceAverages.N0 S))}
    {Φ Φ' : Quad S N}
    (h : Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cΓ RW' n cΓ' γ β)
      Y Φ)
    (hE : ∀ q r, (toDomainsDirichlet S hM hR hD).InD q → r ≤ RW → enl q (r + 9) ⊆ Y →
      Φ'.EqOn Φ (enl q (r + 9))) :
    Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cΓ RW' n cΓ' γ β)
      Y Φ' := by
  intro q r hq hr hsub
  exact GridMaps.QGamXT_corr (S := S) (S' := S) rfl rfl G ccube cE RX cΓ RW' n cΓ' γ β q q r rfl
    ⟨1, id, fun _ hy => hy, fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ Φ Φ' (hE q r hq hr hsub)
      (h q r hq hr hsub)

end CoreLean.WalkFamilies

end
