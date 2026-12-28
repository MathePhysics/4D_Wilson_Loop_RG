module

public import CoreLean.LGStmt
public import CoreLean.RealWalkFamiliesII
public import CoreLean.GridParam
public import CoreLean.GridUE2

@[expose] public section

/-! # The data of `(𝒯_κ)` lie near the first cube

The terms of the family of `(Y + 𝒵)^{-1}` begin with `h̄_□` of the cube `□` of the walk `(□, R_X)` with which their walks
begin (`biPK`), and `h̄_□` vanishes at the bonds whose initial site is not in `□̃⁰` (`hWDir_ne_enl`); so their values
vanish there (`biPK_supp`). The terms of the perturbed inverse begin with a term of `(Y + 𝒵)^{-1}`, whose walk begins
theirs (`pbK_supp`). The families `𝒯` of `lem:second-operator-walks` and `𝒯^{(1)}` of `lem:unit-second-entry` begin with
the perturbed inverse, whose walk begins theirs; so their data vanish off the bonds with their initial site in `□̃₀⁰`
of the first cube (`tKTm_supp`, `uKTT_supp`), the hypotheses `hsupp`, `hsuppT` of the transports.
* `biPK_supp`, `pbK_supp`, `WGrid.tKTm_supp`, `WGrid.uKTT_supp`. -/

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
  {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRXW : RX ≤ RW)

/-- **The values of the terms of `(Y + 𝒵)^{-1}` vanish off `□̃⁰` of the first cube of their walks.** -/
lemma biPK_supp {GG : GaugeGroup N} (hG : GG.LieInput) (γb : ℝ) {I : Type}
    (KY : I → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (ωY : I → RWalk hD RW) (w : biIdx hD hRXW ωY) (Φ : Quad S N) (f : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (c : LBond S) (hc : initialFine S c ∉ enl (biPW hD hRXW ωY w).first.1 0) :
    biPK hG hD hRXW γb KY ωY w Φ f c = 0 := by
  have hfirst : (biPW hD hRXW ωY w).first.1 = w.1.1.1 := rfl
  rw [hfirst] at hc
  have h0 : hWDir S hM hR hD w.1.1.1 (initialFine S c) = 0 := by
    by_contra h
    exact hc (hWDir_ne_enl hD w.1.1.1 h)
  change ((hWDir S hM hR hD w.1.1.1 (initialFine S c) : ℝ) : ℂ) • (_ : Matrix (Fin N) (Fin N) ℂ) = 0
  rw [h0, Complex.ofReal_zero, zero_smul]

/-- **The values of the terms of the perturbed inverse vanish off `□̃⁰` of the first cube of their walks**, when those
of `(Y⁻¹_κ)` do. -/
lemma pbK_supp {IY IZ : Type} {ωY : IY → RWalk hD RW} {ωZ : IZ → RWalk hD RW}
    {KY : IY → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
    (KZ : IZ → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ))
    (hY : ∀ κ Φ f (c : LBond S), initialFine S c ∉ enl (ωY κ).first.1 0 → KY κ Φ f c = 0)
    (ι : IY ⊕ pbJP ωY ωZ) (Φ : Quad S N) (f : LBond S → Matrix (Fin N) (Fin N) ℂ) (c : LBond S)
    (hc : initialFine S c ∉ enl (Sum.elim ωY (pbJPW ωY ωZ) ι).first.1 0) :
    pbK (ωY := ωY) (ωZ := ωZ) KY KZ ι Φ f c = 0 := by
  rcases ι with κ | w
  · exact hY κ Φ f c hc
  · have hfirst : (pbJPW ωY ωZ w).first = (ωY w.1.1).first := by
      unfold RWalk.first
      simp only [pbJPW_cubes]
      exact List.head_append_of_ne_nil _
    rw [Sum.elim_inr, hfirst] at hc
    exact hY w.1.1 Φ _ c hc

end Gen

namespace WGrid

variable (G : WGrid) {GG : GaugeGroup N} (hG : GG.LieInput) {RW : ℕ} (hRW : 2 ≤ RW) {RX : ℕ} (hRXW : RX ≤ RW)
  (γb : ℝ)

/-- **The data of `𝒯` (`lem:second-operator-walks`) vanish off `□̃₀⁰` of the first cube** (the hypothesis `hsupp`). -/
theorem tKTm_supp :
    ∀ t Φ s (c : LBond G.T), WalkFamilies.cm c ∉ enl (tωTm G.hD hRW hRXW t).first.1 0 →
      tKTm G.hme G.heM G.hD GG hG hRW hRXW γb t Φ s c = 0 := by
  intro t Φ s c hc
  have hfirst : (tωTm G.hD hRW hRXW t).first = (tωM G.hD hRW hRXW t.1.1).first := RWalk.append_first _ _ _
  rw [hfirst] at hc
  exact pbK_supp G.hD _ (fun κ Φ f c hc => biPK_supp G.hD hRXW hG γb _ _ κ Φ f c hc) t.1.1 Φ _ c hc

/-- **The data of `𝒯^{(1)}` (`lem:unit-second-entry`) vanish off `□̃₀⁰` of the first cube** (the hypothesis
`hsuppT`), at the inputs of the proof. -/
theorem uKTT_supp :
    ∀ t Φ s (c : LBond G.T),
      WalkFamilies.cm c ∉ enl (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t).first.1 0 →
      uKTT G.mw G.hmw G.hC hG (G.uP hG hRW hRXW γb) t Φ s c = 0 := by
  intro t Φ s c hc
  have hfirst : (uωTT G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t).first =
      (uω₁ G.mw G.hmw G.hC (G.uP hG hRW hRXW γb) t.1.1).first := by
    unfold uωTT trip3W
    exact RWalk.append_first _ _ _
  rw [hfirst] at hc
  unfold uKTT uK₁
  unfold uω₁ at hc
  exact pbK_supp G.hD _ (fun κ Φ f c hc => by
    unfold uKY
    unfold uωY at hc
    exact biPK_supp G.hD _ hG _ _ _ κ Φ f c hc) t.1.1 Φ _ c hc

end WGrid

end GridMaps
end CoreLean
