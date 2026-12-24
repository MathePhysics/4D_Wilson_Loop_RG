module

public import CoreLean.NearCoeffIdentity
public import CoreLean.NearTorusKernel
public import CoreLean.NearTorusIdent
public import CoreLean.NearGraph

@[expose] public section

/-! # The bonds of the cube as bonds of the torus

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "Let `b = ⟨x, x + e_μ⟩` and
`c = ⟨x', x' + e_ν⟩` be bonds of `Q` with `x ∈ □`. Since `32R ⩽ ℓ`, `n(x' − x) = x' − x` in the units of `a_j`."

The bond `(j, y₀ + a_jy, ν)` of the layer `j` of `□₀` (`nBond`) is, as a bond of the torus sequence, the bond
`zoneBond (Y + y) ν` of the level `j`, with the integer coordinates `Y` of `y₀`; so a translation-invariant coefficient
`P` of the torus takes at the bonds of `b` and `c` the value `polK P μ ν (x' − x)` of its kernel.
* `nOrig`, `shiftPt_eq_levelPoint`, `torusBond_nBond`, `coeff_nBond`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation StepCubes
  RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}

/-- The integer coordinates of the point `y₀` in the units of `a_j`. -/
def nOrig (hjn : j ≤ n) : Fin 4 → ℤ := fun ν => (nOrigin_mem k hjn ν).choose

omit [NeZero N] in
lemma shiftPt_eq_levelPoint (hjn : j ≤ n) (hj : j ≤ S.k) (y : Fin 4 → ℤ) :
    shiftPt n k j y = levelPoint S j (fun ν => ((nOrig k hjn ν + y ν : ℤ) : ZMod (nn (hS S) S.mT S.k j))) := by
  rw [levelPoint_intCast S hj]
  funext ν
  unfold shiftPt
  rw [(nOrigin_mem k hjn ν).choose_spec, ← AddCircle.coe_add]
  unfold nOrig
  congr 1
  push_cast
  ring

variable {hG : G.LieInput}

/-- **The bond `(j, y₀ + a_jy, μ)` is the bond `zoneBond (Y + y) μ` of the torus sequence.** -/
lemma torusBond_nBond (Q : PairSetting hG S) (hnk : n ≤ S.k) (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (b : BondQ nq (ngR S n j)) :
    torusBond (nBond Q hnk k hjn hM b) rfl =
      zoneBond S Q (hjn.trans hnk) (fun ν => ((nOrig k hjn ν + b.1.1 ν : ℤ) : ZMod (nn (hS S) S.mT S.k j))) b.1.2 := by
  apply Subtype.ext
  show ((j, shiftPt n k j b.1.1, b.1.2) : ℕ × Tor (ellT S.L S.mT) × Fin 4) =
    (j, levelPoint S j (fun ν => ((nOrig k hjn ν + b.1.1 ν : ℤ) : ZMod (nn (hS S) S.mT S.k j))), b.1.2)
  rw [shiftPt_eq_levelPoint k hjn (hjn.trans hnk)]

/-- **A translation-invariant coefficient at the bonds `b`, `c` of `Q` is its kernel at `x' − x`.** -/
lemma coeff_nBond (Q : PairSetting hG S) (hnk : n ≤ S.k) (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Pc : LBond (zoneT S Q univ j (hjn.trans hnk)) → LBond (zoneT S Q univ j (hjn.trans hnk)) → ℂ)
    (hcoeff : ∀ (P : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j (hjn.trans hnk)))}
      (ht : (zoneT S Q univ j (hjn.trans hnk)).ef t ∈ (zoneT S Q univ j (hjn.trans hnk)).TL j)
      (c c' : LBond (zoneT S Q univ j (hjn.trans hnk))),
      Pc (P.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) P ht) c)
          (P.lbImg (zoneT S Q univ j (hjn.trans hnk)) (zone_isoData S Q (hjn.trans hnk) P ht) c') =
        lbSign P (zoneT S Q univ j (hjn.trans hnk)) c * lbSign P (zoneT S Q univ j (hjn.trans hnk)) c' * Pc c c')
    (b c : BondQ nq (ngR S n j)) :
    Pc (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM c) rfl) =
      polK S Q (hjn.trans hnk) Pc b.1.2 c.1.2
        (fun ν => ((c.1.1 ν - b.1.1 ν : ℤ) : ZMod (nn (hS S) S.mT S.k j))) := by
  rw [torusBond_nBond k Q hnk hjn hM b, torusBond_nBond k Q hnk hjn hM c,
    ← polK_translate S Q (hjn.trans hnk) Pc hcoeff]
  congr 2
  funext ν
  simp only [Pi.add_apply]
  push_cast
  ring

end RetainedSmallField
end CoreLean

end
