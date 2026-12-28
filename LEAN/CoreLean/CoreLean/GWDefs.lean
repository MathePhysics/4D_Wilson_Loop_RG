module

public import CoreLean.GD28

@[expose] public section

/-! # The family of `lem:g-walks`

BALABAN_CORE.tex, proof of `lem:g-walks` (l. 9958–9988), on a wide Dirichlet domain `Ω_D`: the walks and the terms of the family of `G`,
assembled through `gw_seq` from the families of the factors. These are the scalar families of `sup_src_families`
(walks `supWalk`), the families of one cube (walks `cubeWalk` of the radius `0` or `2`), the family of the block
inverse (walks `sbiWalk`, terms `P_𝐁 ∘ sbiOp`), and the family of `G₀` (walks `cubeWalk` of the radius `0`).
* `sbiIT`, `sbiWT`, `sbiKT`, `gwsWd`, `gwsKd`, `gwsIdx`, `gwsW`, `gwsK`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SmallFieldDecay CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- `2 ≤ 2`, the radius of the families of `thm:walk-structure` used in the proofs of `lem:second-operator-walks` and
`lem:unit-second-entry` (a named proof, so that the families built in definitions and in proofs carry the same term). -/
theorem two_le_two_nat : (2 : ℕ) ≤ 2 := le_rfl

section

variable {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- **The indices of the family of `C`** (`ScalarBlockInverseWalksStatementT`). -/
abbrev sbiIT {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) : Type :=
  SbiIdx hD (supWalk hD RW) (supWalk hD RW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 2 hRW)
    (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le _)) (cubeWalk hD RW 0 (Nat.zero_le _))

/-- **The walks of the family of `C`** (`ScalarBlockInverseWalksStatementT`). -/
abbrev sbiWT {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  sbiWalk hD (ωA := supWalk hD RW) (ωG := supWalk hD RW) (ωQ := cubeWalk hD RW 0 (Nat.zero_le _))
    (ωZ1 := cubeWalk hD RW 2 hRW) (ωZ2 := cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le _))
    (cubeWalk hD RW 0 (Nat.zero_le _))

/-- **The terms of the family of `C`** (`ScalarBlockInverseWalksStatementT`). -/
abbrev sbiKT {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] (RW : ℕ) (hRW : 2 ≤ RW) :=
  sbiOp hG hme heM hD (ωA := supWalk hD RW) (ωG := supWalk hD RW) (ωQ := cubeWalk hD RW 0 (Nat.zero_le _))
    (ωZ1 := cubeWalk hD RW 2 hRW) (ωZ2 := cubeWalk hD RW 2 hRW) (ωE := cubeWalk hD RW 0 (Nat.zero_le _))
    (ωI := cubeWalk hD RW 0 (Nat.zero_le _)) (supKA hme heM hD) (supKG hme heM hD)

end

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]
variable (G : GaugeGroup N) (hG : G.LieInput) (RW : ℕ) (hRW : 2 ≤ RW)

/-- The walks of the families of the four directions in the family of `G`. -/
abbrev gwsWd :=
  psWd hD RW (fun _ : Fin 4 => supWalk hD RW) (cubeWalk hD RW 2 hRW) (sbiWT hD RW hRW) (supWalk hD RW)
    (cubeWalk hD RW 0 (Nat.zero_le RW)) (fun _ : Fin 4 => cubeWalk hD RW 2 hRW) (cubeWalk hD RW 0 (Nat.zero_le RW))
    (supWalk hD RW) (cubeWalk hD RW 2 hRW) (cubeWalk hD RW 2 hRW) (supWalk hD RW) (cubeWalk hD RW 0 (Nat.zero_le RW))
    (fun _ : Fin 4 => cubeWalk hD RW 2 hRW) (cubeWalk hD RW 2 hRW) (fun _ : Fin 4 => supWalk hD RW)
    (cubeWalk hD RW 0 (Nat.zero_le RW)) (fun _ : Fin 4 => cubeWalk hD RW 2 hRW)

/-- The terms of the families of the four directions in the family of `G`. -/
abbrev gwsKd :=
  psKd hme heM hD G hG RW (ωDk := fun _ : Fin 4 => supWalk hD RW) (ωZP := cubeWalk hD RW 2 hRW)
    (ωC := sbiWT hD RW hRW) (ωW := supWalk hD RW) (ωGG := cubeWalk hD RW 0 (Nat.zero_le RW))
    (ωA := fun _ : Fin 4 => cubeWalk hD RW 2 hRW) (ωRho := cubeWalk hD RW 0 (Nat.zero_le RW)) (ωGa := supWalk hD RW)
    (ωZR := cubeWalk hD RW 2 hRW) (ωZR2 := cubeWalk hD RW 2 hRW) (ωPG := supWalk hD RW)
    (ωQ1 := cubeWalk hD RW 0 (Nat.zero_le RW)) (ωB := fun _ : Fin 4 => cubeWalk hD RW 2 hRW)
    (ωZU := cubeWalk hD RW 2 hRW) (ωE := fun _ : Fin 4 => supWalk hD RW) (ωI := cubeWalk hD RW 0 (Nat.zero_le RW))
    (ωT := fun _ : Fin 4 => cubeWalk hD RW 2 hRW) (YhD hD)
    (fun κ j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ false j Φ))
    (fun ι Φ => (PB S N).comp (sbiKT hG hme heM hD RW hRW ι Φ))
    (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKA hme heM hD j Φ)) (supKG hme heM hD)
    (fun j Φ => ((1 : ℂ) • piL hG S).comp (supKG hme heM hD j Φ))
    (fun κ j Φ => ((((SequenceAverages.a0 S : ℝ) : ℂ)) • piL hG S).comp (supKD hme heM hD κ true j Φ))

/-- **The index set of the family of `G`**: the cubes of the family of `G₀`, and the products of `G₀` with the chains
of the family of `R`. -/
abbrev gwsIdx :=
  {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} ⊕
    ProdIdx (cubeWalk hD RW 0 (Nat.zero_le RW)) (gwChainW (rgW (hD' := hD) (RW := RW) (gwsWd hD RW hRW)
      (cubeWalk hD RW 0 (Nat.zero_le RW)) (cubeWalk hD RW 2 hRW)))

/-- **The walks of the family of `G`.** -/
abbrev gwsW : gwsIdx hD RW hRW → RWalk hD RW :=
  godW hD (cubeWalk hD RW 0 (Nat.zero_le RW)) (gwsWd hD RW hRW) (cubeWalk hD RW 0 (Nat.zero_le RW))
    (cubeWalk hD RW 2 hRW)

/-- **The terms of the family of `G`.** -/
abbrev gwsK :=
  godK hme heM hD hG (ω0 := cubeWalk hD RW 0 (Nat.zero_le RW)) (ωd := gwsWd hD RW hRW)
    (ωK := cubeWalk hD RW 0 (Nat.zero_le RW)) (ωC := cubeWalk hD RW 2 hRW)
    (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
      oneCubeG hD (fun q _ U => gwF hM hR hme heM hD hG U q) q.1 Φ)
    (gwsKd hme heM hD G hG RW hRW)

end WalkFamilies
end CoreLean

end
