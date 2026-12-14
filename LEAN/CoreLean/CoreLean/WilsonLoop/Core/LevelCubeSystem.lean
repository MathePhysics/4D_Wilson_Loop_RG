import CoreLean.WilsonLoop.Core.ChainPairSetting
import CoreLean.WilsonLoop.Core.LocDomainGrid

/-!
# The cube system of a level of the chain, and its domains

The terms of the family of order zero of a step (Core `lem:pair-terms`, `eq:jacobian-polymer`,
`Continuum Limit Drafts/BALABAN_CORE.tex`; Supplement `S-lem:zero-order-family`) are formed on a
cube system (`CubeSystem`, Core `def:parameters`): the scales of the torus with the block size
`M = L^{e_M}` and its grids `π_j`.  The levels of the chain of [WL] `lem:infinite-volume` are
stated on upstream's sequences of domains `P.levelSeqDom n m j` (`ZeroCouplingSetting`), with the
block size `L^e` of the setting.  This file gives the cube system of the scales of a torus of the
chain with that block size, and reads the domains `𝐃_{j+1}` of the level and their linear sizes
on its grid `π_{j+1}` (`DomainSeq.isLocDomain_iff`, `DomainSeq.linearSize_toTorus_unionSites`).

## Main definitions

* `CoreLean.WilsonLoop.Scales.toCubeSystem`: the cube system of a `Scales` with the block size
  `M = L^{e_M}`, `2 ≤ e_M ≤ m_𝕋`, and the grids of the parameters `𝗋_j = π_j`, `M₂ = M / L²`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelCubeSystem`: the cube system of the torus `𝕋_m`
  of the chain for the step `n + 1`, with the block size `L^e` of the setting;
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelPi`, its grid `π_{j+1}`.

## Main statements

* `CoreLean.WilsonLoop.PairSettingNumbers.two_le_of_blockThreshold_le`: a block size above the
  threshold of the numbers is at least `L²`, so the cube system of the level exists.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.isLocDomain_levelSeqDom_iff`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.linearSize_levelSeqDom`: the domains of `𝐃_{j+1}` of
  the level are the empty or connected unions of cubes of `π_{j+1}` of the cube system, with the
  linear size `CubeGrid.linSize`.

## Implementation notes

The terms of order zero read only the grids `π_j` and the cells of the cube system; the grids of
the parameters (`M₂`, `R_j` of `def:parameters`) enter the walk expansion, whose setting carries
its own parameter grids (`DeterminantSetting`).  `Scales.toCubeSystem` takes the smallest
choice, `R_j = 1` and `M₂ = M / L²`.

## References

* Core, `def:parameters`, `def:grids`, `def:localisation`, `def:block-size`; [WL]
  `lem:infinite-volume`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

namespace Scales

/-- **The cube system of the scales `S` with the block size `M = L^{e_M}`** (Core,
`def:parameters`), `2 ≤ e_M ≤ m_𝕋`, with the grids of the parameters `𝗋_j = π_j` (`R_j = 1`) and
`M₂ = M / L²`. -/
def toCubeSystem (S : Scales) (eM : ℕ) (h2 : 2 ≤ eM) (hle : eM ≤ S.mT) : CubeSystem where
  toScales := S
  eM := eM
  eM₂ := eM - 2
  eR _ := 0
  eM₂_add_two_le := by omega
  eR_succ_le _ _ := le_rfl
  eR_le_succ _ _ := Nat.zero_le _
  fits _ _ := by omega

variable (S : Scales) (eM : ℕ) (h2 : 2 ≤ eM) (hle : eM ≤ S.mT)

@[simp]
theorem toCubeSystem_toScales : (S.toCubeSystem eM h2 hle).toScales = S := rfl

@[simp]
theorem toCubeSystem_eM : (S.toCubeSystem eM h2 hle).eM = eM := rfl

@[simp]
theorem toCubeSystem_eM₂ : (S.toCubeSystem eM h2 hle).eM₂ = eM - 2 := rfl

@[simp]
theorem toCubeSystem_eR (j : ℕ) : (S.toCubeSystem eM h2 hle).eR j = 0 := rfl

end Scales

namespace PairSettingNumbers

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {L : ℕ} {hG : G.LieInput}
  {P : DerivedConstants hG L} (A : PairSettingNumbers P)

/-- **A block size above the threshold is at least `L²`**: `L^m ≥ 2(27 + L) M_c > L`. -/
theorem two_le_of_blockThreshold_le {m : ℕ} (h : A.blockThreshold ≤ L ^ m) : 2 ≤ m := by
  have hL := A.one_lt_L
  refine (Nat.pow_lt_pow_iff_right hL).1 (lt_of_lt_of_le ?_
    (A.two_mul_pow_mc_le_blockThreshold.trans h))
  have := Nat.one_le_pow A.mc L (by omega)
  rw [pow_one]
  nlinarith

end PairSettingNumbers

namespace ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The cube system of the torus `𝕋_m` of the chain for the step `n + 1`** with the block size
`M = L^e` of the setting (`Scales.toCubeSystem`), for `e ≥ 2`; in the regime `e ≥ 2` holds once
the block size is above the threshold of the numbers (`two_le_of_blockThreshold_le`). -/
abbrev levelCubeSystem (n m : ℕ) (he : 2 ≤ P.e) : CubeSystem :=
  (P.chainScales n m).toCubeSystem P.e he Scales.le_mT_torusChain

variable {P} {n m j : ℕ} (hj : j ≤ n) (he : 2 ≤ P.e)

include hj in
/-- The level `j + 1` is a scale of the cube system. -/
theorem succ_le_k_levelCubeSystem : j + 1 ≤ (P.levelCubeSystem n m he).k := by
  simp only [Scales.toCubeSystem_toScales, Scales.torusChain_k]
  omega

variable (P) in
/-- **The grid `π_{j+1}` of the level `j + 1`**: the grid of the localisation cubes of side
`M a_{j+1}` of the cube system of the level. -/
abbrev levelPi : CubeGrid (P.chainScales n m).size :=
  (P.levelCubeSystem n m he).pi (j + 1) (succ_le_k_levelCubeSystem hj he)

/-- **The domains of `𝐃_{j+1}` of the level are the empty or connected unions of cubes of the grid
`π_{j+1}` of the cube system of the level** (Core, `def:localisation`(i), (iv); `isLocDomain_iff`
for the torus sequence of the level). -/
theorem isLocDomain_levelSeqDom_iff {X : Set (Tor (Lattices.ellT L (P.e + m + 1)))} :
    IsLocDomain (P.levelSeqDom n m j hj) (j + 1) X ↔
      ∃ F : Finset (P.levelPi hj he).Idx, (F = ∅ ∨ Cubes.IsConn F) ∧
        X = (P.chainScales n m).toTorus ((P.levelPi hj he).unionSites F) :=
  DomainSeq.isLocDomain_iff (succ_le_k_levelCubeSystem hj he)

/-- **The linear size of a domain of the level is the linear size of its cubes** in the grid
`π_{j+1}` of the cube system of the level (Core, `def:localisation`(iii)). -/
theorem linearSize_levelSeqDom {F : Finset (P.levelPi hj he).Idx} (hF : Cubes.IsConn F) :
    linearSize (P.levelSeqDom n m j hj) (j + 1)
        ((P.chainScales n m).toTorus ((P.levelPi hj he).unionSites F)) =
      (P.levelPi hj he).linSize F :=
  DomainSeq.linearSize_toTorus_unionSites (succ_le_k_levelCubeSystem hj he) hF

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
