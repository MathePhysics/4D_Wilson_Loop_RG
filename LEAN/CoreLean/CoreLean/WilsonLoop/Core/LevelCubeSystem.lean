module

public import CoreLean.WilsonLoop.Core.ChainPairSetting
public import CoreLean.WilsonLoop.Core.LocDomainGrid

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
  `M = L^{e_M}` and the parameters `M₂ = L^{e_{M₂}}`, `R_j = L^{e_R(j)}` (Core `def:parameters`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelCubeSystem`: a cube system of the torus `𝕋_m`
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

The terms of order zero read only the grids `π_j` and the cells of the cube system, that is the
block size `M`.  The parameters `M₂` and `R_j` of `def:parameters` fix the grids `𝗋_j`, `𝗌_j`,
`𝗆_j` on which the fields of a step are tested and labelled (Core `sec:labels`; [WL]
`def:tube-parameters`); they enter the labels and the tests of the step, not the walk expansion.
`Scales.toCubeSystem` takes them as arguments, so that the values of a run can be given;
`levelCubeSystem` takes `R_j = 1` and `M₂ = M / L²`, which are not the values of the run.

## References

* Core, `def:parameters`, `sec:labels`, `def:grids`, `def:localisation`, `def:block-size`; [WL]
  `lem:infinite-volume`, `def:tube-parameters`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField

namespace Scales

/-- **The cube system of the scales `S` with the block size `M = L^{e_M}`** (Core,
`def:parameters`) and the parameters `M₂ = L^{e_{M₂}}`, `L² M₂ ≤ M`, and `R_j = L^{e_R(j)}`,
`R_{j+1} ≤ R_j ≤ L R_{j+1}`, with `M R_j a_j ≤ ℓ_𝕋`. -/
def toCubeSystem (S : Scales) (eM eM₂ : ℕ) (eR : ℕ → ℕ) (hM₂ : eM₂ + 2 ≤ eM)
    (hR_succ_le : ∀ j < S.k, eR (j + 1) ≤ eR j) (hR_le_succ : ∀ j < S.k, eR j ≤ eR (j + 1) + 1)
    (hfits : ∀ j ≤ S.k, eM + eR j + j ≤ S.mT + S.k) : CubeSystem where
  toScales := S
  eM := eM
  eM₂ := eM₂
  eR := eR
  eM₂_add_two_le := hM₂
  eR_succ_le := hR_succ_le
  eR_le_succ := hR_le_succ
  fits := hfits

variable (S : Scales) (eM eM₂ : ℕ) (eR : ℕ → ℕ) (hM₂ : eM₂ + 2 ≤ eM)
  (hR_succ_le : ∀ j < S.k, eR (j + 1) ≤ eR j) (hR_le_succ : ∀ j < S.k, eR j ≤ eR (j + 1) + 1)
  (hfits : ∀ j ≤ S.k, eM + eR j + j ≤ S.mT + S.k)

@[simp]
theorem toCubeSystem_toScales :
    (S.toCubeSystem eM eM₂ eR hM₂ hR_succ_le hR_le_succ hfits).toScales = S := rfl

@[simp]
theorem toCubeSystem_eM : (S.toCubeSystem eM eM₂ eR hM₂ hR_succ_le hR_le_succ hfits).eM = eM := rfl

@[simp]
theorem toCubeSystem_eM₂ :
    (S.toCubeSystem eM eM₂ eR hM₂ hR_succ_le hR_le_succ hfits).eM₂ = eM₂ := rfl

@[simp]
theorem toCubeSystem_eR : (S.toCubeSystem eM eM₂ eR hM₂ hR_succ_le hR_le_succ hfits).eR = eR := rfl

end Scales

namespace PairSettingNumbers

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {L : ℕ} {hG : G.LieInput}
  {P : DerivedConstants hG L} (A : PairSettingNumbers P)

/-- **A block size above the threshold is at least `L²`**: `L^m ≥ 2(27 + L) M_c > L` (Core
`def:block-size`, `eq:block-size`). -/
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

/-- **A cube system of the torus `𝕋_m` of the chain for the step `n + 1`** with the block size
`M = L^e` of the setting (`Scales.toCubeSystem`), for `e ≥ 2`; in the regime `e ≥ 2` holds once
the block size is above the threshold of the numbers (`two_le_of_blockThreshold_le`).  Only its
grids `π_j` and cells, that is the block size `M`, are meant: its parameters `R_j = 1` and
`M₂ = M / L²`, and so its grids `𝗋_j`, `𝗌_j`, `𝗆_j`, are not those of the run (Core `sec:labels`,
[WL] `def:tube-parameters`). -/
abbrev levelCubeSystem (n m : ℕ) (he : 2 ≤ P.e) : CubeSystem :=
  (P.chainScales n m).toCubeSystem P.e (P.e - 2) (fun _ ↦ 0) (by omega) (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ Nat.zero_le _) fun _ _ ↦ by
      have : P.e ≤ (P.chainScales n m).mT := Scales.le_mT_torusChain
      omega

variable {P} {n m j : ℕ} (hj : j ≤ n) (he : 2 ≤ P.e)

include hj in
/-- The level `j + 1` is a scale of the cube system. -/
theorem succ_le_levelCubeSystem_k : j + 1 ≤ (P.levelCubeSystem n m he).k := by
  simp only [Scales.toCubeSystem_toScales, Scales.torusChain_k]
  omega

variable (P n m) in
/-- **The grid `π_{j+1}` of the level `j + 1`**: the grid of the localisation cubes of side
`M a_{j+1}` of the cube system of the level. -/
abbrev levelPi : CubeGrid (P.chainScales n m).size :=
  (P.levelCubeSystem n m he).pi (j + 1) (succ_le_levelCubeSystem_k hj he)

/-- **The domains of `𝐃_{j+1}` of the level are the empty or connected unions of cubes of the grid
`π_{j+1}` of the cube system of the level** (Core, `def:localisation`(i), (iv); `isLocDomain_iff`
for the torus sequence of the level). -/
theorem isLocDomain_levelSeqDom_iff {X : Set (Tor (Lattices.ellT L (P.e + m + 1)))} :
    IsLocDomain (P.levelSeqDom n m j hj) (j + 1) X ↔
      ∃ F : Finset (P.levelPi n m hj he).Idx, (F = ∅ ∨ Cubes.IsConn F) ∧
        X = (P.chainScales n m).toTorus ((P.levelPi n m hj he).unionSites F) :=
  DomainSeq.isLocDomain_iff (succ_le_levelCubeSystem_k hj he)

/-- **The linear size of a domain of the level is the linear size of its cubes** in the grid
`π_{j+1}` of the cube system of the level (Core, `def:localisation`(iii)). -/
theorem linearSize_levelSeqDom {F : Finset (P.levelPi n m hj he).Idx}
    (hF : F = ∅ ∨ Cubes.IsConn F) :
    linearSize (P.levelSeqDom n m j hj) (j + 1)
        ((P.chainScales n m).toTorus ((P.levelPi n m hj he).unionSites F)) =
      (P.levelPi n m hj he).linSize F :=
  DomainSeq.linearSize_toTorus_unionSites (succ_le_levelCubeSystem_k hj he) hF

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
