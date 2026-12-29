module

public import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
public import CoreLean.WilsonLoop.Core.BoxSymbolBounds
public import CoreLean.WilsonLoop.Core.CovariantDerivativeVertices
public import CoreLean.WilsonLoop.Core.HessianDifferenceBounds
public import CoreLean.WilsonLoop.Core.StencilOneLoopJet
public import CoreLean.WilsonLoop.Core.TowerChartAffine

/-!
# The covariant derivative to the first order in the background

For a background `e^{iS(B)}` of the fine lattice, `S(0) = 0`, with `r DS(0)` bounded in the norm of
the supremum, the change `r (D_{e^{iS(B)}} - D_1)` of the covariant derivative has the degree `0` to
the first order in `B`, uniformly in the level and in the torus (Supplement
`S-prop:current-terms`(d)).  With `r = L^j` these are the units of the level `j`; the norm of
`L^j D_1` is not bounded.

## Main statements

* `ZeroCouplingSetting.isCellDivision_towerSiteOffset`,
  `ZeroCouplingSetting.isCellDivision_towerBondOffset`: the cells of the tower.
* `ZeroCouplingSetting.isOneLoopJet_covariantDerivative_sub`.

## References

* Supplement `S-prop:current-terms`(d); Core `def:differences`.
-/

@[expose] public section

open Filter AddAction

noncomputable section

namespace CoreLean.WilsonLoop

open scoped LinearMap.ModuleTopology Topology

attribute [local instance] AddAction.prodSnd

namespace ZeroCouplingSetting

/-- **The positions of the sites of a level in a cell of the top lattice.** -/
theorem isCellDivision_towerSiteOffset {L : ℕ} (hL : Odd L) (n j : ℕ) :
    IsCellDivision (L ^ (n + 1 - j)) (towerSiteOffset L n j) fun _ ↦ () where
  pos := pow_pos hL.pos _
  exists_eq z _ := by
    choose q t h _ using fun μ ↦ exists_eq_mul_add_blockOffset (pow_pos hL.pos (n + 1 - j)) (z μ)
    exact ⟨q, t, h, rfl⟩
  two_mul_abs_le t μ := by
    have h := natAbs_blockOffset_le hL.pow (t μ)
    rw [towerSiteOffset_apply, Int.abs_eq_natAbs]
    omega
  eq_of_dvd t t' _ h := funext fun μ ↦ Fin.ext <| by
    have h := h μ
    rw [towerSiteOffset_apply, towerSiteOffset_apply, blockOffset, blockOffset,
      sub_sub_sub_cancel_right] at h
    have h1 := (t μ).2
    have h2 := (t' μ).2
    have h3 := Int.eq_zero_of_abs_lt_dvd h (by rw [abs_lt]; omega)
    omega

/-- **The positions of the bonds of a level in a cell of the top lattice.** -/
theorem isCellDivision_towerBondOffset {L : ℕ} (hL : Odd L) (n j : ℕ) :
    IsCellDivision (L ^ (n + 1 - j)) (towerBondOffset L n j) (towerBondComp L n j) where
  pos := pow_pos hL.pos _
  exists_eq z d := by
    obtain ⟨q, t, h, -⟩ := (isCellDivision_towerSiteOffset hL n j).exists_eq z ()
    exact ⟨q, (d.1, t), h, rfl⟩
  two_mul_abs_le b := (isCellDivision_towerSiteOffset hL n j).two_mul_abs_le b.2
  eq_of_dvd b b' hb h := Prod.ext (Prod.ext_iff.1 hb).1
    ((isCellDivision_towerSiteOffset hL n j).eq_of_dvd _ _ rfl h)

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

variable {n : ℕ}

variable (G) in
/-- The constant of the covariant derivative to the first order. -/
def covariantDerivativeJetConst : ℝ :=
  stencilJetConst 𝔤ᵣ 𝔤ᵣ 𝔤ᵣ (covariantDerivativeCoeff h𝔤) 1

/-- **The covariant derivative to the first order in the background** (Supplement
`S-prop:current-terms`(d); Core `def:differences`): the constant depends on `G` only. -/
theorem isOneLoopJet_covariantDerivative_sub
    {T : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)}
    {S : ∀ m, (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →
      Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤} {M : ℝ} {r : ℕ → ℝ}
    (hT : IsBoundedFieldMap atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ T M)
    (hS0 : ∀ m, S m 0 = 0) (hS : ∀ᶠ m in atTop, ∃ S', HasFDerivAt (S m) S' 0 ∧ r m • S' = T m) :
    IsOneLoopJet atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) 𝔤ᵣ 𝔤ᵣ
      (fun m ↦ P.levelSiteRep n m (.id _) 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
      (fun m _ B ↦ r m • (bareCovariantDerivativeFamily h𝔤 (K := P.levelSize n m 0) (S m B) -
        bareCovariantDerivativeFamily h𝔤 0)) 0 0 (covariantDerivativeJetConst G * M) := by
  have hb := isCellDivision_towerBondOffset P.odd_L n 0
  exact IsDecimatedBondLocalStencil.isOneLoopJet_smul_sub (ρ₀ := 1) (ρ := 1)
    (isCellDivision_towerSiteOffset P.odd_L n 0) hb hb (one_mul _) (one_mul _)
    (fun m ↦ P.towerChart_isAffineIntOver n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart_isAffineIntOver n m 0 (Nat.zero_le _))
    (fun m ↦ P.towerBondChart_isAffineIntOver n m 0 (Nat.zero_le _))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (fun r μ ↦ by exact_mod_cast abs_unitShift_le r μ) (fun _ _ ↦ by simp)
    (fun m ↦ isBondLocalStencil_bareCovariantDerivativeFamily h𝔤 (P.levelSize n m 0))
    (fun r d' d ↦ contDiffAt_covariantDerivativeCoeff h𝔤 r d' d) hT hS0 hS

end ZeroCouplingSetting

end CoreLean.WilsonLoop
