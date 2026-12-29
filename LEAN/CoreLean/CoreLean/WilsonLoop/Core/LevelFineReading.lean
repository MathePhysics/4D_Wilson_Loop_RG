module

public import CoreLean.WilsonLoop.Core.FibreSymbolAdjoint
public import CoreLean.WilsonLoop.Core.HessianDefectVertexFamily
public import CoreLean.WilsonLoop.Core.LevelSecondOrderPairing

/-!
# Reading the fine fields at the initial sites of the bonds of a level

The map `A ↦ ((μ, y) ↦ A(μ, L^j y))` from the fields on the fine bonds to those on the
bonds of the level `j` (`levelFineReading`) commutes with the translations of `T^{(n+1)}` and has a
constant fibre symbol.  Its transpose extends a field of the level by zero, and the reading of the
extension is the field.  So a function of a field `w` on the bonds of the level is one of a field on
the fine bonds, along a linear map with a fibre symbol, for every `w = T c` with `T` linear.

## Main statements

* `blochFibre_funLeft_of_equiv`: the Bloch fibre of a reading along a map of the charts.
* `ZeroCouplingSetting.hasFibreSymbol_levelFineReading`,
  `ZeroCouplingSetting.isIntertwiningMap_levelFineReading`.
* `ZeroCouplingSetting.levelFineReading_adjoint_apply`: the reading of the extension.

## References

Supplement `S-sec:symbols` ("Cosets", "Symbols").
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The fibre of a reading along a map of the charts** (Supplement `S-sec:symbols`, "Cosets"): if
`f` carries the point `(h, d')` to the point `(h, τ d')`, the fibre of `u ↦ u ∘ f` is
`v ↦ v ∘ τ`. -/
theorem blochFibre_funLeft_of_equiv {k H X Y D D' V : Type*} [CommRing k] [AddCommGroup H]
    [AddAction H X] [AddAction H Y] [AddCommGroup V] [Module k V] {c : FundamentalChart H D X}
    {c' : FundamentalChart H D' Y} (χ : AddChar H k) {f : Y → X} {τ : D' → D}
    (hf : ∀ h d', f (c'.equiv (h, d')) = c.equiv (h, τ d')) :
    blochFibre c c' χ (LinearMap.funLeft k V f) = LinearMap.funLeft k V τ := by
  refine LinearMap.ext fun v ↦ funext fun d' ↦ ?_
  simp [blochFibre_apply, hf]

/-- The offset `L^j t` in the cell of the fine lattice of the initial site at the offset `t` in the
cell of the level `j`. -/
theorem exists_blockOffset_eq_mul {L n j : ℕ} (hL : Odd L) (hj : j ≤ n)
    (t : Fin (L ^ (n + 1 - j))) :
    ∃ s : Fin (L ^ (n + 1 - 0)), blockOffset (L ^ (n + 1 - 0)) s =
      ((L ^ j : ℕ) : ℤ) * blockOffset (L ^ (n + 1 - j)) t := by
  have ht := natAbs_blockOffset_le (hL.pow (n := n + 1 - j)) t
  obtain ⟨a, ha⟩ := hL.pow (n := n + 1 - j)
  obtain ⟨b, hb⟩ := hL.pow (n := n + 1 - 0)
  have hs : L ^ (n + 1 - 0) = L ^ j * L ^ (n + 1 - j) := by
    rw [← pow_add]; congr 1; omega
  have hj1 : 0 < L ^ j := pow_pos hL.pos j
  have hle : L ^ j * a ≤ b := by
    have h : 2 * (L ^ j * a) + L ^ j = 2 * b + 1 := by rw [← hb, hs, ha]; ring
    omega
  set z := ((L ^ j : ℕ) : ℤ) * blockOffset (L ^ (n + 1 - j)) t with hz
  have hza : z.natAbs ≤ b := by
    rw [hz, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hle
  refine ⟨⟨(z + b).toNat, by omega⟩, ?_⟩
  simp only [blockOffset]
  omega

namespace ZeroCouplingSetting

open GaugeGroup GridMaps MultiscaleAverages LatticePaths
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

variable (n m j) in
/-- **The fields on the fine bonds read at the initial sites of the bonds of the level `j`**
(`levelFineBond`). -/
def levelFineReading (hj : j ≤ n) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) :=
  LieSpace.funLeftL2 G.lieInput_of_compactSpace (P.levelFineBond n m j hj)

/-- The offset `L^j t` in the cell of the fine lattice. -/
def levelFineOffset (hj : j ≤ n) (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))) :=
  (d.1, fun i ↦ (exists_blockOffset_eq_mul P.odd_L hj (d.2 i)).choose)

/-- In the charts of the cells the initial site of a bond of the level is a fixed point of the same
cell. -/
theorem levelFineBond_levelBondChart_eq (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    P.levelFineBond n m j hj ((P.levelBondChart n m j hj).equiv (a, d)) =
      (P.towerBondChart n m 0 (Nat.zero_le _)).equiv (a, P.levelFineOffset hj d) := by
  have h0 : a = ofs a 0 := by funext i; simp [ofs]
  rw [P.levelFineBond_levelBondChart hj]
  simp only [towerBondChart, FundamentalChart.prodSnd_equiv_apply]
  refine Prod.ext rfl ?_
  conv_rhs => rw [h0]
  refine Eq.trans ?_ (P.towerChart_equiv_ofs (Nat.zero_le _) a 0 _).symm
  refine congrArg (ofs _) (funext fun i ↦ ?_)
  rw [Pi.zero_apply, mul_zero, zero_add]
  exact (exists_blockOffset_eq_mul P.odd_L hj (d.2 i)).choose_spec.symm

theorem levelFineBond_injective (hj : j ≤ n) : Function.Injective (P.levelFineBond n m j hj) := by
  have hL : 0 < L ^ j := pow_pos P.odd_L.pos j
  intro x y h
  obtain ⟨⟨a, d⟩, rfl⟩ := (P.levelBondChart n m j hj).equiv.surjective x
  obtain ⟨⟨a', d'⟩, rfl⟩ := (P.levelBondChart n m j hj).equiv.surjective y
  rw [levelFineBond_levelBondChart_eq, levelFineBond_levelBondChart_eq] at h
  obtain ⟨rfl, hd⟩ := Prod.ext_iff.1 ((Equiv.injective _) h)
  refine congrArg (fun d ↦ (P.levelBondChart n m j hj).equiv (a, d))
    (Prod.ext (Prod.ext_iff.1 hd).1 (funext fun i ↦ ?_))
  have h1 := (exists_blockOffset_eq_mul P.odd_L hj (d.2 i)).choose_spec
  have h2 := (exists_blockOffset_eq_mul P.odd_L hj (d'.2 i)).choose_spec
  have h3 : (exists_blockOffset_eq_mul P.odd_L hj (d.2 i)).choose =
    (exists_blockOffset_eq_mul P.odd_L hj (d'.2 i)).choose := congrFun (congrArg Prod.snd hd) i
  rw [h3, h2] at h1
  have h4 := mul_left_cancel₀ (by exact_mod_cast hL.ne') h1
  simp only [blockOffset] at h4
  exact Fin.ext (by omega)

/-- **The reading has a constant fibre symbol** (Supplement `S-sec:symbols`, "Symbols"). -/
theorem hasFibreSymbol_levelFineReading (hj : j ≤ n) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelFineSize n m j))) (P.levelFineReading n m j hj))
      fun _ ↦ LinearMap.funLeft ℂ 𝔤ᶜ (P.levelFineOffset hj) :=
  .of_forall fun m q ↦ by
    simp only [levelFineReading, extendHom_funLeftL2]
    exact blochFibre_funLeft_of_equiv _ (P.levelFineBond_levelBondChart_eq hj)

/-- **The reading commutes with the translations of `T^{(n+1)}`** (Supplement `S-sec:symbols`,
"Cosets"). -/
theorem isIntertwiningMap_levelFineReading (hj : j ≤ n) :
    (P.levelBondRep n m (.id _) 0).IsIntertwiningMap (P.levelFineBondRep n m j)
      (P.levelFineReading n m j hj) := by
  refine ⟨fun g f ↦ ?_⟩
  ext c : 1
  obtain ⟨⟨a, d⟩, rfl⟩ := (P.levelBondChart n m j hj).equiv.surjective c
  have h1 : (P.levelBondChart n m j hj).equiv (g.toAdd + a, d) =
      g.toAdd +ᵥ (P.levelBondChart n m j hj).equiv (a, d) :=
    ((P.levelBondChart n m j hj).vadd_equiv ..).symm
  have h2 : (P.towerBondChart n m 0 (Nat.zero_le _)).equiv (g.toAdd + a, P.levelFineOffset hj d) =
      g.toAdd +ᵥ (P.towerBondChart n m 0 (Nat.zero_le _)).equiv (a, P.levelFineOffset hj d) :=
    ((P.towerBondChart n m 0 (Nat.zero_le _)).vadd_equiv ..).symm
  change f.ofLp (g.toAdd +ᵥ P.levelFineBond n m j hj ((P.levelBondChart n m j hj).equiv (a, d))) =
    f.ofLp (P.levelFineBond n m j hj (g.toAdd +ᵥ (P.levelBondChart n m j hj).equiv (a, d)))
  rw [← h1, levelFineBond_levelBondChart_eq, levelFineBond_levelBondChart_eq, h2]

/-- **The reading of the extension by zero of a field of the level is the field.** -/
@[simp]
theorem levelFineReading_adjoint_apply (hj : j ≤ n)
    (w : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :
    P.levelFineReading n m j hj ((P.levelFineReading n m j hj).adjoint w) = w := by
  rw [levelFineReading, ← LieSpace.adjoint_extendL2 (P.levelFineBond_injective hj),
    LinearMap.adjoint_adjoint, LieSpace.adjoint_extendL2 (P.levelFineBond_injective hj)]
  ext c : 1
  exact LieSpace.ofLp_extendL2_apply_self (P.levelFineBond_injective hj) w c

end ZeroCouplingSetting

end CoreLean.WilsonLoop
