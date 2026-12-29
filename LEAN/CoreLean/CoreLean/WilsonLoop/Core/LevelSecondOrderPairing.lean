module

public import CoreLean.GridU3
public import CoreLean.WilsonLoop.Core.LevelPairingStencil
public import CoreLean.WilsonLoop.Core.LevelSecondOrder

/-!
# The second-order part of the averages paired with a field of the layer

Core `def:landau-operators`(iii): the operator `Δ^{(2)}` of a step is the symmetric operator with
`⟨A, Δ^{(2)} A⟩ = 2 ⟨𝖢^{(2)}(A, A), H^T J⟩`.  This file treats the pairing of `𝖢^{(2)}(V)` with a
free field `w` on the bonds of the layer, as an operator on the `1`-forms of the fine lattice:
`⟨S(V, w) A, A'⟩ = ⟨w, 𝖢^{(2)}(V)(A', A)⟩`.  Here `⟨·, ·⟩` is the product of `ℓ²` without weights:
the weight `a_j⁴` of the pairing of the Core on `Γ_j`, the factor `2` and the normalisation of the
trace are part of `w`, which is a multiple of `a_j⁴ H^T J` on `Γ_j`, and the operator `Δ^{(2)}` of
the Core is the sum of these operators over the levels `j`.  With the field `w` read from a field on
the fine bonds, and the configuration `V = e^{iz}`, it is one decimated bond-local stencil in the
pair `(z, w)` on all the large tori of the chain (`Core/LevelPairingStencil.lean`).

## Main definitions

* `ZeroCouplingSetting.levelSecondOrderPairing`: the operator `S(V, w)`.
* `ZeroCouplingSetting.levelFineBond`: the bond of the fine lattice at the initial site of a bond
  of a level.
* `ZeroCouplingSetting.levelSecondOrderFamily`: `(z, w) ↦ S(e^{iz}, w)`, for a field `(z, w)` on the
  fine bonds.

## Main statements

* `ZeroCouplingSetting.isLevelLocalBilinear_levelSecondOrderAt`: `𝖢^{(2)}(e^{iz})` is one local
  function on all the tori.

## References

Core `def:landau-operators`(ii)–(iii), `prop:relative-average-order`(i).  Supplement
`S-sec:symbols`, `S-eq:vertex-symbols`, `S-prop:current-terms`(d).
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths MultiscaleAverages
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

variable (n m j) in
/-- **The second-order part `𝖢^{(2)}(V)` of the averages of a level paired with a field `w` on the
bonds of the layer** (Core `def:landau-operators`(iii)), as an operator on the `1`-forms of the fine
lattice: `⟨S(V, w) A, A'⟩ = ⟨w, 𝖢^{(2)}(V)(A', A)⟩`. -/
def levelSecondOrderPairing (hj : j ≤ n) (V : Config N (P.levelSize n m 0)) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)) →ₗ[ℝ]
      Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :=
  (P.levelSecondOrderAt n m j hj V).pairingOperator

@[simp]
theorem inner_levelSecondOrderPairing (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
    (w : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j)))
    (A A' : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    ⟪P.levelSecondOrderPairing n m j hj V w A, A'⟫ =
      ⟪w, P.levelSecondOrderAt n m j hj V A' A⟫ :=
  LinearMap.inner_pairingOperator_left _ _ _ _

variable (n m j) in
/-- **The fine bond at the initial site of a bond of the level `j`**: `(μ, y) ↦ (μ, L^j y)`. -/
def levelFineBond (hj : j ≤ n) (c : Fin 4 × Site (P.levelFineSize n m j)) :
    Fin 4 × Site (P.levelSize n m 0) :=
  (c.1, upN (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
    ((Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)).symm c).2)

/-- The initial site of the bond at the displacement `v` from the centre of a cell of the level is
at the displacement `L^j v` from the centre of the cell of the fine lattice. -/
theorem levelFineBond_ofs (hj : j ≤ n) (a : Site ((P.chainScales n m).cellNum (n + 1))) (μ : Fin 4)
    (v : Fin 4 → ℤ) :
    P.levelFineBond n m j hj (μ, ofs (P.levelFineSiteHom n m j a) v) =
      (μ, ofs (P.towerTranslationHom n m 0 a) fun i ↦ ((L ^ j : ℕ) : ℤ) * v i) := by
  have ht := hj.trans n.le_succ
  have hL : 2 * (P.chainScales n m).blockRadius + 1 = L := by
    have := P.odd_L.pos
    obtain ⟨r, hr⟩ := P.odd_L
    change 2 * ((L - 1) / 2) + 1 = L
    omega
  have hu := upN_ofs (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k j
    (P.le_chainScales_k m ht) (P.towerTranslationHom n m j a) v
  rw [P.upN_towerTranslationHom ht, hL] at hu
  rw [← hu]
  refine Prod.ext rfl (congrArg (upN _ _ _ j) ?_)
  have h : Site.bondCastEquiv (P.levelSize_eq_L_mul_cellNum n m j hj)
      (μ, ofs (P.towerTranslationHom n m j a) v) = (μ, ofs (P.levelFineSiteHom n m j a) v) :=
    Prod.ext rfl ((Site.cast_ofs _ _ _).trans (by rw [P.cast_towerTranslationHom hj]))
  exact congrArg Prod.snd ((Equiv.symm_apply_eq _).2 h.symm)

/-- In the chart of the cells the initial site of a bond is at `L^j` times its offset from the
centre of the cell. -/
theorem levelFineBond_levelBondChart (hj : j ≤ n)
    (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (d : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    P.levelFineBond n m j hj ((P.levelBondChart n m j hj).equiv (a, d)) =
      (d.1, ofs (P.towerTranslationHom n m 0 a)
        fun i ↦ ((L ^ j : ℕ) : ℤ) * blockOffset (L ^ (n + 1 - j)) (d.2 i)) := by
  rw [P.levelBondChart_equiv_apply n m j hj a d]
  exact P.levelFineBond_ofs hj a d.1 _

/-- The initial sites of the bonds of a cell of the level are at bounded displacements from the
centre of the cell, the same for all the cells and all the tori. -/
theorem exists_levelFineBond_offset (n j : ℕ) (hj : j ≤ n) (R : ℕ) :
    ∃ (μ : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → Fin 4)
      (o : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → Fin 4 → ℤ),
      (∀ d ν, |o d ν| ≤ ((R + L ^ (n + 1 - 0) : ℕ) : ℤ)) ∧
        ∀ m a d, P.levelFineBond n m j hj ((P.levelBondChart n m j hj).equiv (a, d)) =
          (μ d, ofs (P.towerTranslationHom n m 0 a) (o d)) := by
  refine ⟨fun d ↦ d.1, fun d ν ↦ ((L ^ j : ℕ) : ℤ) * blockOffset (L ^ (n + 1 - j)) (d.2 ν),
    fun d ν ↦ ?_, fun m a d ↦ P.levelFineBond_levelBondChart hj a d⟩
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), Int.abs_eq_natAbs]
  have h := natAbs_blockOffset_le P.odd_L.pow (d.2 ν)
  have hp : L ^ j * L ^ (n + 1 - j) = L ^ (n + 1 - 0) := by
    rw [← pow_add]; congr 1; omega
  have : L ^ j * (blockOffset (L ^ (n + 1 - j)) (d.2 ν)).natAbs ≤ L ^ (n + 1 - 0) :=
    (Nat.mul_le_mul_left _ (by omega)).trans hp.le
  exact_mod_cast this.trans (Nat.le_add_left _ _)

variable (n m j) in
/-- **The operators `S(e^{iz}, w)` as a family in a field `(z, w)` on the fine bonds**: the
second-order part of the averages at the configuration `e^{iz}`, paired with the field `w` at the
initial sites of the bonds of the layer (Core `def:landau-operators`(iii)). -/
def levelSecondOrderFamily (hj : j ≤ n)
    (b : Fin 4 × Site (P.levelSize n m 0) →
      LieSpace G.lieInput_of_compactSpace × LieSpace G.lieInput_of_compactSpace) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) :=
  LinearMap.toContinuousLinearMap
    (P.levelSecondOrderPairing n m j hj (expField h𝔤 1 fun x ↦ (b x).1).toConfig
      (WithLp.toLp 2 fun c ↦ (b (P.levelFineBond n m j hj c)).2))

/-- The family `S(e^{iz}, w)` is that of the bilinear maps `𝖢^{(2)}(e^{iz})`. -/
theorem levelSecondOrderFamily_eq (hj : j ≤ n) :
    P.levelSecondOrderFamily n m j hj = levelPairingFamily (P.levelFineBond n m j hj)
      fun z ↦ P.levelSecondOrderAt n m j hj (expField h𝔤 1 z).toConfig :=
  rfl

/-- **The second-order part of the averages is one local function on all the tori** (Core
`def:landau-operators`(iii), `prop:relative-average-order`(i), Supplement `S-sec:symbols`). -/
theorem isLevelLocalBilinear_levelSecondOrderAt (n j : ℕ) (hj : j ≤ n) :
    P.IsLevelLocalBilinear n 0 (fun m ↦ P.levelBondChart n m j hj)
      (fun m ↦ P.levelFineBond n m j hj)
      (fun m z ↦ P.levelSecondOrderAt n m j hj (expField h𝔤 1 z).toConfig)
      (radL ((L - 1) / 2) j (L ^ (n + 1 - j))) where
  agree hm hm' _ _ _ _ _ _ _ _ hz h₁ h₂ d := P.levelSecondOrderAt_agree hj hm hm'
    (fun v hv μ ↦ by
      simp only [GField.toConfig_apply, expField_apply]
      rw [hz v hv μ]
      rfl) h₁ h₂ d
  exists_offset := P.exists_levelFineBond_offset n j hj _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
