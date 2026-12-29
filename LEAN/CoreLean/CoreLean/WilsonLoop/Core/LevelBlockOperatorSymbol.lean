module

public import CoreLean.WilsonLoop.Core.FibreSymbolBlockFormInverse
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol

/-!
# The symbol of the block operator of a level at `U = 1`

Supplement `S-sec:symbols` ("Symbols"), Core `eq:unit-form`: at `U = 1` the block operator
`(Q G_1 Q^*)⁻¹ - 𝖺` of the level `j` is, read on the bonds of `T^{(j)}` and in the units of the
levels, the operator `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the chain
(`ZeroCouplingSetting.levelBlockOperatorOne`,
`ZeroCouplingSetting.compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`).  It is
formed from the operators of the chain at `U = 1`, which commute with the translations of the top
lattice `T^{(n+1)}` and whose fibres are the symbols of kernels of finite range, and from the
inverses of operators whose symbols are invertible at every momentum; so its fibres on the cells
of `T^{(n+1)}` have a continuous periodic symbol (`exists_hasFibreSymbol_levelBlockOperatorOne`).

## Main statements

* `ZeroCouplingSetting.exists_hasFibreSymbol_levelBlockOperatorOne`: the fibres of the complex
  extension of `levelBlockOperatorOne` on the cells of `T^{(n+1)}` have a continuous symbol,
  periodic modulo `2πℤ⁴`, along the chain, which is positive definite after adding `L^{-2j}`: it is
  `(Q̃(p) Δ_𝖺(p)⁻¹ Q̃(p)^*)⁻¹ - L^{-2j}`.

## References

* Supplement `S-sec:symbols` ("The operators", "Symbols"), `S-lem:coercive-step`.
* Core `def:operators`, `eq:unit-form`, `thm:propagators`, `thm:landau-operators`(iii).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The block operator of the level `j` at `U = 1` has a continuous symbol along the chain**
(Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol"; Core `eq:unit-form`): for every
step `n + 1` and level `j ≤ n`, the fibres on the cells of `T^{(n+1)}` (`towerBondChart`) of the
complex extension of `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` (`levelBlockOperatorOne`) are, on the tori of
the chain of large side, a function `g(p)` of the momentum alone (`HasFibreSymbol`), continuous
and periodic on the whole torus, `p ≡ 0` included, and `g(p) + L^{-2j}` is positive definite at
every momentum (`RealForm.IsPosDef`): it is the symbol of `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹`, that is of
`(Q G_1 Q^*)⁻¹` in the units of the levels.

The symbol is `(Q̃(p) Δ_𝖺(p)⁻¹ Q̃(p)^*)⁻¹ - L^{-2j}`, with the inverse `RealForm.blockFormInverse`
formed from the symbols:
* the symbol `Δ_𝖺(p)` of `Δ_𝖺(1)` is continuous, periodic and positive definite at every momentum
  (`exists_hasFibreSymbol_levelDeltaAOne`), and the symbol `Q̃(p)` of the composite of the steps
  is continuous, periodic and onto at every momentum
  (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`), so `Q̃(p) Δ_𝖺(p)⁻¹ Q̃(p)^*` and its
  inverse are positive definite (`RealForm.IsPosDef.averageCovariance`,
  `RealForm.IsPosDef.blockFormInverse`) and the inverses are taken at units, continuously
  (`Continuous.realFormBlockFormInverse`);
* on every torus `Δ_𝖺(1)` is positive definite (`isPositive_levelDeltaAOne`,
  `isUnit_levelDeltaAOne`) and `Q̃` is onto (`surjective_seqComp_chainLevelStep_one`), so
  `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` is invertible (`LinearMap.IsPositive.isUnit_averageCovariance`),
  and so are the complex extensions (`RealForm.extend_averageCovariance`); the
  extensions commute with the translations of `T^{(n+1)}`
  (`isIntertwiningMap_translation_extend_levelDeltaAOne`), so the fibres of
  `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹` are formed from the symbols
  (`HasFibreSymbol.realFormBlockFormInverse`).

The statement needs no hypothesis on the setting: at `U = 1` the operators depend on `L` alone,
and the inverses exist on every torus by a kernel argument (`inner_levelDeltaAOne_pos`). -/
theorem exists_hasFibreSymbol_levelBlockOperatorOne (n j : ℕ) (hj : j ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin 4) →
        Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      Continuous g ∧ MomentumPeriodic g ∧
      (∀ p, (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).IsPosDef
        (g p + ((L : ℂ) ^ (2 * j))⁻¹ • 1)) ∧
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ P.towerBondChart n m j (by omega))
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.levelBlockOperatorOne n m j)) g := by
  set e₀ := LieSpace.realForm G.lieInput_of_compactSpace
  -- the symbols of `Δ_𝖺(1)`, positive definite, and of `Q̃`, onto at every momentum
  obtain ⟨g, hgc, hgp, hgpos, hg⟩ := P.exists_hasFibreSymbol_levelDeltaAOne n j (by omega)
  obtain ⟨q, hq, hqc, hqp, hqs⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j (by omega)
  refine ⟨fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).blockFormInverse
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (g p) (q p) -
      ((L : ℂ) ^ (2 * j))⁻¹ • 1,
    (hgc.realFormBlockFormInverse hqc fun p ↦
      ((hgpos p).averageCovariance (hqs p)).isUnit).sub continuous_const,
    fun ℓ hℓ p ↦ by simp only [hgp ℓ hℓ p, hqp ℓ hℓ p],
    fun p ↦ by simpa only [sub_add_cancel] using (hgpos p).blockFormInverse (hqs p), ?_⟩
  -- on the tori `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` is invertible, and the symbol of its inverse is formed from the
  -- symbols
  have hb := (hg.realFormBlockFormInverse e₀ e₀ hq
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne (by omega))
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one
      (by omega))
    (.of_forall fun m ↦ by
      rw [← RealForm.extend_averageCovariance, ← RealForm.extendAlgHom_apply]
      exact ((P.isPositive_levelDeltaAOne (m := m) (by omega)).isUnit_averageCovariance
        (P.isUnit_levelDeltaAOne (by omega))
        (P.surjective_seqComp_chainLevelStep_one m (by omega))).map _)).sub
    ((HasFibreSymbol.id _ _).smul ((L : ℂ) ^ (2 * j))⁻¹)
  refine hb.mono fun m hm q ↦ ?_
  beta_reduce
  rw [levelBlockOperatorOne, RealForm.extend_sub, RealForm.extend_smul, RealForm.extend_id,
    RealForm.extend_blockFormInverse (cellForm (Fin 4 × Site (P.levelSize n m 0))),
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  exact hm q

end ZeroCouplingSetting

end CoreLean.WilsonLoop
