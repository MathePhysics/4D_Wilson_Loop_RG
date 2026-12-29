module

public import CoreLean.WilsonLoop.Core.FibreSymbolSeqComp
public import CoreLean.WilsonLoop.Core.LevelSpreadSymbol
public import CoreLean.WilsonLoop.Core.OneLoopCosets
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormTopology

/-!
# The symbol of the averages of the levels at `U = 1`

Supplement `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`: at `U = 1` the `j`-fold average
`Q_j(1) = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the chain (`seqComp` of `chainLevelStep`) commutes with the
translations of the top lattice, and so does its transpose; their fibres at the plane waves, read
on the cells of `T^{(n+1)}`, do not depend on the torus.  The symbol of `Q_j(1)` is the composite
`q(p) = σ_{j-1}(p) ⋯ σ_0(p)` of the symbols of the steps
(`exists_hasFibreSymbol_chainLevelStep_one`, `HasFibreSymbol.comp`), a continuous and periodic
function of the momentum (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`); that of `Q_j(1)ᵀ`
is its adjoint (`HasFibreSymbol.adjoint`).

The symbol `q(p)` is onto at every momentum, since those of the steps are: the spread
`chainLevelSpread` (`Core/LevelSpreadSymbol.lean`) is a right inverse of the step with a
continuous periodic symbol (`exists_rightInverse_chainLevelStep_one`), so that symbol is a right
inverse of that of the step (`HasFibreSymbol.surjective_of_comp_eq_id`,
`surjective_of_hasFibreSymbol_chainLevelStep_one`).  A continuous periodic symbol of `Q_j(1)` is
unique (`HasFibreSymbol.unique`), so every such symbol is onto
(`surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one`).

## Main statements

* `ZeroCouplingSetting.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one`: the
  complex extension of `Q_j(1)` commutes with the translations of `T^{(n+1)}`.
* `ZeroCouplingSetting.exists_rightInverse_chainLevelStep_one`: a step has a right
  inverse commuting with the translations, with a continuous periodic symbol.
* `ZeroCouplingSetting.surjective_of_hasFibreSymbol_chainLevelStep_one`: so a continuous periodic
  symbol of a step is onto at every momentum.
* `ZeroCouplingSetting.exists_hasFibreSymbol_seqComp_chainLevelStep_one`: `Q_j(1)` has a
  continuous periodic symbol along the chain, onto at every momentum.
* `ZeroCouplingSetting.surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one`: every continuous
  periodic symbol of `Q_j(1)` is onto at every momentum.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
* Core `prop:momentum-space`(i).
-/

@[expose] public section

open Filter Representation AddAction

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

/-! ### The averages commute with the translations -/

section Translations

variable {n m : ℕ}

/-- **`Q_j(1)` commutes with the translations of `T^{(n+1)}`**, `j ≤ n + 1`: the composite of
steps which do (`isIntertwiningMap_chainLevelStep_one`, `isIntertwiningMap_seqComp`). -/
theorem isIntertwiningMap_seqComp_chainLevelStep_one {j : ℕ} (hj : j ≤ n + 1) :
    (P.levelBondRep n m (AddMonoidHom.id _) 0).IsIntertwiningMap
      (P.levelBondRep n m (AddMonoidHom.id _) j) (seqComp (P.chainLevelStep n m 1) j) :=
  isIntertwiningMap_seqComp (ρ := fun i ↦ P.levelBondRep n m (AddMonoidHom.id _) i)
    fun _ _ ↦ P.isIntertwiningMap_chainLevelStep_one _ (by omega)

/-- **The complex extension of `Q_j(1)` commutes with the translations of `T^{(n+1)}`**
(`isIntertwiningMap_seqComp_chainLevelStep_one`). -/
theorem isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one {j : ℕ}
    (hj : j ≤ n + 1) :
    (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m 0))).IsIntertwiningMap
      (translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j)) :=
  (P.isIntertwiningMap_seqComp_chainLevelStep_one hj).extendHom_translationL2 _ _

end Translations

/-! ### The symbol of the averages -/

/-- **The step `Q̃_j(1)` has a right inverse with a symbol** (Supplement `S-eq:linear-setting`,
"`Q` is onto", read on the symbols; `S-sec:symbols`, "Symbols" and "Cosets"): for `j ≤ n`, on
every torus of the chain the complex extension of `Q̃_j(1)` has a right inverse `R_m`, which
eventually commutes with the translations of `T^{(n+1)}` and has a continuous symbol `r`, periodic
modulo `2πℤ^4`, from the cells of the bonds of the level `j + 1` to those of the level `j`.

`R_m` is the complex extension of the spread, the compression of the face spread
(`complexChainLevelSpread`, `complexChainLevelStep_one_comp_complexChainLevelSpread`), which
commutes with the translations (`isIntertwiningMap_translation_complexChainLevelSpread`); its
transpose is a stencil followed by a decimation, with a finitely supported limit kernel, so it has
the symbol `r(p) = σ(p)^*` for the symbol `σ` of a kernel of finite range
(`exists_hasFibreSymbol_chainLevelSpread`), continuous (`continuous_kernelSymbol`,
`RealForm.continuous_adjoint`) and periodic (`kernelSymbol_add_of_mem_cubicLattice`). -/
theorem exists_rightInverse_chainLevelStep_one (n j : ℕ) (hj : j ≤ n) :
    ∃ (R : ∀ m, (Fin 4 × Site (P.levelSize n m (j + 1)) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × Site (P.levelSize n m j) → 𝔤ᶜ))
      (r : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ) →ₗ[ℂ]
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
        (fun m ↦ P.towerBondChart n m j (by omega)) R r ∧
      (∀ᶠ m in atTop, (translation ℂ 𝔤ᶜ (Fin 4 → ZMod ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site (P.levelSize n m (j + 1)))).IsIntertwiningMap
        (translation ℂ 𝔤ᶜ (Fin 4 → ZMod ((P.chainScales n m).cellNum (n + 1)))
          (Fin 4 × Site (P.levelSize n m j))) (R m)) ∧
      (∀ m, P.complexChainLevelStep n m 1 j ∘ₗ R m = LinearMap.id) ∧
      Continuous r ∧ ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, r (p + ℓ) = r p := by
  obtain ⟨S, κ, -, h⟩ := P.exists_hasFibreSymbol_chainLevelSpread n j hj
  exact ⟨_, _, h, .of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelSpread hj,
    fun m ↦ P.complexChainLevelStep_one_comp_complexChainLevelSpread m hj,
    (RealForm.continuous_adjoint _ _).comp (continuous_kernelSymbol S κ),
    fun ℓ hℓ p ↦ by simp only [kernelSymbol_add_of_mem_cubicLattice S κ p hℓ]⟩

/-- **The symbol of a step is onto at every momentum** (Supplement `S-eq:linear-setting`, "`Q` is
onto", read on the symbols): a continuous symbol `σ` of the step `Q̃_j(1)`, `j ≤ n`, along the
chain, periodic modulo `2πℤ^4`, is onto at every `p`.  The step has a right inverse with a
continuous periodic symbol `r` (`exists_rightInverse_chainLevelStep_one`), so `σ(p) r(p) = 1`
(`HasFibreSymbol.surjective_of_comp_eq_id`). -/
theorem surjective_of_hasFibreSymbol_chainLevelStep_one (n j : ℕ) (hj : j ≤ n)
    {σ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ)}
    (hσ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
      (fun m ↦ P.towerBondChart n m (j + 1) (by omega)) (fun m ↦ P.complexChainLevelStep n m 1 j)
      σ)
    (hc : Continuous σ)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, σ (p + ℓ) = σ p)
    (p : EuclideanSpace ℝ (Fin 4)) : Function.Surjective (σ p) := by
  obtain ⟨R, r, hr, hRi, hTR, hrc, hrp⟩ := P.exists_rightInverse_chainLevelStep_one n j hj
  exact hσ.surjective_of_comp_eq_id (P.tendsto_chainScales_cellNum n (n + 1)) hr hRi
    (.of_forall hTR) hc hrc hper hrp p

/-- **The `j`-fold average `Q_j(1)` has a symbol along the chain** (Supplement `S-sec:symbols`,
"Symbols": at `U = 1` the fibre of each operator is its infinite-volume symbol), for every
`j ≤ n + 1`: the fibres of its complex extension at the plane waves, from the cells of the bonds
of the fine lattice to those of the level `j`, are eventually `q(p)` at the momenta, with `q`
continuous and periodic modulo `2πℤ^4`, and onto at every momentum.  It is the composite of the
symbols of the steps (`exists_hasFibreSymbol_chainLevelStep_one`, `exists_hasFibreSymbol_seqComp`),
which are onto (`surjective_of_hasFibreSymbol_chainLevelStep_one`). -/
theorem exists_hasFibreSymbol_seqComp_chainLevelStep_one (n : ℕ) :
    ∀ (j : ℕ) (hj : j ≤ n + 1), ∃ q : EuclideanSpace ℝ (Fin 4) →
        (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
          (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m j hj)
        (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
          (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j))
        q ∧
      Continuous q ∧ (∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p) ∧
      ∀ p, Function.Surjective (q p) := by
  intro j hj
  choose S κ _ h using fun i (hi : i < n + 1) ↦
    P.exists_hasFibreSymbol_chainLevelStep_one n i (Nat.le_of_lt_succ hi)
  have hσc (i hi) := continuous_kernelSymbol (V := 𝔤ᶜ) (W := 𝔤ᶜ) (S i hi) (κ i hi)
  have hσp (i hi) (ℓ) (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) (p) :=
    kernelSymbol_add_of_mem_cubicLattice (S i hi) (κ i hi) p hℓ
  have hT : ∀ᶠ m in atTop, ∀ i < n + 1,
      (P.levelBondRep n m (AddMonoidHom.id _) i).IsIntertwiningMap
        (P.levelBondRep n m (AddMonoidHom.id _) (i + 1)) (P.chainLevelStep n m 1 i) :=
    .of_forall fun _ i hi ↦ P.isIntertwiningMap_chainLevelStep_one _ (Nat.le_of_lt_succ hi)
  obtain ⟨q, hq, hc, hper, hsurj⟩ := exists_hasFibreSymbol_seqComp
    (LieSpace.realForm G.lieInput_of_compactSpace) (T := fun m i ↦ P.chainLevelStep n m 1 i)
    (c := fun m i hi ↦ P.towerBondChart n m i hi) hT
    (fun i hi ↦ kernelSymbol (S i hi) (κ i hi)) h hσc hσp j hj
  exact ⟨q, hq, hc, hper, hsurj fun i hi ↦ P.surjective_of_hasFibreSymbol_chainLevelStep_one n i
    (Nat.le_of_lt_succ hi) (h i hi) (hσc i hi) (hσp i hi)⟩

/-- **The symbol of `Q_j(1)` is onto at every momentum** (Supplement `S-eq:linear-setting`, "`Q` is
onto", read on the symbols): a continuous symbol `q` of `Q_j(1)` along the chain, periodic modulo
`2πℤ^4`, is onto at every `p`.  The fibres fix a symbol only at the momenta of the tori, in the
zone `[-π, π]^4`; these are dense there as the tori grow (`tendsto_chainScales_cellNum`), so
continuity and periodicity pin `q` down everywhere (`HasFibreSymbol.unique`): it is the composite
of the symbols of the steps, which is onto (`exists_hasFibreSymbol_seqComp_chainLevelStep_one`).
Without the periodicity the statement fails: a continuous `q` may vanish far outside the zone. -/
theorem surjective_of_hasFibreSymbol_seqComp_chainLevelStep_one (n j : ℕ) (hj : j ≤ n + 1)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2).extendHom
        (RealForm.piLp (fun _ ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2)
        (seqComp (P.chainLevelStep n m 1) j)) q)
    (hc : Continuous q)
    (hper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p)
    (p : EuclideanSpace ℝ (Fin 4)) : Function.Surjective (q p) := by
  obtain ⟨q₀, hq₀, hc₀, hper₀, hsurj₀⟩ := P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n j hj
  rw [hq.unique (P.tendsto_chainScales_cellNum n (n + 1)) hq₀ hc hc₀ hper hper₀]
  exact hsurj₀ p

end ZeroCouplingSetting

end CoreLean.WilsonLoop
