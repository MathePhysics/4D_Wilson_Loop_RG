module

public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockFinrank

/-!
# The dimensions of the blocks of the cosets `ℤp` of the levels

Supplement `S-prop:one-loop-window`, Step 2, bounds the polarisation of the block of the cosets
`ℤp₀` by its dimension, and counts that dimension by the fibres: "its fibres are the points of
`ℤp₀` modulo `2π`, whose number does not depend on `m`".  This file proves the count.

The translations of the top lattice `T^{(n+1)}` act on the bonds `𝖼(𝕋)` of the level `j + 1` and
on its star bonds `𝖻^*(𝕋)` through the centres of the cells (`levelTranslationHom`), an injective
homomorphism (`levelTranslationHom_injective`), so that they act freely
(`CoordinateSets.stabilizer_coarse_eq_bot`, `CoordinateSets.stabilizer_starBonds_eq_bot`).  The
real Bloch block of the coset `ℤψ₀` then has the dimension `|ℤψ₀| · |X| · dim 𝔤 / |T^{(n+1)}|`
(`Representation.finrank_blochBlock_translationL2_blochPair_zero_mul_card`), `X` the bonds of
the level, and `|X| / |T^{(n+1)}|` is at most `4 L^{4(n + 1)}`, since the side of the level is
`L^{n-j}` times that of `T^{(n+1)}` (`Scales.L_pow_sub_mul_cellNum`).

## Main statements

* `CoordinateSets.card_coarse_le`, `CoordinateSets.card_starBonds_le`: the bonds of the sets of
  coordinates are at most those of their lattices.
* `CoordinateSets.finrank_blochBlock_coarseRep_blochPair_zero_mul_card`,
  `CoordinateSets.finrank_blochBlock_starRep_blochPair_zero_mul_card`: the dimensions of the
  blocks of the coset `ℤψ₀` for an injective homomorphism of the translations;
  `CoordinateSets.finrank_blochBlock_starRep_mul_card`: those of all the blocks on the star bonds.
* `ZeroCouplingSetting.exists_finrank_levelBlock_le`: the blocks of the cosets `ℤp` of the levels
  have dimension at most a constant times the number of the fibres.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Finset Module Representation

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace CoordinateSets

variable {L m : ℕ} [NeZero m] (S : CoordinateSets L m)

/-- The bonds `𝖼'` of the block lattice are at most the `4m⁴` bonds of `T'`. -/
theorem card_coarse_le : #S.coarse ≤ 4 * m ^ 4 :=
  (card_le_univ _).trans_eq (by simp [Fintype.card_prod])

omit [NeZero m] in
/-- The star bonds `𝖻^*` are at most the `4(Lm)⁴` bonds of the fine lattice. -/
theorem card_starBonds_le [NeZero (L * m)] : #S.starBonds ≤ 4 * (L * m) ^ 4 :=
  (card_le_univ _).trans_eq (by simp [Fintype.card_prod])

variable {S} (hS : S.IsTranslationInvariant) {H : Type*} [AddCommGroup H] [Fintype H]
  {φ : H →+ Site m} (hφ : Function.Injective φ) {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (ψ₀ : AddChar H ℂ)

include hφ

/-- **The dimension of the block of the coset `ℤψ₀` on the bonds `𝖼'`**, for translations which
act through an injective homomorphism: `dim X_{ℤψ₀} · |H| = |ℤψ₀| · |𝖼'| · dim E`. -/
theorem finrank_blochBlock_coarseRep_blochPair_zero_mul_card :
    finrank ℝ ((S.coarseRep hS φ E).blochBlock ψ₀ (ψ₀.blochPair 0)) * Nat.card H =
      Nat.card (AddSubgroup.zmultiples ψ₀) * #S.coarse * finrank ℝ E := by
  let := S.coarseAddAction hS φ
  rw [← Nat.card_eq_finsetCard]
  exact finrank_blochBlock_translationL2_blochPair_zero_mul_card
    (S.stabilizer_coarse_eq_bot hS φ hφ) ψ₀

/-- **The dimension of a block on the star bonds `𝖻^*`**, for translations which act through an
injective homomorphism: `dim X_O · |H| = |O ∪ (-O)| · |𝖻^*| · dim E`. -/
theorem finrank_blochBlock_starRep_mul_card (hL : 0 < L)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    finrank ℝ ((S.starRep hS φ E).blochBlock ψ₀ O) * Nat.card H =
      #{χ | ψ₀.blochPair χ = O} * #S.starBonds * finrank ℝ E := by
  let := S.starAddAction hS φ
  rw [← Nat.card_eq_finsetCard S.starBonds]
  exact finrank_blochBlock_translationL2_mul_card (S.stabilizer_starBonds_eq_bot hS φ hL hφ) ψ₀ O

/-- **The dimension of the block of the coset `ℤψ₀` on the star bonds `𝖻^*`**, for translations
which act through an injective homomorphism: `dim X_{ℤψ₀} · |H| = |ℤψ₀| · |𝖻^*| · dim E`. -/
theorem finrank_blochBlock_starRep_blochPair_zero_mul_card (hL : 0 < L) :
    finrank ℝ ((S.starRep hS φ E).blochBlock ψ₀ (ψ₀.blochPair 0)) * Nat.card H =
      Nat.card (AddSubgroup.zmultiples ψ₀) * #S.starBonds * finrank ℝ E := by
  rw [finrank_blochBlock_starRep_mul_card hS hφ ψ₀ hL,
    AddChar.card_filter_blochPair_eq_blochPair_zero]

end CoordinateSets

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The arithmetic of `exists_finrank_levelBlock_le`: if `f M⁴ = Z X d` with
`X ≤ 4 (L^a M)⁴`, `a ≤ n + 1`, then `f ≤ 4 L^{4(n+1)} d Z`. -/
private theorem finrank_le_of_mul_card_eq {f M Z X d a n : ℕ} (hf : f * M ^ 4 = Z * X * d)
    (hX : X ≤ 4 * (L ^ a * M) ^ 4) (ha : a ≤ n + 1) (hL : 0 < L) (hM : 0 < M) :
    (f : ℝ) ≤ ((4 * L ^ (4 * (n + 1)) * d : ℕ) : ℝ) * Z := by
  have h : f * M ^ 4 ≤ 4 * L ^ (4 * (n + 1)) * d * Z * M ^ 4 := by
    rw [hf]
    calc Z * X * d ≤ Z * (4 * (L ^ a * M) ^ 4) * d := by gcongr
      _ = 4 * L ^ (4 * a) * d * Z * M ^ 4 := by ring
      _ ≤ 4 * L ^ (4 * (n + 1)) * d * Z * M ^ 4 := by
        gcongr
  exact_mod_cast Nat.le_of_mul_le_mul_right h (by positivity)

/-- **The blocks of the cosets `ℤp` have dimension at most a constant times the number of the
fibres** (Supplement `S-prop:one-loop-window`, Step 2: "its fibres are the points of `ℤp₀` modulo
`2π`, whose number does not depend on `m`"): for every step `n + 1` there is a constant `C` such
that on every torus `𝕋_m` of the chain, at every level `j + 1 ≤ n + 1`, for
the translations of `T^{(n+1)}` acting on the level (`levelTranslationHom`) and every label `q`,
the real Bloch blocks of the coset `ℤψ_q` of the bonds `𝖼(𝕋)` and of the star bonds `𝖻^*(𝕋)` have
dimension at most `C` times the number of the characters of `ℤψ_q`.

The translations act freely on the bonds of the level, so that the block has the dimension
`|ℤψ_q| · |X| · dim 𝔤 / |T^{(n+1)}|`
(`CoordinateSets.finrank_blochBlock_coarseRep_blochPair_zero_mul_card`,
`CoordinateSets.finrank_blochBlock_starRep_blochPair_zero_mul_card`), and
`|X| / |T^{(n+1)}| ≤ 4 L^{4(n+1)}`.
The constant is `C = 4 L^{4(n+1)} dim 𝔤`; it does not depend on the torus. -/
theorem exists_finrank_levelBlock_le (n : ℕ) :
    ∃ C : ℝ, ∀ m : ℕ,
      ∀ (j : Fin (n + 1)) (q : Site ((P.chainScales n m).cellNum (n + 1))),
        (finrank ℝ ((P.levelCoarseRep n m j j.is_le (P.levelTranslationHom n m j)).blochBlock
            (planeWave q) ((planeWave q).blochPair 0)) : ℝ) ≤
          C * Nat.card (AddSubgroup.zmultiples (planeWave q)) ∧
        (finrank ℝ ((P.levelStarRep n m j j.is_le (P.levelTranslationHom n m j)).blochBlock
            (planeWave q) ((planeWave q).blochPair 0)) : ℝ) ≤
          C * Nat.card (AddSubgroup.zmultiples (planeWave q)) := by
  refine ⟨((4 * L ^ (4 * (n + 1)) * finrank ℝ (LieSpace G.lieInput_of_compactSpace) : ℕ) : ℝ),
    fun m j q ↦ ?_⟩
  have hL : 0 < L := P.chainScales_L n m ▸ (P.chainScales n m).odd_L.pos
  have hM : (P.chainScales n m).cellNum (j + 1) =
      L ^ (n - j) * (P.chainScales n m).cellNum (n + 1) := by
    have := (P.chainScales n m).L_pow_sub_mul_cellNum (Nat.succ_le_succ j.is_le)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
    rw [← this, P.chainScales_L, Nat.succ_sub_succ]
  have hH : Nat.card (Site ((P.chainScales n m).cellNum (n + 1))) =
      (P.chainScales n m).cellNum (n + 1) ^ 4 := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hc := CoordinateSets.finrank_blochBlock_coarseRep_blochPair_zero_mul_card
    (E := LieSpace G.lieInput_of_compactSpace)
    (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom_injective j.is_le)
    (planeWave q)
  have hs := CoordinateSets.finrank_blochBlock_starRep_blochPair_zero_mul_card
    (E := LieSpace G.lieInput_of_compactSpace)
    (P.isTranslationInvariant_levelSets n m j j.is_le) (P.levelTranslationHom_injective j.is_le)
    (planeWave q) ((P.chainScales_L n m).symm ▸ hL)
  rw [hH] at hc hs
  refine ⟨finrank_le_of_mul_card_eq hc ?_ (show n - j ≤ n + 1 by omega) hL (NeZero.pos _),
    finrank_le_of_mul_card_eq hs ?_ (show n - j + 1 ≤ n + 1 by omega) hL (NeZero.pos _)⟩
  · simpa only [hM] using (P.levelSets n m j j.is_le).card_coarse_le
  · refine (P.levelSets n m j j.is_le).card_starBonds_le.trans_eq ?_
    rw [P.chainScales_L, hM, pow_succ]
    ring

end ZeroCouplingSetting

end CoreLean.WilsonLoop
