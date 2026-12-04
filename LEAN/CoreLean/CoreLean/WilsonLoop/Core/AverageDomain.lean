import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.BlockHolonomiesII

/-!
# The domain of the average for fields with small plaquettes

This file proves the single-scale form of `lem:average-domain`(i) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, l.1054, with the remark after `def:average`, l.1053)
for the average `CoreLean.WilsonLoop.blockAverage`: if the plaquettes with corners in the two
blocks `B(c₋) ∪ B(c₊)` of a bond `c` satisfy `|U(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r_G`, then
every loop of `c` lies in the ball of radius `r_G`, so that the average at `c` takes the first
branch of `eq:average`.  The proof is `lem:block-holonomies`(i), (ii)
(`CoreLean.BlockHolonomies.loop_close`): a loop is reduced to the trivial path by at most `4L²`
moves across such plaquettes.  References `l.N` are to lines of the Core.

## Main results

* `CoreLean.WilsonLoop.avgLoopsIn_bond_of_plaqBound`: the loops of one bond lie in the ball.
* `CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le`: if every plaquette is at most `α`, the field
  lies in `⋂_c 𝒪_c` (the first condition of `CoreLean.WilsonLoop.avgDomain`).

## What is not proved here: the hypothesis `hO` of `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`

`hO` asks that every field `U ∈ 𝔘_W(a^v_0) ∩ 𝔙_W(V_□)`, continued off `W = □^{∼4}` by the
straight extension `Q^{s*}_j V_j`, lie in `fineAvgDomain`: at every bond of every lattice
`T^{(i)}`, `i ≤ k`, the loops of the `i`-th iterated average lie in the ball.  Three parts of this
are missing.
* **The orders `i > j`.**  As for `hdom` (`CoreLean.WilsonLoop.mem_cubeDataDomain_iff`), these are
  averages of `V_j` far from `W` and are not small for a general `V_j`; they do not enter the
  problem (the minimal sequence of order `j` has no layers above `j`).
* **The bonds across `∂W`.**  `𝔘_W(α)` bounds only the plaquettes with all corners in `W`
  (`def:support`(i), l.6991).  At a bond `c` of `T^{(i)}` one of whose blocks lies in `W` and the
  other outside, the loops of `c` run through `U` and through the straight extension, across bonds
  of the background; nothing bounds their holonomy, so the condition is false in general.  The
  Core needs `𝒪_c` only at the bonds which the constraints `M^i(U)(c) = V(c)` read, those with both
  centres in `W`, whose blocks lie in `W` (the grids are nested).  The faithful statement needs
  `𝒪` restricted to those bonds, which `CoreLean.WilsonLoop.avgDomainOn` does not do.
* **The iteration.**  At a bond with both blocks in `W`, the order `1` is
  `avgLoopsIn_bond_of_plaqBound` with `α = a^v_0 (a₀/a_j)²` (`eq:plaquette-regular` on `Ω_j`,
  read on the blocks).  The orders `i ≥ 2` need the plaquettes of `M^{i-1}(U)` to be small, which is the
  bound of the plaquettes of the average in terms of those of the field (`lem:average`(iv) and
  `prop:relative-average-order`, used with `lem:average-domain` in the Core); it is not
  formalised for `CoreLean.WilsonLoop.blockAverage`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths BlockHolonomies AverageHolo

/-- **`lem:average-domain`(i), the loops**: for an odd `L`, if the plaquettes of a gauge field with
corners in the two blocks of the bond `c` from `L y` in the direction `μ` are at most `α ≥ 0`, and
`√N · 4L² α ≤ r`, then every loop of `c` lies in the ball of radius `r`. -/
theorem avgLoopsIn_bond_of_plaqBound {L : ℕ} [NeZero (L * n)] (hL : Odd L) (V : GField G (L * n))
    {r α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) (μ : Fin 4)
    (y : Site n)
    (hP : PlaqBoundHS V.toConfig (RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) α) :
    ∀ x Γ Γ', Average.InBall r (V.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ)
      (offP (L / 2)) (ordG (L / 2)) x Γ Γ')) := by
  obtain ⟨h, rfl⟩ := hL
  have hU : V.toConfig.IsGaugeField := fun μ x ↦ G.unitary _ (V μ x).2
  generalize hk : (2 * h + 1) / 2 = k at hP ⊢
  obtain rfl : k = h := by omega
  intro x Γ Γ'
  have h2 := (loop_close hU hα _ μ hP x Γ Γ').2
  push_cast at hsmall
  exact h2.trans hsmall

/-- **`lem:average-domain`(i) on the whole lattice**: if every plaquette of a gauge field satisfies
`|V(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r`, the loops of every bond lie in the ball of radius `r`, so
that every average takes the first branch of `eq:average`. -/
theorem avgLoopsIn_of_plaqDev_le {L : ℕ} [NeZero (L * n)] (hL : Odd L) (V : GField G (L * n))
    {r α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r)
    (hV : ∀ p, (plaqDev V p : ℝ) ≤ α) : V.toConfig.AvgLoopsIn r L :=
  fun μ y ↦ avgLoopsIn_bond_of_plaqBound hL V hα hsmall μ y fun ν ρ x _ ↦ hV (x, ν, ρ)

end WilsonLoop

end CoreLean
