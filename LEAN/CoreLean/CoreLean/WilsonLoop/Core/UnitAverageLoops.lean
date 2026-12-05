import CoreLean.WilsonLoop.Core.UnitAverageBridge
import CoreLean.WilsonLoop.GaugeGroup.Adjoint
import BakerCampbellHausdorff.ExpBounds

/-!
# The loops of a bond of a field near a gauge transform of the trivial field

The proof of `lem:unit-average-bond` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the
loops `ℓ_c(x, Γ, Γ')` of a bond `c` of the field `e^{iB} V`, where `V^u = e^{iA}` on the bonds of
the two blocks `B^1(c)` of `c` for a gauge transformation `u` with values in `G` and
`u(c_-) = 1`: "a path of at most `6L` bonds has `‖e^{iX}(γ) - id‖ ≤ e^{18/256} - 1`, by
multiplying out the exponentials".  This file proves the bound for every such field, with the
constant `e^{6L(‖B‖_c + ‖A‖_c)} - 1`, without the product formula of `lem:product`: the loops
are closed at `c_-`, where `u = 1`, so that they are the loops of `(e^{iB}V)^u = e^{iB^u}e^{iA}`,
whose values are products of two exponentials.

## Main statements

* `CoreLean.WilsonLoop.norm_hol_lpathZ_moveC_sub_one_le`: the loops of `c` of `e^{iB}V` lie within
  `e^{6L(‖B‖_c + ‖A‖_c)} - 1` of `1`.
* `CoreLean.WilsonLoop.avgLoopsLtAt_moveC_of_lt`: hence the loops of `c` of `e^{iB}V` lie
  strictly inside the ball of radius `r` (`Config.AvgLoopsLtAt`) as soon as
  `e^{6L(‖B‖_c + ‖A‖_c)} - 1 < r`.

## Implementation notes

The bound on a path is `CoreLean.Config.norm_hol_sub_one_le_exp` (`Lattice/ConfigHol.lean`),
and the bonds of the loops lie in the two blocks by
`CoreLean.WilsonLoop.blockPair_of_mem_lpathZ` (`Core/BlockAverageLocality.lean`).  The norms
`‖·‖_c` are the seminorms `Form1.supNormOn` of the two blocks (`blockNorm` of
`Core/UnitAverageEstimates.lean`).  The statements ask nothing of the field off the two blocks,
nor of the size of `A` and `B`: the smallness enters only through the constant.

## References

* Core, `def:average`, `def:block-paths`, `lem:unit-average-bond` (proof, "A bounded holomorphic
  function"), `lem:average`(iii).
-/

open Matrix NormedSpace

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo BlockPaths LatticePaths WilsonLoop

namespace WilsonLoop

variable {m : ℕ} {L : ℕ} [NeZero (L * m)] {G : GaugeGroup N}

/-- `e^{iX} e^{iY}` and its inverse lie within `e^{‖X‖ + ‖Y‖} - 1` of `1`. -/
theorem norm_expU_mul_expU_sub_one_le (X Y : Mat) :
    ‖((expU (Complex.I • X) * expU (Complex.I • Y) : GLN) : Mat) - 1‖ ≤
        Real.exp (‖X‖ + ‖Y‖) - 1 ∧
      ‖(((expU (Complex.I • X) * expU (Complex.I • Y))⁻¹ : GLN) : Mat) - 1‖ ≤
        Real.exp (‖X‖ + ‖Y‖) - 1 := by
  constructor
  · have h := BakerCampbellHausdorff.norm_exp_mul_exp_sub_one_le ℂ (Complex.I • X)
      (Complex.I • Y)
    simpa [Units.val_mul, expU_val, norm_smul] using h
  · have h := BakerCampbellHausdorff.norm_exp_mul_exp_sub_one_le ℂ (-(Complex.I • Y))
      (-(Complex.I • X))
    rw [_root_.mul_inv_rev, expU_inv, expU_inv, Units.val_mul, expU_val, expU_val]
    simpa [norm_neg, norm_smul, add_comm] using h

/-- The loops of a bond have at most `6L` bonds, for odd `L`. -/
theorem length_lpathZ_le (hL : Odd L) (c : Site (L * m)) (μ : Fin 4) (x : Pts (L / 2))
    (Γ Γ' : Ords (offP (L / 2) x)) :
    (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ').length ≤ 6 * L := by
  have h := length_lpath c μ (offP (L / 2)) (ordG (L / 2)) (offP_inM (L / 2)) (ordG_perm (L / 2))
    x Γ Γ'
  rw [Nat.two_mul_div_two_add_one_of_odd hL] at h
  exact h

/-- The values of `(e^{iB}V)^u = e^{iB^u} e^{iA}` on the bonds of the two blocks of `c`, and
their inverses, lie within `e^{‖B‖_c + ‖A‖_c} - 1` of `1`. -/
theorem norm_moveC_gauge_apply_sub_one_le {μ : Fin 4} {y : Site m} {V : Config N (L * m)}
    {u : Site (L * m) → GLN} {A B : Form1 N (L * m)}
    (hu : ∀ w, blockPair L μ y w → u w ∈ G.carrier)
    (hA : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      V.gauge u σ w = expU (Complex.I • A σ w))
    (σ : Fin 4) (w : Site (L * m)) (hw : blockPair L μ y w)
    (hw' : blockPair L μ y (w + unit _ σ)) :
    ‖((moveC (V.gauge u) (RelativeAverage.AdF u B) σ w : GLN) : Mat) - 1‖ ≤
        Real.exp (Form1.supNormOn (blockPair L μ y) B + Form1.supNormOn (blockPair L μ y) A) - 1 ∧
      ‖(((moveC (V.gauge u) (RelativeAverage.AdF u B) σ w)⁻¹ : GLN) : Mat) - 1‖ ≤
        Real.exp (Form1.supNormOn (blockPair L μ y) B +
          Form1.supNormOn (blockPair L μ y) A) - 1 := by
  have hb : (σ, w) ∈ Form1.bondsIn (blockPair L μ y) := ⟨hw, hw'⟩
  have hle : ‖RelativeAverage.AdF u B σ w‖ + ‖A σ w‖ ≤
      Form1.supNormOn (blockPair L μ y) B + Form1.supNormOn (blockPair L μ y) A := by
    have hAd : ‖RelativeAverage.AdF u B σ w‖ = ‖B σ w‖ :=
      RelativeAverage.norm_AdL_apply (G.unitary _ (hu w hw)) (B σ w)
    have h1 := Form1.norm_apply_le_supNormOn B hb
    have h2 := Form1.norm_apply_le_supNormOn A hb
    rw [hAd]
    exact add_le_add h1 h2
  have hexp : Real.exp (‖RelativeAverage.AdF u B σ w‖ + ‖A σ w‖) - 1 ≤
      Real.exp (Form1.supNormOn (blockPair L μ y) B + Form1.supNormOn (blockPair L μ y) A) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.2 hle) 1
  have hv : moveC (V.gauge u) (RelativeAverage.AdF u B) σ w =
      expU (Complex.I • RelativeAverage.AdF u B σ w) * expU (Complex.I • A σ w) := by
    rw [moveC, hA σ w hw hw']
  rw [hv]
  obtain ⟨h1, h2⟩ := norm_expU_mul_expU_sub_one_le (RelativeAverage.AdF u B σ w) (A σ w)
  exact ⟨h1.trans hexp, h2.trans hexp⟩

/-- **The loops of a bond of `e^{iB}V`, for `V` near a gauge transform of the trivial field**
(Core, the proof of `lem:unit-average-bond`): if `u` has values in `G` on the two blocks `B^1(c)`
of the bond `c` from `y` in the direction `μ`, `u(c_-) = 1` and `V^u = e^{iA}` on the bonds of
`B^1(c)`, then every loop `ℓ_c(x, Γ, Γ')` of `e^{iB}V` lies within `e^{6L(‖B‖_c + ‖A‖_c)} - 1` of
`1`, for odd `L` and a block lattice with two points per side. -/
theorem norm_hol_lpathZ_moveC_sub_one_le (hL : Odd L) (hm : 2 ≤ m) {μ : Fin 4} {y : Site m}
    {V : Config N (L * m)} {u : Site (L * m) → GLN} {A B : Form1 N (L * m)}
    (hu : ∀ w, blockPair L μ y w → u w ∈ G.carrier) (hu₁ : u (scaleSite L y) = 1)
    (hA : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      V.gauge u σ w = expU (Complex.I • A σ w))
    (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ‖(((moveC V B).hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :
      GLN) : Mat) - 1‖ ≤
      Real.exp (6 * L * (Form1.supNormOn (blockPair L μ y) B +
        Form1.supNormOn (blockPair L μ y) A)) - 1 := by
  have hgauge := hol_lpathZ_gauge (moveC V B) u (scaleSite L y) μ x Γ Γ'
  rw [hu₁, one_mul, inv_one, mul_one, ← RelativeAverage.moveC_gauge] at hgauge
  rw [← hgauge]
  have hpath := Config.norm_hol_sub_one_le_exp (norm_moveC_gauge_apply_sub_one_le (B := B) hu hA)
    (γ := lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ')
    fun t ht ↦ blockPair_of_mem_lpathZ hL hm ht
  refine hpath.trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  refine mul_le_mul_of_nonneg_right ?_ (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))
  exact_mod_cast length_lpathZ_le hL _ μ x Γ Γ'

/-- **The loops of `e^{iB}V` lie strictly inside the ball** when the constant of
`norm_hol_lpathZ_moveC_sub_one_le` is smaller than `r`. -/
theorem avgLoopsLtAt_moveC_of_lt (hL : Odd L) (hm : 2 ≤ m) {r : ℝ} {μ : Fin 4} {y : Site m}
    {V : Config N (L * m)} {u : Site (L * m) → GLN} {A B : Form1 N (L * m)}
    (hu : ∀ w, blockPair L μ y w → u w ∈ G.carrier) (hu₁ : u (scaleSite L y) = 1)
    (hA : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      V.gauge u σ w = expU (Complex.I • A σ w))
    (hr : Real.exp (6 * L * (Form1.supNormOn (blockPair L μ y) B +
      Form1.supNormOn (blockPair L μ y) A)) - 1 < r) :
    (moveC V B).AvgLoopsLtAt r L μ y := fun x Γ Γ' ↦
  (norm_hol_lpathZ_moveC_sub_one_le hL hm hu hu₁ hA x Γ Γ').trans_lt hr

end WilsonLoop

end CoreLean
