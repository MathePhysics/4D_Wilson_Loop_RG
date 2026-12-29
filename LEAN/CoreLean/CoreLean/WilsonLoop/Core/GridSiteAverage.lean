module

public import CoreLean.GridHol
public import CoreLean.SequenceOperators

/-!
# Transported site averages on two tori

## Main statements

* `GridMaps.Qpcomp_agree` compares the composite site averages on boxes of
  different tori, the `0`-form analogue of `GridMaps.Qcomp_agree` and `GridMaps.Bseq_agree`.
  Each transport stays inside the box used for `GridMaps.Mpow_agree`.

## References

Core `eq:block-average`, `def:operators`(i).
-/

@[expose] public section

namespace CoreLean.GridMaps

open LatticePaths MultiscaleAverages LevelsBridge RelativeAverage AxialStraightLattice
  BlockPaths SequenceOperators

variable {N : ℕ} (h : ℕ) {m k m' k' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The fine configuration and the input site field on the box of radius
`radL h l R` determine the site average on the box of radius `R` at level `l`
(Core `eq:block-average`), as `Qcomp_agree` and `Bseq_agree` do for the averages of the `1`-forms
and their quadratic remainder. The two tori may have different sides and depths.
The offsets in the block sum may wrap around the torus. -/
theorem Qpcomp_agree (inN : Matˣ → Prop) (log : Matˣ → Mat)
    (U : Config N (nn h m k 0)) (U' : Config N (nn h m' k' 0))
    (f : Form0 N (nn h m k 0)) (g : Form0 N (nn h m' k' 0)) :
    ∀ l : ℕ, l ≤ k → l ≤ k' → ∀ (y : Site (nn h m k l)) (y' : Site (nn h m' k' l)) (R : ℕ),
      AgreeOn U U' (upN h m k l y) (upN h m' k' l y') (radL h l R) →
      (∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (radL h l R : ℤ)) →
        g (ofs (upN h m' k' l y') v) = f (ofs (upN h m k l y) v)) →
      ∀ v : Fin 4 → ℤ, (∀ i, |v i| ≤ (R : ℤ)) →
        Qpcomp h m' k' inN log U' l g (ofs y' v) = Qpcomp h m k inN log U l f (ofs y v)
  | 0, _, _, _, _, _, _, hf, v, hv => hf v hv
  | l + 1, hl, hl', y, y', R, hU, hf, v, hv => by
    let r := (2 * h + 1) * R + 5 * h + (2 * h + 1) + 1
    have hQ := Qpcomp_agree inN log U U' f g l (by omega) (by omega)
      (up h m k l y) (up h m' k' l y') r hU hf
    have hM := Mpow_agree h inN log U U' l (by omega) (by omega)
      (up h m k l y) (up h m' k' l y') r hU
    have hw (i) : |Lz h * v i| + ((4 * h + 1 : ℕ) : ℤ) ≤ (r : ℤ) := by
      rw [abs_mul, abs_of_pos (Lz_pos h)]
      have ht := mul_le_mul_of_nonneg_left (hv i) (Lz_pos h).le
      dsimp only [r, Lz] at ht ⊢
      push_cast at ht ⊢
      linarith
    rw [Qpcomp_succ, Qpcomp_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      QpStep_apply, QpStep_apply, up_ofs h m' k' l hl', up_ofs h m k l hl]
    unfold blockAvg
    refine congrArg (_ • ·) (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [trans_agree (hM.shift _ _ hw) h le_rfl x, ofs_ofs, ofs_ofs]
    refine congrArg _ (hQ _ fun i ↦ ?_)
    change |Lz h * v i + offP h x i| ≤ _
    have := hw i
    have := abs_offP_le h x i
    exact (abs_add_le _ _).trans (by omega)

end CoreLean.GridMaps
