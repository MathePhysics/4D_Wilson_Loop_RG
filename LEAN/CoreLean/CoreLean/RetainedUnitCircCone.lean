module

public import CoreLean.SFLocalityGeom
public import CoreLean.RetainedUnitCircBox

@[expose] public section

/-! # `thm:unit-lattice`(i), step 4: the cone of a bond of `T^{(j)}` lies in its region

The induction of `coneB_QB` with a general predicate: if `P` holds at the bonds of `T^{(0)}` of the region
`Rg h j μ 0` based at `baseOf c₀ j 0`, then it holds on the cone of the bond `(μ, baseOf c₀ j j)` of `T^{(j)}`
(`rg_box`). With `Mpow_local` and `Qcomp_local` this gives the locality of the averages in the region. -/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialStraightLattice
  AxialReference SFLocality SFBounds

variable {N : ℕ}

/-- **The cone of a bond lies in its region.** -/
theorem coneB_of_region (h m k j : ℕ) (hjk : j ≤ k) (hn : ∀ l, 4 * h + 4 ≤ nn h m k l) (μ : Fin 4)
    (c0 : Fin 4 → ℤ) (P : Fin 4 → Site (nn h m k 0) → Prop)
    (hP : ∀ κ x', BoxGeometry.Lat (Lz h) 0 x' → Rg h j μ 0 x' → Rg h j μ 0 (x' + Lz h ^ 0 • Pi.single κ 1) →
      P κ (img h (LevelsBridge.baseOf h m k c0 j 0) 0 x')) :
    ConeB h m k P j μ (LevelsBridge.baseOf h m k c0 j j) := by
  classical
  set base : ∀ l, Site (nn h m k l) := LevelsBridge.baseOf h m k c0 j
  have himg : ∀ l x' (w : Site (nn h m k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (nn h m k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j μ l x' →
      Rg h j μ l (x' + Lz h ^ l • Pi.single κ 1) → ConeB h m k P l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero =>
        intro _ κ x' hx' h1 h2
        exact hP κ x' hx' h1 h2
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h m k base l hlk
          (LevelsBridge.base_up h m k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        intro ρ z hb
        rw [hup] at hb
        rw [himg l x' z hx'l]
        refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
        rw [hsucc l x' z κ ρ hb.1]
        exact rg_box h1 h2 hb.2
  have h0 := key j le_rfl μ 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = μ ∨ σ = μ then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = μ
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

end RetainedUnit
end CoreLean
