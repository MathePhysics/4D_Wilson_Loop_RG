import CoreLean.WilsonLoop.Proof.LoopSymmetry
import CoreLean.WilsonLoop.RGConstruction

/-!
# Symmetries of the renormalised expectations

This file proves the parts of [WL] `cor:symmetries` which hold at every cutoff and need nothing
about the construction: the renormalised expectation `W_K(𝒞)` does not depend on the order of
the loops (i), and it is invariant under the translations of the lattice of the level (ii, first
half).  The normalisation of a loop depends on the loop only through the orientations of its
bonds, which a translation does not change.

## Main definitions

* `CoreLean.WilsonLoop.LatticeSymm.translation`: the translation by a vector of the lattice.

## Main results

* `CoreLean.WilsonLoop.RGConstruction.renormExpect_map_translation`:
  `W_K(g𝒞) = W_K(𝒞)` for a translation `g`.
* `CoreLean.WilsonLoop.RGConstruction.renormExpect_congr_perm`: `W_K(𝒞)` does not depend on the
  order of the loops.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-- The translation by the vector `t` of the lattice. -/
def LatticeSymm.translation (t : Site n) : LatticeSymm n := ⟨Equiv.refl _, fun _ ↦ true, t⟩

@[simp] theorem LatticeSymm.translation_site (t x : Site n) :
    (LatticeSymm.translation t).site x = x + t := by
  funext ν
  simp [LatticeSymm.translation, LatticeSymm.site, LatticeSymm.eps]

/-- A translation does not change the orientation of a bond. -/
@[simp] theorem LatticeSymm.orient_translation_bond (t : Site n) (b : Bond n) :
    ((LatticeSymm.translation t).bond b).orient = b.orient := by
  simp [LatticeSymm.translation, LatticeSymm.bond, Bond.orient]

/-- The image of a loop under a symmetry which preserves the orientations of the bonds has the
same orientations. -/
theorem Loop.orients_map [NeZero n] (C : Loop n) {h : LatticeSymm n}
    (hh : ∀ b : Bond n, (h.bond b).orient = b.orient) : (C.map h).orients = C.orients := by
  simp [Loop.orients, List.map_map, Function.comp_def, hh]

/-- The image of a loop under a symmetry which preserves the orientations of the bonds has the
same corners. -/
theorem Loop.corners_map [NeZero n] (C : Loop n) {h : LatticeSymm n}
    (hh : ∀ b : Bond n, (h.bond b).orient = b.orient) : (C.map h).corners = C.corners := by
  simp only [Loop.corners, C.orients_map hh]

namespace RGConstruction

variable {L : ℕ} (rg : RGConstruction G L)

/-- The normalisation depends on the loop only through the orientations of its bonds. -/
theorem normalisation_congr (K q : ℕ) (gbar : ℝ) {n n' : ℕ} {C : Loop n} {C' : Loop n'}
    (h : C.orients = C'.orients) (π : Irrep G) :
    rg.normalisation K q gbar C π = rg.normalisation K q gbar C' π := by
  have hc : C.corners = C'.corners := by simp only [Loop.corners, h]
  simp only [normalisation, stepFactor, h, hc]

variable [NeZero L] [CompactSpace G.carrier]

/-- The renormalised expectation as the quotient of the expectation by the product of the
normalisations ([WL] `def:renormalised-expectation`). -/
theorem renormExpect_def (mT q : ℕ) (gbar : ℝ) (E : Ensemble (2 * L ^ (mT + q)) G) (K : ℕ) :
    rg.renormExpect mT q gbar E K =
      expect G (L ^ (K - q) * (2 * L ^ (mT + q))) ((rg.bareCoupling mT gbar K) ^ (-2 : ℤ))
          (E.observable (L ^ (K - q))) /
        (E.loops.map fun p ↦ rg.normalisation K q gbar p.1 p.2).prod :=
  rfl

/-- **[WL] `cor:symmetries`(ii), translations**: `W_K(g𝒞) = W_K(𝒞)` for every translation `g`
by a vector of the lattice of the level, at every cutoff. -/
theorem renormExpect_map_translation (mT q : ℕ) (gbar : ℝ) (E : Ensemble (2 * L ^ (mT + q)) G)
    (t : Site (2 * L ^ (mT + q))) (K : ℕ) :
    rg.renormExpect mT q gbar (E.map (LatticeSymm.translation t)) K =
      rg.renormExpect mT q gbar E K := by
  rw [renormExpect_def, renormExpect_def, Ensemble.expect_observable_map]
  congr 2
  simp only [Ensemble.map, List.map_map, Function.comp_def]
  exact List.map_congr_left fun p _ ↦ rg.normalisation_congr K q gbar
    (p.1.orients_map (LatticeSymm.orient_translation_bond t)) p.2

/-- **[WL] `cor:symmetries`(i)**: `W_K(𝒞)` does not depend on the order of the loops. -/
theorem renormExpect_congr_perm (mT q : ℕ) (gbar : ℝ) {E E' : Ensemble (2 * L ^ (mT + q)) G}
    (h : E.loops.Perm E'.loops) (K : ℕ) :
    rg.renormExpect mT q gbar E K = rg.renormExpect mT q gbar E' K := by
  rw [renormExpect_def, renormExpect_def]
  congr 1
  · exact congrArg _ (funext fun V ↦ (h.map _).prod_eq)
  · exact (h.map _).prod_eq

end RGConstruction

end WilsonLoop

end CoreLean
