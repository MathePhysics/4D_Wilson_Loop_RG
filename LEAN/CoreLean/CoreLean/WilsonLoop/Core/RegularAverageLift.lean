module

public import CoreLean.WilsonLoop.Core.RegularAverageSource
public import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose

/-!
# The averages of a regular gauge field: the transpose of the lift

The transpose `𝓛(U)ᵀ` of the torus lift maps the forms of run B, bounded on the interior bonds
of `X⁺`, to forms of run A bounded on the interior bonds of `X`, up to a factor `C`.

## Main statements

* `norm_le_supInteriorOn_of_dinf_up_le`: the bonds which the transposed lift reads at a site of
  `X` are interior bonds of `X⁺`.
* `exists_regularAverageLiftBounds`: numbers `C ≥ 1`, `c ∈ (0, 1]` with
  `RegularAverageLiftBounds`.

## Implementation notes

At a site `y` of `X` the transposed lift reads the gauge field in the ball of radius `5L` about the
fine site `Ly`, and the form within `3L` of `Ly`. Both balls lie in the collar of `X` of width `6L`
and hence in `X⁺`. We apply `exists_norm_straightLiftT_le_of_plaqBoundHS_on_box` there.
The constants depend on `G` only through `N`.

## References

Supplement `lem:regular-averages`(i) (the last bound), `def:regular-families`,
`lem:form-lift`(ii), (iv). Core `prop:relative-average`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  LatticePaths BlockHolonomies Blocks

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

variable {A : SeqDom} {s : A.IsLocalShift} {X : Set (Tor (ellT A.L A.mT))}

local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "liftSite" => up (hS A) A.mT (A.k + 1) 0

/-- The bonds whose first end is within `6L - 2` of the fine site of a site of `X` are interior
bonds of `X⁺`, so that a form is bounded there by its supremum over these. -/
theorem norm_le_supInteriorOn_of_dinf_up_le {y : Site Coarse} (hy : y ∈ coarseSites A X)
    (p : Form1 N (SequenceAverages.N0 s.fine)) (κ : Fin 4) {x : Site (SequenceAverages.N0 s.fine)}
    (hx : dinf x (liftSite y) + 2 ≤ 6 * (2 * hS A + 1)) :
    ‖p κ x‖ ≤ supInteriorOn s.fine (plusDomain A X) p := by
  have hb : IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) κ x :=
    isInteriorBond_of_dinf_up_add_two_le hy κ hx
  exact le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 s.fine) ↦
    IsInteriorBond s.fine (fineSet s.fine (plusDomain A X)) q.1 q.2)
    (f := fun q ↦ ‖p q.1 q.2‖) (a := (κ, x)) hb

/-- **Supplement `lem:regular-averages`(i), the last bound**: the numbers `C ≥ 1`, `c ∈ (0, 1]`
exist, depending on `L` and `N` only. -/
theorem exists_regularAverageLiftBounds [NeZero N] (L : ℕ) :
    ∃ C c : ℝ, 1 ≤ C ∧ c ∈ Ioc (0 : ℝ) 1 ∧ RegularAverageLiftBounds G L C c := by
  obtain ⟨c, hc, K, -, Hl⟩ :=
    exists_norm_straightLiftT_le_of_plaqBoundHS_on_box N ((L - 1) / 2)
  refine ⟨max 1 K, min 1 c, le_max_left _ _, ⟨by positivity, min_le_left _ _⟩, ?_⟩
  rintro A s rfl j X U αr h hαc p
  rw [← hS.eq_def A] at Hl
  have hM : 0 ≤ supInteriorOn s.fine (plusDomain A X) p := supOn_nonneg fun _ ↦ norm_nonneg _
  refine (supOn_le_iff (by positivity)).2 fun ⟨μ, x⟩ hx ↦ ?_
  set y : Site (nn (hS A) A.mT (A.k + 1) 1) := x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm
  have hy : y ∈ coarseSites A X := mem_coarseSites.2 (by rw [Site.cast_cast_symm]; exact hx.1.1)
  have hball {z : Site (SequenceAverages.N0 s.fine)}
      (hz : z ∈ siteBox (up (hS A) A.mT (A.k + 1) 0 y) (5 * (2 * hS A + 1))) :
      z ∈ fineSet s.fine (plusDomain A X) :=
    mem_fineSet_plusDomain_of_dinf_up_le (s := s) hy ((mem_siteBox.1 hz).trans (by omega))
  -- the plaquettes of `U` in steps of the lattice, `α_r / L^{2(j+1)} ≤ α_r ≤ c`
  have hα : αr / ((A.L : ℝ) ^ (j + 1)) ^ 2 ≤ c :=
    (div_le_self h.nonneg (one_le_pow₀ (one_le_pow₀ (by exact_mod_cast A.Lpos)))).trans
      (hαc.trans (min_le_right _ _))
  have hlift := Hl (m := A.mT) (k := A.k + 1) (j := 0) (Nat.succ_pos A.k)
    (SequenceAverages.four_mul_hS_add_four_le_nn s.fine A.k.succ_pos) y
    (fun b hb ↦ G.unitary _
      (h.mem_carrier b.1 b.2 ⟨hball (mem_bondsIn.1 hb).1, hball (mem_bondsIn.1 hb).2⟩))
    (h.plaqBoundHS.mono (fun _ hz ↦ hball hz) hα)
    (fun κ z hz ↦ norm_le_supInteriorOn_of_dinf_up_le hy p κ
      ((Nat.add_le_add_right hz 2).trans (by omega))) μ
  have e := s.torusLiftT_apply_cast U p μ y
  rw [Site.cast_cast_symm] at e
  rw [e]
  exact hlift.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM)

end WilsonLoop

end CoreLean
