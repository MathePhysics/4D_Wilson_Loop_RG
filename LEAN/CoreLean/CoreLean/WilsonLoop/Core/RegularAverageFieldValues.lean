module

public import CoreLean.WilsonLoop.Core.MovedFamilyConstants
import CoreLean.NearDataPoint
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
import CoreLean.WilsonLoop.Lattice.Form1CutOff

/-!
# The averages of a regular gauge field: the values in `𝔤^c` of the moved average field

The field `Y_U(Z)` of `eq:moved-average-field` of a small form `Z` with values in `𝔤^c` on the bonds
of `X⁺` has its values in `𝔤^c` on the bonds of `X`.

## Main statements

* `exists_firstMovedField_mem_lieC`: the values of `Y_U(Z)`, for `α_r ≤ c(L, G)` and `Z` of size at
  most `c(L, G)`.

## Implementation notes

Core `prop:relative-average`(vi) is stated for a gauge field and a form on the whole lattice. The
field `Y_U(Z)` at a bond of `X` reads `U` and `Z` in the collar of `X`, so that `U` is replaced by
the gauge field of `IsRegularAverageSetting.exists_isRegularAverage` and `Z` by its cut-off to the
bonds of the collar.

## References

Supplement `lem:regular-averages` (all forms have their values in `𝔤^c`), `eq:moved-average-field`,
`def:regular-families`. Core `prop:relative-average`(vi).
-/

@[expose] public section

noncomputable section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths RelativeAverage RegularAverages
  BlockHolonomies WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace WilsonLoop

/-- The size of a form on `X⁺` at the finest spacing of run B is at most its two numbers at the
scale `j`: `a_{-1} ‖Z‖ ≤ a_j ‖Z‖ + a_j² ‖∇_U Z‖`. -/
private theorem a0_mul_norm_le {A : SeqDom} (s : A.IsLocalShift) {j : ℕ}
    {X : Set (Tor (ellT A.L A.mT))} (U : Config N (SequenceAverages.N0 s.fine))
    (Z : Form1 N (SequenceAverages.N0 s.fine)) {μ : Fin 4} {x : Site (SequenceAverages.N0 s.fine)}
    (hx : x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ) :
    a0 s.fine * ‖Z μ x‖ ≤ sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z := by
  exact (mul_le_mul (s.a0_fine_le_sp j) (norm_le_sup1On s.fine Z hx) (norm_nonneg _)
    (Lattices.sp_pos A.Lpos j).le).trans
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _)))

/-- **The values in `𝔤^c` of the moved average field** `Y_U(Z)` (Supplement
`lem:regular-averages`, "all forms have their values in `𝔤^c`", `eq:moved-average-field`; Core
`prop:relative-average`(vi)): in the setting of the lemma with `α_r ≤ c`, on the bonds of `X`, for a
form `Z` with values in `𝔤^c` on the bonds of `X⁺` whose two numbers at the scale `j` sum to at most
`c`. -/
theorem exists_firstMovedField_mem_lieC [NeZero N] [CompactSpace G.carrier] (L : ℕ) :
    ∃ c : ℝ, c ∈ Ioc (0 : ℝ) 1 ∧
    ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
    ∀ {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
      IsRegularAverageSetting G s j X U αr → αr ≤ c →
    ∀ Z : Form1 N (SequenceAverages.N0 s.fine),
      (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, Z μ x ∈ G.lieC) →
      sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
        sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z ≤ c →
      ∀ μ, ∀ x ∈ bondsOf (fineSet A X) μ, firstMovedField U (aC s.fine) Z μ x ∈ G.lieC := by
  classical
  have hG := GaugeGroup.lieInput_of_isClosed G.isClosed_mats
  have hρ := movedAverageRadius_pos G G.isClosed_mats ((L - 1) / 2)
  obtain ⟨_, _, -, -, hker⟩ := exists_zeroBackgroundAt G G.isClosed_mats ((L - 1) / 2)
  set ρ := movedAverageRadius G G.isClosed_mats ((L - 1) / 2)
  have hcρ : min (ρ / 2) 1 < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  refine ⟨min (ρ / 2) 1, ⟨by positivity, min_le_right _ _⟩, ?_⟩
  rintro A s rfl j X U αr h hαr Z hZ hZc μ x hx
  obtain ⟨y, rfl⟩ : ∃ y, Site.cast (nn_succ_succ (hS A) A.mT A.k 0) y = x :=
    ⟨x.cast (nn_succ_succ (hS A) A.mT A.k 0).symm, Site.cast_cast_symm _ x⟩
  obtain ⟨U', hU, H⟩ := h.exists_isRegularAverage
  have hnear (z) (hz : Blocks.dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1) :
      z ∈ plusCollar s X :=
    mem_plusCollar_of_dinf_up_le (mem_coarseSites.2 hx.1) (hz.trans (by omega))
  -- the form cut off at the collar, in the units of the lattice
  have hbond {ν z} (hz : (ν, z) ∈ bondsIn (plusCollar s X)) :
      z ∈ bondsOf (fineSet s.fine (plusDomain A X)) ν :=
    ⟨plusCollar_subset (mem_bondsIn.1 hz).1, plusCollar_subset (mem_bondsIn.1 hz).2⟩
  set Z' : Form1 N (SequenceAverages.N0 s.fine) :=
    Form1.cutOff (fun ν z ↦ (ν, z) ∈ bondsIn (plusCollar s X)) Z
  have hZZ' : EqOnBondsIn (plusCollar s X) Z Z' := fun b hb ↦ (Form1.cutOff_apply_of_mem hb).symm
  have hZ' (ν z) : Z' ν z ∈ G.lieC :=
    Form1.cutOff_apply_mem (S := G.lieC) (G.lieCSubmodule hG).zero_mem
      (fun ν z hz ↦ hZ ν z (hbond hz)) ν z
  have hsize : ‖restrictF (aC s.fine • Z')
      (InBoxB (up (hS A) A.mT (A.k + 1) 0 y) (hS A) μ)‖ ≤ min (ρ / 2) 1 := by
    refine norm_restrictF_box_le (by positivity) fun ν z hz ↦ ?_
    have hb : (ν, z) ∈ bondsIn (plusCollar s X) := mem_bondsIn.2
      ⟨hnear z (dinf_le_of_inBoxB_up hz.1), hnear _ (dinf_le_of_inBoxB_up hz.2)⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_aC_smul, ← hZZ' _ hb]
    exact (a0_mul_norm_le s U Z (hbond hb)).trans hZc
  have hL : (1 : ℝ) ≤ A.L := by exact_mod_cast A.Lpos
  have hplaq : PlaqBoundHS U' (boxR (up (hS A) A.mT (A.k + 1) 0 y) (loD (hS A)) (hiD (hS A) μ μ))
      ρ := by
    refine H.plaq_le.mono (fun z hz ↦ hnear z (dinf_le_of_mem_boxR_of_bounds hz fun σ ↦ ?_))
      ((div_le_self h.nonneg (one_le_pow₀ (one_le_pow₀ hL))).trans (hαr.trans hcρ.le))
    simp only [loD, hiD]
    split <;> omega
  refine Set.mem_of_eq_of_mem ((firstMovedField_congr_of_near (h := hS A) (m := A.mT) (k := A.k) hU
    hZZ' hnear _ μ).trans (firstMovedField_apply _ _ _ μ y)) ?_
  exact (G.lieCSubmodule hG).smul_mem _
    ((hker U' H.isGField.gauge (four_mul_hS_add_four_le_nn s.fine A.k.succ_pos) _ μ hplaq _
      (hsize.trans_lt hcρ)).complex H.isGField fun ν z ↦ (G.lieCSubmodule hG).smul_mem _ (hZ' ν z))

end WilsonLoop

end CoreLean
