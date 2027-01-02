module

public import CoreLean.WilsonLoop.Core.MovedImageCurvature
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData

/-!
# The gauged fields on a patch of the moved image

## Main statement

`exists_near_patch_fields` supplies the near-trivial fields for the local products of
Supplement `lem:moved-image`, given the link bound in the patch gauge. The coarse sites
can be any subset of the sites of the domain.

## Implementation notes

Keep the transformed fields on bonds with both ends in the larger neighbourhood and
extend them by the identity and zero elsewhere. Two steps of room suffice for all sixteen
components of the covariant gradient, including the diagonal ones. The proof uses no
difference across the boundary of the extension.

## References

Supplement `def:regular-families`, `lem:moved-image`, `eq:moved-image-coefficients`,
`lem:two-lattice-products` and `lem:tensor-divergence` (iii).
Core `def:differences`, `lem:covariance` and `eq:current-covariance`.
-/

public section

open Set
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages RetainedSmallField PairConcrete LatticePaths WilsonLoop
  LatticeKappa Transports PairTerms

namespace Lattices.SeqDom.IsLocalShift

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {A : SeqDom} {s : A.IsLocalShift}
  {j : ℕ} {X : Set (Tor (ellT A.L A.mT))} {αr ρ : ℝ}

local notation "Fine" => SequenceAverages.N0
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {U V : Config N (Fine s.fine)} {Z ξ : Form1 N (Fine s.fine)}
  {D : Finset (Site (Fine s.fine))}

omit [NeZero N] in
/-- Extend the gauged data of Supplement `def:regular-families` from any set of sites in
`X⁺`. The scaled supremum of the extended form still has the original bound. -/
private theorem exists_gauged_patch_extension
    (h : IsRegularAverageSetting G s j X U αr)
    (hZ : RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z)
    (hD : (D : Set _) ⊆ fineSet s.fine (plusDomain A X))
    (u : Site (Fine s.fine) → G.carrier) :
    ∃ (V : Config N (Fine s.fine)) (ξ : Form1 N (Fine s.fine)),
      IsGField G V ∧ (∀ μ z, ξ μ z ∈ G.lie) ∧
      EqOnBondsIn D V (U.gauge (fun x ↦ u x)) ∧ EqOnBondsIn D ξ (AdF1 (fun x ↦ u x) Z) ∧
      sp A.L A.k j * ‖ξ‖ ≤ ρ := by
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have hsup := hZ.sup
  rw [sp_fine_succ] at hsup
  have hb (b : Fin 4 × Site (Fine s.fine)) (hb : b ∈ bondsIn D) :
      b.2 ∈ SequenceOperators.bondsOf (fineSet s.fine (plusDomain A X)) b.1 :=
    ⟨hD (mem_bondsIn.1 hb).1, hD (mem_bondsIn.1 hb).2⟩
  have hU : ∀ b ∈ bondsIn D, U.gauge (fun x ↦ u x) b.1 b.2 ∈ G.carrier := by
    intro b hmem
    exact G.carrier.mul_mem (G.carrier.mul_mem (u b.2).2 (h.mem_carrier _ _ (hb b hmem)))
      (G.carrier.inv_mem (u _).2)
  have hA : ∀ b ∈ bondsIn D, AdF1 (fun x ↦ u x) Z b.1 b.2 ∈ G.lie ∧
      sp A.L A.k j * ‖AdF1 (fun x ↦ u x) Z b.1 b.2‖ ≤ ρ := by
    intro b hmem
    refine ⟨GaugeGroup.Ad_mem_lie (u b.2).2 (hZ.mem _ _ (hb b hmem)), ?_⟩
    rw [norm_AdF1_apply]
    exact (mul_le_mul_of_nonneg_left (norm_le_sup1On s.fine Z (hb b hmem)) ht.le).trans hsup
  obtain ⟨V, hV, hVU, -⟩ := exists_isGField_eqOnBondsIn hU
  obtain ⟨ξ, hξ, hnorm, hξZ, -⟩ := exists_real_form_eqOnBondsIn ht hZ.nonneg hA
  exact ⟨V, ξ, hV, hξ, hVU, hξZ, hnorm⟩

omit [NeZero N] in
/-- The covariant difference of the extension on a plaquette in the patch has the
original bound of Supplement `def:regular-families` (iii), by Core `lem:covariance`. -/
private theorem patch_gradient_le
    (hZ : RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z)
    (hD : (D : Set _) ⊆ fineSet s.fine (plusDomain A X))
    (u : Site (Fine s.fine) → G.carrier)
    (hV : EqOnBondsIn D V (U.gauge (fun x ↦ u x)))
    (hξ : EqOnBondsIn D ξ (AdF1 (fun x ↦ u x) Z))
    {μ ν : Fin 4} {z : Site (Fine s.fine)} (hp : PlaqIn D μ ν z) :
    sp A.L A.k j ^ 2 * ‖Dfw (aC s.fine) V ν (ξ μ) z‖ ≤ ρ := by
  change sp A.L A.k j ^ 2 * ‖gradU (aC s.fine) V ξ (ν, μ) z‖ ≤ ρ
  rw [gradU_congr_of_plaqIn hV hξ _ hp.swap, gradU_gauge, G.opNorm_Ad (u z).2]
  have hgrad := hZ.grad
  rw [sp_fine_succ] at hgrad
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans hgrad
  exact le_supOn (a := (ν, μ, z))
    (P := fun q : Fin 4 × Fin 4 × Site _ ↦
      PlaqIn (fineSet s.fine (plusDomain A X)) q.1 q.2.1 q.2.2)
    (f := fun q ↦ ‖gradU (aC s.fine) U Z (q.1, q.2.1) q.2.2‖) (hp.swap.mono hD)

omit [NeZero N] in
/-- The link bound of the patch gauge in Supplement `lem:moved-image`, converted from
the Hilbert–Schmidt norm to the operator norm and expressed in the two spacings. -/
private theorem patch_link_le (s : A.IsLocalShift) {W : Mat}
    (hW : hs (W - 1) ≤ 9 * (A.L : ℝ) ^ (j + 1) * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) :
    ‖W - 1‖ ≤ 9 * Real.sqrt N * αr * (a0 s.fine / sp A.L A.k j) := by
  refine (opNorm_le_sqrt_mul_hs _).trans
    ((mul_le_mul_of_nonneg_left hW (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← s.sp_fine_succ j, s.fine.a0_div_sp, fine_L]
  have hL : (A.L : ℝ) ≠ 0 := by exact_mod_cast A.Lpos.ne'
  field_simp

variable {Y : Finset (Site (Fine A))}

/-- The fields for the local products of Supplement `lem:moved-image`.
The gauge and its link bound on the bonds within `5L + 3` steps of the block centres
are assumed here (expected from `lem:moved-image`, “The patches and their gauge”).
The global fields agree on those bonds and satisfy `IsNearTrivialOn` at all starts
within `5L + 1` steps. -/
theorem exists_near_patch_fields (hL : 28 ≤ A.L)
    (h : IsRegularAverageSetting G s j X U αr)
    (hZ : RealFieldNumbersOn G s.fine (plusDomain A X) (j + 1) U ρ Z)
    (hY : Y ⊆ finFine A X)
    (u : Site (Fine s.fine) → G.carrier)
    (hu : ∀ b ∈ bondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)),
      hs ((U.gauge (fun x ↦ u x) b.1 b.2 : Mat) - 1) ≤
        9 * (A.L : ℝ) ^ (j + 1) * (αr / ((A.L : ℝ) ^ (j + 1)) ^ 2)) :
    ∃ (V : Config N (Fine s.fine)) (ξ : Form1 N (Fine s.fine)),
      IsGField G V ∧ (∀ μ z, ξ μ z ∈ G.lie) ∧
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (U.gauge (fun x ↦ u x)) V ∧
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (AdF1 (fun x ↦ u x) Z) ξ ∧
      IsNearTrivialOn V ξ (a0 s.fine) (sp A.L A.k j) ((9 * Real.sqrt N + 2) * (αr + ρ))
        (siteNbhd (s.blockCentres Y) (5 * A.L + 1)) := by
  let D := siteNbhd (s.blockCentres Y) (5 * A.L + 3)
  have hcollar : D ⊆ plusCollar s X := by
    refine siteNbhd_mono ?_ (by omega)
    exact Finset.image_subset_image hY
  have hD := (Finset.coe_subset.mpr hcollar).trans (plusCollar_subset (s := s) (X := X))
  obtain ⟨V, ξ, hV, hξ, hVU, hξZ, hsup⟩ := exists_gauged_patch_extension h hZ hD u
  -- All four corners are in the patch, even for a repeated direction.
  have hp (μ ν : Fin 4) {z : Site (Fine s.fine)}
      (hz : z ∈ siteNbhd (s.blockCentres Y) (5 * A.L + 1)) : PlaqIn D μ ν z := by
    obtain ⟨x, hx, hd⟩ := mem_siteNbhd.1 hz
    have step (κ : Fin 4) : z + unit _ κ ∈ D :=
      mem_siteNbhd.2 ⟨x, hx, (WalkFamilies.dinf_add_succ hd).trans (by omega)⟩
    exact ⟨mem_siteNbhd.2 ⟨x, hx, by omega⟩, step μ, step ν,
      mem_siteNbhd.2 ⟨x, hx, WalkFamilies.dinf_add_succ (WalkFamilies.dinf_add_succ hd)⟩⟩
  have ha := h.nonneg
  have hρ := hZ.nonneg
  have ht := Lattices.sp_pos (k := A.k) A.Lpos j
  have hlink : 9 * Real.sqrt N * αr ≤ (9 * Real.sqrt N + 2) * (αr + ρ) :=
    mul_le_mul (le_add_of_nonneg_right zero_le_two) (le_add_of_nonneg_right hρ) ha (by positivity)
  have hplaq : αr ≤ 9 * Real.sqrt N * αr := by
    have hN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
    exact le_mul_of_one_le_left ha (by linarith)
  refine ⟨V, ξ, hV, hξ, hVU.symm, hξZ.symm, ?_⟩
  constructor
  · intro μ z hz
    have p := hp μ μ hz
    have hb : (μ, z) ∈ bondsIn D := mem_bondsIn.2 ⟨p.1, p.2.1⟩
    rw [hVU (μ, z) hb]
    exact (patch_link_le s (hu (μ, z) hb)).trans
      (mul_le_mul_of_nonneg_right hlink (div_nonneg (a0_pos s.fine).le ht.le))
  · intro μ ν z hz
    have p := hp μ ν hz
    rw [plaq_congr_of_plaqIn (eqOnBondsIn_iff_eqOnBondsOf.1 hVU) p,
      hs_plaq_gauge_sub_one (u z).2]
    refine (h.plaqBoundHS μ ν z (p.mono hD)).trans ?_
    rw [← s.curvature_eq]
    exact mul_le_mul_of_nonneg_right (hplaq.trans hlink) (sq_nonneg _)
  · intro μ ν z hz
    have hval := (mul_le_mul_of_nonneg_left (Form1.norm_apply_le ξ μ z) ht.le).trans hsup
    have hgrad := patch_gradient_le hZ hD u hVU hξZ (hp μ ν hz)
    refine (add_le_add hval hgrad).trans ?_
    rw [← two_mul]
    exact mul_le_mul (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left ha)
      hρ (by positivity)

end Lattices.SeqDom.IsLocalShift

end CoreLean
