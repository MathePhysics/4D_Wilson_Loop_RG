module

public import CoreLean.BoxTerms3

@[expose] public section

/-! # `lem:box-terms`(iii): the bonds below the top layer of a box are far from the set of a term

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-terms`(iii), "the difference": "A bond of a layer `i < j` of
`𝐁_j(Z)` has an end in the layer `i` of the minimal sequence of `Z`, outside its top domain, hence within the
`ℓ^∞`-distance `16M_ca_j` of the complement of `Z` …, while the points of `X ⊂ Z^{∼−1}` … are at a distance of at least
`Ma_m` from this complement. … the supports of `E₁` and `E₂` are at an `ℓ¹`-distance of at least
`Ma_m − 16M_ca_j − a_j ⩾ ½Ma_m` from `X`."

`E₁` and `E₂` vanish at the retained bonds of the top layer; at every other bond `c` of the box the first end is near the
complement of `Z` (`zone_bad_near`): if `c` is not retained, an end of `c` lies outside `Z` (the ends being lattice
points, `mem_img_of_TL`), and the other is within `a_j`; if `c` is retained of a scale `i < j`, its first end lies outside
`Ω_{i+1}(Z)`, hence within `D_{i+1} < Ma_{j−1}` of the complement of `Z` (`minimalDomain_deep`, `minDepth_bound`).
With `X` at the depth `½Ma_m` in `Z` (the depth of `lem:box-function` here), the distance from `X` is at least
`½Ma_m − Ma_{j−1} − a_j ⩾ ⅛Ma_m` (`Ma_{j−1} ⩽ Ma_m/L`, `a_j ⩽ Ma_m/60`): `box_supportDist_far`, in the unit `a_j` of
`supportDist`. The core's `½Ma_m` is here `⅛Ma_m`, the depth of `X` being `½Ma_m` and the bound of the domains `Ma_{j−1}`.
* `mem_img_of_TL`, `zone_bad_near`, `box_supportDist_far`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- A lattice point of `Z` is the image of a site of `Z`. -/
lemma mem_img_of_TL (T : SeqDom) {i : ℕ} {p : Tor (ellT T.L T.mT)} (hp : p ∈ T.TL i) {Z : Set (Tor (ellT T.L T.mT))}
    (hZ : p ∈ Z) : p ∈ T.ef '' (T.ef ⁻¹' Z) := by
  have h0 := LayerBump.ef_crd0 T (SFBounds.T_zero_of_mem T hp)
  exact ⟨crd T 0 p, by show T.ef (crd T 0 p) ∈ Z; rw [h0]; exact hZ, h0⟩

/-- **A bond of the box which is not a retained bond of the top layer has its first end near the complement of `Z`.** -/
theorem zone_bad_near {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {Z : Set (Tor (ellT S.L S.mT))} {j : ℕ} (hj1 : 1 ≤ j)
    (hj : j ≤ S.k) (cb : LBond (zoneT S Q Z j hj))
    (hcb : ¬ (cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) ∧
      cb.scale = j)) :
    ∃ w ∉ Z, dist cb.val.2.1 w < gridSide S (S.L ^ S.mM) (j - 1) + sp S.L S.k j := by
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hg := gridSide_pos S S.mM (j - 1)
  by_cases hr : cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z))
  · -- a retained bond below the top layer
    have hne : cb.scale ≠ j := fun h => hcb ⟨hr, h⟩
    have hlt : cb.val.1 < j := lt_of_le_of_ne (zone_scale_le Q Z hj cb) hne
    have hout : cb.val.2.1 ∉ (zoneT S Q Z j hj).Ω (cb.val.1 + 1) := cb.2.2.2.2.1
    have hΩ : (zoneT S Q Z j hj).Ω (cb.val.1 + 1) = minimalDomain S Q.P.m₁ Q.mc Z (cb.val.1 + 1) := by
      show (if cb.val.1 + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc Z (cb.val.1 + 1) else ∅) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    rw [hΩ] at hout
    by_contra hfar
    push Not at hfar
    refine hout (minimalDomain_deep S Q.P.m₁ Q.mc Z (cb.val.1 + 1) (by omega) _ fun w hw => ?_)
    have hb := minDepth_bound S Q.m₁_le hM (i := cb.val.1 + 1) (by omega) (show cb.val.1 + 1 ≤ (j - 1) + 1 by omega)
    have hc := gridSide_pos S Q.mc (cb.val.1 + 1)
    have := hfar w hw
    have h2 : minDepth S Q.P.m₁ Q.mc (cb.val.1 + 1) < dist cb.val.2.1 w := by linarith
    exact h2
  · -- a bond with an end outside `Z`
    have hp : cb.val.2.1 ∈ (zoneT S Q Z j hj).TL cb.val.1 := cb.2.2.1
    simp only [retainedLayerBonds, Set.mem_ofPred_eq, not_and_or] at hr
    rcases hr with h | h
    · refine ⟨cb.val.2.1, fun hZ => h (mem_img_of_TL _ hp hZ), ?_⟩
      rw [dist_self]; linarith
    · refine ⟨(zoneT S Q Z j hj).bend cb.val.1 cb.val.2.1 cb.val.2.2,
        fun hZ => h (mem_img_of_TL _ (Lattices.SeqDom.bend_mem _ hp _) hZ), ?_⟩
      have h1 : dist cb.val.2.1 ((zoneT S Q Z j hj).bend cb.val.1 cb.val.2.1 cb.val.2.2) ≤
          sp S.L S.k cb.val.1 := Lattices.SeqDom.dist_bend _ _ _ _
      have h2 : sp S.L S.k cb.val.1 ≤ sp S.L S.k j := Lattices.SeqDom.sp_mono S (zone_scale_le Q Z hj cb)
      linarith

/-- **The decay factor of a direction which vanishes at the retained bonds of the top layer** of the box `Z`, for a
set `X` at the depth `½Ma_m` in `Z`: `e^{−δ supportDist}‖E‖ ⩽ e^{−δ·Ma_m/(8a_j)}‖E‖`. -/
theorem box_supportDist_far {hG : G.LieInput} {S : SeqDom} {V : Type*} [NormedAddCommGroup V] (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {Z : Set (Tor (ellT S.L S.mT))} {j m : ℕ} (hj1 : 1 ≤ j)
    (hjm : j ≤ m) (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hfarX : ∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w)
    (hX : ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ X)
    (E : LBond (zoneT S Q Z j hj) → V)
    (hE : ∀ cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)),
      cb.scale = j → E cb = 0) {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ * supportDist (zoneT S Q Z j hj) X j E) * ‖E‖ ≤
      Real.exp (-δ * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * ‖E‖ := by
  by_cases h0 : E = 0
  · subst h0; simp
  obtain ⟨c, hc⟩ : ∃ c, E c ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  obtain ⟨x₀, hx₀⟩ := hX
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) j
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have he := eta_pos (k := S.k) S.Lpos
  -- `½Ma_m − Ma_{j−1} − a_j ⩾ ⅛Ma_m`
  have hm1 : 1 ≤ m := hj1.trans hjm
  obtain ⟨h60, hGm, -⟩ := gridSide_facts S Q hM hm1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hgm1 := gridSide_pos S S.mM (m - 1)
  have hgj : gridSide S (S.L ^ S.mM) (j - 1) ≤ gridSide S (S.L ^ S.mM) (m - 1) := by
    unfold gridSide
    exact mul_le_mul_of_nonneg_left (Lattices.SeqDom.sp_mono S (by omega)) (by positivity)
  have hspm : sp S.L S.k j ≤ sp S.L S.k m := Lattices.SeqDom.sp_mono S hjm
  have hgsp : gridSide S (S.L ^ S.mM) m = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k m := rfl
  have hspm' : 60 * sp S.L S.k m ≤ gridSide S (S.L ^ S.mM) m := by
    rw [hgsp]; push_cast
    exact mul_le_mul_of_nonneg_right h60 (Lattices.sp_pos (k := S.k) S.Lpos m).le
  have hkey : gridSide S (S.L ^ S.mM) m / 8 ≤
      gridSide S (S.L ^ S.mM) m / 2 - (gridSide S (S.L ^ S.mM) (j - 1) + sp S.L S.k j) := by
    have h1 : 3 * gridSide S (S.L ^ S.mM) (m - 1) ≤ gridSide S (S.L ^ S.mM) m := by
      rw [hGm]; nlinarith only [hL3, hgm1]
    have hG0 := gridSide_pos S S.mM m
    linarith only [h1, hgj, hspm, hspm', hG0]
  have hD : gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j) ≤ supportDist (zoneT S Q Z j hj) X j E := by
    refine le_csInf ⟨_, ⟨(x₀, c), ⟨hx₀, hc⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨x, c'⟩, ⟨hx, hc'⟩, rfl⟩
    have hbad : ¬ (c' ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) ∧
        c'.scale = j) := fun h => hc' (hE c' h.1 h.2)
    obtain ⟨w, hw, hdw⟩ := zone_bad_near Q hM hj1 hj c' hbad
    have h1 : gridSide S (S.L ^ S.mM) m / 2 ≤ dist (S.ef x) w := hfarX _ hx w hw
    have htri : dist (S.ef x) w ≤ dist (S.ef x) c'.val.2.1 + dist c'.val.2.1 w := dist_triangle _ _ _
    have hdw' : dist c'.val.2.1 w < gridSide S (S.L ^ S.mM) (j - 1) + sp S.L S.k j := hdw
    have hdist := WalkFamilies.dist_ef_le_dinf (S := zoneT S Q Z j hj) x (LayerBump.initialFine _ c')
    rw [LayerBump.ef_initialFine] at hdist
    have hd' : gridSide S (S.L ^ S.mM) m / 8 ≤ (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) * eta S.L S.k := by
      have : dist (S.ef x) c'.val.2.1 = (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) * eta S.L S.k := hdist
      have hdx : gridSide S (S.L ^ S.mM) m / 8 ≤ dist (S.ef x) c'.val.2.1 := by
        linarith only [h1, htri, hdw', hkey]
      exact hdx.trans_eq this
    show gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j) ≤
      (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) / (S.L : ℝ) ^ j
    rw [div_le_div_iff₀ (by positivity) hLj]
    have h2 := mul_le_mul_of_nonneg_right hd' hLj.le
    have e : (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) * eta S.L S.k * (S.L : ℝ) ^ j =
        (Blocks.dinf x (LayerBump.initialFine _ c') : ℝ) * sp S.L S.k j := by rw [hsp]; ring
    nlinarith only [h2, e, hspj]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith only [hD, hδ])) (norm_nonneg _)

end RetainedSmallField
end CoreLean

end
