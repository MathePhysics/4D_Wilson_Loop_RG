module

public import CoreLean.BoxData3
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:box-data`(ii) at the bonds of the scale `0`

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-data`: "for `i = 0`, `𝖡_c = {c, c^{−1}}` … The value at `c` depends
on `𝐀` on `𝖡_c` only, which gives the last statement of (ii)."

`boxB_region_congr` and `boxB_deriv_local` cover the bonds of the scales `⩾ 1`; at a bond of the scale `0` the average
is the configuration itself (`Mpow … 0 = U`), so that `B^Z(𝐀)(c)` reads the moved configuration `e^{ia₀A(𝐀)}` at the
bond `c` only, and with it `𝐀` at `c` (`moveC_nearA_congr`).
* `boxB_region_congr0`, `boxB_deriv_local0`;
* `zone_scale_le`, `boxB_deriv_far`: the first end of a bond at which `δB^Z` does not vanish is at a distance of at least
  `d − (3/2)a_j` from `X`, `d` the distance from `X` to the bonds at which `δ𝐀` does not vanish. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge LevelsBridge AxialStraightLattice BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`B^Z(𝐀)(c)` at a bond of the scale `0` reads `𝐀` at `c` only.** -/
theorem boxB_region_congr0 {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    (j : ℕ) (hj : j ≤ S.k) (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = 0) (h A A' : Form1 N (SequenceAverages.N0 S))
    (hAA : A cb.val.2.2 (crd (zoneT S Q Z j hj) 0 cb.val.2.1) = A' cb.val.2.2 (crd (zoneT S Q Z j hj) 0 cb.val.2.1)) :
    boxB Q Z j hj h A cb = boxB Q Z j hj h A' cb := by
  have hcfg : layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj)
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))) cb =
      layerData (zoneT S Q Z j hj) (supportedConfigValue (zoneT S Q Z j hj)
        (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A')))) cb := by
    obtain ⟨⟨j', p, μ⟩, hLB⟩ := cb
    simp only [LBond.scale] at hsc hAA
    subst hsc
    unfold layerData averaged
    simp only [LBond.scale, MultiscaleAverages.Mpow]
    unfold supportedConfigValue
    by_cases hb : (μ, crd (zoneT S Q Z j hj) 0 p) ∈
        supportBondSet (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
    · simp only [hb, ↓reduceDIte]
      unfold restrictSupport
      exact moveC_nearA_congr S h A A' μ _ hAA
    · simp only [hb, ↓reduceDIte]
  unfold boxB supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds (zoneT S Q Z j hj)
      (SeqDom.ef (zoneT S Q Z j hj) '' (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
  · simp only [hcb, ↓reduceIte]
    unfold supportDeviationMatrix supportData
    rw [hcfg]
  · simp only [hcb, ↓reduceIte]

/-- **`DB^Z(𝐀)[δ𝐀](c) = 0` at a bond `c` of the scale `0` if `δ𝐀` vanishes at `c`** (as `boxB_deriv_local`). -/
theorem boxB_deriv_local0 {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    (j : ℕ) (hj : j ≤ S.k) (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = 0)
    (h A δA : Form1 N (SequenceAverages.N0 S)) (hδ : δA cb.val.2.2 (crd (zoneT S Q Z j hj) 0 cb.val.2.1) = 0) :
    fderiv ℂ (boxB Q Z j hj h) A δA cb = 0 := by
  by_cases hd : DifferentiableAt ℂ (boxB Q Z j hj h) A
  · have hline : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA)) (fderiv ℂ (boxB Q Z j hj h) A δA) 0 := by
      have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
      have h2 : HasFDerivAt (boxB Q Z j hj h) (fderiv ℂ (boxB Q Z j hj h) A) (A + (0 : ℂ) • δA) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hc : HasDerivAt (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA) cb)
        (fderiv ℂ (boxB Q Z j hj h) A δA cb) 0 := hasDerivAt_pi.1 hline cb
    have hconst : (fun ε : ℂ => boxB Q Z j hj h (A + ε • δA) cb) = fun _ => boxB Q Z j hj h A cb := by
      funext ε
      refine boxB_region_congr0 Q Z j hj cb hsc h _ _ ?_
      show A _ _ + ε • δA _ _ = A _ _
      rw [hδ, smul_zero, add_zero]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- **The scale of a layer bond of the box is at most `j`**: the domains `Ω_i(Z)` of the scales `i > j` are empty. -/
theorem zone_scale_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (cb : LBond (zoneT S Q Z j hj)) : cb.scale ≤ j := by
  by_contra hlt
  push Not at hlt
  have h := cb.2.2.2.1
  have hlt' : j < cb.val.1 := hlt
  have hE : (zoneT S Q Z j hj).Ω cb.val.1 = ∅ := by
    show (if cb.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc Z cb.val.1 else ∅) = ∅
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
  rw [hE] at h
  rcases h with h | h <;> exact h

open Classical in
/-- **`δB^Z(c) ≠ 0` only far from `X`**: if `δ𝐀` vanishes at the bonds whose first end is at a distance of less than `d`
from `X`, and `DB^Z(𝐀)[δ𝐀](c) ≠ 0`, then the first end of `c` is at a distance of at least `d − (3/2)a_j` from every
point of `X` (`boxB_deriv_local`, `boxB_deriv_local0`; the region of a bond of the scale `J ⩽ j` lies within `(3/2)a_J`
of its first end, `bond_region_distance`). -/
theorem boxB_deriv_far {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (h A δA : Form1 N (SequenceAverages.N0 S))
    {X : Set (Tor (ellT S.L S.mT))} {d : ℝ}
    (hδA : ∀ μ x, (∃ y ∈ X, dist (S.ef x) y < d) → δA μ x = 0)
    (cb : LBond (zoneT S Q Z j hj)) (hcb : fderiv ℂ (boxB Q Z j hj h) A δA cb ≠ 0) (y : Tor (ellT S.L S.mT))
    (hy : y ∈ X) : d - 3 / 2 * sp S.L S.k j ≤ dist cb.val.2.1 y := by
  by_contra hlt
  push Not at hlt
  let T := zoneT S Q Z j hj
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  rcases Nat.eq_zero_or_pos cb.scale with h0 | hpos
  · refine hcb (boxB_deriv_local0 Q Z j hj cb h0 h A δA (hδA _ _ ⟨y, hy, ?_⟩))
    have e : S.ef (crd T 0 cb.val.2.1) = cb.val.2.1 := LayerBump.ef_initialFine T cb
    rw [e]
    have : dist cb.val.2.1 y < d := by linarith only [hlt, hspj]
    exact this
  · refine hcb (boxB_deriv_local Q Z j hj hmT cb hpos h A δA fun b hb => ?_)
    obtain ⟨x', r₀, -, hbx⟩ := hb
    have hJ : cb.scale ≤ T.k := cb.2.1
    have hp : cb.val.2.1 ∈ T.TL cb.scale := cb.2.2.1
    have hlev : levelPoint T cb.scale (crd T cb.scale cb.val.2.1) = cb.val.2.1 :=
      RetainedGauge.levelPoint_crd T hJ hp
    have h1 := bond_region_distance T hJ cb.val.2.2 (crd T cb.scale cb.val.2.1) x' r₀ false
    simp only [Bool.false_eq_true, ite_false, hlev] at h1
    have hJj : sp S.L S.k cb.scale ≤ sp S.L S.k j := Lattices.SeqDom.sp_mono S (zone_scale_le Q Z hj cb)
    have h1' : dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T cb.scale cb.val.2.1 σ).val)
        cb.scale 0) 0 x')) cb.val.2.1 ≤ 3 / 2 * sp S.L S.k cb.scale := h1
    refine hδA _ _ ⟨y, hy, ?_⟩
    rw [hbx]
    calc dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (crd T cb.scale cb.val.2.1 σ).val)
          cb.scale 0) 0 x')) y ≤ dist (S.ef (img (hS T) (baseOf (hS T) T.mT T.k
          (fun σ => (crd T cb.scale cb.val.2.1 σ).val) cb.scale 0) 0 x')) cb.val.2.1 + dist cb.val.2.1 y :=
          dist_triangle _ _ _
      _ < d := by linarith only [h1', hJj, hlt]

end RetainedSmallField
end CoreLean

end
