module

public import CoreLean.NearDataF
public import CoreLean.NearDataLat
public import CoreLean.NearGraph

@[expose] public section

/-! # `lem:near-part-space`: the locality of the data

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The sizes of the data": "the value of the data at a
bond depends on the field in the blocks of its ends".

* `nearB_region_congr`: the data `B(𝐀)(c)` at a layer bond `c` of the scale `⩾ 1` read `𝐀` on the bonds `𝖡_c` of the
  region of `c` only (as `nearF_region_congr`, for the moved configuration `e^{ia₀A(𝐀)}` of `def:near-data`);
* `nearB_deriv_local`: hence `DB(𝐀)[δ𝐀](c) = 0` if `δ𝐀` vanishes on `𝖡_c`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge LevelsBridge AxialStraightLattice BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The moved configuration `e^{ia₀A(𝐀)}` at a bond reads `𝐀` at the bond only. -/
lemma moveC_nearA_congr (S : SeqDom) (h A A' : Form1 N (SequenceAverages.N0 S)) (ρ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (e : A ρ x = A' ρ x) :
    AverageHolo.moveC (fun _ _ => (1 : Matˣ)) (aC S • nearA h A) ρ x =
      AverageHolo.moveC (fun _ _ => (1 : Matˣ)) (aC S • nearA h A') ρ x := by
  unfold AverageHolo.moveC nearA
  simp only [Pi.smul_apply]
  rw [e]

open Classical in
/-- **`B(𝐀)(c)` reads `𝐀` on the bonds `𝖡_c` only.** -/
theorem nearB_region_congr {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (cb : LBond (nearT S Q n k j hj))
    (hsc : 1 ≤ cb.scale) (h A A' : Form1 N (SequenceAverages.N0 S))
    (hAA : ∀ b ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2, A b.1 b.2 = A' b.1 b.2) :
    nearB Q n k j hj h A cb = nearB Q n k j hj h A' cb := by
  obtain ⟨d, hd⟩ : ∃ d, cb.scale = d + 1 := ⟨cb.scale - 1, by omega⟩
  have hjk : d + 1 ≤ (nearT S Q n k j hj).k := hd ▸ cb.2.1
  have hcfg : layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))) cb =
      layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A')))) cb := by
    unfold layerData
    obtain ⟨⟨j', p, μ⟩, hLB⟩ := cb
    simp only [LBond.scale] at hd hsc hAA ⊢
    subst hd
    refine averaged_region_congr (nearT S Q n k j hj) (by exact hmT) hjk μ (crd (nearT S Q n k j hj) (d + 1) p) _ _
      fun ρ x hx hx' => ?_
    unfold supportedConfigValue
    by_cases hb : (ρ, img (hS (nearT S Q n k j hj)) (baseOf (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT
        (nearT S Q n k j hj).k (fun σ => (crd (nearT S Q n k j hj) (d + 1) p σ).val) (d + 1) 0) 0 x) ∈
        supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    · simp only [hb, ↓reduceDIte]
      have e := hAA (ρ, img (hS (nearT S Q n k j hj)) (baseOf (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT
        (nearT S Q n k j hj).k (fun σ => (crd (nearT S Q n k j hj) (d + 1) p σ).val) (d + 1) 0) 0 x) ⟨x, hx, hx', rfl⟩
      unfold restrictSupport
      exact moveC_nearA_congr S h A A' ρ _ e
    · simp only [hb, ↓reduceDIte]
  unfold nearB supportDeviation
  by_cases hcb : cb ∈ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k))
  · simp only [hcb, ↓reduceIte]
    unfold supportDeviationMatrix supportData
    rw [hcfg]
  · simp only [hcb, ↓reduceIte]

/-- **`DB(𝐀)[δ𝐀](c) = 0` if `δ𝐀` vanishes on `𝖡_c`.** If `B` is not differentiable at `𝐀` the derivative is `0`;
otherwise it is the derivative at `0` of `ε ↦ B(𝐀 + εδ𝐀)(c)`, which is constant by `nearB_region_congr`. -/
theorem nearB_deriv_local {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) (hmT : 2 ≤ S.mT) (cb : LBond (nearT S Q n k j hj))
    (hsc : 1 ≤ cb.scale) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hδ : ∀ b ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2, δA b.1 b.2 = 0) :
    fderiv ℂ (nearB Q n k j hj h) A δA cb = 0 := by
  by_cases hd : DifferentiableAt ℂ (nearB Q n k j hj h) A
  · have hline : HasDerivAt (fun ε : ℂ => nearB Q n k j hj h (A + ε • δA)) (fderiv ℂ (nearB Q n k j hj h) A δA) 0 := by
      have h1 : HasDerivAt (fun ε : ℂ => A + ε • δA) δA 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δA).const_add A
      have h2 : HasFDerivAt (nearB Q n k j hj h) (fderiv ℂ (nearB Q n k j hj h) A) (A + (0 : ℂ) • δA) := by
        simpa using hd.hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have hc : HasDerivAt (fun ε : ℂ => nearB Q n k j hj h (A + ε • δA) cb)
        (fderiv ℂ (nearB Q n k j hj h) A δA cb) 0 := hasDerivAt_pi.1 hline cb
    have hconst : (fun ε : ℂ => nearB Q n k j hj h (A + ε • δA) cb) = fun _ => nearB Q n k j hj h A cb := by
      funext ε
      refine nearB_region_congr Q n k j hj hmT cb hsc h _ _ fun b hb => ?_
      have e := hδ b hb
      show A b.1 b.2 + ε • δA b.1 b.2 = A b.1 b.2
      rw [e, smul_zero, add_zero]
    rw [hconst] at hc
    exact hc.unique (hasDerivAt_const 0 _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

variable {S : SeqDom} {hG : G.LieInput}

/-- **The region of a bond of `Q` whose first end is outside `□` is outside the cube of the side `(4/3)Ma_n`**: the
first end `y₀ + a_jy` with `|y − q|_∞ > R` is at the `ℓ^∞`-distance `> Ra_j = Ma_n` from `y_□`, the sites of `𝖡_c` lie
within `(3/2)a_j` of it (`region_site_dist`), and `(3/2)a_j ⩽ (1/3)Ra_j` since `R ⩾ 54`. -/
lemma region_far (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hjn : j ≤ n)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (b : BondQ nq (ngR S n j)) (hb : lpt b.1.1 ∉ RetainedNear.cube nq (ngR S n j)) :
    ∀ x ∈ regionBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) j (shiftPt (S := S) n k j b.1.1) b.1.2,
      2 / 3 * stepSide S n < ‖S.ef x.2 - cornerPt S n k‖ := by
  intro x hx
  have ha := sp_pos' (S := S) j
  have hR := ngR_ge_one S n j
  -- `R ⩾ 54`
  have hR54 : (54 : ℝ) ≤ ngR S n j := by
    have h1 : ((2 * (27 + S.L) * S.L ^ Q.mc : ℕ) : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hM
    push_cast at h1
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hLc : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
    have hLn : (S.L : ℝ) ^ S.mM ≤ ngR S n j := by
      unfold ngR; exact pow_le_pow_right₀ hL1 (Nat.le_add_right _ _)
    nlinarith
  -- the first end is outside `□`
  have hy4 : ∀ ν, |(b.1.1 ν : ℝ) - 1 / 2| ≤ 4 * ngR S n j := (inCube_bound b.2).1
  obtain ⟨i, hi⟩ : ∃ i, ngR S n j < |(b.1.1 i : ℝ) - 1 / 2| := by
    by_contra hcon
    push Not at hcon
    exact hb fun i => by simpa [lpt_apply, nq_apply] using hcon i
  have hw7 : ‖shiftPt (S := S) n k j b.1.1 - cornerPt S n k‖ ≤ 7 * ngR S n j * sp S.L S.k j :=
    (shiftPt_dist k j hy4).trans (by nlinarith)
  have hy2 : ∀ ν, 2 * |(b.1.1 ν : ℝ)| * sp S.L S.k j < ellT S.L S.mT := fun ν => by
    have h := hy4 ν
    have : |(b.1.1 ν : ℝ)| ≤ 4 * ngR S n j + 1 / 2 := by
      have := abs_sub_abs_le_abs_sub (b.1.1 ν : ℝ) (1 / 2); rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    nlinarith
  have e := abs_ncoord k hℓ hw7 i
  rw [ncoord_shift n k j hy2 i] at e
  have hfar : ngR S n j * sp S.L S.k j < ‖shiftPt (S := S) n k j b.1.1 - cornerPt S n k‖ := by
    have h1 : ‖(shiftPt (S := S) n k j b.1.1 - cornerPt S n k) i‖ ≤ ‖shiftPt (S := S) n k j b.1.1 - cornerPt S n k‖ :=
      norm_le_pi_norm _ i
    have h2 : ngR S n j * sp S.L S.k j < |(b.1.1 i : ℝ) - 1 / 2| * sp S.L S.k j :=
      mul_lt_mul_of_pos_right hi ha
    linarith
  -- the sites of the region
  have hd := (region_site_dist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (hjn.trans hnk)
    (shiftPt_mem k hjn b.1.1) b.1.2 x hx).1
  have hd' : dist (S.ef x.2) (shiftPt (S := S) n k j b.1.1) ≤ 3 / 2 * sp S.L S.k j := hd
  have htri : ‖shiftPt (S := S) n k j b.1.1 - cornerPt S n k‖ ≤
      ‖S.ef x.2 - cornerPt S n k‖ + dist (S.ef x.2) (shiftPt (S := S) n k j b.1.1) := by
    rw [dist_eq_norm]
    have := norm_sub_le (S.ef x.2 - cornerPt S n k) (S.ef x.2 - shiftPt (S := S) n k j b.1.1)
    rw [show S.ef x.2 - cornerPt S n k - (S.ef x.2 - shiftPt (S := S) n k j b.1.1) =
      shiftPt (S := S) n k j b.1.1 - cornerPt S n k by abel] at this
    exact this
  rw [stepSide_eq_ngR S hjn]
  have : 3 / 2 * sp S.L S.k j ≤ 1 / 3 * (ngR S n j * sp S.L S.k j) := by nlinarith
  linarith

/-- **`δB` vanishes at the bonds of `Q` whose first end is outside `□`**, for a direction `δ𝐀` which vanishes at the
bonds whose first ends are at an `ℓ^∞`-distance of more than `(2/3)Ma_n` from `y_□`. -/
theorem deltaB_far (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j)
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hmT : 2 ≤ S.mT) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hδA : ∀ μ x, 2 / 3 * stepSide S n < ‖S.ef x - cornerPt S n k‖ → δA μ x = 0)
    (b : BondQ nq (ngR S n j)) (hb : lpt b.1.1 ∉ RetainedNear.cube nq (ngR S n j)) :
    fderiv ℂ (nearB Q n k j (hjn.trans hnk) h) A δA (nBond Q hnk k hjn hM b) = 0 :=
  nearB_deriv_local Q n k j (hjn.trans hnk) hmT (nBond Q hnk k hjn hM b) hj1 h A δA fun x hx =>
    hδA x.1 x.2 (region_far Q hnk k hjn hM hℓ b hb x hx)

end RetainedSmallField
end CoreLean

end
