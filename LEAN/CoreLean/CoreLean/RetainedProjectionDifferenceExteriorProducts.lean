module

public import CoreLean.RetainedProjectionDifferenceProducts
public import CoreLean.RetainedProjectionDifferenceExterior

@[expose] public section

/-! The two exterior products for either sequence and either endpoint. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "spacing[" y "]" => (SequenceAverages.a0 S * aB S y)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

private theorem exterior_products_identity {R : Type*} [Ring R] (L A J C Q P H : R)
    (h : H = 1 - J) :
    L * (A * ((1 - J) * C + J * C * (1 - J)) * Q) * P =
      L * (A * (H * C * 1) * Q) * P + L * (A * (J * C * H) * Q) * P := by
  rw [h]
  simp only [mul_one, mul_add, add_mul]

include hG in
/-- Either complementary intermediate block gives a gain from the
separated endpoint, uniformly in the scalar orders. -/
theorem retained_projection_exterior_products
    (U : Config N (SequenceAverages.N0 S)) (L C R : Op) (χ : Fine → ℝ)
    (hχ : ∀ x, |χ x| ≤ 1) (ho : ∀ x, |1 - χ x| ≤ 1)
    (y p : Bp S) (g : Form) (hg : ∀ z, g z ∈ G.lieC) (hs : ∀ z ∉ blk[p], g z = 0)
    {bL bC bR ρ cSum D : ℝ} {l r : ℤ}
    (hbL : 0 ≤ bL) (hbC : 0 ≤ bC) (hbR : 0 ≤ bR)
    (hρ : 0 ≤ ρ) (hr : r.natAbs ≤ 2)
    (hε : 6 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hSum : ∀ z : Bp S, ∑ w : Bp S, Real.exp (-(ρ / 4 * dB S z w)) ≤ cSum)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hLie : ∀ (f : Form) z, C f z ∈ G.lieC)
    (hC : BB (fun y => spacing[y]) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ)
    (hL : RetainedProjectionSourceBound G L bL ρ l) (hR : RetainedProjectionSourceBound G R bR ρ r)
    (hFar : (∀ u : Bp S, 1 - χ u.1 ≠ 0 → D ≤ dB S y u) ∨
      (∀ u : Bp S, 1 - χ u.1 ≠ 0 → D ≤ dB S u p)) :
    let J : Op := hmulL χ
    nrmB S ((L * (Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U) * R) g) y ≤
      8 * cSum^2 * (S.L : ℝ)^6 * (bL * bC * bR) * Real.exp (-(ρ / 4 * D)) * spacing[y]^(l + (-4 + r)) *
        Real.exp (-(ρ / 4 * dB S y p)) * ‖g‖ := by
  classical
  intro J
  let φ : Fine → ℝ := fun z => 1 - χ z
  let H : Op := hmulL φ
  let I := Finset.univ.filter fun u : Bp S => χ u.1 ≠ 0
  let O := Finset.univ.filter fun u : Bp S => φ u.1 ≠ 0
  have hH : H = 1 - J := by
    refine LinearMap.ext fun f => funext fun z => ?_
    change (((1 - χ z : ℝ) : ℂ) • f z) = f z - ((χ z : ℝ) : ℂ) • f z
    rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  have hOne : hmulL (fun _ : Fine => (1 : ℝ)) = (1 : Op) := by
    refine LinearMap.ext fun f => funext fun z => ?_
    change ((1 : ℝ) : ℂ) • f z = f z
    rw [Complex.ofReal_one, one_smul]
  have hV1 : BB (fun y => spacing[y]) (dB S) (H * C * 1 : Op) (nrmD S) (nrmD S)
      O Finset.univ bC (-4) ρ := by
    have h := retained_projection_cut_data C φ (fun _ => 1) ho (by simp) hbC hC
    have hu : (Finset.univ.filter fun _ : Bp S => (1 : ℝ) ≠ 0) = Finset.univ := by
      ext u
      simp
    rw [hOne, hu] at h
    exact h
  have hV2 : BB (fun y => spacing[y]) (dB S) (J * C * H : Op) (nrmD S) (nrmD S)
      I O bC (-4) ρ := retained_projection_cut_data C χ φ hχ ho hbC hC
  have hNear (u v : Bp S) (huv : φ u.1 ≠ 0 ∨ φ v.1 ≠ 0) :
      D ≤ dB S y u + dB S u v + dB S v p := by
    have ha := S.dF_triangle y.1 u.1 v.1
    have hb := S.dF_triangle u.1 v.1 p.1
    have h1 := dB_nonneg S y u
    have h2 := dB_nonneg S u v
    have h3 := dB_nonneg S v p
    change dB S y v ≤ dB S y u + dB S u v at ha
    change dB S u p ≤ dB S u v + dB S v p at hb
    rcases hFar with h | h <;> rcases huv with hu | hv
    · linarith only [h u hu, h2, h3]
    · linarith only [h v hv, ha, h3]
    · linarith only [h u hu, hb, h1]
    · linarith only [h v hv, h1, h2]
  have hL' (u : Bp S) (f : Form) (hf : ∀ z, f z ∈ G.lieC) (hfs : ∀ z ∉ blk[u], f z = 0) :
      nrmB S (L f) y ≤ bL * spacing[y]^l * Real.exp (-(ρ * dB S y u)) * ‖f‖ := by
    have hpos := zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)) l
    refine nrmB_le_of (by positivity) fun x hx => ?_
    exact RetainedProjectionSourceBound.single_block hbL hL y u x hx f hf hfs
  have hR' (v : Bp S) :
      nrmB S (R g) v ≤ bR * spacing[v]^r * Real.exp (-(ρ * dB S v p)) * ‖g‖ := by
    have hpos := zpow_pos (mul_pos (SequenceAverages.a0_pos S) (aB_pos S v)) r
    refine nrmB_le_of (by positivity) fun x hx => ?_
    exact RetainedProjectionSourceBound.single_block hbR hR v p x hx g hg hs
  have h1 := retained_projection_product_term hG U L (H * C * 1) R O Finset.univ y p g
    hbL hbC hbR hρ hr hε hSum (fun u hu v _ => hNear u v (Or.inl (Finset.mem_filter.mp hu).2))
    hW (fun f z => (G.lieCSubmodule hG).smul_mem ((φ z : ℝ) : ℂ) (hLie ((1 : Op) f) z))
    hV1 (fun u _ => hL' u) (fun v _ => hR' v)
  have h2 := retained_projection_product_term hG U L (J * C * H) R I O y p g
    hbL hbC hbR hρ hr hε hSum (fun u _ v hv => hNear u v (Or.inr (Finset.mem_filter.mp hv).2))
    hW (fun f z => (G.lieCSubmodule hG).smul_mem ((χ z : ℝ) : ℂ) (hLie (H f) z))
    hV2 (fun u _ => hL' u) (fun v _ => hR' v)
  rw [exterior_products_identity L (Qsd S U) J C (Qd S U) R H hH, LinearMap.add_apply]
  exact ((nrmB_add_le _ _ y).trans (add_le_add h1 h2)).trans_eq (by ring)

end

end CoreLean.WalkLocal
