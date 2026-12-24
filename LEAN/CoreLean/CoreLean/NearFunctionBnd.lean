module

public import CoreLean.NearFunctionDef
public import CoreLean.PolarisationDecayGeom

@[expose] public section

/-! # The bounds (b) of the near function, term by term

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(b): "by Proposition `prop:near-derivatives`(ii) and the
preceding paragraph they are holomorphic on the polydisc of the radius `2r` and satisfy the bounds of (b), with the rate
`δ₆ ⩾ δ`, `C_Φ/r = K₀`"; with the points of the graph of FINDINGS F589.

If every edge on which a direction `u` does not vanish has its point at the distance at least `D` from the points of a
set `X` within `(7/2)Ra_j` of `y_□`, then the distance of `X` from the support of `u` in the units of `a_j` is at least
`D/7` (`supportDist_ge_npt`, by `dist_npt_le`). Hence a bound of the derivatives with the weight `e^{−δ₆·supportDist}`,
as in `prop:near-derivatives`(ii), gives the bound of (b) with the weight `e^{−δD}` for `7δ ⩽ δ₆` (`bnd_of_decay`).
* `supportDist_ge_npt`, `bnd_of_decay`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k}

/-- **The distance of a set from the support of a direction, from the points of the graph.** -/
lemma supportDist_ge_npt {V : Type*} [Zero V] (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {X : Set (Tor (ellT S.L S.mT))} (hX : ∀ p ∈ X, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j)
    {x₀ : Site (SequenceAverages.N0 S)} (hx₀ : S.ef x₀ ∈ X) (u : LBond (zoneT S Q (cube0 S n k) j hj) → V)
    {D : ℝ} (hD : ∀ c, u c ≠ 0 → D ≤ infDist (npt S n k j c.val.2.1) (npt S n k j '' X)) (hu : ∃ c, u c ≠ 0) :
    D / 7 ≤ supportDist (zoneT S Q (cube0 S n k) j hj) X j u := by
  obtain ⟨c₀, hc₀⟩ := hu
  refine supportDist_ge (zoneT S Q (cube0 S n k) j hj) X j u ⟨x₀, c₀, hx₀, hc₀⟩ fun x cb hx hcb => ?_
  rw [dist_fine_bond]
  have h1 := hD cb hcb
  have h2 : infDist (npt S n k j cb.val.2.1) (npt S n k j '' X) ≤
      dist (npt S n k j cb.val.2.1) (npt S n k j (S.ef x)) :=
    infDist_le_dist_of_mem (mem_image_of_mem _ hx)
  have h3 := dist_npt_le k hℓ (w := cb.val.2.1) (p := S.ef x) (hX (S.ef x) hx)
  rw [dist_comm]
  have key : D ≤ 7 * (dist (cb.val.2.1 : Tor (ellT S.L S.mT)) (S.ef x) / sp S.L S.k j) := h1.trans (h2.trans h3)
  show D / 7 ≤ dist (cb.val.2.1 : Tor (ellT S.L S.mT)) (S.ef x) / sp S.L S.k j
  linarith

/-- **The bound (b) of a term from the decay of its derivatives** (see the module documentation). -/
lemma bnd_of_decay (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    {X : Set (Tor (ellT S.L S.mT))} (hX : ∀ p ∈ X, ‖p - cornerPt S n k‖ ≤ 7 / 2 * ngR S n j * sp S.L S.k j)
    {x₀ : Site (SequenceAverages.N0 S)} (hx₀ : S.ef x₀ ∈ X)
    (W : (LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) → ℂ) {Φ Cr δ δ₆ r : ℝ}
    (hΦ : 0 ≤ Φ) (hCr : 0 ≤ Cr) (hδ0 : 0 ≤ δ) (hδ : 7 * δ ≤ δ₆)
    (hdec : ∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ r →
      ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) (i₀ : Fin m),
        ‖iteratedFDeriv ℂ m W B v‖ ≤ Cr ^ m * Φ *
          Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j hj) X j (v i₀)) * ∏ i, ‖v i‖)
    (m : ℕ) (hm1 : 1 ≤ m) (hm4 : m ≤ 4) (B : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG)
    (hB : ‖B‖ ≤ r) (Bs : Fin m → LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) (i : Fin m) (D : ℝ)
    (hD : ∀ c, Bs i c ≠ 0 → D ≤ infDist (npt S n k j c.val.2.1) (npt S n k j '' X)) :
    ‖iteratedFDeriv ℂ m W B Bs‖ ≤ Φ * Cr ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖ := by
  by_cases hu : ∃ c, Bs i c ≠ 0
  · have hs := supportDist_ge_npt (Q := Q) hℓ hX hx₀ (Bs i) hD hu
    have hs0 : 0 ≤ supportDist (zoneT S Q (cube0 S n k) j hj) X j (Bs i) := by
      unfold supportDist
      exact Real.sInf_nonneg fun _ ⟨p, _, hp⟩ => by rw [← hp]; positivity
    have hexp : Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j hj) X j (Bs i)) ≤ Real.exp (-δ * D) := by
      refine Real.exp_le_exp.2 ?_
      by_cases hD0 : D ≤ 0
      · have : 0 ≤ δ₆ * supportDist (zoneT S Q (cube0 S n k) j hj) X j (Bs i) :=
          mul_nonneg (by linarith) hs0
        nlinarith
      · push Not at hD0
        nlinarith
    refine (hdec m hm1 (by omega) B hB Bs i).trans ?_
    have hP : 0 ≤ ∏ j, ‖Bs j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    calc Cr ^ m * Φ * Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j hj) X j (Bs i)) * ∏ i, ‖Bs i‖
        ≤ Cr ^ m * Φ * Real.exp (-δ * D) * ∏ i, ‖Bs i‖ := by gcongr
      _ = Φ * Cr ^ m * Real.exp (-δ * D) * ∏ j, ‖Bs j‖ := by ring
  · push Not at hu
    have h0 : Bs i = 0 := funext hu
    have : iteratedFDeriv ℂ m W B Bs = 0 := by
      exact (iteratedFDeriv ℂ m W B).map_coord_zero i h0
    rw [this, norm_zero]
    have hP : 0 ≤ ∏ j, ‖Bs j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
    positivity

end RetainedSmallField
end CoreLean

end
