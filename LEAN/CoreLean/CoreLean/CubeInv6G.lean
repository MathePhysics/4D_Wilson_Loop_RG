module

public import CoreLean.CubeInv6
public import CoreLean.CubeInv5G

@[expose] public section

/-! # `lem:cube-terms`(v) on the set with two radii, for the constants of `G`

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v), last sentence: "the argument applies with `c ∈ G`, for
which the first identity of this step suffices". `boxInt_conj_two_G` is `boxInt_conj_two` for `c = g ∈ G`, with the
derivatives of the function of the data by `inv_conj_two_deriv_G`; `boxInt_conj_two_good` is the statement for the
constants of `lem:cube-terms`(v) (`GoodConst`: `c = ge^{iμ}`, `g ∈ G`, `‖μ‖ ⩽ 1/8`): the conjugation by `e^{iμ}`
(`boxInt_conj_two`) and then by `g` (`boxInt_conj_two_G`, the data transformed by `e^{iμ}` having at most twice the norm).
* `boxInt_conj_two_G`, `boxInt_conj_two_good`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`boxInt_conj_two` for the constants of `G`** (see the module documentation). -/
theorem boxInt_conj_two_G (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (Nb : Set (LBond (zoneT S Q Z j hj))) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ F B)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ →
      ∀ g ∈ G.carrier, F (projL hG (fun i => Ad g (B i : Mat))) = F B)
    (g : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hg : g ∈ G.carrier) (h Ap δA : Form1 N (SequenceAverages.N0 S))
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) ∧
      (∀ cb, boxB Q Z j hj h ((t : ℂ) • Ap) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA cb ∈ G.lieC) ∧
      ‖restrictBonds Nb (boxB Q Z j hj h ((t : ℂ) • Ap))‖ < r₁ / (‖lieCProj hG‖ + 1) / 2 ∧
      ‖boxB Q Z j hj h ((t : ℂ) • Ap)‖ < r₂ / (‖lieCProj hG‖ + 1) / 2) :
    boxInt Q Z hj F (AdF1 (fun _ => g) h) (AdF1 (fun _ => g) Ap)
        (AdF1 (fun _ => g) δA) =
      boxInt Q Z hj F h Ap δA := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨hd, hl1, hl2, hn1, hn2⟩ := hpt t ht
  have hsm : (t : ℂ) • AdF1 (fun _ => g) Ap = AdF1 (fun _ => g) ((t : ℂ) • Ap) := by
    funext μ' x
    show (t : ℂ) • Ad (g) (Ap μ' x) = Ad (g) ((t : ℂ) • Ap μ' x)
    rw [Ad_smul]
  show fderiv ℂ F (projL hG (boxB Q Z j hj (AdF1 (fun _ => g) h)
      ((t : ℂ) • AdF1 (fun _ => g) Ap)))
      (projL hG (fderiv ℂ (boxB Q Z j hj (AdF1 (fun _ => g) h))
        ((t : ℂ) • AdF1 (fun _ => g) Ap) (AdF1 (fun _ => g) δA))) =
    fderiv ℂ F (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap))) (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA))
  rw [hsm, boxB_Ad Q Z hj hcol hRM _ h, boxB_Ad_deriv Q Z hj hcol hRM _ h _ δA hd, AdRowsCL_apply, AdRowsCL_apply]
  exact inv_conj_two_deriv_G hGc hG Nb F hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal g hg _ _ hl1 hl2 hn1 hn2

/-- **`boxInt_conj_two` for the constants of `lem:cube-terms`(v)** (see the module documentation). -/
theorem boxInt_conj_two_good (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (Nb : Set (LBond (zoneT S Q Z j hj))) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ F B)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ →
      ∀ g ∈ G.carrier, F (projL hG (fun i => Ad g (B i : Mat))) = F B)
    (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hgood : GoodConst G c) (h Ap δA : Form1 N (SequenceAverages.N0 S))
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) ∧
      (∀ cb, boxB Q Z j hj h ((t : ℂ) • Ap) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA cb ∈ G.lieC) ∧
      ‖restrictBonds Nb (boxB Q Z j hj h ((t : ℂ) • Ap))‖ < r₁ / (‖lieCProj hG‖ + 1) / 4 ∧
      ‖boxB Q Z j hj h ((t : ℂ) • Ap)‖ < r₂ / (‖lieCProj hG‖ + 1) / 4) :
    boxInt Q Z hj F (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) Ap)
        (AdF1 (fun _ => c) δA) =
      boxInt Q Z hj F h Ap δA := by
  obtain ⟨g, μ, hg, hμ, hμn, rfl⟩ := hgood
  set e := expU (Complex.I • μ) with he_def
  have he : e ∈ G.complexified := Subgroup.subset_closure ⟨μ, hμ, rfl⟩
  have hcomp : ∀ X : Form1 N (SequenceAverages.N0 S),
      AdF1 (fun _ => g * e) X = AdF1 (fun _ => g) (AdF1 (fun _ => e) X) := fun X =>
    funext fun μ' => funext fun x => by
      show Ad (g * e) (X μ' x) = Ad g (Ad e (X μ' x))
      rw [Ad_mul]
  rw [hcomp h, hcomp Ap, hcomp δA]
  -- the box data at the data transformed by `e`
  have hfun : boxB Q Z j hj (AdF1 (fun _ => e) h) =
      fun A' => AdRowsCL e (boxB Q Z j hj h (AdFormsCL e⁻¹ A')) := by
    funext A'
    have h1 := boxB_Ad Q Z hj hcol hRM e h (AdFormsCL e⁻¹ A')
    rwa [AdFormsCL_apply, AdF1_const_inv] at h1
  have hpt' : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℂ (boxB Q Z j hj (AdF1 (fun _ => e) h)) ((t : ℂ) • AdF1 (fun _ => e) Ap) ∧
      (∀ cb, boxB Q Z j hj (AdF1 (fun _ => e) h) ((t : ℂ) • AdF1 (fun _ => e) Ap) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q Z j hj (AdF1 (fun _ => e) h)) ((t : ℂ) • AdF1 (fun _ => e) Ap)
        (AdF1 (fun _ => e) δA) cb ∈ G.lieC) ∧
      ‖restrictBonds Nb (boxB Q Z j hj (AdF1 (fun _ => e) h) ((t : ℂ) • AdF1 (fun _ => e) Ap))‖ <
        r₁ / (‖lieCProj hG‖ + 1) / 2 ∧
      ‖boxB Q Z j hj (AdF1 (fun _ => e) h) ((t : ℂ) • AdF1 (fun _ => e) Ap)‖ < r₂ / (‖lieCProj hG‖ + 1) / 2 := by
    intro t ht
    obtain ⟨hd, hl1, hl2, hn1, hn2⟩ := hpt t ht
    have hsm : (t : ℂ) • AdF1 (fun _ => e) Ap = AdF1 (fun _ => e) ((t : ℂ) • Ap) := by
      funext μ' x
      show (t : ℂ) • Ad e (Ap μ' x) = Ad e ((t : ℂ) • Ap μ' x)
      rw [Ad_smul]
    have hpt0 : AdFormsCL e⁻¹ (AdF1 (fun _ => e) ((t : ℂ) • Ap)) = (t : ℂ) • Ap := by
      rw [AdFormsCL_apply]
      have := AdF1_const_inv e⁻¹ ((t : ℂ) • Ap)
      rwa [inv_inv] at this
    have hval : boxB Q Z j hj (AdF1 (fun _ => e) h) ((t : ℂ) • AdF1 (fun _ => e) Ap) =
        AdRowsCL e (boxB Q Z j hj h ((t : ℂ) • Ap)) := by
      rw [hsm, boxB_Ad Q Z hj hcol hRM e h]
    have hbound : ∀ Y : LBond (zoneT S Q Z j hj) → Mat, ‖AdRowsCL e Y‖ ≤ 2 * ‖Y‖ := fun Y =>
      GoodConst.norm_le (G := G) ⟨1, μ, G.carrier.one_mem, hμ, hμn, by rw [one_mul]⟩ Y
    refine ⟨?_, fun cb => ?_, fun cb => ?_, ?_, ?_⟩
    · rw [hfun, hsm]
      refine (AdRowsCL e).differentiableAt.comp _ ?_
      refine DifferentiableAt.comp (g := boxB Q Z j hj h) _ ?_ (AdFormsCL e⁻¹).differentiableAt
      rw [hpt0]; exact hd
    · rw [hval, AdRowsCL_apply]
      exact GaugeGroup.Ad_mem_lieC hG he (hl1 cb)
    · rw [hsm, boxB_Ad_deriv Q Z hj hcol hRM e h _ δA hd, AdRowsCL_apply]
      exact GaugeGroup.Ad_mem_lieC hG he (hl2 cb)
    · rw [hval]
      have h1 : restrictBonds Nb (AdRowsCL e (boxB Q Z j hj h ((t : ℂ) • Ap))) =
          AdRowsCL e (restrictBonds Nb (boxB Q Z j hj h ((t : ℂ) • Ap))) := by
        rw [AdRowsCL_apply, AdRowsCL_apply, restrictBonds_Ad]
      rw [h1]
      have h2 := hbound (restrictBonds Nb (boxB Q Z j hj h ((t : ℂ) • Ap)))
      linarith only [h2, hn1]
    · rw [hval]
      have h2 := hbound (boxB Q Z j hj h ((t : ℂ) • Ap))
      linarith only [h2, hn2]
  rw [boxInt_conj_two_G hGc hG Q Z hj hcol hRM Nb F hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal g hg _ _ _ hpt']
  exact boxInt_conj_two hGc hG Q Z hj hcol hRM Nb F hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal μ hμ hμn h Ap δA hpt

end RetainedSmallField
end CoreLean

end
