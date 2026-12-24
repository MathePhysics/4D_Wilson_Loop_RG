module

public import CoreLean.BoxTerms4
public import CoreLean.NearDataSecond

@[expose] public section

/-! # `lem:box-terms`(iii): the derivative of `𝓡`

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-terms`(iii), "the derivative of `𝓡`": "If `δB = 0`, it vanishes.
Otherwise let `ϱ ≔ min{c_nb/(2σ(δB)), r_o/‖δB‖_∞}`. For `|ε| ⩽ ϱ` the function `B + εδB` has `‖B + εδB‖_∞ ⩽ 2r_o` and
`σ(B + εδB) ⩽ σ(B) + ½c_nb`, so that, for `|ε| < ϱ`, Lemma `lem:nested-boxes`(i) gives
`‖𝓡(B + εδB)‖_∞ ⩽ C_nb(σ(B) + ϱσ(δB))`. By Cauchy's estimate, `‖D𝓡(B)[δB]‖_∞ ⩽ C_nb(σ(B)/ϱ + σ(δB)) ⩽ …`", and, in
"the difference": "At a bond `c` of the layer `j` of `𝐁_j(Z)`, `𝓡(B)(c) = B(c)` by Lemma `lem:nested-boxes`(i), for all
`B` of an open set".

`𝓡̂(B) = projL 𝓡(B)` is the `𝔤^c`-valued function of `nested_ii`. On the open set `U` of the `B` with `‖B‖_∞ < r_b` and
`σ(B) < c_nb` (`nested_i`), `𝓡̂` is holomorphic with `‖𝓡̂(B)‖_∞ ⩽ ‖P‖C_nbσ(B)`, `P` the projection onto `𝔤^c`, and
`𝓡̂(B)(c) = B(c⁺)` at the retained bonds `c` of the top layer, `c⁺` the bond of `Z'` (`topBond`). For `B` with
`‖B‖_∞ ⩽ ½r_b` and `σ(B) ⩽ ½c_nb`, Cauchy's estimate on the disc `|ε| < ϱ`, `ϱ = (4‖δB‖_∞/r_b + 4σ(δB)/c_nb + η)^{−1}`,
gives `‖D𝓡̂(B)[δB]‖_∞ ⩽ ‖P‖C_nb(3σ(δB) + 4σ(B)‖δB‖_∞/r_b + ησ(B))` for every `η > 0` (`σ(B + εδB) ⩽ σ(B) + |ε|σ(δB)`,
`nearSigma_add_smul`), and so `‖D𝓡̂(B)[δB]‖_∞ ⩽ C_r(σ(δB) + σ(B)‖δB‖_∞)`; and since `𝓡̂(·)(c) = (·)(c⁺)` near `B`,
`D𝓡̂(B)[δB](c) = δB(c⁺)`.
* `restrictBonds_add_smul`, `nearSigma_add_smul`, `projL_apply'`, `nestR_deriv`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `restrictBonds` is `ℂ`-linear. -/
lemma restrictBonds_add_smul {T : SeqDom} {V : Type*} [AddCommGroup V] [Module ℂ V] (Nb : Set (LBond T))
    (u v : LBond T → V) (ε : ℂ) :
    restrictBonds Nb (u + ε • v) = restrictBonds Nb u + ε • restrictBonds Nb v := by
  classical
  funext c
  unfold restrictBonds
  by_cases h : c ∈ Nb <;> simp [h]

/-- **`σ(B + εδB) ⩽ σ(B) + |ε|σ(δB)`.** -/
lemma nearSigma_add_smul {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z' : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (Z : Set (Tor (ellT S.L S.mT))) (n : ℕ) (δ : ℝ)
    (B δB : LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) (ε : ℂ) :
    nearSigma Q Z' hj Z n δ (B + ε • δB) ≤ nearSigma Q Z' hj Z n δ B + ‖ε‖ * nearSigma Q Z' hj Z n δ δB := by
  unfold nearSigma
  rw [restrictBonds_add_smul]
  have h1 := norm_add_le (restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j)
    (gridSide S (S.L ^ S.mM) n / 2)) B) (ε • restrictBonds (nearBonds (zoneT S Q Z' j hj) (zPlus S Z j)
    (gridSide S (S.L ^ S.mM) n / 2)) δB)
  have h2 := norm_add_le B (ε • δB)
  rw [norm_smul] at h1 h2
  have he := Real.exp_pos (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j))
  have hε := norm_nonneg ε
  nlinarith only [h1, h2, he, hε]

omit [NeZero N] in
lemma projL_apply' (hG : G.LieInput) {ι : Type*} (Y : ι → Mat) (i : ι) : projL hG Y i = lieCProj hG (Y i) := rfl

open Classical in
/-- **The derivative of `𝓡̂`** (see the module documentation). -/
theorem nestR_deriv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cR rR CR Cr : ℝ, 0 < cR ∧ 0 < rR ∧ 0 ≤ CR ∧ 0 ≤ Cr ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z Z' : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z → IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z' →
      (∀ z ∈ Z, ∀ w ∉ Z', gridSide S (S.L ^ S.mM) n / 2 + 2 * sp S.L S.k j ≤ dist z w) → (hZZ : Z ⊆ Z') →
    ∀ (c' : ZoneChart S Q Z' j (hjn.trans hnk)) (B δB : LBond (zoneT S Q Z' j (hjn.trans hnk)) → G.lieCSubmodule hG),
      ‖B‖ ≤ rR → nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B ≤ cR →
      (∀ᶠ B' in nhds B, AnalyticAt ℂ (fun B'' => projL hG (nestR c' Z (dataL hG _ B''))) B' ∧
        ‖projL hG (nestR c' Z (dataL hG _ B'))‖ ≤ CR * nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B') ∧
      ‖fderiv ℂ (fun B' => projL hG (nestR c' Z (dataL hG _ B'))) B δB‖ ≤
        Cr * (nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ δB + nearSigma Q Z' (hjn.trans hnk) Z n P₀.δ B * ‖δB‖) ∧
      ∀ (cb : LBond (zoneT S Q Z j (hjn.trans hnk))) (hsc : cb.scale = j),
        cb ∈ retainedLayerBonds (zoneT S Q Z j (hjn.trans hnk))
          ((zoneT S Q Z j (hjn.trans hnk)).ef '' ((zoneT S Q Z j (hjn.trans hnk)).ef ⁻¹' Z)) →
        projL hG (nestR c' Z (dataL hG _ B)) cb = B (topBond Q hZZ (hjn.trans hnk) cb hsc) ∧
        fderiv ℂ (fun B' => projL hG (nestR c' Z (dataL hG _ B'))) B δB cb =
          δB (topBond Q hZZ (hjn.trans hnk) cb hsc) := by
  classical
  obtain ⟨cnb, Cnb, rg, hcnb, hCnb, hrg, hNI⟩ := nested_i G hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  set Pn := ‖lieCProj hG‖ with hPndef
  have hPn : 0 ≤ Pn := norm_nonneg _
  set rb := min rg (P₀.C_d * (P₀.aV1' / P₀.C_d')) with hrbdef
  have hrb : 0 < rb := lt_min hrg (mul_pos (by linarith) (div_pos haV1' hCd'))
  refine ⟨cnb / 2, rb / 2, Pn * Cnb, Pn * Cnb * max 3 (4 / rb), by positivity, by positivity, by positivity,
    by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z Z' hZ hZ' hfarZ hZZ c' B δB hBr hσB
  have hj : j ≤ S.k := hjn.trans hnk
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  set σ := nearSigma Q Z' hj Z n P₀.δ with hσdef
  have hσ0 : ∀ B', 0 ≤ σ B' := fun B' => by rw [hσdef]; unfold nearSigma; positivity
  set R : (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) → (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) :=
    fun B' => projL hG (nestR c' Z (dataL hG _ B')) with hRdef
  -- the open set `U`
  set U : Set (LBond (zoneT S Q Z' j hj) → G.lieCSubmodule hG) := {B' | ‖B'‖ < rb} ∩ {B' | σ B' < cnb} with hUdef
  have hUo : IsOpen U :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt (nearSigma_continuous Q Z' hj Z n P₀.δ)
      continuous_const)
  have hfacts : ∀ B' ∈ U, (∀ cb, AnalyticAt ℂ (fun B'' => nestR c' Z (dataL hG _ B'') cb) B') ∧
      ‖nestR c' Z (dataL hG _ B')‖ ≤ Cnb * σ B' ∧
      ∀ (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j),
        cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) →
        nestR c' Z (dataL hG _ B') cb = dataL hG _ B' (topBond Q hZZ hj cb hsc) := fun B' hB' => by
    obtain ⟨h1, h2⟩ := hB'
    have h1' : ‖B'‖ < rb := h1
    have hBC : ‖B'‖ < Q.P.C_d * cubeEps S Q := by
      rw [hCdQ]; exact h1'.trans_le (min_le_right _ _)
    obtain ⟨ha, -, hb, ht⟩ := hNI S Q hSL hSame hϱ hM hβd hnk hj1 hjn hZ hZ' hfarZ c' B' hBC
      (h1'.le.trans (min_le_left _ _)) h2
    exact ⟨ha, hb, fun cb hsc hcb => ht hZZ cb hsc hcb⟩
  have hRan : ∀ B' ∈ U, AnalyticAt ℂ R B' := fun B' hB' =>
    ((projL (ι := LBond (zoneT S Q Z j hj)) hG).analyticAt _).comp_of_eq
      (analyticAt_pi_iff.2 (hfacts B' hB').1) rfl
  have hRn : ∀ B' ∈ U, ‖R B'‖ ≤ Pn * Cnb * σ B' := fun B' hB' => by
    have h1 := norm_projL_le hG (nestR c' Z (dataL hG _ B'))
    have h2 := mul_le_mul_of_nonneg_left (hfacts B' hB').2.1 hPn
    show ‖projL hG (nestR c' Z (dataL hG _ B'))‖ ≤ _
    linarith only [h1, h2]
  have hRtop : ∀ B' ∈ U, ∀ (cb : LBond (zoneT S Q Z j hj)) (hsc : cb.scale = j),
      cb ∈ retainedLayerBonds (zoneT S Q Z j hj) ((zoneT S Q Z j hj).ef '' ((zoneT S Q Z j hj).ef ⁻¹' Z)) →
      R B' cb = B' (topBond Q hZZ hj cb hsc) := fun B' hB' cb hsc hcb => by
    show projL hG (nestR c' Z (dataL hG _ B')) cb = _
    rw [projL_apply', (hfacts B' hB').2.2 cb hsc hcb, dataL_apply]
    exact Subtype.ext (lieCProj_coe hG (B' (topBond Q hZZ hj cb hsc)).2)
  have hBU : B ∈ U := ⟨show ‖B‖ < rb by linarith only [hBr, hrb], show σ B < cnb by linarith only [hσB, hcnb]⟩
  have hUn : U ∈ nhds B := hUo.mem_nhds hBU
  refine ⟨Filter.eventually_of_mem hUn fun B' hB' => ⟨hRan B' hB', hRn B' hB'⟩, ?_, fun cb hsc hcb =>
    ⟨hRtop B hBU cb hsc hcb, ?_⟩⟩
  · -- Cauchy's estimate on the line `B + εδB`
    refine le_of_forall_pos_le_add fun ζ hζ => ?_
    set η := ζ / (Pn * Cnb * σ B + 1) with hηdef
    have hη : 0 < η := div_pos hζ (by have := hσ0 B; positivity)
    have hδn := norm_nonneg δB
    have hδσ := hσ0 δB
    set D := 4 * ‖δB‖ / rb + 4 * σ δB / cnb + η with hDdef
    have hD : 0 < D := by positivity
    set ϱ := 1 / D with hϱdef
    have hϱ : 0 < ϱ := by positivity
    have hϱ1 : ϱ * ‖δB‖ ≤ rb / 4 := by
      rw [hϱdef, one_div_mul_eq_div, div_le_iff₀ hD]
      have : 4 * ‖δB‖ / rb * (rb / 4) = ‖δB‖ := by field_simp
      nlinarith only [this, hη, hδσ, hcnb, hrb, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hδσ) hcnb.le]
    have hϱ2 : ϱ * σ δB ≤ cnb / 4 := by
      rw [hϱdef, one_div_mul_eq_div, div_le_iff₀ hD]
      have : 4 * σ δB / cnb * (cnb / 4) = σ δB := by field_simp
      nlinarith only [this, hη, hδn, hcnb, hrb, div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hδn) hrb.le]
    have hline : ∀ ε ∈ ball (0 : ℂ) ϱ, B + ε • δB ∈ U := fun ε hε => by
      rw [mem_ball, dist_zero_right] at hε
      refine ⟨?_, ?_⟩
      · show ‖B + ε • δB‖ < rb
        have h1 := norm_add_le B (ε • δB)
        rw [norm_smul] at h1
        have h2 : ‖ε‖ * ‖δB‖ ≤ ϱ * ‖δB‖ := mul_le_mul_of_nonneg_right hε.le hδn
        linarith only [h1, h2, hϱ1, hBr, hrb]
      · show σ (B + ε • δB) < cnb
        have h1 := nearSigma_add_smul Q Z' hj Z n P₀.δ B δB ε
        have h2 : ‖ε‖ * σ δB ≤ ϱ * σ δB := mul_le_mul_of_nonneg_right hε.le hδσ
        have h1' : σ (B + ε • δB) ≤ σ B + ‖ε‖ * σ δB := h1
        linarith only [h1', h2, hϱ2, hσB, hcnb]
    have key := CauchyBanach.norm_comb_fderiv_le (ι := Unit) (F := R) (U := U)
      (fun x hx => (hRan x hx).differentiableAt) (fun _ => 1) (fun _ => B) (fun _ => δB) hϱ
      (fun ε hε _ => hline ε hε) (K := Pn * Cnb * (σ B + ϱ * σ δB)) (fun ε hε => by
        simp only [Finset.univ_unique, Finset.sum_singleton, one_smul]
        have hε' := hε
        rw [mem_ball, dist_zero_right] at hε'
        refine (hRn _ (hline ε hε)).trans ?_
        have h1 := nearSigma_add_smul Q Z' hj Z n P₀.δ B δB ε
        have h1' : σ (B + ε • δB) ≤ σ B + ‖ε‖ * σ δB := h1
        have h2 : ‖ε‖ * σ δB ≤ ϱ * σ δB := mul_le_mul_of_nonneg_right hε'.le hδσ
        have := mul_nonneg hPn hCnb
        nlinarith only [h1', h2, this])
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul] at key
    -- `K/ϱ = PC_nb(σ(B)D + σ(δB))`
    have hKϱ : Pn * Cnb * (σ B + ϱ * σ δB) / ϱ = Pn * Cnb * (σ B * D + σ δB) := by
      rw [hϱdef]; field_simp
    rw [hKϱ] at key
    have hσB' : σ B * (4 * σ δB / cnb) ≤ 2 * σ δB := by
      rw [mul_div_assoc', div_le_iff₀ hcnb]; nlinarith only [hσB, hδσ, hcnb]
    have hσBD : σ B * D ≤ 4 / rb * (σ B * ‖δB‖) + 2 * σ δB + σ B * η := by
      rw [hDdef]
      have e : σ B * (4 * ‖δB‖ / rb) = 4 / rb * (σ B * ‖δB‖) := by ring
      nlinarith only [hσB', e]
    have hPC := mul_nonneg hPn hCnb
    have hmax3 : (3 : ℝ) ≤ max 3 (4 / rb) := le_max_left _ _
    have hmax4 : 4 / rb ≤ max 3 (4 / rb) := le_max_right _ _
    have hsB := hσ0 B
    have hfin : Pn * Cnb * (σ B * D + σ δB) ≤
        Pn * Cnb * max 3 (4 / rb) * (σ δB + σ B * ‖δB‖) + Pn * Cnb * (σ B * η) := by
      have h1 : σ B * D + σ δB ≤ max 3 (4 / rb) * (σ δB + σ B * ‖δB‖) + σ B * η := by
        have h2 : 4 / rb * (σ B * ‖δB‖) ≤ max 3 (4 / rb) * (σ B * ‖δB‖) :=
          mul_le_mul_of_nonneg_right hmax4 (mul_nonneg hsB hδn)
        have h3 : 3 * σ δB ≤ max 3 (4 / rb) * σ δB := mul_le_mul_of_nonneg_right hmax3 hδσ
        nlinarith only [hσBD, h2, h3]
      have := mul_le_mul_of_nonneg_left h1 hPC
      nlinarith only [this]
    have hηb : Pn * Cnb * (σ B * η) ≤ ζ := by
      rw [hηdef]
      have hq : 0 < Pn * Cnb * σ B + 1 := by positivity
      rw [show Pn * Cnb * (σ B * (ζ / (Pn * Cnb * σ B + 1))) = ζ * (Pn * Cnb * σ B / (Pn * Cnb * σ B + 1)) by
        field_simp]
      have : Pn * Cnb * σ B / (Pn * Cnb * σ B + 1) ≤ 1 := by
        rw [div_le_one hq]; linarith only
      nlinarith only [this, hζ]
    linarith only [key, hfin, hηb]
  · -- the derivative at a bond of the top layer
    have hd : HasFDerivAt R (fderiv ℂ R B) B := (hRan B hBU).differentiableAt.hasFDerivAt
    have hc := (hasFDerivAt_pi'.1 hd) cb
    have heq : (fun B' => R B' cb) =ᶠ[nhds B] fun B' => B' (topBond Q hZZ hj cb hsc) :=
      Filter.eventually_of_mem hUn fun B' hB' => hRtop B' hB' cb hsc hcb
    have hc' := hc.congr_of_eventuallyEq heq.symm
    have hu := hc'.unique (hasFDerivAt_apply (𝕜 := ℂ) (topBond Q hZZ hj cb hsc) B)
    have := congrArg (fun L => L δB) hu
    simpa using this

end RetainedSmallField
end CoreLean

end
