module

public import CoreLean.NearDataMapTop
public import CoreLean.CubeLayer
public import CoreLean.NearDataGeom
public import CoreLean.NearGraph
public import CoreLean.NearFunctionWard

@[expose] public section

/-! # The derivative of the data map: the layer `j`, a gradient, and a remainder far from `□^{∼2}`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "`𝓑'_S ≔ D𝓑_S(0)` has the norm
at most `1/r_𝓑` and maps to functions on the bonds of the layers below `j`, whose ends lie outside `□^{∼4}`, at a distance
of at least `2R` from `X`."

The bonds of the layers of the minimal sequence of `□₀` whose first point lies in `□^{∼4}` have the scale `j`
(`□^{∼4} ⊂ Ω_{n+1} ⊂ Ω_{i+1}` for `i < j`, `cube4_subset_top`; `Ω_i = ∅` for `i > j`: `scale_of_cube4`) and are retained
for the support `□₀` (`retained_of_cube4`). The derivative of `Ψ = P ∘ 𝓑` at `0` in a direction `v` is
`Ψ'(0)v = ιv + dλ_v + S_v`, with `ιv` the data `v` on the layer `j` (`iotaD`), the gradient of
`λ_v(x) = P(−iu'(0)v(x))` (`lamD`), and a remainder `S_v` (`remD`) which vanishes on the bonds with the first point in
`□^{∼4}` (`remD_cube4`, by `calB_top_deriv`).
The remainder is at most `C_S‖v‖` (`remD_bound`), and the gradients drop out of `D²Φ_□(0)` by the Ward identity
(`D2_strip`).
* `scale_of_cube4`, `retained_of_cube4`, `iotaD`, `lamD`, `remD`, `remD_cube4`, `D2_strip`, `remD_bound`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
  {hj : j ≤ S.k}

/-- **A bond of the layers of `□₀` with the first point in `□^{∼4}` has the scale `j`.** -/
lemma scale_of_cube4 (hnk : n ≤ S.k) (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (c : LBond (zoneT S Q (cube0 S n k) j hj)) (hy : c.val.2.1 ∈ cube4 S n k) : c.scale = j := by
  obtain ⟨-, -, hΩ, hnot, -⟩ := c.property
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · apply hnot
    show c.val.2.1 ∈ (if c.val.1 + 1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) (c.val.1 + 1) else ∅)
    have hle : c.val.1 + 1 ≤ j := hlt
    rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
    exact minimalDomain_anti S Q.P.m₁ Q.mc (cube0 S n k) (by omega : c.val.1 + 1 ≤ n + 1)
      (cube4_subset_top S hnk k Q.m₁_le hM hy)
  · have hgt' : ¬ c.val.1 ≤ j := by
      have : j < c.val.1 := hgt
      omega
    rcases hΩ with h | h
    · have h' : c.val.2.1 ∈ (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt')] at h'
      exact h'
    · have h' : c.val.2.1 + SequenceIndex.step _ c.val.1 c.val.2.2 ∈
          (if c.val.1 ≤ j then minimalDomain S Q.P.m₁ Q.mc (cube0 S n k) c.val.1 else ∅) := h
      rw [ite_eq_right_of_eq_false _ _ (eq_false hgt')] at h'
      exact h'

/-- **A bond of the layer `j` with the first point in `□^{∼4}` is retained for the support `□₀`.** -/
lemma retained_of_cube4 (hnk : n ≤ S.k) (hjn : j ≤ n) (c : LBond (zoneT S Q (cube0 S n k) j hj))
    (hc : c.scale = j) (hy : c.val.2.1 ∈ cube4 S n k) :
    c ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j hj)
      ((zoneT S Q (cube0 S n k) j hj).ef '' ((zoneT S Q (cube0 S n k) j hj).ef ⁻¹' cube0 S n k)) := by
  have hbend : (zoneT S Q (cube0 S n k) j hj).ef (bondPlus _ c) =
      (zoneT S Q (cube0 S n k) j hj).bend c.scale c.val.2.1 c.val.2.2 := by
    rw [ef_bondPlus]
    dsimp only [SeqDom.bend]
    congr 1
    funext i
    simp [SequenceIndex.step, Pi.single_apply]
    rfl
  refine ⟨⟨bondMinus _ c, ?_, ef_bondMinus _ c⟩, ⟨bondPlus _ c, ?_, hbend⟩⟩
  · show (zoneT S Q (cube0 S n k) j hj).ef (bondMinus _ c) ∈ cube0 S n k
    rw [ef_bondMinus]
    exact cube4_sub_cube0 S hnk k hy
  · show (zoneT S Q (cube0 S n k) j hj).ef (bondPlus _ c) ∈ cube0 S n k
    rw [hbend]
    by_contra hw
    have h1 := cube4_deep S hnk k hy hw
    have h2 := (zoneT S Q (cube0 S n k) j hj).dist_bend c.scale c.val.2.1 c.val.2.2
    rw [hc] at h2
    have h3 : sp S.L S.k j ≤ stepSide S n := by
      rw [stepSide_eq_ngR S hjn]
      have := ngR_ge_one S n j
      have := sp_pos' (S := S) j
      nlinarith
    rw [hc] at h1
    exact absurd (h1.trans_le (h2.trans h3)) (lt_irrefl _)

open Classical in
/-- **`ιv`**: the data `v` of the torus on the bonds of the layer `j` of `□₀`, `0` on the other layers. -/
def iotaD (v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG :=
  fun c => if h : c.scale = j then v (torusBond c h) else 0

/-- **`λ_v(x) = P(−iu'(0)v(x))`.** -/
def lamD (c_u : ZoneChart S Q univ j hj) (v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    Site (SequenceAverages.N0 S) → G.lieCSubmodule hG :=
  fun x => lieCProj hG ((-Complex.I) • fderiv ℂ (fun B' => ((zoneGauge c_u (dataL hG _ B') x : Matˣ) : Mat)) 0 v)

/-- **The remainder `S_v = Ψ'(0)v − ιv − dλ_v`.** -/
def remD (c_u : ZoneChart S Q univ j hj) (v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG :=
  fderiv ℂ (fun B => projL hG (calB (k := k) c_u B)) 0 v - iotaD (k := k) v -
    dlS (zoneT S Q (cube0 S n k) j hj) (fun x => lamD (S := S) c_u v x)

open Classical in
/-- **The remainder vanishes on the bonds with the first point in `□^{∼4}`** (`calB_top_deriv`). -/
theorem remD_cube4 (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hj : j ≤ S.k)
    (c_u : ZoneChart S Q univ j hj) (v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
    (c : LBond (zoneT S Q (cube0 S n k) j hj)) (hy : c.val.2.1 ∈ cube4 S n k) :
    remD (k := k) c_u v c = 0 := by
  classical
  obtain ⟨ρ, M, hρ, hM0, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨-, hBf⟩ := hCB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
  have hnk : n ≤ S.k := by omega
  have hc := scale_of_cube4 hnk hjn hM c hy
  have hret := retained_of_cube4 hnk hjn c hc hy
  have hd := calB_top_deriv G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u c hc hret v
  -- the derivative of `P ∘ 𝓑`
  have hdiff : DifferentiableAt ℂ (calB (k := k) c_u) 0 :=
    (hBf 0 (by rw [norm_zero]; exact hρ)).1.differentiableAt
  have hcomp : fderiv ℂ (fun B => projL hG (calB (k := k) c_u B)) 0 =
      (projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).comp (fderiv ℂ (calB (k := k) c_u) 0) :=
    ((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
  unfold remD
  rw [hcomp]
  simp only [Pi.sub_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
  have hp : (projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG (fderiv ℂ (calB (k := k) c_u) 0 v)) c =
      lieCProj hG (fderiv ℂ (calB (k := k) c_u) 0 v c) := rfl
  rw [hp, hd, map_add, map_sub, map_smul, map_smul]
  have hv : lieCProj hG ((v (torusBond c hc) : G.lieCSubmodule hG) : Mat) = v (torusBond c hc) :=
    Subtype.ext (lieCProj_coe hG (v (torusBond c hc)).2)
  rw [hv]
  have hi : iotaD (k := k) v c = v (torusBond c hc) := by
    unfold iotaD; exact dite_eq_left_of_eq_true (eq_true hc)
  rw [hi]
  unfold dlS lamD
  simp only [map_smul]
  abel

omit [NeZero N] in
/-- **The gradients drop out of a symmetric bilinear form which vanishes on them.** -/
lemma D2_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (D : E →L[ℂ] E →L[ℂ] ℂ)
    {a b g g' s s' : E} (hg : ∀ y, D g y = 0) (hg' : ∀ y, D g' y = 0) (hsym : ∀ x y, D x y = D y x) :
    D (a + g + s) (b + g' + s') = D (a + s) (b + s') := by
  have h1 : ∀ y, D (a + g + s) y = D (a + s) y := fun y => by
    simp only [map_add, add_apply, hg y, add_zero]
  rw [h1]
  have h2 : D (a + s) g' = 0 := by rw [hsym]; exact hg' _
  rw [map_add (D (a + s)), map_add (D (a + s)), h2, add_zero, map_add (D (a + s))]

open Classical in
/-- **The remainder is bounded**: `‖S_v‖ ⩽ C_S‖v‖` with `C_S` depending on `L` and `G` only (Cauchy's estimates for `𝓑`
and `u`, `calB_facts`, `torus_gauge_deriv`, and the norm of the projection `P` onto `𝔤^c`). -/
theorem remD_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ CS : ℝ, 0 ≤ CS ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      ‖remD (k := k) c_u v‖ ≤ CS * ‖v‖ := by
  classical
  obtain ⟨ρ, M, hρ, hM0, hCB⟩ := calB_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ρu, Cu, hρu, hCu, hTGD⟩ := torus_gauge_deriv G hG hGc hconn R₀ P₀ hP₀
  set cP := ‖lieCProj hG‖ with hcP
  refine ⟨cP * (M / ρ) + 1 + 2 * (cP * Cu), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c_u v
  obtain ⟨-, hBf⟩ := hCB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
  obtain ⟨-, -, hud⟩ := hTGD S Q hSL hSame hϱ hM hβd hj1 hj c_u
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  -- Cauchy's estimate for `𝓑` at `0`
  have hd : DifferentiableOn ℂ (calB (k := k) c_u) (ball 0 ρ) := fun B hB =>
    (hBf B (mem_ball_zero_iff.1 hB)).1.differentiableAt.differentiableWithinAt
  have hcal : ‖fderiv ℂ (calB (k := k) c_u) 0 v‖ ≤ M / ρ * ‖v‖ := by
    have h := SchwarzCauchy.cauchy_fderiv hd (K := M) (fun y hy => (hBf y (mem_ball_zero_iff.1 hy)).2.1)
      (mem_ball_self hρ) v
    rw [sub_zero, norm_zero, sub_zero] at h
    calc _ ≤ M * ‖v‖ / ρ := h
      _ = M / ρ * ‖v‖ := by ring
  have hdiff : DifferentiableAt ℂ (calB (k := k) c_u) 0 := (hBf 0 (by rw [norm_zero]; exact hρ)).1.differentiableAt
  have hcomp : fderiv ℂ (fun B => projL hG (calB (k := k) c_u B)) 0 =
      (projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).comp (fderiv ℂ (calB (k := k) c_u) 0) :=
    ((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).hasFDerivAt.comp 0 hdiff.hasFDerivAt).fderiv
  -- the bound of `λ_v`
  have hlam : ∀ x, ‖lamD (S := S) c_u v x‖ ≤ cP * Cu * ‖v‖ := fun x => by
    unfold lamD
    refine ((lieCProj hG).le_opNorm _).trans ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hud x v) (norm_nonneg _)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  unfold remD
  simp only [Pi.sub_apply]
  rw [hcomp]
  have h1 : ‖(((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).comp
      (fderiv ℂ (calB (k := k) c_u) 0)) v) c‖ ≤ cP * (M / ρ * ‖v‖) := by
    show ‖lieCProj hG (fderiv ℂ (calB (k := k) c_u) 0 v c)‖ ≤ _
    refine ((lieCProj hG).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_le_pi_norm _ c).trans hcal
  have h2 : ‖iotaD (k := k) v c‖ ≤ ‖v‖ := by
    unfold iotaD
    split_ifs
    · exact norm_le_pi_norm _ _
    · rw [norm_zero]; exact hv0
  have h3 : ‖dlS (zoneT S Q (cube0 S n k) j hj) (fun x => lamD (S := S) c_u v x) c‖ ≤ 2 * (cP * Cu * ‖v‖) := by
    unfold dlS
    refine (norm_sub_le _ _).trans ?_
    linarith only [hlam (bondPlus (zoneT S Q (cube0 S n k) j hj) c),
      hlam (bondMinus (zoneT S Q (cube0 S n k) j hj) c)]
  calc _ ≤ ‖(((projL (ι := LBond (zoneT S Q (cube0 S n k) j hj)) hG).comp
        (fderiv ℂ (calB (k := k) c_u) 0)) v) c‖ + ‖iotaD (k := k) v c‖ +
        ‖dlS (zoneT S Q (cube0 S n k) j hj) (fun x => lamD (S := S) c_u v x) c‖ := by
        refine (norm_sub_le _ _).trans ?_
        exact add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ cP * (M / ρ * ‖v‖) + ‖v‖ + 2 * (cP * Cu * ‖v‖) := add_le_add (add_le_add h1 h2) h3
    _ = (cP * (M / ρ) + 1 + 2 * (cP * Cu)) * ‖v‖ := by ring

end RetainedSmallField
end CoreLean

end
