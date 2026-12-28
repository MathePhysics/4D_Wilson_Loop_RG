module

public import CoreLean.MW4c2c
public import CoreLean.SecondOperatorWalksPerS

@[expose] public section

/-! # `cor:landau-block-inverse` and `lem:second-operator-walks` on the torus

BALABAN_CORE.tex, `cor:landau-block-inverse` (l. 10363) and `lem:second-operator-walks` (l. 10439): the proof of
`SecondOperatorWalksStatementT`. The constants are chosen as in `minimiser_walks_T`, with three additions:
`lem:divergence-walks` (`divergence_walks_T`) enters the minima defining `c_cube`, `a_w` and `δ₀`; the invertibility of
`Δ_𝖺` at the configurations of `WalkConfig` (`vector_unit_at_config`) enters the minimum defining `a_w`; and `cE`
is also taken below `c_cube`. After `m_M`, `γ₀` makes the two smallness conditions of
`lem:second-operator-walks` (`Z₁γ ≤ 1/2`, `Z₂γ ≤ 1/2`, both linear in `γ` through `C_Δ = C'_ΔC'_Tγ`) hold together
with those of `lem:minimiser-walks`. On each sequence the proof concludes with `sow_lbi_perS3`.
* `sowZ1`, `sowZ2`, `sow_small1`, `sow_small2`, `second_operator_walks_T`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators
  CompressedInverse ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The coefficient of `γ` in the first smallness condition of `lem:second-operator-walks`. -/
def sowZ1 (N : ℕ) (T : SeqDom) (RW : ℕ) (δ₀ θΓ Cinv Clf Cπ CQ Bw : ℝ) : ℝ :=
  let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
  let c1 := fun (α δ : ℝ) => (T.toContSeq).c1 α δ
  let N2 := countN2 T.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (T.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (T.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (T.L : ℝ) ^ 2)
  c1 (1 / 2) (δD / 2 ^ 6 / 2 / 2) * N2 *
    (c1 (1 / 4) (δD / 2 ^ 6) * (T.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT'))

/-- The coefficient of `γ` in the second smallness condition of `lem:second-operator-walks`. -/
def sowZ2 (N : ℕ) (T : SeqDom) (RW : ℕ) (δ₀ θΓ Cinv Clf Cπ CQ Bw : ℝ) : ℝ :=
  let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
  let c1 := fun (α δ : ℝ) => (T.toContSeq).c1 α δ
  let N2 := countN2 T.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (T.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (T.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (T.L : ℝ) ^ 2)
  c1 (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 4) * N2 *
    (c1 (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4)) * (T.L : ℝ) ^ 2 * N2 * Cinv *
      (c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2) * c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18) * T.L * N2 ^ 2 *
        Clf ^ 2 * (c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (T.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 *
          (2 * (c1 (1 / 4) (δD / 2 ^ 6) * (T.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT'))) *
            (2 * Bw))))

omit [NeZero N] in
lemma sowZ1_nonneg (T : SeqDom) (RW : ℕ) {δ₀ θΓ Cinv Clf Cπ CQ Bw : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hCπ : 0 ≤ Cπ) (hCQ : 0 ≤ CQ) (hBw : 0 ≤ Bw) : 0 ≤ sowZ1 N T RW δ₀ θΓ Cinv Clf Cπ CQ Bw := by
  simp only [sowZ1]
  have hN2 : 0 ≤ countN2 T.L RW := by unfold countN2; positivity
  have := c1_nonnegS T (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 6 / 2 / 2)
  have := c1_nonnegS T (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 6)
  have := c1_nonnegS T (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 3)
  have := c1_nonnegS T (1 / 4) (δ₀ / 2 ^ 18)
  have := c1_nonnegS T (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4)
  have := c1_nonnegS T (1 / 2) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 5)
  positivity

omit [NeZero N] in
lemma sowZ2_nonneg (T : SeqDom) (RW : ℕ) {δ₀ θΓ Cinv Clf Cπ CQ Bw : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hCπ : 0 ≤ Cπ) (hCQ : 0 ≤ CQ) (hBw : 0 ≤ Bw) : 0 ≤ sowZ2 N T RW δ₀ θΓ Cinv Clf Cπ CQ Bw := by
  simp only [sowZ2]
  have hN2 : 0 ≤ countN2 T.L RW := by unfold countN2; positivity
  set δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
  have := c1_nonnegS T (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 4)
  have := c1_nonnegS T (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4))
  have := c1_nonnegS T (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2)
  have := c1_nonnegS T (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18)
  have := c1_nonnegS T (1 / 4) (δD / 2 ^ 6 / 2 / 2)
  have := c1_nonnegS T (1 / 4) (δD / 2 ^ 6)
  have := c1_nonnegS T (1 / 4) (δD / 2 ^ 3)
  have := c1_nonnegS T (1 / 4) (δ₀ / 2 ^ 18)
  have := c1_nonnegS T (1 / 4) (δD / 4)
  have := c1_nonnegS T (1 / 2) (δD / 2 ^ 5)
  positivity

omit [NeZero N] in
lemma sowZ_congr {S T : SeqDom} (h : S.L = T.L) (RW : ℕ) (δ₀ θΓ Cinv Clf Cπ CQ Bw : ℝ) :
    sowZ1 N S RW δ₀ θΓ Cinv Clf Cπ CQ Bw = sowZ1 N T RW δ₀ θΓ Cinv Clf Cπ CQ Bw ∧
    sowZ2 N S RW δ₀ θΓ Cinv Clf Cπ CQ Bw = sowZ2 N T RW δ₀ θΓ Cinv Clf Cπ CQ Bw := by
  constructor <;> simp only [sowZ1, sowZ2, CoreLean.SFBounds.c1_congr h, h]

/-- **The first smallness condition of `lem:second-operator-walks`**, from `Z₁γ ≤ 1/2`. -/
lemma sow_small1 {S : SeqDom} (R₀ : SeqDom) (hSL : S.L = R₀.L) (RW : ℕ) {δ₀ θΓ Cinv Clf Cπ CQ Bw γ Z : ℝ}
    (hZdef : Z = sowZ1 N R₀ RW δ₀ θΓ Cinv Clf Cπ CQ Bw) (hZγ : Z * γ ≤ 1 / 2) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
    let N2 := countN2 S.L RW
    let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
    let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
    let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
    c1 (1 / 2) (δD / 2 ^ 6 / 2 / 2) * N2 *
      (c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT' * γ)) ≤ 1 / 2 := by
  rw [hZdef, ← (sowZ_congr hSL RW δ₀ θΓ Cinv Clf Cπ CQ Bw).1] at hZγ
  refine le_trans (le_of_eq ?_) hZγ
  simp only [sowZ1]
  ring

/-- **The second smallness condition of `lem:second-operator-walks`**, from `Z₂γ ≤ 1/2`. -/
lemma sow_small2 {S : SeqDom} (R₀ : SeqDom) (hSL : S.L = R₀.L) (RW : ℕ) {δ₀ θΓ Cinv Clf Cπ CQ Bw γ Z : ℝ}
    (hZdef : Z = sowZ2 N R₀ RW δ₀ θΓ Cinv Clf Cπ CQ Bw) (hZγ : Z * γ ≤ 1 / 2) :
    let δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
    let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
    let N2 := countN2 S.L RW
    let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
    let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) (δ₀ / 2 ^ 18) * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
    let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
    c1 (1 / 2) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4) / 4) * N2 *
      (c1 (1 / 4) (min (θΓ / 8) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 4)) * (S.L : ℝ) ^ 2 * N2 * Cinv *
        (c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18 / 2) * c1 (1 / 4) (δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18) * S.L * N2 ^ 2 *
          Clf ^ 2 * (c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 *
            (2 * (c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * (2 * Bw) * (CΔ' * CT' * γ))) *
              (2 * Bw)))) ≤ 1 / 2 := by
  rw [hZdef, ← (sowZ_congr hSL RW δ₀ θΓ Cinv Clf Cπ CQ Bw).2] at hZγ
  refine le_trans (le_of_eq ?_) hZγ
  simp only [sowZ2]
  ring

open Classical in
/-- **`cor:landau-block-inverse` and `lem:second-operator-walks`** on the torus. -/
theorem second_operator_walks_T {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : SecondOperatorWalksStatementT G hG := by
  intro R₀ h28 β hβ0 hβ1 RW hRW
  have hL1' : 1 < R₀.L := by omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  have hh₀ : 1 ≤ SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; omega
  -- `thm:walk-structure` with `R_W = 2`
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 2 two_le_two_nat
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  -- `lem:landau-walks`
  obtain ⟨m₂, e₂, mw₂, aw₂, cv, δL, haw₂, hcv, hδL, hLW⟩ := landau_walks_T'' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  -- `lem:divergence-walks`, and `Δ_𝖺` invertible at the configurations of `WalkConfig`
  obtain ⟨m₆, e₆, mw₆, au, cu, δdv, hau, hcu, hδdv, hDW⟩ := divergence_walks_T'' G hGc hG hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m₇, e₇, mw₇, -, -, a₇, ha₇, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  -- `lem:local-units` at the rate `δ₁`
  generalize hδ₁def' : (min (δsf / 2 ^ 15) δL) = δ₁
  have hδ₁def := hδ₁def'.symm
  have hδ₁ : 0 < δ₁ := hδ₁def ▸ lt_min (by positivity) hδL
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₁ hδ₁
  -- the frames, `𝖢^{(2)}`, the cones, `Q` in `𝔤^c`
  obtain ⟨m₄, -, a₄, ha₄, hFW⟩ := frame_walk_data G hGc hG hconn R₀.L hL3
  obtain ⟨cC2, KC2, hcC2, hKC2, hC2⟩ := c2Small_of G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨a₅, ha₅, hQ5⟩ := hQ_of_walkConfig hG hGc hconn R₀.L hL3
  -- `c_cube` and `a_w`
  have hL6 : (0 : ℝ) < (R₀.L : ℝ) ^ 6 := by positivity
  generalize hcFdef' : (min (1 / (864 * (R₀.L : ℝ) ^ 6)) (a₄ / (486 * (R₀.L : ℝ) ^ 6))) = cF
  have hcFdef := hcFdef'.symm
  have hcF : 0 < cF := hcFdef ▸ lt_min (by positivity) (by positivity)
  generalize hccdef' : (min (min (min cw₁ cv) (min cL cF)) cu) = ccube
  have hccdef := hccdef'.symm
  have hccube : 0 < ccube := hccdef ▸ lt_min (lt_min (lt_min hcw₁ hcv) (lt_min hcL hcF)) hcu
  have hcc0 : ccube ≤ min (min cw₁ cv) (min cL cF) := hccdef ▸ min_le_left _ _
  have hc1 : ccube ≤ cw₁ := hcc0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : ccube ≤ cv := hcc0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : ccube ≤ cL := hcc0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcFc : ccube ≤ cF := hcc0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hccu : ccube ≤ cu := hccdef ▸ min_le_right _ _
  have h864 : 864 * (R₀.L : ℝ) ^ 6 * ccube ≤ 1 := by
    have h := hcFc.trans (hcFdef ▸ min_le_left _ _ : cF ≤ 1 / (864 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have h486 : 486 * (R₀.L : ℝ) ^ 6 * ccube ≤ a₄ := by
    have h := hcFc.trans (hcFdef ▸ min_le_right _ _ : cF ≤ a₄ / (486 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h]
  have hc256 : ccube ≤ 1 / 256 := by
    have hL6' : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ R₀.L))
    have h1 : 864 * ccube ≤ 864 * (R₀.L : ℝ) ^ 6 * ccube :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hL6') hccube.le
    linarith only [h1, h864]
  generalize hawdef' : (min (min (min aw₁ aw₂) a₅) (min au a₇)) = aw
  have hawdef := hawdef'.symm
  have haw : 0 < aw := hawdef ▸ lt_min (lt_min (lt_min haw₁ haw₂) ha₅) (lt_min hau ha₇)
  have haw0 : aw ≤ min (min aw₁ aw₂) a₅ := hawdef ▸ min_le_left _ _
  have ha1 : aw ≤ aw₁ := haw0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : aw ≤ aw₂ := haw0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha5 : aw ≤ a₅ := haw0.trans (min_le_right _ _)
  have hau' : aw ≤ au := hawdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have ha7 : aw ≤ a₇ := hawdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- `lem:block-inverse-walks` (BIW4)
  obtain ⟨δs, hδs, hBIW⟩ := block_inverse_walks_T3' hG hGc hconn R₀ h28 β hβ0 hβ1 ccube hccube aw haw
  generalize hδ₀def' : (min (min δ₁ δs) δdv) = δ₀
  have hδ₀def := hδ₀def'.symm
  have hδ₀ : 0 < δ₀ := hδ₀def ▸ lt_min (lt_min hδ₁ hδs) hδdv
  have hδ₀s : δ₀ ≤ δs := hδ₀def ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀dv : δ₀ ≤ δdv := hδ₀def ▸ min_le_right _ _
  obtain ⟨m₅, e₅, mw₅, Mst₅, cEB, γb, θΓ, Cent, hcEB, hγb, hδ₀1, hθΓ, hθΓδ, hCent, hB⟩ :=
    hBIW δ₀ hδ₀ hδ₀s
  generalize hcEdef' : (min (min cEB ccube) (min cC2 cq)) = cE
  have hcEdef := hcEdef'.symm
  have hcE : 0 < cE := hcEdef ▸ lt_min (lt_min hcEB hccube) (lt_min hcC2 hcq)
  have hcE1 : cE ≤ cEB := hcEdef ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hcEc : cE ≤ ccube := hcEdef ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hcE2 : cE ≤ cC2 := hcEdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcE3 : cE ≤ cq := hcEdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the rates
  have hδQ : δ₀ ≤ δ₁ := hδ₀def ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hδL' : δ₀ ≤ δL := hδQ.trans (hδ₁def ▸ min_le_right _ _)
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := by
    have h : δ₀ ≤ δsf / 2 ^ 15 := hδQ.trans (hδ₁def ▸ min_le_left _ _)
    calc δ₀ / 4 ≤ δsf / 2 ^ 15 / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = δsf / 2 ^ 17 := by ring
  have hθδ : θΓ ≤ 2 * δ₀ := by linarith only [hθΓδ, hδ₀]
  generalize hδDdef' : (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4)) = δD
  have hδDdef := hδDdef'.symm
  have hδD : 0 < δD := hδDdef ▸ lt_min (by positivity) (by positivity)
  -- the constant of `Y` and the numbers of the thresholds of BIW4
  have hN2R : 0 ≤ countN2 R₀.L RW := by unfold countN2; positivity
  have hNDR : 0 ≤ countND RW := by unfold countND; positivity
  generalize hCYdef' : ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L RW ^ 2 * Clf ^ 2 * (2 * Bw)) = CY
  have hCYdef := hCYdef'.symm
  have hCY : 0 ≤ CY := by
    rw [hCYdef]
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 8)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 4)
    have h2 : 0 ≤ 2 * Bw := by linarith only [hBw]
    positivity
  generalize hK1def' : (4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND RW * CY)))) = K1
  have hK1def := hK1def'.symm
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    have := c1_nonnegS R₀ (1 / 2) (δ₀ / 16 / 2)
    positivity
  generalize hAdef' : ((R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L RW *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L RW * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L)) = A
  have hAdef := hAdef'.symm
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := c1_nonnegS R₀ (1 / 2) (θΓ / 4)
    have := c1_nonnegS R₀ (1 / 4) θΓ
    have hCpu : 0 ≤ Cpu R₀.L := by have h3 := three_le_Cpu R₀.L; linarith only [h3]
    positivity
  -- the thresholds on `m_M`
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nΓ, hnΓ⟩ := largeFor_thr R₀ hL1' hθΓ
  obtain ⟨nD, hnD⟩ := largeFor_thr R₀ hL1' hδD
  obtain ⟨n38, hn38⟩ := mM_thr R₀ hL1' ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀))
  obtain ⟨nM3, hnM3⟩ := mM_thr R₀ hL1' Mst₃
  obtain ⟨nM5, hnM5⟩ := mM_thr R₀ hL1' Mst₅
  obtain ⟨nBs, hnBs⟩ := mM_thr R₀ hL1' (16 * K1 / (δ₀ * γb))
  obtain ⟨nBp, hnBp⟩ := mM_thr R₀ hL1' (36 * A / δ₀)
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + (m₆ + m₇), e₁ + e₂ + e₃ + e₅ + (e₆ + e₇),
    mw₁ + mw₂ + mw₃ + mw₅ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs + nBp + (mw₆ + mw₇), aw, ccube, cE, δ₀, θΓ, γb,
    haw, hccube, hcE, hcEc, hc256, hδ₀, hθΓ, hθδ, hγb, ?_⟩
  intro mM
  obtain ⟨CG, hDWS⟩ := hDW mM
  -- the constants of `lem:landau-walks` at `m_M` (by the choice functions: the case analysis of the
  -- existential instantiates its large body at every step)
  have hLWm := hLW mM
  let Kθ := hLWm.choose
  have hLW1 := hLWm.choose_spec
  let Kπ := hLW1.choose
  have hLW2 := hLW1.choose_spec
  let Cπ := hLW2.choose
  have hLW3 := hLW2.choose_spec
  have hKθ : 0 ≤ Kθ := hLW3.1
  have hKπ : 0 ≤ Kπ := hLW3.2.1
  have hCπ : 0 ≤ Cπ := hLW3.2.2.1
  have hLWS := hLW3.2.2.2
  have hLUS := (hLU mM).choose_spec.2
  -- the constants after `m_M`
  generalize hCinvdef' : (8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4))) = Cinv
  have hCinvdef := hCinvdef'.symm
  have hCinv0 : 0 ≤ Cinv := by
    rw [hCinvdef]
    have := c1_nonnegS R₀ (1 / 4) (θΓ / 4)
    positivity
  generalize hXdef' : ((R₀.toContSeq).c1 (1 / 2) (δD / 4) * countN2 R₀.L RW *
      ((R₀.toContSeq).c1 (1 / 4) δD * (R₀.L : ℝ) ^ 2 * countN2 R₀.L RW * Cinv *
        ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * R₀.L *
          countN2 R₀.L RW ^ 2 * Clf ^ 2))) = X
  have hXdef := hXdef'.symm
  have hX : 0 ≤ X := by
    rw [hXdef]
    have := c1_nonnegS R₀ (1 / 2) (δD / 4)
    have := c1_nonnegS R₀ (1 / 4) δD
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18 / 2)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18)
    positivity
  generalize hY0def' : ((R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * Kθ) = Y0
  have hY0def := hY0def'.symm
  have hY0 : 0 ≤ Y0 := by
    rw [hY0def]
    have := c1_nonnegS R₀ (1 / 2) (δL / 2 ^ 17)
    positivity
  -- the two conditions of `lem:second-operator-walks` linear in `γ`
  have hCQ0 : 0 ≤ KC2 * cse R₀ := mul_nonneg hKC2 (by unfold cse; positivity)
  generalize hZ1def' : (sowZ1 N R₀ RW δ₀ θΓ Cinv Clf Cπ (KC2 * cse R₀) Bw) = Z1
  have hZ1def := hZ1def'.symm
  generalize hZ2def' : (sowZ2 N R₀ RW δ₀ θΓ Cinv Clf Cπ (KC2 * cse R₀) Bw) = Z2
  have hZ2def := hZ2def'.symm
  have hZ1 : 0 ≤ Z1 := hZ1def ▸ sowZ1_nonneg (N := N) R₀ RW hCinv0 hClf hCπ hCQ0 hBw
  have hZ2 : 0 ≤ Z2 := hZ2def ▸ sowZ2_nonneg (N := N) R₀ RW hCinv0 hClf hCπ hCQ0 hBw
  have hXK : 0 ≤ X * Kπ := mul_nonneg hX hKπ
  have hDen : 0 < 1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Z1 + 2 * Z2 := by linarith only [hY0, hXK, hZ1, hZ2]
  refine ⟨KC2 * cse R₀, Cπ, Kπ, Clf, Cinv, 2 * Bw, max CG 0, 1 / (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Z1 + 2 * Z2),
    hCQ0, hCπ, hKπ, hClf, hCinv0, by linarith only [hBw], le_max_right _ _, by positivity, ?_⟩
  intro γ hγ hγ₀ S hSL hmM hM hR e m' hme heM hT10 he hm he₀ hmw hRe hnn hRM hsep RX hRX hRXW ΩD hD hWD
  -- the conditions linear in `γ`
  have hγK2 : γ * (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Z1 + 2 * Z2) ≤ 1 := by
    rw [le_div_iff₀ hDen] at hγ₀
    linarith only [hγ₀]
  have eK : γ * (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Z1 + 2 * Z2) =
      γ * (1 + 2 * Y0 + 2 * (X * Kπ)) + 2 * (Z1 * γ) + 2 * (Z2 * γ) := by ring
  have hZ1γ : 0 ≤ Z1 * γ := mul_nonneg hZ1 hγ.le
  have hZ2γ : 0 ≤ Z2 * γ := mul_nonneg hZ2 hγ.le
  have hγK : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) ≤ 1 := by linarith only [hγK2, eK, hZ1γ, hZ2γ]
  have hγ0' : 0 ≤ γ * (1 + 2 * Y0 + 2 * (X * Kπ)) := mul_nonneg hγ.le (by linarith only [hY0, hXK])
  have hZ1s : Z1 * γ ≤ 1 / 2 := by linarith only [hγK2, eK, hZ2γ, hγ0']
  have hZ2s : Z2 * γ ≤ 1 / 2 := by linarith only [hγK2, eK, hZ1γ, hγ0']
  have hθγ : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) ≤ 1 / 2 := by
    have e1 : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L RW * (Kθ * γ) = Y0 * γ := by
      rw [hY0def]; ring
    rw [e1]
    have e : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) = γ + 2 * (Y0 * γ) + 2 * (X * Kπ * γ) := by ring
    have h0 : 0 ≤ X * Kπ * γ := mul_nonneg hXK hγ.le
    linarith only [hγK, e, h0, hγ]
  -- the sequence
  have hSh : SequenceAverages.hS S = SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; rw [hSL]
  have h28S : 28 ≤ S.L := hSL ▸ h28
  have hLS : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1S : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hXRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  obtain ⟨i1, i2, i3, i5, iM3, in0, inΓ, inD, in38, inM3, inM5, inBs, inBp⟩ :=
    idx13 (le_trans (Nat.le_add_right _ _) hmw)
  obtain ⟨j1, j2, j3, j4, j5⟩ := idx5 (le_trans (Nat.le_add_right _ _) hm)
  obtain ⟨k1, k2, k3, k5⟩ := idx4 (le_trans (Nat.le_add_right _ _) he₀)
  have i6 : mw₆ ≤ S.mM := by omega
  have i7 : mw₇ ≤ S.mM := by omega
  have j6 : m₆ ≤ m' := by omega
  have j7 : m₇ ≤ m' := by omega
  have k6 : e₆ ≤ e := by omega
  have k7 : e₇ ≤ e := by omega
  have hLT : 10 < S.L ^ S.mT := ten_lt_of hT10 (Nat.one_le_pow S.mM S.L S.Lpos)
  have hM3 : 3 ≤ S.mM := iM3
  have hRM64 : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h12 : (12 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    have hL0' : (0 : ℝ) ≤ S.L := by positivity
    have h1 : 21 * (S.L : ℝ) * 12 ≤ 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM := mul_le_mul_of_nonneg_left h12 (by positivity)
    linarith only [h1, hRM, hL0']
  have hsep2 : 27 * ((20 + 2 * 2) * S.L) ≤ S.R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right S.L (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hRW) 20))) hsep
  have hR21 : 21 * S.L ≤ S.R := by
    calc 21 * S.L ≤ (27 * (20 + 2 * RW)) * S.L :=
        Nat.mul_le_mul_right _ (le_trans (by norm_num : 21 ≤ 27 * 20) (Nat.mul_le_mul_left 27 (Nat.le_add_right 20 _)))
      _ = 27 * ((20 + 2 * RW) * S.L) := by ring
      _ ≤ S.R := hsep
  have h120 : 120 ≤ S.L ^ S.mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT S.L S.mT := by
    have h : (120 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
    linarith only [h]
  have hMw : ∀ {n : ℕ} {x : ℝ}, (∀ S : SeqDom, S.L = R₀.L → n ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM) → n ≤ S.mM →
      x ≤ (S.L : ℝ) ^ S.mM := fun h hn => h S hSL hn
  have hMst3 : Mst₃ ≤ (S.L : ℝ) ^ S.mM := hMw hnM3 inM3
  have hMst5 : Mst₅ ≤ (S.L : ℝ) ^ S.mM := hMw hnM5 inM5
  have hr38 : S.toContSeq.r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    rw [r1_congrL hSL, dsf0_congr hSL]
    exact (hMw hn38 in38).trans hXRM
  have hL0S : LargeFor (S := S) δ₀ := hn0 S hSL in0 hRM
  have hLΓ : LargeFor (S := S) θΓ := hnΓ S hSL inΓ hRM
  have hLD : LargeFor (S := S) δD := hnD S hSL inD hRM
  have hlogL : 0 ≤ Real.log S.L := Real.log_nonneg hL1S
  -- the conditions on `M` derived from `LargeFor`
  obtain ⟨hr1, hr2, hlog, hBr4, hBr8, hBlog, hpar⟩ := mw_large hδDdef hL0S hLD
  -- the inputs on the sequence
  obtain ⟨-, -, -, bG, hGr, hGL, hGV, hGf, hGx⟩ :=
    hWS S hSL hM hR hme heM hT10 he j1 k1 i1 hRe hnn hRM hsep2 hD
  obtain ⟨-, ⟨bP, hPr, hPL, hPV, hPf, hPx⟩, ⟨bPd, -, -, -, hPdf, hPdx⟩, ⟨bW, hWl, hWf, hWx⟩, -⟩ :=
    hLWS γ hγ hθγ S hSL hmM hM hR hme heM hT10 he j2 k2 i2 hRe hnn hRM hsep hD
  obtain ⟨-, hii, -⟩ := hLUS S hmM hM hR hme heM
    ⟨hSL, hT10, he, j3, k3, i3, hRe, hnn, hRM, hMst3⟩ h16 RW hD Fact.out
  obtain ⟨-, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD RW) (fun _ => rfl)
  have hBS := hB S hM hR hme heM ⟨hSL, hT10, he, j5, k5, i5, hRe, hnn, hRM, hMst5⟩ RX RW hRX hRXW
    hsep hD
  have hFr : FrameProviderD G hD ccube := frameD_of_vw (vw_frame hD (by rw [hLS]; exact h864)
    (by rw [hLS]; exact h486) (hFW S hSL hM hR hme heM he j4 hRe hT10 hRM hr38 hD))
  -- the thresholds of BIW4 for `C_Y`
  have hMwBs : 16 * K1 / (δ₀ * γb) ≤ (S.L : ℝ) ^ S.mM := hMw hnBs inBs
  have hMwBp : 36 * A / δ₀ ≤ (S.L : ℝ) ^ S.mM := hMw hnBp inBp
  have hBs := mw_bs (N := N) R₀ hSL RW hδ₀ hγb hCYdef hK1 hK1def hMwBs
  have hBp := mw_bp (N := N) R₀ hSL RW hδ₀ hCYdef hA hAdef hMwBp
  -- the condition of `lem:landau-block-inverse` linear in `γ`
  have hsmall := mw_small R₀ hSL RW hδDdef hXdef hγK hY0 hγ (Cinv := Cinv) (Clf := Clf) (Kπ := Kπ)
  -- the family of `lem:divergence-walks` on the sequence and the rate
  obtain ⟨bV, hVfac, hVr, hVl, hVL, hVV, hVf, eVx⟩ := hDWS S hSL hmM hM hR hme heM hT10 he j6 k6 i6 hRe hnn hRM hsep hD
  have hδv : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 6 ≤ δdv / 2 ^ 10 := by
    have h1 : min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) ≤ δdv / 2 ^ 20 := by
      have h0 := min_le_right (θΓ / 8) (δ₀ / 2 ^ 18 / 4)
      have h2 : δ₀ / 2 ^ 18 / 4 ≤ δdv / 2 ^ 20 := by
        rw [show δ₀ / 2 ^ 18 / 4 = δ₀ / 2 ^ 20 by ring]
        exact div_le_div_of_nonneg_right hδ₀dv (by norm_num)
      linarith only [h0, h2]
    have h3 : δdv / 2 ^ 20 / 2 ^ 6 ≤ δdv / 2 ^ 10 := by
      rw [div_div]; exact div_le_div_of_nonneg_left hδdv.le (by norm_num) (by norm_num)
    linarith only [div_le_div_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 ^ 6 by norm_num), h3]
  have hs1 := sow_small1 R₀ hSL RW hZ1def hZ1s
  have hs2 := sow_small2 R₀ hSL RW hZ2def hZ2s
  -- the expansions of `Q` and `Q^*` cut to `Ω_D`
  have hxQ' := fun Φ : Quad S N => exp_sigF1 (E := LBond S → Matrix (Fin N) (Fin N) ℂ) hD
    (fun Φ => Qseq S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hxQs' := fun Φ : Quad S N => exp_sigDat (E := Form1 N (SequenceAverages.N0 S)) hD
    (fun Φ => QseqStar S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  -- `cor:landau-block-inverse` and `lem:second-operator-walks` on the sequence
  have hfin := sow_lbi_perS3 (CQ := KC2 * cse R₀) (KQ := tKQ hD) (KQs := tKQs hD)
    (KG := gwsK hme heM hD G hG 2 two_le_two_nat) (KP := tKP hme heM hD G hG RW hRW) (KPd := tKPd hme heM hD G hG RW hRW)
    (KW := tKW hme heM hD G hG RW hRW) (ωG := gwsW hD 2 two_le_two_nat) (ωP := tωP hD RW hRW)
    (ωPd := tωPd hD RW hRW) (ωW := tωW hD RW hRW) hG hRW h28S hsep hLT hM3 hRM64 hnn hD RX hRXW hβ0.le hβ1.le hγ.le hδ₀ hδ₀1 hθΓ hθδ hCπ hClf hBw hKπ
    hCent (le_of_eq (by rw [hCinvdef, CoreLean.SFBounds.c1_congr hSL])) hKC2 (le_of_eq (by unfold cse; rw [hLS]))
    (hC2 S hSh hnn) (hQG S hSh hnn) hFr hcE1 hcE2 hcE3 hc1 hc2 hc3 ha1 ha2 hδL' hδQ hδG hr1 hr2 hlog
    (hδDdef ▸ hLD) hLΓ hL0S hBr4 hBr8 hBlog hpar hsmall
    (fun Φ hWC x c => hQ5 S hSL hR21 hnn aw ha5 Φ.U hWC x c)
    hQf (fun q Φ Φ' h => by simp only [tKQ, h]) (fun Φ _ => hxQ' Φ)
    hQsf (fun q Φ Φ' h => by simp only [tKQs, h]) (fun Φ _ => hxQs' Φ)
    hGf (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
    hPf hPdf hWl hWf (fun Φ h1 h2 h3 h4 => hPx Φ ⟨h1, h2, h3, h4⟩) (fun Φ h1 h2 h3 h4 => hPdx Φ ⟨h1, h2, h3, h4⟩)
    (fun Φ h1 h2 h3 h4 => hWx Φ ⟨h1, h2, h3, h4⟩)
    (by
      intro CY' I ωY bY KY h1 h2 h3 h4 h5 h6 h7
      exact (hBS CY' ωY bY KY h1 h2 h3 h4 h5 h6).2.2.2 h7)
    hBs hBp
    hcEc hc256
    (fun Φ hW => (hVU S hSL hM hR hme heM hT10 he j7 k7 i7 hRe hnn hRM hD Φ.U (walkConfig_mono ha7 hW)).2)
    hccu hau' hδv (hVf.mono_const (le_max_left CG 0)) (fun Φ h1 h2 => eVx Φ ⟨h1, h2⟩) hs1 hs2 hGr hPr hVr hVl
    (let ⟨V', hV', hVa⟩ := hVfac; ⟨fun ι Φ => (V' ι Φ), fun ι Φ => by rw [hV' ι Φ], hVa⟩) hGL hPL hVL hGV hPV hVV

  convert hfin using 1
end WalkFamilies
end CoreLean

end
