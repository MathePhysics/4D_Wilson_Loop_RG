module

public import CoreLean.ActionMoments3
public import CoreLean.ActionIso
public import CoreLean.ActionCoefficientI

@[expose] public section

/-! # The coefficient of the action

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:action-coefficient`: "There are numbers `C_ac` and `δ_ac ∈ (0, 1]`, which
depend on `L` and `G` only, with the following property. Let `𝔤` be simple, … (i) For unit fields `B` with values in
`𝔤`, `Π^a(B, B)` is the minimum of `⟨∂X, ∂X⟩` over the `1`-forms `X` on `T^{(0)}` with values in `𝔤` and
`a_jQ_jX = B` … (ii) `Π^a(B₁, B₂) = Σ_{b,b'}Π^a(b, b')tr B₁(b)B₂(b')`, … with real numbers
`Π^a(b, b') = Π^a(b', b)` which are invariant under the translations of `T^{(j)}` and satisfy
`|Π^a(b, b')| ⩽ C_ace^{−δ_ac|b₋ − b'₋|₁/a_j}`. (iii) … the three identities `eq:polarisation-moments` hold for `Π^a`
with the number `1` in the place of `β(𝐄)`, each up to an error of at most `C_ace^{−δ_acℓ_𝕋/(4a_j)}`. In particular
… `|β^a − 1| ⩽ C_ace^{−δ_acℓ_𝕋/(4a_j)}`."

The coefficients are those of the core's normalised trace `tr = N⁻¹Tr` (`ntr`), that is, `N` times the coefficients
`P` of `action_coefficients`. The invariance is stated for all the isometries of `T^{(j)}` (with the signs of the bonds;
for the translations the signs are `1`). The numbers `C_ac`, `δ_ac` are functions of `L`, of the numbers of `P₀`, and of
a hermitian element `T₀ ≠ 0` of `𝔤^c`, so of `L` and `G`; `|b₋ − b'₋|₁` is the sum of the four circle distances.
* `c1Of`, `chOf`, `decOf`, `decC_eq`, `nn_eq_ell`, `sum_dist_le`, `coeff_decay`, `action_coefficient`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump TorusFourier MomentumSymbols Polarisation
  RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `c₁ = 2²¹L⁸e^{δ}(δ/2)^{−4}`, as `zoneC1`. -/
def c1Of (L : ℕ) (δ : ℝ) : ℝ := 2 ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 2 * δ)) * (1 / 2 * δ)⁻¹ ^ 4

/-- `C_H`, as `zoneCH`. -/
def chOf (L : ℕ) (B₆ B₆' δ : ℝ) : ℝ :=
  max (8 * B₆ * c1Of L δ) (768 * (L : ℝ) ^ 3 * B₆' * (2 ^ 15 * (L : ℝ) ^ 2 + 1) * c1Of L δ) * Real.exp (δ / 2)

/-- The constant of the decay, as `decC`. -/
def decOf (L : ℕ) (B₆ B₆' δ : ℝ) (T₀ : Mat) : ℝ :=
  (N : ℝ) * (64 * (chOf L B₆ B₆' δ * ‖T₀‖) ^ 2 * Real.exp (2 * δ) * (2 + 32 / δ) ^ 4) / ‖Matrix.trace (T₀ * T₀)‖

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

lemma decC_eq (T₀ : Mat) : decC S Q T₀ = decOf S.L Q.P.B₆ Q.P.B₆' Q.P.δ T₀ := rfl

/-- `ℓ_𝕋/a_j` is the side of `T^{(j)}`. -/
lemma nn_eq_ell (hj : j ≤ S.k) : ((nn (hS S) S.mT S.k j : ℕ) : ℝ) = ellT S.L S.mT / sp S.L S.k j := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  unfold nn ellT sp eta
  rw [← L_eq S]
  push_cast
  field_simp
  rw [pow_add, mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

omit [NeZero N] in
/-- The `ℓ¹`-distance on the torus is at most four times the distance. -/
lemma sum_dist_le {p : ℝ} (x y : CoreLean.Tor p) : ∑ ν, dist (x ν) (y ν) ≤ 4 * dist x y := by
  calc ∑ ν, dist (x ν) (y ν) ≤ ∑ _ν : Fin 4, dist x y := Finset.sum_le_sum fun ν _ => dist_le_pi_dist x y ν
    _ = 4 * dist x y := by simp

/-- **The decay of `N·P`** (`action_kernel_decay`, divided by `tr T₀²`). -/
lemma coeff_decay (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (T₀ : G.lieCSubmodule hG) (htr : Matrix.trace ((T₀ : Mat) * (T₀ : Mat)) ≠ 0)
    (b b' : LBond (zoneT S Q univ j hj)) :
    ‖(N : ℂ) * P b b'‖ ≤ decC S Q (T₀ : Mat) *
      Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) := by
  have hd := action_kernel_decay S Q hj R₀ P₀ hP₀ hSL hSame hM hβd hj1 c hr P hexp hsym T₀ b b'
  have htr' : 0 < ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ := norm_pos_iff.2 htr
  have hP : ‖P b b'‖ ≤ (64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) * (2 + 32 / Q.P.δ) ^ 4) /
      ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ *
        Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ htr', ← norm_mul]
    exact hd
  have hNn : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  rw [norm_mul, Complex.norm_natCast]
  calc (N : ℝ) * ‖P b b'‖ ≤ (N : ℝ) * ((64 * (zoneCH S Q * ‖(T₀ : Mat)‖) ^ 2 * Real.exp (2 * Q.P.δ) *
        (2 + 32 / Q.P.δ) ^ 4) / ‖Matrix.trace ((T₀ : Mat) * (T₀ : Mat))‖ *
        Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))) :=
        mul_le_mul_of_nonneg_left hP hNn
    _ = decC S Q (T₀ : Mat) * Real.exp (-(Q.P.δ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j)) := by
        unfold decC; ring

omit [NeZero N] in
lemma decOf_nonneg (L : ℕ) (B₆ B₆' : ℝ) {δ : ℝ} (hδ : 0 < δ) (T₀ : Mat) : 0 ≤ decOf (N := N) L B₆ B₆' δ T₀ := by
  unfold decOf; positivity

lemma momB_nonneg {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) : 0 ≤ momB C δ := by
  unfold momB
  have := Real.exp_lt_one_iff.2 (show -(δ / 4 / 4) < 0 by linarith)
  have : 0 ≤ 1 - Real.exp (-(δ / 4 / 4)) := by linarith
  positivity

/-- **`lem:action-coefficient`** (see the module documentation). -/
theorem action_coefficient (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ Cac δac : ℝ, 0 < Cac ∧ 0 < δac ∧ δac ≤ 1 ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
      -- (i)
      (∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, (∀ cb, (B cb : Mat) ∈ G.lie) →
        IsLeast {q : ℝ | ∃ X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ μ x, X μ x ∈ G.lie) ∧
          (∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb X =
            (B cb : Mat)) ∧ curvEnergy (aC (zoneT S Q univ j hj)) X = q}
          (actForm S Q hj c B B).re ∧ (actForm S Q hj c B B).im = 0) ∧
      ∃ Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        -- (ii): the coefficients of the normalised trace, unique, real, symmetric, invariant, decaying
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', Pa b b' * ntr ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
          (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
            actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P' b b' * ntr ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = Pa) ∧
        (∀ b b', (Pa b b').im = 0) ∧ (∀ b b', Pa b b' = Pa b' b) ∧
        (∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))}
          (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (b b' : LBond (zoneT S Q univ j hj)),
          Pa (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b)
              (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b') =
            lbSign r (zoneT S Q univ j hj) b * lbSign r (zoneT S Q univ j hj) b' * Pa b b') ∧
        (∀ b b', ‖Pa b b'‖ ≤
          Cac * Real.exp (-(δac * ((∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j)))) ∧
        -- (iii): the moments, with `1` in the place of `β`
        (∀ μ ν, ∑ x, polK S Q hj Pa μ ν x = 0) ∧
        (∀ μ ν κ, ‖∑ x, polK S Q hj Pa μ ν x * (nc x κ : ℂ)‖ ≤
          Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j))))) ∧
        (∀ μ ν κ l, ‖∑ x, polK S Q hj Pa μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) - invTensor μ ν κ l‖ ≤
          Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j))))) ∧
        ‖Cover.polBeta S Q hj Pa - 1‖ ≤ Cac * Real.exp (-(δac * (ellT S.L S.mT / (4 * sp S.L S.k j)))) := by
  classical
  -- the hermitian element `T₀ ≠ 0` of `𝔤^c`
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₀, hT₀, hT₀0, hT₀h⟩ := exists_herm _ hstar hX₀ hX₀0
  have htr : Matrix.trace (T₀ * T₀) ≠ 0 := fun h => by
    have := (trace_sq_herm hT₀h hT₀0).2; rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  -- the constants
  have hδ₀ := P₀.δ_pos
  set Cdec := decOf (N := N) R₀.L P₀.B₆ P₀.B₆' P₀.δ T₀ with hCdec
  set Cmom := 24 * momB Cdec (P₀.δ / 4) / (1 - Real.exp (-(P₀.δ / 4 / 2))) with hCmom
  have hCdec0 : 0 ≤ Cdec := decOf_nonneg _ _ _ hδ₀ _
  have hq : 0 < 1 - Real.exp (-(P₀.δ / 4 / 2)) := by
    have := Real.exp_lt_one_iff.2 (show -(P₀.δ / 4 / 2) < 0 by linarith); linarith
  have hCmom0 : 0 ≤ Cmom := by
    have := momB_nonneg hCdec0 (show 0 < P₀.δ / 4 by positivity); positivity
  refine ⟨max (max Cdec Cmom) 1, min (P₀.δ / 16) 1, lt_of_lt_of_le one_pos (le_max_right _ _),
    lt_min (by positivity) one_pos, min_le_right _ _, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c
  have hSame' := hSame
  obtain ⟨-, -, -, haV0, -, -, -, -, -, -, -, hB6, hB6', hδeq, -, -⟩ := hSame'
  have haV : 0 < Q.P.aV0 := by rw [haV0]; exact hP₀.2.2.2.1
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have := Q.P.one_le_C_d; have := Q.P.C_d'_pos; have := Q.P.aV1'_pos; unfold cubeEps; positivity
  have hdecC : decC S Q T₀ = Cdec := by rw [decC_eq, hB6, hB6', hδeq, hSL]
  have hδac : min (P₀.δ / 16) 1 ≤ P₀.δ / 16 := min_le_left _ _
  have hδac0 : 0 ≤ min (P₀.δ / 16) 1 := le_of_lt (lt_min (by positivity) one_pos)
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  -- the coefficients of `Matrix.trace`
  obtain ⟨P, hexp, huniq, hsym, -⟩ := action_coefficients G hG hGc hconn R₀ P₀ hP₀ ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩
    S Q hSL hSame hϱ hM hj1 hj c
  have hreal := action_kernel_real S Q hj hGc hconn haV hr hj1 c P hexp hsym ⟨T₀, hT₀⟩ hT₀h hT₀0
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hmom := action_moments S Q hj hGc hconn R₀ P₀ hP₀ ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ hSL hSame hϱ hM hβd haV hr
    hj1 c P hexp hsym hreal ⟨T₀, hT₀⟩ hT₀h hT₀0
  -- the error of the moments
  have hell : 0 ≤ ellT S.L S.mT / (4 * sp S.L S.k j) := by
    have : 0 < ellT S.L S.mT := by unfold ellT; have := S.Lpos; positivity
    positivity
  have herr : 24 * momErr S Q j T₀ ≤
      max (max Cdec Cmom) 1 * Real.exp (-(min (P₀.δ / 16) 1 * (ellT S.L S.mT / (4 * sp S.L S.k j)))) := by
    have e1 : 24 * momErr S Q j T₀ =
        Cmom * Real.exp (-(P₀.δ / 4 * (ellT S.L S.mT / (4 * sp S.L S.k j)))) := by
      rw [momErr, hdecC, hδeq, nn_eq_ell S hj, hCmom]
      have : P₀.δ / 4 * (ellT S.L S.mT / sp S.L S.k j) / 4 = P₀.δ / 4 * (ellT S.L S.mT / (4 * sp S.L S.k j)) := by
        field_simp
      rw [this]; ring
    rw [e1]
    refine mul_le_mul (le_trans (le_max_right _ _) (le_max_left _ _)) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
      (le_trans zero_le_one (le_max_right _ _))
    have h1 : min (P₀.δ / 16) 1 ≤ P₀.δ / 4 := hδac.trans (by linarith)
    have := mul_le_mul_of_nonneg_right h1 hell
    linarith
  have hm0 : 0 ≤ momErr S Q j T₀ := by
    have h := (norm_nonneg _).trans (hmom.2.1 0 0 0)
    linarith
  refine ⟨fun B hB => action_coefficient_i S Q hj hGc hconn haV hr hj1 c B hB, fun b b' => (N : ℂ) * P b b',
    fun B₁ B₂ => ?_, fun P' hP' => ?_, fun b b' => ?_, fun b b' => by simp only [hsym b b'],
    fun r t ht b b' => ?_, fun b b' => ?_, fun μ ν => hmom.1 μ ν,
    fun μ ν κ => (hmom.2.1 μ ν κ).trans (by linarith), fun μ ν κ l => (hmom.2.2 μ ν κ l).trans herr, ?_⟩
  · -- the expansion with the normalised trace
    rw [hexp]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    simp only [ntr]
    field_simp
  · -- the uniqueness
    have h := huniq (fun b b' => (N : ℂ)⁻¹ * P' b b') fun B₁ B₂ => by
      rw [hP']
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      simp only [ntr]
      ring
    funext b b'
    have h' := congrFun (congrFun h b) b'
    rw [← h']
    field_simp
  · -- real
    simp [Complex.mul_im, hreal b b']
  · -- the isometries
    have h := coeff_iso (actForm S Q hj c) P hexp huniq r (zone_isoData S Q hj r ht)
      (fun B₁ B₂ => actForm_iso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c r ht B₁ B₂) b b'
    simp only
    rw [h]; ring
  · -- the decay
    have h := coeff_decay S Q hj R₀ P₀ hP₀ hSL hSame hM hβd hj1 c hr P hexp hsym ⟨T₀, hT₀⟩ htr b b'
    have hdc : decC S Q ((⟨T₀, hT₀⟩ : G.lieCSubmodule hG) : Mat) = Cdec := hdecC
    rw [hdc] at h
    refine h.trans (mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _)) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (le_trans zero_le_one (le_max_right _ _)))
    have hsd := sum_dist_le b.val.2.1 b'.val.2.1
    have h1 : (∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j ≤ 4 * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hsd hsp.le
    have h2 : 0 ≤ (∑ ν, dist (b.val.2.1 ν) (b'.val.2.1 ν)) / sp S.L S.k j :=
      div_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) hsp.le
    have h3 := mul_le_mul_of_nonneg_right hδac h2
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P₀.δ / 16 by positivity)
    rw [hδeq]
    linarith
  · -- the coefficient `β^a`
    have h := (hmom.2.2 1 2 1 2).trans herr
    have hinv : ((invTensor 1 2 1 2 : ℝ) : ℂ) = 1 := by norm_num [invTensor]
    rw [hinv] at h
    exact h

end RetainedSmallField
end CoreLean

end
