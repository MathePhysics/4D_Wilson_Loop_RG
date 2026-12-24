module

public import CoreLean.NearFullSplit
public import CoreLean.NearD2Compare

@[expose] public section

/-! # The coefficient of the near function and the coefficients of the torus

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "the second derivatives at `0` in
the directions `X'1_b`, `Y'1_c` are multiples of `tr X'Y'`, and we compare the multiples."

For bonds `e`, `e'` of the layer `j` of `□₀` (`ẽ`, `ẽ'` the same bonds of `𝕋`), with the coefficients `m` of `Φ_□`
(`nf_ward`), `Π` of the torus function (`prop:polarisation`) and `Π^a` of the action (`lem:action-coefficient`):
`D²Φ_□(0)[X'1_e, Y'1_{e'}] = m(e, e')tr X'Y'`; the near part of the torus function is `Φ_□ ∘ P𝓑` near `0`, so its
second derivative in the directions `X'1_ẽ`, `Y'1_ẽ'` is `D²Φ_□(0)[X'1_e + S, Y'1_{e'} + S']` (`D2_compare`,
`iotaD_single`); and the near part is the torus function minus its far part (`full_split`). Hence
`(Nm(e, e') − (NΠ(ẽ, ẽ') − β_jΠ^a(ẽ, ẽ')))ntr X'Y'` is minus the three cross terms with `S`, `S'` minus the second
derivative of the far part (`coeff_identity`).
* `trace_eq_ntr`, `single_sum`, `coeff_identity`. -/

open Set Metric Filter Topology Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
lemma trace_eq_ntr [NeZero N] (X : Mat) : Matrix.trace X = (N : ℂ) * ntr X := by
  unfold ntr
  have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  field_simp

omit [NeZero N] in
open Classical in
/-- The coefficient form at two single-bond directions. -/
lemma single_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {hG : G.LieInput} (P : ι → ι → ℂ) (F : Mat → ℂ)
    (hF : F 0 = 0) (e e' : ι) (X' Y' : G.lieCSubmodule hG) :
    ∑ b, ∑ b', P b b' * F (((Pi.single e X' : ι → G.lieCSubmodule hG) b : Mat) *
      ((Pi.single e' Y' : ι → G.lieCSubmodule hG) b' : Mat)) = P e e' * F ((X' : Mat) * (Y' : Mat)) := by
  classical
  rw [Finset.sum_eq_single e (fun b _ hb => Finset.sum_eq_zero fun b' _ => by
      rw [Pi.single_eq_of_ne hb]; simp [hF]) (by simp),
    Finset.sum_eq_single e' (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb']; simp [hF]) (by simp)]
  simp

open Classical in
/-- **The identity of the coefficients** (see the module documentation). -/
theorem coeff_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb)
    {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (hj : j ≤ S.k)
    (c_u : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) (βj : ℝ)
    (Φ : (LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) → ℂ) {ρΦ : ℝ} (hρΦ : 0 < ρΦ)
    (hΦan : ∀ B, ‖B‖ < ρΦ → AnalyticAt ℂ Φ B) (hd1 : fderiv ℂ Φ 0 = 0)
    (hward : ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q (cube0 S n k) j hj)) → G.lieCSubmodule hG)
      (B₁ : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG),
      iteratedFDeriv ℂ 2 Φ 0 ![dlS (zoneT S Q (cube0 S n k) j hj) lam, B₁] = 0)
    (m : LBond (zoneT S Q (cube0 S n k) j hj) → LBond (zoneT S Q (cube0 S n k) j hj) → ℂ)
    (hm : ∀ B₁ B₂ : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG,
      iteratedFDeriv ℂ 2 Φ 0 ![B₁, B₂] = ∑ b, ∑ b', m b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (heq : (fun B => Φ (projL hG (calB (k := k) c_u B))) =ᶠ[𝓝 0] fNear n k c_u E βj)
    (P Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hP : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      polForm S c_u E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hPa : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c_u B₁ B₂ = ∑ b, ∑ b', Pa b b' * ntr ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hcdP : ContDiffAt ℂ 2 (polPhi S c_u E) 0) (hcdA : ContDiffAt ℂ 2 (actPhi S Q hj c_u) 0)
    (hcdF : ContDiffAt ℂ 2 (fFar n k c_u E βj) 0)
    (e e' : LBond (zoneT S Q (cube0 S n k) j hj)) (he : e.scale = j) (he' : e'.scale = j)
    (X' Y' : G.lieCSubmodule hG) :
    ((N : ℂ) * m e e' - ((N : ℂ) * P (torusBond e he) (torusBond e' he') - βj * Pa (torusBond e he) (torusBond e' he'))) *
        ntr ((X' : Mat) * (Y' : Mat)) =
      -(fderiv ℂ (fderiv ℂ Φ) 0 (remD (k := k) c_u (Pi.single (torusBond e he) X')) (Pi.single e' Y') +
        fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single e X') (remD (k := k) c_u (Pi.single (torusBond e' he') Y')) +
        fderiv ℂ (fderiv ℂ Φ) 0 (remD (k := k) c_u (Pi.single (torusBond e he) X'))
          (remD (k := k) c_u (Pi.single (torusBond e' he') Y'))) -
      iteratedFDeriv ℂ 2 (fFar n k c_u E βj) 0 ![Pi.single (torusBond e he) X', Pi.single (torusBond e' he') Y'] := by
  classical
  set v := (Pi.single (torusBond e he) X' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
  set w := (Pi.single (torusBond e' he') Y' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
  -- the near part through the data map
  have hnear := D2_compare G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u Φ
    (fNear n k c_u E βj) hρΦ hΦan hd1 hward heq v w
  rw [iotaD_single e he X', iotaD_single e' he' Y'] at hnear
  -- the near part as the torus function minus the far part
  have hfun : fNear n k c_u E βj = (polPhi S c_u E - (βj : ℂ) • actPhi S Q hj c_u) - fFar n k c_u E βj := by
    funext B
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [full_split]; ring
  have hcdA' : ContDiffAt ℂ 2 ((βj : ℂ) • actPhi S Q hj c_u) 0 := hcdA.const_smul (βj : ℂ)
  have hcdFull : ContDiffAt ℂ 2 (polPhi S c_u E - (βj : ℂ) • actPhi S Q hj c_u) 0 := hcdP.sub hcdA'
  have hsplit : iteratedFDeriv ℂ 2 (fNear n k c_u E βj) 0 ![v, w] =
      (polForm S c_u E v w - (βj : ℂ) * actForm S Q hj c_u v w) -
        iteratedFDeriv ℂ 2 (fFar n k c_u E βj) 0 ![v, w] := by
    rw [hfun, iteratedFDeriv_sub_apply hcdFull hcdF, sub_apply, iteratedFDeriv_sub_apply hcdP hcdA', sub_apply,
      iteratedFDeriv_const_smul_apply hcdA, smul_apply]
    rfl
  -- the coefficient forms at the single bonds
  have hPv : polForm S c_u E v w = P (torusBond e he) (torusBond e' he') * Matrix.trace ((X' : Mat) * (Y' : Mat)) :=
    (hP v w).trans (single_sum P Matrix.trace (Matrix.trace_zero _ _) _ _ X' Y')
  have hPav : actForm S Q hj c_u v w = Pa (torusBond e he) (torusBond e' he') * ntr ((X' : Mat) * (Y' : Mat)) :=
    (hPa v w).trans (single_sum Pa ntr (by simp [ntr]) _ _ X' Y')
  have hmv : fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single e X') (Pi.single e' Y') = m e e' * Matrix.trace ((X' : Mat) * (Y' : Mat)) := by
    have h := hm (Pi.single e X') (Pi.single e' Y')
    rw [iteratedFDeriv_two_apply] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [h]
    exact single_sum m Matrix.trace (Matrix.trace_zero _ _) _ _ X' Y'
  -- the bilinear expansion
  have hbil : fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single e X' + remD (k := k) c_u v) (Pi.single e' Y' + remD (k := k) c_u w) =
      fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single e X') (Pi.single e' Y') +
        (fderiv ℂ (fderiv ℂ Φ) 0 (remD (k := k) c_u v) (Pi.single e' Y') +
          fderiv ℂ (fderiv ℂ Φ) 0 (Pi.single e X') (remD (k := k) c_u w) +
          fderiv ℂ (fderiv ℂ Φ) 0 (remD (k := k) c_u v) (remD (k := k) c_u w)) := by
    simp only [map_add, add_apply]
    ring
  rw [hsplit, hPv, hPav, hbil, hmv] at hnear
  rw [trace_eq_ntr] at hnear
  linear_combination (-1 : ℂ) * hnear

end RetainedSmallField
end CoreLean

end
