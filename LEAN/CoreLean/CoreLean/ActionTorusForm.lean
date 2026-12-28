module

public import CoreLean.ActionReal
public import CoreLean.ActionProject

@[expose] public section

/-! # The polarisation of the action is the minimal form of `MomentumTorus`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "By (ii), the translation invariance, and
Proposition `prop:momentum-space`(iv) for one component, for a real `1`-form `B` on `T^{(j)}` …".

For a Hermitian `T₀ ≠ 0` of `𝔤^c` and a real scalar `1`-form `β` on `T^{(j)}`, in the coordinates of `MomentumTorus`,
let `B_β = βT₀` (`dataOf`). By (i), `Re Π^a(B_β, B_β)` is the minimum of `⟨∂X, ∂X⟩` over the `𝔤`-valued `X` with
`a_jQ_jX = B_β`; the minimum may be taken over the fields `X = ξT₀` (`curv_proj_le`, `Lseq_map`), for which
`⟨∂X, ∂X⟩ = a_j²tr T₀² energy0(ξ ∘ tr)` (`curv_scalar`) and the constraint is `Q_k(ξ ∘ tr) = β/a_j` (`Lseq_bondT`).
By `MomentumTorus.minimal_form` the minimum is `a_j²tr T₀² rhs(β/a_j) = tr T₀² rhs(β)` (`actForm_dataOf`).
* `bondEquiv`, `dataOf`, `dataOf_bondT`, `rhs_scale`, `curv_scalar`, `actForm_dataOf`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `rhs(cB) = c²rhs(B)` for real `c`. -/
lemma rhs_scale (r K : ℕ) [NeZero K] (c : ℝ) (B : Fin 4 → TorusFourier.Tor K → ℂ) :
    MomentumTorus.rhs r K (fun μ y => (c : ℂ) * B μ y) = c ^ 2 * MomentumTorus.rhs r K B := by
  unfold MomentumTorus.rhs
  have e : ∀ μ ν, (fun y => MomentumTorus.d1 K μ (fun y => (c : ℂ) * B ν y) y -
      MomentumTorus.d1 K ν (fun y => (c : ℂ) * B μ y) y) =
      fun y => (c : ℂ) * (MomentumTorus.d1 K μ (B ν) y - MomentumTorus.d1 K ν (B μ) y) := fun μ ν => by
    funext y; simp only [MomentumTorus.d1]; ring
  simp only [e, TorusFourier.hat_smul, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun q _ => ?_
  ring

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The bonds of the layer as the pairs `(y, μ)`. -/
def bondEquiv : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) × Fin 4 ≃ LBond (zoneT S Q univ j hj) :=
  Equiv.ofBijective _ (bondT_bijective S Q hj)

/-- The data `βT₀`. -/
def dataOf (β : Fin 4 → TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) → ℝ) (T₀ : G.lieCSubmodule hG) :
    LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG := fun cb =>
  ((β ((bondEquiv S Q hj).symm cb).2 ((bondEquiv S Q hj).symm cb).1 : ℝ) : ℂ) • T₀

lemma dataOf_bondT (β : Fin 4 → TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) → ℝ) (T₀ : G.lieCSubmodule hG)
    (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ : Fin 4) :
    dataOf S Q hj β T₀ (bondT S Q hj y μ) = ((β μ y : ℝ) : ℂ) • T₀ := by
  have h : (bondEquiv S Q hj).symm (bondT S Q hj y μ) = (y, μ) := (bondEquiv S Q hj).symm_apply_apply (y, μ)
  simp only [dataOf, h]

/-- **`⟨∂(ξM), ∂(ξM)⟩ = a_j²tr M² energy0(ξ ∘ tr)`** for real `ξ`. -/
lemma curv_scalar (ξ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℝ) (M : Mat) :
    curvEnergy (aC (zoneT S Q univ j hj)) (fun μ x => (ξ μ x : ℂ) • M) =
      ((sp S.L S.k j : ℝ) : ℂ) ^ 2 * ntr (M * M) *
        ((MomentumTorus.energy0 (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
          (fun μ z => (ξ μ (tr (S := zoneT S Q univ j hj) j z) : ℂ)) : ℝ) : ℂ) := by
  have h0 := energy0_tr (zoneT S Q univ j hj) hj (fun μ x => (ξ μ x : ℂ))
  rw [curvEnergy_smul_mat _ (aC_ne _)]
  erw [h0]
  have hc : curlF (S := zoneT S Q univ j hj) (fun μ x => (ξ μ x : ℂ)) =
      ∑ x : Site (SequenceAverages.N0 (zoneT S Q univ j hj)), 1 / 2 * ∑ μ, ∑ ν,
        ((ξ ν (x + unit _ μ) - ξ ν x) - (ξ μ (x + unit _ ν) - ξ μ x)) ^ 2 := by
    unfold curlF
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [show ((ξ ν (x + unit _ μ) : ℂ) - ξ ν x) - ((ξ μ (x + unit _ ν) : ℂ) - ξ μ x) =
      (((ξ ν (x + unit _ μ) - ξ ν x) - (ξ μ (x + unit _ ν) - ξ μ x) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hc]
  have hn : ((2 * rj (zoneT S Q univ j hj) j + 1 : ℕ) : ℝ) = (S.L : ℝ) ^ j := by
    rw [n_eq (zoneT S Q univ j hj) j]; push_cast; rfl
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * a0 (zoneT S Q univ j hj) := rfl
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := pow_pos (by exact_mod_cast S.Lpos) _
  rw [hn, hsp, show aC (zoneT S Q univ j hj) = ((a0 (zoneT S Q univ j hj) : ℝ) : ℂ) from rfl]
  have hL' : ((S.L : ℂ) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast S.Lpos.ne')
  push_cast
  field_simp

/-- **`Re Π^a(βT₀, βT₀) = tr T₀² rhs(β)`** (see the module documentation). -/
theorem actForm_dataOf (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (β : Fin 4 → TorusFourier.Tor (Kj (zoneT S Q univ j hj) j) → ℝ) :
    (actForm S Q hj c (dataOf S Q hj β T₀) (dataOf S Q hj β T₀)).re =
      (ntr ((T₀ : Mat) * (T₀ : Mat))).re * MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
        (fun μ y => (β μ y : ℂ)) := by
  classical
  have hTl : (T₀ : Mat) ∈ G.lie := herm_lieC_mem_lie ((GaugeGroup.mem_lieCSubmodule _).mp T₀.2) hT
  have hT0 : (T₀ : Mat) ≠ 0 := fun h => by rw [h, zero_mul] at hτ; simp [ntr] at hτ
  have hτi : (ntr ((T₀ : Mat) * (T₀ : Mat))).im = 0 := ntr_herm_im hT hT
  have hspos : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hB : ∀ cb, ((dataOf S Q hj β T₀ cb : G.lieCSubmodule hG) : Mat) ∈ G.lie := fun cb => by
    show ((β _ _ : ℝ) : ℂ) • (T₀ : Mat) ∈ G.lie
    exact G.smul_mem_lie hTl _
  obtain ⟨⟨X₀, hX₀, hL₀, hE₀⟩, hlow⟩ := (action_coefficient_i S Q hj hGc hconn haV hr hj1 c _ hB).1
  -- the real `X` have real energies
  have hre : ∀ X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ μ x, X μ x ∈ G.lie) →
      curvEnergy (aC (zoneT S Q univ j hj)) X = ((curvEnergy (aC (zoneT S Q univ j hj)) X).re : ℂ) := fun X hX => by
    rw [curvEnergy_real _ X fun μ x => (hX μ x).1, Complex.ofReal_re]
  -- the scaled data
  obtain ⟨hlower, A, hA, hAE⟩ := MomentumTorus.minimal_form (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
    (fun μ y => β μ y / sp S.L S.k j)
  have hrhs : MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
      (fun μ y => ((β μ y / sp S.L S.k j : ℝ) : ℂ)) =
      (sp S.L S.k j)⁻¹ ^ 2 * MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
        (fun μ y => (β μ y : ℂ)) := by
    rw [← rhs_scale]
    congr 1
    funext μ y
    push_cast; ring
  -- the energy and the constraint of the fields `ξT₀`
  have hcurv : ∀ ξ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℝ,
      (curvEnergy (aC (zoneT S Q univ j hj)) (fun μ x => (ξ μ x : ℂ) • (T₀ : Mat))).re =
        sp S.L S.k j ^ 2 * (ntr ((T₀ : Mat) * (T₀ : Mat))).re *
          MomentumTorus.energy0 (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
            (fun μ z => (ξ μ (tr (S := zoneT S Q univ j hj) j z) : ℂ)) := fun ξ => by
    rw [curv_scalar S Q hj ξ (T₀ : Mat)]
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, hτi]
    ring
  have hcons : ∀ ξ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℝ,
      (∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb
        (fun μ x => (ξ μ x : ℂ) • (T₀ : Mat)) = (dataOf S Q hj β T₀ cb : Mat)) ↔
      ∀ μ y, MomentumTorus.Qop (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
        (fun ρ z => (ξ ρ (tr (S := zoneT S Q univ j hj) j z) : ℂ)) μ y = ((β μ y / sp S.L S.k j : ℝ) : ℂ) := by
    intro ξ
    have hsp0 : ((sp S.L S.k j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hspos.ne'
    constructor
    · intro h μ y
      have h1 := h (bondT S Q hj y μ)
      rw [Lseq_bondT, dataOf_bondT] at h1
      have h2 := smul_left_injective ℂ hT0 h1
      push_cast
      field_simp
      rw [← h2]; ring
    · intro h cb
      obtain ⟨⟨y, μ⟩, rfl⟩ := (bondEquiv S Q hj).surjective cb
      show RemainderLink.Lseq _ _ _ _ (bondT S Q hj y μ) _ = (dataOf S Q hj β T₀ (bondT S Q hj y μ) : Mat)
      rw [Lseq_bondT, dataOf_bondT, h μ y]
      push_cast
      congr 1
      field_simp
  refine le_antisymm ?_ ?_
  · -- the upper bound: the minimiser of `MomentumTorus`
    set ξ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℝ :=
      fun μ x => A μ (trinv (S := zoneT S Q univ j hj) j x) with hξ
    have hξtr : (fun μ z => (ξ μ (tr (S := zoneT S Q univ j hj) j z) : ℂ)) = fun μ z => (A μ z : ℂ) := by
      funext μ z; simp only [hξ, trinv_tr (S := zoneT S Q univ j hj) hj]
    have hXl : ∀ μ x, (ξ μ x : ℂ) • (T₀ : Mat) ∈ G.lie := fun μ x => G.smul_mem_lie hTl _
    have hXL := (hcons ξ).2 (fun μ y => by rw [hξtr]; exact hA μ y)
    have h := hlow ⟨fun μ x => (ξ μ x : ℂ) • (T₀ : Mat), hXl, hXL,
      hre _ hXl⟩
    refine h.trans (le_of_eq ?_)
    rw [hcurv, hξtr, hAE, hrhs]
    field_simp
  · -- the lower bound: the projection of the minimiser of (i)
    set ξ₀ : Fin 4 → Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℝ :=
      fun μ x => (ntr ((T₀ : Mat) * X₀ μ x)).re / (ntr ((T₀ : Mat) * (T₀ : Mat))).re with hξ₀
    have hle := curv_proj_le (a0 (zoneT S Q univ j hj)) (T₀ : Mat) hT hτ X₀ fun μ x => (hX₀ μ x).1
    -- the projection satisfies the constraint
    let φ : Mat →ₗ[ℝ] Mat :=
      { toFun := fun Z => ((ntr ((T₀ : Mat) * Z)).re / (ntr ((T₀ : Mat) * (T₀ : Mat))).re : ℝ) • (T₀ : Mat)
        map_add' := fun Z W => by
          rw [mul_add, ← ntrL_apply, map_add, ntrL_apply, ntrL_apply, Complex.add_re, add_div, add_smul]
        map_smul' := fun r Z => by
          rw [RingHom.id_apply, smul_smul, Matrix.mul_smul, ← ntrL_apply]
          rw [show r • ((T₀ : Mat) * Z) = (r : ℂ) • ((T₀ : Mat) * Z) from (Complex.coe_smul r _).symm, map_smul,
            ntrL_apply, smul_eq_mul, Complex.re_ofReal_mul, mul_div_assoc] }
    have hφ : ∀ cb, φ ((dataOf S Q hj β T₀ cb : G.lieCSubmodule hG) : Mat) =
        ((dataOf S Q hj β T₀ cb : G.lieCSubmodule hG) : Mat) := fun cb => by
      show ((ntr ((T₀ : Mat) * (((β _ _ : ℝ) : ℂ) • (T₀ : Mat)))).re / (ntr ((T₀ : Mat) * (T₀ : Mat))).re : ℝ) •
        (T₀ : Mat) = ((β _ _ : ℝ) : ℂ) • (T₀ : Mat)
      rw [Matrix.mul_smul, ← ntrL_apply, map_smul, ntrL_apply, smul_eq_mul, Complex.re_ofReal_mul,
        mul_div_assoc, div_self hτ.ne', mul_one, Complex.coe_smul]
    have hXL : ∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb
        (fun μ x => (ξ₀ μ x : ℂ) • (T₀ : Mat)) = (dataOf S Q hj β T₀ cb : Mat) := fun cb => by
      have h := Lseq_map (zoneT S Q univ j hj) φ X₀ cb
      rw [hL₀ cb, hφ cb] at h
      rw [← h]
      congr 1
    have hQ := (hcons ξ₀).1 hXL
    have hlo := hlower (fun μ z => ξ₀ μ (tr (S := zoneT S Q univ j hj) j z)) hQ
    have hE : (curvEnergy (aC (zoneT S Q univ j hj)) X₀).re = (actForm S Q hj c (dataOf S Q hj β T₀)
        (dataOf S Q hj β T₀)).re := by rw [hE₀, Complex.ofReal_re]
    rw [← hE]
    refine le_trans ?_ hle
    have h2 : (curvEnergy (a0 (zoneT S Q univ j hj) : ℂ) (fun μ x => (ξ₀ μ x : ℂ) • (T₀ : Mat))).re =
        sp S.L S.k j ^ 2 * (ntr ((T₀ : Mat) * (T₀ : Mat))).re *
          MomentumTorus.energy0 (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
            (fun μ z => (ξ₀ μ (tr (S := zoneT S Q univ j hj) j z) : ℂ)) := hcurv ξ₀
    rw [h2]
    rw [hrhs] at hlo
    have hk : 0 ≤ sp S.L S.k j ^ 2 * (ntr ((T₀ : Mat) * (T₀ : Mat))).re := by positivity
    calc (ntr ((T₀ : Mat) * (T₀ : Mat))).re * MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
          (fun μ y => (β μ y : ℂ)) = sp S.L S.k j ^ 2 * (ntr ((T₀ : Mat) * (T₀ : Mat))).re *
          ((sp S.L S.k j)⁻¹ ^ 2 * MomentumTorus.rhs (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j)
            (fun μ y => (β μ y : ℂ))) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hk

end RetainedSmallField
end CoreLean

end
