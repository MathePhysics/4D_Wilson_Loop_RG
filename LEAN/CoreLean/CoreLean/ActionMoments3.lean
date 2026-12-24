module

public import CoreLean.ActionChainDecay
public import CoreLean.CoverInfinite
public import CoreLean.PolTorusComplex

@[expose] public section

/-! # The moments of the polarisation of the action

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:action-coefficient`(iii): "With
`Π^a_{μν}(x) ≔ Π^a(⟨0, a_je_μ⟩, ⟨x, x + a_je_ν⟩)`, the three identities `eq:polarisation-moments` hold for `Π^a` with
the number `1` in the place of `β(𝐄)`, each up to an error of at most `C_ace^{−δ_acℓ_𝕋/(4a_j)}`."

The core's trace is normalised, `tr X = N⁻¹ Tr X`, while the coefficients `P` of the formalisation expand the form
with `Matrix.trace` (`action_coefficients`, as in `prop_polarisation`); so the core's `Π^a(b, b')` is `N·P(b, b')`, and
the moments are stated for `N·polK P`. The points `x` of `T^{(j)}` with the coordinates `nc x ∈ (−ℓ/2, ℓ/2]⁴`,
`ℓ = ℓ_𝕋/a_j`, correspond to the points of `MomentumTorus` of the side `ℓ` (`siteOfTor`), and on them
`N·polK P μ ν = K_{μν}` (`polK_siteOfTor`), so the moments are those of `kerK_moments`, with the decay of
`kerK_chain_decay`.
* `siteOfTor`, `crd_zfine`, `bondT_eq`, `Kj_eq_nn`, `siteOfTor_bijective`, `nc_siteOfTor`, `polK_siteOfTor`,
  `tensorT_eq_invTensor`, `momErr`, `action_moments`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths SFBounds BlockFormDirichlet.LayerBump TorusFourier MomentumSymbols Polarisation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The point of `T^{(j)}` of the point `y` of the torus of the side `ℓ_𝕋/a_j`. -/
def siteOfTor (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) : Site (nn (hS S) S.mT S.k j) :=
  fun ν => ((y ν).val : ZMod (nn (hS S) S.mT S.k j))

lemma crd_zfine (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) :
    crd S j (S.ef (zfine S Q hj y)) = siteOfTor S Q hj y := by
  have hinj := Lattices.emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT) S.Lpos (N0_eq S)
  have hinv : Function.invFun S.ef (S.ef (zfine S Q hj y)) = zfine S Q hj y := Function.leftInverse_invFun hinj _
  funext ν
  simp only [crd, hinv, siteOfTor]
  have hz : zfine S Q hj y ν = (((S.L ^ j * (y ν).val : ℕ)) : ZMod (SequenceAverages.N0 (zoneT S Q univ j hj))) := by
    unfold zfine; rw [tr_emb (S := zoneT S Q univ j hj) hj]; rfl
  have hlt : S.L ^ j * (y ν).val < SequenceAverages.N0 (zoneT S Q univ j hj) := by
    rw [← L_pow_mul_K (S := zoneT S Q univ j hj) hj]
    exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos S.Lpos _)
  have hv : (zfine S Q hj y ν).val = S.L ^ j * (y ν).val := by
    rw [hz, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  show (((zfine S Q hj y ν).val / S.L ^ j : ℕ) : ZMod (nn (hS S) S.mT S.k j)) = _
  rw [hv, Nat.mul_div_cancel_left _ (pow_pos S.Lpos _)]

lemma bondT_eq (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (μ : Fin 4) :
    bondT S Q hj y μ = zoneBond S Q hj (siteOfTor S Q hj y) μ := by
  unfold bondT; rw [crd_zfine]

/-- The side of `T^{(j)}` in the unit `a_j`. -/
lemma Kj_eq_nn : Kj (zoneT S Q univ j hj) j = nn (hS S) S.mT S.k j := by
  show 2 * S.L ^ (S.mT + S.k - j) = 2 * (2 * hS S + 1) ^ (S.mT + (S.k - j))
  rw [← L_eq S, show S.mT + S.k - j = S.mT + (S.k - j) by omega]

omit [NeZero N] in
lemma cast_val_bijective {K n : ℕ} [NeZero K] [NeZero n] (e : K = n) :
    Function.Bijective (fun y : Fin 4 → ZMod K => fun ν => ((y ν).val : ZMod n)) ∧
      ∀ (y : Fin 4 → ZMod K) κ, (((y κ).val : ZMod n)).valMinAbs = (y κ).valMinAbs := by
  subst e
  refine ⟨?_, fun y κ => by rw [ZMod.natCast_zmod_val]⟩
  convert Function.bijective_id
  exact ZMod.natCast_zmod_val _

lemma siteOfTor_bijective : Function.Bijective (siteOfTor S Q hj) :=
  (cast_val_bijective (Kj_eq_nn S Q hj)).1

lemma nc_siteOfTor (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) (κ : Fin 4) :
    nc (siteOfTor S Q hj y) κ = nc y κ :=
  (cast_val_bijective (Kj_eq_nn S Q hj)).2 y κ

lemma siteOfTor_zero : siteOfTor S Q hj 0 = 0 := by
  funext ν; simp [siteOfTor]

/-- **On the points of `T^{(j)}`, `N` times the kernel is the explicit kernel.** -/
lemma polK_siteOfTor (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re)
    (μ ν : Fin 4) (y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j)) :
    (N : ℂ) * polK S Q hj P μ ν (siteOfTor S Q hj y) =
      (kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν y : ℂ) := by
  rw [kerK_eq_coeff S Q hj hGc hconn haV hr hj1 c P hexp hsym hreal T₀ hT hτ y μ ν, polK, ← siteOfTor_zero S Q hj,
    ← bondT_eq, ← bondT_eq]
  have e : P (bondT S Q hj 0 μ) (bondT S Q hj y ν) = ((P (bondT S Q hj 0 μ) (bondT S Q hj y ν)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact hreal _ _)
  conv_lhs => rw [e]
  push_cast; ring

lemma tensorT_eq_invTensor (μ ν κ l : Fin 4) : tensorT μ ν κ l = invTensor μ ν κ l := by
  unfold tensorT invTensor dlt
  by_cases h1 : μ = κ <;> by_cases h2 : ν = l <;> by_cases h3 : μ = l <;> by_cases h4 : ν = κ <;>
    by_cases h5 : μ = ν <;> by_cases h6 : κ = l <;> simp [h1, h2, h3, h4, h5, h6]

variable (j) in
/-- The error of the moments: `E = B(C, δ')e^{−δ'ℓ/4}/(1 − e^{−δ'/2})` with `δ' = δ/4`, `ℓ = ℓ_𝕋/a_j`, and the
constant `C` of `kerK_chain_decay`. -/
def momErr (T₀ : Mat) : ℝ :=
  momB (decC S Q T₀) (Q.P.δ / 4) * Real.exp (-(Q.P.δ / 4 * (nn (hS S) S.mT S.k j : ℕ) / 4)) /
    (1 - Real.exp (-(Q.P.δ / 4 / 2)))

/-- **The moments of the polarisation of the action on one torus.** -/
theorem action_moments (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hsimple : SimpleLie hG) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (hβd : Q.βd ≤ Q.P.βb) (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j)
    (c : ZoneChart S Q univ j hj) (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (hreal : ∀ b b', (P b b').im = 0)
    (T₀ : G.lieCSubmodule hG) (hT : (T₀ : Mat)ᴴ = T₀) (h0 : (T₀ : Mat) ≠ 0) :
    (∀ μ ν, ∑ x, (N : ℂ) * polK S Q hj P μ ν x = 0) ∧
      (∀ μ ν κ, ‖∑ x, (N : ℂ) * polK S Q hj P μ ν x * (nc x κ : ℂ)‖ ≤ 4 * momErr S Q j (T₀ : Mat)) ∧
      (∀ μ ν κ l, ‖∑ x, (N : ℂ) * polK S Q hj P μ ν x * ((nc x κ : ℂ) * (nc x l : ℂ)) - invTensor μ ν κ l‖ ≤
        24 * momErr S Q j (T₀ : Mat)) := by
  have hτ : 0 < (ntr ((T₀ : Mat) * (T₀ : Mat))).re := by
    have h := (trace_sq_herm hT h0).2
    rw [ntr, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    have : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    positivity
  have hterm := polK_siteOfTor S Q hj hGc hconn haV hr hj1 c P hexp hsym hreal T₀ hT hτ
  have hsum : ∀ f : Site (nn (hS S) S.mT S.k j) → ℂ, ∑ x, f x = ∑ y, f (siteOfTor S Q hj y) := fun f =>
    ((siteOfTor_bijective S Q hj).sum_comp f).symm
  have hrL : 1 ≤ hS S := by have := S.three_le_L; have := L_eq S; omega
  have hK₀ : 4 ≤ Kj (zoneT S Q univ j hj) j := by
    show 4 ≤ 2 * S.L ^ (S.mT + S.k - j)
    have h1 : S.L ≤ S.L ^ (S.mT + S.k - j) :=
      Nat.le_self_pow (by have := S.one_le_mT; omega) _
    have := S.three_le_L; omega
  have hδ : 0 < Q.P.δ / 4 := by have := Q.P.δ_pos; positivity
  have hE : momErr S Q j (T₀ : Mat) = momB (decC S Q (T₀ : Mat)) (Q.P.δ / 4) *
      Real.exp (-(Q.P.δ / 4 * (Kj (zoneT S Q univ j hj) j : ℕ) / 4)) / (1 - Real.exp (-(Q.P.δ / 4 / 2))) := by
    rw [momErr, Kj_eq_nn S Q hj]
  have hm := fun μ ν => kerK_moments (rj (zoneT S Q univ j hj) j) (hS S) (Kj (zoneT S Q univ j hj) j) hrL hK₀ μ ν hδ
    (kerK_chain_decay S Q hj hGc hconn R₀ P₀ hP₀ hsimple hSL hSame hϱ hM hβd haV hr hj1 T₀ hT h0 μ ν)
  refine ⟨fun μ ν => ?_, fun μ ν κ => ?_, fun μ ν κ l => ?_⟩
  · rw [hsum]
    simp only [hterm]
    rw [← Complex.ofReal_sum, (hm μ ν).1, Complex.ofReal_zero]
  · rw [hsum, hE]
    simp only [hterm, nc_siteOfTor]
    have e : ∑ y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j),
        (kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν y : ℂ) * (nc y κ : ℂ) =
        ((∑ y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j),
          kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν y * (nc y κ : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (hm μ ν).2.1 κ
  · rw [hsum, hE]
    simp only [hterm, nc_siteOfTor]
    have e : ∑ y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j),
        (kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν y : ℂ) * ((nc y κ : ℂ) * (nc y l : ℂ)) -
          (invTensor μ ν κ l : ℂ) =
        ((∑ y : TorusFourier.Tor (Kj (zoneT S Q univ j hj) j),
          kerK (rj (zoneT S Q univ j hj) j) (Kj (zoneT S Q univ j hj) j) μ ν y * ((nc y κ : ℝ) * (nc y l : ℝ)) -
            tensorT μ ν κ l : ℝ) : ℂ) := by
      rw [tensorT_eq_invTensor]; push_cast; rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs]
    exact (hm μ ν).2.2 κ l

end RetainedSmallField
end CoreLean

end
