module

public import CoreLean.PolarisationPhiWard
public import CoreLean.PolarisationDecay

@[expose] public section

/-! # `def:polarisation`(ii) and `prop:polarisation`(i), (iii): the coefficients `Π(b, b')`

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:polarisation`(ii): "If the centre of `𝔤` is trivial and `𝔤` is simple, then
`Π(B₁, B₂) = Σ_{b,b'}Π(b, b')tr B₁(b)B₂(b')` with complex numbers `Π(b, b')`", and `prop:polarisation`(i), (iii), and the
symmetry `Π(b, b') = Π(b', b)` of (ii).

The simplicity of `𝔤` is the hypothesis `SimpleLie`: the adjoint action on `𝔤^c` is irreducible and `𝔤^c` is not
abelian (for a compact Lie algebra, the simplicity of `𝔤`). The polarisation is the second form `D₂` of the data of
`lem:ward` for `Φ` (`polarisation_ward_data`), so `PolarisationCoeff` gives the numbers `Π(b, b')`, unique, symmetric,
with `Σ_bΠ(b, b')(dλ)(b) = 0` for every function `λ` of the fine sites (in particular for every real function on
`T^{(j)}`, extended to the fine sites); and `Π(b, b')tr(TT^*) = Π(T1_b, T^*1_{b'})` for a fixed `T ∈ 𝔤^c`, `T ≠ 0`, so
that `polarisation_decay` gives (i) with the constant `C₉` of `polarisation_decay` times `|T|²/tr(TT^*)`, a number which
depends on `G` only (the core fixes `T ∈ 𝔤` with `|T| = 1`).
* `SimpleLie`, `exists_herm`, `dataL_two`, `dataL_single`, `polarisation_coefficients`. -/

open Set Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝔤` is simple**: the adjoint action on `𝔤^c` is irreducible, and `𝔤^c` is not abelian. -/
def SimpleLie (hG : G.LieInput) : Prop :=
  InvariantForm.AdIrreducible (G.lieCSubmodule hG) ∧
    ∃ X ∈ G.lieCSubmodule hG, ∃ Y ∈ G.lieCSubmodule hG, X * Y - Y * X ≠ 0

/-- A subspace closed under `ᴴ` which is not `0` contains a hermitian matrix which is not `0`. -/
theorem exists_herm (V : Submodule ℂ Mat) (hstar : ∀ X ∈ V, Xᴴ ∈ V) {X : Mat} (hX : X ∈ V) (hX0 : X ≠ 0) :
    ∃ T ∈ V, T ≠ 0 ∧ Tᴴ = T := by
  by_cases h : X + Xᴴ = 0
  · refine ⟨Complex.I • X, V.smul_mem _ hX, smul_ne_zero Complex.I_ne_zero hX0, ?_⟩
    have hXs : Xᴴ = -X := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h
    rw [conjTranspose_smul, hXs, smul_neg, Complex.star_def, Complex.conj_I, neg_smul, neg_neg]
  · refine ⟨X + Xᴴ, V.add_mem hX (hstar X hX), h, ?_⟩
    rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm]

omit [NeZero N] in
theorem dataL_two {hG : G.LieInput} (T : SeqDom) (B₁ B₂ : LBond T → G.lieCSubmodule hG) :
    (fun i => dataL hG T ((![B₁, B₂] : Fin 2 → LBond T → G.lieCSubmodule hG) i)) =
      ![dataL hG T B₁, dataL hG T B₂] := by
  funext i; fin_cases i <;> rfl

omit [NeZero N] in
open Classical in
theorem dataL_single {hG : G.LieInput} (T : SeqDom) (b : LBond T) {X : Mat} (hX : X ∈ G.lieCSubmodule hG) :
    dataL hG T (Pi.single b ⟨X, hX⟩) = Ward.WardData.single b X := by
  classical
  funext cb
  rw [dataL_apply]
  by_cases h : cb = b
  · subst h; simp [Ward.WardData.single]
  · simp [Ward.WardData.single, h]

/-- **The coefficients `Π(b, b')`**, `def:polarisation`(ii), with (i), (iii), and the symmetry of (ii). -/
theorem polarisation_coefficients (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ T : OldFamily (S := S) Q j α₀ α₁ E₀ κ,
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        -- `def:polarisation`(ii)
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          polForm S c T.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
        -- the numbers are unique
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
          (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
            polForm S c T.E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = P) ∧
        -- (i)
        (∀ b b', ‖P b b'‖ ≤ Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
            (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) *
            Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))) ∧
        -- the symmetry of (ii)
        (∀ b b', P b b' = P b' b) ∧
        -- (iii)
        (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (b' : LBond (zoneT S Q univ j hj)),
          ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0) := by
  classical
  obtain ⟨a₆w, c₂₀w, ha₆w, hc₂₀w, hWD⟩ := polarisation_ward_data G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, C₂₀, δ, ha₆, hC₂₀, hδ, hDec⟩ := polarisation_decay G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  -- a hermitian `T ∈ 𝔤^c`, `T ≠ 0`
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₀, hT₀, hT₀0, hT₀h⟩ := exists_herm _ hstar hX₀ hX₀0
  have htr : trace (T₀ * T₀ᴴ) ≠ 0 := fun h => hT₀0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have htr' : trace (T₀ * T₀) ≠ 0 := by rwa [hT₀h] at htr
  have hT₀n : 0 < ‖T₀‖ := norm_pos_iff.2 hT₀0
  have htrn : 0 < ‖trace (T₀ * T₀ᴴ)‖ := norm_pos_iff.2 htr
  refine ⟨a₆, C₂₀, δ, ‖T₀‖ ^ 2 / ‖trace (T₀ * T₀ᴴ)‖, ha₆, hC₂₀, hδ, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ T
  -- the data of `lem:ward` for `Φ`, from the terms with the constants capped at `a₆`
  obtain ⟨-, W, hWmn, hWpl, hWgc, hWD2⟩ := hWD S Q hSL hSame hϱ hM hβd hj1 hj c (lt_min hα₀ ha₆w)
    (lt_min hα₁ ha₆w) (min_le_right _ _) (min_le_right _ _) (T.mono (min_le_left α₀ a₆w) (min_le_left α₁ a₆w))
  have hpol : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      polForm S c T.E B₁ B₂ = W.D 2 ![dataL hG _ B₁, dataL hG _ B₂] := fun B₁ B₂ => by
    rw [← dataL_two, hWD2]; rfl
  have hperf : W.Perfect := W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  have hstarW : ∀ X ∈ W.gc, Xᴴ ∈ W.gc := fun X hX => hWgc ▸ hstar X (hWgc ▸ hX)
  obtain ⟨P, hP⟩ := W.D2_coefficients hperf hstarW (hWgc ▸ hirr)
  have hPL : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      polForm S c T.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)) := fun B₁ B₂ => by
    rw [hpol, hP _ _ (fun b => by rw [hWgc]; exact (B₁ b).2) (fun b => by rw [hWgc]; exact (B₂ b).2)]
    rfl
  have hT₀W : T₀ ∈ W.gc := hWgc ▸ hT₀
  -- the value at `(T1_b, T^*1_{b'})`
  have hval : ∀ b b', polForm S c T.E (Pi.single b ⟨T₀, hT₀⟩) (Pi.single b' ⟨T₀ᴴ, hstar _ hT₀⟩) =
      P b b' * trace (T₀ * T₀ᴴ) := fun b b' => by
    rw [hpol, dataL_single, dataL_single, hP _ _ (W.single_mem hT₀W) (W.single_mem (hstarW _ hT₀W)),
      Finset.sum_eq_single b (fun c _ hc => by simp [Ward.WardData.single, hc]) (by simp),
      Finset.sum_eq_single b' (fun c _ hc => by simp [Ward.WardData.single, hc]) (by simp)]
    simp [Ward.WardData.single]
  refine ⟨P, hPL, fun P' hP' => ?_, fun b b' => ?_, W.coefficients_symm hstarW hT₀W hT₀0 hP, fun lam b' => ?_⟩
  · -- uniqueness
    funext b b'
    have h2 : polForm S c T.E (Pi.single b ⟨T₀, hT₀⟩) (Pi.single b' ⟨T₀ᴴ, hstar _ hT₀⟩) =
        P' b b' * trace (T₀ * T₀ᴴ) := by
      rw [hP', Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),
        Finset.sum_eq_single b' (fun c _ hc => by simp [hc]) (by simp)]
      simp
    exact mul_right_cancel₀ htr (h2.symm.trans (hval b b'))
  · -- (i)
    have hdec := hDec S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ hE₀ hκ T (Pi.single b ⟨T₀, hT₀⟩)
      (Pi.single b' ⟨T₀ᴴ, hstar _ hT₀⟩) b b' (fun cb h => by by_contra hc; exact h (by simp [hc]))
      (fun cb h => by by_contra hc; exact h (by simp [hc]))
    rw [hval, Pi.norm_single, Pi.norm_single, norm_mul] at hdec
    have hn1 : ‖(⟨T₀, hT₀⟩ : G.lieCSubmodule hG)‖ = ‖T₀‖ := rfl
    have hn2 : ‖(⟨T₀ᴴ, hstar _ hT₀⟩ : G.lieCSubmodule hG)‖ = ‖T₀‖ := l2_opNorm_conjTranspose T₀
    rw [hn1, hn2] at hdec
    generalize (2 : ℝ) ^ (6 * 2 ^ 10) = Z at hdec ⊢
    calc ‖P b b'‖ = ‖P b b'‖ * ‖trace (T₀ * T₀ᴴ)‖ / ‖trace (T₀ * T₀ᴴ)‖ := by field_simp
      _ ≤ _ / ‖trace (T₀ * T₀ᴴ)‖ := div_le_div_of_nonneg_right hdec htrn.le
      _ = _ := by ring
  · -- (iii)
    have h := W.coefficients_ward hperf hT₀W htr' hP lam b'
    rw [hWpl, hWmn] at h
    exact h

end RetainedSmallField
end CoreLean

end
