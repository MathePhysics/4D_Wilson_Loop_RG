module

public import CoreLean.ActionWard
public import CoreLean.PolarisationCoefficients

@[expose] public section

/-! # The coefficients of the polarisation of the action

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:action-coefficient`(ii): "`Π^a(B₁, B₂) = Σ_{b,b'}Π^a(b, b')tr B₁(b)B₂(b')`, the sum
over the positive bonds of `T^{(j)}`, with … numbers `Π^a(b, b') = Π^a(b', b)`", and from the proof of (i): "Lemma
`lem:ward`(ii), the centre of `𝔤` being trivial, gives `Π^a(dλ, B₁) = 0`".

The data of `lem:ward` for `Φ` (`action_ward_data`) give, as for the polarisation of a family of regular terms
(`polarisation_coefficients`), the unique coefficients `Π^a(b, b')`, their symmetry, and the Ward identity
`Σ_bΠ^a(b, b')(dλ)(b) = 0` (`action_coefficients`). That the numbers are real is read off from the symbol later.
* `action_coefficients`. -/

open Set Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The coefficients `Π^a(b, b')`** (see the module documentation). -/
theorem action_coefficients (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
          (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
            actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = P) ∧
        (∀ b b', P b b' = P b' b) ∧
        (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (b' : LBond (zoneT S Q univ j hj)),
          ∑ b, P b b' * (lam (bondPlus _ b) - lam (bondMinus _ b)) = 0) := by
  classical
  obtain ⟨hirr, X₀, hX₀, Y₀, hY₀, hXY⟩ := hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₀, hT₀, hT₀0, hT₀h⟩ := exists_herm _ hstar hX₀ hX₀0
  have htr : trace (T₀ * T₀ᴴ) ≠ 0 := fun h => hT₀0 (trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have htr' : trace (T₀ * T₀) ≠ 0 := by rwa [hT₀h] at htr
  intro S Q hSL hSame hϱ hM j hj1 hj c
  obtain ⟨W, hWmn, hWpl, hWgc, hWD2⟩ := action_ward_data G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1 hj c
  have hpol : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = W.D 2 ![dataL hG _ B₁, dataL hG _ B₂] := fun B₁ B₂ => by
    rw [← dataL_two, hWD2]; rfl
  have hperf : W.Perfect := W.perfect_of_simple (hWgc ▸ hirr) ⟨X₀, hWgc ▸ hX₀, Y₀, hWgc ▸ hY₀, hXY⟩
  have hstarW : ∀ X ∈ W.gc, Xᴴ ∈ W.gc := fun X hX => hWgc ▸ hstar X (hWgc ▸ hX)
  obtain ⟨P, hP⟩ := W.D2_coefficients hperf hstarW (hWgc ▸ hirr)
  have hPL : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat)) := fun B₁ B₂ => by
    rw [hpol, hP _ _ (fun b => by rw [hWgc]; exact (B₁ b).2) (fun b => by rw [hWgc]; exact (B₂ b).2)]
    rfl
  have hT₀W : T₀ ∈ W.gc := hWgc ▸ hT₀
  have hval : ∀ b b', actForm S Q hj c (Pi.single b ⟨T₀, hT₀⟩) (Pi.single b' ⟨T₀ᴴ, hstar _ hT₀⟩) =
      P b b' * trace (T₀ * T₀ᴴ) := fun b b' => by
    rw [hpol, dataL_single, dataL_single, hP _ _ (W.single_mem hT₀W) (W.single_mem (hstarW _ hT₀W)),
      Finset.sum_eq_single b (fun c _ hc => by simp [Ward.WardData.single, hc]) (by simp),
      Finset.sum_eq_single b' (fun c _ hc => by simp [Ward.WardData.single, hc]) (by simp)]
    simp [Ward.WardData.single]
  refine ⟨P, hPL, fun P' hP' => ?_, W.coefficients_symm hstarW hT₀W hT₀0 hP, fun lam b' => ?_⟩
  · funext b b'
    have h2 : actForm S Q hj c (Pi.single b ⟨T₀, hT₀⟩) (Pi.single b' ⟨T₀ᴴ, hstar _ hT₀⟩) =
        P' b b' * trace (T₀ * T₀ᴴ) := by
      rw [hP', Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp),
        Finset.sum_eq_single b' (fun c _ hc => by simp [hc]) (by simp)]
      simp
    exact mul_right_cancel₀ htr (h2.symm.trans (hval b b'))
  · have h := W.coefficients_ward hperf hT₀W htr' hP lam b'
    rw [hWpl, hWmn] at h
    exact h

end RetainedSmallField
end CoreLean

end
