module

public import CoreLean.ParamFieldT
public import CoreLean.ParamFieldU

@[expose] public section

/-!
# `prop:parameter-field`(vi) at one pair

`tripleSolCan_gauge_of_rows`: the covariance of the reconstructed solution at a pair and its transform, with the
covariance of the remainder of the constraint obtained from the holomorphy of the rows at both configurations
(`tripleSetRemainder_gauge_small`) on the ball `u[A], ‖ν‖ ≤ ρ`, where `L(1 + B_H)ρ < r/16` and `B_H` bounds `H`.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- `u[·]` is subadditive on differences. -/
theorem landauValueNorm_sub_le (A B : Forms) : u[A - B] ≤ u[A] + u[B] := by
  refine landauValueNorm_le (fun _ => 1) (-1) _ fun i x => ?_
  have hc : 0 ≤ landauSiteWeight (fun _ => (1 : ℝ)) x * vectorBlockSpacing S x ^ (-(-1 : ℝ)) :=
    mul_nonneg zero_le_one (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  calc landauSiteWeight (fun _ => (1 : ℝ)) x * vectorBlockSpacing S x ^ (-(-1 : ℝ)) * ‖(A - B) i x‖
      ≤ landauSiteWeight (fun _ => (1 : ℝ)) x * vectorBlockSpacing S x ^ (-(-1 : ℝ)) * (‖A i x‖ + ‖B i x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hc
    _ = landauSiteWeight (fun _ => (1 : ℝ)) x * vectorBlockSpacing S x ^ (-(-1 : ℝ)) * ‖A i x‖ +
        landauSiteWeight (fun _ => (1 : ℝ)) x * vectorBlockSpacing S x ^ (-(-1 : ℝ)) * ‖B i x‖ := by ring
    _ ≤ u[A] + u[B] := add_le_add (landauValue_sample_le _ _ A i x) (landauValue_sample_le _ _ B i x)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ ρ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **`prop:parameter-field`(vi) at one pair**: the reconstructed solution at the transformed pair is the conjugate. -/
theorem tripleSolCan_gauge_of_rows (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hX : ∀ A : retainedTripleFineSpace hG Z, u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀, A)) ≤ u[A.val])
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 16)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hV : V' q₀ = (V q₀).gauge u)
    (hJ : retainedTripleSource ((V q₀).gauge u) (s' q₀) = AdF1 u (retainedTripleSource (V q₀) (s q₀)))
    (hQ : ∀ c : retainedTripleSetRows (S := S) Z,
      SFCov.QGood1 (hS S) S.mT S.k (V q₀) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1) ∧
      SFCov.QGood1 (hS S) S.mT S.k ((V q₀).gauge u) c.val.1.1 c.val.1.2.2 (crd S c.val.1.1 c.val.1.2.1))
    {r BH : ℝ}
    (hrow : ∀ (W : Config N (SequenceAverages.N0 S)), (W = V q₀ ∨ W = (V q₀).gauge u) →
      ∀ (b : retainedTripleSetRows (S := S) Z) (A : Forms),
        (∀ e ∈ layerAverageSupport S b.val, b.val.ac * ‖A e.2 e.1‖ ≤ r) →
        AnalyticAt ℂ (fun A => retainedTripleSetRemainder Z W A b) A)
    (hHb : ∀ ν : retainedTripleSetRows Z → Mat, (∀ c, ν c ∈ G.lieC) →
      u[((op q₀).H ν).val] ≤ BH * retainedTripleSetLayerNorm Z (fun _ => 1) ν)
    (hρr : (S.L : ℝ) * ((1 + BH) * ρ) < r / 16) (hBH : 0 ≤ BH)
    (hH : ∀ ν, ((op' q₀).H (rowAd Z u ν)).val = AdF1 u ((op q₀).H ν).val)
    (hH₀ : ∀ ν, ((op' q₀).H₀ (rowAd Z u ν)).val = AdF1 u ((op q₀).H₀ ν).val)
    (hg : ∀ g g' : retainedTripleFineSpace hG Z, g'.val = AdF1 u g.val →
      ((op' q₀).green g').val = AdF1 u ((op q₀).green g).val)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B)
    (𝔟 : retainedTripleSetRows Z → Mat) (f f' : retainedTripleFineSpace hG Z) (hf' : f'.val = AdF1 u f.val)
    (hB : landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ≤ a₅ / 16)
    (hf : landauFieldNorm (V q₀) (fun _ => 1) f.val ≤ a₅ / 64)
    (hF16 : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1)
      ((op q₀).H₀ 𝔟).val + landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ^ 2) ≤ a₅ / 16)
    (hFρ : 2 * landauFieldNorm (V q₀) (fun _ => 1) f.val + C₇ * (γ * landauFieldNorm (V q₀) (fun _ => 1)
      ((op q₀).H₀ 𝔟).val + landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val ^ 2) +
      landauFieldNorm (V q₀) (fun _ => 1) ((op q₀).H₀ 𝔟).val < ρ) :
    (tripleSolCan hG Z (V' q₀) (s' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ (rowAd Z u 𝔟) f').val =
      AdF1 u (tripleSolCan hG Z (V q₀) (s q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) a₅ 𝔟 f).val := by
  have hRem : ∀ (A : retainedTripleFineSpace hG Z) (ν : retainedTripleSetRows Z → Mat),
      u[A.val] ≤ ρ → retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ → (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetRemainder Z (V' q₀) (AdF1 u (A - (op q₀).H ν).val) =
        rowAd Z u (retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val) := by
    intro A ν hA hν hL
    rw [hV]
    refine tripleSetRemainder_gauge_small Z (V q₀) h16 hn hRM hQ hrow _ ?_
    have h1 := landauValueNorm_sub_le A.val ((op q₀).H ν).val
    have h2 := hHb ν hL
    have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    have h3 : u[(A - (op q₀).H ν).val] ≤ (1 + BH) * ρ := by
      rw [Submodule.coe_sub]
      have h4 : BH * retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ BH * ρ := mul_le_mul_of_nonneg_left hν hBH
      linarith only [h1, h2, h4, hA]
    exact (mul_le_mul_of_nonneg_left h3 hL0).trans_lt hρr
  exact tripleSolCan_gauge hFP hX hFP' hu h16 hρ hn hV hJ hQ hH hH₀ hg hRem ha₅ h4 𝔟 f f' hf' hB hf hF16 hFρ

end WalkFamilies
end CoreLean
