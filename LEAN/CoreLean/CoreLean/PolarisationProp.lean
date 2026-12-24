module

public import CoreLean.PolarisationKernel
public import CoreLean.PolTorusComplex

@[expose] public section

/-! # `prop:polarisation`

BALABAN_CORE.tex (`7b1bc7ee4571`), `prop:polarisation`: for `𝔤` simple and a family `𝐄` of regular terms at scale `j`
with the constants `α₀`, `α₁`, `E₀`, `κ`, `κ ⩾ κ₁ = 2⁹(6 log 2 + 1) + 2`, the coefficients `Π(b, b')` of the
polarisation (`def:polarisation`(ii)) satisfy
* (i) `|Π(b, b')| ⩽ C₉E₀e^{−δ₄|b₋ − b'₋|/a_j}`;
* (ii) `Π(rb, rb') = Π(b, b')` for the isometries `r` of the torus which preserve `T^{(j)}`, with
  `Π(b^{−1}, b') = −Π(b, b')`, and `Π(b, b') = Π(b', b)`;
* (iii) `Σ_bΠ(b, b')(dλ)(b) = 0` for the real functions `λ`;
* (iv) the moments `eq:polarisation-moments` up to `C₉E₀e^{−δ₄ℓ_𝕋/(4a_j)}`, with `β(𝐄) = Σ_xΠ_{12}(x)x₁x₂/a_j²`.

The coefficients, their uniqueness, (i), the symmetry and (iii) are `polarisation_coefficients`. The positive bond of
`rb` is `P.lbImg c` for `b = c`, negative if `P` reflects the direction of `c`, so that (ii) reads
`Π(rc, rc') = ε_cε_{c'}Π(c, c')` (`coeff_iso`, `polForm_iso`). The moments (iv) are those of the kernel
`Π_{μν}(x) = Π(⟨0, e_μ⟩, ⟨x, x + e_ν⟩)` on the sites `x` of the level `j`, with the coordinates `n(x)` in
`(−½N, ½N]`, `N = ℓ_𝕋/a_j` (`moments_complex`, from `polK_ward`, `polK_sym`, `polK_decay`). The rate is
`δ₄ = ¼min{δ, M^{−1}}` and the constant of (i) is `A = C_tK²e^{3/2}2⁸(2^{6·2^{10}} + 1)(2/(1 − e^{−δ₄/2}))⁴E₀`,
`K = C₂₀/min{α₀, α₁, a₆}`; the error of (iv) is `51·5040(4/δ₄)⁷e^{5δ₄/2}Ae^{−δ₄N/4}` times `2` for the moments of
the orders `0` and `1` and times `6` for those of the order `2`, a constant multiple of `E₀e^{−δ₄ℓ_𝕋/(4a_j)}`.
* `prop_polarisation`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages Polarisation Matrix

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`prop:polarisation`** (see the module documentation). -/
theorem prop_polarisation (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ C₂₀ δ Ct : ℝ, 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < δ ∧ 0 < Ct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ}, 1 ≤ j → ∀ (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → 0 < E₀ → 2 ^ 9 * (6 * Real.log 2 + 1) + 2 ≤ κ →
      ∀ F : RegularTerms (S := S) Q j α₀ α₁ E₀ κ,
      ∃ P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
        -- `def:polarisation`(ii): the coefficients, unique
        (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) ∧
        (∀ P' : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ,
          (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
            polForm S c F.E B₁ B₂ = ∑ b, ∑ b', P' b b' * trace ((B₁ b : Mat) * (B₂ b' : Mat))) → P' = P) ∧
        -- (i)
        (∀ b b', ‖P b b'‖ ≤ Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
            (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀) *
            Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (dist b.val.2.1 b'.val.2.1 / sp S.L S.k j))) ∧
        -- (ii)
        (∀ b b', P b b' = P b' b) ∧
        (∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j) (b b' : LBond (zoneT S Q univ j hj)),
          P (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b) (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b') =
            lbSign r (zoneT S Q univ j hj) b * lbSign r (zoneT S Q univ j hj) b' * P b b') ∧
        -- (iii)
        (∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → ℂ) (b' : LBond (zoneT S Q univ j hj)),
          ∑ b, P b b' * (lam (bondPlus (zoneT S Q univ j hj) b) - lam (bondMinus (zoneT S Q univ j hj) b)) = 0) ∧
        -- (iv)
        (let e := 51 * 5040 * (4 / (min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4)) ^ 7 *
            Real.exp (5 * (min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) / 2) *
            (Ct * ((C₂₀ / min (min α₀ a₆) (min α₁ a₆)) ^ 2 * Real.exp (3 / 2) *
              (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
              (2 / (1 - Real.exp (-(min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 2 / 4)))) ^ 4 * E₀)) *
            Real.exp (-((min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4) * (nn (hS S) S.mT S.k j : ℕ) / 4))
        (∀ μ ν, ‖∑ x, polK S Q hj P μ ν x‖ ≤ 2 * e) ∧
        (∀ μ ν κ', ‖∑ x, polK S Q hj P μ ν x * (nc x κ' : ℂ)‖ ≤ 2 * e) ∧
        (∀ μ ν κ' l, ‖∑ x, polK S Q hj P μ ν x * ((nc x κ' : ℂ) * (nc x l : ℂ)) -
          (∑ x, polK S Q hj P 1 2 x * ((nc x 1 : ℂ) * (nc x 2 : ℂ))) * (invTensor μ ν κ' l : ℂ)‖ ≤ 6 * e)) := by
  classical
  obtain ⟨a₆, C₂₀, δ, Ct, ha₆, hC₂₀, hδ, hCt, hPC⟩ := polarisation_coefficients G hG hGc hconn R₀ P₀ hP₀ hsimple
  refine ⟨a₆, C₂₀, δ, Ct, ha₆, hC₂₀, hδ, hCt, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hE₀ hκ F
  obtain ⟨P, hexp, huniq, hdec, hsym, hward⟩ := hPC S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ hE₀ hκ F
  have hcoeff : ∀ (r : SignedPerm) {t : Site (SequenceAverages.N0 (zoneT S Q univ j hj))} (ht : (zoneT S Q univ j hj).ef t ∈ (zoneT S Q univ j hj).TL j)
      (b b' : LBond (zoneT S Q univ j hj)), P (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b) (r.lbImg (zoneT S Q univ j hj) (zone_isoData S Q hj r ht) b') =
        lbSign r (zoneT S Q univ j hj) b * lbSign r (zoneT S Q univ j hj) b' * P b b' := fun r t ht b b' =>
    coeff_iso (polForm S c F.E) P hexp huniq r (zone_isoData S Q hj r ht)
      (fun B₁ B₂ => polForm_iso G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hj1 hj c hα₀ hα₁ F r ht B₁ B₂) b b'
  refine ⟨P, hexp, huniq, hdec, hsym, hcoeff, hward, ?_⟩
  have hδ₄ : 0 < min δ ((S.L : ℝ) ^ S.mM)⁻¹ / 4 := by
    have : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by exact_mod_cast pow_pos S.Lpos _
    exact div_pos (lt_min hδ (inv_pos.2 this)) (by norm_num)
  have : NeZero (nn (hS S) S.mT S.k j) := ⟨by unfold nn; positivity⟩
  have hEven : Even (nn (hS S) S.mT S.k j) := by unfold nn; exact even_two_mul _
  exact moments_complex (polK S Q hj P) hEven (fun μ lam => (polK_ward S Q hj P hsym hward μ lam).1)
    (fun μ lam => (polK_ward S Q hj P hsym hward μ lam).2)
    (fun ε hε π μ ν x => polK_sym S Q hj P hcoeff hε π μ ν x) hδ₄
    (fun μ ν y i => polK_decay S Q hj P hδ₄.le hdec μ ν y i)

end RetainedSmallField
end CoreLean

end
