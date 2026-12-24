module

public import CoreLean.NearDerivatives
public import CoreLean.PolarisationSum
public import CoreLean.PolarisationChart
public import CoreLean.PolarisationCoeff
public import CoreLean.RegularTermsMono

@[expose] public section

/-! # `prop:polarisation`: the function `Φ` is holomorphic and gauge invariant

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iii): "So `Φ` is a holomorphic function on a neighbourhood
of the trivial configuration of the bonds of the finite set `T^{(j)}`, invariant under the gauge transformations, and
`Π(B₁, B₂)` is its second derivative in the sense of Lemma `lem:ward`."

`prop:near-derivatives` with `Z = 𝕋` (a union of cubes of every grid, `isCubeUnion_univ`, and every set is at every
distance from its complement, which is empty), at the order `n = j`, gives for every domain `X ∈ 𝐃_j` and point
`z ∈ T^{(j)} ∩ X` the holomorphy of the term `nearTerm c E X z` on the ball of the radius `2c₂₀min{α₀, α₁}` (part (ii))
and its invariance under the complex gauge transformations near `id` (part (iii)). The function `Φ` is the finite sum
of these terms (`polPhi_eq_sum`), so it has both properties, and `ward_of_invariance` gives the data of `lem:ward` for
`Φ` on the graph of the bonds of the layers, with the forms `D_n` its derivatives at `0` (`polarisation_ward_data`).
* `polarisation_ward_data`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The data of `lem:ward` for `Φ`** (see the module documentation). -/
theorem polarisation_ward_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₂₀ : ℝ, 0 < a₆ ∧ 0 < c₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj) {α₀ α₁ E₀ κ : ℝ},
      0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → ∀ T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ,
      (∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
        ∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nearTerm c T.E X (levelPoint S j y)) B) ∧
      ∃ W : Ward.WardData Mat (LBond (zoneT S Q univ j hj)) (Site (SequenceAverages.N0 (zoneT S Q univ j hj))),
        W.mn = bondMinus _ ∧ W.pl = bondPlus _ ∧ W.gc = G.lieCSubmodule hG ∧
        ∀ (n : ℕ) (v : Fin n → LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
          W.D n (fun i => dataL hG _ (v i)) = iteratedFDeriv ℂ n (polPhi S c T.E) 0 v := by
  classical
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, ha₆, hc₁₅, hc₂₀, hC₂₀, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₂₀, ha₆, hc₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c α₀ α₁ E₀ κ hα₀ hα₁ hα₀6 hα₁6 T
  obtain ⟨-, -, hterms⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 (le_refl j) (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c
  -- the facts of the terms
  have hAn : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nearTerm c T.E X (levelPoint S j y)) B := by
    intro y X hX B hB
    obtain ⟨-, -, h, -⟩ := hterms ((mem_polDomains S hj _ X).1 hX).1 (fun _ _ w hw => absurd (mem_univ w) hw)
      hα₀ hα₁ hα₀6 hα₁6 T (levelPoint S j y)
      ⟨RetainedGauge.levelPoint_mem_lattice S hj y, ((mem_polDomains S hj _ X).1 hX).2⟩
    exact (h B hB).1
  have hInv : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ∀ (lam : Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → G.lieCSubmodule hG)
        (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
        ‖lam‖ ≤ c₂₀ * min α₀ α₁ / 32 → ‖B‖ ≤ c₂₀ * min α₀ α₁ / 32 →
        ∀ W : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
          (∀ cb, (W cb : Mat) = TvB _ (liftL hG lam) (dataL hG _ B) cb) →
          nearTerm c T.E X (levelPoint S j y) W = nearTerm c T.E X (levelPoint S j y) B := by
    intro y X hX
    obtain ⟨-, -, -, -, -, h, -⟩ := hterms ((mem_polDomains S hj _ X).1 hX).1
      (fun _ _ w hw => absurd (mem_univ w) hw) hα₀ hα₁ hα₀6 hα₁6 T (levelPoint S j y)
      ⟨RetainedGauge.levelPoint_mem_lattice S hj y, ((mem_polDomains S hj _ X).1 hX).2⟩
    exact h
  refine ⟨hAn, ?_⟩
  have hpos : 0 < c₂₀ * min α₀ α₁ / 32 := by have := lt_min hα₀ hα₁; positivity
  refine ward_of_invariance G hGc hG (zoneT S Q univ j hj) (polPhi S c T.E)
    (ρ₀ := 2 * c₂₀ * min α₀ α₁) (s := c₂₀ * min α₀ α₁ / 32) (by have := lt_min hα₀ hα₁; positivity) hpos ?_ ?_
  · intro B hB
    rw [polPhi_eq_sum]
    exact Finset.analyticAt_fun_sum _ fun y _ => Finset.analyticAt_fun_sum _ fun X hX => hAn y X hX B hB
  · intro lam B hlam hB W hW
    rw [polPhi_eq_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun X hX => ?_
    exact hInv y X hX lam B hlam hB W hW

end RetainedSmallField
end CoreLean

end
