module

public import CoreLean.NearDerivField

@[expose] public section

/-! # The pair of `e^{ia₀𝐀}` on every set

Proof of `prop:near-derivatives`, "The function of the field": by Proposition `prop:space-stability`(ii) the moved pair
over the trivial pair lies in `𝔘^c_j(X; α₀, α₁)` when the first three quantities of `eq:shift-domain` of `𝐀` are at
most `α₂ = c₁₅ min{α₀, α₁}`, and the pair `(e^{ia₀𝐀}, J(e^{ia₀𝐀}))|_X` has the first entry of the moved pair and its
second entry at the interior bonds (`moved_second_current`), so it lies in the space too (`pairSpace₂_of_interior`).
This is the first assertion of `field_term_facts`, which does not use a base point and holds for every set `X`, the
empty domain of `𝐃_j` among them (`field_pair_mem`). -/

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pair of `e^{ia₀𝐀}` lies in `𝔘^c_j(X; α₀, α₁)`** for every set `X`, if the first three quantities of
`eq:shift-domain` of `𝐀` on `X` are at most `c₁₅ min{α₀, α₁}`. -/
theorem field_pair_mem (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (X : Set (Tor (ellT S.L S.mT))) (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG),
      FieldBounds S X j (fun _ _ => 1) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A) →
      fieldPair hG X (liftForm hG A) ∈ pairSpace₂ Q j X α₀ α₁ := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hSS⟩ := space_stability_ii G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S Q hSL hSame hϱ hM j hj α₀ α₁ hα₀ hα₁ hα₀a hα₁a X A hF
  have hone := one_value (N := N) S X
  have hrep := trivial_pairSpaceRep G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM j X (α₀ / 2) (α₁ / 2)
    (by positivity) (by positivity)
  have hρ : 0 ≤ c₁₅ * min α₀ α₁ := mul_nonneg hc₁₅.le (le_min hα₀ hα₁)
  have hF' : FieldBounds S X j (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X)
      (fun _ _ => 1))) Q.βd (c₁₅ * min α₀ α₁) (liftForm hG A) := by rw [hone]; exact hF
  have hmv := (hSS S Q hSL hSame hϱ hM hj hα₀ hα₁ hα₀a hα₁a hrep (liftForm hG A) (fun μ x => (A μ x).2) 0
    (fun _ => (G.lieCSubmodule hG).zero_mem) le_rfl hF'.sup hF'.grad hF'.holder
    (by rw [sup0On_zero, mul_zero]; exact hρ) (by rw [holder0On_zero, mul_zero]; exact hρ)).2
  have h1 : (fieldPair hG X (liftForm hG A)).1 = (movedPair S hG (restrictPair S X (fun _ _ => 1)
      (current (aC S) hG (fun _ _ => (1 : Matˣ)))) (liftForm hG A) 0).1 := by
    show restrictSupport S (fineSet S X) (expMul (aC S) (liftForm hG A) (fun _ _ => 1)) =
      restrictSupport S (fineSet S X) (MovedPlaquette.move (pairConfig S (restrictPair S X (fun _ _ => 1)
        (current (aC S) hG (fun _ _ => (1 : Matˣ))))) (liftForm hG A) (a0 S))
    have hpc : pairConfig S (restrictPair S X (fun _ _ => (1 : Matˣ))
        (current (aC S) hG (fun _ _ => (1 : Matˣ)))) = fun _ _ => 1 := hone
    rw [hpc, move_one_eq_expMul]
  have h2 : ∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
      (fieldPair hG X (liftForm hG A)).2 b = (movedPair S hG (restrictPair S X (fun _ _ => 1)
        (current (aC S) hG (fun _ _ => (1 : Matˣ)))) (liftForm hG A) 0).2 b := fun b hb =>
    (moved_second_current (S := S) hG (X := X) (fun _ _ => 1) (liftForm hG A) b.val.1 b.val.2 hb).symm
  exact pairSpace₂_of_interior S hmv h1 h2 (fieldPair_manifold hG X A · |>.2)

end RetainedSmallField
end CoreLean

end
