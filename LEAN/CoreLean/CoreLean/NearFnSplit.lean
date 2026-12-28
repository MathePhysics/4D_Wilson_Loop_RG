module

public import CoreLean.PolarisationSum
public import CoreLean.NearFunctionDef
public import CoreLean.NearActionCompare
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # The near function through the data map, and the near part of the torus function

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": the terms with `X ⊂ □^{∼2}` and
the action terms with `z ∈ 𝒵_□` of the torus function agree with those of `Φ_□` through `𝓑`, the other terms are the
first and the third differences.

* `nfPairs_sum`: the sum over the pairs `(X, z)` of `Φ_□` is the sum over the points `y` of `T^{(j)}` and the domains
  `X ∋ y` with `X ⊂ □^{∼2}` (`levelPoint`, `crd`, `polDomains`).
* `Wsum_nfW`: `Φ_□` is the sum of its pair terms and its action terms.
* `fNear`: the near part of the torus function, the same sums with the torus chart.
* `near_compose`: `Φ_□(P𝓑(B)) = F_near(B)` on a ball of a radius depending on `L`, `G` and `min{α₀, α₁}`
  (`term_compare`, `action_compare`).
* `nfPairs_sum`, `Wsum_nfW`, `fNear`, `near_compose`. -/

open Set Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The pairs of `Φ_□` in the form `(y, X)`.** -/
theorem nfPairs_sum (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {M : Type*}
    [AddCommMonoid M] (f : Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT) → M) :
    ∑ p ∈ nfPairs S hj n k, f p = ∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => X ⊆ cube2 S n k), f (X, levelPoint S j y) := by
  classical
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => (⟨crd S j p.2, p.1⟩ : Σ _ : Site (nn (hS S) S.mT S.k j),
      Set (Tor (ellT S.L S.mT)))) (fun q _ => (q.2, levelPoint S j q.1)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_nfPairs] at hp
    rw [Finset.mem_sigma, Finset.mem_filter, mem_polDomains, levelPoint_crd S hj hp.2.1]
    exact ⟨Finset.mem_univ _, ⟨hp.1.1, hp.2.2⟩, hp.1.2⟩
  · intro q hq
    rw [Finset.mem_sigma, Finset.mem_filter, mem_polDomains] at hq
    rw [mem_nfPairs]
    exact ⟨⟨hq.2.1.1, hq.2.2⟩, levelPoint_mem_lattice S hj q.1, hq.2.1.2⟩
  · intro p hp
    rw [mem_nfPairs] at hp
    simp only [levelPoint_crd S hj hp.2.1]
  · intro q _
    simp only [RetainedInteriorStraddling.levelCoordinates S hj]
  · intro p hp
    rw [mem_nfPairs] at hp
    simp only [levelPoint_crd S hj hp.2.1]

open Classical in
/-- **`Φ_□` is the sum of its pair terms and its action terms.** -/
theorem Wsum_nfW {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q (cube0 S n k) j hj) (E : TermFamily (N := N) S) (βj : ℝ)
    (B : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) :
    Wsum (nfW c E βj) B = ∑ p ∈ nfPairs S hj n k, nearTerm c E p.1 p.2 B +
      ∑ z ∈ zBox S n k j, -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c (dataL hG _ B)) := by
  classical
  unfold Wsum
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [← Finset.sum_coe_sort (nfPairs S hj n k)]
    rfl
  · rw [← Finset.sum_coe_sort (zBox S n k j)]
    rfl

open Classical in
/-- **The near part of the torus function**: the terms with `X ⊂ □^{∼2}` and the action terms with `z ∈ 𝒵_□`, for the
torus chart. -/
def fNear {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k} (n : ℕ)
    (k : Fin 4 → Fin (stepQ S n)) (c_u : ZoneChart S Q univ j hj) (E : TermFamily (N := N) S) (βj : ℝ)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  ∑ y : Site (nn (hS S) S.mT S.k j), ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => X ⊆ cube2 S n k),
    nearTerm c_u E X (levelPoint S j y) B +
  ∑ z ∈ zBox S n k j, -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))

open Classical in
/-- **`Φ_□(P𝓑(B)) = F_near(B)`** on a ball of a radius depending on `L`, `G` and `min{α₀, α₁}`. -/
theorem near_compose (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a κ r₀ : ℝ, 0 < a ∧ 0 < κ ∧ 0 < r₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (_ : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (_ : j ≤ n) (hj : j ≤ S.k)
      (c_u : ZoneChart S Q univ j hj) (c : ZoneChart S Q (cube0 S n k) j hj), 2 ≤ ngR S n j →
      ∀ {α₀ α₁ E₀ κ' : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ') (βj : ℝ),
      ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < min r₀ (κ * min α₀ α₁) →
        Wsum (nfW c T.E βj) (projL hG (calB (k := k) c_u B)) = fNear n k c_u T.E βj B := by
  classical
  obtain ⟨a, κ, r₀, ha, hκ, hr₀, hTC⟩ := term_compare G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨r₁, hr₁, hAC⟩ := action_compare G hG hGc hconn R₀ P₀ hP₀
  refine ⟨a, κ, min r₀ r₁, ha, hκ, lt_min hr₀ hr₁, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c_u c hR α₀ α₁ E₀ κ' hα₀ hα₁ hα₀a hα₁a T βj B hB
  have hB₀ : ‖B‖ < min r₀ (κ * min α₀ α₁) :=
    hB.trans_le (min_le_min_right _ (min_le_left _ _))
  have hB₁ : ‖B‖ < r₁ := hB.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hP : ∑ p ∈ nfPairs S hj n k, nearTerm c T.E p.1 p.2 (projL hG (calB (k := k) c_u B)) =
      ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => X ⊆ cube2 S n k),
          nearTerm c_u T.E X (levelPoint S j y) B := by
    rw [nfPairs_sum S hj k (fun p => nearTerm c T.E p.1 p.2 (projL hG (calB (k := k) c_u B)))]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun X hX => ?_
    rw [Finset.mem_filter, mem_polDomains] at hX
    exact hTC S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u c hα₀ hα₁ hα₀a hα₁a T hX.1.1 hX.2 (levelPoint S j y)
      ⟨levelPoint_mem_lattice S hj y, hX.1.2⟩ B hB₀
  have hA : ∑ z ∈ zBox S n k j, -(βj : ℂ) * actionW (hBase S.L j z)
      (zoneE c (dataL hG _ (projL hG (calB (k := k) c_u B)))) =
      ∑ z ∈ zBox S n k j, -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B)) :=
    Finset.sum_congr rfl fun z hz => by rw [hAC S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u c hR z hz B hB₁]
  rw [Wsum_nfW, hP, hA]
  rfl

end RetainedSmallField
end CoreLean

end
