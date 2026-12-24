/-
The kernel bound of the composite averages `Q_at` at the walk configuration (the hypothesis `hQ` of
`comm_constraint_bound`, the constraint term of `lem:vector-commutator`(i) in BALABAN_CORE.tex), on the fine model:
* `Qat_local`: for a wide Dirichlet domain, `Q_at` at a bond of the layers reads the configuration on the bonds of the
  domain only (`Qcomp_local` on the cone `coneB_QB`);
* `lbOf`, `Qat_gauge`: at a configuration with the averaging conditions `QGood1` (those of `e^{iX}` for a regular `X`,
  `QGood1_torus`), `Q_at(V^u)(Ad_uB) = Ad_{u(y₀)}Q_at(V)B` (`Qcomp_gauge_at1`);
* `Qat_norm_gauge`: hence for unitary `u` the kernel bound of `Q_at` at `V` holds at `V^u` with the same constant.

* `Qat_local`, `lbOf`, `Qat_gauge`, `Qat_norm_gauge`;
* `Qat_walk_bound`: at a configuration which on the bonds of a wide domain is a unitary gauge transform of `e^{iX}`,
  `X` regular and small, `‖Q_at B‖ ≤ 3a_j^{-4}Σ_{Bq}‖B‖` (`Qat_one_le`, `Qat_diff_le`, `QGood1_torus`).
-/
module

public import CoreLean.SFConstraintBound
public import CoreLean.SFLocalityOps
public import CoreLean.SFCovDischarge
public import CoreLean.WalkVecLocal

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators PartitionUnity RegularAverages AxialStraightLattice BoxGeometry SFLocality RelativeAverage
  SFCov

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **`Q_at` is local**: for a wide Dirichlet domain it depends on the configuration only on the bonds of the domain. -/
theorem Qat_local [NeZero N] (hRM : 2 * (S.L : ℝ) ≤ RMS)
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    {ΩD : Set (Site NF)} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD) {U U' : Config N NF}
    (hUU : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = U' μ x) (B : Fin 4 → Site NF → Mat)
    {q : ℕ × Site NF × Fin 4} (hq : q ∈ QB S) : Qat S U B q = Qat S U' B q := by
  obtain ⟨j, y, μ⟩ := q
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  rw [Qat_eq S U B hlat, Qat_eq S U' B hlat, ← crd_ef S hjk hlat]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  exact Qcomp_local hn U U' B _ _ _
    (ConeB_mono (fun κ z hz => hUU κ z hz.1 hz.2) _ _ _ (coneB_QB S hRM hn hD hW hq hj))

/-- The bond of the layers of a bond of `QB`. -/
def lbOf {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S) : SequenceIndex.LBond S :=
  ⟨(j, S.ef y, μ), by
    have hq' := hq
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
    obtain ⟨hjk1, -, ht, hor, hn1, hn2⟩ := hq'
    refine ⟨by omega, ht, ?_, hn1, ?_⟩
    · rwa [← bend_eq_step]
    · rwa [← bend_eq_step]⟩

/-- **The covariance of `Q_at`** at a configuration with the averaging conditions. -/
theorem Qat_gauge [NeZero N]
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (V : Config N NF) (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k V c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (A : Fin 4 → Site NF → Mat) {j : ℕ} {y : Site NF} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S) :
    ∃ y₀ : Site NF, Qat S (V.gauge u) (AdF1 u A) (j, y, μ) = Ad (u y₀) (Qat S V A (j, y, μ)) := by
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk1, hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  refine ⟨SFCov.ups (SequenceAverages.hS S) S.mT S.k j (SequenceAverages.crd S j (S.ef y)), ?_⟩
  rw [Qat_eq S _ _ hlat, Qat_eq S _ _ hlat, ← crd_ef S hjk hlat]
  have hg' : QGood1 (SequenceAverages.hS S) S.mT S.k V j μ (SequenceAverages.crd S j (S.ef y)) := hg (lbOf S hq)
  exact Qcomp_gauge_at1 (SequenceAverages.hS S) S.mT S.k hn V u hu A j hjk μ
    (SequenceAverages.crd S j (S.ef y)) hg'

/-- **The kernel bound of `Q_at` at a unitary gauge transform** of a configuration with the averaging conditions. -/
theorem Qat_norm_gauge [NeZero N]
    (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (V : Config N NF) (hg : ∀ c : SequenceIndex.LBond S, QGood1 (SequenceAverages.hS S) S.mT S.k V c.1.1 c.1.2.2
      (SequenceAverages.crd S c.1.1 c.1.2.1))
    (u : Site NF → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈
      Matrix.unitaryGroup (Fin N) ℂ) {K : ℝ}
    (hK : ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S V B q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖) :
    ∀ (B : Fin 4 → Site NF → Mat) (q : ℕ × Site NF × Fin 4), q ∈ QB S →
      ‖Qat S (V.gauge u) B q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ := by
  intro B q hq
  obtain ⟨j, y, μ⟩ := q
  have hu2 : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖ := fun x X => by
    rw [SupportCont.opNorm_Ad_unitary (hu x)]; linarith [norm_nonneg X]
  obtain ⟨y₀, e⟩ := Qat_gauge S hn V hg u hu2 (AdF1 (fun x => (u x)⁻¹) B) hq
  have e1 : Qat S (V.gauge u) B (j, y, μ) = Qat S (V.gauge u) (AdF1 u (AdF1 (fun x => (u x)⁻¹) B)) (j, y, μ) := by
    rw [WalkLocal.AdF1_inv_cancel]
  calc ‖Qat S (V.gauge u) B (j, y, μ)‖ = ‖Qat S V (AdF1 (fun x => (u x)⁻¹) B) (j, y, μ)‖ := by
        rw [e1, e, SupportCont.opNorm_Ad_unitary (hu y₀)]
    _ ≤ K * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖AdF1 (fun x => (u x)⁻¹) B b.2 b.1‖ := hK _ _ hq
    _ = K * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ := by
        have hb : ∀ b : Site NF × Fin 4, ‖AdF1 (fun x => (u x)⁻¹) B b.2 b.1‖ = ‖B b.2 b.1‖ := fun b => by
          have hw := SupportCont.opNorm_Ad_unitary (SupportCont.unitary_inv (hu b.1)) (B b.2 b.1)
          exact hw
        simp only [hb]

/-- **The kernel bound of `Q_at` at the walk configuration**: `K = 3`. -/
theorem Qat_walk_bound (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c Ko C : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        {X : Fin 4 → Site (SequenceAverages.N0 S) → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
        (hαc : α₁ * S.L ≤ c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hε : Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1 ≤ 1)
        (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
        {ΩD : Set (Site (SequenceAverages.N0 S))} (hD : ∀ x, S.ef x ∈ S.Ω 1 → x ∈ ΩD) (hW : WideDom S ΩD)
        (U : Config N (SequenceAverages.N0 S))
        (hUU : ∀ μ x, x ∈ ΩD → x + unit _ μ ∈ ΩD → U μ x = (cfgX X).gauge u μ x),
        ∀ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
          q ∈ QB S → ‖Qat S U B q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ := by
  obtain ⟨c₁, Ko, C, hc₁, hKo, hC, hdiff⟩ := Qat_diff_le h₀ hh₀ G hGc hN
  obtain ⟨c₂, hc₂, hgood⟩ := QGood1_torus h₀ hh₀ G hGc hN
  refine ⟨min c₁ c₂, Ko, C, lt_min hc₁ hc₂, hKo, hC, ?_⟩
  intro S hS hRM hn X α₁ hX hα0 hαc hKαc hε u hu ΩD hD hW U hUU B q hq
  -- the bound at `e^{iX}`
  have hV : ∀ (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (q : ℕ × Site (SequenceAverages.N0 S) × Fin 4),
      q ∈ QB S → ‖Qat S (cfgX X) B q‖ ≤ 3 * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖B b.2 b.1‖ := by
    intro B q hq
    obtain ⟨j, y, μ⟩ := q
    have h1 := Qat_one_le S B hq hn
    have h2 := hdiff S hS hRM hn hq hX hα0 (hαc.trans (min_le_left _ _)) (hKαc.trans (min_le_left _ _)) B
    have hsum0 : 0 ≤ (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ := by positivity
    calc ‖Qat S (cfgX X) B (j, y, μ)‖
        ≤ ‖Qat S RelativeAverage.oneC B (j, y, μ)‖ +
          ‖Qat S (cfgX X) B (j, y, μ) - Qat S RelativeAverage.oneC B (j, y, μ)‖ := norm_le_insert' _ _
      _ ≤ 2 * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ +
          (Real.exp (4 * (S.L : ℝ) ^ 3 * C * (Ko * (α₁ * S.L))) - 1) * (((S.L : ℝ) ^ j) ^ 4)⁻¹ *
            ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ := add_le_add h1 h2
      _ ≤ 2 * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ +
          1 * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ := by
          have := mul_le_mul_of_nonneg_right hε hsum0
          nlinarith
      _ = 3 * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ Bq S j y μ, ‖B b.2 b.1‖ := by ring
  have hg := hgood S hS hRM hn hX hα0 (hαc.trans (min_le_right _ _))
  rw [Qat_local S hRM hn hD hW hUU B hq]
  exact Qat_norm_gauge S hn (cfgX X) hg u hu hV B q hq

end SFBounds
end CoreLean

end
