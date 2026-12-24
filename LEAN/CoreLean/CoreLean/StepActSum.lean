/-
`lem:activity-sum` of BALABAN_CORE.tex at the step.

* `FluctData.pairs`: the pairs `(𝐃, P)` of `def:fluctuation-activities`(v) for the union `Z` of cubes of `π_{n+1}`:
  `Z_0(𝐃, P) ≠ ∅`, `Z'_0 ⊆ Z`, and every connected component of `Z` contains a component of `Z'_0`.
* `FluctData.actSum`: the sum over the pairs of `(-1)^{#P}` times the term `f_σ` of `eq:parameter-expansion`, `σ` the cubes
  of `Z ∖ Z'_0`, of given functions `f_{𝐃,P}` of the parameters; `ActStep.actH` is **`𝖧_{𝔊'}(Z)`**.
* `actSum_le` is (ii)–(iv) of the lemma for functions with the bound of `eq:activity-term-general` and the factor
  `e^{θ#(Z_0)}`: the rate is `5κ/4` with the number `ε_H` itself, because `size_le` has smaller constants than
  `eq:activity-sum-geometry`; so (iv), with the larger number `ε^♯_H`, and (i)–(iii), with the rate `11κ/10`, follow.
* `actH_le`, `actH_analytic`: (i) for the activities of the step.
-/
module

public import CoreLean.ParamTermHolo
public import CoreLean.StepActGeo

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

section Sum

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} (hj : n + 1 ≤ S.k) {Λ : Finset (scaleGrid S (n + 1)).Idx}
  {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV t : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)

/-- `Z'_0 ⊆ Z`, and every connected component of `Z` contains a component of `Z'_0`. -/
def Covers (Z₀ : Finset (scaleGrid S n).Idx) (Z : Finset (scaleGrid S (n + 1)).Idx) : Prop :=
  coarseSet S hj Z₀ ⊆ Z ∧ ∀ C ∈ Z, ∃ C' ∈ coarseSet S hj Z₀,
    Relation.ReflTransGen (fun u v => (wallGraph (ZMod (scaleGrid S (n + 1)).n)).Adj u v ∧ u ∈ Z ∧ v ∈ Z) C C'

/-- The pairs `(𝐃, P)` of the activity of `Z`, with the marked factors of `𝔊'`. -/
def FluctData.pairs (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx) :
    Finset (Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)) :=
  Finset.univ.filter fun p => (∀ Y ∈ p.1, Meets Λ Y) ∧ (∀ b ∈ p.2, b ∈ Sb ∧ b ∉ S₀ S n Sb (d.Y0 𝔊' p.1)) ∧
    (d.Z0 𝔊' p.1 p.2).Nonempty ∧ Covers hj (d.Z0 𝔊' p.1 p.2) Z

/-- **The sum of `def:fluctuation-activities`(v)** for the functions `f_{𝐃,P}` of the parameters. -/
def FluctData.actSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (𝔊' : Finset Gm)
    (Z : Finset (scaleGrid S (n + 1)).Idx)
    (f : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → ((scaleGrid S (n + 1)).Idx → ℂ) → E) : E :=
  ∑ p ∈ d.pairs hj 𝔊' Z, (-1 : ℂ) ^ p.2.card •
    ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 𝔊' p.1 p.2)) (f p.1 p.2) 0

/-- **`ε_H(w)`** (`eq:activity-sum-constant`), `M = L^mM`. -/
def epsH (cA E₀ εV κ L M w : ℝ) : ℝ :=
  4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) *
    (M ^ (8 : ℕ) * εV / cA) + 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * w

/-- The bound of `f_{𝐃,P}`: `K w^{#P}∏_Y(1 + 2^{12}M⁴(1 + d_n(Y)))·∏_Y4e^{α₄}/R_Y·e^{(1 + θ)#(Z_0)}`. -/
def pairBd (S : SeqDom) {n : ℕ} (cA E₀ εV κ K w θ : ℝ) (D : Finset (Finset (scaleGrid S n).Idx)) (P : Finset (Bd S n))
    (Z₀ : Finset (scaleGrid S n).Idx) : ℝ :=
  (K * w ^ P.card * ∏ Y ∈ D, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y))) *
    (∏ Y ∈ D, (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM)) / RY cA εV κ ((S.L : ℝ) ^ S.mM) (dn Y))) *
    Real.exp ((1 + θ) * Z₀.card)

lemma dn_nonneg (Y : Finset (scaleGrid S n).Idx) : 0 ≤ dn Y := d_nonneg (g := scaleGrid S n) Y ∅

/-- `κ ≥ 10κ₂` in numbers. -/
lemma kap_ge {κ : ℝ} (hκ : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) : 10240 ≤ κ := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith only [this, hκ]

/-- **One term**, with `τ = 5κ/4 + 2` and the rate `ρ = 7κ/40 - 2⁹(1 + θ) - 2` of the domains. -/
theorem pair_term_le {cA K w θ : ℝ} (hcA : 0 < cA) (hεV : 0 < εV) (hM : 0 < (S.L : ℝ) ^ S.mM)
    (hκ : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hw : 0 ≤ w)
    {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} {Z₀ : Finset (scaleGrid S n).Idx}
    (hZ₀ : (Z₀.card : ℝ) ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) + 2 ^ 9 * P.card) {dZ nσ : ℝ} (hnσ : 0 ≤ nσ)
    (hd : dZ ≤ 1 / 2 * ∑ Y ∈ D, dn Y + 13 * D.card + 26 * P.card + 3 * nσ) :
    pairBd S cA E₀ εV κ K w θ D P Z₀ * Real.exp (-(4 * κ) * nσ) ≤ K * Real.exp (-((5 / 4 * κ + 2) * dZ)) *
      ((Real.exp (377 * κ + 32 + 32 * θ) * w) ^ P.card * ∏ Y ∈ D,
        ((1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) * (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM))) *
          (((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * εV / cA) * Real.exp (19 * κ + 2 ^ 9 + 2 ^ 9 * θ) *
          Real.exp (-(7 / 40 * κ - 2 ^ 9 * (1 + θ) - 2) * dn Y))) := by
  have hκ1 := kap_ge hκ
  obtain ⟨M, hMd⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 4 * Real.exp (alp4 cA E₀ M) := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  unfold pairBd
  rw [← hMd] at hM ⊢
  rw [← hα]
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = M ^ (8 : ℕ) * εV / cA := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; positivity
  -- the exponent
  obtain ⟨g, hg⟩ : ∃ g : Finset (scaleGrid S n).Idx → ℝ,
    g = fun Y => (5 / 8 * κ + 1) * dn Y + 19 * κ + 2 ^ 9 * (1 + θ) * (1 + dn Y) := ⟨_, rfl⟩
  have hexp : (1 + θ) * Z₀.card + -(4 * κ) * nσ ≤ -((5 / 4 * κ + 2) * dZ) + (∑ Y ∈ D, g Y +
      P.card * (377 * κ + 32 + 32 * θ)) := by
    have hs0 : 0 ≤ ∑ Y ∈ D, dn Y := Finset.sum_nonneg fun Y _ => dn_nonneg Y
    have e1 : ∑ Y ∈ D, g Y = (5 / 8 * κ + 1) * ∑ Y ∈ D, dn Y + D.card * (19 * κ) +
        (1 + θ) * ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := by
      have a1 : ∑ Y ∈ D, 2 ^ 9 * (1 + θ) * (1 + dn Y) = (1 + θ) * ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun Y _ => by ring
      rw [hg, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, a1]
    have e2 := mul_le_mul_of_nonneg_left hZ₀ (by linarith only [hθ0] : 0 ≤ 1 + θ)
    have e3 := mul_le_mul_of_nonneg_left hd (by linarith only [hκ1] : 0 ≤ 5 / 4 * κ + 2)
    have e4 : (D.card : ℝ) * ((5 / 4 * κ + 2) * 13) ≤ D.card * (19 * κ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκ1]) (Nat.cast_nonneg _)
    have e5 : (P.card : ℝ) * ((5 / 4 * κ + 2) * 26 + (1 + θ) * 2 ^ 9) ≤ P.card * (377 * κ + 32 + 32 * θ) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκ1, hθ0, hθ1]) (Nat.cast_nonneg _)
    have e6 : nσ * ((5 / 4 * κ + 2) * 3) ≤ nσ * (4 * κ) := mul_le_mul_of_nonneg_left (by linarith only [hκ1]) hnσ
    rw [e1]
    generalize ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) = s₁ at e2 ⊢
    generalize ∑ Y ∈ D, dn Y = s₂ at e3 ⊢
    generalize (D.card : ℝ) = x₁ at e3 e4 ⊢
    generalize (P.card : ℝ) = x₂ at e2 e3 e5 ⊢
    generalize (Z₀.card : ℝ) = x₃ at e2 ⊢
    linarith only [e2, e3, e4, e5, e6]
  have hP : Real.exp (P.card * (377 * κ + 32 + 32 * θ)) = Real.exp (377 * κ + 32 + 32 * θ) ^ P.card := Real.exp_nat_mul _ _
  -- the factor of one domain
  have hY : ∀ Y ∈ D, (1 + 2 ^ 12 * M ^ (4 : ℕ) * (1 + dn Y)) * (α / RY cA εV κ M (dn Y)) * Real.exp (g Y) ≤
      (1 + 2 ^ 12 * M ^ (4 : ℕ)) * α * (M ^ (8 : ℕ) * εV / cA) * Real.exp (19 * κ + 2 ^ 9 + 2 ^ 9 * θ) *
        Real.exp (-(7 / 40 * κ - 2 ^ 9 * (1 + θ) - 2) * dn Y) := fun Y _ => by
    have h1 := ActivitySumArith.factor_exp (by positivity : 0 ≤ 2 ^ 12 * M ^ (4 : ℕ)) (dn_nonneg Y)
    have h2 : α / RY cA εV κ M (dn Y) = α * ε₁ * Real.exp (-(4 / 5 * κ * dn Y)) := by
      rw [hε₁, Real.exp_neg]
      unfold RY
      field_simp
    rw [h2, ← hε₁]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by positivity)) (Real.exp_pos _).le).trans
      (le_of_eq ?_)
    have h3 : Real.exp (19 * κ + 2 ^ 9 + 2 ^ 9 * θ) * Real.exp (-(7 / 40 * κ - 2 ^ 9 * (1 + θ) - 2) * dn Y) =
        Real.exp (dn Y) * Real.exp (-(4 / 5 * κ * dn Y)) * Real.exp (g Y) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hg]
      congr 1
      ring
    rw [mul_assoc ((1 + 2 ^ 12 * M ^ (4 : ℕ)) * α * ε₁), h3]
    ring
  have hRY : ∀ Y : Finset (scaleGrid S n).Idx, 0 ≤ α / RY cA εV κ M (dn Y) := fun Y => by unfold RY; positivity
  have hf0 : ∀ Y ∈ D, 0 ≤ (1 + 2 ^ 12 * M ^ (4 : ℕ) * (1 + dn Y)) * (α / RY cA εV κ M (dn Y)) * Real.exp (g Y) := fun Y _ => by
    have := dn_nonneg Y
    exact mul_nonneg (mul_nonneg (by positivity) (hRY Y)) (Real.exp_pos _).le
  have hprod := Finset.prod_le_prod₀ hf0 hY
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  have hA0 : 0 ≤ (∏ Y ∈ D, (1 + 2 ^ 12 * M ^ (4 : ℕ) * (1 + dn Y))) * ∏ Y ∈ D, (α / RY cA εV κ M (dn Y)) :=
    mul_nonneg (Finset.prod_nonneg fun Y _ => by have := dn_nonneg Y; positivity) (Finset.prod_nonneg fun Y _ => hRY Y)
  have hE := Real.exp_le_exp.2 hexp
  rw [Real.exp_add, Real.exp_add, Real.exp_add, hP] at hE
  obtain ⟨A₁, hA₁⟩ : ∃ A₁ : ℝ, A₁ = ∏ Y ∈ D, (1 + 2 ^ 12 * M ^ (4 : ℕ) * (1 + dn Y)) := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ A₂ : ℝ, A₂ = ∏ Y ∈ D, (α / RY cA εV κ M (dn Y)) := ⟨_, rfl⟩
  rw [← hA₁, ← hA₂] at hprod hA0 ⊢
  have hKw : 0 ≤ K * w ^ P.card := mul_nonneg hK (pow_nonneg hw _)
  calc K * w ^ P.card * A₁ * A₂ * Real.exp ((1 + θ) * Z₀.card) * Real.exp (-(4 * κ) * nσ)
      = K * w ^ P.card * (A₁ * A₂) * (Real.exp ((1 + θ) * Z₀.card) * Real.exp (-(4 * κ) * nσ)) := by ring
    _ ≤ K * w ^ P.card * (A₁ * A₂) * (Real.exp (-((5 / 4 * κ + 2) * dZ)) *
          (Real.exp (∑ Y ∈ D, g Y) * Real.exp (377 * κ + 32 + 32 * θ) ^ P.card)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hKw hA0)
    _ = K * Real.exp (-((5 / 4 * κ + 2) * dZ)) * (Real.exp (377 * κ + 32 + 32 * θ) ^ P.card * w ^ P.card) *
          (A₁ * A₂ * Real.exp (∑ Y ∈ D, g Y)) := by ring
    _ ≤ K * Real.exp (-((5 / 4 * κ + 2) * dZ)) * (Real.exp (377 * κ + 32 + 32 * θ) ^ P.card * w ^ P.card) * _ :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (mul_nonneg hK (Real.exp_pos _).le)
          (mul_nonneg (pow_nonneg (Real.exp_pos _).le _) (pow_nonneg hw _)))
    _ = _ := by rw [mul_pow]; ring

/-- The number of the cubes of `Z_0`, without marked factors. -/
lemma card_Z0_le (hj : n + 1 ≤ S.k) {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Meets Λ Y) (P : Finset (Bd S n)) :
    ((d.Z0 ∅ D P).card : ℝ) ≤ ∑ Y ∈ D, 2 ^ 9 * (1 + dn Y) + 2 ^ 9 * P.card := by
  have h1 : (d.Z0 ∅ D P).card ≤ ∑ Y ∈ D, Y.card + (endCubes P).card := by
    unfold FluctData.Z0 FluctData.Y0
    rw [Finset.biUnion_empty, Finset.union_empty]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)
  have h2 : ((d.Z0 ∅ D P).card : ℝ) ≤ ∑ Y ∈ D, (Y.card : ℝ) + (endCubes P).card := by exact_mod_cast h1
  exact h2.trans (add_le_add (Finset.sum_le_sum fun Y hY => card_le_dn (hD Y hY).1) (card_endCubes_le hj P))

/-- **`lem:activity-sum`(ii)–(iv)**, without marked factors, with the rate `5κ/4` and the number `ε_H`. -/
theorem actSum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (hL : 49 ≤ S.L)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) {cA K w θ : ℝ} (hcA : 0 < cA) (hεV : 0 < εV)
    (hκ : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hK : 0 ≤ K) (hw : 0 ≤ w)
    (hsmall : 2 ^ 9 * (Real.exp (2 ^ 9 * θ) * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (Real.exp (32 * θ) * w)) ≤ 1)
    {Z : Finset (scaleGrid S (n + 1)).Idx} (hZ : (scaleGrid S (n + 1)).Conn Z)
    (f : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → ((scaleGrid S (n + 1)).Idx → ℂ) → E)
    (hfa : ∀ p ∈ d.pairs hj ∅ Z, ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (f p.1 p.2) s)
    (hfb : ∀ p ∈ d.pairs hj ∅ Z, ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      ‖f p.1 p.2 s‖ ≤ pairBd S cA E₀ εV κ K w θ p.1 p.2 (d.Z0 ∅ p.1 p.2)) :
    ‖d.actSum hj ∅ Z f‖ ≤ 2 ^ 11 * K * (Real.exp (2 ^ 9 * θ) *
      epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (Real.exp (32 * θ) * w)) *
        Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  have hκ1 := kap_ge hκ
  have hM0 : 0 < (S.L : ℝ) ^ S.mM := by linarith only [hM]
  obtain ⟨dZ, hdZ⟩ : ∃ dZ : ℝ, dZ = (scaleGrid S (n + 1)).d Z ∅ := ⟨_, rfl⟩
  have hd0 : 0 ≤ dZ := by rw [hdZ]; exact d_nonneg (g := scaleGrid S (n + 1)) Z ∅
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) *
    (4 * Real.exp (alp4 cA E₀ ((S.L : ℝ) ^ S.mM))) * (((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * εV / cA) *
      Real.exp (19 * κ + 2 ^ 9 + 2 ^ 9 * θ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  obtain ⟨wP, hwP⟩ : ∃ wP : ℝ, wP = Real.exp (377 * κ + 32 + 32 * θ) * w := ⟨_, rfl⟩
  have hwP0 : 0 ≤ wP := by rw [hwP]; positivity
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = 7 / 40 * κ - 2 ^ 9 * (1 + θ) - 2 := ⟨_, rfl⟩
  have hρ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ ρ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hρd]; linarith only [this, hκ, hθ1]
  -- the terms
  have hterm : ∀ p ∈ d.pairs hj ∅ Z, ‖(-1 : ℂ) ^ p.2.card •
      ParamExp.term Finset.univ.toList (Z \ coarseSet S hj (d.Z0 ∅ p.1 p.2)) (f p.1 p.2) 0‖ ≤
      K * Real.exp (-((5 / 4 * κ + 2) * dZ)) * (wP ^ p.2.card * ∏ Y ∈ p.1, (a * Real.exp (-ρ * dn Y))) := fun p hp => by
    obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
    have h1 := (ParamExp.parameter_expansion_open (Finset.univ : Finset (scaleGrid S (n + 1)).Idx).toList
      (Finset.nodup_toList _) (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) (by linarith only [hκ1] : 1 ≤ 4 * κ + 1)
      (f p.1 p.2) (hfa p hp) (hfb p hp)).2.1 (Z \ coarseSet S hj (d.Z0 ∅ p.1 p.2))
    rw [show -(4 * κ + 1 - 1) = -(4 * κ) by ring] at h1
    rw [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    refine h1.trans ?_
    have hgeo := size_le hj hL hZ p.1 ∅ (fun Y hY => (hD Y hY).1) (fun Y hY => absurd hY (Finset.notMem_empty Y)) p.2
      (Z₀ := d.Z0 ∅ p.1 p.2) rfl hcov.1
    have h0 : coarseSet S hj ((∅ : Finset (Finset (scaleGrid S n).Idx)).biUnion id) = ∅ := by
      rw [coarseSet_biUnion]; exact Finset.biUnion_empty
    rw [h0, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero, ← hdZ] at hgeo
    rw [ha, hwP, hρd]
    exact pair_term_le hcA hεV hM0 hκ hθ0 hθ1 hK hw (card_Z0_le d hj hD p.2) (Nat.cast_nonneg _) hgeo
  -- the sum
  have hsum := (pair_sum_le hj hM (Sb := Sb) hρ ha0 hwP0 Z (d.pairs hj ∅ Z) fun p hp => by
    obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
    have hsub := subset_fineSet hj hcov.1
    refine ⟨fun Y hY => ⟨(hD Y hY).1, Finset.Subset.trans ?_ hsub⟩, fun b hb => ⟨(hP b hb).1, ?_, ?_⟩⟩
    · exact fun c hc => Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩))
    · obtain ⟨c, hc⟩ := cubesAt_nonempty S (by omega : n ≤ S.k) (levelPoint S n b.2)
      have hc' := (Finset.mem_filter.1 hc).2
      exact mem_iUnion₂.2 ⟨c, hsub (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inl hc'⟩)), hc'⟩
    · obtain ⟨c, hc⟩ := cubesAt_nonempty S (by omega : n ≤ S.k) (levelPoint S n (b.2 + unit _ b.1))
      have hc' := (Finset.mem_filter.1 hc).2
      exact mem_iUnion₂.2 ⟨c, hsub (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr hc'⟩)), hc'⟩).2
    fun h => by
      obtain ⟨-, -, -, ⟨c, hc⟩, -⟩ := Finset.mem_filter.1 h
      unfold FluctData.Z0 FluctData.Y0 at hc
      simp at hc
  have hH : ‖d.actSum hj ∅ Z f‖ ≤ K * Real.exp (-((5 / 4 * κ + 2) * dZ)) *
      (pairW S a wP Z.card * Real.exp (pairW S a wP Z.card)) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (mul_nonneg hK (Real.exp_pos _).le)
  obtain ⟨εH, hεH⟩ : ∃ εH : ℝ, εH = Real.exp (2 ^ 9 * θ) * epsH cA E₀ εV κ S.L ((S.L : ℝ) ^ S.mM) (Real.exp (32 * θ) * w) :=
    ⟨_, rfl⟩
  have hD7 := PolymerGrid.D7_pos
  have hεH0 : 0 ≤ εH := by rw [hεH]; unfold epsH; positivity
  have hW : pairW S a wP Z.card ≤ εH * Z.card := by
    unfold pairW
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [hεH]
    unfold epsH
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) ?_
    · rw [ha, show 19 * κ + 2 ^ 9 + 2 ^ 9 * θ = (19 * κ + 2 ^ 9) + 2 ^ 9 * θ by ring, Real.exp_add _ (2 ^ 9 * θ),
        Real.exp_add (19 * κ + 2 ^ 9) (alp4 _ _ _)]
      ring
    · have e1 : 1 ≤ Real.exp (2 ^ 9 * θ) := Real.one_le_exp (by positivity)
      have e2 : 8 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * wP =
          8 * ((S.L : ℝ) * (S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * (Real.exp (32 * θ) * w) := by
        rw [hwP, Real.exp_add _ (32 * θ)]; ring
      rw [e2]
      exact le_mul_of_one_le_left (by positivity) e1
  have hW0 : 0 ≤ pairW S a wP Z.card := by unfold pairW; positivity
  rw [show 5 / 4 * κ + 2 = 11 / 10 * (25 / 22 * κ) + 2 by ring] at hH
  have hfin := ActivitySumArith.final_bound (κ := 25 / 22 * κ) hd0 hK hεH0 hW0 hW (by rw [hdZ]; exact card_le_dn hZ)
    (by rw [hεH]; exact hsmall) hH
  rw [show 11 / 10 * (25 / 22 * κ) * dZ = 5 / 4 * κ * dZ by ring, hεH] at hfin
  rw [← hdZ]
  exact hfin

end Sum

end WalkFamilies
end CoreLean

end
