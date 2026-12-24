module

public import CoreLean.NearActionInv
public import CoreLean.NearGraphDist
public import CoreLean.NearComplexInv
public import CoreLean.PolarisationDef

@[expose] public section

/-! # The near function of a cube

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:near-function`, `eq:near-function`:
"`Φ_□(B'') ≔ Σ_{X ∈ 𝐃_j, X ⊂ □^{∼2}} Σ_{z ∈ T^{(j)} ∩ X} 𝐄̃_{X,z}(B'') − β_j Σ_{z ∈ 𝒵_□} A(h^{(j)}_z, W_j(B''))`",
with "the numbers `Φ⁰_{(X,z)} ≔ E₀e^{−κd_j(X)}` of the terms `𝐄̃_{X,z}` and `Φ⁰_z ≔ C_nfM^{10}E₀` of the action terms
`β_jA(h^{(j)}_z, W_j(·))`, `z ∈ 𝒵_□`, whose sets are `X` and `X_z ≔ supp h^{(j)}_z`".

The domains `X ∈ 𝐃_j` with `X ⊂ □^{∼2}` (`nfDom`), the pairs `(X, z)` with `z ∈ T^{(j)} ∩ X` (`nfPairs`), and the points of
`𝒵_□` (`zBox`) index the terms (`NFIdx`). The terms are `nearTerm` and `−β_jA(h_z, e^{ia₀𝓗(B'')})` (`nfW`); the action of
`W_j(B'')` is that of `e^{ia₀𝓗(B'')}`, by `actionW_gauge`. Their sets, in the points of the graph (`npt`), are the images of
`X` and of the set `actSet S j z ⊃ X_z` (`nfX`), and their numbers are `E₀e^{−κd_j(X)}` and a given number `Φ_z` (`nfPhi`).
The near function is `Φ_□ = Σ_ι nfW ι` (`nearFunction`).
* `nfDom`, `nfPairs`, `NFIdx`, `nfW`, `nfX`, `nfPhi`, `nearFunction`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational PairConcrete StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable (S : SeqDom)

open Classical in
/-- The domains `X ∈ 𝐃_j` with `X ⊂ □^{∼2}`. -/
def nfDom {j : ℕ} (hj : j ≤ S.k) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Finset (Set (Tor (ellT S.L S.mT))) :=
  ((locDomains_finite S hj).subset (show {X | IsLocDomain S j X ∧ X ⊆ cube2 S n k} ⊆ {X | IsLocDomain S j X}
    from fun _ hX => hX.1)).toFinset

lemma mem_nfDom {j : ℕ} (hj : j ≤ S.k) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (X : Set (Tor (ellT S.L S.mT))) :
    X ∈ nfDom S hj n k ↔ IsLocDomain S j X ∧ X ⊆ cube2 S n k := by
  simp [nfDom]

open Classical in
/-- The pairs `(X, z)`, `X ∈ 𝐃_j`, `X ⊂ □^{∼2}`, `z ∈ T^{(j)} ∩ X`. -/
def nfPairs {j : ℕ} (hj : j ≤ S.k) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    Finset (Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT)) :=
  (nfDom S hj n k ×ˢ (S.finite_TL hj).toFinset).filter fun p => p.2 ∈ p.1

lemma mem_nfPairs {j : ℕ} (hj : j ≤ S.k) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (p : Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT)) :
    p ∈ nfPairs S hj n k ↔ (IsLocDomain S j p.1 ∧ p.1 ⊆ cube2 S n k) ∧ p.2 ∈ S.TL j ∧ p.2 ∈ p.1 := by
  classical
  unfold nfPairs
  rw [Finset.mem_filter, Finset.mem_product, mem_nfDom, Set.Finite.mem_toFinset]
  tauto

/-- The index of the terms of the near function. -/
abbrev NFIdx {j : ℕ} (hj : j ≤ S.k) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :=
  {p // p ∈ nfPairs S hj n k} ⊕ {z // z ∈ zBox S n k j}

variable {S}

/-- **The terms of the near function.** -/
def nfW {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : ZoneChart S Q (cube0 S n k) j hj) (E : TermFamily (N := N) S) (βj : ℝ) :
    NFIdx S hj n k → (LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) → ℂ
  | Sum.inl p => nearTerm c E p.1.1 p.1.2
  | Sum.inr z => fun B => -(βj : ℂ) * actionW (hBase S.L j z.1) (zoneE c (dataL hG _ B))

/-- **The near function** `Φ_□`. -/
def nearFunction {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : ZoneChart S Q (cube0 S n k) j hj) (E : TermFamily (N := N) S) (βj : ℝ)
    (B : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG) : ℂ :=
  Wsum (nfW c E βj) B

/-- The sets of the terms, in the points of the graph. -/
def nfX {n : ℕ} (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k} :
    NFIdx S hj n k → Set P
  | Sum.inl p => npt S n k j '' p.1.1
  | Sum.inr z => npt S n k j '' actSet S j z.1

/-- The numbers of the terms. -/
def nfPhi {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (E₀ κ Φz : ℝ) : NFIdx S hj n k → ℝ
  | Sum.inl p => E₀ * Real.exp (-κ * linearSize S j p.1.1)
  | Sum.inr _ => Φz

end RetainedSmallField
end CoreLean

end
