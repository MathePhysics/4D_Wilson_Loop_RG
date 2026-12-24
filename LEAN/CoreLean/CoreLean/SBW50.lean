module

public import CoreLean.SBW49

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the expansion of a product of three families with restrictions

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "the family of `R_C`" (l. 9944): the union of the families
"is an expansion of `R_C` at the pairs of the statement by Lemma `walk-calculus`, the restrictions depending on the index
`□` of the last factor only". `prod3_exp`: the products `1_{Y₀(ι₂)}K₀(ι₀)K₁(ι₁)K₂(ι₂)1_{Y₃(ι₂)}` of the linked triples
are an expansion of `Σ_{ι₂}1_{Y₀(ι₂)}K₀K₁K₂(ι₂)1_{Y₃(ι₂)}` wherever the first two families are expansions of `K₀`, `K₁`.
For each `ι₂⁰`, `walk_calculus_T`(ii) is applied with the last family replaced by its term at `ι₂⁰`
(`IsWalkFamily.single`, an expansion of `K₂(ι₂⁰)`) and the restrictions `Y₀(ι₂⁰)`, `Y₃(ι₂⁰)`, which do not depend on the
index; its products are those of the full family over `ι₂⁰` and `0` otherwise, and the expansions are added over the
finitely many `ι₂⁰` (`hasSum_sum`). If one of the first two index sets is empty the products are absent and `K₀` or
`K₁` is `0`.
* `prod3_exp`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

omit [NeZero N] in
lemma prod3op_zero (Y0 Y3 : Option (Set (Bp S))) (A0 A1 : Op) : prod3op (N := N) Y0 Y3 A0 A1 0 = 0 := by
  ext f x
  simp [prod3op]

omit [NeZero N] in
lemma prod3op_zero0 (Y0 Y3 : Option (Set (Bp S))) (A1 A2 : Op) : prod3op (N := N) Y0 Y3 0 A1 A2 = 0 := by
  ext f x
  simp [prod3op]

omit [NeZero N] in
lemma prod3op_zero1 (Y0 Y3 : Option (Set (Bp S))) (A0 A2 : Op) : prod3op (N := N) Y0 Y3 A0 0 A2 = 0 := by
  ext f x
  simp [prod3op]

/-- **The expansion of a product of three families with restrictions depending on the last index.** -/
theorem prod3_exp (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {I0 I1 I2 : Type} [Fintype I2]
    {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → Op} {B0 : ℝ} {p0 : ℤ}
    {ω1 : I1 → RWalk hD RW} {b1 : I1 → ℝ} {K1 : I1 → Quad S N → Op} {B1 : ℝ} {p1 : ℤ}
    {ω2 : I2 → RWalk hD RW} {b2 : I2 → ℝ} {K2 : I2 → Quad S N → Op} {B2 : ℝ} {p2 : ℤ}
    (h0 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B0 p0 δ ω0 b0 K0)
    (h1 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B1 p1 δ ω1 b1 K1)
    (h2 : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 B2 p2 δ ω2 b2 K2)
    (hp1 : |(((p1 + p2 : ℤ)) : ℝ)| ≤ Sc) (hp2 : |((p2 : ℤ) : ℝ)| ≤ Sc)
    (Y0 Y3 : I2 → Option (Set (Bp S))) (Φ : Quad S N) (Op0 Op1 : Op)
    (hΦ : Admissible hD RW 𝔔 Set.univ Φ) (he0 : IsWalkExpansion K0 Φ Op0) (he1 : IsWalkExpansion K1 Φ Op1) :
    IsWalkExpansion (fun (j : Lk3 ω0 ω1 ω2) (Φ : Quad S N) =>
        prod3op (Y0 (j.1 2)) (Y3 (j.1 2)) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ) (K2 (j.1 2) Φ)) Φ
      (∑ i2, prod3op (Y0 i2) (Y3 i2) Op0 Op1 (K2 i2 Φ)) := by
  intro f
  -- the degenerate cases
  rcases isEmpty_or_nonempty I0 with hI0 | hn0
  · haveI : IsEmpty (Lk3 ω0 ω1 ω2) := ⟨fun j => hI0.false (j.1 0)⟩
    have hz : Op0 = 0 := by
      ext g x
      have := (he0 g).unique hasSum_empty
      rw [this]
      rfl
    simp only [hz, prod3op_zero0, Finset.sum_const_zero, ContinuousLinearMap.zero_apply]
    exact hasSum_empty
  obtain ⟨a0⟩ := hn0
  rcases isEmpty_or_nonempty I1 with hI1 | hn1
  · haveI : IsEmpty (Lk3 ω0 ω1 ω2) := ⟨fun j => hI1.false (j.1 1)⟩
    have hz : Op1 = 0 := by
      ext g x
      have := (he1 g).unique hasSum_empty
      rw [this]
      rfl
    simp only [hz, prod3op_zero1, Finset.sum_const_zero, ContinuousLinearMap.zero_apply]
    exact hasSum_empty
  obtain ⟨a1⟩ := hn1
  obtain ⟨-, hii⟩ := walk_calculus_T G hD RW h28
  -- the expansion over each value of the last index
  have hfib : ∀ i₀ : I2, HasSum (fun j : Lk3 ω0 ω1 ω2 =>
      prod3op (Y0 i₀) (Y3 i₀) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ) (if j.1 2 = i₀ then K2 (j.1 2) Φ else 0) f)
      (prod3op (Y0 i₀) (Y3 i₀) Op0 Op1 (K2 i₀ Φ) f) := by
    intro i₀
    have h2s := h2.single i₀
    have hfam : ∀ i : Fin 3, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![B0, B1, B2] i)
        (![p0, p1, p2] i) δ (dep3 ω0 ω1 ω2 i) (dep3 b0 b1 (fun ι => if ι = i₀ then b2 ι else 0) i)
        (dep3 K0 K1 (fun ι Φ => if ι = i₀ then K2 ι Φ else 0) i) := by
      intro i
      fin_cases i
      exacts [h0, h1, h2s]
    have hp : ∀ i : Fin 3, 1 ≤ i.1 →
        |((∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i ≤ j), ![p0, p1, p2] j : ℤ) : ℝ)| ≤ Sc := by
      intro i hi
      fin_cases i
      · simp at hi
      · have : (Finset.univ.filter (fun j : Fin 3 => (1 : Fin 3) ≤ j)) = {1, 2} := by decide
        simp only [Fin.mk_one, this]
        rw [Finset.sum_pair (by decide)]
        simpa using hp1
      · have : (Finset.univ.filter (fun j : Fin 3 => (2 : Fin 3) ≤ j)) = {2} := by decide
        simp only [Fin.reduceFinMk, this, Finset.sum_singleton]
        simpa using hp2
    let Yc : (∀ i : Fin 3, I3 I0 I1 I2 i) → Fin 4 → Option (Set (Bp S)) :=
      fun _ l => if l = 0 then Y0 i₀ else if l = 3 then Y3 i₀ else none
    have hY : ∀ (ι : ∀ i : Fin 3, I3 I0 I1 I2 i) (l : Fin 4), (Yc ι l).isSome →
        (sourceKind (N := N) (S := S)).RestrictsBlocks ∧
        (∀ X X' f, (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).rest X' f) =
          (sourceKind (N := N) (S := S)).rest X' ((sourceKind (N := N) (S := S)).rest X f)) ∧
        ∀ X (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) f,
          (sourceKind (N := N) (S := S)).rest X ((sourceKind (N := N) (S := S)).act u f) =
            (sourceKind (N := N) (S := S)).act u ((sourceKind (N := N) (S := S)).rest X f) :=
      fun _ _ _ => ⟨source_restrictsBlocks, source_rest_rest, source_rest_act⟩
    obtain ⟨-, -, -, -, -, hE⟩ := hii hsep 3 (by norm_num) δ Sc hδ hSc hr1 hlog
      (E := fun _ => Fine → Mat) (κ := fun _ => sourceKind) (fun _ X => restCLM S N X)
      (fun _ X f => restCLM_eq X f) (fun _ => sourceKind_isBlockNorm) 𝔔 ![B0, B1, B2] ![p0, p1, p2]
      (I := I3 I0 I1 I2) (dep3 ω0 ω1 ω2) (dep3 b0 b1 (fun ι => if ι = i₀ then b2 ι else 0))
      (dep3 K0 K1 (fun ι Φ => if ι = i₀ then K2 ι Φ else 0)) hfam hp Yc hY
    have hsingle : IsWalkExpansion (fun (ι : I2) (Φ : Quad S N) => if ι = i₀ then K2 ι Φ else 0) Φ (K2 i₀ Φ) := by
      intro g
      have e : (fun ι : I2 => (if ι = i₀ then K2 ι Φ else 0) g) = fun ι => if ι = i₀ then K2 i₀ Φ g else 0 :=
        funext fun ι => by
          by_cases hι : ι = i₀
          · subst hι
            simp
          · simp [hι]
      show HasSum (fun ι : I2 => (if ι = i₀ then K2 ι Φ else 0) g) (K2 i₀ Φ g)
      rw [e]
      exact hasSum_ite_eq i₀ _
    have hKop : ∀ i : Fin 3, IsWalkExpansion (dep3 K0 K1 (fun ι Φ => if ι = i₀ then K2 ι Φ else 0) i) Φ
        (![Op0, Op1, K2 i₀ Φ] i) := by
      intro i
      fin_cases i
      · exact he0
      · exact he1
      · exact hsingle
    have hX := (hE Φ ![Op0, Op1, K2 i₀ Φ] hΦ hKop).2 (fun _ _ _ => rfl) (el3 a0 a1 i₀) f
    convert hX using 1
    · funext j
      rfl
    · rfl
  -- the sum over the last index
  have hs := hasSum_sum (s := Finset.univ) fun i₀ _ => hfib i₀
  rw [ContinuousLinearMap.sum_apply]
  convert hs using 1
  funext j
  have hj : ∀ i₀ : I2, i₀ ≠ (show I2 from j.1 2) → prod3op (Y0 i₀) (Y3 i₀) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ)
      (if (show I2 from j.1 2) = i₀ then K2 (j.1 2) Φ else 0) f = 0 := fun i₀ hne => by
    split_ifs with h
    · exact absurd h (Ne.symm hne)
    · rw [prod3op_zero, ContinuousLinearMap.zero_apply]
  exact ((Finset.sum_eq_single (show I2 from j.1 2) (fun i₀ _ hne => hj i₀ hne)
    (fun h => absurd (Finset.mem_univ _) h)).trans
      (congrArg (fun T => prod3op (Y0 (j.1 2)) (Y3 (j.1 2)) (K0 (j.1 0) Φ) (K1 (j.1 1) Φ) T f)
        (if_pos rfl))).symm

end WalkFamilies
end CoreLean

end
