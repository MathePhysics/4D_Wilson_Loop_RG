module

public import CoreLean.LACubeZeta
public import CoreLean.CubeAsm10
public import CoreLean.DomainSum

@[expose] public section

/-! # The sum of a cube constituent: finiteness and the split

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "A term of `eq:cube-constituent`
with `X_τ ⊂ □^{∼2}` belongs to `𝒩(□, j)` […]. Therefore
`𝖪_□ = Σ_{j ≤ l−1−N_t}(N_{□,j} + Σ⁽¹⁾_τ w_τ(𝖼^{Z_τ}_τ − 𝗇_τ) − Σ⁽²⁾_τ w_τ𝗇_τ) + Σ⁽³⁾_τ w_τ𝖼^{Z_τ}_τ`
(`eq:cube-constituent-split`), where the first sum is over the `τ ∈ 𝒩(□, j)` which are terms of `eq:cube-constituent`, the
second over the other `τ ∈ 𝒩(□, j)`, and the third over the terms of `eq:cube-constituent` with `X_τ ⊄ □^{∼2}`."

* `oldTerms_finite`: the terms of `𝒯` form a finite set (domains `X ∈ 𝐃_j` and points of `T^{(j)}` are finite in number,
  `1 ≤ j ≤ n`), so that the sum `eq:cube-constituent` is a finite sum (`KCube_eq_sum`);
* `sum_split`: the algebra of `eq:cube-constituent-split` for one scale: for finite sets `A` (the terms of the sum) and
  `𝒩` (the terms of the near function) and `Σ_{τ ∈ 𝒩}w_τ𝗇_τ = N`,
  `Σ_A w𝖼 = N + Σ_{A ∩ 𝒩}w(𝖼 − 𝗇) − Σ_{𝒩 ∖ A}w𝗇 + Σ_{A ∖ 𝒩}w𝖼`.
* `oldTerms_finite`, `KCube_eq_sum`, `sum_split`, `nfToOld`, `nearTerms`, `sum_nearTerms`, `domain_sum_tail`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes RetainedVariational

variable {N : ℕ} [NeZero N]

variable {S : SeqDom} {n : ℕ}

/-- **The terms of `𝒯` form a finite set.** -/
theorem oldTerms_finite (hnk : n ≤ S.k) (D : OldTermData S n) : {τ : OldTerm S | τ.Mem D}.Finite := by
  have h1 : ∀ j ∈ Finset.range (n + 1), (((fun p : Set (Tor (ellT S.L S.mT)) × Tor (ellT S.L S.mT) =>
      OldTerm.triple j p.1 p.2) '' ({X | IsLocDomain S j X} ×ˢ S.TL j)) ∪
      Set.range (fun z : Site (SequenceAverages.N0 S) => OldTerm.pair (S := S) j z)).Finite := fun j hj => by
    have hjk : j ≤ S.k := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnk
    exact (((locDomains_finite S hjk).prod (S.finite_TL hjk)).image _).union (Set.finite_range _)
  refine (Set.Finite.biUnion (Finset.finite_toSet _) h1).subset fun τ hτ => ?_
  rcases τ with ⟨j, X, z⟩ | ⟨j, z⟩
  · obtain ⟨-, hjn, hz, hX, -, -⟩ := hτ
    refine Set.mem_biUnion (x := j) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (Or.inl ?_)
    exact ⟨(X, z), ⟨hX, (D.Zs_sub j hz).1⟩, rfl⟩
  · obtain ⟨-, hjn, -⟩ := hτ
    exact Set.mem_biUnion (x := j) (Finset.mem_coe.2 (Finset.mem_range.2 (by omega))) (Or.inr ⟨z, rfl⟩)

/-- **`eq:cube-constituent` is a finite sum** over the terms of `𝒯`. -/
theorem KCube_eq_sum {G : GaugeGroup N} {hG : G.LieInput} (Q : PairSetting hG S) (hnk : n ≤ S.k)
    (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1))
    (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KCube Q D E β m k cZ h Θ H = ∑ τ ∈ (oldTerms_finite hnk D).toFinset,
      (open Classical in
      if hτ : τ.Mem D ∧ TreatedByBox S D τ ∧ τ.scale ≤ S.k ∧
          ∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ box S n τ ∧ zetaSite (some ⟨m, k⟩) x ≠ 0 then
        termWeight β τ * boxInt Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
          (cubeAp S m k.1 Θ H) (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
      else 0) := by
  classical
  unfold KCube
  refine finsum_eq_sum_of_support_subset _ fun τ hτ => ?_
  rw [Set.Finite.coe_toFinset]
  by_contra hmem
  apply hτ
  exact dif_neg fun h => hmem h.1

/-- **The algebra of `eq:cube-constituent-split`** for one scale. -/
theorem sum_split {ι : Type*} [DecidableEq ι] (A Nset : Finset ι) (w c nv : ι → ℂ) {NB : ℂ}
    (hN : ∑ τ ∈ Nset, w τ * nv τ = NB) :
    ∑ τ ∈ A, w τ * c τ = NB + ∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ) - ∑ τ ∈ Nset \ A, w τ * nv τ +
      ∑ τ ∈ A \ Nset, w τ * c τ := by
  have e1 : ∑ τ ∈ A, w τ * c τ = ∑ τ ∈ A ∩ Nset, w τ * c τ + ∑ τ ∈ A \ Nset, w τ * c τ :=
    (Finset.sum_inter_add_sum_sdiff A Nset _).symm
  have e2 : ∑ τ ∈ Nset, w τ * nv τ = ∑ τ ∈ Nset ∩ A, w τ * nv τ + ∑ τ ∈ Nset \ A, w τ * nv τ :=
    (Finset.sum_inter_add_sum_sdiff Nset A _).symm
  have e3 : ∑ τ ∈ A ∩ Nset, w τ * (c τ - nv τ) = ∑ τ ∈ A ∩ Nset, w τ * c τ - ∑ τ ∈ A ∩ Nset, w τ * nv τ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun τ _ => by ring
  rw [Finset.inter_comm Nset A] at e2
  rw [e1, e3, ← hN, e2]
  ring

/-- **The term of `𝒯` of an index of the near function**: `(j, X, z)` for a pair `(X, z)`, `(j, z)` for a point
`z ∈ 𝒵_□`. -/
def nfToOld {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : NFIdx S hj m k → OldTerm S
  | Sum.inl p => OldTerm.triple j p.1.1 p.1.2
  | Sum.inr z => OldTerm.pair j z.1

theorem nfToOld_injective {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) :
    Function.Injective (nfToOld hj m k) := by
  rintro (⟨p, hp⟩ | ⟨z, hz⟩) (⟨p', hp'⟩ | ⟨z', hz'⟩) h
  · simp only [nfToOld, OldTerm.triple.injEq] at h
    obtain ⟨-, h1, h2⟩ := h
    have : p = p' := Prod.ext h1 h2
    subst this; rfl
  · simp [nfToOld] at h
  · simp [nfToOld] at h
  · simp only [nfToOld, OldTerm.pair.injEq] at h
    obtain ⟨-, h1⟩ := h
    subst h1; rfl

open Classical in
/-- **`𝒩(□, j)`**: the terms of the near function of the cube for the scale `j`, as terms of `𝒯`. -/
def nearTerms {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Finset (OldTerm S) :=
  (Finset.univ : Finset (NFIdx S hj m k)).image (nfToOld hj m k)

open Classical in
/-- **A sum over `𝒩(□, j)`** is the sum over the pairs `(X, z)` and over the points `z ∈ 𝒵_□`. -/
theorem sum_nearTerms {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m))
    (f : OldTerm S → M) :
    ∑ τ ∈ nearTerms hj m k, f τ = ∑ p : {p // p ∈ nfPairs S hj m k}, f (OldTerm.triple j p.1.1 p.1.2) +
      ∑ z : {z // z ∈ zBox S m k j}, f (OldTerm.pair j z.1) := by
  unfold nearTerms
  rw [Finset.sum_image fun a _ b _ h => nfToOld_injective hj m k h, Fintype.sum_sum_type]
  rfl

/-- **`eq:domain-sum-tail`**: for `κ ≥ κ_c = 2⁹(6 log 2 + 1)` and `D ≥ 0`, the sum of `e^{−κd_j(X)}` over the domains
`X ∋ y` with `d_j(X) ≥ D` is at most `2⁸(2^{6·2^{10}} + 1)e^{−(κ − κ_c)D}` (the factor `2⁸` of `domain_sum_point` in
place of the core's `2⁴`). -/
theorem domain_sum_tail (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ)
    (y : Tor (ellT S.L S.mT)) (D : ℝ) :
    ∑ X ∈ (polDomains S hj y).filter (fun X => D ≤ linearSize S j X), Real.exp (-κ * linearSize S j X) ≤
      2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (-(κ - 2 ^ 9 * (6 * Real.log 2 + 1)) * D) := by
  classical
  set κc : ℝ := 2 ^ 9 * (6 * Real.log 2 + 1) with hκc
  have hκc0 : κc ≤ κc := le_rfl
  have hterm : ∀ X ∈ (polDomains S hj y).filter (fun X => D ≤ linearSize S j X),
      Real.exp (-κ * linearSize S j X) ≤
        Real.exp (-(κ - κc) * D) * Real.exp (-κc * linearSize S j X) := fun X hX => by
    have hD := (Finset.mem_filter.1 hX).2
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : (κ - κc) * D ≤ (κ - κc) * linearSize S j X := mul_le_mul_of_nonneg_left hD (by linarith)
    linarith
  calc ∑ X ∈ (polDomains S hj y).filter (fun X => D ≤ linearSize S j X), Real.exp (-κ * linearSize S j X)
      ≤ ∑ X ∈ (polDomains S hj y).filter (fun X => D ≤ linearSize S j X),
          Real.exp (-(κ - κc) * D) * Real.exp (-κc * linearSize S j X) := Finset.sum_le_sum hterm
    _ = Real.exp (-(κ - κc) * D) * ∑ X ∈ (polDomains S hj y).filter (fun X => D ≤ linearSize S j X),
          Real.exp (-κc * linearSize S j X) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(κ - κc) * D) * ∑ X ∈ polDomains S hj y, Real.exp (-κc * linearSize S j X) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ Real.exp (-(κ - κc) * D) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) :=
        mul_le_mul_of_nonneg_left (domain_sum_point S hj hκc0 y) (Real.exp_pos _).le
    _ = _ := by ring

open Classical in
/-- A term of `𝒩(□, j)` is a pair of `nfPairs`. -/
theorem mem_nearTerms_triple {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) {j' : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {z : Tor (ellT S.L S.mT)} (h : OldTerm.triple j' X z ∈ nearTerms hj m k) :
    j' = j ∧ (X, z) ∈ nfPairs S hj m k := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
  rcases i with ⟨p, hp⟩ | ⟨z', hz'⟩
  · simp only [nfToOld, OldTerm.triple.injEq] at hi
    obtain ⟨h1, h2, h3⟩ := hi
    subst h2 h3
    exact ⟨h1.symm, hp⟩
  · simp [nfToOld] at hi

open Classical in
/-- An action term of `𝒩(□, j)` has its site in `𝒵_□`. -/
theorem mem_nearTerms_pair {j : ℕ} (hj : j ≤ S.k) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) {j' : ℕ}
    {z : Site (SequenceAverages.N0 S)} (h : OldTerm.pair j' z ∈ nearTerms hj m k) :
    j' = j ∧ z ∈ zBox S m k j := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
  rcases i with ⟨p, hp⟩ | ⟨z', hz'⟩
  · simp [nfToOld] at hi
  · simp only [nfToOld, OldTerm.pair.injEq] at hi
    obtain ⟨h1, h2⟩ := hi
    subst h2
    exact ⟨h1.symm, hz'⟩

end RetainedSmallField
end CoreLean
