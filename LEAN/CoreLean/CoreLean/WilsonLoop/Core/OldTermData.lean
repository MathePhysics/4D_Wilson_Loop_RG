module

public import CoreLean.LocalisedActionStatement
public import CoreLean.OldTerms
public import CoreLean.StepBeta
public import CoreLean.StepOldSum
public import CoreLean.WilsonLoop.Core.OldFamilyCoefficient

/-!
# The old terms of a step as upstream's data

The step `j → j + 1` reads the old terms: the terms `(i, X, z)` of the families of the orders
`1 ≤ i ≤ j` and the marginal terms `(i, z)` with the coefficients `β_i` (Core `def:old-terms`).
Upstream's `small_field_step` (Core `thm:small-field-step`) takes them as

* a set of indices, given by `OldTermData`: the domains `Λ_i`, the points `Z_i`, the partition
  functions `φ_i` and the number `N_t` of scales (a field of `StepGeometry`);
* families of regular terms `T i` for **every** `i : ℕ`, and numbers `β_i` such that for
  `1 ≤ i ≤ j` the number `β_i/N` is a coefficient of the family `T i` (`Cover.IsRefCoefficient`)
  with one reference length `ℓ_r ≥ 32 M a_j` for all `i` (fields of `StepCouplings`).

This file gives these data on the torus of a level of the chain, for the old families of a step
(`ZeroCouplingSetting.IsOldFamilyChain`), where all the domains are the torus.

## Main definitions

* `ZeroCouplingSetting.levelOldTermData`: the data of the old terms of the step `j → j + 1` on the
  torus: `Λ_i = 𝕋`, all points of `T^{(i)}`, `φ_i = 1`.
* `RegularTerms.zero`: the family of regular terms with all terms `0`.
* `oldRegularTerms`: the families of the orders `1, …, j`, and the zero families at the orders
  which are not used.
* `ZeroCouplingSetting.HasRefCoefficients`: the numbers `β_i/N` are reference coefficients of the
  old families of a step, with the numbers `ρ` and the reference length `32 M a_j`.

## Main statements

* `ZeroCouplingSetting.isTorus_levelOldTermData`: they are data of a step on the torus.
* `ZeroCouplingSetting.exists_hasRefCoefficients`: **the limits of the moments are reference
  coefficients of the old families along the chain** (`HasRefCoefficients`).

## Implementation notes

* **The number `N_t`** is a parameter of `levelOldTermData`; `StepGeometry` takes the least integer
  with `L^{-N_t} ≤ 𝗆`.
* **The reference length.**  The coefficients have the reference length `ℓ_𝕋/2`
  (`exists_isRefCoefficient_isOldFamilyChain`), hence every smaller one (`IsRefCoefficient.mono`).
  The least which the step admits, `32 M a_j`, is the same on all the tori of the chain.
* The size of the coefficients, `|β_i| ≤ C_b M^{10} E₀`, is upstream's `ref_abs_le`.

## References

* Core `def:old-terms`, `def:regular-terms`, `def:reference-coefficient`, `thm:small-field-step`,
  `cor:infinite-volume-coefficient`.
* [WL] `eq:beta-definition`, `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedSmallField
  RetainedVariational RetainedGauge GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The zero family -/

namespace RetainedSmallField

variable {S : SeqDom} {Q : PairSetting hG S} {α₀ α₁ E₀ κ : ℝ}

/-- **The family of regular terms with all terms `0`** (Core `def:regular-terms`), of any order and
with any bound `E₀ ≥ 0`: upstream's `zeroTerms`, whose bound is `0`. -/
def RegularTerms.zero {j : ℕ} (hE₀ : 0 ≤ E₀) : RegularTerms Q j α₀ α₁ E₀ κ :=
  { zeroTerms Q j α₀ α₁ with
    bound := fun _ _ _ _ _ _ ↦ norm_zero.trans_le (by positivity) }

/-- **The old families at all orders**: the families `T i` of the orders `i + 1`, `i < j`, and the
zero family at the order `0` and at the orders above `j`. -/
def oldRegularTerms {j : ℕ} (hE₀ : 0 ≤ E₀) (T : ∀ i : Fin j, RegularTerms Q (i + 1) α₀ α₁ E₀ κ) :
    ∀ i : ℕ, RegularTerms Q i α₀ α₁ E₀ κ
  | 0 => .zero hE₀
  | i + 1 => if h : i < j then T ⟨i, h⟩ else .zero hE₀

@[simp]
theorem oldRegularTerms_succ {j : ℕ} {hE₀ : 0 ≤ E₀}
    {T : ∀ i : Fin j, RegularTerms Q (i + 1) α₀ α₁ E₀ κ} (i : Fin j) :
    oldRegularTerms hE₀ T (i + 1) = T i :=
  dite_eq_left i.is_lt

/-- If the old families are `0`, so are the families at all orders. -/
theorem oldRegularTerms_zero {j : ℕ} (hE₀ : 0 ≤ E₀) :
    ∀ i, oldRegularTerms (Q := Q) (α₀ := α₀) (α₁ := α₁) (κ := κ) hE₀
      (fun _ : Fin j ↦ .zero hE₀) i = .zero hE₀
  | 0 => rfl
  | i + 1 => by simp [oldRegularTerms]

end RetainedSmallField

/-! ### Reference coefficients -/

namespace Cover

variable {S : SeqDom} {Q : PairSetting hG S} {a₆ C₂₀ δ Ct Cs α₀ α₁ E₀ κ : ℝ}

/-- A reference coefficient is one with any smaller reference length. -/
theorem IsRefCoefficient.mono {j : ℕ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj}
    {T : OldFamily Q j α₀ α₁ E₀ κ} {β ℓr ℓr' : ℝ}
    (h : IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) (hδ : 0 ≤ δ) (hCt : 0 ≤ Ct)
    (hCs : 0 ≤ Cs) (hE₀ : 0 ≤ E₀) (hℓ : ℓr' ≤ ℓr) :
    IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr' := by
  refine ⟨hℓ.trans h.1, fun P hP ↦ (h.2 P hP).trans ?_⟩
  have := WilsonLoop.polC9_nonneg (a₆ := a₆) (C₂₀ := C₂₀) (δ := δ) (α₀ := α₀) (α₁ := α₁)
    (M := (S.L : ℝ) ^ S.mM) hCt hE₀
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  gcongr ?_ * Real.exp ?_
  exact mul_le_mul_of_nonpos_left (by gcongr) (neg_nonpos.2 (by positivity))

end Cover

/-! ### The levels of the chain -/

namespace WilsonLoop.ZeroCouplingSetting

open Cover

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

/-- The domains of the sequence of the level `j + 1`: the torus up to the order `j + 1`, and `∅` at
the orders above. -/
theorem levelSeqDom_Ω (n m j : ℕ) (hj : j ≤ n) (i : ℕ) :
    (P.levelSeqDom n m j hj).Ω i = if i ≤ j + 1 then univ else ∅ :=
  DomainSeq.toSeqDom_torus_Ω _ _ i

/-- **The data of the old terms of the step `j → j + 1` on the torus** of a level of the chain
(Core `def:old-terms`): the sequence of domains of the level `j + 1` is `Ω_1 = ⋯ = Ω_{j+1} = 𝕋`, so
the domains are `Λ_i = 𝕋`, the points are all those of `T^{(i)}` and the functions are `φ_i = 1`.
The number `N_t` of scales is a parameter. -/
def levelOldTermData (n m j : ℕ) (hj : j ≤ n) (Nt : ℕ) :
    OldTermData (P.levelSeqDom n m j hj) j where
  Λ _ := univ
  Λ_sub i _ hi := ⟨subset_univ _,
    ((P.levelSeqDom_Ω n m j hj i).trans (ite_eq_left (hi.trans j.le_succ))).ge⟩
  Zs i := (P.levelSeqDom n m j hj).TL i
  Zs_sub _ := subset_inter Subset.rfl (subset_univ _)
  Zs_contains _ := inter_subset_left
  φ _ _ := 1
  φ_mem _ _ := ⟨zero_le_one, le_rfl⟩
  φ_out _ _ h := (h (mem_univ _)).elim
  φ_one _ _ _ := rfl
  Nt := Nt

/-- They are data of a step on the torus (upstream's `OldTermData.IsTorus`). -/
theorem isTorus_levelOldTermData (n m j : ℕ) (hj : j ≤ n) (Nt : ℕ) :
    (P.levelOldTermData n m j hj Nt).IsTorus where
  Λ _ _ _ := rfl
  Zs _ _ _ := rfl
  φ _ _ _ _ := rfl

/-- **The cubes of an old order are small in half of the torus**: `32 M a_i ≤ ℓ_𝕋/2` for `i ≤ n`, as
`32 M a_{n+1} ≤ ℓ_𝕋` on every torus of the chain (`thirtyTwo_mul_pow_mul_sp_le_ellT`) and
`a_{i+1} = L a_i`. -/
theorem thirtyTwo_mul_gridSide_le_ellT_div_two {n j i : ℕ} (m : ℕ) (hj : j ≤ n) (hi : i ≤ n) :
    32 * gridSide (P.levelSeqDom n m j hj) (L ^ P.e) i ≤ ellT L (P.e + m + 1) / 2 := by
  have h : 32 * (L : ℝ) ^ P.e * sp L (n + 1) (n + 1) ≤ ellT L (P.e + m + 1) :=
    P.thirtyTwo_mul_pow_mul_sp_le_ellT (j := n) m le_rfl
  have hs : sp L (n + 1) (i + 1) ≤ sp L (n + 1) (n + 1) :=
    (P.levelSeqDom n m j hj).sp_mono (Nat.succ_le_succ hi)
  have hL : (2 : ℝ) ≤ L := by exact_mod_cast le_trans (by norm_num) P.three_le_L
  have hsp : 0 < sp L (n + 1) i := Lattices.sp_pos (P.levelSeqDom n m j hj).Lpos i
  have hsucc : sp L (n + 1) (i + 1) = L * sp L (n + 1) i := by
    simp only [sp, pow_succ]
    ring
  have hside : gridSide (P.levelSeqDom n m j hj) (L ^ P.e) i = (L : ℝ) ^ P.e * sp L (n + 1) i := by
    rw [gridSide, Nat.cast_pow]
    rfl
  rw [hside, le_div_iff₀ two_pos]
  calc 32 * ((L : ℝ) ^ P.e * sp L (n + 1) i) * 2
      = 32 * (L : ℝ) ^ P.e * (2 * sp L (n + 1) i) := by ring
    _ ≤ 32 * (L : ℝ) ^ P.e * sp L (n + 1) (n + 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_right hL hsp.le).trans (hsucc.symm.trans_le hs)
    _ ≤ _ := h

/-- **The coefficients of the old terms are reference coefficients of the old families** (Core
`def:old-terms`, `def:reference-coefficient`): for `1 ≤ i ≤ j` and every chart at the trivial pair,
`β_i/N` is a coefficient of the family of the order `i` (`oldRegularTerms`), in the pair setting of
the level `j + 1` on the torus `𝕋_m`, with the numbers `ρ` and the reference length `32 M a_j`.  It
is the hypothesis of upstream's `StepCouplings` on the old families. -/
def HasRefCoefficients (P : ZeroCouplingSetting G L) (ρ : RetainedUnit.RefNumbers)
    {K : RegularFamilyNumbers G L} {hM : K.A.blockThreshold ≤ L ^ P.e} {n m j : ℕ} {hj : j ≤ n}
    {α₀ α₁ E₀ : ℝ} (hE₀ : 0 ≤ E₀)
    (T : ∀ i : Fin j, RegularTerms (P.levelPairSetting K.A hM n m j hj) (i + 1) α₀ α₁ E₀ K.κ)
    (β : ℕ → ℝ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ j → ∀ (hi : i ≤ (P.levelSeqDom n m j hj).k)
    (c : ZoneChart (P.levelSeqDom n m j hj) (P.levelPairSetting K.A hM n m j hj) univ i hi),
    IsRefCoefficient ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs (P.levelSeqDom n m j hj)
      (P.levelPairSetting K.A hM n m j hj) hi c (oldRegularTerms hE₀ T i).toOldFamily (β i / N)
      (32 * gridSide (P.levelSeqDom n m j hj) (L ^ P.e) j)

/-- **The limits of the moments are reference coefficients of the old families** (Core
`def:old-terms`, `def:reference-coefficient`, `cor:infinite-volume-coefficient`; the hypotheses of
upstream's `StepCouplings` on the families and their coefficients): for good constants `P₀` and `𝔤`
simple there are positive numbers `ρ = (a₆, C₂₀, δ₆, C_t, C_*)`, `C_* ≥ 1`, of `prop:polarisation`
with the following property for all numbers `K` with the constants `P₀`.  Let `T` be old families of
the step `j + 1` along the chain (`IsOldFamilyChain`), with any constants `α₀, α₁, E₀ > 0`, and let
`β_1, …, β_j` be the limits of the moments of the earlier steps (`HasLimitCoefficients`).  Then on
every torus `𝕋_{m+l}` the numbers `β_i/N` are reference coefficients of the families
(`HasRefCoefficients`). -/
theorem exists_hasRefCoefficients [ConnectedSpace G.carrier] (hL : Odd L)
    (h3 : 3 ≤ L) (hsimple : G.IsSimple) {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
    (hP₀ : P₀.Good) :
    ∃ ρ : RetainedUnit.RefNumbers, 0 < ρ.a₆ ∧ 0 < ρ.C₂₀ ∧ 0 < ρ.δ₆ ∧ 0 < ρ.Ct ∧ 1 ≤ ρ.Cs ∧
      PolarisationProperty G G.lieInput_of_compactSpace (refSeqDom L hL h3) P₀
        ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct ∧
      ∀ {K : RegularFamilyNumbers G L}, K.P₀ = P₀ →
      ∀ {P : ZeroCouplingSetting G L} {hM : K.A.blockThreshold ≤ L ^ P.e} {n m : ℕ}
        {j : Fin (n + 1)} {α₀ α₁ E₀ r : ℝ} {ϑ g β : ℕ → ℝ}
        {T : ∀ (i : Fin j) (l : ℕ),
          RegularTerms (P.levelPairSetting K.A hM n (m + l) j j.is_le) (i + 1) α₀ α₁ E₀ K.κ},
        0 < α₀ → 0 < α₁ → ∀ hE₀ : 0 < E₀, IsOldFamilyChain r g β (stepCutoff ϑ) T →
        P.HasLimitCoefficients ϑ g β j →
          ∀ l, P.HasRefCoefficients ρ hE₀.le (fun i ↦ T i l) β := by
  obtain ⟨a₆, C₂₀, δ, Ct, Cs, ha₆, hC₂₀, hδ, hCt, hCs, hpol, href⟩ :=
    exists_isRefCoefficient_isOldFamilyChain hL h3 hsimple hP₀
  refine ⟨⟨a₆, C₂₀, δ, Ct, Cs⟩, ha₆, hC₂₀, hδ, hCt, hCs, hpol, ?_⟩
  intro K hK P hM n m j α₀ α₁ E₀ r ϑ g β T hα₀ hα₁ hE₀ hT hβ l i h1 hij hi c
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 h1)
  rw [show oldRegularTerms hE₀.le (fun i ↦ T i l) i.succ = T ⟨i, hij⟩ l from
    oldRegularTerms_succ ⟨i, hij⟩]
  exact (href hK hα₀ hα₁ hE₀ hT hβ ⟨i, hij⟩ l c).mono hδ.le hCt.le (zero_le_one.trans hCs) hE₀.le
    (P.thirtyTwo_mul_gridSide_le_ellT_div_two (m + l) j.is_le j.is_le)

end WilsonLoop.ZeroCouplingSetting

end CoreLean
