module

public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.SeedData
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral

/-!
# The exponentiation over seeds

The proposition `prop:seed-exponentiation` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
for the data of `def:seed-data` (`CoreLean.WilsonLoop.Cubes.SeedSystem`).  Under the conditions
`eq:seed-conditions` on the numbers, the sum `Ξ` over the admissible families of seeds is the
polymer sum of the activities `𝖧(Z)`, `|𝖧(Z)| ≤ ε e^{-(κ - 1) d(Z)}`, and the logarithm of `Ξ` is
the sum of the functions `𝖤(X)` of the polymer expansion, which are holomorphic in parameters and
vanish unless `X` contains the body of a seed.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.SeedSystem.IsBounded`: the numbers `N` and `τ` of `def:seed-data`.
* `CoreLean.WilsonLoop.CubeGrid.seedEpsilon`: the number `ε = 2⁹ θ e^N`, `θ = τ e^{κ(N + 2)}`.
* `CoreLean.WilsonLoop.CubeGrid.SeedConditions`: the conditions on the numbers, among them
  `eq:seed-conditions`.

## Main statements

Part (i) is `Cubes.SeedSystem.IsLocalData.partitionFunction_eq_polymerSum`.

* `CubeGrid.norm_activity_le`: part (ii).
* `CubeGrid.seed_exponentiation`: part (iii).
* `CubeGrid.seed_exponentiation_holomorphic`: part (iv).

## Implementation notes

* **`log Ξ`** is the value at `1` of the continuous logarithm of the polymer sums of `t 𝖧`,
  `t ∈ [0, 1]`, as in `CubeGrid.polymer_logarithm`; so `Ξ = exp(Σ_X 𝖤(X))`.
* **The pieces of (ii)** are the seeds and all finite sets of cubes, a set which is not connected
  having the weight `0`.  A pair `(F, 𝐃)` is then the finite set `F.disjSum 𝐃` of pieces.
* **Nonnegative numbers.**  The Core asks `N`, `τ`, `α`, `κ'` to be positive; only `0 ≤ α` is used,
  and `0 ≤ τ` follows from the condition on the masses.

## References

* Core, `def:seed-data`, `prop:seed-exponentiation`, `eq:seed-conditions`, `lem:piece-sum`,
  `thm:polymer-logarithm`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped NNReal ENNReal

namespace CoreLean.WilsonLoop

open PolymerGrid (kappa2 c7 C7 D7 NotSim)

/-- **The numbers `N` and `τ` of `def:seed-data`** (Core, (i) and (iii)): a body has at most `N`
cubes, and the masses `τ_σ` of the seeds whose bodies contain a given cube have a sum of at most
`τ`. -/
structure Cubes.SeedSystem.IsBounded {m : ℕ} [NeZero m] {S : Type*} [DecidableEq S] [Fintype S]
    {Ω : S → Type*} [∀ σ, MeasurableSpace (Ω σ)] (D : Cubes.SeedSystem m Ω) (N τ : ℝ) : Prop where
  /-- A body has at most `N` cubes. -/
  card_body_le : ∀ σ, (#(D.body σ) : ℝ) ≤ N
  /-- The masses of the seeds whose bodies contain `Q` have a sum of at most `τ`. -/
  sum_mass_le : ∀ Q, ∑ σ with Q ∈ D.body σ, (D.mass σ : ℝ) ≤ τ

namespace CubeGrid

open Cubes

/-- **The number `ε = 2⁹ θ e^N`** of `eq:seed-conditions` (Core), `θ = τ e^{κ (N + 2)}`. -/
noncomputable def seedEpsilon (N τ κ : ℝ) : ℝ :=
  2 ^ 9 * (τ * Real.exp (κ * (N + 2))) * Real.exp N

/-- **The conditions of `prop:seed-exponentiation`** (Core) on the numbers: `κ ≥ κ₂ + 1`,
`κ' ≥ κ + κ_c + 2⁹`, `0 ≤ α ≤ 1`, and `eq:seed-conditions`, in which `θ = τ e^{κ (N + 2)}`,
`c_dom = PolymerGrid.D7`, `c₇ = PolymerGrid.c7`. -/
structure SeedConditions (N τ α κ κ' : ℝ) : Prop where
  /-- `κ ≥ κ₂ + 1`. -/
  kappa2_add_one_le : kappa2 + 1 ≤ κ
  /-- `κ' ≥ κ + κ_c + 2⁹`. -/
  add_kappaC_add_le : κ + kappaC + 2 ^ 9 ≤ κ'
  /-- `α ≥ 0`. -/
  alpha_nonneg : 0 ≤ α
  /-- `α ≤ 1`. -/
  alpha_le_one : α ≤ 1
  /-- `θ e^N + 3 α e^{3κ + 2⁹} c_dom ≤ 1/9`. -/
  add_le_one_ninth : τ * Real.exp (κ * (N + 2)) * Real.exp N +
    3 * α * Real.exp (3 * κ + 2 ^ 9) * D7 ≤ 1 / 9
  /-- `ε ≤ c₇ e^{-3(κ - 1)}`. -/
  seedEpsilon_le : seedEpsilon N τ κ ≤ c7 * Real.exp (-3 * (κ - 1))

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {S : Type*} [DecidableEq S] [Fintype S]
  {Ω : S → Type*} [∀ σ, MeasurableSpace (Ω σ)] {D : SeedSystem g.num Ω} {N τ α κ κ' : ℝ}

/-- The bound `α e^{-κ' d(Y)}` of the terms in `def:seed-data`(v) (Core). -/
noncomputable def seedTermBound (α κ' : ℝ) (Y : Finset g.Idx) : ℝ :=
  α * Real.exp (-(κ' * g.linSize Y))

open Classical in
/-- **The weights of the pieces** (Core, the proof of `prop:seed-exponentiation`(ii)):
`θ_σ = τ_σ e^{κ (N + 2)}` for a seed and `a(Y) = 3 α e^{3κ} e^{-(κ' - κ) d(Y)}` for a connected
union `Y`. -/
noncomputable def pieceWeight (D : SeedSystem g.num Ω) (N α κ κ' : ℝ) : S ⊕ Finset g.Idx → ℝ :=
  Sum.elim (fun σ ↦ D.mass σ * Real.exp (κ * (N + 2)))
    fun Y ↦ if IsConn Y then 3 * α * Real.exp (3 * κ) * Real.exp (-((κ' - κ) * g.linSize Y)) else 0

variable {g}

/-- `ε ≥ 0`, since the masses are nonnegative. -/
theorem seedEpsilon_nonneg (hD : D.IsBounded N τ) : 0 ≤ seedEpsilon N τ κ := by
  have := (sum_nonneg fun σ _ ↦ NNReal.coe_nonneg (D.mass σ)).trans (hD.sum_mass_le 0)
  rw [seedEpsilon]
  positivity

omit [Fintype S] in
theorem pieceWeight_nonneg (hα : 0 ≤ α) (i : S ⊕ Finset g.Idx) :
    0 ≤ g.pieceWeight D N α κ κ' i := by
  rcases i with σ | Y
  · exact mul_nonneg (NNReal.coe_nonneg _) (Real.exp_pos _).le
  · simp only [pieceWeight, Sum.elim_inr]
    split_ifs
    exacts [by positivity, le_rfl]

/-- The seeds satisfy `Σ_{σ : Q ∈ S_σ} θ_σ e^{#S_σ} ≤ θ e^N`. -/
theorem sum_mass_mul_exp_le (hD : D.IsBounded N τ) (Q : g.Idx) :
    ∑ σ with Q ∈ D.body σ, D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ) ≤
      τ * Real.exp (κ * (N + 2)) * Real.exp N := by
  calc ∑ σ with Q ∈ D.body σ, D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ)
      ≤ ∑ σ with Q ∈ D.body σ, D.mass σ * (Real.exp (κ * (N + 2)) * Real.exp N) := by
        refine sum_le_sum fun σ _ ↦ ?_
        rw [mul_assoc]
        have := hD.card_body_le σ
        gcongr
    _ ≤ _ := by
        rw [← sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (hD.sum_mass_le Q) (by positivity)

/-- **The pieces satisfy `eq:piece-condition`** (Core, the proof of
`prop:seed-exponentiation`(ii)). -/
theorem sum_pieceWeight_le (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ') (Q : g.Idx) :
    ∑ i with Q ∈ Sum.elim D.body id i,
      g.pieceWeight D N α κ κ' i * Real.exp #(Sum.elim D.body id i) ≤ 1 / 9 := by
  classical
  have hα := hc.alpha_nonneg
  refine le_trans ?_ hc.add_le_one_ninth
  rw [sum_filter, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · simp only [Sum.elim_inl, pieceWeight]
    exact (sum_filter (fun σ ↦ Q ∈ D.body σ) _).symm.trans_le (sum_mass_mul_exp_le hD Q)
  · simp only [Sum.elim_inr, pieceWeight, id]
    refine (sum_filter (fun Y : Finset g.Idx ↦ Q ∈ Y) _).symm.trans_le ?_
    calc _ ≤ ∑ Y ∈ domains g.num with Q ∈ Y, 3 * α * Real.exp (3 * κ + 2 ^ 9) *
          Real.exp (-((κ' - κ - 2 ^ 9) * g.linSize Y)) := by
          rw [sum_filter, domains, sum_filter, sum_filter]
          refine sum_le_sum fun Y _ ↦ ?_
          by_cases hY : IsConn Y
          · rw [ite_eq_left hY, ite_eq_left hY]
            split_ifs
            · rw [mul_assoc, mul_assoc, mul_assoc (3 * α), ← Real.exp_add, ← Real.exp_add,
                ← Real.exp_add]
              have := card_le_two_pow_nine_mul (g := g) hY
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
            · exact le_rfl
          · simp [hY]
      _ ≤ _ := by
          rw [← mul_sum]
          gcongr
          exact g.sum_exp_neg_linSize_le_D7 (by linarith [hc.add_kappaC_add_le]) Q

variable {w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ}
  {f : ∀ F : Finset S, Finset g.Idx → (∀ σ : F, Ω σ) → ℂ}
  {p : (_ : Finset S) × Finset (Finset g.Idx)}

omit [Fintype S] in
/-- The union of a pair is the union of its pieces. -/
theorem biUnion_disjSum_eq_pairUnion (p : (_ : Finset S) × Finset (Finset g.Idx)) :
    (p.1.disjSum p.2).biUnion (Sum.elim D.body id) = D.pairUnion p := by
  ext Q
  simp [SeedSystem.pairUnion, mem_disjSum]

omit [Fintype S] in
/-- The pieces of a pair are connected. -/
theorem isConn_of_mem_disjSum (hp : p ∈ D.pairs) :
    ∀ i ∈ p.1.disjSum p.2, IsConn (Sum.elim D.body id i) := by
  obtain ⟨hF, hE⟩ := SeedSystem.mem_pairs.1 hp
  intro i hi
  rcases mem_disjSum.1 hi with ⟨σ, -, rfl⟩ | ⟨Y, hY, rfl⟩
  · exact D.isConn_body σ
  · exact D.isConn_of_mem_terms _ hF Y (hE hY)

/-- **The linear size of the union of a pair** (Core, the proof of
`prop:seed-exponentiation`(ii)): `d(Z) ≤ Σ_{σ ∈ F} (N + 2) + Σ_{Y ∈ 𝐃} (d(Y) + 3)`. -/
theorem linSize_pairUnion_le (hD : D.IsBounded N τ) (hp : p ∈ D.pairs)
    (hZ : IsConn (D.pairUnion p)) :
    g.linSize (D.pairUnion p) ≤ ∑ _σ ∈ p.1, (N + 2) + ∑ Y ∈ p.2, (g.linSize Y + 3) := by
  have h := linSize_biUnion_le (g := g) (p.1.disjSum p.2) (Sum.elim D.body id)
    (isConn_of_mem_disjSum hp) (by rwa [biUnion_disjSum_eq_pairUnion])
  rw [biUnion_disjSum_eq_pairUnion, sum_disjSum, card_disjSum] at h
  simp only [Sum.elim_inl, Sum.elim_inr, id, Nat.cast_add] at h
  have hb : ∑ σ ∈ p.1, g.linSize (D.body σ) ≤ ∑ _σ ∈ p.1, (N - 1) := sum_le_sum fun σ _ ↦
    (linSize_le_card_sub_one (D.isConn_body σ)).trans (by linarith [hD.card_body_le σ])
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at hb ⊢
  linarith

/-- **The bound of the term of a pair in the weights of its pieces** (Core, the proof of
`prop:seed-exponentiation`(ii)): `e^{κ d(Z)} |the term| ≤ Π_{σ ∈ F} θ_σ Π_{Y ∈ 𝐃} a(Y)`. -/
theorem norm_pairIntegral_le_prod_pieceWeight (hD : D.IsBounded N τ)
    (hc : SeedConditions N τ α κ κ') (h : D.IsLocalData (g.seedTermBound α κ') w f)
    (hp : p ∈ D.pairs) (hZ : IsConn (D.pairUnion p)) :
    ‖D.pairIntegral w f p‖ ≤ Real.exp (-(κ * g.linSize (D.pairUnion p))) *
      ∏ i ∈ p.1.disjSum p.2, g.pieceWeight D N α κ κ' i := by
  have hα := hc.alpha_nonneg
  have hκ : 0 ≤ κ := by linarith [hc.kappa2_add_one_le, PolymerGrid.kappa2_nonneg]
  have hκ' : 0 ≤ κ' := by linarith [hc.add_kappaC_add_le, kappaC_pos]
  have hβ : ∀ Y, 0 ≤ g.seedTermBound α κ' Y := fun Y ↦ mul_nonneg hα (Real.exp_pos _).le
  -- `β e^β ≤ 3 β` as `β ≤ 1`
  have hβ' : ∀ Y, g.seedTermBound α κ' Y * Real.exp (g.seedTermBound α κ' Y) ≤
      3 * g.seedTermBound α κ' Y := fun Y ↦ by
    have h1 : g.seedTermBound α κ' Y ≤ 1 :=
      (mul_le_of_le_one_right hα (Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg hκ' (linSize_nonneg Y))))).trans hc.alpha_le_one
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.exp_le_exp.2 h1).trans Real.exp_one_lt_three.le) (hβ Y)
  have hY : ∀ Y ∈ p.2, g.pieceWeight D N α κ κ' (Sum.inr Y) =
      3 * g.seedTermBound α κ' Y * Real.exp (κ * (g.linSize Y + 3)) := fun Y hY ↦ by
    have hconn : IsConn Y := isConn_of_mem_disjSum hp (Sum.inr Y) (by simpa using hY)
    simp only [pieceWeight, Sum.elim_inr, ite_eq_left hconn, seedTermBound]
    rw [mul_assoc, ← Real.exp_add, ← mul_assoc 3, mul_assoc (3 * α), ← Real.exp_add]
    congr 2
    ring
  calc ‖D.pairIntegral w f p‖
      ≤ (∏ σ ∈ p.1, (D.mass σ : ℝ)) * ∏ Y ∈ p.2, (3 * g.seedTermBound α κ' Y) :=
        (h.norm_pairIntegral_le hβ hp).trans <| mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun Y _ ↦ mul_nonneg (hβ Y) (Real.exp_pos _).le) fun Y _ ↦ hβ' Y)
          (prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
    _ ≤ (∏ σ ∈ p.1, (D.mass σ : ℝ)) * (∏ Y ∈ p.2, (3 * g.seedTermBound α κ' Y)) *
          Real.exp (κ * (∑ _σ ∈ p.1, (N + 2) + ∑ Y ∈ p.2, (g.linSize Y + 3)) +
            -(κ * g.linSize (D.pairUnion p))) := by
        refine le_mul_of_one_le_right (mul_nonneg (prod_nonneg fun _ _ ↦ NNReal.coe_nonneg _)
          (prod_nonneg fun Y _ ↦ mul_nonneg (by norm_num) (hβ Y))) (Real.one_le_exp ?_)
        have := mul_le_mul_of_nonneg_left (linSize_pairUnion_le hD hp hZ) hκ
        linarith
    _ = _ := by
        rw [prod_disjSum, prod_congr rfl hY]
        simp only [pieceWeight, Sum.elim_inl]
        rw [prod_mul_distrib (s := p.1), prod_mul_distrib (s := p.2)
          (f := fun Y ↦ 3 * g.seedTermBound α κ' Y), ← Real.exp_sum, ← Real.exp_sum, Real.exp_add,
          mul_add, Real.exp_add, mul_sum, mul_sum]
        ring

/-- **The sum over the pairs with a connected union** (Core, the proof of
`prop:seed-exponentiation`(ii)): the products of the weights of the pieces of the pairs `(F, 𝐃)`
with the union `Z` have a sum of at most `Σ_{σ : S_σ ⊆ Z} θ_σ e^{#S_σ}`, by `lem:piece-sum` with
the seeds of `F` as the distinguished pieces. -/
theorem sum_prod_pieceWeight_le (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ')
    {Z : Finset g.Idx} (hZ : IsConn Z) :
    ∑ p ∈ D.pairs with D.pairUnion p = Z, ∏ i ∈ p.1.disjSum p.2, g.pieceWeight D N α κ κ' i ≤
      ∑ σ with D.body σ ⊆ Z,
        D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ) := by
  classical
  set wt := g.pieceWeight D N α κ κ' with hwt
  have hw : ∀ i, 0 ≤ wt i := pieceWeight_nonneg hc.alpha_nonneg
  have hprod : ∀ s : Finset (S ⊕ Finset g.Idx), 0 ≤ ∏ i ∈ s, wt i :=
    fun s ↦ prod_nonneg fun i _ ↦ hw i
  calc ∑ p ∈ D.pairs with D.pairUnion p = Z, ∏ i ∈ p.1.disjSum p.2, wt i
      ≤ ∑ p ∈ D.pairs with D.pairUnion p = Z, ∑ σ with D.body σ ⊆ Z,
          if σ ∈ p.1 then ∏ i ∈ p.1.disjSum p.2, wt i else 0 := by
        refine sum_le_sum fun p hp ↦ ?_
        obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
        obtain ⟨σ, hσ⟩ := SeedSystem.nonempty_of_pairUnion_eq hp (hpZ ▸ hZ.nonempty)
        refine le_trans (by rw [ite_eq_left hσ]) (single_le_sum
          (f := fun σ ↦ if σ ∈ p.1 then ∏ i ∈ p.1.disjSum p.2, wt i else 0) (fun σ _ ↦ ?_)
          (mem_filter.2 ⟨mem_univ σ, hpZ ▸ SeedSystem.body_subset_pairUnion hσ⟩))
        split_ifs
        exacts [hprod _, le_rfl]
    _ = ∑ σ with D.body σ ⊆ Z, ∑ p ∈ {p ∈ D.pairs | D.pairUnion p = Z} with σ ∈ p.1,
          ∏ i ∈ p.1.disjSum p.2, wt i := by
        rw [sum_comm]
        exact sum_congr rfl fun σ _ ↦ (sum_filter _ _).symm
    _ ≤ ∑ σ with D.body σ ⊆ Z, wt (Sum.inl σ) * Real.exp #(D.body σ) := by
        refine sum_le_sum fun σ _ ↦ ?_
        refine le_trans ?_ (sum_prod_connected_pieces_le (Sum.elim D.body id) hw
          (sum_pieceWeight_le hD hc) (Sum.inl σ))
        rw [← sum_image (f := fun s : Finset (S ⊕ Finset g.Idx) ↦ ∏ i ∈ s, wt i)
          (g := fun p : (_ : Finset S) × Finset (Finset g.Idx) ↦ p.1.disjSum p.2)]
        · refine sum_le_sum_of_subset_of_nonneg (fun s hs ↦ ?_) fun s _ _ ↦ hprod s
          obtain ⟨p, hp, rfl⟩ := mem_image.1 hs
          obtain ⟨hp, hσ⟩ := mem_filter.1 hp
          obtain ⟨hp, hpZ⟩ := mem_filter.1 hp
          exact mem_filter.2 ⟨mem_univ _, inl_mem_disjSum.2 hσ, connected_pieceGraph_induce _ _
            (fun i hi ↦ (isConn_of_mem_disjSum hp i hi).nonempty)
            (by rwa [biUnion_disjSum_eq_pairUnion, hpZ])⟩
        · rintro ⟨F, E⟩ - ⟨F', E'⟩ - hFE
          have h1 := congrArg Finset.toLeft hFE
          have h2 := congrArg Finset.toRight hFE
          simp only [toLeft_disjSum, toRight_disjSum] at h1 h2
          rw [h1, h2]
    _ = _ := rfl

/-- **The bound of the activities** (Core, `prop:seed-exponentiation`(ii)):
`|𝖧(Z)| ≤ ε e^{-(κ - 1) d(Z)}` for every connected union `Z` of cubes. -/
theorem norm_activity_le (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ')
    (h : D.IsLocalData (g.seedTermBound α κ') w f) {Z : Finset g.Idx} (hZ : IsConn Z) :
    ‖D.activity w f Z‖ ≤ seedEpsilon N τ κ * Real.exp (-(κ - 1) * g.linSize Z) := by
  classical
  have hθ : ∀ σ, 0 ≤ D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ) := fun σ ↦ by
    positivity
  set θ := τ * Real.exp (κ * (N + 2)) * Real.exp N with hθdef
  have hθ0 : 0 ≤ θ := by
    obtain ⟨Q, -⟩ := hZ.nonempty
    exact (sum_nonneg fun σ _ ↦ hθ σ).trans (sum_mass_mul_exp_le hD Q)
  -- every body in `Z` contains a cube of `Z`
  have hseeds : ∑ σ with D.body σ ⊆ Z, D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ) ≤
      #Z * θ := by
    calc _ ≤ ∑ Q ∈ Z, ∑ σ with Q ∈ D.body σ,
          D.mass σ * Real.exp (κ * (N + 2)) * Real.exp #(D.body σ) := by
          refine sum_le_sum_sum_of_forall_exists_mem (fun σ hσ ↦ ?_) fun _ _ σ _ ↦ hθ σ
          obtain ⟨Q, hQ⟩ := (D.isConn_body σ).nonempty
          exact ⟨Q, (mem_filter.1 hσ).2 hQ, mem_filter.2 ⟨mem_univ σ, hQ⟩⟩
      _ ≤ ∑ _Q ∈ Z, θ := sum_le_sum fun Q _ ↦ sum_mass_mul_exp_le hD Q
      _ = #Z * θ := by rw [sum_const, nsmul_eq_mul]
  have hcard : (#Z : ℝ) ≤ 2 ^ 9 * Real.exp (g.linSize Z) :=
    (card_le_two_pow_nine_mul (g := g) hZ).trans (by linarith [Real.add_one_le_exp (g.linSize Z)])
  calc ‖D.activity w f Z‖
      ≤ ∑ p ∈ D.pairs with D.pairUnion p = Z, Real.exp (-(κ * g.linSize Z)) *
          ∏ i ∈ p.1.disjSum p.2, g.pieceWeight D N α κ κ' i := by
        refine norm_sum_le_of_le _ fun p hp ↦ ?_
        obtain ⟨hp', rfl⟩ := mem_filter.1 hp
        exact norm_pairIntegral_le_prod_pieceWeight hD hc h hp' hZ
    _ ≤ Real.exp (-(κ * g.linSize Z)) * (2 ^ 9 * Real.exp (g.linSize Z) * θ) := by
        rw [← mul_sum]
        gcongr
        exact ((sum_prod_pieceWeight_le hD hc hZ).trans hseeds).trans
          (mul_le_mul_of_nonneg_right hcard hθ0)
    _ = seedEpsilon N τ κ * Real.exp (-(κ - 1) * g.linSize Z) := by
        rw [show -(κ - 1) * g.linSize Z = -(κ * g.linSize Z) + g.linSize Z by ring, Real.exp_add,
          seedEpsilon, hθdef]
        ring

/-! ### The logarithm -/

/-- **The exponentiation over the seeds** (Core, `prop:seed-exponentiation`(iii)): under the
conditions `eq:seed-conditions`, `Ξ ≠ 0`, and `log Ξ = Σ_X 𝖤(X)`, the sum over the connected unions
`X` of cubes of the functions `eq:polymer-logarithm` of the activities `𝖧`, where `log Ξ` is the
value at `1` of the continuous logarithm along `t ↦ Ξ(t 𝖧)`; `|𝖤(X)| ≤ C₇ ε e^{-(κ - 1 - κ₂) d(X)}`,
and every `X` with `𝖤(X) ≠ 0` contains the body of a seed. -/
theorem seed_exponentiation (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ')
    (h : D.IsLocalData (g.seedTermBound α κ') w f) :
    D.partitionFunction w f ≠ 0 ∧
      (∃ L : ℝ → ℂ, ContinuousOn L (Set.Icc 0 1) ∧ L 0 = 0 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (L t) =
          polymerSum (domains g.num) fun Z ↦ (t : ℂ) * D.activity w f Z) ∧
        Complex.exp (L 1) = D.partitionFunction w f ∧
        L 1 = ∑ X ∈ domains g.num,
          polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X) ∧
      (∀ X, polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X ≠ 0 →
        IsConn X ∧ ∃ σ, D.body σ ⊆ X) ∧
      ∀ X, ‖polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X‖ ≤
        C7 * seedEpsilon N τ κ * Real.exp (-(κ - 1 - kappa2) * g.linSize X) := by
  have hP : ∀ Z ∈ domains g.num, IsConn Z := fun Z hZ ↦ mem_domains.1 hZ
  have hε := seedEpsilon_nonneg (κ := κ) hD
  obtain ⟨h0, ⟨L, hL, hL0, hLe, hL1⟩, -, hconn, hbound⟩ := g.polymer_logarithm (domains g.num) hP
    (by linarith [hc.kappa2_add_one_le]) hε hc.seedEpsilon_le (fun Z ↦ D.activity w f Z)
    fun Z ↦ norm_activity_le hD hc h (hP _ Z.2)
  have hΞ := h.partitionFunction_eq_polymerSum
  refine ⟨hΞ ▸ h0, ⟨L, hL, hL0, hLe, ?_, hL1⟩, fun X hX ↦ ⟨hconn X hX, ?_⟩, hbound⟩
  · rw [hLe 1 (by simp), hΞ]
    simp
  · obtain ⟨Z, hZX, hZ⟩ := exists_ne_zero_of_polymerLog_ne_zero hX
    obtain ⟨σ, hσ⟩ := SeedSystem.exists_body_subset_of_activity_ne_zero (hP _ Z.2).nonempty hZ
    exact ⟨σ, hσ.trans hZX⟩

/-- **The exponentiation over the seeds with parameters** (Core, `prop:seed-exponentiation`(iv)):
if the functions `w_F` and `f_F(Y)` depend holomorphically on a parameter `ζ` in an open set `U` of
a complex normed space, with the bounds of `def:seed-data` uniform in `ζ`, then the activities
`𝖧(Z)`, the functions `𝖤(X)`, and `log Ξ = Σ_X 𝖤(X)` are holomorphic in `U`. -/
theorem seed_exponentiation_holomorphic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} (hU : IsOpen U) (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ')
    {w : E → ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ}
    {f : E → ∀ F : Finset S, Finset g.Idx → (∀ σ : F, Ω σ) → ℂ}
    (h : ∀ ζ ∈ U, D.IsLocalData (g.seedTermBound α κ') (w ζ) (f ζ))
    (hw : ∀ F ∈ D.admissible, ∀ ω, DifferentiableOn ℂ (fun ζ ↦ w ζ F ω) U)
    (hf : ∀ F ∈ D.admissible, ∀ Y ∈ D.terms F, ∀ ω, DifferentiableOn ℂ (fun ζ ↦ f ζ F Y ω) U) :
    (∀ Z, DifferentiableOn ℂ (fun ζ ↦ D.activity (w ζ) (f ζ) Z) U) ∧
      (∀ X, DifferentiableOn ℂ
        (fun ζ ↦ polymerLog (domains g.num) (fun Z ↦ D.activity (w ζ) (f ζ) Z) X) U) ∧
      DifferentiableOn ℂ (fun ζ ↦ ∑ X ∈ domains g.num,
        polymerLog (domains g.num) (fun Z ↦ D.activity (w ζ) (f ζ) Z) X) U := by
  have hP : ∀ Z ∈ domains g.num, IsConn Z := fun Z hZ ↦ mem_domains.1 hZ
  have hε := seedEpsilon_nonneg (κ := κ) hD
  have hact : ∀ Z, DifferentiableOn ℂ (fun ζ ↦ D.activity (w ζ) (f ζ) Z) U := fun Z ↦ by
    refine DifferentiableOn.fun_sum fun p hp ↦ ?_
    obtain ⟨hp, -⟩ := mem_filter.1 hp
    obtain ⟨hF, hE⟩ := SeedSystem.mem_pairs.1 hp
    refine _root_.differentiableOn_integral_of_dominated hU
      (fun ζ hζ ↦ ((h ζ hζ).measurable_pairIntegrand hp).aestronglyMeasurable)
      (fun ζ hζ ↦ ⟨U, hU.mem_nhds hζ, _, (D.integrable_prod_majorant p.1).mul_const _,
        Filter.Eventually.of_forall fun ω ζ' hζ' ↦ (h ζ' hζ').norm_pairIntegrand_le hp ω⟩)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    classical
    exact (hw _ hF ω).mul fun ζ hζ ↦ (HasFDerivWithinAt.finsetProd fun Y hY ↦
      (((hf _ hF Y (hE hY) ω).cexp).sub_const 1 ζ hζ).hasFDerivWithinAt).differentiableWithinAt
  exact ⟨hact, g.polymer_logarithm_holomorphic (domains g.num) hP
    (by linarith [hc.kappa2_add_one_le]) hε hc.seedEpsilon_le hU
    (fun ζ Z ↦ D.activity (w ζ) (f ζ) Z) (fun Z ↦ hact Z)
    fun ζ hζ Z ↦ norm_activity_le hD hc (h ζ hζ) (hP _ Z.2)⟩

end CubeGrid

end CoreLean.WilsonLoop
