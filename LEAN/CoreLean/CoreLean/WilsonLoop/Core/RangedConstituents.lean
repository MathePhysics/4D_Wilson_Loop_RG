module

public import CoreLean.WilsonLoop.Core.ConstituentPotentials
public import CoreLean.WilsonLoop.Core.WallConnectedSets

/-!
# Potentials from constituents with a range

Core (`BALABAN_CORE.tex`) `lem:ranged-constituents`: the version of `lem:constituent-potentials` for
functions `f_𝔠` which depend also on the parameters of the cubes joined to a larger set `Y^♮_𝔠` and
to a set `𝒜`.

* `IsRanged`: the hypotheses (a) to (d) on a constituent.
* `IsEffective`, `IsLink`, `linkHull`, `rangedHulls`: the effective sets `σ`, the unions of (a) for a component, and the unions
  `Ȳ(𝔠, σ)` for all the choices of these unions.
* `IsRanged.term_eq_zero_of_not_isEffective`, `IsRanged.term_eq_zero_of_disjoint`,
  `IsRanged.isConn_of_mem_rangedHulls`, `subset_of_mem_rangedHulls`, `paramCubes_subset_of_mem_rangedHulls`,
  `IsRanged.card_sdiff_le_of_mem_rangedHulls`: (i).
* `rangedPotential`, `sum_rangedPotential`: (ii).
* `norm_rangedPotential_le`: (iii), `eq:ranged-constituents`.

The Core chooses for every component one union as in (a) "by a fixed rule". A rule which chooses one union does not commute with
the grid maps which exchange axes, when the set is symmetric and the union is not, and then the potentials of `Y` and of `τ(Y)`
differ. Here the term of `σ` is divided equally among the unions `Ȳ(𝔠, σ)` of all the choices; the sum over `Y` and the bounds
are the same, and the definition refers to the adjacency of the cubes only.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes ParamExp

variable {n : ℕ} [NeZero n] {g : CubeGrid n}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The two kinds of the components on which `f_𝔠` depends (`lem:ranged-constituents`(c)): those
which contain `Y_𝔠`, and those which contain both a cube of `Y^♮_𝔠` and a cube of `𝒜`. -/
def IsReadComponent (𝒜 Y₀ Yn C : Finset g.Idx) : Prop :=
  Y₀ ⊆ C ∨ (C ∩ Yn).Nonempty ∧ (C ∩ 𝒜).Nonempty

/-- **The hypotheses (a) to (d) of `lem:ranged-constituents`** on a constituent with the sets
`Y₀ = Y_𝔠`, `Yn = Y^♮_𝔠`, and `S₀ = S_𝔠`, the parameters `σ₀`, the function `f` on the polydisc of
the radius `R`, the numbers `P(q)`, and `P_𝔠` and `D_𝔠`. -/
structure IsRanged (𝒜 : Finset g.Idx) (cP : ℕ) (Y₀ Yn S₀ σ₀ : Finset g.Idx) (P : g.Idx → ℕ)
    (Pc Dc : ℕ) (R : ℝ) (f : ({Δ // Δ ∈ σ₀} → ℂ) → E) : Prop where
  isConn : IsConn Y₀
  subset : Y₀ ⊆ Yn
  disjoint : Disjoint σ₀ Y₀
  Pc_le : Pc ≤ cP * Dc
  P_le : ∀ q ∈ Yn, P q ≤ Pc
  /-- (a) -/
  exists_link : ∀ q ∈ Yn, ∃ W ⊆ Yn, IsConn W ∧ q ∈ W ∧ (W ∩ Y₀).Nonempty ∧ #W ≤ P q + 1
  /-- (b) -/
  le_card : ∀ W, IsConn W → (W ∩ 𝒜).Nonempty → ∀ q ∈ W ∩ Yn, cP < P q → Dc ≤ #W
  /-- (c) -/
  depends : ∀ σ : Finset {Δ // Δ ∈ σ₀}, ∀ s s' : {Δ // Δ ∈ σ₀} → ℂ, (∀ Δ, ‖s Δ‖ < R) →
    (∀ Δ, ‖s' Δ‖ < R) → (∀ Δ ∉ σ, s Δ = 0) → (∀ Δ ∉ σ, s' Δ = 0) →
    (∀ C ∈ components (Y₀ ∪ paramCubes σ), IsReadComponent 𝒜 Y₀ Yn C →
      ∀ Δ ∈ σ, Δ.1 ∈ C → s Δ = s' Δ) → f s = f s'
  /-- (d) -/
  vanishes : ∀ σ : Finset {Δ // Δ ∈ σ₀}, Disjoint (Y₀ ∪ paramCubes σ) S₀ →
    ∀ s : {Δ // Δ ∈ σ₀} → ℂ, (∀ Δ, ‖s Δ‖ < R) → (∀ Δ ∉ σ, s Δ = 0) → f s = 0

/-- **An effective set of parameters**: every component of `Y_𝔠 ∪ ⋃σ` is of one of the two kinds of
(c). -/
def IsEffective (𝒜 Y₀ Yn : Finset g.Idx) {σ₀ : Finset g.Idx} (σ : Finset {Δ // Δ ∈ σ₀}) : Prop :=
  ∀ C ∈ components (Y₀ ∪ paramCubes σ), IsReadComponent 𝒜 Y₀ Yn C

/-- **A union of (a) for a cube of `Y^♮_𝔠` in the component `C`.** -/
def IsLink (Y₀ Yn : Finset g.Idx) (P : g.Idx → ℕ) (C W : Finset g.Idx) : Prop :=
  W ⊆ Yn ∧ IsConn W ∧ (W ∩ Y₀).Nonempty ∧ ∃ q ∈ C ∩ Yn, q ∈ W ∧ #W ≤ P q + 1

open Classical in
/-- The components of `Y_𝔠 ∪ ⋃σ` which do not contain `Y_𝔠`. -/
def farComponents (Y₀ : Finset g.Idx) {σ₀ : Finset g.Idx} (σ : Finset {Δ // Δ ∈ σ₀}) :
    Finset (Finset g.Idx) :=
  {C ∈ components (Y₀ ∪ paramCubes σ) | ¬ Y₀ ⊆ C}

/-- The union of `Y_𝔠 ∪ ⋃σ` and of the sets `L(C)` for its components `C` which do not contain `Y_𝔠`. -/
def linkHull (Y₀ : Finset g.Idx) {σ₀ : Finset g.Idx} (σ : Finset {Δ // Δ ∈ σ₀}) (L : Finset g.Idx → Finset g.Idx) :
    Finset g.Idx :=
  (Y₀ ∪ paramCubes σ) ∪ (farComponents Y₀ σ).biUnion L

open Classical in
/-- **The unions `Ȳ(𝔠, σ)`** of `Y_𝔠 ∪ ⋃σ` and of a union of (a) for each of its components which does not contain `Y_𝔠`, for all
the choices of these unions. -/
def rangedHulls (Y₀ Yn : Finset g.Idx) (P : g.Idx → ℕ) {σ₀ : Finset g.Idx} (σ : Finset {Δ // Δ ∈ σ₀}) :
    Finset (Finset g.Idx) :=
  {Y | ∃ L, (∀ C ∈ farComponents Y₀ σ, IsLink Y₀ Yn P C (L C)) ∧ linkHull Y₀ σ L = Y}

section Constituent

variable {𝒜 Y₀ Yn S₀ σ₀ : Finset g.Idx} {cP Pc Dc : ℕ} {P : g.Idx → ℕ} {κ₁ K : ℝ}
  {f : ({Δ // Δ ∈ σ₀} → ℂ) → E} {σ : Finset {Δ // Δ ∈ σ₀}} {C Y : Finset g.Idx}
  {L : Finset g.Idx → Finset g.Idx}

theorem mem_rangedHulls : Y ∈ rangedHulls Y₀ Yn P σ ↔
    ∃ L, (∀ C ∈ farComponents Y₀ σ, IsLink Y₀ Yn P C (L C)) ∧ linkHull Y₀ σ L = Y := by
  classical
  simp [rangedHulls]

theorem union_subset_of_mem_rangedHulls (h : Y ∈ rangedHulls Y₀ Yn P σ) : Y₀ ∪ paramCubes σ ⊆ Y := by
  obtain ⟨L, -, rfl⟩ := mem_rangedHulls.1 h
  exact subset_union_left

theorem subset_of_mem_rangedHulls (h : Y ∈ rangedHulls Y₀ Yn P σ) : Y₀ ⊆ Y :=
  subset_union_left.trans (union_subset_of_mem_rangedHulls h)

theorem paramCubes_subset_of_mem_rangedHulls (h : Y ∈ rangedHulls Y₀ Yn P σ) : paramCubes σ ⊆ Y :=
  subset_union_right.trans (union_subset_of_mem_rangedHulls h)

omit [NeZero n] in
/-- A component which does not contain the connected set `Y_𝔠` consists of cubes of `σ`. -/
theorem disjoint_of_mem_farComponents (hY₀ : IsConn Y₀) (hC : C ∈ farComponents Y₀ σ) :
    Disjoint C Y₀ := by
  classical
  obtain ⟨hC, hn⟩ := mem_filter.1 hC
  refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun h ↦ hn ?_)
  exact hY₀.subset_of_mem_components subset_union_left hC (by rwa [inter_comm])

omit [NeZero n] in
theorem subset_paramCubes_of_mem_farComponents (hY₀ : IsConn Y₀) (hC : C ∈ farComponents Y₀ σ) :
    C ⊆ paramCubes σ := fun c hc ↦ by
  classical
  refine (mem_union.1 (subset_of_mem_components (mem_filter.1 hC).1 hc)).resolve_left fun h ↦ ?_
  exact disjoint_left.1 (disjoint_of_mem_farComponents hY₀ hC) hc h

namespace IsRanged

variable (hR : IsRanged 𝒜 cP Y₀ Yn S₀ σ₀ P Pc Dc (Real.exp κ₁) f)
include hR

omit [NeZero n] in
/-- **`f_{𝔠,σ} = 0` unless `σ` is effective** (`lem:ranged-constituents`(i)). -/
theorem term_eq_zero_of_not_isEffective [CompleteSpace E] (hκ : 1 ≤ κ₁)
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f s)
    (hK : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f s‖ ≤ K) (hσ : ¬ IsEffective 𝒜 Y₀ Yn σ) :
    term univ.toList σ f 0 = 0 := by
  classical
  simp only [IsEffective, not_forall] at hσ
  obtain ⟨C, hC, hread⟩ := hσ
  have hfar : C ∈ farComponents Y₀ σ := mem_filter.2 ⟨hC, fun h ↦ hread (Or.inl h)⟩
  have hsub := subset_paramCubes_of_mem_farComponents hR.isConn hfar
  refine (parameter_expansion_open univ.toList (nodup_toList _) (fun i ↦ by simp) hκ f hf hK).2.2
    σ (σ.filter fun Δ ↦ Δ.1 ∉ C) (filter_subset _ _) (fun h ↦ ?_) fun Δ hΔ s hs hs0 ↦ ?_
  · obtain ⟨c, hc⟩ := nonempty_of_mem_components hC
    obtain ⟨h1, h2⟩ := mem_paramCubes.1 (hsub hc)
    rw [← h] at h2
    exact (mem_filter.1 h2).2 hc
  · obtain ⟨hΔσ, hΔC⟩ := mem_sdiff.1 hΔ
    have hΔC : Δ.1 ∈ C := by
      by_contra h
      exact hΔC (mem_filter.2 ⟨hΔσ, h⟩)
    refine hR.depends σ s _ hs (fun Δ' ↦ ?_) hs0 (fun Δ' hΔ' ↦ ?_) fun C' hC' hr Δ' _ hΔ'C ↦ ?_
    · rcases eq_or_ne Δ' Δ with rfl | h
      · rw [Function.update_self, norm_zero]; exact Real.exp_pos _
      · rw [Function.update_of_ne h]; exact hs Δ'
    · rw [Function.update_of_ne (show Δ' ≠ Δ from fun h ↦ hΔ' (h.symm ▸ hΔσ))]; exact hs0 Δ' hΔ'
    · refine (Function.update_of_ne (fun h ↦ hread ?_) _ _).symm
      have : C' = C := by
        by_contra hne
        exact disjoint_left.1 (disjoint_of_mem_components hC' hC hne) hΔ'C (h ▸ hΔC)
      exact this ▸ hr

omit [NeZero n] in
/-- **`f_{𝔠,σ} = 0` unless a cube of `Y_𝔠 ∪ ⋃σ` is a cube of `S_𝔠`**
(`lem:ranged-constituents`(i)). -/
theorem term_eq_zero_of_disjoint [CompleteSpace E] (hκ : 1 ≤ κ₁)
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f s)
    (hσ : Disjoint (Y₀ ∪ paramCubes σ) S₀) : term univ.toList σ f 0 = 0 := by
  classical
  rw [term_congr_on _ _ (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) hf
    (f₂ := fun _ ↦ 0) (fun _ _ ↦ analyticAt_const) (hR.vanishes σ hσ), term, Dσ_zero]
  exact iterInt_eq_zero _ _ (fun _ _ _ ↦ rfl) 0 (fun _ ↦ by simp) fun _ _ ↦ rfl

omit [NormedSpace ℂ E] in
/-- For an effective set there is a choice of the unions of (a). -/
theorem rangedHulls_nonempty (hσ : IsEffective 𝒜 Y₀ Yn σ) : (rangedHulls Y₀ Yn P σ).Nonempty := by
  classical
  have h : ∀ C, ∃ W, C ∈ farComponents Y₀ σ → IsLink Y₀ Yn P C W := fun C ↦ by
    by_cases hC : C ∈ farComponents Y₀ σ
    · obtain ⟨hC', hn⟩ := mem_filter.1 hC
      obtain ⟨q, hq⟩ := ((hσ C hC').resolve_left hn).1
      obtain ⟨W, hW, hWc, hqW, hWY, hcard⟩ := hR.exists_link q (mem_inter.1 hq).2
      exact ⟨W, fun _ ↦ ⟨hW, hWc, hWY, q, hq, hqW, hcard⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hC⟩
  choose L hL using h
  exact ⟨linkHull Y₀ σ L, mem_rangedHulls.2 ⟨L, hL, rfl⟩⟩

omit [NormedSpace ℂ E] in
/-- **`Ȳ(𝔠, σ)` is connected** (`lem:ranged-constituents`(i)). -/
theorem isConn_of_mem_rangedHulls (hY : Y ∈ rangedHulls Y₀ Yn P σ) : IsConn Y := by
  classical
  obtain ⟨L, hL, rfl⟩ := mem_rangedHulls.1 hY
  have key : linkHull Y₀ σ L = Y₀ ∪ (components (Y₀ ∪ paramCubes σ)).biUnion
      fun C ↦ if Y₀ ⊆ C then C else C ∪ L C := by
    ext c
    have hcov : c ∈ Y₀ ∪ paramCubes σ ↔ ∃ C ∈ components (Y₀ ∪ paramCubes σ), c ∈ C := by
      conv_lhs => rw [← biUnion_components (Y₀ ∪ paramCubes σ)]
      simp
    rw [linkHull, mem_union, hcov, mem_union, mem_biUnion, mem_biUnion]
    constructor
    · rintro (⟨C, hC, hc⟩ | ⟨C, hC, hc⟩)
      · refine Or.inr ⟨C, hC, ?_⟩
        split_ifs
        exacts [hc, mem_union_left _ hc]
      · obtain ⟨hC, hn⟩ := mem_filter.1 hC
        exact Or.inr ⟨C, hC, by rw [ite_eq_right hn]; exact mem_union_right _ hc⟩
    · rintro (hc | ⟨C, hC, hc⟩)
      · exact Or.inl (hcov.1 (mem_union_left _ hc))
      · split_ifs at hc with h
        · exact Or.inl ⟨C, hC, hc⟩
        · exact (mem_union.1 hc).imp (fun hc ↦ ⟨C, hC, hc⟩) fun hc ↦ ⟨C, mem_filter.2 ⟨hC, h⟩, hc⟩
  rw [key]
  refine hR.isConn.union_biUnion (fun C hC ↦ ?_) fun C hC ↦ ?_
  · split_ifs with h
    · exact isConn_of_mem_components hC
    · obtain ⟨h1, -, q, hq, hqW, -⟩ := (hL C (mem_filter.2 ⟨hC, h⟩)).2
      exact (isConn_of_mem_components hC).union h1 ⟨q, mem_inter.2 ⟨(mem_inter.1 hq).1, hqW⟩⟩
  · split_ifs with h
    · rw [inter_eq_left.2 h]; exact hR.isConn.nonempty
    · obtain ⟨-, h2, -⟩ := (hL C (mem_filter.2 ⟨hC, h⟩)).2
      rw [inter_comm] at h2
      exact h2.mono (inter_subset_inter_left subset_union_right)

omit [NormedSpace ℂ E] in
/-- **`#(Ȳ(𝔠, σ) ∖ Y_𝔠) ≤ (1 + c_P) #σ`** for an effective `σ`
(`lem:ranged-constituents`(i)). -/
theorem card_sdiff_le_of_mem_rangedHulls (hσ : IsEffective 𝒜 Y₀ Yn σ) (hY : Y ∈ rangedHulls Y₀ Yn P σ) :
    #(Y \ Y₀) ≤ (1 + cP) * #σ := by
  classical
  obtain ⟨L, hL, rfl⟩ := mem_rangedHulls.1 hY
  have hlink : ∀ C ∈ farComponents Y₀ σ, #(L C \ C) ≤ cP * #C := fun C hC ↦ by
    obtain ⟨hC', hn⟩ := mem_filter.1 hC
    have h2 := ((hσ C hC').resolve_left hn).2
    obtain ⟨-, -, -, q, hq, hqW, hcard⟩ := hL C hC
    have hlt : #(L C \ C) < #(L C) :=
      card_lt_card ⟨sdiff_subset, fun h ↦ (mem_sdiff.1 (h hqW)).2 (mem_inter.1 hq).1⟩
    have hP : P q ≤ cP * #C := by
      rcases le_or_gt (P q) cP with h | h
      · exact h.trans (Nat.le_mul_of_pos_right _ (nonempty_of_mem_components hC').card_pos)
      · exact ((hR.P_le q (mem_inter.1 hq).2).trans hR.Pc_le).trans
          (Nat.mul_le_mul_left _ (hR.le_card C (isConn_of_mem_components hC') h2 q hq h))
    omega
  have hsum : ∑ C ∈ farComponents Y₀ σ, #C ≤ #σ := by
    have hdisj : ∀ C ∈ farComponents Y₀ σ, ∀ C' ∈ farComponents Y₀ σ, C ≠ C' → Disjoint C C' :=
      fun C hC C' hC' hne ↦
        disjoint_of_mem_components (mem_filter.1 hC).1 (mem_filter.1 hC').1 hne
    rw [← card_paramCubes σ, ← card_biUnion hdisj]
    exact card_le_card (biUnion_subset.2 fun C hC ↦
      subset_paramCubes_of_mem_farComponents hR.isConn hC)
  have hsub : linkHull Y₀ σ L \ Y₀ ⊆ paramCubes σ ∪
      (farComponents Y₀ σ).biUnion fun C ↦ L C \ C := fun c hc ↦ by
    obtain ⟨hc, hcY⟩ := mem_sdiff.1 hc
    rw [mem_union, mem_biUnion]
    by_cases hcσ : c ∈ paramCubes σ
    · exact Or.inl hcσ
    · obtain ⟨C, hC, hcC⟩ := mem_biUnion.1 ((mem_union.1 hc).resolve_left fun h ↦
        (mem_union.1 h).elim hcY hcσ)
      exact Or.inr ⟨C, hC, mem_sdiff.2 ⟨hcC, fun h ↦
        hcσ (subset_paramCubes_of_mem_farComponents hR.isConn hC h)⟩⟩
  calc #(linkHull Y₀ σ L \ Y₀)
      ≤ #(paramCubes σ) + ∑ C ∈ farComponents Y₀ σ, #(L C \ C) :=
        (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    _ ≤ #σ + ∑ C ∈ farComponents Y₀ σ, cP * #C :=
        Nat.add_le_add (card_paramCubes σ).le (sum_le_sum hlink)
    _ ≤ #σ + cP * #σ := by
        rw [← mul_sum]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum) _
    _ = (1 + cP) * #σ := by ring

end IsRanged

end Constituent

section Potential

variable {ι : Type*} (S : Finset ι) (𝒜 : Finset g.Idx) {cP : ℕ} (Yc Yn S₀ σ₀ : ι → Finset g.Idx)
  (P : ι → g.Idx → ℕ) {Pc Dc : ι → ℕ} (f : ∀ c, ({Δ // Δ ∈ σ₀ c} → ℂ) → E) {κ₁ : ℝ} {K : ι → ℝ}

open Classical in
/-- **The potential `𝐕(Y)`**, the sum over the pairs `(𝔠, σ)`, `σ` effective, for which `Y` is one of the unions `Ȳ(𝔠, σ)`, of the
terms `f_{𝔠,σ}`, each divided by the number of these unions (`lem:ranged-constituents`(ii)). -/
def rangedPotential (Y : Finset g.Idx) : E :=
  ∑ c ∈ S, ∑ σ : Finset {Δ // Δ ∈ σ₀ c} with
    IsEffective 𝒜 (Yc c) (Yn c) σ ∧ Y ∈ rangedHulls (Yc c) (Yn c) (P c) σ,
      (#(rangedHulls (Yc c) (Yn c) (P c) σ) : ℂ)⁻¹ • term univ.toList σ (f c) 0

variable {𝒜 S₀}

/-- **`lem:ranged-constituents`(ii)**: `Σ_Y 𝐕(Y) = Σ_𝔠 f_𝔠(1, …, 1)`. -/
theorem sum_rangedPotential [CompleteSpace E] (hκ : 1 ≤ κ₁)
    (hR : ∀ c ∈ S, IsRanged 𝒜 cP (Yc c) (Yn c) (S₀ c) (σ₀ c) (P c) (Pc c) (Dc c) (Real.exp κ₁) (f c))
    (hf : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (f c) s)
    (hK : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f c s‖ ≤ K c) :
    ∑ Y ∈ domains g.num, rangedPotential S 𝒜 Yc Yn σ₀ P f Y = ∑ c ∈ S, f c fun _ ↦ 1 := by
  classical
  simp only [rangedPotential]
  rw [sum_comm]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [(parameter_expansion_open univ.toList (nodup_toList _) (fun i ↦ by simp) hκ (f c) (hf c hc)
    (hK c hc)).1, powerset_univ, ← sum_filter_of_ne (p := fun σ ↦ IsEffective 𝒜 (Yc c) (Yn c) σ)
    fun σ _ hσ ↦ not_not.1 fun h ↦
      hσ ((hR c hc).term_eq_zero_of_not_isEffective hκ (hf c hc) (hK c hc) h)]
  simp_rw [← filter_filter, sum_filter (p := fun σ ↦ _ ∈ rangedHulls (Yc c) (Yn c) (P c) σ)]
  rw [sum_comm]
  refine sum_congr rfl fun σ hσ ↦ ?_
  have hne := (hR c hc).rangedHulls_nonempty (mem_filter.1 hσ).2
  have hD : rangedHulls (Yc c) (Yn c) (P c) σ ⊆ domains g.num := fun Y hY ↦
    mem_domains.2 ((hR c hc).isConn_of_mem_rangedHulls hY)
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 hD, sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hne.card_pos.ne'), one_smul]

open Classical in
/-- **`lem:ranged-constituents`(iii)** (`eq:ranged-constituents`): for
`(1 + c_P)(18 κ' + 1) ≤ κ₁ - 1`, `|𝐕(Y)| ≤ e^{-κ' d(Y)} Σ_𝔠 K_𝔠 e^{κ' d(Y_𝔠)}`, the sum over the `𝔠`
with `Y_𝔠 ⊆ Y` for which a cube of `Y` is a cube of `S_𝔠`. -/
theorem norm_rangedPotential_le [CompleteSpace E] (hκ : 1 ≤ κ₁)
    (hR : ∀ c ∈ S, IsRanged 𝒜 cP (Yc c) (Yn c) (S₀ c) (σ₀ c) (P c) (Pc c) (Dc c) (Real.exp κ₁) (f c))
    (hf : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (f c) s)
    (hK : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f c s‖ ≤ K c) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκκ : (1 + cP) * (18 * κ' + 1) ≤ κ₁ - 1) {Y : Finset g.Idx} (hY : IsConn Y) :
    ‖rangedPotential S 𝒜 Yc Yn σ₀ P f Y‖ ≤ Real.exp (-κ' * g.linSize Y) *
      ∑ c ∈ S with Yc c ⊆ Y ∧ (Y ∩ S₀ c).Nonempty, K c * Real.exp (κ' * g.linSize (Yc c)) := by
  rw [rangedPotential, mul_sum, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
  have hR := hR c hc
  have hK0 : 0 ≤ K c := (norm_nonneg _).trans (hK c hc 0 fun _ ↦ by simp [Real.exp_pos])
  split_ifs with h
  · set T : Finset (Finset {Δ // Δ ∈ σ₀ c}) :=
      {σ | IsEffective 𝒜 (Yc c) (Yn c) σ ∧ Y ∈ rangedHulls (Yc c) (Yn c) (P c) σ} with hT
    set N : ℕ := #(Y \ Yc c) with hN
    -- each term is at most `K e^{-(18κ' + 1)N}`
    have hterm : ∀ σ ∈ T, ‖(#(rangedHulls (Yc c) (Yn c) (P c) σ) : ℂ)⁻¹ • term univ.toList σ (f c) 0‖ ≤
        K c * Real.exp (-(18 * κ' + 1) * N) :=
      fun σ hσ ↦ by
        obtain ⟨-, he, hh⟩ := mem_filter.1 hσ
        have hw : ‖(#(rangedHulls (Yc c) (Yn c) (P c) σ) : ℂ)⁻¹‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_natCast]; exact Nat.cast_inv_le_one _
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) hw).trans ?_
        refine ((parameter_expansion_open univ.toList (nodup_toList _) (fun i ↦ by simp) hκ (f c)
          (hf c hc) (hK c hc)).2.1 σ).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0)
        have h1 : (N : ℝ) ≤ (1 + cP) * #σ := by
          exact_mod_cast hR.card_sdiff_le_of_mem_rangedHulls he hh
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 18 * κ' + 1 by linarith only [hκ'])
        have h3 := mul_le_mul_of_nonneg_right hκκ (Nat.cast_nonneg (α := ℝ) #σ)
        linarith only [h2, h3]
    -- there are at most `2^N` sets
    have hcard : #T ≤ 2 ^ N := by
      rw [hN, ← card_powerset]
      refine card_le_card_of_injOn paramCubes (fun σ hσ ↦ ?_) fun σ _ σ' _ h ↦ map_injective _ h
      obtain ⟨-, -, hh⟩ := mem_filter.1 hσ
      refine mem_powerset.2 fun x hx ↦ mem_sdiff.2 ⟨paramCubes_subset_of_mem_rangedHulls hh hx, ?_⟩
      exact disjoint_left.1 hR.disjoint (mem_paramCubes.1 hx).choose
    have h2N : (2 : ℝ) ^ N ≤ Real.exp N := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ zero_le_two this N
        _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
    have hd : g.linSize Y ≤ g.linSize (Yc c) + 18 * N := by
      simpa using g.linSizeRel_le_sum_linSizeRel_of_separated {c} hY Yc (by simpa using hR.isConn)
        (by simpa using h.1) (by simp) (empty_subset _)
    calc ‖∑ σ ∈ T, (#(rangedHulls (Yc c) (Yn c) (P c) σ) : ℂ)⁻¹ • term univ.toList σ (f c) 0‖
        ≤ #T • (K c * Real.exp (-(18 * κ' + 1) * N)) :=
          (norm_sum_le _ _).trans (sum_le_card_nsmul _ _ _ hterm)
      _ ≤ Real.exp N * (K c * Real.exp (-(18 * κ' + 1) * N)) := by
          rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h2N) (by positivity)
          exact_mod_cast hcard
      _ = K c * Real.exp (-(18 * κ' * N)) := by
          rw [mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ K c * Real.exp (-κ' * g.linSize Y + κ' * g.linSize (Yc c)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
          linarith only [mul_le_mul_of_nonneg_left hd hκ']
      _ = Real.exp (-κ' * g.linSize Y) * (K c * Real.exp (κ' * g.linSize (Yc c))) := by
          rw [Real.exp_add]; ring
  · rw [sum_eq_zero, norm_zero]
    rintro σ hσ
    obtain ⟨-, -, hh⟩ := mem_filter.1 hσ
    have hsub := union_subset_of_mem_rangedHulls hh
    rw [hR.term_eq_zero_of_disjoint hκ (hf c hc) ?_, smul_zero]
    refine disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 fun hne ↦ h ⟨?_, ?_⟩)
    · exact subset_union_left.trans hsub
    · exact hne.mono (inter_subset_inter_right hsub)

/-- The numbers `𝐕(Y)` are holomorphic in further variables if the functions `f_𝔠` are (the last
statement of `lem:ranged-constituents`). -/
theorem analyticAt_rangedPotential {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace E] {O : Set W} (hO : IsOpen O) (hκ : 1 ≤ κ₁)
    {F : W → ∀ c, ({Δ // Δ ∈ σ₀ c} → ℂ) → E}
    (hF : ∀ c ∈ S, AnalyticOnNhd ℂ (fun x : W × ({Δ // Δ ∈ σ₀ c} → ℂ) ↦ F x.1 c x.2)
      (O ×ˢ {s | ∀ Δ, ‖s Δ‖ < Real.exp κ₁})) (Y : Finset g.Idx) {w₀ : W} (hw₀ : w₀ ∈ O) :
    AnalyticAt ℂ (fun w ↦ rangedPotential S 𝒜 Yc Yn σ₀ P (F w) Y) w₀ :=
  Finset.analyticAt_fun_sum _ fun c hc ↦ Finset.analyticAt_fun_sum _ fun _ _ ↦
    analyticAt_const.fun_smul
      (analyticAt_term_param hO (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) _ _ (hF c hc) hw₀)

/-- The numbers `𝐕(Y)` are continuous in further variables if the functions `f_𝔠` are (the last
statement of `lem:ranged-constituents`). -/
theorem continuous_rangedPotential {Q : Type*} [TopologicalSpace Q] [ProperSpace E]
    (hκ : 1 ≤ κ₁) (hK0 : ∀ c ∈ S, 0 ≤ K c) {F : Q → ∀ c, ({Δ // Δ ∈ σ₀ c} → ℂ) → E}
    (hF : ∀ c ∈ S, ∀ p s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (F p c) s)
    (hK : ∀ c ∈ S, ∀ p s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖F p c s‖ ≤ K c)
    (hc : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → Continuous fun p ↦ F p c s)
    (Y : Finset g.Idx) : Continuous fun p ↦ rangedPotential S 𝒜 Yc Yn σ₀ P (F p) Y :=
  continuous_finsetSum _ fun c hS ↦ continuous_finsetSum _ fun _ _ ↦
    (continuous_term_polydisc (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) (hK0 c hS) _ _
      (hF c hS) (hK c hS) (hc c hS)).const_smul _

end Potential

end CoreLean.WilsonLoop

end
