module

public import CoreLean.ParamExpCont
public import CoreLean.ParamTermCongr
public import CoreLean.ParamTermHolo
public import CoreLean.WilsonLoop.Core.LinearSizeBounds

/-!
# Potentials from constituents

Core (`BALABAN_CORE.tex`) `lem:constituent-potentials`: a function `f_𝔠` of parameters `s(Δ)` on the
cubes `Δ` outside a connected union `Y_𝔠`, holomorphic and bounded by `K_𝔠` on the polydisc
`|s(Δ)| < e^{κ₁}`, which depends at the parameters which vanish outside `σ` only on those of the
cubes joined to `Y_𝔠`, is at `s = 1` a sum of terms `f_{𝔠,Y}` over the connected unions `Y ⊇ Y_𝔠`.

* `constituentTerm`: the term `f_{𝔠,Y}` (`eq:parameter-expansion`).
* `sum_constituentTerm`, `norm_constituentTerm_le`, `constituentTerm_congr`: (i).
* `constituentPotential`, `sum_constituentPotential`: (ii).
* `norm_constituentPotential_le`: (iii), `eq:constituent-potentials`.
* `analyticAt_term_param`, `continuous_term_polydisc`, `analyticAt_constituentPotential`,
  `continuous_constituentPotential`: the last statement.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes ParamExp

variable {n : ℕ} [NeZero n] {g : CubeGrid n}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The terms of a family holomorphic in further variables are holomorphic in them** (the last
statement of `lem:constituent-potentials`). -/
theorem analyticAt_term_param {α : Type*} [Fintype α] [DecidableEq α] {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace E] {O : Set W}
    (hO : IsOpen O) {R : ℝ} (hR : 1 < R) (l : List α) (σ : Finset α) {F : W → (α → ℂ) → E}
    (hF : AnalyticOnNhd ℂ (fun x : W × (α → ℂ) ↦ F x.1 x.2) (O ×ˢ {s | ∀ i, ‖s i‖ < R})) {w₀ : W}
    (hw₀ : w₀ ∈ O) : AnalyticAt ℂ (fun w ↦ term l σ (F w) 0) w₀ := by
  have hP : IsOpen {s : α → ℂ | ∀ i, ‖s i‖ < R} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (continuous_apply i).norm continuous_const
  refine term_holo (hO.prod hP) (fun x hx a z hz ↦ ⟨hx.1, fun i ↦ ?_⟩) l σ hF
    ⟨hw₀, fun i ↦ by simpa using zero_lt_one.trans hR⟩
  change ‖Function.update x.2 a z i‖ < R
  rcases eq_or_ne i a with rfl | h
  · rw [Function.update_self]; exact hz.trans_lt hR
  · rw [Function.update_of_ne h]; exact hx.2 i

/-- **The terms of a bounded family continuous in further variables are continuous in them** (the
last statement of `lem:constituent-potentials`). -/
theorem continuous_term_polydisc {α : Type*} [Fintype α] [DecidableEq α] {P : Type*}
    [TopologicalSpace P] [ProperSpace E] {R K : ℝ} (hR : 1 < R) (hK : 0 ≤ K) (l : List α)
    (σ : Finset α) {F : P → (α → ℂ) → E}
    (hF : ∀ p s, (∀ i, ‖s i‖ < R) → AnalyticAt ℂ (F p) s)
    (hb : ∀ p s, (∀ i, ‖s i‖ < R) → ‖F p s‖ ≤ K)
    (hc : ∀ s, (∀ i, ‖s i‖ < R) → Continuous (F · s)) : Continuous fun p ↦ term l σ (F p) 0 := by
  have hball : ∀ s ∈ Metric.ball (0 : α → ℂ) R, ∀ i, ‖s i‖ < R := fun s hs ↦
    (pi_norm_lt_iff (zero_lt_one.trans hR)).1 (mem_ball_zero_iff.1 hs)
  exact continuous_term_param l σ hR hK (fun p s hs ↦ hF p s (hball s hs))
    (fun p s hs ↦ hb p s (hball s hs)) (fun s hs ↦ hc s (hball s hs)) fun i ↦ by simp

/-- The cubes of a set of parameters. -/
def paramCubes {p : g.Idx → Prop} (σ : Finset {Δ // p Δ}) : Finset g.Idx :=
  σ.map (Function.Embedding.subtype _)

omit [NeZero n] in
theorem mem_paramCubes {p : g.Idx → Prop} {σ : Finset {Δ // p Δ}} {c : g.Idx} :
    c ∈ paramCubes σ ↔ ∃ h : p c, (⟨c, h⟩ : {Δ // p Δ}) ∈ σ := by
  simp [paramCubes]

omit [NeZero n] in
theorem card_paramCubes {p : g.Idx → Prop} (σ : Finset {Δ // p Δ}) : #(paramCubes σ) = #σ :=
  card_map _

/-- **The dependence on the parameters joined to the centre** (the hypothesis of
`lem:constituent-potentials`): at the points of the polydisc of the radius `R` which vanish outside
`σ`, the function depends on the parameters of the cubes in the connected component of `Y₀ ∪ σ`
which contains `Y₀` only. -/
def DependsOnJoined (Y₀ : Finset g.Idx) (R : ℝ) (f : ({Δ // Δ ∉ Y₀} → ℂ) → E) : Prop :=
  ∀ σ : Finset {Δ // Δ ∉ Y₀}, ∀ s s' : {Δ // Δ ∉ Y₀} → ℂ, (∀ Δ, ‖s Δ‖ < R) → (∀ Δ, ‖s' Δ‖ < R) →
    (∀ Δ ∉ σ, s Δ = 0) → (∀ Δ ∉ σ, s' Δ = 0) →
    (∀ C ∈ components (Y₀ ∪ paramCubes σ), Y₀ ⊆ C → ∀ Δ ∈ σ, Δ.1 ∈ C → s Δ = s' Δ) → f s = f s'

/-- **The term `f_{𝔠,Y}`**: the term `eq:parameter-expansion` of `f_𝔠` for the set of the cubes of
`Y` which are not contained in the centre `Y₀`. -/
def constituentTerm (Y₀ : Finset g.Idx) (f : ({Δ // Δ ∉ Y₀} → ℂ) → E) (Y : Finset g.Idx) : E :=
  term univ.toList (Y.subtype (· ∉ Y₀)) f 0

omit [NeZero n] in
theorem card_subtype_notMem (Y₀ Y : Finset g.Idx) : #(Y.subtype (· ∉ Y₀)) = #(Y \ Y₀) := by
  rw [card_subtype, sdiff_eq_filter]

section Constituent

variable {Y₀ : Finset g.Idx} {κ₁ K : ℝ} {f : ({Δ // Δ ∉ Y₀} → ℂ) → E}

/-- **`f_𝔠(1, …, 1) = Σ_Y f_{𝔠,Y}`**, the sum over the connected unions `Y ⊇ Y_𝔠`
(`lem:constituent-potentials`(i)). -/
theorem sum_constituentTerm [CompleteSpace E] (hY₀ : IsConn Y₀) (hκ : 1 ≤ κ₁)
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f s)
    (hK : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f s‖ ≤ K) (hdep : DependsOnJoined Y₀ (Real.exp κ₁) f) :
    f (fun _ ↦ 1) = ∑ Y ∈ domains g.num with Y₀ ⊆ Y, constituentTerm Y₀ f Y := by
  classical
  obtain ⟨hsum, -, hzero⟩ :=
    parameter_expansion_open univ.toList (nodup_toList _) (fun i ↦ by simp) hκ f hf hK
  have hvanish : ∀ σ : Finset {Δ // Δ ∉ Y₀}, ¬ IsConn (Y₀ ∪ paramCubes σ) →
      term univ.toList σ f 0 = 0 := fun σ hσ ↦ by
    obtain ⟨y, hy⟩ := hY₀.nonempty
    have hyU : y ∈ Y₀ ∪ paramCubes σ := mem_union_left _ hy
    have hsub : Y₀ ⊆ component (Y₀ ∪ paramCubes σ) y := hY₀.subset_component subset_union_left hy
    refine hzero σ (σ.filter fun Δ ↦ Δ.1 ∈ component (Y₀ ∪ paramCubes σ) y) (filter_subset _ _)
      (fun h ↦ hσ ?_) fun Δ hΔ s hs hs0 ↦ ?_
    · rw [show Y₀ ∪ paramCubes σ = component (Y₀ ∪ paramCubes σ) y from
        (union_subset hsub fun c hc ↦ ?_).antisymm (component_subset _ _)]
      · exact isConn_component hyU
      · obtain ⟨h1, h2⟩ := mem_paramCubes.1 hc
        rw [← h] at h2
        exact (mem_filter.1 h2).2
    · obtain ⟨hΔσ, hΔC⟩ := mem_sdiff.1 hΔ
      refine hdep σ s _ hs (fun Δ' ↦ ?_) hs0 (fun Δ' hΔ' ↦ ?_) fun C hC hYC Δ' hΔ' hΔ'C ↦ ?_
      · rcases eq_or_ne Δ' Δ with rfl | h
        · rw [Function.update_self, norm_zero]; exact Real.exp_pos _
        · rw [Function.update_of_ne h]; exact hs Δ'
      · rw [Function.update_of_ne (show Δ' ≠ Δ from fun h ↦ hΔ' (h.symm ▸ hΔσ))]; exact hs0 Δ' hΔ'
      · refine (Function.update_of_ne (fun h ↦ hΔC (mem_filter.2 ⟨hΔσ, ?_⟩)) _ _).symm
        obtain ⟨d, -, rfl⟩ := mem_components.1 hC
        rw [component_eq_of_mem (hYC hy), ← h]
        exact hΔ'C
  have hinv : ∀ σ : Finset {Δ // Δ ∉ Y₀},
      (Y₀ ∪ paramCubes σ).subtype (· ∉ Y₀) = σ := fun σ ↦ by
    ext ⟨c, hc⟩
    simp only [mem_subtype, mem_union, mem_paramCubes, hc, false_or, not_false_iff, exists_true_left]
  have hinv' : ∀ Y : Finset g.Idx, Y₀ ⊆ Y →
      Y₀ ∪ paramCubes (Y.subtype (· ∉ Y₀)) = Y := fun Y hY ↦ by
    ext c
    simp only [mem_union, mem_paramCubes, mem_subtype, exists_prop]
    exact ⟨fun h ↦ h.elim (fun h ↦ hY h) fun h ↦ h.2, fun h ↦ (em _).imp_right fun hc ↦ ⟨hc, h⟩⟩
  rw [hsum, ← sum_filter_of_ne (p := fun σ ↦ IsConn (Y₀ ∪ paramCubes σ))
    fun σ _ hσ ↦ not_not.1 fun h ↦ hσ (hvanish σ h)]
  refine sum_nbij' (fun σ ↦ Y₀ ∪ paramCubes σ) (fun Y ↦ Y.subtype (· ∉ Y₀)) (fun σ hσ ↦ ?_)
    (fun Y hY ↦ ?_) (fun σ _ ↦ ?_) (fun Y hY ↦ ?_) (fun σ _ ↦ ?_)
  · exact mem_filter.2 ⟨mem_domains.2 (mem_filter.1 hσ).2, subset_union_left⟩
  · obtain ⟨hY, hYY⟩ := mem_filter.1 hY
    refine mem_filter.2 ⟨mem_powerset.2 (subset_univ _), ?_⟩
    rw [hinv' Y hYY]
    exact mem_domains.1 hY
  · exact hinv σ
  · exact hinv' Y (mem_filter.1 hY).2
  · rw [constituentTerm, hinv σ]

/-- **`|f_{𝔠,Y}| ≤ K_𝔠 e^{-(κ₁ - 1) #(Y ∖ Y_𝔠)}`** (`lem:constituent-potentials`(i)). -/
theorem norm_constituentTerm_le [CompleteSpace E] (hκ : 1 ≤ κ₁)
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f s)
    (hK : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f s‖ ≤ K) (Y : Finset g.Idx) :
    ‖constituentTerm Y₀ f Y‖ ≤ K * Real.exp (-(κ₁ - 1) * #(Y \ Y₀)) := by
  classical
  have h := (parameter_expansion_open univ.toList (nodup_toList _) (fun i ↦ by simp) hκ f hf hK).2.1
    (Y.subtype (· ∉ Y₀))
  rwa [card_subtype_notMem] at h

/-- **The term `f_{𝔠,Y}` is formed from the values of `f_𝔠` at the parameters which vanish outside
`Y`** (`lem:constituent-potentials`(i)). -/
theorem constituentTerm_congr [CompleteSpace E] {f' : ({Δ // Δ ∉ Y₀} → ℂ) → E} (hκ : 1 ≤ κ₁)
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f s)
    (hf' : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ f' s) {Y : Finset g.Idx}
    (h : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → (∀ Δ, Δ.1 ∉ Y → s Δ = 0) → f s = f' s) :
    constituentTerm Y₀ f Y = constituentTerm Y₀ f' Y := by
  classical
  exact term_congr_on _ _ (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) hf hf' fun s hs hs0 ↦
    h s hs fun Δ hΔ ↦ hs0 Δ fun hΔ' ↦ hΔ (mem_subtype.1 hΔ')

end Constituent

section Potential

variable {ι : Type*} (S : Finset ι) (Yc : ι → Finset g.Idx) (f : ∀ c, ({Δ // Δ ∉ Yc c} → ℂ) → E)
  {κ₁ : ℝ} {K : ι → ℝ}

open Classical in
/-- **The potential `𝐕(Y) = Σ_{𝔠 : Y_𝔠 ⊆ Y} f_{𝔠,Y}`** of a finite set of constituents
(`lem:constituent-potentials`(ii)). -/
def constituentPotential (Y : Finset g.Idx) : E :=
  ∑ c ∈ S with Yc c ⊆ Y, constituentTerm (Yc c) (f c) Y

/-- **`lem:constituent-potentials`(ii)**: `Σ_Y 𝐕(Y) = Σ_𝔠 f_𝔠(1, …, 1)`. -/
theorem sum_constituentPotential [CompleteSpace E] (hκ : 1 ≤ κ₁) (hY : ∀ c ∈ S, IsConn (Yc c))
    (hf : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (f c) s)
    (hK : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f c s‖ ≤ K c)
    (hdep : ∀ c ∈ S, DependsOnJoined (Yc c) (Real.exp κ₁) (f c)) :
    ∑ Y ∈ domains g.num, constituentPotential S Yc f Y = ∑ c ∈ S, f c fun _ ↦ 1 := by
  classical
  simp only [constituentPotential, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [← sum_filter]
  exact (sum_constituentTerm (hY c hc) hκ (hf c hc) (hK c hc) (hdep c hc)).symm

open Classical in
/-- **`lem:constituent-potentials`(iii)** (`eq:constituent-potentials`): for `18 κ' ≤ κ₁ - 1`,
`|𝐕(Y)| ≤ e^{-κ' d(Y)} Σ_{𝔠 : Y_𝔠 ⊆ Y} K_𝔠 e^{κ' d(Y_𝔠)}`. -/
theorem norm_constituentPotential_le [CompleteSpace E] (hκ : 1 ≤ κ₁) (hY : ∀ c ∈ S, IsConn (Yc c))
    (hf : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (f c) s)
    (hK : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖f c s‖ ≤ K c) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκκ : 18 * κ' ≤ κ₁ - 1) {Y : Finset g.Idx} (hYc : IsConn Y) :
    ‖constituentPotential S Yc f Y‖ ≤ Real.exp (-κ' * g.linSize Y) *
      ∑ c ∈ S with Yc c ⊆ Y, K c * Real.exp (κ' * g.linSize (Yc c)) := by
  rw [constituentPotential, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c hc ↦ ?_)
  obtain ⟨hcS, hcY⟩ := mem_filter.1 hc
  have hK0 : 0 ≤ K c := (norm_nonneg _).trans (hK c hcS 0 fun _ ↦ by simp [Real.exp_pos])
  have hd : g.linSize Y ≤ g.linSize (Yc c) + 18 * #(Y \ Yc c) := by
    simpa using g.linSizeRel_le_sum_linSizeRel_of_separated {c} hYc Yc (by simpa using hY c hcS)
      (by simpa using hcY) (by simp) (empty_subset _)
  refine (norm_constituentTerm_le hκ (hf c hcS) (hK c hcS) Y).trans ?_
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK0
  have h1 := mul_le_mul_of_nonneg_left hd hκ'
  have h2 := mul_le_mul_of_nonneg_right hκκ (Nat.cast_nonneg (α := ℝ) #(Y \ Yc c))
  linarith only [h1, h2]

/-- The numbers `𝐕(Y)` are holomorphic in further variables if the functions `f_𝔠` are (the last
statement of `lem:constituent-potentials`). -/
theorem analyticAt_constituentPotential {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [FiniteDimensional ℂ W] [CompleteSpace E] {O : Set W} (hO : IsOpen O) (hκ : 1 ≤ κ₁)
    {F : W → ∀ c, ({Δ // Δ ∉ Yc c} → ℂ) → E}
    (hF : ∀ c ∈ S, AnalyticOnNhd ℂ (fun x : W × ({Δ // Δ ∉ Yc c} → ℂ) ↦ F x.1 c x.2)
      (O ×ˢ {s | ∀ Δ, ‖s Δ‖ < Real.exp κ₁})) (Y : Finset g.Idx) {w₀ : W} (hw₀ : w₀ ∈ O) :
    AnalyticAt ℂ (fun w ↦ constituentPotential S Yc (F w) Y) w₀ :=
  Finset.analyticAt_fun_sum _ fun c hc ↦ analyticAt_term_param hO
    (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) _ _ (hF c (mem_filter.1 hc).1) hw₀

/-- The numbers `𝐕(Y)` are continuous in further variables if the functions `f_𝔠` are (the last
statement of `lem:constituent-potentials`). -/
theorem continuous_constituentPotential {P : Type*} [TopologicalSpace P] [ProperSpace E]
    (hκ : 1 ≤ κ₁) (hK0 : ∀ c ∈ S, 0 ≤ K c) {F : P → ∀ c, ({Δ // Δ ∉ Yc c} → ℂ) → E}
    (hF : ∀ c ∈ S, ∀ p s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → AnalyticAt ℂ (F p c) s)
    (hK : ∀ c ∈ S, ∀ p s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → ‖F p c s‖ ≤ K c)
    (hc : ∀ c ∈ S, ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κ₁) → Continuous fun p ↦ F p c s)
    (Y : Finset g.Idx) : Continuous fun p ↦ constituentPotential S Yc (F p) Y :=
  continuous_finsetSum _ fun c h ↦ by
    have hS := (mem_filter.1 h).1
    exact continuous_term_polydisc (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) (hK0 c hS) _ _
      (hF c hS) (hK c hS) (hc c hS)

end Potential

end CoreLean.WilsonLoop

end
