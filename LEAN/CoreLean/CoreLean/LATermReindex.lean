module

public import CoreLean.ParameterExpansion

@[expose] public section

/-! # The terms of the parameter expansion under a reindexing of the parameters

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "the expansions `eq:constituent-expansion` are
formed from the values of the functions `f_𝔠(s)`". Under a grid map the parameters of the cells of one torus correspond
to those of the image cells, a bijection `e : ι ≃ ι'`. If two functions agree after the reindexing on an open set `O`
of parameters (`g'(s ∘ e⁻¹) = g(s)` for `s ∈ O`), their derivatives along the variables of `a` and `e a` agree on `O`
(`pd_reindex`: `s' ↦ s' ∘ e` is a continuous linear equivalence, and the functions agree near the point), hence so do
the derivatives `D_σ` (`Dσ_reindex`); and if `O` is stable under setting a variable to `t ∈ [0, 1]` or to `0`, the
iterated integrals agree (`iterInt_reindex`, `Function.update_comp_equiv`). So the terms agree on `O`
(`term_reindex`).
* `reindexCLE`, `single_comp_equiv`, `pd_reindex`, `Dσ_reindex`, `iterInt_reindex`, `term_reindex`. -/

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι'] [Fintype ι] [Fintype ι'] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- **The reindexing `s' ↦ s' ∘ e`** as a continuous linear equivalence. -/
def reindexCLE (e : ι ≃ ι') : (ι' → ℂ) ≃L[ℂ] (ι → ℂ) :=
  (LinearEquiv.funCongrLeft ℂ ℂ e).toContinuousLinearEquiv

lemma reindexCLE_apply (e : ι ≃ ι') (s' : ι' → ℂ) : reindexCLE e s' = s' ∘ e := rfl

lemma single_comp_equiv (e : ι ≃ ι') (a : ι) : (Pi.single (e a) (1 : ℂ) : ι' → ℂ) ∘ e = Pi.single a 1 := by
  funext i
  simp only [Function.comp_apply, Pi.single_apply, e.apply_eq_iff_eq]

/-- **The derivatives along corresponding variables agree** on the open set where the functions agree. -/
lemma pd_reindex (e : ι ≃ ι') (a : ι) {g : (ι → ℂ) → E} {g' : (ι' → ℂ) → E} {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hrel : ∀ s ∈ O, g' (s ∘ e.symm) = g s) : ∀ s ∈ O, pd (e a) g' (s ∘ e.symm) = pd a g s := by
  intro s hs
  set φ := reindexCLE e
  have hφs : φ (s ∘ e.symm) = s := by
    rw [reindexCLE_apply]; funext i; simp
  have hev : g' =ᶠ[𝓝 (s ∘ e.symm)] g ∘ φ := by
    have hopen : IsOpen (φ ⁻¹' O) := hO.preimage φ.continuous
    have hmem : s ∘ e.symm ∈ φ ⁻¹' O := by rw [Set.mem_preimage, hφs]; exact hs
    filter_upwards [hopen.mem_nhds hmem] with s' hs'
    have e1 : (φ s') ∘ e.symm = s' := by rw [reindexCLE_apply]; funext i; simp
    rw [Function.comp_apply, ← hrel _ hs', e1]
  unfold pd
  rw [hev.fderiv_eq, φ.comp_right_fderiv, ContinuousLinearMap.comp_apply, hφs]
  show fderiv ℂ g s (φ (Pi.single (e a) 1)) = fderiv ℂ g s (Pi.single a 1)
  rw [reindexCLE_apply, single_comp_equiv]

lemma mem_map_equiv_iff (e : ι ≃ ι') (σ : Finset ι) (a : ι) : e a ∈ σ.map e.toEmbedding ↔ a ∈ σ := by
  rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-- **The derivatives `D_σ` agree** on the open set where the functions agree. -/
lemma Dσ_reindex (e : ι ≃ ι') {O : Set (ι → ℂ)} (hO : IsOpen O) (σ : Finset ι) :
    ∀ (l : List ι) (g : (ι → ℂ) → E) (g' : (ι' → ℂ) → E), (∀ s ∈ O, g' (s ∘ e.symm) = g s) →
      ∀ s ∈ O, Dσ (l.map e) (σ.map e.toEmbedding) g' (s ∘ e.symm) = Dσ l σ g s
  | [], g, g', hrel, s, hs => hrel s hs
  | a :: l, g, g', hrel, s, hs => by
    simp only [List.map_cons, Dσ]
    by_cases ha : a ∈ σ
    · rw [if_pos ((mem_map_equiv_iff e σ a).2 ha), if_pos ha]
      exact Dσ_reindex e hO σ l (pd a g) (pd (e a) g') (pd_reindex e a hO hrel) s hs
    · rw [if_neg (fun h => ha ((mem_map_equiv_iff e σ a).1 h)), if_neg ha]
      exact Dσ_reindex e hO σ l g g' hrel s hs

/-- **The iterated integrals agree** on an open set stable under setting a variable to `t ∈ [0, 1]` or to `0`. -/
lemma iterInt_reindex (e : ι ≃ ι') {O : Set (ι → ℂ)}
    (hupd : ∀ s ∈ O, ∀ (a : ι) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → Function.update s a (t : ℂ) ∈ O)
    (hupd0 : ∀ s ∈ O, ∀ a : ι, Function.update s a (0 : ℂ) ∈ O) (σ : Finset ι) :
    ∀ (l : List ι) (F : (ι → ℂ) → E) (F' : (ι' → ℂ) → E), (∀ s ∈ O, F' (s ∘ e.symm) = F s) →
      ∀ s ∈ O, iterInt (l.map e) (σ.map e.toEmbedding) F' (s ∘ e.symm) = iterInt l σ F s
  | [], F, F', hrel, s, hs => hrel s hs
  | a :: l, F, F', hrel, s, hs => by
    have hup : ∀ z : ℂ, Function.update (s ∘ e.symm) (e a) z = Function.update s a z ∘ e.symm := fun z => by
      rw [Function.update_comp_equiv s e.symm a z, Equiv.symm_symm]
    simp only [List.map_cons, iterInt]
    by_cases ha : a ∈ σ
    · rw [if_pos ((mem_map_equiv_iff e σ a).2 ha), if_pos ha]
      refine intervalIntegral.integral_congr fun t ht => ?_
      show iterInt (l.map e) (σ.map e.toEmbedding) F' (Function.update (s ∘ e.symm) (e a) (t : ℂ)) =
        iterInt l σ F (Function.update s a (t : ℂ))
      rw [hup]
      exact iterInt_reindex e hupd hupd0 σ l F F' hrel _ (hupd s hs a t ht)
    · rw [if_neg (fun h => ha ((mem_map_equiv_iff e σ a).1 h)), if_neg ha, hup]
      exact iterInt_reindex e hupd hupd0 σ l F F' hrel _ (hupd0 s hs a)

/-- **The terms of the expansion agree under the reindexing** (see the module documentation). -/
theorem term_reindex (e : ι ≃ ι') {O : Set (ι → ℂ)} (hO : IsOpen O)
    (hupd : ∀ s ∈ O, ∀ (a : ι) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → Function.update s a (t : ℂ) ∈ O)
    (hupd0 : ∀ s ∈ O, ∀ a : ι, Function.update s a (0 : ℂ) ∈ O) (l : List ι) (σ : Finset ι)
    {g : (ι → ℂ) → E} {g' : (ι' → ℂ) → E} (hrel : ∀ s ∈ O, g' (s ∘ e.symm) = g s) {s : ι → ℂ} (hs : s ∈ O) :
    term (l.map e) (σ.map e.toEmbedding) g' (s ∘ e.symm) = term l σ g s := by
  unfold term
  exact iterInt_reindex e hupd hupd0 σ l (Dσ l σ g) (Dσ (l.map e) (σ.map e.toEmbedding) g')
    (Dσ_reindex e hO σ l g g' hrel) s hs

end ParamExp
end CoreLean
