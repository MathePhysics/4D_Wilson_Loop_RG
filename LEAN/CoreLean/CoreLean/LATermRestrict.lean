module

public import CoreLean.LATermReindex

@[expose] public section

/-! # The terms of the parameter expansion of a function of the parameters on `σ`

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps. The term of the parameter expansion at `σ` sets
the variables outside `σ` to `0` and differentiates along those of `σ` only. For a function of the parameters on `σ`
only, `g = h ∘ ρ` with the restriction `ρ s = s|_σ` (`restrSig`), the term is the term of `h` on the parameters of `σ`,
over the list of the variables of `σ` in the order of `l` (`listS`): the derivatives `D_σ` correspond where `h` is
analytic (`pd_restrict`, the chain rule for the continuous linear map `ρ`; `Dσ_congr_nhds`, `Dσ_restrict`), and the
iterated integrals correspond on a set of parameters stable under setting a variable of `σ` to `t ∈ [0, 1]`
(`iterInt_restrict`: setting a variable outside `σ` to `0` does not change `ρ s`). So `term_restrict`.
* `restrSig`, `listS`, `Dσ_congr_nhds`, `pd_restrict`, `Dσ_restrict`, `iterInt_restrict`, `term_restrict`. -/

open MeasureTheory Set Filter Topology
open scoped Interval

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The restriction of the parameters to `σ`.** -/
def restrSig (σ : Finset ι) : (ι → ℂ) →L[ℂ] (σ → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i.1

lemma restrSig_apply (σ : Finset ι) (s : ι → ℂ) (i : σ) : restrSig σ s i = s i.1 := rfl

/-- **The variables of `σ` in the order of `l`.** -/
def listS (σ : Finset ι) (l : List ι) : List σ :=
  l.filterMap fun i => if hi : i ∈ σ then some ⟨i, hi⟩ else none

lemma listS_cons_mem (σ : Finset ι) {a : ι} (ha : a ∈ σ) (l : List ι) :
    listS σ (a :: l) = ⟨a, ha⟩ :: listS σ l := by
  simp [listS, ha]

lemma listS_cons_nmem (σ : Finset ι) {a : ι} (ha : a ∉ σ) (l : List ι) : listS σ (a :: l) = listS σ l := by
  simp [listS, ha]

lemma restrSig_single (σ : Finset ι) {a : ι} (ha : a ∈ σ) :
    restrSig σ (Pi.single a (1 : ℂ)) = Pi.single (⟨a, ha⟩ : σ) 1 := by
  funext i
  rw [restrSig_apply]
  by_cases hi : i.1 = a
  · have : i = ⟨a, ha⟩ := Subtype.ext hi
    subst this; simp
  · have : i ≠ ⟨a, ha⟩ := fun h => hi (congrArg Subtype.val h)
    simp [Pi.single_apply, hi, this]

lemma restrSig_update_mem (σ : Finset ι) {a : ι} (ha : a ∈ σ) (s : ι → ℂ) (z : ℂ) :
    restrSig σ (Function.update s a z) = Function.update (restrSig σ s) ⟨a, ha⟩ z := by
  funext i
  rw [restrSig_apply]
  by_cases hi : i.1 = a
  · have : i = ⟨a, ha⟩ := Subtype.ext hi
    subst this; simp
  · have : i ≠ ⟨a, ha⟩ := fun h => hi (congrArg Subtype.val h)
    rw [Function.update_of_ne hi, Function.update_of_ne this, restrSig_apply]

lemma restrSig_update_nmem (σ : Finset ι) {a : ι} (ha : a ∉ σ) (s : ι → ℂ) (z : ℂ) :
    restrSig σ (Function.update s a z) = restrSig σ s := by
  funext i
  have hne : (i : ι) ≠ a := fun h => ha (h ▸ i.2)
  rw [restrSig_apply, restrSig_apply, Function.update_of_ne hne]

/-- **`D_σ` depends on the germ of the function.** -/
lemma Dσ_congr_nhds {κ : Type*} [DecidableEq κ] (τ : Finset κ) :
    ∀ (l : List κ) {g₁ g₂ : (κ → ℂ) → E} {s : κ → ℂ}, g₁ =ᶠ[𝓝 s] g₂ → Dσ l τ g₁ =ᶠ[𝓝 s] Dσ l τ g₂
  | [], _, _, _, h => h
  | a :: l, g₁, g₂, s, h => by
    simp only [Dσ]
    split_ifs
    · refine Dσ_congr_nhds τ l ?_
      have hf := h.fderiv (𝕜 := ℂ)
      filter_upwards [hf] with x hx
      unfold pd
      rw [hx]
    · exact Dσ_congr_nhds τ l h

/-- **The derivative of a function of the parameters on `σ`** along a variable of `σ`. -/
lemma pd_restrict (σ : Finset ι) {a : ι} (ha : a ∈ σ) {h : (σ → ℂ) → E} {s : ι → ℂ}
    (hh : DifferentiableAt ℂ h (restrSig σ s)) :
    pd a (h ∘ restrSig σ) s = pd ⟨a, ha⟩ h (restrSig σ s) := by
  unfold pd
  rw [fderiv_comp s hh (restrSig σ).differentiableAt, (restrSig σ).fderiv, ContinuousLinearMap.comp_apply,
    restrSig_single σ ha]

/-- **The derivatives `D_σ` of a function of the parameters on `σ`** at the points where it is analytic. -/
lemma Dσ_restrict [CompleteSpace E] (σ : Finset ι) {O : Set (σ → ℂ)} (hO : IsOpen O) :
    ∀ (l : List ι) (h : (σ → ℂ) → E), (∀ v ∈ O, AnalyticAt ℂ h v) →
      ∀ s : ι → ℂ, restrSig σ s ∈ O → Dσ l σ (h ∘ restrSig σ) s = Dσ (listS σ l) Finset.univ h (restrSig σ s)
  | [], h, _, s, _ => rfl
  | a :: l, h, han, s, hs => by
    by_cases ha : a ∈ σ
    · rw [listS_cons_mem σ ha]
      simp only [Dσ, if_pos ha, Finset.mem_univ, if_true]
      -- the derivative of `h ∘ ρ` along `a` is that of `h` along `⟨a, _⟩`, near `s`
      have hev : pd a (h ∘ restrSig σ) =ᶠ[𝓝 s] pd ⟨a, ha⟩ h ∘ restrSig σ := by
        have hopen : IsOpen (restrSig σ ⁻¹' O) := hO.preimage (restrSig σ).continuous
        filter_upwards [hopen.mem_nhds hs] with x hx
        exact pd_restrict σ ha (han _ hx).differentiableAt
      rw [(Dσ_congr_nhds σ l hev).eq_of_nhds]
      exact Dσ_restrict σ hO l (pd ⟨a, ha⟩ h) (fun v hv => analyticAt_pd (han v hv)) s hs
    · rw [listS_cons_nmem σ ha]
      simp only [Dσ, if_neg ha]
      exact Dσ_restrict σ hO l h han s hs

/-- **The iterated integrals of a function of the parameters on `σ`** on a set stable under setting a variable of `σ`
to `t ∈ [0, 1]`. -/
lemma iterInt_restrict (σ : Finset ι) {O : Set (σ → ℂ)}
    (hupd : ∀ v ∈ O, ∀ (i : σ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → Function.update v i (t : ℂ) ∈ O) :
    ∀ (l : List ι) (F : (ι → ℂ) → E) (F' : (σ → ℂ) → E), (∀ s, restrSig σ s ∈ O → F s = F' (restrSig σ s)) →
      ∀ s : ι → ℂ, restrSig σ s ∈ O → iterInt l σ F s = iterInt (listS σ l) Finset.univ F' (restrSig σ s)
  | [], F, F', hrel, s, hs => hrel s hs
  | a :: l, F, F', hrel, s, hs => by
    by_cases ha : a ∈ σ
    · rw [listS_cons_mem σ ha]
      simp only [iterInt, if_pos ha, Finset.mem_univ, if_true]
      refine intervalIntegral.integral_congr fun t ht => ?_
      show iterInt l σ F (Function.update s a (t : ℂ)) =
        iterInt (listS σ l) Finset.univ F' (Function.update (restrSig σ s) ⟨a, ha⟩ (t : ℂ))
      rw [← restrSig_update_mem σ ha]
      exact iterInt_restrict σ hupd l F F' hrel _ (by rw [restrSig_update_mem σ ha]; exact hupd _ hs _ t ht)
    · rw [listS_cons_nmem σ ha]
      simp only [iterInt, if_neg ha]
      rw [← restrSig_update_nmem σ ha s 0]
      exact iterInt_restrict σ hupd l F F' hrel _ (by rw [restrSig_update_nmem σ ha]; exact hs)

/-- **The term of a function of the parameters on `σ`** is the term of the function on the parameters of `σ`. -/
theorem term_restrict [CompleteSpace E] (σ : Finset ι) {O : Set (σ → ℂ)} (hO : IsOpen O)
    (hupd : ∀ v ∈ O, ∀ (i : σ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 → Function.update v i (t : ℂ) ∈ O)
    (l : List ι) {h : (σ → ℂ) → E} (han : ∀ v ∈ O, AnalyticAt ℂ h v) {s : ι → ℂ} (hs : restrSig σ s ∈ O) :
    term l σ (h ∘ restrSig σ) s = term (listS σ l) Finset.univ h (restrSig σ s) := by
  unfold term
  exact iterInt_restrict σ hupd l _ _ (fun s' hs' => Dσ_restrict σ hO l h han s' hs') s hs

end ParamExp
end CoreLean
