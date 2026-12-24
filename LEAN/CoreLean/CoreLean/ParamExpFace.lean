module

public import CoreLean.GridU17
public import CoreLean.PermCov

@[expose] public section

/-! # The terms of the parameter expansion on the faces of the polydisc

The terms `f_σ` of `lem:parameter-expansion` are defined by iterated derivatives and integrals in the order of a list
of the variables. On the face `{s | s = 0 off σ}` the function `f ∘ 1_σ` agrees with `f`, so that its terms with
`σ' ⊆ σ` are those of `f` (`term_restr`), and its terms with `σ' ⊄ σ` vanish (`term_eq_zero`); its expansion at the
point `1` is therefore `f(1_σ) = Σ_{σ' ⊆ σ} f_{σ'}` (`face_expansion`). These identities determine the terms from the
values `f(1_σ)` by induction over `#σ` (`terms_unique`), whatever the order of the variables: two functions whose values
at the corners correspond under a bijection of the variables have corresponding terms.
* `restr`, `iterInt_congr_pts`, `term_restr`, `face_expansion`, `terms_unique`. -/

open MeasureTheory Set Metric
open scoped Interval

noncomputable section

namespace CoreLean
namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The point `s1_σ`, vanishing off `σ`. -/
def restr (σ : Finset ι) (s : ι → ℂ) : ι → ℂ := fun i => if i ∈ σ then s i else 0

/-- `s ↦ s1_σ` as a continuous linear map. -/
def restrL [Fintype ι] (σ : Finset ι) : (ι → ℂ) →L[ℂ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := restr σ
      map_add' := fun s t => by funext i; simp only [restr, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c s => by funext i; simp only [restr, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }

lemma restrL_apply [Fintype ι] (σ : Finset ι) (s : ι → ℂ) : restrL σ s = restr σ s := rfl

/-- The iterated integral only sees the function at the points with coordinates of modulus at most `1` which vanish
off `σ`. -/
lemma iterInt_congr_pts (l : List ι) (σ : Finset ι) {F₁ F₂ : (ι → ℂ) → E}
    (hF : ∀ q : ι → ℂ, (∀ i, ‖q i‖ ≤ 1) → (∀ i ∉ σ, q i = 0) → F₁ q = F₂ q) (s : ι → ℂ)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) (hs0 : ∀ i ∉ σ, s i = 0) : iterInt l σ F₁ s = iterInt l σ F₂ s := by
  induction l generalizing s with
  | nil => exact hF s hs1 hs0
  | cons a l ih =>
    by_cases ha : a ∈ σ
    · simp only [iterInt, ha, if_true]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le zero_le_one] at ht
      refine ih _ (fun i => ?_) (fun i hi => ?_)
      · by_cases h : i = a
        · subst h; simp only [Function.update_self, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg ht.1]; exact ht.2
        · rw [Function.update_of_ne h]; exact hs1 i
      · have : i ≠ a := fun h => hi (h ▸ ha)
        rw [Function.update_of_ne this]; exact hs0 i hi
    · simp only [iterInt, ha, if_false]
      refine ih _ (fun i => ?_) (fun i hi => ?_)
      · by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hs1 i
      · by_cases h : i = a
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hs0 i hi

/-- **The terms of `f ∘ 1_σ` with `σ' ⊆ σ` are those of `f`**, `f` analytic on a polydisc of radius `R > 1`. -/
theorem term_restr [Fintype ι] [CompleteSpace E] (l : List ι) {σ σ' : Finset ι} (hσ : σ' ⊆ σ) {R : ℝ} (hR : 1 < R)
    (f : (ι → ℂ) → E) (hf : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f p) :
    term l σ' (fun s => f (restr σ s)) 0 = term l σ' f 0 := by
  set O : Set (ι → ℂ) := Set.pi univ fun _ => ball (0 : ℂ) R
  have hO : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_ball
  have hOP : O ⊆ Poly (fun _ => R) := fun p hp i => by
    have := hp i (mem_univ _); rw [mem_ball_zero_iff] at this; exact this.le
  have hrO : ∀ p ∈ O, restr σ p ∈ O := fun p hp i _ => by
    simp only [restr]
    split_ifs
    · exact hp i (mem_univ _)
    · simp; linarith
  have ha₁ : ∀ p ∈ O, AnalyticAt ℂ (fun s => f (restr σ s)) p := fun p hp => by
    exact (hf _ (hOP (hrO p hp))).comp ((restrL σ).analyticAt p)
  have ha₂ : ∀ p ∈ O, AnalyticAt ℂ f p := fun p hp => hf p (hOP hp)
  have heq : ∀ p ∈ O, (∀ i ∉ σ', p i = 0) → f (restr σ p) = f p := fun p _ hp => by
    congr 1
    funext i
    simp only [restr]
    split_ifs with h
    · rfl
    · exact (hp i fun h' => h (hσ h')).symm
  have hD := Dσ_congr_on l hO ha₁ ha₂ heq
  unfold term
  refine iterInt_congr_pts l σ' (fun q hq1 hq0 => hD q (fun i _ => ?_) hq0) 0 (fun i => by simp) (fun i _ => rfl)
  rw [mem_ball_zero_iff]
  exact lt_of_le_of_lt (hq1 i) hR

/-- **`f(1_σ) = Σ_{σ' ⊆ σ} f_{σ'}`** for `f` analytic on a polydisc of radius `R > 1`, the list containing every
variable once. -/
theorem face_expansion [Fintype ι] [CompleteSpace E] (l : List ι) (hl : l.Nodup) (hlu : ∀ i, i ∈ l) {R : ℝ}
    (hR : 1 < R) (f : (ι → ℂ) → E) (hf : ∀ p ∈ Poly (fun _ => R), AnalyticAt ℂ f p) (σ : Finset ι) :
    f (restr σ fun _ => 1) = ∑ σ' ∈ σ.powerset, term l σ' f 0 := by
  have hrP : ∀ p ∈ Poly (fun _ : ι => R), restr σ p ∈ Poly (fun _ : ι => R) := fun p hp i => by
    simp only [restr]; split_ifs
    · exact hp i
    · simp; linarith
  have hg : ∀ p ∈ Poly (fun _ : ι => R), AnalyticAt ℂ (fun s => f (restr σ s)) p := fun p hp =>
    (hf _ (hrP p hp)).comp ((restrL σ).analyticAt p)
  have h0 : (0 : ι → ℂ) ∈ Poly (fun _ : ι => R) := fun i => by simp; linarith
  have hexp := expansion l hl (fun _ _ => hR.le) (fun s => f (restr σ s)) hg 0 h0
  have hset : setOne l (0 : ι → ℂ) = fun _ => 1 := by funext i; simp [setOne, hlu i]
  have hfin : l.toFinset = Finset.univ := by ext i; simp [hlu i]
  rw [hset, hfin] at hexp
  rw [hexp]
  rw [← Finset.sum_subset (Finset.powerset_mono.2 (Finset.subset_univ σ)) fun σ' _ hσ' => ?_]
  · exact Finset.sum_congr rfl fun σ' hσ' => term_restr l (Finset.mem_powerset.1 hσ') hR f hf
  · -- a term with a variable outside `σ` vanishes
    rw [Finset.mem_powerset] at hσ'
    obtain ⟨Δ, hΔσ', hΔσ⟩ := Finset.not_subset.1 hσ'
    refine term_eq_zero l (by rw [hfin]; exact Finset.subset_univ _) hR _ hg hΔσ' fun p _ _ => ?_
    congr 1
    funext i
    simp only [restr]
    split_ifs with h
    · rw [Function.update_of_ne (show i ≠ Δ by rintro rfl; exact hΔσ h)]
    · rfl

/-- **The terms are determined by the values at the corners**: if two families of terms `t`, `t'` expand the
functions `F`, `F'` on every face, and the values correspond under a bijection of the variables, so do the terms. -/
theorem terms_unique {ι' : Type*} [DecidableEq ι'] [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    (t F : Finset ι → E) (t' F' : Finset ι' → E) (hF : ∀ σ, F σ = ∑ σ' ∈ σ.powerset, t σ')
    (hF' : ∀ σ, F' σ = ∑ σ' ∈ σ.powerset, t' σ') (hFF : ∀ σ, F' (σ.map e.toEmbedding) = F σ) :
    ∀ σ, t' (σ.map e.toEmbedding) = t σ := by
  intro σ
  induction σ using Finset.strongInduction with
  | H σ ih =>
    have h1 := hF σ
    have h2 := hF' (σ.map e.toEmbedding)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self σ)] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self (σ.map e.toEmbedding))] at h2
    have hrest : ∑ σ' ∈ σ.powerset.erase σ, t σ' =
        ∑ τ ∈ (σ.map e.toEmbedding).powerset.erase (σ.map e.toEmbedding), t' τ := by
      refine Finset.sum_nbij' (fun σ' => σ'.map e.toEmbedding) (fun τ => τ.map e.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
      · intro σ' hσ'
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hσ' ⊢
        refine ⟨fun h => hσ'.1 ((Finset.map_injective _) h), Finset.map_subset_map.2 hσ'.2⟩
      · intro τ hτ
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hτ ⊢
        have hsub : τ.map e.symm.toEmbedding ⊆ σ := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 (hτ.2 hy)
          simpa using hz
        refine ⟨fun h => hτ.1 ?_, hsub⟩
        ext y
        constructor
        · intro hy
          exact hτ.2 hy
        · intro hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
          rw [← h] at hz
          obtain ⟨w, hw, hwz⟩ := Finset.mem_map.1 hz
          simp only [Equiv.toEmbedding_apply] at hwz
          rw [← hwz]; simpa using hw
      · intro σ' _; ext x; simp
      · intro τ _; ext x; simp
      · intro σ' hσ'
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_powerset] at hσ'
        exact (ih σ' (Finset.ssubset_iff_subset_ne.2 ⟨hσ'.2, hσ'.1⟩)).symm
    rw [hFF] at h2
    rw [← hrest] at h2
    have := h1.symm.trans h2
    exact (add_right_cancel this).symm

end ParamExp
end CoreLean
