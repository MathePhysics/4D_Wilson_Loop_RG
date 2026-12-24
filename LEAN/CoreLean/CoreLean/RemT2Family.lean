module

public import CoreLean.RemainderTaylor
public import CoreLean.PairDirichletQuadraticAnalytic
public import CoreLean.RemSumLocal
public import CoreLean.RemT2Sub

@[expose] public section

/-! # The Taylor polynomial of a holomorphic family

`lem:remainder-local`(ii): the functions `f − T₂f` are holomorphic in the quadruple and in `A`. For a function
`F(w, A)` jointly holomorphic at `(w₀, 0)`, `T₂(F(w, ·))(A) = F(w, 0) + D_AF(w, 0)A + ½D_A²F(w, 0)(A, A)` is jointly
holomorphic at every `(w₀, A₀)`: the coefficients are partial derivatives in `A` of a jointly holomorphic map
(`partial_fderiv_joint_analyticAt`), holomorphic in `w`, and the polynomial is holomorphic in `A`.
* `T2_family_analyticAt`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RemainderLocal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

omit [DecidableEq ι] [CompleteSpace E] in
/-- **`T₂` of a jointly holomorphic family is jointly holomorphic.** -/
theorem T2_family_analyticAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] (F : W → (ι → E) → ℂ) {w₀ : W}
    (hF : AnalyticAt ℂ (fun q : W × (ι → E) => F q.1 q.2) (w₀, 0)) (A₀ : ι → E) :
    AnalyticAt ℂ (fun q : W × (ι → E) => T2 (F q.1) q.2) (w₀, A₀) := by
  -- the first and second partial derivatives in `A`
  have h1 := WalkLocal.partial_fderiv_joint_analyticAt hF
  have h2 := WalkLocal.partial_fderiv_joint_analyticAt h1
  have hin : AnalyticAt ℂ (fun q : W × (ι → E) => (q.1, (0 : ι → E))) (w₀, A₀) :=
    analyticAt_fst.prod analyticAt_const
  have c0 : AnalyticAt ℂ (fun q : W × (ι → E) => F q.1 0) (w₀, A₀) :=
    AnalyticAt.comp_of_eq (g := fun q : W × (ι → E) => F q.1 q.2) hF hin rfl
  have c1 : AnalyticAt ℂ (fun q : W × (ι → E) => fderiv ℂ (F q.1) 0) (w₀, A₀) :=
    AnalyticAt.comp_of_eq (g := fun q : W × (ι → E) => fderiv ℂ (fun b => F q.1 b) q.2) h1 hin rfl
  have c2 : AnalyticAt ℂ (fun q : W × (ι → E) => fderiv ℂ (fderiv ℂ (F q.1)) 0) (w₀, A₀) :=
    AnalyticAt.comp_of_eq (g := fun q : W × (ι → E) =>
      fderiv ℂ (fun b => fderiv ℂ (fun b' => F q.1 b') b) q.2) h2 hin rfl
  unfold T2
  exact (c0.add (c1.clm_apply analyticAt_snd)).add
    (analyticAt_const.mul ((c2.clm_apply analyticAt_snd).clm_apply analyticAt_snd))


/-- **`𝐕_g(Y)` of a family is jointly holomorphic** at `(w₀, A₀)` if every cube term and every block term with the union
`Y` is jointly holomorphic at `(w₀, A₀)` and at `(w₀, 0)` (the latter for `T₂`). -/
theorem Vg_family_analyticAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {α κ π : Type*} [DecidableEq α]
    (g : ℂ) (K : Finset κ) (Yc : κ → Finset α) (t : W → κ → Finset α → (ι → E) → ℂ) (Py : Finset π)
    (Yy : π → Finset α) (Gy : W → π → (ι → E) → ℂ) (Y : Finset α) (w₀ : W) (A₀ : ι → E)
    (ht : ∀ k ∈ K.filter (fun k => Yc k ⊆ Y),
      AnalyticAt ℂ (fun q : W × (ι → E) => t q.1 k (Y \ Yc k) q.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun q : W × (ι → E) => t q.1 k (Y \ Yc k) q.2) (w₀, 0))
    (hG : ∀ y ∈ Py.filter (fun y => Yy y = Y),
      AnalyticAt ℂ (fun q : W × (ι → E) => Gy q.1 y q.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun q : W × (ι → E) => Gy q.1 y q.2) (w₀, 0)) :
    AnalyticAt ℂ (fun q : W × (ι → E) => Vg g K Yc (t q.1) Py Yy (Gy q.1) Y q.2) (w₀, A₀) := by
  unfold Vg
  refine analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun k hk => ?_).add
    (Finset.analyticAt_fun_sum _ fun y hy => ?_))
  · exact (ht k hk).1.sub (T2_family_analyticAt (fun w => t w k (Y \ Yc k)) (ht k hk).2 A₀)
  · exact (hG y hy).1.sub (T2_family_analyticAt (fun w => Gy w y) (hG y hy).2 A₀)

/-- **`𝐕_J(Y)` of a family is jointly holomorphic** if its terms with the union `Y` are. -/
theorem VJ_family_analyticAt {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] {α ρ : Type*} [DecidableEq α]
    (R : Finset ρ) (Yr : ρ → Finset α) (Jr : W → ρ → (ι → E) → ℂ) (Y : Finset α) (w₀ : W) (A₀ : ι → E)
    (hJ : ∀ r ∈ R.filter (fun r => Yr r = Y), AnalyticAt ℂ (fun q : W × (ι → E) => Jr q.1 r q.2) (w₀, A₀)) :
    AnalyticAt ℂ (fun q : W × (ι → E) => VJ R Yr (Jr q.1) Y q.2) (w₀, A₀) := by
  unfold VJ
  exact Finset.analyticAt_fun_sum _ fun r hr => hJ r hr


/-- **`T₂f` reads `A` through `P` if `f` does**: for a continuous linear `P` with `f(PA) = f(A)` and `f` twice
differentiable at `0`, `T₂f(A) = f(0) + Df(0)(PA) + ½D²f(0)(PA, PA)`. -/
theorem T2_of_proj (P : (ι → E) →L[ℂ] (ι → E)) {f : (ι → E) → ℂ} (hf : ContDiffAt ℂ 2 f 0)
    (hfP : ∀ A, f (P A) = f A) (A : ι → E) :
    T2 f A = f 0 + fderiv ℂ f 0 (P A) + 1 / 2 * fderiv ℂ (fderiv ℂ f) 0 (P A) (P A) := by
  have e : f = f ∘ P := funext fun A => (hfP A).symm
  have hd : DifferentiableAt ℂ f (P 0) := by
    rw [map_zero]; exact hf.differentiableAt (by norm_num)
  have h1 : fderiv ℂ (f ∘ P) 0 = (fderiv ℂ f (P 0)).comp P := by
    rw [fderiv_comp 0 hd P.differentiableAt, ContinuousLinearMap.fderiv]
  have h2 := RemainderLocal.fderiv2_comp_clm P hf A A
  calc T2 f A = T2 (f ∘ P) A := by rw [← e]
    _ = f 0 + fderiv ℂ f 0 (P A) + 1 / 2 * fderiv ℂ (fderiv ℂ f) 0 (P A) (P A) := by
      unfold T2
      rw [h1, h2, ContinuousLinearMap.comp_apply, map_zero]
      simp only [Function.comp_apply, map_zero]

/-- **`T₂f` is local where `f` is**: `T₂f(A) = T₂f(A')` if `PA = PA'`. -/
theorem T2_local (P : (ι → E) →L[ℂ] (ι → E)) {f : (ι → E) → ℂ} (hf : ContDiffAt ℂ 2 f 0)
    (hfP : ∀ A, f (P A) = f A) {A A' : ι → E} (hAA : P A = P A') : T2 f A = T2 f A' := by
  rw [T2_of_proj P hf hfP, T2_of_proj P hf hfP, hAA]

end RemainderLocal
end CoreLean
