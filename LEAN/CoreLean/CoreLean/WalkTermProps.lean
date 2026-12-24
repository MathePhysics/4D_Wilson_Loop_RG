/-
`thm:walks`(iii) of BALABAN_CORE.tex, the second and third sentences ("Each `G'_ω` is a holomorphic function of the
configuration which depends only on its values on the bonds of `□̃₀⁵ ∪ ⋯ ∪ □̃_n⁵`, and it is covariant under gauge
transformations as `G'` is"), in abstract form for a product of factors depending on a configuration:

* `prod_local`: if each factor depends only on the configuration on a set `S_i`, the product depends only on the configuration
  on `⋃S_i`;
* `prod_covariant`: if each factor transforms as `F_i(c^u) = uF_i(c)u^{-1}`, so does the product;
* `prod_analytic`: if each factor is analytic in a parameter, so is the product (the local operators `G'_□` are inverses of
  analytic families, `analyticAt_inverse_comp`, and `K'(h_□)` is a polynomial in the entries of the configuration).
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

noncomputable section

namespace CoreLean
namespace WalkTermProps

section Local

variable {B C R : Type*} [Monoid R]

/-- **Locality of a product of factors.** -/
theorem prod_local (F : List ((B → C) → R)) (S : ((B → C) → R) → Set B)
    (hF : ∀ f ∈ F, ∀ c c' : B → C, (∀ b ∈ S f, c b = c' b) → f c = f c') (c c' : B → C)
    (h : ∀ f ∈ F, ∀ b ∈ S f, c b = c' b) : (F.map fun f => f c).prod = (F.map fun f => f c').prod := by
  induction F with
  | nil => rfl
  | cons f F ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hF f (List.mem_cons_self) c c' (h f List.mem_cons_self),
      ih (fun g hg => hF g (List.mem_cons_of_mem _ hg)) (fun g hg => h g (List.mem_cons_of_mem _ hg))]

end Local

section Cov

variable {P R : Type*} [Monoid R]

/-- **Covariance of a product of factors.** -/
theorem prod_covariant (F : List (P → R)) (act : P → P) (u : Rˣ)
    (hF : ∀ f ∈ F, ∀ c, f (act c) = (u : R) * f c * (u⁻¹ : Rˣ)) (c : P) :
    (F.map fun f => f (act c)).prod = (u : R) * (F.map fun f => f c).prod * (u⁻¹ : Rˣ) := by
  induction F with
  | nil => simp
  | cons f F ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [hF f List.mem_cons_self c, ih fun g hg => hF g (List.mem_cons_of_mem _ hg)]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

end Cov

section Analytic

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A]

/-- **Analyticity of a product of factors.** -/
theorem prod_analytic (F : List (E → A)) (x : E) (hF : ∀ f ∈ F, AnalyticAt 𝕜 f x) :
    AnalyticAt 𝕜 (fun y => (F.map fun f => f y).prod) x := by
  induction F with
  | nil => simpa using analyticAt_const
  | cons f F ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hF f List.mem_cons_self).mul (ih fun g hg => hF g (List.mem_cons_of_mem _ hg))

end Analytic

end WalkTermProps
end CoreLean

end
