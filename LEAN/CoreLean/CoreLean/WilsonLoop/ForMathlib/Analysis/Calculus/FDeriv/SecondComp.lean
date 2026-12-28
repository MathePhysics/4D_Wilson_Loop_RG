module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Second derivatives of compositions and applications

Consequences of the chain rule of the second order `fderiv_fderiv_comp_apply`: the second
derivative of `y ↦ Φ y (a y)` and of `y ↦ (Γ y).comp (Φ y)` for `Φ`, `Γ` valued in continuous
linear maps (the Leibniz rules of the second order), and of the composites of a function with a
continuous linear map on either side.

Its main application is the second derivative at `0` of `B ↦ H(B, g B)`, for a function
`H` on a product which vanishes on the slice `X × {0}` and a function `g` with `g 0 = 0`: it is
the second derivative of the sum of the *vertex* `B ↦ ∂₂H(B, 0)[g'(0) B]`, the *loop*
`B ↦ ½ ∂₂²H(0, 0)[g'(0) B, g'(0) B]` and the *drift* `B ↦ ∂₂H(0, 0)[g B]`
(`fderiv_fderiv_comp_prodMk_of_apply_zero`).  This is the expansion of the second order of
Supplement `S-prop:current-terms`(c): `⟨j₁, Θ₁ B⟩ + ½ 𝓕_{jj}[j₁, j₁] + ⟨j₂, Θ(1)⟩`.

## Main statements

* `fderiv_fderiv_clm_apply_apply`: the second-order Leibniz rule for `y ↦ Φ y (a y)`.
* `fderiv_fderiv_clm_comp_apply`: the second-order Leibniz rule for `y ↦ (Γ y).comp (Φ y)`.
* `fderiv_fderiv_add`, `fderiv_fderiv_sum`: the second derivative of a sum.
* `ContinuousLinearMap.fderiv_comp_left_apply`: `D(L ∘ f) = L ∘ Df`, on a vector.
* `ContinuousLinearMap.fderiv_fderiv_comp_left_apply`,
  `ContinuousLinearMap.fderiv_fderiv_comp_right_apply`: `D²(L ∘ f) = L ∘ D²f` and
  `D²(g ∘ L)(x)[u, v] = D²g(L x)[L u, L v]`; `ContinuousLinearMap.fderiv_fderiv_comp_left`,
  `ContinuousLinearMap.norm_fderiv_fderiv_comp_left_le`: the first as bilinear maps, and
  `‖D²(L ∘ f)‖ ≤ ‖L‖ ‖D²f‖`.
* `fderiv_fderiv_comp_prodMk_of_apply_zero`: the vertex, the loop and the drift;
  `contDiffAt_vertex_add_loop_add_drift`, `fderiv_fderiv_comp_prodMk_eq_of_apply_zero`: their sum
  is of class `C²` at `0`, with the second derivative of `B ↦ H(B, g B)`.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The second-order Leibniz rule for the application of continuous linear maps**: for
`Φ : E → F →L[𝕜] G` and `a : E → F` of class `C²` at `x`, the second derivative of
`y ↦ Φ y (a y)` at `x` is
`D²Φ(x)[u, v](a x) + DΦ(x)[u](Da(x) v) + DΦ(x)[v](Da(x) u) + Φ(x)(D²a(x)[u, v])`. -/
theorem fderiv_fderiv_clm_apply_apply {Φ : E → F →L[𝕜] G} {a : E → F} {x : E}
    (hΦ : ContDiffAt 𝕜 2 Φ x) (ha : ContDiffAt 𝕜 2 a x) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ Φ y (a y)) x u v =
      fderiv 𝕜 (fderiv 𝕜 Φ) x u v (a x) + fderiv 𝕜 Φ x u (fderiv 𝕜 a x v) +
        fderiv 𝕜 Φ x v (fderiv 𝕜 a x u) + Φ x (fderiv 𝕜 (fderiv 𝕜 a) x u v) := by
  have heq : fderiv 𝕜 (fun y ↦ Φ y (a y)) =ᶠ[𝓝 x]
      fun y ↦ (Φ y).comp (fderiv 𝕜 a y) + (fderiv 𝕜 Φ y).flip (a y) := by
    filter_upwards [hΦ.eventually_differentiableAt (by norm_num),
      ha.eventually_differentiableAt (by norm_num)] with y hy hy'
    exact fderiv_clm_apply hy hy'
  have hDΦ : HasFDerivAt (fderiv 𝕜 Φ) (fderiv 𝕜 (fderiv 𝕜 Φ) x) x :=
    (hΦ.differentiableAt_fderiv le_rfl).hasFDerivAt
  have hDa : HasFDerivAt (fderiv 𝕜 a) (fderiv 𝕜 (fderiv 𝕜 a) x) x :=
    (ha.differentiableAt_fderiv le_rfl).hasFDerivAt
  have hflip : HasFDerivAt (fun y ↦ (fderiv 𝕜 Φ y).flip)
      (((ContinuousLinearMap.flipₗᵢ 𝕜 E F G).toContinuousLinearEquiv :
        (E →L[𝕜] F →L[𝕜] G) →L[𝕜] _).comp (fderiv 𝕜 (fderiv 𝕜 Φ) x)) x :=
    (ContinuousLinearMap.flipₗᵢ 𝕜 E F G).toContinuousLinearEquiv.hasFDerivAt.comp x hDΦ
  have h := ((hΦ.differentiableAt (by simp)).hasFDerivAt.clm_comp hDa).fun_add
    (hflip.clm_apply (ha.differentiableAt (by simp)).hasFDerivAt)
  rw [heq.fderiv_eq, h.fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearMap.coe_flipₗᵢ]
  abel

/-- **The second derivative of a sum** of two functions of class `C²` at `x` is the sum of their
second derivatives. -/
theorem fderiv_fderiv_add {f g : E → F} {x : E} (hf : ContDiffAt 𝕜 2 f x)
    (hg : ContDiffAt 𝕜 2 g x) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ f y + g y) x =
      fderiv 𝕜 (fderiv 𝕜 f) x + fderiv 𝕜 (fderiv 𝕜 g) x := by
  have h : fderiv 𝕜 (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ fderiv 𝕜 f y + fderiv 𝕜 g y :=
    ((hf.eventually_differentiableAt (by norm_num)).and
      (hg.eventually_differentiableAt (by norm_num))).mono fun y hy ↦ fderiv_add hy.1 hy.2
  rw [h.fderiv_eq]
  exact fderiv_fun_add (hf.differentiableAt_fderiv le_rfl) (hg.differentiableAt_fderiv le_rfl)

/-- **The second derivative of a finite sum** of functions of class `C²` at `x` is the sum of
their second derivatives: `iteratedFDeriv_fun_sum_apply` in the order `2`. -/
theorem fderiv_fderiv_sum {ι : Type*} (s : Finset ι) {f : ι → E → F} {x : E}
    (hf : ∀ i ∈ s, ContDiffAt 𝕜 2 (f i) x) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, fderiv 𝕜 (fderiv 𝕜 (f i)) x := by
  ext u v
  simpa [iteratedFDeriv_two_apply] using congr($(iteratedFDeriv_fun_sum_apply hf) ![u, v])

/-- The derivative of a continuous linear map applied to a differentiable function, on a vector:
`ContinuousLinearMap.fderiv_comp_left` for the application `y ↦ L (f y)`. -/
theorem ContinuousLinearMap.fderiv_comp_left_apply (L : F →L[𝕜] G) {f : E → F} {x : E}
    (hf : DifferentiableAt 𝕜 f x) (u : E) :
    fderiv 𝕜 (fun y ↦ L (f y)) x u = L (fderiv 𝕜 f x u) :=
  congr($(L.fderiv_comp_left hf) u)

/-- The second derivative of a continuous linear map applied to a function of class `C²`:
`ContinuousLinearMap.iteratedFDeriv_comp_left` in the order `2`. -/
theorem ContinuousLinearMap.fderiv_fderiv_comp_left_apply (L : F →L[𝕜] G) {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ L (f y)) x u v = L (fderiv 𝕜 (fderiv 𝕜 f) x u v) := by
  simpa [iteratedFDeriv_two_apply, Function.comp_def] using
    congr($(L.iteratedFDeriv_comp_left hf le_rfl) ![u, v])

/-- The second derivative of a continuous linear map applied to a function of class `C²`, as a
bilinear map: `D²(L ∘ f)(x) = L ∘ D²f(x)` (`ContinuousLinearMap.fderiv_fderiv_comp_left_apply`). -/
theorem ContinuousLinearMap.fderiv_fderiv_comp_left (L : F →L[𝕜] G) {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ L (f y)) x = compL 𝕜 E F G L ∘L fderiv 𝕜 (fderiv 𝕜 f) x := by
  ext u v
  simpa using L.fderiv_fderiv_comp_left_apply hf u v

/-- `‖D²(L ∘ f)(x)‖ ≤ ‖L‖ ‖D²f(x)‖` for a continuous linear map `L` and a function `f` of class
`C²` at `x` (`ContinuousLinearMap.fderiv_fderiv_comp_left`). -/
theorem ContinuousLinearMap.norm_fderiv_fderiv_comp_left_le (L : F →L[𝕜] G) {f : E → F} {x : E}
    (hf : ContDiffAt 𝕜 2 f x) :
    ‖fderiv 𝕜 (fderiv 𝕜 fun y ↦ L (f y)) x‖ ≤ ‖L‖ * ‖fderiv 𝕜 (fderiv 𝕜 f) x‖ := by
  rw [L.fderiv_fderiv_comp_left hf]
  refine (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (le_opNorm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (norm_compL_le _ _ _ _))

/-- The second derivative of a function of class `C²` composed with a continuous linear map.
Unlike `ContinuousLinearMap.iteratedFDeriv_comp_right`, `g` need only be of class `C²` at `L x`. -/
theorem ContinuousLinearMap.fderiv_fderiv_comp_right_apply (L : E →L[𝕜] F) {g : F → G} {x : E}
    (hg : ContDiffAt 𝕜 2 g (L x)) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ g (L y)) x u v = fderiv 𝕜 (fderiv 𝕜 g) (L x) (L u) (L v) := by
  have h := fderiv_fderiv_comp_apply hg L.contDiff.contDiffAt u v
  have hL : fderiv 𝕜 (⇑L) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  simpa [Function.comp_def, hL] using h

/-- **The second-order Leibniz rule for the composites of families of continuous linear maps**:
for `Φ : E → F →L[𝕜] G` and `Γ : E → G →L[𝕜] H` of class `C²` at `x`, the second derivative of
`y ↦ Γ y ∘ Φ y` at `x` is
`D²Γ(x)[u, v] ∘ Φ x + DΓ(x)[u] ∘ DΦ(x)[v] + DΓ(x)[v] ∘ DΦ(x)[u] + Γ x ∘ D²Φ(x)[u, v]`
(`fderiv_fderiv_clm_apply_apply` for the composition `ContinuousLinearMap.compL`). -/
theorem fderiv_fderiv_clm_comp_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {Γ : E → G →L[𝕜] H} {Φ : E → F →L[𝕜] G} {x : E} (hΓ : ContDiffAt 𝕜 2 Γ x)
    (hΦ : ContDiffAt 𝕜 2 Φ x) (u v : E) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ (Γ y).comp (Φ y)) x u v =
      (fderiv 𝕜 (fderiv 𝕜 Γ) x u v).comp (Φ x) + (fderiv 𝕜 Γ x u).comp (fderiv 𝕜 Φ x v) +
        (fderiv 𝕜 Γ x v).comp (fderiv 𝕜 Φ x u) + (Γ x).comp (fderiv 𝕜 (fderiv 𝕜 Φ) x u v) := by
  set L := compL 𝕜 F G H
  have hLΓ : ContDiffAt 𝕜 2 (fun y ↦ L (Γ y)) x := L.contDiff.contDiffAt.comp x hΓ
  have h1 (w : E) : fderiv 𝕜 (fun y ↦ L (Γ y)) x w = L (fderiv 𝕜 Γ x w) := by
    have hd : HasFDerivAt (fun y ↦ L (Γ y)) (L.comp (fderiv 𝕜 Γ x)) x :=
      L.hasFDerivAt.comp x (hΓ.differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    rfl
  have h := fderiv_fderiv_clm_apply_apply hLΓ hΦ u v
  rw [L.fderiv_fderiv_comp_left_apply hΓ, h1, h1] at h
  exact h

section Slice

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Vertex, loop and drift.** Let `H : E × F → G` be of class `C³` at `0` and vanish on the
slice `E × {0}` near `0`, and let `g : E → F` be of class `C²` at `0` with `g 0 = 0`. Then the
second derivative at `0` of `B ↦ H(B, g B)` is that of the sum of
* the vertex `B ↦ ∂₂H(B, 0)[g'(0) B]`,
* the loop `B ↦ ½ ∂₂²H(0, 0)[g'(0) B, g'(0) B]`, and
* the drift `B ↦ ∂₂H(0, 0)[g B]`.

The second derivatives are taken separately, so the three functions need not be of class `C²`
for the statement to make sense; they are, under the hypotheses.

The identity holds for `H` of class `C²`; the class `C³` is for the proof, which computes the
second derivative of the vertex by the Leibniz rule `fderiv_fderiv_clm_apply_apply` and so needs
`B ↦ DH(B, 0)` of class `C²`.  In the applications `H` is analytic. -/
theorem fderiv_fderiv_comp_prodMk_of_apply_zero {H : E × F → G} {g : E → F}
    (hH : ContDiffAt 𝕜 3 H 0) (hH0 : ∀ᶠ B in 𝓝 0, H (B, 0) = 0) (hg : ContDiffAt 𝕜 2 g 0)
    (hg0 : g 0 = 0) :
    fderiv 𝕜 (fderiv 𝕜 fun B ↦ H (B, g B)) 0 =
      fderiv 𝕜 (fderiv 𝕜 fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (fderiv 𝕜 g 0 B)) 0 +
        fderiv 𝕜 (fderiv 𝕜 fun B ↦ (2 : 𝕜)⁻¹ •
          fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (fderiv 𝕜 g 0 B) (fderiv 𝕜 g 0 B)) 0 +
        fderiv 𝕜 (fderiv 𝕜 fun B ↦ fderiv 𝕜 (fun c ↦ H (0, c)) 0 (g B)) 0 := by
  set L := fderiv 𝕜 g 0
  set D1 := fderiv 𝕜 H 0
  set D2 := fderiv 𝕜 (fderiv 𝕜 H) 0
  have hH2 : ContDiffAt 𝕜 2 H 0 := hH.of_le (by norm_num)
  have hsymm : IsSymmSndFDerivAt 𝕜 H 0 := hH2.isSymmSndFDerivAt (by simp)
  -- the second derivative vanishes on the slice `E × {0}`
  have hslice (u v : E) : D2 (u, 0) (v, 0) = 0 := by
    have h := (ContinuousLinearMap.inl 𝕜 E F).fderiv_fderiv_comp_right_apply (g := H) (x := 0)
      (by simpa [Prod.mk_zero_zero] using hH2) u v
    have h0 : (fun y ↦ H (ContinuousLinearMap.inl 𝕜 E F y)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hH0] with B hB
      simpa using hB
    rw [h0.fderiv.fderiv_eq] at h
    simpa [D2, Prod.mk_zero_zero] using h.symm
  -- the partial derivative in the second variable
  have hpartial : ∀ᶠ B in 𝓝 (0 : E),
      fderiv 𝕜 (fun c ↦ H (B, c)) 0 = (fderiv 𝕜 H (B, 0)).comp (ContinuousLinearMap.inr 𝕜 E F) := by
    have ht : Tendsto (fun B : E ↦ (B, (0 : F))) (𝓝 0) (𝓝 0) :=
      (continuous_id.prodMk continuous_const).tendsto' 0 0 (by simp)
    filter_upwards [ht.eventually (hH2.eventually (by simp))] with B hB
    exact ((hB.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right B 0)).fderiv
  -- the second derivative of the composition
  have hcomp (u v : E) : fderiv 𝕜 (fderiv 𝕜 fun B ↦ H (B, g B)) 0 u v =
      D2 (u, L u) (v, L v) + D1 (0, fderiv 𝕜 (fderiv 𝕜 g) 0 u v) := by
    have hℓ : ContDiffAt 𝕜 2 (fun B ↦ (B, g B)) 0 := contDiffAt_id.prodMk hg
    have hℓ0 : ((0 : E), g 0) = 0 := by simp [hg0]
    have h := fderiv_fderiv_comp_apply (f := H) (hℓ0 ▸ hH2) hℓ u v
    have hD : fderiv 𝕜 (fun B ↦ (B, g B)) 0 = (ContinuousLinearMap.id 𝕜 E).prod L :=
      ((hasFDerivAt_id 0).prodMk (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hD2 : fderiv 𝕜 (fderiv 𝕜 fun B ↦ (B, g B)) 0 u v = (0, fderiv 𝕜 (fderiv 𝕜 g) 0 u v) := by
      have h1 := (ContinuousLinearMap.fst 𝕜 E F).fderiv_fderiv_comp_left_apply hℓ u v
      have h2 := (ContinuousLinearMap.snd 𝕜 E F).fderiv_fderiv_comp_left_apply hℓ u v
      simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at h1 h2
      ext
      · have hid : fderiv 𝕜 (fun y : E ↦ y) = fun _ ↦ ContinuousLinearMap.id 𝕜 E :=
          funext fun _ ↦ fderiv_fun_id
        simpa [hid] using h1.symm
      · exact h2.symm
    simp only [Function.comp_def, hℓ0, hD, hD2] at h
    simpa using h
  have hvertex (u v : E) :
      fderiv 𝕜 (fderiv 𝕜 fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (L B)) 0 u v =
        D2 (u, 0) (0, L v) + D2 (v, 0) (0, L u) := by
    have heq : (fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (L B)) =ᶠ[𝓝 0]
        fun B ↦ fderiv 𝕜 H (B, 0) ((0 : E), L B) := by
      filter_upwards [hpartial] with B hB
      simp [hB]
    rw [heq.fderiv.fderiv_eq]
    have hH' : ContDiffAt 𝕜 2 (fderiv 𝕜 H) ((0 : E), (0 : F)) :=
      hH.fderiv_right (m := 2) (by norm_num)
    have hΦ : ContDiffAt 𝕜 2 (fun B ↦ fderiv 𝕜 H (B, 0)) 0 :=
      hH'.comp (f := fun B : E ↦ (B, (0 : F))) 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hDΦ : fderiv 𝕜 (fun B ↦ fderiv 𝕜 H (B, 0)) 0 = D2.comp (ContinuousLinearMap.inl 𝕜 E F) :=
      ((hH'.differentiableAt (by simp)).hasFDerivAt.comp (0 : E)
        (hasFDerivAt_prodMk_left (0 : E) (0 : F))).fderiv
    have ha : (fun B ↦ ((0 : E), L B)) = ⇑((ContinuousLinearMap.inr 𝕜 E F).comp L) := by
      funext B; simp
    have hDa : fderiv 𝕜 (fun B ↦ ((0 : E), L B)) = fun _ ↦ (ContinuousLinearMap.inr 𝕜 E F).comp L :=
      by rw [ha]; exact funext fun _ ↦ ContinuousLinearMap.fderiv _
    rw [fderiv_fderiv_clm_apply_apply hΦ (ha ▸ ContinuousLinearMap.contDiff _).contDiffAt u v,
      hDΦ, hDa]
    simp [Prod.mk_zero_zero]
  have hloop (u v : E) :
      fderiv 𝕜 (fderiv 𝕜 fun B ↦ (2 : 𝕜)⁻¹ •
          fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (L B) (L B)) 0 u v =
        D2 (0, L u) (0, L v) := by
    set Q := fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0
    have hQ (x y : F) : Q x y = D2 (0, x) (0, y) := by
      have h := (ContinuousLinearMap.inr 𝕜 E F).fderiv_fderiv_comp_right_apply (g := H) (x := 0)
        (by simpa [Prod.mk_zero_zero] using hH2) x y
      simpa [Prod.mk_zero_zero] using h
    have hfun : (fun B ↦ (2 : 𝕜)⁻¹ • Q (L B) (L B)) = fun B ↦ (((2 : 𝕜)⁻¹ • Q).comp L B) (L B) := by
      funext B; simp
    have h1 : fderiv 𝕜 ⇑(((2 : 𝕜)⁻¹ • Q).comp L) = fun _ ↦ ((2 : 𝕜)⁻¹ • Q).comp L :=
      funext fun _ ↦ ContinuousLinearMap.fderiv _
    have h2 : fderiv 𝕜 ⇑L = fun _ ↦ L := funext fun _ ↦ ContinuousLinearMap.fderiv _
    rw [hfun, fderiv_fderiv_clm_apply_apply (ContinuousLinearMap.contDiff _).contDiffAt
      (ContinuousLinearMap.contDiff _).contDiffAt u v, h1, h2]
    simp only [zero_apply, zero_add, add_zero, map_zero, ContinuousLinearMap.coe_comp,
      Function.comp_apply, smul_apply, hQ]
    rw [hsymm (0, L v) (0, L u), ← smul_add, ← two_smul 𝕜, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hdrift (u v : E) :
      fderiv 𝕜 (fderiv 𝕜 fun B ↦ fderiv 𝕜 (fun c ↦ H (0, c)) 0 (g B)) 0 u v =
        D1 (0, fderiv 𝕜 (fderiv 𝕜 g) 0 u v) := by
    rw [ContinuousLinearMap.fderiv_fderiv_comp_left_apply _ hg, hpartial.self_of_nhds]
    simp [Prod.mk_zero_zero, D1]
  ext u v
  simp only [add_apply, hcomp, hvertex, hloop, hdrift]
  have hsplit (w : E) : ((w, L w) : E × F) = (w, 0) + (0, L w) := by simp
  rw [hsplit u, hsplit v]
  simp only [map_add, add_apply, hslice, zero_add]
  rw [hsymm (0, L u) (v, 0)]
  abel

/-- **The vertex, the loop and the drift are of class `C²`**: for `H : E × F → G` of class `C³` at
`0` and `g : E → F` of class `C²` at `0`, the sum
`B ↦ ∂₂H(B, 0)[g'(0) B] + ½ ∂₂²H(0, 0)[g'(0) B, g'(0) B] + ∂₂H(0, 0)[g B]` of
`fderiv_fderiv_comp_prodMk_of_apply_zero` is of class `C²` at `0`. -/
theorem contDiffAt_vertex_add_loop_add_drift {H : E × F → G} {g : E → F}
    (hH : ContDiffAt 𝕜 3 H 0) (hg : ContDiffAt 𝕜 2 g 0) :
    ContDiffAt 𝕜 2 (fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (fderiv 𝕜 g 0 B) +
      (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (fderiv 𝕜 g 0 B) (fderiv 𝕜 g 0 B) +
      fderiv 𝕜 (fun c ↦ H (0, c)) 0 (g B)) 0 := by
  set L := fderiv 𝕜 g 0
  have hV : ContDiffAt 𝕜 2 (fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (L B)) 0 :=
    (ContDiffAt.fderiv (f := fun B c ↦ H (B, c)) (g := fun _ ↦ 0) hH contDiffAt_const
      (by norm_num)).clm_apply L.contDiff.contDiffAt
  have hQ : ContDiffAt 𝕜 2
      (fun B ↦ fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (L B) (L B)) 0 :=
    (((ContinuousLinearMap.contDiff _).comp L.contDiff).clm_apply L.contDiff).contDiffAt
  exact (hV.add (contDiffAt_const.smul hQ)).add
    ((ContinuousLinearMap.contDiff _).contDiffAt.comp 0 hg)

/-- **Vertex, loop and drift, as one function**: under the hypotheses of
`fderiv_fderiv_comp_prodMk_of_apply_zero`, the second derivative at `0` of `B ↦ H(B, g B)` is that
of `B ↦ ∂₂H(B, 0)[g'(0) B] + ½ ∂₂²H(0, 0)[g'(0) B, g'(0) B] + ∂₂H(0, 0)[g B]`. -/
theorem fderiv_fderiv_comp_prodMk_eq_of_apply_zero {H : E × F → G} {g : E → F}
    (hH : ContDiffAt 𝕜 3 H 0) (hH0 : ∀ᶠ B in 𝓝 0, H (B, 0) = 0) (hg : ContDiffAt 𝕜 2 g 0)
    (hg0 : g 0 = 0) :
    fderiv 𝕜 (fderiv 𝕜 fun B ↦ H (B, g B)) 0 =
      fderiv 𝕜 (fderiv 𝕜 fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (fderiv 𝕜 g 0 B) +
        (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (fderiv 𝕜 g 0 B) (fderiv 𝕜 g 0 B) +
        fderiv 𝕜 (fun c ↦ H (0, c)) 0 (g B)) 0 := by
  set L := fderiv 𝕜 g 0
  have hV : ContDiffAt 𝕜 2 (fun B ↦ fderiv 𝕜 (fun c ↦ H (B, c)) 0 (L B)) 0 :=
    (ContDiffAt.fderiv (f := fun B c ↦ H (B, c)) (g := fun _ ↦ 0) hH contDiffAt_const
      (by norm_num)).clm_apply L.contDiff.contDiffAt
  have hP : ContDiffAt 𝕜 2
      (fun B ↦ (2 : 𝕜)⁻¹ • fderiv 𝕜 (fderiv 𝕜 fun c ↦ H (0, c)) 0 (L B) (L B)) 0 :=
    contDiffAt_const.smul
      (((ContinuousLinearMap.contDiff _).comp L.contDiff).clm_apply L.contDiff).contDiffAt
  have hD : ContDiffAt 𝕜 2 (fun B ↦ fderiv 𝕜 (fun c ↦ H (0, c)) 0 (g B)) 0 :=
    (ContinuousLinearMap.contDiff _).contDiffAt.comp 0 hg
  rw [fderiv_fderiv_comp_prodMk_of_apply_zero hH hH0 hg hg0, fderiv_fderiv_add (hV.add hP) hD,
    fderiv_fderiv_add hV hP]

end Slice
