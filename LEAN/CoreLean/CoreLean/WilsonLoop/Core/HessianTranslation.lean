module

public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.AverageTranslation

/-!
# The differences and the Hessian commute with the translations, at every configuration

The covariant differences of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:differences`) and the Hessian `Δ(U)` of the Wilson action (`def:hessian`) are built from the
values of the configuration and of the forms at a site and at its neighbours.  A translation
`θ : x ↦ x + t` of the torus maps these neighbourhoods to the neighbourhoods of the translated
sites, so every one of these operators commutes with the translations, **at every configuration
and every form**: `D_{θU} θλ = θ(D_U λ)`, `Δ(θU) θA = θ(Δ(U) A)`.  The translations act on the
configurations by `StraightExtension.translate` and on the `1`-forms by
`StraightExtension.translateForm`, as for the averages (`Core/AverageTranslation.lean`).

The isometries with a reflection or a permutation of the axes are covered, on the forms with
values in `𝔤^c` and under a condition on the configuration, by
`RetainedSmallField.SignedPerm.hessOp_compress_config_of_mem_lieCStabilizer`; the translations
need neither.

## Main statements

All in the namespace `CoreLean.WilsonLoop`.

* `translateForm_neg`: the translation by `-t` is `B ↦ B(· + t)`.
* `Dfw_translate`, `Dbw_translate`, `D0_translate`, `D1_translate`, `Ds2_translate`: the
  differences of `def:differences`.
* `D0L_translate`: `D_{θU} θλ = θ(D_U λ)` for the linear map `D_U`.
* `plaq_translate`, `pexp_translate`, `hessTermBil_translate`: the plaquette transports, the
  exponents of a plaquette and the summands of the bilinear form `β` of `eq:hessian-form`.
* `curv_translate`, `current_translate`: **`J(θU) = θJ(U)`** (`def:current`, `eq:current`).
* `hessBil_translate`: `β_{θU}(θA, θB) = β_U(A, B)`.
* `hessOp'_translate`, `hessOp_translate`, `hessLin_translate`: **`Δ(θU) θA = θ(Δ(U) A)`**.

## References

* Core `def:differences`, `def:hessian`, `eq:hessian-form`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open StraightExtension SequenceOperators

variable {N n : ℕ} (a : ℂ)

/-- The translation by `-t` of the `1`-forms is `B ↦ B(· + t)`. -/
theorem translateForm_neg (t : Site n) (B : Form1 N n) :
    translateForm (-t) B = fun μ x ↦ B μ (x + t) := by
  funext μ x
  rw [translateForm_apply, sub_neg_eq_add]

/-! ### The differences -/

/-- **The forward difference commutes with the translations** (`def:differences`):
`D_{θU,μ} θλ = θ(D_{U,μ} λ)`. -/
theorem Dfw_translate (U : Config N n) (t : Site n) (μ : Fin 4) (l : Form0 N n) :
    Dfw a (translate U t) μ (fun x ↦ l (x - t)) = fun x ↦ Dfw a U μ l (x - t) := by
  funext x
  simp only [Dfw, translate, sub_add_eq_add_sub]

/-- **The backward difference commutes with the translations** (`def:differences`):
`D^*_{θU,μ} θλ = θ(D^*_{U,μ} λ)`. -/
theorem Dbw_translate (U : Config N n) (t : Site n) (μ : Fin 4) (l : Form0 N n) :
    Dbw a (translate U t) μ (fun x ↦ l (x - t)) = fun x ↦ Dbw a U μ l (x - t) := by
  funext x
  simp only [Dbw, Config.val, translate, Bool.false_eq_true, ↓reduceIte, sub_right_comm x t]

/-- **`D_{θU} θλ = θ(D_U λ)`** for the `0`-forms (`def:differences`(i)). -/
theorem D0_translate (U : Config N n) (t : Site n) (l : Form0 N n) :
    D0 a (translate U t) (fun x ↦ l (x - t)) = translateForm t (D0 a U l) := by
  funext μ x
  exact congrFun (Dfw_translate a U t μ l) x

/-- **`D_{θU} θA = θ(D_U A)`** for the `1`-forms (`def:differences`(ii)). -/
theorem D1_translate (U : Config N n) (t : Site n) (A : Form1 N n) :
    D1 a (translate U t) (translateForm t A) = fun μ ν x ↦ D1 a U A μ ν (x - t) := by
  funext μ ν x
  simp only [D1]
  rw [show translateForm t A ν = fun x ↦ A ν (x - t) from rfl,
    show translateForm t A μ = fun x ↦ A μ (x - t) from rfl, Dfw_translate, Dfw_translate]

/-- **`D^*_{θU} θF = θ(D^*_U F)`** for the `2`-forms (`def:differences`(ii)). -/
theorem Ds2_translate (U : Config N n) (t : Site n) (F : Form2 N n) :
    Ds2 a (translate U t) (fun μ ν x ↦ F μ ν (x - t)) = translateForm t (Ds2 a U F) := by
  funext μ x
  simp only [Ds2, translateForm_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Dbw_translate]

/-- **The covariant derivative of the `0`-forms commutes with the translations**
(`def:differences`(i)): `D_{θU} θλ = θ(D_U λ)`. -/
theorem D0L_translate (U : Config N n) (t : Site n) (l : Form0 N n) :
    D0L a (translate U t) (fun x ↦ l (x - t)) = translateForm t (D0L a U l) :=
  D0_translate a U t l

/-! ### The Hessian -/

/-- **The plaquette transports of a translated configuration** are the translated ones:
`(θU)(∂p_{μν}(x)) = U(∂p_{μν}(x - t))`. -/
theorem plaq_translate [NeZero n] (U : Config N n) (t : Site n) (μ ν : Fin 4) (x : Site n) :
    plaq (translate U t) μ ν x = plaq U μ ν (x - t) := by
  simp only [plaq_eq, translate, sub_add_eq_add_sub]

/-- **The curvature of a translated configuration** is the translated one (`def:current`):
`F_{θU} = θF_U`, at every configuration. -/
theorem curv_translate [NeZero n] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N n)
    (t : Site n) : curv a hG (translate U t) = fun μ ν x ↦ curv a hG U μ ν (x - t) := by
  funext μ ν x
  simp only [curv, plaq_translate]

/-- **The current commutes with the translations** (`eq:current`): `J(θU) = θJ(U)`, at every
configuration, with values in `G` or not. -/
theorem current_translate [NeZero n] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N n)
    (t : Site n) : current a hG (translate U t) = translateForm t (current a hG U) := by
  rw [current, curv_translate, Ds2_translate, current]

/-- **The exponents of a plaquette** (`eq:product-exponents`) of a translated form at a translated
configuration are the translated ones. -/
theorem pexp_translate (U : Config N n) (t : Site n) (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    pexp (translateForm t A) (translate U t) μ ν x = pexp A U μ ν (x - t) := by
  simp only [pexp, translateForm_apply, translate, sub_add_eq_add_sub]

/-- **The summands of the bilinear form `β`** (`eq:hessian-form`) of translated forms at a
translated configuration are the translated ones. -/
theorem hessTermBil_translate [NeZero n] (U : Config N n) (t : Site n) (A B : Form1 N n)
    (μ ν : Fin 4) (x : Site n) :
    hessTermBil a (translateForm t A) (translateForm t B) (translate U t) μ ν x =
      hessTermBil a A B U μ ν (x - t) := by
  simp only [hessTermBil, D1_translate, plaq_translate, pexp_translate]

/-- **`β_{θU}(θA, θB) = β_U(A, B)`** (`eq:hessian-form`): the bilinear form of the Hessian is
invariant under the translations, at every configuration. -/
theorem hessBil_translate [NeZero n] (U : Config N n) (t : Site n) (A B : Form1 N n) :
    hessBil a (translateForm t A) (translateForm t B) (translate U t) = hessBil a A B U := by
  simp only [hessBil, hessTermBil_translate]
  exact Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl

/-- The translate of the `1`-form `δ_{μ,x} Z` is `δ_{μ,x+t} Z`. -/
theorem translateForm_single1 (t : Site n) (μ : Fin 4) (x : Site n)
    (Z : Matrix (Fin N) (Fin N) ℂ) :
    translateForm t (single1 μ x Z) = single1 μ (x + t) Z := by
  funext ν y
  simp only [translateForm_apply, single1]
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [Pi.single_eq_same]
    rcases eq_or_ne y (x + t) with rfl | hy
    · simp
    · rw [Pi.single_eq_of_ne (by rwa [Ne, sub_eq_iff_eq_add]), Pi.single_eq_of_ne hy]
  · simp [Pi.single_eq_of_ne hν]

/-- **`Δ'(θU) θA = θ(Δ'(U) A)`** (`def:hessian`). -/
theorem hessOp'_translate [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N n) (t : Site n) (A : Form1 N n) :
    hessOp' a hG (translate U t) (translateForm t A) = translateForm t (hessOp' a hG U A) := by
  funext μ x
  refine congrArg (fun ℓ ↦ ((trEquiv hG).symm ℓ : Matrix (Fin N) (Fin N) ℂ)) ?_
  refine LinearMap.ext fun Z ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype, hessBilL_apply]
  change _ • hessBil a _ (single1 μ x (Z : Matrix (Fin N) (Fin N) ℂ)) _ =
    _ • hessBil a A (single1 μ (x - t) (Z : Matrix (Fin N) (Fin N) ℂ)) U
  rw [← hessBil_translate a U t A, translateForm_single1, sub_add_cancel]

/-- **`Δ(θU) θA = θ(Δ(U) A)`** (`def:hessian`). -/
theorem hessOp_translate [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    (U : Config N n) (t : Site n) (A : Form1 N n) :
    hessOp a hG (translate U t) (translateForm t A) = translateForm t (hessOp a hG U A) := by
  rw [hessOp, hessOp, D1_translate, Ds2_translate, hessOp'_translate, map_add]

/-- **The Hessian commutes with the translations** (`def:hessian`): `Δ(θU) θA = θ(Δ(U) A)` for
the linear map `Δ(U)`, at every configuration. -/
theorem hessLin_translate [NeZero N] [NeZero n] {G : GaugeGroup N} (hG : G.LieInput) (ha : a ≠ 0)
    (U : Config N n) (t : Site n) (A : Form1 N n) :
    hessLin a hG ha (translate U t) (translateForm t A) = translateForm t (hessLin a hG ha U A) :=
  hessOp_translate a hG U t A

end CoreLean.WilsonLoop
