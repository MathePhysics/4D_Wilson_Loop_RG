module

public import CoreLean.WilsonLoop.Core.AdEquivariant
public import CoreLean.WilsonLoop.Core.PolarisationFourier

/-!
# The polarisation of a composite

Supplement `S-lem:level-lift`(iv) reads the polarisation of a function `F(U_k(e^{iB}))` of the
fields of the level `k` on the level `j`: `F(U_k(e^{iB})) = 𝔣_j(B_j(B))` with `B_j(0) = 0`, the
derivative of `𝔣_j` vanishes at `0`, and the chain rule gives `Π_F(B₁, B₂) = Π_j(B_j' B₁, B_j' B₂)`;
the gradients in `B_j' = a_j Q_j H_k - dΛ_j` drop out because `Π_j` vanishes on them.  This file
proves the two steps for functions between normed spaces.

## Main statements

* `polarisation_comp`: **the chain rule of the second order**, `Π_{f ∘ g}(B₁, B₂) =
  Π_f(Dg B₁, Dg B₂) + Df(Π_g(B₁, B₂))` for `g(0) = 0`, with `f` and `g` of class `C²` at `0`
  (the case at `0` of `fderiv_fderiv_comp_apply`).
* `polarisation_comp_of_fderiv_eq_zero`: `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg B₁, Dg B₂)` if moreover
  `Df(0) = 0` (Supplement `S-lem:level-lift`(iv), the chain rule).
* `polarisation_add_left_of_eq_zero`, `polarisation_add_right_of_eq_zero`: a symmetric
  polarisation does not see a summand on which it vanishes, in either argument (Supplement
  `S-lem:level-lift`(iv): the gradients `dΛ_j B` drop out).

* `polarisationCoeff_comp_of_fderiv_eq_piExtend`, `polarisationForm_comp_of_fderiv_eq_piExtend`:
  the same for `g` whose derivative at `0` is the extension `A ⊗ id_𝔤` of a map `A` of the real
  fields, without the covariance of `g`.
* `polarisationCoeff_comp`: for a simple group, `f` invariant and `g` covariant under the constant
  gauge transformations, the coefficients of `f ∘ g` are
  `Π_{f ∘ g}(b, b') = Σ_{c, c'} A(𝟙_b)(c) A(𝟙_{b'})(c') Π_f(c, c')` with the scalar part `A` of
  `Dg(0)`.
* `polarisationForm_comp`: **`S-lem:level-lift`(iv) on the complex fields**,
  `Π_{f ∘ g}(V^*, V) = Π_f((AV)^*, AV)` with the complexification of `A`.

## References

* Supplement `S-lem:level-lift`(iv).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The chain rule of the second order** at `0`: for `g(0) = 0` and `f`, `g` of class `C²` at
`0`, `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg(0) B₁, Dg(0) B₂) + Df(0)(Π_g(B₁, B₂))` (`fderiv_fderiv_comp_apply`
at `0`). -/
theorem polarisation_comp {f : V' → W} {g : V → V'} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (B₁ B₂ : V) :
    polarisation (f ∘ g) B₁ B₂ =
      polarisation f (fderiv ℝ g 0 B₁) (fderiv ℝ g 0 B₂) +
        fderiv ℝ f 0 (polarisation g B₁ B₂) := by
  simpa [polarisation_apply, hg0] using fderiv_fderiv_comp_apply (hg0 ▸ hf) hg B₁ B₂

/-- **`S-lem:level-lift`(iv), the chain rule**: for `g(0) = 0`, `f` and `g` of class `C²` at `0`,
and `Df(0) = 0`, `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg(0) B₁, Dg(0) B₂)`. -/
theorem polarisation_comp_of_fderiv_eq_zero {f : V' → W} {g : V → V'} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (hf0 : fderiv ℝ f 0 = 0) (B₁ B₂ : V) :
    polarisation (f ∘ g) B₁ B₂ = polarisation f (fderiv ℝ g 0 B₁) (fderiv ℝ g 0 B₂) := by
  rw [polarisation_comp hf hg hg0, hf0, zero_apply, add_zero]

/-- **A summand on which the polarisation vanishes drops out of the first argument**:
if `Π_f(X, ·) = 0`, then `Π_f(B₁ + X, B₂) = Π_f(B₁, B₂)` (Supplement `S-lem:level-lift`(iv): the
gradients `dΛ_j B` of `B_j'` drop out). -/
theorem polarisation_add_left_of_eq_zero {f : V' → W} {X : V'} (hX : polarisation f X = 0)
    (B₁ B₂ : V') : polarisation f (B₁ + X) B₂ = polarisation f B₁ B₂ := by
  rw [map_add, hX, add_zero]

/-- **A summand on which the polarisation vanishes drops out of the second argument**, for `f` of
class `C²` at `0` (the symmetry `polarisation_comm`): if `Π_f(X, ·) = 0`, then
`Π_f(B₁, B₂ + X) = Π_f(B₁, B₂)`. -/
theorem polarisation_add_right_of_eq_zero {f : V' → W} (hf : ContDiffAt ℝ 2 f 0) {X : V'}
    (hX : polarisation f X = 0) (B₁ B₂ : V') :
    polarisation f B₁ (B₂ + X) = polarisation f B₁ B₂ := by
  rw [map_add, polarisation_comm hf B₁ X, hX, zero_apply, add_zero]

/-! ### The coefficients and the form of a composite -/

section Gauge

open Filter Finset GaugeGroup LinearMap
open scoped Topology

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β β' : Type*} [Fintype β] [DecidableEq β]
  [Fintype β'] [DecidableEq β'] {g : (β → LieSpace hG) → (β' → LieSpace hG)}

/-- **The coefficients of a composite whose derivative acts on the components alike** (Supplement
`S-lem:level-lift`(iv), on the coefficients of Core `def:polarisation`(ii)): for a simple group, a
function `f` of the fields which is invariant under the constant gauge transformations near `0`,
and a map `g` of the fields with `g(0) = 0` and `Dg(0) = A ⊗ id_𝔤` (`LinearMap.piExtend`), both of
class `C²` at `0`, `Π_{f ∘ g}(b, b') = Σ_{c, c'} A(𝟙_b)(c) A(𝟙_{b'})(c') Π_f(c, c')`: the
derivative of `f` at `0` vanishes (`fderiv_eq_zero_of_comp_adField`), and the chain rule is
`polarisation_comp_of_fderiv_eq_zero`. -/
theorem polarisationCoeff_comp_of_fderiv_eq_piExtend (hsimple : G.IsSimple) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : (β' → LieSpace hG) → W} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hfinv : ∀ w : G.carrier, f ∘ adField hG β' w =ᶠ[𝓝 0] f) {A : (β → ℝ) →ₗ[ℝ] (β' → ℝ)}
    (hA : (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG)) = piExtend (LieSpace hG) A)
    (b b' : β) :
    polarisationCoeff (f ∘ g) b b' =
      ∑ c, ∑ c', (A (Pi.single b 1) c * A (Pi.single b' 1) c') • polarisationCoeff f c c' := by
  have := hsimple.nontrivial_lieSpace hG
  refine polarisationCoeff_eq_of_forall fun X Y ↦ ?_
  have hD : ∀ (v : β → ℝ) (X : LieSpace hG),
      fderiv ℝ g 0 (fun b ↦ v b • X) = fun b' ↦ A v b' • X := fun v X ↦ by
    rw [← ContinuousLinearMap.coe_coe, hA, piExtend_smul_const]
  rw [polarisation_comp_of_fderiv_eq_zero hf hg hg0 (fderiv_eq_zero_of_comp_adField hsimple hfinv),
    ← Pi.single_one_smul (R := ℝ) b X, ← Pi.single_one_smul (R := ℝ) b' Y, hD, hD,
    polarisation_eq_sum hsimple hfinv, smul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [smul_sum]
  refine sum_congr rfl fun c' _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, smul_smul]
  congr 1
  ring

/-- **The coefficients of a composite** (Supplement `S-lem:level-lift`(iv), on the coefficients of
Core `def:polarisation`(ii)): for a simple group, a function `f` of the fields which is invariant
under the constant gauge transformations near `0`, and a map `g` of the fields with `g(0) = 0`
which is covariant under them near `0`, both of class `C²` at `0`,
`Π_{f ∘ g}(b, b') = Σ_{c, c'} A(𝟙_b)(c) A(𝟙_{b'})(c') Π_f(c, c')`, with the scalar part `A` of
`Dg(0)` (`LinearMap.piScalarPart`): `Dg(0)` is the extension of `A` (`fderiv_eq_piExtend`), and
`polarisationCoeff_comp_of_fderiv_eq_piExtend` applies. -/
theorem polarisationCoeff_comp (hsimple : G.IsSimple) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : (β' → LieSpace hG) → W} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hfinv : ∀ w : G.carrier, f ∘ adField hG β' w =ᶠ[𝓝 0] f)
    (hgcov : ∀ w : G.carrier, g ∘ adField hG β w =ᶠ[𝓝 0] adField hG β' w ∘ g) (b b' : β) :
    polarisationCoeff (f ∘ g) b b' =
      ∑ c, ∑ c', (piScalarPart (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG))
          (Pi.single b 1) c *
        piScalarPart (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG))
          (Pi.single b' 1) c') • polarisationCoeff f c c' :=
  polarisationCoeff_comp_of_fderiv_eq_piExtend hsimple hf hg hg0 hfinv
    (fderiv_eq_piExtend hsimple hgcov) b b'

/-- **The form of a composite whose derivative acts on the components alike** (Supplement
`S-lem:level-lift`(iv), on the complex fields of `S-sec:k-step-total`): for a simple group, a real
function `f` of the fields which is invariant under the constant gauge transformations near `0`,
and a map `g` of the fields with `g(0) = 0` and `Dg(0) = A ⊗ id_𝔤`, both of class `C²` at `0`,
`Π_{f ∘ g}(V^*, V) = Π_f((AV)^*, AV)` for every complex field `V`, with the complexification
`LinearMap.piExtend ℂ A` of `A` (`polarisationCoeff_comp_of_fderiv_eq_piExtend`). -/
theorem polarisationForm_comp_of_fderiv_eq_piExtend (hsimple : G.IsSimple)
    {f : (β' → LieSpace hG) → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hfinv : ∀ w : G.carrier, f ∘ adField hG β' w =ᶠ[𝓝 0] f) {A : (β → ℝ) →ₗ[ℝ] (β' → ℝ)}
    (hA : (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG)) = piExtend (LieSpace hG) A)
    (V : β → ℂ) :
    polarisationForm (f ∘ g) V = polarisationForm f (piExtend ℂ A V) := by
  simp only [polarisationForm, polarisationCoeff_comp_of_fderiv_eq_piExtend hsimple hf hg hg0 hfinv
    hA, piExtend_apply, star_sum, Complex.real_smul, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, mul_sum, sum_mul]
  -- both sides are sums over `b, b', c, c'`, in different orders
  refine (sum_congr rfl fun b _ ↦ sum_comm).trans (sum_comm.trans (sum_congr rfl fun c _ ↦ ?_))
  refine (sum_congr rfl fun b _ ↦ sum_comm).trans (sum_comm.trans (sum_congr rfl fun c' _ ↦ ?_))
  refine sum_comm.trans (sum_congr rfl fun b' _ ↦ sum_congr rfl fun b _ ↦ ?_)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

/-- **The form of a composite** (Supplement `S-lem:level-lift`(iv), on the complex fields of
`S-sec:k-step-total`): for a simple group, a real function `f` of the fields which is invariant
under the constant gauge transformations near `0`, and a map `g` of the fields with `g(0) = 0`
which is covariant under them near `0`, both of class `C²` at `0`,
`Π_{f ∘ g}(V^*, V) = Π_f((AV)^*, AV)` for every complex field `V`, with the complexification
`LinearMap.piExtend ℂ A` of the scalar part `A` of `Dg(0)` (`fderiv_eq_piExtend`,
`polarisationForm_comp_of_fderiv_eq_piExtend`). -/
theorem polarisationForm_comp (hsimple : G.IsSimple) {f : (β' → LieSpace hG) → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0)
    (hfinv : ∀ w : G.carrier, f ∘ adField hG β' w =ᶠ[𝓝 0] f)
    (hgcov : ∀ w : G.carrier, g ∘ adField hG β w =ᶠ[𝓝 0] adField hG β' w ∘ g) (V : β → ℂ) :
    polarisationForm (f ∘ g) V =
      polarisationForm f (piExtend ℂ
        (piScalarPart (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (β' → LieSpace hG))) V) :=
  polarisationForm_comp_of_fderiv_eq_piExtend hsimple hf hg hg0 hfinv
    (fderiv_eq_piExtend hsimple hgcov) V

end Gauge

end CoreLean.WilsonLoop
