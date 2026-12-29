module

public import CoreLean.WilsonLoop.Core.VertexChainRule

/-!
# The Taylor symbols of a composite and of the solution of an equation

Supplement `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols": "inverses ... are taken
fibrewise"): the configuration `U(τ)` in the Landau gauge is read through a map `B ↦ Φ(B)` of the
fields of the top lattice, `Φ(0) = 0`, which solves equations `F(Φ(B)) = Ψ(B)` with `F` a map of
the fields `z` of a finer lattice.  The coefficient of second order of `Φ` is then read off the
equation: the chain rule of the second order at the complex fields
(`complexFieldDeriv₂_comp`) gives

`Ψ̃₂[w, w'] = F̃₁[Φ̃₂[w, w']] + F̃₂[Φ̃₁[w], Φ̃₁[w']]`,

with `F̃₁ = DF(0)~`, `F̃₂ = D²F(0)~` the complex extensions of the derivatives of `F` at `0`
(`RealForm.extendHom`, `complexFDeriv₂`).  At the plane waves `w = ψ̄_q e_μ X`, `w' = ψ_q e_ν X` of
the top lattice the coefficients of first order are Bloch waves of `-q` and `q`, and that of second
order a Bloch wave of `0`, a field invariant under the translations; on it `F̃₁` acts through its
fibre `f₀` at the trivial character (`blochRestrict_complexFieldDeriv₂_comp`).  So, read on a
cell,

* **the composite** `Ψ = F ∘ Φ` has the symbol `f₀ φ₂(p) + f₂(p)[φ₁'(p), φ₁(p)]` of second order
  when `Φ` has the symbols `φ₁`, `φ₁'`, `φ₂` and the second derivative of `F` at the Bloch waves
  of `-q` and `q` has the bilinear symbol `f₂(p)` (`HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`);
* **the solution of the equation** `F ∘ Φ = Ψ` has the symbol `t(ψ₂(p) - f₂(p)[φ₁'(p), φ₁(p)])` of
  second order when `Ψ` has the symbol `ψ₂(p)` and `t` is a left inverse of the fibre `f₀`
  (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`): the fibre of the linearised equations at
  the momentum `0` is inverted, as the Supplement inverts the operators fibrewise.

## Main definitions

* `complexFDeriv₂ ez ew F`: the complex bilinear extension of the second derivative of `F` at `0`.
* `HasBlochSymbol₂On l cz cw R L B f₂`: a family of complex bilinear maps has the bilinear symbol
  `f₂` at the Bloch waves of `-q` and `q`.

## Main statements

* `complexFieldDeriv_comp`, `complexFieldDeriv₂_comp`: the chain rule at the complex fields.
* `blochRestrict_complexFieldDeriv₂_comp`: the chain rule of the second order read on a cell.
* `HasTaylorSymbols₁Along.isTorusSymbolAlong_complexFDeriv₂`: the symbol of `F̃₂[Φ̃₁[w], Φ̃₁[w']]`.
* `HasTaylorSymbols₁Along.isTorusSymbolAlong_sub_complexFieldDeriv₂`: the symbol of
  `Ψ̃₂ - f₀ Φ̃₂ = F̃₂[Φ̃₁, Φ̃₁]` on the cell, from which the two following are read.
* `HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`: **the symbol of second order of a composite**.
* `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`: **the symbol of second order of the
  solution of an equation**; `isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap`
  for a linear right side.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Function Representation AddAction
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The chain rule at the complex fields -/

section ComplexDeriv

variable {β E Z Vz W Vw : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup Vz] [Module ℂ Vz]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup Vw] [Module ℂ Vw]
  (ez : RealForm Z Vz) (ew : RealForm W Vw)

/-- **The second derivative at `0` of a map `F : Z → W`, extended to the complex fields**:
`F̃₂[z̃, z̃']`, complex bilinear, with `F̃₂[z, z'] = (D²F(0)[z, z'])~` on the real fields
(`complexFDeriv₂_incl_incl`; `RealForm.extendLinear₂`). -/
def complexFDeriv₂ (F : Z → W) : Vz →ₗ[ℂ] Vz →ₗ[ℂ] Vw :=
  ez.extendLinear₂ ez ((fderiv ℝ (fderiv ℝ F) 0).toLinearMap₁₂.compr₂ ew.incl)

@[simp]
theorem complexFDeriv₂_incl_incl (F : Z → W) (z z' : Z) :
    complexFDeriv₂ ez ew F (ez.incl z) (ez.incl z') = ew.incl (fderiv ℝ (fderiv ℝ F) 0 z z') :=
  RealForm.extendLinear₂_incl_incl _ _ _ _ _

/-- **The derivative of first order of a composite** `b ↦ F(Φ(b))`, `Φ(0) = 0`, at the complex
field `w ⊗ X`: `Ψ̃₁[w ⊗ X] = F̃₁[Φ̃₁[w ⊗ X]]`, the chain rule read at the complex fields, with
`F̃₁ = DF(0)~` (`RealForm.extendHom`; `extendSingle_fderiv_comp`).  The map `Ψ` need only agree
with the composite near `0`. -/
theorem complexFieldDeriv_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : DifferentiableAt ℝ F 0)
    (hΦ : DifferentiableAt ℝ Φ 0) (hΦ₀ : Φ 0 = 0) (X : E) (w : β → ℂ) :
    complexFieldDeriv ew Ψ X w =
      ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W) (complexFieldDeriv ez Φ X w) := by
  rw [RealForm.extendHom_eq_extendLinear]
  exact extendSingle_fderiv_comp ez ew.incl hΨ hF hΦ hΦ₀ X w

/-- **The derivative of second order of a composite** `b ↦ F(Φ(b))`, `Φ(0) = 0`, at the complex
fields `w ⊗ X`, `w' ⊗ X`: `Ψ̃₂[w, w'] = F̃₁[Φ̃₂[w, w']] + F̃₂[Φ̃₁[w], Φ̃₁[w']]`, the chain rule of
the second order read at the complex fields (`extendSingle₂_fderiv_fderiv_comp`). -/
theorem complexFieldDeriv₂_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : ContDiffAt ℝ 2 F 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) :
    complexFieldDeriv₂ ew Ψ X w w' =
      ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W) (complexFieldDeriv₂ ez Φ X w w') +
        complexFDeriv₂ ez ew F (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w') := by
  rw [RealForm.extendHom_eq_extendLinear]
  exact extendSingle₂_fderiv_fderiv_comp ez ew.incl hΨ hF hΦ hΦ₀ X w w'

end ComplexDeriv

/-! ### The chain rule of the second order on a cell -/

section Cell

variable {β E Z W H Dz Dw Yz Yw Z' W' : Type*} [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [AddCommGroup Z'] [Module ℂ Z'] [AddCommGroup W']
  [Module ℂ W'] [AddCommGroup H] [AddAction H Yz] [AddAction H Yw]
  (cz : FundamentalChart H Dz Yz) (cw : FundamentalChart H Dw Yw) (ez : RealForm Z (Yz → Z'))
  (ew : RealForm W (Yw → W'))

/-- **The chain rule of the second order read on a cell**: if the coefficient of second order
`Φ̃₂[w, w']` of `Φ` is a Bloch wave of `ψ`, the values on the cell of that of the composite
`Ψ = F ∘ Φ` are those of `Φ̃₂[w, w']` under the fibre of `F̃₁` at `ψ`, plus those of
`F̃₂[Φ̃₁[w], Φ̃₁[w']]` (`complexFieldDeriv₂_comp`, `blochWave_blochRestrict`). -/
theorem blochRestrict_complexFieldDeriv₂_comp {Ψ : (β → E) → W} {F : Z → W} {Φ : (β → E) → Z}
    (hΨ : Ψ =ᶠ[𝓝 0] fun b ↦ F (Φ b)) (hF : ContDiffAt ℝ 2 F 0) (hΦ : ContDiffAt ℝ 2 Φ 0)
    (hΦ₀ : Φ 0 = 0) (X : E) (w w' : β → ℂ) {ψ : AddChar H ℂ}
    (h₂ : complexFieldDeriv₂ ez Φ X w w' ∈ (translation ℂ Z' H Yz).isotypic ψ) :
    blochRestrict ℂ cw (complexFieldDeriv₂ ew Ψ X w w') =
      blochFibre cz cw ψ (ez.extendHom ew (fderiv ℝ F 0 : Z →ₗ[ℝ] W))
          (blochRestrict ℂ cz (complexFieldDeriv₂ ez Φ X w w')) +
        blochRestrict ℂ cw
          (complexFDeriv₂ ez ew F (complexFieldDeriv ez Φ X w) (complexFieldDeriv ez Φ X w')) := by
  rw [complexFieldDeriv₂_comp ez ew hΨ hF hΦ hΦ₀, map_add, blochFibre_apply,
    blochWave_blochRestrict _ _ h₂]

end Cell

/-! ### The symbols of second order -/

section Symbols

variable {Dz Dw E Z' W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup Z']
  [Module ℂ Z'] [AddCommGroup W'] [Module ℂ W'] [Finite Dz] [Module.Finite ℂ Z']
  {α : Type*} {l : Filter α} {K : α → ℕ} [∀ a, NeZero (K a)] {Yz Yw Z W : α → Type*}
  [∀ a, AddAction (Site (K a)) (Yz a)] [∀ a, AddAction (Site (K a)) (Yw a)]
  [∀ a, NormedAddCommGroup (Z a)] [∀ a, NormedSpace ℝ (Z a)] [∀ a, NormedAddCommGroup (W a)]
  [∀ a, NormedSpace ℝ (W a)] {cz : ∀ a, FundamentalChart (Site (K a)) Dz (Yz a)}
  {cw : ∀ a, FundamentalChart (Site (K a)) Dw (Yw a)} {ez : ∀ a, RealForm (Z a) (Yz a → Z')}
  {ew : ∀ a, RealForm (W a) (Yw a → W')}
  {Φ : ∀ a, (Fin 4 × Site (K a) → E) → Z a} {F : ∀ a, Z a → W a}
  {Ψ : ∀ a, (Fin 4 × Site (K a) → E) → W a}
  {φ₁ φ₁' : EuclideanSpace ℝ (Fin 4) → Fin 4 → E → Dz → Z'}
  {f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')}

variable (l cz cw) in
/-- **A family of complex bilinear maps has the bilinear symbol `f₂` at the Bloch waves of `-q`
and `q`, on a reading** (Supplement `S-sec:symbols`, "Symbols"): the values on the cell of
`B_a[ψ_{-q} u, ψ_q u']`, for the Bloch waves `ψ_{-q} u`, `ψ_q u'` with the values `u`, `u'` on the
cell, have the symbol `f₂(p)[u, u']` in the momentum `p` of `q`, read through every coordinate of
the values on the cell, on the regular set `R` and at the labels `L`.  For `B_a = F̃₂`
(`complexFDeriv₂`) this is the bilinear symbol of the second derivative of `F_a` at `0`. -/
def HasBlochSymbol₂On (R : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)))
    (L : ∀ a, Site (K a) → Site (K a) → Prop)
    (B : ∀ a, (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W'))
    (f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')) : Prop :=
  ∀ u u' (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolOn l K R L
    (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a)
      (B a (blochWave (cz a) (planeWave (-q)) u) (blochWave (cz a) (planeWave q) u'))))
    fun _ p ↦ ℓ (f₂ p u u')

variable (l cz cw) in
/-- **`HasBlochSymbol₂On` off `p ≡ 0`**, at the labels `q ≠ 0`, `q' ∉ ℤq` of the one-loop
integrands. -/
abbrev HasBlochSymbol₂Along (B : ∀ a, (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W'))
    (f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')) : Prop :=
  HasBlochSymbol₂On l cz cw (torusSymbolRegularSet ∅) (TorusSymbolRegularLabels K) B f₂

variable (l cz cw) in
/-- **`HasBlochSymbol₂On` at every pair of labels**, with a continuous symbol: the second
derivatives of local maps have such symbols. -/
abbrev HasBlochFibreSymbol₂Along (B : ∀ a, (Yz a → Z') →ₗ[ℂ] (Yz a → Z') →ₗ[ℂ] (Yw a → W'))
    (f₂ : EuclideanSpace ℝ (Fin 4) → (Dz → Z') →ₗ[ℂ] (Dz → Z') →ₗ[ℂ] (Dw → W')) : Prop :=
  HasBlochSymbol₂On l cz cw Set.univ (fun _ _ _ ↦ True) B f₂

/-- **The symbol of `F̃₂[Φ̃₁[w], Φ̃₁[w']]`**: if the coefficients of first order of `Φ` at the
conjugate plane wave and at the plane wave of `q` are Bloch waves of `-q` and `q` whose values on
the cell have the symbols `φ₁'(p)`, `φ₁(p)` (`HasTaylorSymbols₁Along`), and the second derivative
of `F` has the bilinear symbol `f₂(p)` at the Bloch waves of `-q` and `q`
(`HasBlochSymbol₂Along`), then `F̃₂[Φ̃₁[ψ̄_q e_μ X], Φ̃₁[ψ_q e_ν X]]` has the symbol
`f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X]` on the cell (`IsTorusSymbolOn.linearMap_apply₂`, the values on
the cell being a finite-dimensional space). -/
theorem HasTaylorSymbols₁Along.isTorusSymbolAlong_complexFDeriv₂
    (hΦ : HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁')
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dw → W')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFDeriv₂ (ez a) (ew a) (F a)
        (complexFieldDeriv (ez a) (Φ a) X (star (planeWaveField q (Pi.single μ 1))))
        (complexFieldDeriv (ez a) (Φ a) X (planeWaveField q (Pi.single ν 1))))))
      fun _ p ↦ ℓ (f₂ p (φ₁' p μ X) (φ₁ p ν X)) := by
  refine (IsTorusSymbolOn.linearMap_apply₂
    (L := fun a _ q ↦ ((complexFDeriv₂ (ez a) (ew a) (F a)).compl₁₂
      (blochWave (cz a) (planeWave (-q))) (blochWave (cz a) (planeWave q))).compr₂
        (ℓ ∘ₗ blochRestrict ℂ (cw a)))
    (g := fun _ p ↦ (f₂ p).compr₂ ℓ) (fun u u' ↦ hf₂ u u' ℓ) (hΦ.symbol₁' μ X)
      (hΦ.symbol₁ ν X)).congr' ?_ fun _ _ ↦ rfl
  filter_upwards [hΦ.mem_isotypic, hΦ.mem_isotypic'] with a hiso hiso' q' q _
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    blochWave_blochRestrict _ _ (hiso q ν X), blochWave_blochRestrict _ _ (hiso' q μ X)]

/-- **The second-order defect of an equation has a symbol** (Supplement `S-lem:top-taylor` (i),
`S-sec:symbols`, "Symbols"): if `Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, both of class `C²` at
`0`, the coefficients of first order of `Φ` have the symbols `φ₁`, `φ₁'`
(`HasTaylorSymbols₁Along`), its coefficient of second order at the pair is a Bloch
wave of `0`, the fibre of `F̃₁ = DF_a(0)~` at the trivial character is `f₀`, and the second
derivative of `F` has the bilinear symbol `f₂` at the Bloch waves (`HasBlochSymbol₂Along`), then on
the cell `Ψ̃₂ - f₀ Φ̃₂ = F̃₂[Φ̃₁, Φ̃₁]` (`blochRestrict_complexFieldDeriv₂_comp`) has the symbol
`f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X]`.  The symbol of second order of a composite
(`HasTaylorSymbolsAlong.isTorusSymbolAlong_comp`) and of the solution of an equation
(`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq`) are read off it. -/
theorem HasTaylorSymbols₁Along.isTorusSymbolAlong_sub_complexFieldDeriv₂
    (hΦ : HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁')
    (hiso₂ : ∀ᶠ a in l, ∀ q μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0))
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dw → W')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFieldDeriv₂ (ew a) (Ψ a) X
          (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1))) -
        f₀ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
          (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1))))))
      fun _ p ↦ ℓ (f₂ p (φ₁' p μ X) (φ₁ p ν X)) := by
  refine (hΦ.isTorusSymbolAlong_complexFDeriv₂ hf₂ μ ν X ℓ).congr' ?_ fun _ _ ↦ rfl
  filter_upwards [hΨ, hF, hΦ₂, hΦ₀, hf₀, hiso₂] with a hΨa hFa hΦa hΦ₀a hf₀a ha₂ q' q
  rw [blochRestrict_complexFieldDeriv₂_comp (cz a) (cw a) (ez a) (ew a) hΨa hFa hΦa hΦ₀a X _ _
    (ha₂ q μ ν X), hf₀a, add_sub_cancel_left]

/-- **The symbol of second order of a composite** (Supplement `S-lem:top-taylor` (i),
`S-sec:symbols`, "Symbols"): if `Ψ_a = F_a ∘ Φ_a` near `0`, `Φ_a(0) = 0`, both of class `C²` at
`0`, the Taylor coefficients of `Φ` have the symbols `φ₁`, `φ₁'`, `φ₂` (`HasTaylorSymbolsAlong`),
the fibre of `F̃₁ = DF_a(0)~` at the trivial character is `f₀`, and the second derivative of `F`
has the bilinear symbol `f₂` at the Bloch waves (`HasBlochSymbol₂Along`), then the values on the
cell of the coefficient of second order of `Ψ` have the symbol
`f₀ φ₂(p)_{μν} X + f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X]`
(`HasTaylorSymbols₁Along.isTorusSymbolAlong_sub_complexFieldDeriv₂`). -/
theorem HasTaylorSymbolsAlong.isTorusSymbolAlong_comp
    {φ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dz → Z'}
    (hΦ : HasTaylorSymbolsAlong l cz ez Φ φ₁ φ₁' φ₂)
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dw → W')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFieldDeriv₂ (ew a) (Ψ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (f₀ (φ₂ p μ ν X) + f₂ p (φ₁' p μ X) (φ₁ p ν X)) :=
  ((hΦ.symbol₂ μ ν X (ℓ ∘ₗ f₀)).add
    (hΦ.toHasTaylorSymbols₁Along.isTorusSymbolAlong_sub_complexFieldDeriv₂
      hΦ.mem_isotypic₂ hΨ hF hΦ₂ hΦ₀ hf₀ hf₂ μ ν X ℓ)).congr'
    (.of_forall fun _ _ _ ↦ by rw [LinearMap.comp_apply, ← map_add, add_sub_cancel])
    fun _ _ ↦ (map_add ℓ _ _).symm

/-- **The symbol of second order of the solution of an equation** (Supplement `S-lem:top-taylor`
(i), `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise"): let `F_a ∘ Φ_a = Ψ_a` near
`0`, `Φ_a(0) = 0`, both of class `C²` at `0`, where

* the coefficients of first order of `Φ` at the conjugate plane wave and at the plane wave of `q`
  are Bloch waves of `-q` and `q` whose values on the cell have the symbols `φ₁'`, `φ₁`
  (`HasTaylorSymbols₁Along`), and the coefficient of second order at the pair is a Bloch wave of
  `0`;
* the fibre of `F̃₁ = DF_a(0)~` at the trivial character is `f₀`, with a left inverse `t`;
* the second derivative of `F` has the bilinear symbol `f₂` at the Bloch waves
  (`HasBlochSymbol₂Along`);
* the values on the cell of the coefficient of second order of `Ψ` have the symbol `ψ₂(p)`.

Then the values on the cell of the coefficient of second order of `Φ` have the symbol
`t(ψ₂(p)_{μν} X - f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X])`: on the cell `Ψ̃₂ - f₀ Φ̃₂` has the symbol
`f₂(p)[φ₁', φ₁]` (`HasTaylorSymbols₁Along.isTorusSymbolAlong_sub_complexFieldDeriv₂`), and
`t f₀ = 1`.  With the symbols of first order and the Bloch-wave property this is
`HasTaylorSymbolsAlong`. -/
theorem isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq
    (hΦ : HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁')
    (hiso₂ : ∀ᶠ a in l, ∀ q μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0))
    (hΨ : ∀ᶠ a in l, Ψ a =ᶠ[𝓝 0] fun b ↦ F a (Φ a b)) (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂)
    {ψ₂ : EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → E → Dw → W'}
    (hψ₂ : ∀ μ ν X (ℓ : Module.Dual ℂ (Dw → W')), IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cw a) (complexFieldDeriv₂ (ew a) (Ψ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (ψ₂ p μ ν X))
    {t : (Dw → W') →ₗ[ℂ] (Dz → Z')} (ht : t ∘ₗ f₀ = LinearMap.id)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dz → Z')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (t (ψ₂ p μ ν X - f₂ p (φ₁' p μ X) (φ₁ p ν X))) :=
  ((hψ₂ μ ν X (ℓ ∘ₗ t)).sub (hΦ.isTorusSymbolAlong_sub_complexFieldDeriv₂ hiso₂ hΨ hF hΦ₂ hΦ₀
    hf₀ hf₂ μ ν X (ℓ ∘ₗ t))).congr'
    (.of_forall fun _ _ _ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← map_sub, ← map_sub, sub_sub_cancel,
        ← LinearMap.comp_apply t f₀, ht, LinearMap.id_apply])
    fun _ _ ↦ by simp only [LinearMap.comp_apply, map_sub]

/-- **The symbol of second order of the solution of an equation with a linear right side**: for
`F ∘ Φ = Ψ` near `0` with `Ψ_a` continuous linear, the coefficient of second order of `Ψ` vanishes
(`complexFieldDeriv₂_continuousLinearMap`), and that of `Φ` has the symbol
`-t(f₂(p)[φ₁'(p)_μ X, φ₁(p)_ν X])` (`isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq` with
`ψ₂ = 0`). -/
theorem isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq_continuousLinearMap
    (hΦ : HasTaylorSymbols₁Along l cz ez Φ φ₁ φ₁')
    (hiso₂ : ∀ᶠ a in l, ∀ q μ ν X, complexFieldDeriv₂ (ez a) (Φ a) X
      (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)) ∈
        (translation ℂ Z' (Site (K a)) (Yz a)).isotypic (planeWave 0))
    {Ψ : ∀ a, (Fin 4 × Site (K a) → E) →L[ℝ] W a}
    (hΨ : ∀ᶠ a in l, ⇑(Ψ a) =ᶠ[𝓝 0] fun b ↦ F a (Φ a b))
    (hF : ∀ᶠ a in l, ContDiffAt ℝ 2 (F a) 0)
    (hΦ₂ : ∀ᶠ a in l, ContDiffAt ℝ 2 (Φ a) 0) (hΦ₀ : ∀ᶠ a in l, Φ a 0 = 0)
    {f₀ : (Dz → Z') →ₗ[ℂ] (Dw → W')}
    (hf₀ : ∀ᶠ a in l, blochFibre (cz a) (cw a) (planeWave 0)
      ((ez a).extendHom (ew a) (fderiv ℝ (F a) 0 : Z a →ₗ[ℝ] W a)) = f₀)
    (hf₂ : HasBlochSymbol₂Along l cz cw (fun a ↦ complexFDeriv₂ (ez a) (ew a) (F a)) f₂)
    {t : (Dw → W') →ₗ[ℂ] (Dz → Z')} (ht : t ∘ₗ f₀ = LinearMap.id)
    (μ ν : Fin 4) (X : E) (ℓ : Module.Dual ℂ (Dz → Z')) :
    IsTorusSymbolAlong l K ∅
      (fun a _ q ↦ ℓ (blochRestrict ℂ (cz a) (complexFieldDeriv₂ (ez a) (Φ a) X
        (star (planeWaveField q (Pi.single μ 1))) (planeWaveField q (Pi.single ν 1)))))
      fun _ p ↦ ℓ (-t (f₂ p (φ₁' p μ X) (φ₁ p ν X))) :=
  (isTorusSymbolAlong_complexFieldDeriv₂_of_comp_eq (ψ₂ := fun _ _ _ _ ↦ 0) hΦ hiso₂ hΨ hF hΦ₂
    hΦ₀ hf₀ hf₂ (fun _ _ _ ℓ ↦ (IsTorusSymbolAlong.const ∅ (0 : ℂ)).congr (fun _ _ _ ↦ by
      rw [complexFieldDeriv₂_continuousLinearMap, map_zero, map_zero]) fun _ _ ↦ (map_zero ℓ).symm)
    ht μ ν X ℓ).congr (fun _ _ _ ↦ rfl) fun _ _ ↦ by rw [zero_sub, map_neg]

end Symbols

end CoreLean.WilsonLoop
