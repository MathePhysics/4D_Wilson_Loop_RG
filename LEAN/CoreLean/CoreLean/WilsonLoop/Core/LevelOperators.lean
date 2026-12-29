module

public import CoreLean.Potentials
public import CoreLean.WilsonLoop.Core.HessianTranslation
public import CoreLean.WilsonLoop.Core.ExactDecomposition
public import CoreLean.WilsonLoop.GaugeGroup.LieL2
public import CoreLean.WilsonLoop.GaugeGroup.LieScalar
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Action.ProdSnd
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochGaussian

/-!
# The operators of the levels as real maps of `𝔤`-valued forms

Supplement `S-sec:symbols`, "The operators": at a configuration `U` of the fine lattice the
functionals `F_j` of the levels (`S-def:level-functionals`) are formed with

* the gauge invariant part `h = (1 - Π_D) 𝐇 (1 - Π_D)` of the Hessian `𝐇 = Δ(U)` of the Wilson
  action (Core `def:hessian`), `Π_D` the orthogonal projection onto the range of the covariant
  derivative `D = D_U` (`S-eq:gauge-invariant-hessian`);
* the linear part `Q_j(U)` of the relative average of the order `j`, the composite of the linear
  parts `Q(U^{(i)})` of the relative averages of one step at the averaged configurations
  `U^{(i)} = M^i(U)` (Core `prop:relative-average`, `eq:composite-linear-part`);
* the coarse gauge action `D̄_j = D_{U^{(j)}}` on the `0`-forms of the lattice `T^{(j)}`.

The finite-dimensional linear algebra of the levels (`S-eq:linear-setting`) takes place on real
inner product spaces of `𝔤`-valued forms.  This file defines these operators on upstream's tower of
lattices `T^{(j)} = Site (nn h m k j)` (`CoreLean.MultiscaleAverages`), as the real compressions of
upstream's complex operators (`hessLin`, `SequenceOperators.D0L`, `MultiscaleAverages.Qstep`) to the
`ℓ²` spaces of `𝔤`-valued forms (`LieSpace.compressForm1L2`, `LieSpace.compressForm01L2`), and
proves that they commute with the translations which fix the configurations, as the coset
machinery of `Core/OneLoopCosets.lean` (`blochLevelFunctional`, `blochCurrentTerm`) requires.

## Main definitions

* `CoreLean.WilsonLoop.siteAddAction φ`, `bondAddAction φ`: the actions of a group `H` on the
  sites and the bonds through `φ : H →+ Site n` (`AddAction.compHom`, `AddAction.prodSnd`).
* `CoreLean.WilsonLoop.siteTranslationRep φ hG`, `bondTranslationRep φ hG`: the translations of
  `H` on the `𝔤`-valued `0`-forms and `1`-forms (`Representation.translationL2`).
* `CoreLean.WilsonLoop.covariantDerivative hG a U`: **`D = D_U`**, the covariant derivative of
  the `𝔤`-valued `0`-forms of a torus at the configuration `U`, at the spacing `a`.
* `CoreLean.WilsonLoop.levelGaugeAction hG h m k inN log U j`: **`D̄_j`**, the covariant
  derivative at `M^j(U)` at the spacing `L^j`; at `j = 0` it is `D_U` at the spacing `1`
  (`levelGaugeAction_zero`).
* `CoreLean.WilsonLoop.levelStepAt hG h m k j V`: the step `Q̃(V)` at a configuration `V` of the
  level `j`.
* `CoreLean.WilsonLoop.levelStep hG h m k inN log U j`: **`Q̃_j`**, `L²` times the linear part of
  the relative average of one step at `M^j(U)`, from `T^{(j)}` to `T^{(j+1)}`; its composite
  `seqComp (levelStep …) j` is the compression of `L^{2j} Q_j(U)` (`seqComp_levelStep`) where the
  steps preserve `𝔤`.
* `CoreLean.WilsonLoop.levelHessian hG U`: **`𝐇 = Δ(U)`**.
* `CoreLean.WilsonLoop.gaugeInvariantHessian hG U`: **`h = (1 - Π_D) 𝐇 (1 - Π_D)`**, on every
  torus.

## Main statements

* `LieSpace.projForm1L2_translateForm`: the projection onto `𝔤` of the `ℓ²` `1`-forms commutes
  with the translations through any `φ`.
* `isIntertwiningMap_compressL2`, `isIntertwiningMap_compressForm1L2`,
  `isIntertwiningMap_compressForm0L2`, `isIntertwiningMap_compressForm01L2`: the compression of a
  map which commutes with the translations commutes with them.
* `gaugeInvariantHessian_comp_covariantDerivative`, `gaugeInvariantHessian_comp_levelGaugeAction`:
  `h D = 0` (`S-eq:linear-setting`).
* `isSymmetric_levelHessian`, `isSymmetric_gaugeInvariantHessian`: `𝐇` and `h` are symmetric.
* `isIntertwiningMap_levelGaugeAction`, `isIntertwiningMap_levelStep`,
  `isIntertwiningMap_covariantDerivative`, `isIntertwiningMap_levelHessian`,
  `isIntertwiningMap_gaugeInvariantHessian`: **the operators
  commute with the translations which fix the configurations** (Supplement `S-sec:symbols`,
  "Cosets": "every operator above is a translation-covariant function of the background and so
  commutes with `T_p`"), for the translations through any homomorphism into the translations, in
  particular those of `T_p = ker ψ₀` (`Representation.IsKerIntertwining`).

## Implementation notes

* **Units and normalisation.**  We use the units of the fine lattice, in which `T^{(j)}` has the
  spacing `a_j = L^j`, and upstream's operators on the lattices of the tower in their own units.
  In the source the forms of `T^{(j)}` carry the scalar product `a_j⁴ Σ` (the volume element),
  `D̄_j = a_j⁻¹ ×` the differences, and `Q̃_j` is the mean `Q(M^j U)` (upstream's `Qstep`).  We
  read the source's spaces on the `ℓ²` spaces with the counting measure (`LieSpace.L2`) through
  the isometries `a_j²`; under them `D̄_j` is unchanged, the covariant derivative `D0L a_j` at the
  spacing `a_j` (`levelGaugeAction`), and the step becomes `L² Q(M^j U)` (`levelStep`).  This
  normalisation is the one in which the hypotheses `S-eq:linear-setting` hold exactly, with the
  coarse gauge averages `P̃_j = L² Q'(M^j U)` (`Core/LevelGaugeAverage.lean`): `P̃_j P̃_jᵀ = 1`
  and `Q̃_j D̄_j = D̄_{j+1} P̃_j` (Core `prop:relative-average`(iv), `Q(V) D_V = L⁻¹ D_{M(V)} Q'(V)`
  in the units of the lattices); in the source's scalar products the adjoint of `Q'` is the
  weighted one, `Q'^* = L⁴ Q'ᵀ`, so that `Q' Q'^* = 1` is `P̃ P̃ᵀ = 1` read on `ℓ²`.  With the
  differences of spacing `1` and the mean `Q(M^j U)` on `ℓ²`, the identity
  `Q̃_j D̄_j = D̄_{j+1} P̃_j` would force `P̃_j = L⁻¹ Q'(M^j U)`, which fails `P̃ P̃ᵀ = 1`.  The
  source works at the level `k` in its units (`η = L^{-k}`), which multiplies all `D̄_j` by one
  common factor and `𝐇` by `η²`; these change `F_j` by constants only.
* **The relative average.**  The source forms `Δ_k` and `F_k` with the linear part `Q_k(U)` of
  the relative average and notes that the plain linearised average `Q̃` gives the same ones
  (`S-sec:symbols`, (ii)); upstream's `Qstep` is the former.
* **The translations** are given by a family `φ j : H →+ Site (nn h m k j)` of homomorphisms; the
  steps intertwine the levels `j` and `j + 1` when `L φ_{j+1} = φ_j` (`up`), as for the
  translations of a coarse lattice read on the finer ones.  The intertwining follows from the
  covariance of upstream's operators under the translations at every configuration
  (`Core/HessianTranslation.lean`, `Core/AverageTranslation.lean`).

## References

* Supplement `S-sec:symbols` ("The operators", "Cosets"), `S-eq:gauge-invariant-hessian`,
  `S-sec:exact-decomposition` (`S-eq:linear-setting`, `S-def:level-functionals`).
* Core `def:hessian`, `def:differences`, `prop:relative-average`, `def:relative-average-order`,
  `eq:composite-linear-part`.
-/

@[expose] public section

open LinearMap
open CoreLean.MultiscaleAverages CoreLean.SequenceOperators CoreLean.StraightExtension

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

open GaugeGroup
open scoped LieSpace

/-! ### The composite linear parts -/

/-- **The steps `Q(M^i(U))`, `i < j`, of the composite average preserve the `𝔤`-valued `1`-forms**
(Core `eq:composite-linear-part`, `prop:relative-average`(i)): the hypothesis under which the
composite `Q_j(U)` preserves `𝔤` (`Qcomp_mem_lie`) and under which the composite of the real steps
of the levels is its compression (`seqComp_levelStep`).  It holds near `U = 1`
(`MultiscaleAverages.eventually_Qstep_Mpow_mem_lie_nhds_one`) and at `U = 1`. -/
def StepsPreserveLie (G : GaugeGroup N) (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) (j : ℕ) : Prop :=
  ∀ i < j, ∀ B : Form1 N (nn h m k i), (∀ μ x, B μ x ∈ G.lie) →
    ∀ μ y, Qstep h m k i (Mpow h m k inN log U i) B μ y ∈ G.lie

/-- **Upstream's composite `Q_j(U)` is the composite of its steps** `Q(M^i(U))`, `i < j` (Core
`eq:composite-linear-part`). -/
theorem Qcomp_eq_seqComp (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat)
    (U : Config N (nn h m k 0)) :
    ∀ j, Qcomp h m k inN log U j = seqComp (fun i ↦ Qstep h m k i (Mpow h m k inN log U i)) j
  | 0 => rfl
  | j + 1 => by rw [Qcomp_succ, seqComp_succ, Qcomp_eq_seqComp h m k inN log U j]

/-- **`Q_j(U)` preserves the `𝔤`-valued forms when its steps do** (Core
`eq:composite-linear-part`): if each `Q(M^i(U))`, `i < j`, maps the `𝔤`-valued `1`-forms to
`𝔤`-valued ones, so does `Q_j(U)` (`seqComp_apply_mem`). -/
theorem Qcomp_mem_lie {G : GaugeGroup N} (h m k : ℕ) (inN : GLN → Prop)
    (log : GLN → Mat) (U : Config N (nn h m k 0)) {j : ℕ}
    (hQ : StepsPreserveLie G h m k inN log U j)
    {B : Form1 N (nn h m k 0)} (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (y : Site (nn h m k j)) :
    Qcomp h m k inN log U j B μ y ∈ G.lie := by
  rw [Qcomp_eq_seqComp]
  exact seqComp_apply_mem (p := fun i (B : Form1 N (nn h m k i)) ↦ ∀ μ x, B μ x ∈ G.lie) hQ hB μ y

/-! ### The translations on the `𝔤`-valued forms -/

section Translations

variable {n : ℕ} {H : Type*} [AddCommGroup H] (φ : H →+ Site n)

/-- **The translations of the sites through `φ`**: `g ∈ H` moves the site `x` to `φ g + x`
(`AddAction.compHom`). -/
abbrev siteAddAction : AddAction H (Site n) :=
  AddAction.compHom (Site n) φ

/-- **The translations of the bonds through `φ`**: `g ∈ H` moves the bond `(μ, x)` to
`(μ, φ g + x)` (`AddAction.prodSnd` of `siteAddAction`). -/
abbrev bondAddAction : AddAction H (Fin 4 × Site n) :=
  letI := siteAddAction φ
  AddAction.prodSnd H (Fin 4) (Site n)

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The translations on the `𝔤`-valued `ℓ²` `0`-forms** (`Representation.translationL2`):
`(g · λ)(x) = λ(φ g + x)`. -/
def siteTranslationRep : Representation ℝ (Multiplicative H) (LieSpace.L2 hG (Site n)) :=
  letI := siteAddAction φ
  Representation.translationL2 ℝ (LieSpace hG) H (Site n)

/-- **The translations on the `𝔤`-valued `ℓ²` `1`-forms** (`Representation.translationL2`):
`(g · B)(μ, x) = B(μ, φ g + x)`. -/
def bondTranslationRep : Representation ℝ (Multiplicative H) (LieSpace.L2 hG (Fin 4 × Site n)) :=
  letI := bondAddAction φ
  Representation.translationL2 ℝ (LieSpace hG) H (Fin 4 × Site n)

variable {φ hG}

@[simp]
theorem ofLp_siteTranslationRep_apply (g : Multiplicative H) (f : LieSpace.L2 hG (Site n))
    (x : Site n) : (siteTranslationRep φ hG g f).ofLp x = f.ofLp (φ g.toAdd + x) :=
  rfl

@[simp]
theorem ofLp_bondTranslationRep_apply (g : Multiplicative H) (f : LieSpace.L2 hG (Fin 4 × Site n))
    (b : Fin 4 × Site n) : (bondTranslationRep φ hG g f).ofLp b = f.ofLp (b.1, φ g.toAdd + b.2) :=
  rfl

/-- The translations of the `ℓ²` `1`-forms are the translations `Representation.translation` of the
underlying functions of the bonds. -/
theorem ofLp_bondTranslationRep (g : Multiplicative H) (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    (bondTranslationRep φ hG g f).ofLp =
      letI := bondAddAction φ
      Representation.translation ℝ (LieSpace hG) H (Fin 4 × Site n) g f.ofLp :=
  rfl

/-- The translations of the `ℓ²` `1`-forms of a function of the bonds are the translations of the
function. -/
@[simp]
theorem bondTranslationRep_toLp (g : Multiplicative H) (f : Fin 4 × Site n → LieSpace hG) :
    bondTranslationRep φ hG g (WithLp.toLp 2 f) =
      letI := bondAddAction φ
      WithLp.toLp 2 (Representation.translation ℝ (LieSpace hG) H (Fin 4 × Site n) g f) :=
  rfl

/-- **The projection onto `𝔤` of the `ℓ²` `1`-forms commutes with the translations**:
`proj(θ_{-φ g} B) = ψ(g) proj(B)`, `ψ` the translations through `φ` (`bondTranslationRep`). -/
theorem _root_.CoreLean.GaugeGroup.LieSpace.projForm1L2_translateForm (g : Multiplicative H)
    (B : Form1 N n) :
    LieSpace.projForm1L2 hG n (translateForm (-φ g.toAdd) B) =
      bondTranslationRep φ hG g (LieSpace.projForm1L2 hG n B) :=
  PiLp.ext fun b ↦ by
    rw [LieSpace.ofLp_projForm1L2_apply, ofLp_bondTranslationRep_apply,
      LieSpace.ofLp_projForm1L2_apply, translateForm_apply, sub_neg_eq_add, add_comm]

theorem isUnitary_siteTranslationRep [NeZero n] :
    Representation.IsUnitary (𝕜 := ℝ) (V := LieSpace.L2 hG (Site n)) (siteTranslationRep φ hG) :=
  letI := siteAddAction φ
  Representation.isUnitary_translationL2

theorem isUnitary_bondTranslationRep [NeZero n] :
    Representation.IsUnitary (𝕜 := ℝ) (V := LieSpace.L2 hG (Fin 4 × Site n))
      (bondTranslationRep φ hG) :=
  letI := bondAddAction φ
  Representation.isUnitary_translationL2

/-- **The translations through a composite `φ ∘ s` are the restriction along `s`** of the
translations through `φ` on the `0`-forms. -/
theorem siteTranslationRep_comp {K : Type*} [AddCommGroup K] (s : K →+ H) :
    siteTranslationRep (φ.comp s) hG =
      (siteTranslationRep φ hG).comp (AddMonoidHom.toMultiplicative s) :=
  rfl

/-- **The translations through a composite `φ ∘ s` are the restriction along `s`** of the
translations through `φ` on the `1`-forms. -/
theorem bondTranslationRep_comp {K : Type*} [AddCommGroup K] (s : K →+ H) :
    bondTranslationRep (φ.comp s) hG =
      (bondTranslationRep φ hG).comp (AddMonoidHom.toMultiplicative s) :=
  rfl

variable {n' : ℕ} {φ' : H →+ Site n'} {K : Type*} [Group K] (ι : K →* Multiplicative H)

/-- **The compression of a map which commutes with the translations commutes with them**: for
actions of `H` on the index types `X`, `Y`, if `T (A(g +ᵥ ·)) = (T A)(g +ᵥ ·)` for the
translations `g = ι k`, then `proj ∘ T ∘ val` intertwines the translations of the `𝔤`-valued
`ℓ²` functions (`Representation.translationL2`), restricted along `ι`. -/
theorem isIntertwiningMap_compressL2 {X Y : Type*} [instX : AddAction H X] [instY : AddAction H Y]
    {T : (X → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℝ] (Y → Matrix (Fin N) (Fin N) ℂ)}
    (hT : ∀ k A, T (fun x ↦ A ((ι k).toAdd +ᵥ x)) = fun y ↦ T A ((ι k).toAdd +ᵥ y)) :
    Representation.IsIntertwiningMap ((Representation.translationL2 ℝ (LieSpace hG) H X).comp ι)
      ((Representation.translationL2 ℝ (LieSpace hG) H Y).comp ι) (LieSpace.compressL2 hG T) :=
  ⟨fun k f ↦ WithLp.ofLp_injective 2 <| funext fun y ↦ by
    change LieSpace.proj hG (T (fun x ↦ LieSpace.valL2 hG X f ((ι k).toAdd +ᵥ x)) y) =
      LieSpace.proj hG (T (LieSpace.valL2 hG X f) ((ι k).toAdd +ᵥ y))
    rw [hT]⟩

/-- **The compression of an operator of the `1`-forms which commutes with the translations
commutes with them** (`isIntertwiningMap_compressL2` for the translations of the bonds). -/
theorem isIntertwiningMap_compressForm1L2 {T : Form1 N n →ₗ[ℝ] Form1 N n'}
    (hT : ∀ k B, T (fun μ x ↦ B μ (φ (ι k).toAdd + x)) = fun μ x ↦ T B μ (φ' (ι k).toAdd + x)) :
    Representation.IsIntertwiningMap ((bondTranslationRep φ hG).comp ι)
      ((bondTranslationRep φ' hG).comp ι) (LieSpace.compressForm1L2 hG T) := by
  rw [LieSpace.compressForm1L2_eq_compressL2]
  exact isIntertwiningMap_compressL2 (instX := bondAddAction φ) (instY := bondAddAction φ') ι
    fun k A ↦ congrArg Function.uncurry (hT k (Function.curry A))

/-- **The compression of an operator of the `0`-forms which commutes with the translations
commutes with them** (`isIntertwiningMap_compressL2` for the translations of the sites). -/
theorem isIntertwiningMap_compressForm0L2 {T : Form0 N n →ₗ[ℝ] Form0 N n'}
    (hT : ∀ k l, T (fun x ↦ l (φ (ι k).toAdd + x)) = fun x ↦ T l (φ' (ι k).toAdd + x)) :
    Representation.IsIntertwiningMap ((siteTranslationRep φ hG).comp ι)
      ((siteTranslationRep φ' hG).comp ι) (LieSpace.compressL2 hG T) :=
  isIntertwiningMap_compressL2 (instX := siteAddAction φ) (instY := siteAddAction φ') ι hT

/-- **The compression of an operator from the `0`-forms to the `1`-forms which commutes with the
translations commutes with them** (`isIntertwiningMap_compressL2`). -/
theorem isIntertwiningMap_compressForm01L2 {T : Form0 N n →ₗ[ℝ] Form1 N n'}
    (hT : ∀ k l, T (fun x ↦ l (φ (ι k).toAdd + x)) = fun μ x ↦ T l μ (φ' (ι k).toAdd + x)) :
    Representation.IsIntertwiningMap ((siteTranslationRep φ hG).comp ι)
      ((bondTranslationRep φ' hG).comp ι) (LieSpace.compressForm01L2 hG T) := by
  rw [LieSpace.compressForm01L2_eq_compressL2]
  exact isIntertwiningMap_compressL2 (instX := siteAddAction φ) (instY := bondAddAction φ') ι
    fun k l ↦ congrArg Function.uncurry (hT k l)

end Translations

/-! ### The operators of the levels -/

section Levels

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (h m k : ℕ)
  (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
  (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))

/-- **The covariant derivative `D = D_U`** of the `𝔤`-valued `0`-forms of a torus at the
configuration `U`, at the spacing `a` (Core `def:differences`, `SequenceOperators.D0L`; Supplement
`S-sec:symbols`, "The operators"), compressed to `𝔤`. -/
def covariantDerivative {n : ℕ} (a : ℂ) (U : Config N n) :
    LieSpace.L2 hG (Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  LieSpace.compressForm01L2 hG ((D0L a U).restrictScalars ℝ)

/-- **The coarse gauge action `D̄_j` of the level `j`** (Supplement `S-eq:linear-setting`,
`S-sec:symbols`): the covariant derivative `D_{M^j(U)}` of the `𝔤`-valued `0`-forms of `T^{(j)}`
at the averaged configuration `M^j(U)` (Core `def:differences`, `SequenceOperators.D0L`), at the
spacing `a_j = L^j` of `T^{(j)}` in the units of the fine lattice, compressed to `𝔤`.  At `j = 0`
it is the covariant derivative `D = D_U` of the fine lattice (`levelGaugeAction_zero`). -/
def levelGaugeAction (j : ℕ) :
    LieSpace.L2 hG (Site (nn h m k j)) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site (nn h m k j)) :=
  covariantDerivative hG (((2 * h + 1 : ℕ) : ℂ) ^ j) (Mpow h m k inN log U j)

omit [NeZero N] in
/-- `D̄_0 = D_U`, the covariant derivative of the fine lattice at the spacing `1`. -/
theorem levelGaugeAction_zero :
    levelGaugeAction hG h m k inN log U 0 = covariantDerivative hG 1 U := by
  rw [levelGaugeAction, pow_zero]
  rfl

/-- **The step `Q̃(V)` of the averages at a configuration `V` of the level `j`** (Supplement
`S-sec:symbols`, Core `prop:relative-average`(iii)): the linear part `Q(V)` of the relative average
of one step at `V` (`MultiscaleAverages.Qstep`), from the `𝔤`-valued `1`-forms of `T^{(j)}` to those
of `T^{(j+1)}`, compressed to `𝔤`, times `L²`: the mean `Q(V)` read on the `ℓ²` spaces with the
counting measure, the source's scalar products `a_j⁴ Σ` being carried to them by the isometries
`a_j²` (module note "Units and normalisation").  The step `Q̃_j(U)` of the levels is its value at
the averaged configuration `V = M^j(U)` (`levelStep`). -/
def levelStepAt (j : ℕ) (V : Config N (nn h m k j)) :
    LieSpace.L2 hG (Fin 4 × Site (nn h m k j)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (nn h m k (j + 1))) :=
  LieSpace.compressForm1L2 hG ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qstep h m k j V).restrictScalars ℝ)

/-- **The step `Q̃_j` of the averages from the level `j` to the level `j + 1`** (Supplement
`S-sec:symbols`, Core `prop:relative-average`(iii)): the step `Q̃(V)` (`levelStepAt`) at the
averaged configuration `V = M^j(U)`, `L²` times the linear part `Q(M^j(U))` of the relative average
of one step, compressed to `𝔤`. -/
def levelStep (j : ℕ) :
    LieSpace.L2 hG (Fin 4 × Site (nn h m k j)) →ₗ[ℝ]
      LieSpace.L2 hG (Fin 4 × Site (nn h m k (j + 1))) :=
  levelStepAt hG h m k j (Mpow h m k inN log U j)

omit [NeZero N] in
/-- **`Q̃_j(U)` is the step at the averaged configuration `M^j(U)`.** -/
theorem levelStep_eq_levelStepAt (j : ℕ) :
    levelStep hG h m k inN log U j = levelStepAt hG h m k j (Mpow h m k inN log U j) :=
  rfl

omit [NeZero N] in
/-- **The composite of the steps is the compression of `L^{2j} Q_j(U)`** (Core
`eq:composite-linear-part`, `Q_j(U) = Q(U^{(j-1)}) ⋯ Q(U^{(0)})`) where the steps preserve the
`𝔤`-valued forms: `Q̃_{j-1} ⋯ Q̃_0 = proj ∘ L^{2j} Q_j(U) ∘ val`, the factor `L^{2j} = (a_j/a_0)²`
being that of the normalisation of the steps (`levelStep`).

The hypothesis `hQ` holds when the averaged configurations `M^i(U)` have their values in `G` and
their plaquettes near `1` (`exists_pos_seqComp_levelStep`, `Core/LevelStepLie.lean`). -/
theorem seqComp_levelStep {j : ℕ}
    (hQ : StepsPreserveLie G h m k inN log U j) :
    seqComp (levelStep hG h m k inN log U) j =
      LieSpace.compressForm1L2 hG
        ((((2 * h + 1 : ℕ) : ℂ) ^ (2 * j) • Qcomp h m k inN log U j).restrictScalars ℝ) := by
  refine (LieSpace.seqComp_compressForm1L2 fun i hi f μ y ↦ ?_).trans ?_
  · rw [LinearMap.restrictScalars_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      ← Nat.cast_pow]
    exact G.natCast_smul_mem_lie (hQ i hi _ (LieSpace.valForm1L2_apply_mem f) μ y) _
  · rw [seqComp_restrictScalars, seqComp_smul, ← pow_mul, Qcomp_eq_seqComp]

/-- **The Hessian `𝐇 = Δ(U)` of the Wilson action** (Core `def:hessian`, Supplement
`S-sec:symbols`: "The Hessian `𝐇 ≔ Δ(U)` of the Wilson action is the operator of Core,
Definition `def:hessian`"), with spacing `1`, on the `𝔤`-valued `1`-forms of the fine lattice
(`hessLin`, compressed to `𝔤`). -/
def levelHessian {n : ℕ} [NeZero n] (U : Config N n) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  LieSpace.compressForm1L2 hG ((hessLin 1 hG one_ne_zero U).restrictScalars ℝ)

/-- **`𝐇` is symmetric** (Core `def:hessian`; upstream's `pair1_hessOp_symm`): `Δ(U)` is
symmetric for the pairing of the `𝔤^c`-valued forms, whose real part is the inner product of the
`𝔤`-valued ones (`LieSpace.inner_projForm1L2`). -/
theorem isSymmetric_levelHessian {n : ℕ} [NeZero n] (U : Config N n) :
    (levelHessian hG U).IsSymmetric := fun f g ↦ by
  rw [real_inner_comm g]
  simp only [levelHessian, LieSpace.compressForm1L2, LinearMap.comp_apply,
    LieSpace.inner_projForm1L2]
  exact congrArg Complex.re <| pair1_hessOp_symm 1 hG one_ne_zero U
    (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem g μ x))
    (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem f μ x))

/-- **The gauge invariant part of the Hessian** (Supplement `S-eq:gauge-invariant-hessian`):
`h = (1 - Π_D) 𝐇 (1 - Π_D)` on a torus, with `Π_D` the orthogonal projection onto the range of the
covariant derivative `D = D_U` (`covariantDerivative`), the compression of `𝐇` by the orthogonal
projection onto `(ran D)ᗮ` (`LinearMap.projCompress`).  On the fine lattice of the tower `D` is
`D̄_0` (`levelGaugeAction_zero`). -/
def gaugeInvariantHessian {n : ℕ} [NeZero n] (U : Config N n) :
    LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n) :=
  LinearMap.projCompress (𝕜 := ℝ) (E := LieSpace.L2 hG (Fin 4 × Site n))
    (levelHessian hG U) (range (covariantDerivative hG 1 U))ᗮ

/-- **`h D = 0`** (Supplement `S-eq:linear-setting`, `S-eq:gauge-invariant-hessian`). -/
theorem gaugeInvariantHessian_comp_covariantDerivative {n : ℕ} [NeZero n] (U : Config N n) :
    gaugeInvariantHessian hG U ∘ₗ covariantDerivative hG 1 U = 0 :=
  projCompress_comp_eq_zero (𝕜 := ℝ) (E := LieSpace.L2 hG (Fin 4 × Site n)) _ _
    (Submodule.le_orthogonal_orthogonal _)

/-- **`h D̄_0 = 0`** on the fine lattice of the tower (Supplement `S-eq:linear-setting`). -/
theorem gaugeInvariantHessian_comp_levelGaugeAction :
    gaugeInvariantHessian hG U ∘ₗ levelGaugeAction hG h m k inN log U 0 = 0 := by
  rw [levelGaugeAction_zero]
  exact gaugeInvariantHessian_comp_covariantDerivative hG U

/-- **`h` is symmetric** (Supplement `S-eq:linear-setting`): it is the compression of the
symmetric `𝐇` by an orthogonal projection. -/
theorem isSymmetric_gaugeInvariantHessian {n : ℕ} [NeZero n] (U : Config N n) :
    (gaugeInvariantHessian hG U).IsSymmetric :=
  LinearMap.IsSymmetric.projCompress (𝕜 := ℝ) (E := LieSpace.L2 hG (Fin 4 × Site n))
    _ (isSymmetric_levelHessian hG U)

variable {hG h m k inN log U}

/-! ### The translations -/

variable {H : Type*} [AddCommGroup H] (φ : ∀ j, H →+ Site (nn h m k j)) {K : Type*} [Group K]
  (ι : K →* Multiplicative H)

omit [NeZero N] in
/-- **`D_U` commutes with the translations which fix `U`** (Supplement `S-sec:symbols`, "Cosets";
`D0L_translate`). -/
theorem isIntertwiningMap_covariantDerivative {n : ℕ} {a : ℂ} {U : Config N n}
    {φ₀ : H →+ Site n} (hU : ∀ k', translate U (φ₀ (ι k').toAdd) = U) :
    Representation.IsIntertwiningMap ((siteTranslationRep φ₀ hG).comp ι)
      ((bondTranslationRep φ₀ hG).comp ι) (covariantDerivative hG a U) :=
  isIntertwiningMap_compressForm01L2 ι fun k' l ↦ by
    have e := D0L_translate a U (φ₀ (ι k'⁻¹).toAdd) l
    rw [hU k'⁻¹] at e
    simpa only [map_inv, toAdd_inv, map_neg, translateForm_neg, sub_neg_eq_add, add_comm,
      LinearMap.coe_restrictScalars] using e

omit [NeZero N] in
/-- **`D̄_j` commutes with the translations which fix `M^j(U)`** (Supplement `S-sec:symbols`,
"Cosets"; `D0L_translate`), for the translations `ι k`. -/
theorem isIntertwiningMap_levelGaugeAction {j : ℕ}
    (hV : ∀ k', translate (Mpow h m k inN log U j) (φ j (ι k').toAdd) = Mpow h m k inN log U j) :
    Representation.IsIntertwiningMap ((siteTranslationRep (φ j) hG).comp ι)
      ((bondTranslationRep (φ j) hG).comp ι)
      (levelGaugeAction hG h m k inN log U j) :=
  isIntertwiningMap_covariantDerivative ι hV

omit [NeZero N] in
/-- **`Q̃_j` intertwines the translations of the levels `j` and `j + 1`** (Supplement
`S-sec:symbols`, "Cosets"; `MultiscaleAverages.Qstep_translate`): if `M^j(U)` is fixed by the
translations `ι k` and they act on `T^{(j)}` through `L φ_{j+1} = φ_j`. -/
theorem isIntertwiningMap_levelStep {j : ℕ} (hj : j < k)
    (hφ : ∀ g, up h m k j (φ (j + 1) g) = φ j g)
    (hV : ∀ k', translate (Mpow h m k inN log U j) (φ j (ι k').toAdd) = Mpow h m k inN log U j) :
    Representation.IsIntertwiningMap ((bondTranslationRep (φ j) hG).comp ι)
      ((bondTranslationRep (φ (j + 1)) hG).comp ι) (levelStep hG h m k inN log U j) :=
  isIntertwiningMap_compressForm1L2 ι fun k' B ↦ by
    have e := Qstep_translate h m k hj (φ (j + 1) (ι k'⁻¹).toAdd) (Mpow h m k inN log U j) B
    rw [hφ, hV k'⁻¹] at e
    simp only [map_inv, toAdd_inv, map_neg, translateForm_neg] at e
    simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply, add_comm (φ j _),
      add_comm (φ (j + 1) _), e]
    rfl

/-- **`𝐇` commutes with the translations which fix `U`** (Supplement `S-sec:symbols`, "Cosets";
`hessLin_translate`). -/
theorem isIntertwiningMap_levelHessian {n : ℕ} [NeZero n] {U : Config N n} {φ₀ : H →+ Site n}
    (hU : ∀ k', translate U (φ₀ (ι k').toAdd) = U) :
    Representation.IsIntertwiningMap ((bondTranslationRep φ₀ hG).comp ι)
      ((bondTranslationRep φ₀ hG).comp ι) (levelHessian hG U) :=
  isIntertwiningMap_compressForm1L2 ι fun k' B ↦ by
    have e := hessLin_translate 1 hG one_ne_zero U (φ₀ (ι k'⁻¹).toAdd) B
    rw [hU k'⁻¹] at e
    simpa only [map_inv, toAdd_inv, map_neg, translateForm_neg, add_comm,
      LinearMap.coe_restrictScalars] using e

/-- **`h = (1 - Π_D) 𝐇 (1 - Π_D)` commutes with the translations which fix `U`** (Supplement
`S-sec:symbols`, "Cosets"): `𝐇` commutes with them and `D` intertwines the translations of the
`0`-forms and the `1`-forms, which are orthogonal
(`IsIntertwiningMap.projCompress_orthogonal_range`). -/
theorem isIntertwiningMap_gaugeInvariantHessian {n : ℕ} [NeZero n] {U : Config N n}
    {φ₀ : H →+ Site n} (hU : ∀ k', translate U (φ₀ (ι k').toAdd) = U) :
    Representation.IsIntertwiningMap ((bondTranslationRep φ₀ hG).comp ι)
      ((bondTranslationRep φ₀ hG).comp ι) (gaugeInvariantHessian hG U) :=
  Representation.IsIntertwiningMap.projCompress_orthogonal_range (𝕜 := ℝ)
    (E := LieSpace.L2 hG (Fin 4 × Site n)) (F := LieSpace.L2 hG (Site n))
    (Representation.IsUnitary.comp isUnitary_bondTranslationRep ι)
    (isIntertwiningMap_levelHessian ι hU) (isIntertwiningMap_covariantDerivative ι hU)

omit [NeZero N] in
/-- **`D_V` commutes with the translations `T_p = ker ψ₀` which fix `V`**
(`isIntertwiningMap_covariantDerivative`). -/
theorem isKerIntertwining_covariantDerivative {n : ℕ} {a : ℂ} {V : Config N n}
    {φ₀ : H →+ Site n} {ψ₀ : AddChar H ℂ} (hV : ∀ y ∈ ψ₀.ker, translate V (φ₀ y) = V) :
    (siteTranslationRep φ₀ hG).IsKerIntertwining (bondTranslationRep φ₀ hG) ψ₀
      (covariantDerivative hG a V) :=
  isIntertwiningMap_covariantDerivative _ fun k' ↦ hV _ (Multiplicative.toAdd k').2

/-- **`𝐇 = Δ(V)` commutes with the translations `T_p = ker ψ₀` which fix `V`**
(`isIntertwiningMap_levelHessian`). -/
theorem isKerIntertwining_levelHessian {n : ℕ} [NeZero n] {V : Config N n} {φ₀ : H →+ Site n}
    {ψ₀ : AddChar H ℂ} (hV : ∀ y ∈ ψ₀.ker, translate V (φ₀ y) = V) :
    (bondTranslationRep φ₀ hG).IsKerIntertwining (bondTranslationRep φ₀ hG) ψ₀
      (levelHessian hG V) :=
  isIntertwiningMap_levelHessian _ fun k' ↦ hV _ (Multiplicative.toAdd k').2

end Levels

end WilsonLoop

end CoreLean

