module

public import CoreLean.RetainedLandauOperatorsWardCoefficients
public import CoreLean.SequenceSymmetry
public import CoreLean.WilsonLoop.Core.HessianDifferenceForm
public import CoreLean.WilsonLoop.Core.CompressedDrazin

/-!
# The operators of a step with an independent current

Supplement `S-prop:current-terms`, steps (a) and (b): at a pair `(U, J)` the operator `G₁` of Core
`def:landau-operators`(iv) has the inverse (`S-eq:g-one-inverse`)

`G₁⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π = h + DRD^* + 𝖺Q^*Q + X(U, J)`,
`X(U, j) = K(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)`,

with the gauge invariant part `h = (1 - Π_D) 𝐇 (1 - Π_D)` of the Hessian
(`S-eq:gauge-invariant-hessian`) and the Hessian difference `K(U, j)` (`S-eq:hessian-difference`),
and `Δ'_π(U, j)`, `Δ^{(2)}_π(U, j)` the operators of Core `def:landau-operators`(i), (iii) with an
independent fine `1`-form `j` in place of `J`, each linear in `j`.  The proof replaces `J` by `j`
to define the form `Δ^{(k)}(U, j)` of the step and the function `𝓕(U, j)` of
`S-eq:current-term-determinant`.

This file builds these operators on upstream's concrete layer (`PairConcrete.Data`, the complex
`1`-forms of `T^{(0)}` with the pairing `eq:pairing` and the compressed inverses), linear in `j`,
and proves that at the current `j = J(U)` the operator `G₁(U, j)` is `G₁`
(`stepG1_current`).  The outer inverses, `G₁(U, j)` and `(Q G₁(U, j) Q^*)⁻¹`, are taken block by
block, with the compressed Drazin inverse (`CompressedInverse.cdrazin`): they are upstream's
compressed inverses where those exist (`Data.LandauInvertible`, `stepG1_current_eq_G1`,
`stepH1_current_eq_H1`).  The inner inverses are upstream's (see the implementation notes).

## Main definitions

* `CoreLean.PairConcrete.currentPairing a B`: the form `⟨B(·, ·), j⟩` of a bilinear map `B` with
  values in `1`-forms, as a linear function of the current `j`.
* `CoreLean.PairConcrete.symOpLinear`: upstream's symmetric operator `symOp` of a form, as a linear
  map of the form; `symOp_map_of_isometry`: it is transported by isometries.
* `CoreLean.PairConcrete.Data.gaugeParameter`: `φ = (D^T D)⁻¹ D^T` on the compressed `0`-forms,
  with the Drazin inverse of the compressed `D^T D`; `Data.gaugeProjection`: `Π_D = D φ`.
* `CoreLean.PairConcrete.Data.gaugeInvariantHessian`: `h = (1 - Π_D)^T 𝐇 (1 - Π_D)`.
* `CoreLean.PairConcrete.Data.hessianDefectForm`: `T(j, λ, A) = ½ ⟨X_λ(A), j⟩`
  (`S-eq:hessian-defect`).
* `CoreLean.PairConcrete.Data.hessianDifference`: `K(U, j)`, the symmetric operator of the right
  side of `S-eq:hessian-difference` (`CoreLean.WilsonLoop.hessianDifferenceForm`).
* `CoreLean.PairConcrete.Data.deltaPiAt`, `Data.delta2At`, `Data.delta2piAt`: `Δ'_π(U, j)`,
  `Δ^{(2)}(U, j)`, `Δ^{(2)}_π(U, j)`.
* `CoreLean.PairConcrete.Data.stepDefect`: `X(U, j)`; `Data.stepG1Inv`, `Data.stepG1`,
  `Data.stepH1`: `G₁(U, j)⁻¹ = h + DRD^* + 𝖺Q^*Q + X(U, j)`, its compressed Drazin inverse
  `G₁(U, j)`, and `H₁(U, j) = G₁(U, j) Q^* (Q G₁(U, j) Q^*)⁻¹`.
* `CoreLean.PairConcrete.Data.LandauInvertible`: the inverses of Core `thm:landau-operators`
  exist at the pair.
* `CoreLean.PairConcrete.Data.gaugeInvariantHessianWith φ`, `Data.hessianDifferenceWith φ`,
  `Data.stepDefectWith φ`, `Data.stepG1InvWith φ`, `Data.stepG1With φ`: `h`, `K(U, j)`, `X(U, j)`,
  `G₁(U, j)⁻¹` and `G₁(U, j)` for an arbitrary gauge parameter `φ` in place of `(D^*D)ᴰ D^*`; at
  `φ = gaugeParameter` they are the operators above, by definition
  (`Data.stepG1With_gaugeParameter`, …).

All operators are linear in `j`, and at `j = J` they are upstream's (`Data.deltaPiAt_current`,
`Data.delta2At_current`, `Data.delta2piAt_current`); `Δ'_π(U, j)` is upstream's `Δ'_π` at the
pair `(U, j)` (`Data.deltaPiAt_eq_DeltaPi`), and upstream's forms `betaPi`, `beta2` are
`currentPairing`s (`Data.betaPi_eq_currentPairing`, `Data.beta2_eq_currentPairing`).

## Main statements

* `CoreLean.PairConcrete.Data.hessianDifference_form`, `Data.deltaPiAt_form`, `Data.delta2At_form`:
  the forms of `K(U, j)`, `Δ'_π(U, j)` and `Δ^{(2)}(U, j)`.
* `CoreLean.PairConcrete.defect1_D0L_sub_defect1_D0L`: `X_λ(Dμ) - X_μ(Dλ) = 2 D(i[λ, μ])`, and
  `Data.hessianDifferenceForm_apply_sub_apply_swap`: the antisymmetric part of the form of
  `S-eq:hessian-difference` is `⟨D(i[φ_{A'}, φ_A]), j⟩`.

* `CoreLean.PairConcrete.Data.pairForm1_hessLin_D0L_apply`: **`S-eq:hessian-defect`** on
  the compressed forms, `⟨A, 𝐇 D φ B⟩ = T(J(U), φ B, A)` for every gauge parameter `φ` with values
  in `𝔤^c`, from upstream's `WalkLocal.retainedLandauPhysicalWard`;
  `Data.pairForm1_hessianDifferenceWith_current`, `Data.ckern_stepG1InvWith_current`,
  `Data.stepG1With_current`: **`G₁(U, J(U)) = G₁`** for every such `φ`, and the statements below
  are their instances at `φ = (D^*D)ᴰ D^*`.
* `CoreLean.PairConcrete.Data.pairForm1_hessLin_gaugeProjection`: the instance at `φ`.
* `CoreLean.PairConcrete.Data.pairForm1_hessianDifference_current`: the form of `K(U, J(U))` is
  that of `𝐇 - h` on the `𝔤^c`-valued forms (`S-eq:hessian-difference`), an instance of
  `CoreLean.WilsonLoop.hessianDifferenceForm_eq_sub`.
* `CoreLean.PairConcrete.Data.ckern_stepG1Inv_current`, `Data.stepG1_current`,
  `Data.stepH1_current`: **`G₁(U, J(U)) = G₁`** (`S-eq:g-one-inverse`), and the same for `H₁`,
  all by compressed Drazin inverses;
  `Data.stepG1_current_eq_G1`, `Data.stepH1_current_eq_H1`: `G₁(U, J(U))` and `H₁(U, J(U))` are
  upstream's `G₁` and `H₁` where the inverses of Core `thm:landau-operators` exist.
* `CoreLean.QLieC.piF0_mem`: the compressed `0`-forms have their values in `𝔤^c`.

## Implementation notes

* **Which inverses are taken block by block.**  Only the outer inverses `G₁(U, j)` (`stepG1`) and
  `(Q G₁(U, j) Q^*)⁻¹` (`stepH1`), and the gauge parameter `φ` of the source's step
  (`gaugeParameter`), are compressed Drazin inverses.  The operator `G₁(U, j)⁻¹` which `stepG1`
  inverts still contains upstream's global compressed inverses `G'`, `R`, `λ_A`, `𝒫`, `G_π` and
  `H` (that of `G_π`), through `DRD^*`, `Δ'_π(U, j)` and `Δ^{(2)}_π(U, j)`; they are the
  source's where they exist, and whether they exist on the configurations where `stepG1` is used
  is part of the discharge of `Data.LandauInvertible`.
* **`Δ^{(2)}(U, j)`.**  In Core `def:landau-operators`(iii) the current enters `Δ^{(2)}` twice:
  in the pairing `2 ⟨H 𝖢^{(2)}(A), 𝐉⟩` and in `H = G_π Q^*(Q G_π Q^*)⁻¹`, through
  `G_π = (Δ_𝖺 - Δ'_π)⁻¹`.  The Supplement says that `Δ^{(2)}_π(U, j)` is linear in `j`; this holds
  when `j` replaces the current in the pairing only, `H` being that of the pair.  `delta2At` is
  that operator; at `j = J(U)` it is upstream's `Delta2` (`delta2At_current`).
* **`K(U, j)` is symmetric.**  The form of `S-eq:hessian-difference` is not symmetric for
  `j ≠ J(U)` (`WilsonLoop.hessianDifferenceForm_apply_sub_apply_swap`); `K(U, j)` is the operator
  of its symmetric part, as every operator of Core `def:landau-operators` and as the real
  `WilsonLoop.hessianDifference`.  At `j = J(U)` the form is symmetric on the `𝔤^c`-valued forms
  (`WilsonLoop.hessianDifferenceForm_apply_swap`), so that nothing changes there.  In general the
  antisymmetric part is `⟨D(i[φ_{A'}, φ_A]), j⟩`
  (`Data.hessianDifferenceForm_apply_sub_apply_swap`); informally, `⟨i[φ_{A'}, φ_A], D^T j⟩`,
  zero on the currents with `D^T j = 0` (not proved here).
* **`φ`.**  The source defines `φ = (D^T D)⁻¹ D^T` and `Π_D = D φ` where `D` is injective
  (Supplement `S-sec:symbols`, "The operators"), and inverts fibrewise on the cosets `𝒪 ≠ ℤp`
  where it is not ("Cosets": at `U = 1` the kernel of `D` consists of the constant `0`-forms).
  We invert the compressed `D^T D` (upstream's `ckern`, with the transpose `D^*` for the bilinear
  pairing `eq:pairing`) by its Drazin inverse (`Module.End.drazinInverse`), which is its inverse
  on every invariant subspace on which it is injective
  (`Module.End.apply_drazinInverse_apply_of_mem`), in particular on the fibres where the source
  inverts it, and upstream's compressed inverse `cinv` where that is invertible
  (`Data.gaugeParameter_eq_cinv`).  The compressed inverse alone vanishes identically as soon as
  `D` has a kernel on the compressed forms, at `U = 1` for instance.  The Moore–Penrose inverse is
  not used: the transpose is that of a bilinear pairing, the configurations are complex, and
  `φ` is to be holomorphic in them on the fibres where the compressed `D^T D` is invertible.
  There the Drazin inverse is the inverse of the block, which is holomorphic, while the
  Moore–Penrose inverse involves complex conjugation.  Neither is holomorphic across a jump of
  the kernel.
* **`h`.**  `h` and `K(U, j)` are the symmetric operators of their forms
  (upstream's `symOp`), as `Δ'_π` and `Δ^{(2)}`.  The identity `G₁(U, J(U)) = G₁` uses no property
  of `φ` beyond its values in `𝔤^c`: on the compressed forms `𝐇 - h` and `K(U, J(U))` have the same
  form for every `φ`, by the gauge invariance of the action (`S-eq:hessian-defect`) and the
  symmetry of `𝐇` (`CoreLean.WilsonLoop.hessianDifferenceForm_eq_sub`).
* The real counterparts on the `ℓ²` spaces of `𝔤`-valued forms are in
  `Core/HessianDifference.lean` (`CoreLean.WilsonLoop.hessianDifference`, with `φ = D⁺`); both
  are instances of the same form `CoreLean.WilsonLoop.hessianDifferenceForm`.

## References

* Supplement `S-prop:current-terms` (steps (a), (b)), `S-eq:g-one-inverse`, `S-eq:step-form`,
  `S-eq:gauge-invariant-hessian`, `S-eq:hessian-defect`, `S-eq:hessian-difference`.
* Core `def:landau-operators`, `def:operators`(iv), `thm:landau-operators`(iv).
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean.QLieC

open SequenceOperators

/-- The compressed `0`-forms have their values in `𝔤^c`. -/
theorem piF0_mem {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} (ΩD : Set (Site n))
    (l : Form0 N n) (x : Site n) : piF0 hG ΩD l x ∈ G.lieC := by
  by_cases hx : x ∈ ΩD
  · simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_mem hx]
    exact proj_mem hG _
  · simp only [piF0, LinearMap.coe_mk, AddHom.coe_mk, Set.indicator_of_notMem hx]
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)

end CoreLean.QLieC

namespace CoreLean.SequenceOperators

/-- **At a configuration in `G^c`, `D_U` maps the `𝔤^c`-valued `0`-forms to `𝔤^c`-valued
`1`-forms**: `(D_Uλ)_μ(x) = a⁻¹(Ad_{U_μ(x)} λ(x + e_μ) - λ(x))`. -/
theorem D0L_apply_mem_lieC {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {a : ℂ}
    {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified) {l : Form0 N n}
    (hl : ∀ x, l x ∈ G.lieC) (μ : Fin 4) (x : Site n) :
    D0L a U l μ x ∈ G.lieC :=
  (GaugeGroup.lieCSubmodule hG).smul_mem _
    ((GaugeGroup.lieCSubmodule hG).sub_mem (GaugeGroup.Ad_mem_lieC hG (hU μ x) (hl _)) (hl x))

end CoreLean.SequenceOperators

namespace CoreLean.PairConcrete

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators
  CompressedInverse CriticalSequence

variable {N : ℕ}

/-! ### Generalities -/

section General

variable {M M' : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  {n : ℕ} [NeZero n] (a : ℂ)

/-- **The pairing of a bilinear map with a current**: for `B : M → M' → Ω¹`, the bilinear form
`(x, y) ↦ ⟨B(x, y), j⟩` (`eq:pairing`), as a linear function of the current `j`.  Upstream's
`betaPi` and `beta2` are of this form. -/
def currentPairing (B : M →ₗ[ℂ] M' →ₗ[ℂ] Form1 N n) : Form1 N n →ₗ[ℂ] M →ₗ[ℂ] M' →ₗ[ℂ] ℂ where
  toFun j := B.compr₂ ((pairForm1 a).flip j)
  map_add' j j' := by ext; simp
  map_smul' c j := by ext; simp

@[simp]
theorem currentPairing_apply (B : M →ₗ[ℂ] M' →ₗ[ℂ] Form1 N n) (j : Form1 N n) (x : M) (y : M') :
    currentPairing a B j x y = pairForm1 a (B x y) j :=
  rfl

end General

section DefectAntisymm

variable {n : ℕ}

/-- **The antisymmetric part of the gauge defect along gradients**:
`X_λ(D μ) - X_μ(D λ) = 2 D(i[λ, μ])`, for the gauge defect `X_λ(A)(b) = i[λ(b_-), A(b)] -
i[A(b), Ad(U_b) λ(b_+)]` (upstream's `defect1`) and the covariant derivative `D = D_U` at any
spacing `a`.  It is the Leibniz rule of `D` for the bracket. -/
theorem defect1_D0L_sub_defect1_D0L (a : ℂ) (U : Config N n) (l l' : Form0 N n) :
    defect1 U l (D0L a U l') - defect1 U l' (D0L a U l) =
      (2 : ℂ) • D0L a U (fun x ↦ Complex.I • brk (l x) (l' x)) := by
  funext μ x
  simp only [defect1, LinearMap.mk₂_apply, D0L, LinearMap.coe_mk, AddHom.coe_mk, D0, Dfw,
    Pi.sub_apply, Pi.smul_apply, Ad_smul, Ad_brk]
  simp only [brk, smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]
  module

end DefectAntisymm

section SymOpLinear

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
  (BE : BilinForm ℂ E) (hE : BE.Nondegenerate)

/-- Upstream's symmetric operator `symOp BE hE β` of a form `β` (the operator of `½ (β + β^T)`
relative to `BE`), as a linear map of `β`: the composite of the symmetrisation and of the inverse
of `BE.toDual hE`. -/
def symOpLinear : BilinForm ℂ E →ₗ[ℂ] E →ₗ[ℂ] E :=
  LinearMap.llcomp ℂ E (Module.Dual ℂ E) E (BE.toDual hE).symm.toLinearMap ∘ₗ
    ((2 : ℂ)⁻¹ • (LinearMap.id + (LinearMap.lflip (R₀ := ℂ)).toLinearMap) :
      BilinForm ℂ E →ₗ[ℂ] BilinForm ℂ E)

@[simp]
theorem symOpLinear_apply (β : BilinForm ℂ E) : symOpLinear BE hE β = symOp BE hE β :=
  rfl

variable {BE hE} {E' : Type*} [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E']
  {BE' : BilinForm ℂ E'} {hE' : BE'.Nondegenerate}

/-- **The symmetric operator is transported by isometries**: if a linear equivalence `e` carries
`BE` to `BE'` and `β` to `β'`, then `symOp BE' β' (e A) = e (symOp BE β A)`.  The symmetrised
version, with only `β + β^T` carried, is upstream's
`RetainedSmallField.SignedPerm.symOp_conj_sym`. -/
theorem symOp_map_of_isometry (e : E ≃ₗ[ℂ] E') (he : ∀ x y, BE' (e x) (e y) = BE x y)
    {β : BilinForm ℂ E} {β' : BilinForm ℂ E'} (hβ : ∀ x y, β' (e x) (e y) = β x y) (A : E) :
    symOp BE' hE' β' (e A) = e (symOp BE hE β A) := by
  refine sub_eq_zero.1 (hE'.1 _ fun y ↦ ?_)
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [LinearMap.map_sub₂, symOp_spec, he, symOp_spec, hβ, hβ, sub_self]

/-- `symOpLinear` is transported by isometries (`symOp_map_of_isometry`). -/
theorem symOpLinear_map_of_isometry (e : E ≃ₗ[ℂ] E') (he : ∀ x y, BE' (e x) (e y) = BE x y)
    {β : BilinForm ℂ E} {β' : BilinForm ℂ E'} (hβ : ∀ x y, β' (e x) (e y) = β x y) (A : E) :
    symOpLinear BE' hE' β' (e A) = e (symOpLinear BE hE β A) :=
  symOp_map_of_isometry (hE := hE) (hE' := hE') e he hβ A

end SymOpLinear

/-! ### The operators at a pair with an independent current -/

namespace Data

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **The gauge parameter** `φ_A = (D^T D)⁻¹ D^T A` (Supplement `S-eq:hessian-difference`), with
`D = D_U`, its transpose `D^*` for `eq:pairing`, and the compressed Drazin inverse of `D^* D` on
the compressed `0`-forms (`CompressedInverse.cdrazin`).  It is the inverse of `D^* D` on every
invariant space of compressed forms on which the compressed `D^* D` is injective (with a bilinear
transpose this may fail where `D` is injective, on isotropic vectors), as on the fibres of the
cosets `𝒪 ≠ ℤp` of Supplement `S-sec:symbols` ("Cosets") at `U = 1` with `Ω_D` the torus; it is
upstream's compressed inverse where that is invertible (`gaugeParameter_eq_cinv`). -/
def gaugeParameter : F1 →ₗ[ℂ] F0 :=
  cdrazin (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) ∘ₗ Ds1L (aC S) d.U

omit [NeZero N] in
/-- **Where the compressed `D^* D` is invertible, `φ` is upstream's compressed inverse of it.** -/
theorem gaugeParameter_eq_cinv
    (h : IsUnit (ckern (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U))) :
    d.gaugeParameter hG =
      cinv (piF0 hG d.ΩD) (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) ∘ₗ Ds1L (aC S) d.U := by
  rw [gaugeParameter, cdrazin_eq_cinv_of_isUnit h]

/-- **`Π_D = D φ = D (D^T D)⁻¹ D^T`** (Supplement `S-sec:symbols`, "The operators"). -/
def gaugeProjection : Module.End ℂ F1 :=
  D0L (aC S) d.U ∘ₗ d.gaugeParameter hG

omit [NeZero N] in
theorem gaugeProjection_apply (A : F1) :
    d.gaugeProjection hG A = D0L (aC S) d.U (d.gaugeParameter hG A) :=
  rfl

/-- The form `(A', A) ↦ ⟨(1 - Π_D) A', 𝐇 (1 - Π_D) A⟩` of the gauge invariant part of the
Hessian. -/
def gaugeInvariantHessianForm : BilinForm ℂ F1 :=
  (pairForm1 (aC S)).compl₁₂ (1 - d.gaugeProjection hG)
    (hessLin (aC S) hG (aC_ne S) d.U ∘ₗ (1 - d.gaugeProjection hG))

/-- **The gauge invariant part of the Hessian** `h = (1 - Π_D)^T 𝐇 (1 - Π_D)` (Supplement
`S-eq:gauge-invariant-hessian`), the symmetric operator of its form `gaugeInvariantHessianForm`. -/
def gaugeInvariantHessian : Module.End ℂ F1 :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) (d.gaugeInvariantHessianForm hG)

/-- **The form `T(j, λ, A) = ½ ⟨X_λ(A), j⟩`** of Supplement `S-eq:hessian-defect`,
`X_λ(A)(b) = i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)]` (upstream's `defect1`), linear in the
current `j`. -/
def hessianDefectForm : F1 →ₗ[ℂ] F0 →ₗ[ℂ] F1 →ₗ[ℂ] ℂ :=
  (2 : ℂ)⁻¹ • currentPairing (aC S) (defect1 d.U)

omit [NeZero N] in
@[simp]
theorem hessianDefectForm_apply (j : F1) (l : F0) (A : F1) :
    d.hessianDefectForm j l A = 2⁻¹ * pairForm1 (aC S) (defect1 d.U l A) j :=
  rfl

/-- **The Hessian difference with an independent current** `K(U, j)` (Supplement
`S-eq:hessian-difference`, `S-eq:g-one-inverse`): the symmetric operator (upstream's `symOp`) of
the form `β(A', A) = T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})`
(`WilsonLoop.hessianDifferenceForm`), that is of its symmetric part (`hessianDifference_form`),
linear in `j`.  The source's form is not symmetric for `j ≠ J(U)`
(`WilsonLoop.hessianDifferenceForm_apply_sub_apply_swap`); we take its symmetric part, as for
every operator of Core `def:landau-operators`, and as the real `WilsonLoop.hessianDifference`.
At `j = J(U)` the form is symmetric on the `𝔤^c`-valued forms and `K(U, J(U))` is `𝐇 - h` there
(`pairForm1_hessianDifference_current`). -/
def hessianDifference : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ∘ₗ
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG) ∘ₗ
      d.hessianDefectForm

omit [NeZero N] in
/-- **The form of `K(U, j)`**: `⟨A', K(U, j) A⟩ = ½ (β(A', A) + β(A, A'))`, the symmetric part of
the form `β` of `S-eq:hessian-difference`. -/
theorem hessianDifference_form (j A' A : F1) :
    pairForm1 (aC S) A' (d.hessianDifference hG j A) =
      2⁻¹ * (WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
          (d.hessianDefectForm j) A' A +
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
          (d.hessianDefectForm j) A A') := by
  rw [pairForm1_symm, hessianDifference, LinearMap.comp_apply, LinearMap.comp_apply,
    symOpLinear_apply, symOp_spec, add_comm]

omit [NeZero N] in
/-- **The antisymmetric part of the form of `S-eq:hessian-difference`**:
`β(A', A) - β(A, A') = ⟨D(i[φ_{A'}, φ_A]), j⟩`.  At `j = J(U)` the form is symmetric
(`WilsonLoop.hessianDifferenceForm_apply_swap`).  Informally (not proved here), the right side is
`⟨i[φ_{A'}, φ_A], D^T j⟩`, which vanishes for the currents with `D^T j = 0`; the leg `j₁` of
`S-eq:current-leg` should be one (`D^T 𝐇(1) = 0`), so that the symmetric part `K(U, j)` would
be the source's form along it. -/
theorem hessianDifferenceForm_apply_sub_apply_swap (j A' A : F1) :
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm j) A' A -
      WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm j) A A' =
      pairForm1 (aC S) (D0L (aC S) d.U fun x ↦
        Complex.I • brk (d.gaugeParameter hG A' x) (d.gaugeParameter hG A x)) j := by
  rw [WilsonLoop.hessianDifferenceForm_apply_sub_apply_swap, hessianDefectForm_apply,
    hessianDefectForm_apply, ← mul_sub, ← LinearMap.sub_apply, ← map_sub,
    defect1_D0L_sub_defect1_D0L, map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ two_ne_zero, one_mul]

/-- **`Δ'_π(U, j)`** (Core `def:landau-operators`(i) with `j` in place of `J`): the symmetric
operator with `⟨A, Δ'_π(U, j) A⟩ = ⟨X(A), j⟩`, linear in `j`. -/
def deltaPiAt : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ∘ₗ
    currentPairing (aC S) (gaugeDefect S hG d)

omit [NeZero N] in
/-- Upstream's form `β_π(A, B) = ⟨X(A, B), J⟩` of `Δ'_π` is `currentPairing` at the current of the
pair. -/
theorem betaPi_eq_currentPairing :
    betaPi S hG d = currentPairing (aC S) (gaugeDefect S hG d) d.J :=
  rfl

omit [NeZero N] in
/-- `Δ'_π(U, j)` is upstream's `Δ'_π` at the pair `(U, j)`: the current enters `Δ'_π` only through
the pairing. -/
theorem deltaPiAt_eq_DeltaPi (j : F1) : d.deltaPiAt hG j = DeltaPi S hG { d with J := j } :=
  rfl

omit [NeZero N] in
/-- At the current of the pair, `Δ'_π(U, j)` is upstream's `Δ'_π`. -/
theorem deltaPiAt_current : d.deltaPiAt hG d.J = DeltaPi S hG d :=
  rfl

/-- **The form of `Δ'_π(U, j)`** (Core `def:landau-operators`(i)):
`⟨A, Δ'_π(U, j) A⟩ = ⟨X(A), j⟩`. -/
theorem deltaPiAt_form (j A : F1) :
    pairForm1 (aC S) A (d.deltaPiAt hG j A) = pairForm1 (aC S) (gaugeDefect S hG d A A) j := by
  rw [deltaPiAt_eq_DeltaPi]
  exact DeltaPi_form S hG { d with J := j } A

/-- **`Δ^{(2)}(U, j)`** (Core `def:landau-operators`(iii) with `j` in place of `J` in the pairing):
the symmetric operator with `⟨A, Δ^{(2)}(U, j) A⟩ = 2 ⟨H 𝖢^{(2)}(A), j⟩`, linear in `j`.

The reading: `j` replaces the current only in the pairing, and `H = G_π Q^*(Q G_π Q^*)⁻¹` is that
of the pair `(U, J)`.  In Core `def:landau-operators` `H` depends on `J` through
`G_π = (Δ_𝖺 - Δ'_π)⁻¹`; the Supplement's claim (`S-eq:g-one-inverse`) that `Δ^{(2)}_π(U, j)` is
linear in `j` holds under this reading only. -/
def delta2At : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ∘ₗ
    currentPairing (aC S) ((C2 S d.inN d.log d.U).compr₂ ((2 : ℂ) • Hpi S hG d))

/-- Upstream's form `β_2(A, B) = 2 ⟨H 𝖢^{(2)}(A, B), J⟩` of `Δ^{(2)}` is `currentPairing` at the
current of the pair. -/
theorem beta2_eq_currentPairing :
    beta2 S hG d =
      currentPairing (aC S) ((C2 S d.inN d.log d.U).compr₂ ((2 : ℂ) • Hpi S hG d)) d.J :=
  rfl

/-- At the current of the pair, `Δ^{(2)}(U, j)` is upstream's `Δ^{(2)}`. -/
theorem delta2At_current : d.delta2At hG d.J = Delta2 S hG d :=
  rfl

/-- **The form of `Δ^{(2)}(U, j)`** (Core `def:landau-operators`(iii)):
`⟨A, Δ^{(2)}(U, j) A⟩ = 2 ⟨H 𝖢^{(2)}(A), j⟩`, with `H` that of the pair. -/
theorem delta2At_form (j A : F1) :
    pairForm1 (aC S) A (d.delta2At hG j A) =
      2 * pairForm1 (aC S) (Hpi S hG d (C2 S d.inN d.log d.U A A)) j := by
  rw [pairForm1_symm, delta2At, LinearMap.comp_apply, symOpLinear_apply, symOp_diag,
    currentPairing_apply, LinearMap.compr₂_apply, LinearMap.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- **`Δ^{(2)}_π(U, j) = 𝒫^T Δ^{(2)}(U, j) 𝒫`**, linear in `j`. -/
def delta2piAt : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  ((LinearMap.llcomp ℂ F1 F1 F1 (PcalT S hG d)).comp
    ((LinearMap.llcomp ℂ F1 F1 F1).flip (Pcal S hG d))).comp (d.delta2At hG)

theorem delta2piAt_apply (j : F1) :
    d.delta2piAt hG j = PcalT S hG d ∘ₗ d.delta2At hG j ∘ₗ Pcal S hG d :=
  rfl

/-- At the current of the pair, `Δ^{(2)}_π(U, j)` is upstream's `Δ^{(2)}_π`. -/
theorem delta2piAt_current : d.delta2piAt hG d.J = Delta2pi S hG d :=
  rfl

/-- **`X(U, j) = K(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)`** (Supplement `S-eq:g-one-inverse`),
linear in `j`. -/
def stepDefect : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  d.hessianDifference hG - d.deltaPiAt hG - d.delta2piAt hG

/-- **`G₁(U, j)⁻¹ = h + DRD^* + 𝖺Q^*Q + X(U, j)`** (Supplement `S-eq:g-one-inverse`), the operator
which `G₁(U, j)` inverts on the compressed forms. -/
def stepG1Inv (j : F1) : Module.End ℂ F1 :=
  d.gaugeInvariantHessian hG + DRD S hG d + constraintOp S d.inN d.log d.U (d.aa : ℂ) +
    d.stepDefect hG j

/-- **`G₁(U, j) = (h + DRD^* + 𝖺Q^*Q + X(U, j))⁻¹`** on the compressed forms (Supplement
`S-prop:current-terms`, step (b)), with the compressed Drazin inverse, so that it is the inverse
on every block on which the compressed operator is injective (the inverses inside `DRD^*` and
`X(U, j)` are upstream's global ones); at `j = J(U)` it is the Drazin form
of upstream's `G₁` (`stepG1_current`), and upstream's `G₁` where that exists
(`stepG1_current_eq_G1`). -/
def stepG1 (j : F1) : Module.End ℂ F1 :=
  cdrazin (piF1 hG d.ΩD) (d.stepG1Inv hG j)

/-- **`H₁(U, j) = G₁(U, j) Q^* (Q G₁(U, j) Q^*)⁻¹`**, with the compressed Drazin inverse of
`Q G₁(U, j) Q^*` (`CompressedInverse.hdrazin`). -/
def stepH1 (j : F1) : (LBond S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] F1 :=
  hdrazin (piFun hG (LBond S)) (d.stepG1 hG j) (Qseq S d.inN d.log d.U)
    (QseqStar S d.inN d.log d.U)

/-- Where the compressed `G₁(U, j)⁻¹` is invertible, `G₁(U, j)` is its compressed inverse. -/
theorem stepG1_eq_cinv (j : F1) (h : IsUnit (ckern (piF1 hG d.ΩD) (d.stepG1Inv hG j))) :
    d.stepG1 hG j = cinv (piF1 hG d.ΩD) (d.stepG1Inv hG j) :=
  cdrazin_eq_cinv_of_isUnit h

/-- Where `Q G₁(U, j) Q^*` is invertible on the compressed functions, `H₁(U, j)` is upstream's
`Hop` of `G₁(U, j)`. -/
theorem stepH1_eq_Hop (j : F1) (h : IsUnit (ckern (piFun hG (LBond S))
      (Qseq S d.inN d.log d.U ∘ₗ d.stepG1 hG j ∘ₗ QseqStar S d.inN d.log d.U))) :
    d.stepH1 hG j = Hop (piFun hG (LBond S)) (d.stepG1 hG j) (Qseq S d.inN d.log d.U)
      (QseqStar S d.inN d.log d.U) :=
  hdrazin_eq_Hop_of_isUnit h

/-- **The outer inverses of Core `def:landau-operators`(iv) exist** at the pair: the compressed
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π`, whose compressed inverse is `G_1`, and the compressed `Q G_1 Q^*`, whose
inverse enters `H_1` and the form of the unit lattice, are invertible.  Where they are, the
inverses taken block by block (`stepG1`, `stepH1`, `WilsonLoop.unitFormOf`) are upstream's.

`G_1` and `H_1` are defined in Core `def:landau-operators`(iv); in the setting of Core
`thm:landau-operators` (Dirichlet domains, `𝖺 = 1`) they exist by (i), `G_1` and `Q G_1 Q^*` are
positive definite at gauge fields with `J = J(U)` by (iv), and `(Q G_1 Q^*)⁻¹` is bounded by (iii).
On the cosets of the torus of the Supplement the theorem does not apply as it stands; there the
source is `S-prop:current-terms`(c) ("`G(1)⁻¹` positive") with continuity in `U`. -/
structure LandauInvertible : Prop where
  /-- The compressed `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is invertible. -/
  isUnit_G1 : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d))
  /-- The compressed `Q G_1 Q^*` is invertible. -/
  isUnit_QG1Q : IsUnit (ckern (piFun hG (LBond S))
    (Qseq S d.inN d.log d.U ∘ₗ G1 S hG d ∘ₗ QseqStar S d.inN d.log d.U))

section With

variable (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S))

/-- **The form of `h` for a gauge parameter `φ`**: `(A', A) ↦ ⟨(1 - Dφ) A', 𝐇 (1 - Dφ) A⟩`. -/
def gaugeInvariantHessianFormWith : BilinForm ℂ F1 :=
  (pairForm1 (aC S)).compl₁₂ (1 - D0L (aC S) d.U ∘ₗ φ)
    (hessLin (aC S) hG (aC_ne S) d.U ∘ₗ (1 - D0L (aC S) d.U ∘ₗ φ))

/-- **The gauge invariant part of the Hessian for a gauge parameter `φ`**:
`h_φ = (1 - Dφ)^T 𝐇 (1 - Dφ)` (Supplement `S-eq:gauge-invariant-hessian` with `φ` in place of
`(D^*D)⁻¹D^*`), the symmetric operator of its form `gaugeInvariantHessianFormWith`. -/
def gaugeInvariantHessianWith : Module.End ℂ F1 :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    (d.gaugeInvariantHessianFormWith hG φ)

theorem gaugeInvariantHessianFormWith_apply (A' A : F1) :
    d.gaugeInvariantHessianFormWith hG φ A' A =
      pairForm1 (aC S) (A' - D0L (aC S) d.U (φ A'))
        (hessLin (aC S) hG (aC_ne S) d.U (A - D0L (aC S) d.U (φ A))) :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, the form of `h_φ` is that of `h`. -/
theorem gaugeInvariantHessianFormWith_gaugeParameter :
    d.gaugeInvariantHessianFormWith hG (d.gaugeParameter hG) = d.gaugeInvariantHessianForm hG :=
  rfl

/-- **The Hessian difference for a gauge parameter `φ`** `K_φ(U, j)` (Supplement
`S-eq:hessian-difference` with `φ` in place of `(D^*D)⁻¹D^*`): the symmetric operator of the form
`β(A', A) = T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})`, linear in `j`. -/
def hessianDifferenceWith : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) ∘ₗ
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ ∘ₗ d.hessianDefectForm

/-- **`X_φ(U, j) = K_φ(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)`** (Supplement `S-eq:g-one-inverse`
with the gauge parameter `φ`), linear in `j`. -/
def stepDefectWith : F1 →ₗ[ℂ] Module.End ℂ F1 :=
  d.hessianDifferenceWith φ - d.deltaPiAt hG - d.delta2piAt hG

/-- **`G₁(U, j)⁻¹ = h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, j)`** for the gauge parameter `φ` (Supplement
`S-eq:g-one-inverse`). -/
def stepG1InvWith (j : F1) : Module.End ℂ F1 :=
  d.gaugeInvariantHessianWith hG φ + DRD S hG d + constraintOp S d.inN d.log d.U (d.aa : ℂ) +
    d.stepDefectWith hG φ j

/-- **`G₁(U, j)` for the gauge parameter `φ`**: the compressed Drazin inverse of
`h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, j)` (Supplement `S-prop:current-terms`, step (b)). -/
def stepG1With (j : F1) : Module.End ℂ F1 :=
  cdrazin (piF1 hG d.ΩD) (d.stepG1InvWith hG φ j)

/-- At `φ = (D^*D)ᴰ D^*`, `h_φ` is the gauge invariant part of the Hessian of the step. -/
theorem gaugeInvariantHessianWith_gaugeParameter :
    d.gaugeInvariantHessianWith hG (d.gaugeParameter hG) = d.gaugeInvariantHessian hG :=
  rfl

omit [NeZero N] in
/-- At `φ = (D^*D)ᴰ D^*`, `K_φ(U, j)` is the Hessian difference of the step. -/
theorem hessianDifferenceWith_gaugeParameter :
    d.hessianDifferenceWith (d.gaugeParameter hG) = d.hessianDifference hG :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `X_φ(U, j)` is `X(U, j)` of the step. -/
theorem stepDefectWith_gaugeParameter :
    d.stepDefectWith hG (d.gaugeParameter hG) = d.stepDefect hG :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `G₁(U, j)⁻¹` is that of the step. -/
theorem stepG1InvWith_gaugeParameter (j : F1) :
    d.stepG1InvWith hG (d.gaugeParameter hG) j = d.stepG1Inv hG j :=
  rfl

/-- At `φ = (D^*D)ᴰ D^*`, `G₁(U, j)` is that of the step. -/
theorem stepG1With_gaugeParameter (j : F1) :
    d.stepG1With hG (d.gaugeParameter hG) j = d.stepG1 hG j :=
  rfl

/-! ### At the current of the pair, for every gauge parameter with values in `𝔤^c` -/

variable {hG d φ}

/-- **`S-eq:hessian-defect` for a gauge parameter with values in `𝔤^c`**: at a configuration in
`G^c` and its current, `⟨A, 𝐇 D φ B⟩ = T(J(U), φ_B, A)` for every `𝔤^c`-valued `A`, from
upstream's `WalkLocal.retainedLandauPhysicalWard`. -/
theorem pairForm1_hessLin_D0L_apply (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) {A : F1} (hA : ∀ μ x, A μ x ∈ G.lieC) (B : F1) :
    pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) d.U (D0L (aC S) d.U (φ B))) =
      d.hessianDefectForm (current (aC S) hG d.U) (φ B) A := by
  rw [pairForm1_apply, hessianDefectForm_apply, pairForm1_apply]
  exact (WalkLocal.retainedLandauPhysicalWard (aC S) hG (aC_ne S) d.U hU _ (hφ B) A hA).2

/-- **The Hessian difference at the current, for a gauge parameter with values in `𝔤^c`**
(Supplement `S-eq:hessian-difference`): at a configuration in `G^c`, on the `𝔤^c`-valued forms,
`⟨A', K_φ(U, J(U)) A⟩ = ⟨A', (𝐇 - h_φ) A⟩`. -/
theorem pairForm1_hessianDifferenceWith_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) {A' A : F1} (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pairForm1 (aC S) A' (d.hessianDifferenceWith φ (current (aC S) hG d.U) A) =
      pairForm1 (aC S) A' (hessLin (aC S) hG (aC_ne S) d.U A) -
        pairForm1 (aC S) A' (d.gaugeInvariantHessianWith hG φ A) := by
  set H := hessLin (aC S) hG (aC_ne S) d.U
  have hH (X) (hX : X ∈ lieForms hG) (Y) (hY : Y ∈ lieForms hG) :
      pairForm1 (aC S) X (H Y) = pairForm1 (aC S) Y (H X) := by
    rw [pairForm1_apply, pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) d.U hX hY
  have hK {X Y : F1} (hX : X ∈ lieForms hG) (hY : Y ∈ lieForms hG) :=
    WilsonLoop.hessianDifferenceForm_eq_sub (pairForm1 (aC S)) H (lieForms hG) hH
      (D0L (aC S) d.U) φ (fun A _ ↦ SequenceOperators.D0L_apply_mem_lieC hG hU (hφ A))
      (d.hessianDefectForm (current (aC S) hG d.U))
      (fun X hX B _ ↦ pairForm1_hessLin_D0L_apply hU hφ hX B) hX hY
  have hsymm (j A' A : F1) : pairForm1 (aC S) A' (d.hessianDifferenceWith φ j A) =
      2⁻¹ * (WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm j) A' A +
        WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm j) A A') := by
    rw [pairForm1_symm, hessianDifferenceWith, LinearMap.comp_apply, LinearMap.comp_apply,
      symOpLinear_apply, symOp_spec, add_comm]
  rw [hsymm, hK hA' hA, hK hA hA', pairForm1_symm _ A' (d.gaugeInvariantHessianWith hG φ A),
    gaugeInvariantHessianWith, symOp_spec, hH A hA A' hA', gaugeInvariantHessianFormWith_apply,
    gaugeInvariantHessianFormWith_apply]
  ring

/-- On the compressed forms, `h_φ + K_φ(U, J(U))` is the Hessian, for every gauge parameter `φ`
with values in `𝔤^c`: at a configuration in `G^c`, `π (h_φ + K_φ(U, J(U))) π = π 𝐇 π`. -/
theorem piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) (hφ : ∀ A x, φ A x ∈ G.lieC) :
    piF1 hG d.ΩD ∘ₗ (d.gaugeInvariantHessianWith hG φ +
        d.hessianDifferenceWith φ (current (aC S) hG d.U)) ∘ₗ piF1 hG d.ΩD =
      piF1 hG d.ΩD ∘ₗ hessLin (aC S) hG (aC_ne S) d.U ∘ₗ piF1 hG d.ΩD := by
  refine LinearMap.ext fun x ↦ sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).1 _ fun y ↦ ?_)
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_sub, LinearMap.sub_apply]
  rw [CriticalSequence.piF1_symm, CriticalSequence.piF1_symm, pairForm1_symm,
    pairForm1_symm (aC S) _ (piF1 hG d.ΩD y), map_add,
    pairForm1_hessianDifferenceWith_current hU hφ (QLieC.piF1_mem hG _ y)
      (QLieC.piF1_mem hG _ x)]
  ring

/-- **`G₁(U, J(U))⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` on the compressed forms, for every gauge parameter
with values in `𝔤^c`** (Supplement `S-eq:g-one-inverse`): at a configuration in `G^c` and its
current, the compressed `h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, J(U))` is the compressed
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π`. -/
theorem ckern_stepG1InvWith_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) (hJ : d.J = current (aC S) hG d.U) :
    ckern (piF1 hG d.ΩD) (d.stepG1InvWith hG φ d.J) =
      ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) := by
  have key := LinearMap.congr_fun
    (piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current (hG := hG) hU hφ)
  rw [← hJ] at key
  simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at key
  refine LinearMap.ext fun x ↦ ?_
  rw [ckern_apply, ckern_apply]
  congr 1
  simp only [stepG1InvWith, stepDefectWith, DA, DeltaA, LinearMap.add_apply, LinearMap.sub_apply,
    map_add, map_sub, deltaPiAt_current, delta2piAt_current]
  rw [← key x]
  abel

/-- **`G₁(U, J(U)) = G₁` for every gauge parameter with values in `𝔤^c`** (Supplement
`S-eq:g-one-inverse`), both with the compressed Drazin inverse. -/
theorem stepG1With_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hφ : ∀ A x, φ A x ∈ G.lieC) (hJ : d.J = current (aC S) hG d.U) :
    d.stepG1With hG φ d.J =
      cdrazin (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) := by
  rw [stepG1With, cdrazin, cdrazin, ckern_stepG1InvWith_current hU hφ hJ]

end With

/-! ### At the current of the pair -/

variable {hG d}

omit [NeZero N] in
/-- `φ` takes its values in the `𝔤^c`-valued `0`-forms. -/
theorem gaugeParameter_mem_lieC (A : F1) (x : Site (SequenceAverages.N0 S)) :
    d.gaugeParameter hG A x ∈ G.lieC :=
  QLieC.piF0_mem hG d.ΩD _ x

omit [NeZero N] in
/-- At a configuration in `G^c`, `Π_D` maps the `𝔤^c`-valued forms to `𝔤^c`-valued forms. -/
theorem gaugeProjection_mem_lieC (hU : ∀ μ x, d.U μ x ∈ G.complexified) (A : F1) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : d.gaugeProjection hG A μ x ∈ G.lieC :=
  SequenceOperators.D0L_apply_mem_lieC hG hU (gaugeParameter_mem_lieC A) μ x

/-- **`S-eq:hessian-defect` on the compressed forms**: at a configuration in `G^c` and its current,
`⟨A, 𝐇 Π_D B⟩ = T(J(U), φ_B, A)` for every `𝔤^c`-valued `A` (`pairForm1_hessLin_D0L_apply`). -/
theorem pairForm1_hessLin_gaugeProjection (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    {A : F1} (hA : ∀ μ x, A μ x ∈ G.lieC) (B : F1) :
    pairForm1 (aC S) A (hessLin (aC S) hG (aC_ne S) d.U (d.gaugeProjection hG B)) =
      d.hessianDefectForm (current (aC S) hG d.U) (d.gaugeParameter hG B) A :=
  pairForm1_hessLin_D0L_apply hU gaugeParameter_mem_lieC hA B

/-- **The Hessian difference at the current** (Supplement `S-eq:hessian-difference`): at a
configuration in `G^c`, on the `𝔤^c`-valued forms, `⟨A', K(U, J(U)) A⟩ = ⟨A', (𝐇 - h) A⟩`
(`pairForm1_hessianDifferenceWith_current`). -/
theorem pairForm1_hessianDifference_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    {A' A : F1} (hA' : ∀ μ x, A' μ x ∈ G.lieC) (hA : ∀ μ x, A μ x ∈ G.lieC) :
    pairForm1 (aC S) A' (d.hessianDifference hG (current (aC S) hG d.U) A) =
      pairForm1 (aC S) A' (hessLin (aC S) hG (aC_ne S) d.U A) -
        pairForm1 (aC S) A' (d.gaugeInvariantHessian hG A) :=
  pairForm1_hessianDifferenceWith_current hU gaugeParameter_mem_lieC hA' hA

/-- On the compressed forms, `h + K(U, J(U))` is the Hessian: at a configuration in `G^c`,
`π (h + K(U, J(U))) π = π 𝐇 π`, with `π = piF1` the compression. -/
theorem piF1_comp_gaugeInvariantHessian_add_hessianDifference_current
    (hU : ∀ μ x, d.U μ x ∈ G.complexified) :
    piF1 hG d.ΩD ∘ₗ (d.gaugeInvariantHessian hG +
        d.hessianDifference hG (current (aC S) hG d.U)) ∘ₗ piF1 hG d.ΩD =
      piF1 hG d.ΩD ∘ₗ hessLin (aC S) hG (aC_ne S) d.U ∘ₗ piF1 hG d.ΩD :=
  piF1_comp_gaugeInvariantHessianWith_add_hessianDifferenceWith_current hU gaugeParameter_mem_lieC

/-- **`G₁(U, J(U))⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` on the compressed forms** (Supplement
`S-eq:g-one-inverse`): at a configuration in `G^c` and its current, the compressed operators
`π (h + DRD^* + 𝖺Q^*Q + X(U, J(U))) π + 1 - π` and `π (Δ_𝖺 - Δ'_π - Δ^{(2)}_π) π + 1 - π`
coincide (`ckern_stepG1InvWith_current`). -/
theorem ckern_stepG1Inv_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) :
    ckern (piF1 hG d.ΩD) (d.stepG1Inv hG d.J) =
      ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) :=
  ckern_stepG1InvWith_current hU gaugeParameter_mem_lieC hJ

/-- **`G₁(U, J(U)) = G₁`** (Supplement `S-eq:g-one-inverse`): at a configuration in `G^c` and its
current, `(h + DRD^* + 𝖺Q^*Q + X(U, J(U)))⁻¹` is `G₁ = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹`, both with
the compressed Drazin inverse (`stepG1With_current`); it is upstream's `G₁` where that exists
(`stepG1_current_eq_G1`). -/
theorem stepG1_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) :
    d.stepG1 hG d.J = cdrazin (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d) :=
  stepG1With_current hU gaugeParameter_mem_lieC hJ

/-- **`G₁(U, J(U))` is upstream's `G₁`** where the compressed `Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is
invertible. -/
theorem stepG1_current_eq_G1 (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U)
    (h : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d))) :
    d.stepG1 hG d.J = G1 S hG d := by
  rw [stepG1_current hU hJ, cdrazin_eq_cinv_of_isUnit h, G1]

/-- **`H₁(U, J(U)) = H₁`** (Supplement `S-eq:g-one-inverse`): at a configuration in `G^c` and its
current, `H₁(U, J(U))` is `G₁ Q^* (Q G₁ Q^*)⁻¹` with `G₁ = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹`, both
inverses by compressed Drazin inverses; it is upstream's `H₁` where that exists
(`stepH1_current_eq_H1`). -/
theorem stepH1_current (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) :
    d.stepH1 hG d.J = hdrazin (piFun hG (LBond S))
      (cdrazin (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d - Delta2pi S hG d))
      (Qseq S d.inN d.log d.U) (QseqStar S d.inN d.log d.U) := by
  rw [stepH1, stepG1_current hU hJ]

/-- **`H₁(U, J(U)) = H₁`**, where the inverses of Core `def:landau-operators`(iv) exist
(`Data.LandauInvertible`). -/
theorem stepH1_current_eq_H1 (hU : ∀ μ x, d.U μ x ∈ G.complexified)
    (hJ : d.J = current (aC S) hG d.U) (h : d.LandauInvertible hG) :
    d.stepH1 hG d.J = H1 S hG d := by
  rw [stepH1, stepG1_current_eq_G1 hU hJ h.isUnit_G1, hdrazin_eq_Hop_of_isUnit h.isUnit_QG1Q, H1]

end Data

end CoreLean.PairConcrete
