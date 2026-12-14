import CoreLean.WilsonLoop.Core.GaugeParameterBridge
import CoreLean.SFTUReal

/-!
# `h` and `K(U, j)` of the step on the `𝔤`-valued forms

The gauge invariant part `h = (1 - Π_D)^T 𝐇 (1 - Π_D)` of the Hessian (Supplement
`S-eq:gauge-invariant-hessian`) and the Hessian difference `K(U, j)` (Supplement
`S-eq:hessian-difference`) have two constructions each:

* the real ones of the `𝔤`-valued forms at the spacing `1`: `WilsonLoop.gaugeInvariantHessian`,
  the compression `P 𝐇 P` of the Hessian `𝐇 = levelHessian hG U` by the orthogonal projection `P`
  onto `(ran D)ᗮ` (`Core/LevelOperators.lean`), and `WilsonLoop.hessianDifference`, with
  `φ = D⁺` (`Core/HessianDifference.lean`);
* the complex ones of the concrete layer at the spacing `a₀`:
  `PairConcrete.Data.gaugeInvariantHessian` and `PairConcrete.Data.hessianDifference`, the
  symmetric operators for upstream's bilinear pairing of the forms of `S-eq:gauge-invariant-hessian`
  and `S-eq:hessian-difference`, with upstream's `Δ(U)` and `φ` built with the compressed Drazin
  inverse (`Core/StepOperators.lean`).

On a pair whose `Ω_D` is the whole lattice and whose configuration has values in `G`, the complex
ones read on the `𝔤`-valued forms and compressed to the `𝔤^c`-valued ones are `a₀⁻²` and `a₀`
times the real ones (`PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`,
`PairConcrete.Data.piF1_hessianDifference_valForm1L2`).  The inputs are that `φ` is `a₀ D⁺` and
`Π_D` the orthogonal projection onto `ran D` there (`Core/GaugeParameterBridge.lean`), that `Δ(U)`
is of degree `-2` and the pairing of degree `4` in the spacing, and that the pairing of `𝔤`-valued
forms with `Δ(U)` at a configuration in `G` is real (`WilsonLoop.pair1_valForm1L2_hessLin`): the
Wilson action is real there.  Since the pairing is nondegenerate and `𝔤^c = 𝔤 ⊕ i𝔤`, two forms
have the same compression to the `𝔤^c`-valued forms as soon as their pairings with the
`𝔤`-valued forms agree (`SequenceOperators.piF1_eq_of_forall_pairForm1_valForm1L2`).

## Main statements

* `GaugeGroup.LieSpace.pair1_valForm1L2`: `⟨val f, val g⟩_a = a⁴ ⟪f, g⟫`.
* `GaugeGroup.LieSpace.exists_eq_valForm1L2_add_I_smul`: a `𝔤^c`-valued form is
  `val f + i val g`.
* `SequenceOperators.piF1_eq_of_forall_pairForm1_valForm1L2`: the compressions of two forms agree
  when their pairings with the `𝔤`-valued forms do.
* `WilsonLoop.pair1_valForm1L2_hessLin`: `⟨val f, Δ(U) val g⟩ = ⟪f, 𝐇 g⟫` at a configuration
  in `G`.
* `PairConcrete.Data.piF1_gaugeInvariantHessian_valForm1L2`: **the complex `h` is `a₀⁻² h`** on
  the `𝔤`-valued forms.
* `PairConcrete.Data.piF1_hessianDifference_valForm1L2`: **the complex `K(U, j)` is
  `a₀ K(U, j)`** on the `𝔤`-valued forms, at a `𝔤`-valued current `j`.

## References

* Supplement `S-eq:gauge-invariant-hessian`, `S-eq:hessian-defect`, `S-eq:hessian-difference`,
  `S-sec:symbols` ("The operators").
* Core `def:hessian`, `def:group`(i), `eq:pairing`.
-/

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

namespace GaugeGroup.LieSpace

variable [NeZero n]

/-- **The pairing of a `𝔤`-valued form with a `𝔤`-valued `ℓ²` form is the scalar product** of
its projection: `⟨val f, B⟩ = ⟪f, proj B⟫` at the spacing `1`, a real number, both forms having
Hermitian values (`inner_projForm1L2` for the real part). -/
theorem pair1_one_valForm1L2_of_mem (f : L2 hG (Fin 4 × Site n)) {B : Form1 N n}
    (hB : ∀ μ x, B μ x ∈ G.lie) :
    pair1 1 (valForm1L2 hG n f) B = (⟪f, projForm1L2 hG n B⟫ : ℂ) := by
  refine Complex.ext (by rw [inner_projForm1L2, Complex.ofReal_re]) ?_
  rw [Complex.ofReal_im, pair1, Complex.im_sum]
  exact Finset.sum_eq_zero fun μ _ ↦ SFBounds.pair0_herm_im
    (fun x ↦ (valForm1L2_apply_mem f μ x).1) (fun x ↦ (hB μ x).1)

/-- **The pairing of `𝔤`-valued forms is the scalar product** (`eq:pairing`):
`⟨val f, val g⟩_a = a⁴ ⟪f, g⟫`, the pairing at the spacing `a` being of degree `4`. -/
theorem pair1_valForm1L2 (a : ℂ) (f g : L2 hG (Fin 4 × Site n)) :
    pair1 a (valForm1L2 hG n f) (valForm1L2 hG n g) = a ^ 4 * (⟪f, g⟫ : ℂ) := by
  rw [← mul_one a, pair1_mul_spacing, pair1_one_valForm1L2_of_mem hG f (valForm1L2_apply_mem g),
    projForm1L2_valForm1L2, mul_one]

omit [NeZero n] in
/-- **A `𝔤^c`-valued `1`-form is `val f + i val g`** for `𝔤`-valued forms `f`, `g`
(`𝔤^c = 𝔤 ⊕ i𝔤`, Core `def:group`(i)). -/
theorem exists_eq_valForm1L2_add_I_smul {B : Form1 N n} (hB : ∀ μ x, B μ x ∈ G.lieC) :
    ∃ f g : L2 hG (Fin 4 × Site n),
      B = valForm1L2 hG n f + Complex.I • valForm1L2 hG n g := by
  choose X hX Y hY hXY using hB
  refine ⟨projForm1L2 hG n X, projForm1L2 hG n Y, ?_⟩
  rw [valForm1L2_projForm1L2_of_mem hX, valForm1L2_projForm1L2_of_mem hY]
  exact funext fun μ ↦ funext fun x ↦ hXY μ x

end GaugeGroup.LieSpace

namespace SequenceOperators

variable [NeZero N] [NeZero n]

/-- **The compressions of two forms agree when their pairings with the `𝔤`-valued forms do**:
`π` is symmetric for the pairing (`piF1_symm`), its values are `𝔤^c`-valued, hence of the form
`val f + i val g` (`LieSpace.exists_eq_valForm1L2_add_I_smul`), and the pairing at a positive
spacing is nondegenerate. -/
theorem piF1_eq_of_forall_pairForm1_valForm1L2 (ΩD : Set (Site n)) {r : ℝ} (hr : 0 < r)
    {X Y : Form1 N n}
    (h : ∀ f, ConcretePairing.pairForm1 (r : ℂ) (GaugeGroup.LieSpace.valForm1L2 hG n f) X =
      ConcretePairing.pairForm1 (r : ℂ) (GaugeGroup.LieSpace.valForm1L2 hG n f) Y) :
    piF1 hG ΩD X = piF1 hG ΩD Y := by
  refine sub_eq_zero.1 ((ConcretePairing.pairForm1_nondegenerate hr).1 _ fun Z ↦ ?_)
  obtain ⟨f, g, hfg⟩ := GaugeGroup.LieSpace.exists_eq_valForm1L2_add_I_smul hG
    (QLieC.piF1_mem hG ΩD Z)
  rw [map_sub, LinearMap.sub_apply, ConcretePairing.pairForm1_symm,
    ConcretePairing.pairForm1_symm _ (piF1 hG ΩD Y), ← CriticalSequence.piF1_symm,
    ← CriticalSequence.piF1_symm, hfg]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h]
  exact sub_self _

omit [NeZero N] [NeZero n] in
/-- The compression `π` onto the `𝔤^c`-valued forms on the whole lattice fixes the `𝔤`-valued
forms. -/
theorem piF1_univ_valForm1L2 (f : GaugeGroup.LieSpace.L2 hG (Fin 4 × Site n)) :
    piF1 hG Set.univ (GaugeGroup.LieSpace.valForm1L2 hG n f) =
      GaugeGroup.LieSpace.valForm1L2 hG n f :=
  funext fun μ ↦ funext fun x ↦ by
    simpa [piF1, bondsOf] using RelativeAverage.piProj_self hG
      (G.lie_subset_lieC (GaugeGroup.LieSpace.valForm1L2_apply_mem f μ x))

end SequenceOperators

namespace WilsonLoop

open GaugeGroup

variable [NeZero N] [NeZero n] {U : Config N n}

include hG in
/-- **`⟨A, 𝐇 A⟩` is real** for a `𝔤`-valued `A` at a configuration with values in `G`, at the
spacing `1`: it is `‖D_U A‖² + β(A, A)` (`pair1_hessOp_eq`), and both terms are real there
(`SFBounds.pair2_herm_im`, `SFBounds.hessForm_im`). -/
theorem im_pair1_hessOp_self (hU : LatticeKappa.IsGField G U) {A : Form1 N n}
    (hA : ∀ μ x, A μ x ∈ G.lie) : (pair1 1 A (hessOp 1 hG U A)).im = 0 := by
  have hA' (μ x) : Matrix.conjTranspose (A μ x) = A μ x := (hA μ x).1
  rw [pair1_hessOp_eq 1 hG one_ne_zero U A fun μ x ↦ G.lie_subset_lieC (hA μ x), hessBil_self,
    Complex.add_im, SFBounds.pair2_herm_im (SFBounds.D1_herm hU.gauge hA')
      (SFBounds.D1_herm hU.gauge hA'), SFBounds.hessForm_im hU.gauge hA', add_zero]

/-- **The pairing of `𝔤`-valued forms through `𝐇` is the scalar product through the real
Hessian** at a configuration with values in `G`: `⟨val f, Δ(U) val g⟩ = ⟪f, 𝐇 g⟫` at the spacing
`1`, `levelHessian` being the compression of `Δ(U)`.  The real part is the definition of the
compression (`LieSpace.inner_projForm1L2`); the imaginary part vanishes by polarisation, `Δ(U)`
being symmetric (`pair1_hessOp_symm`) and `⟨A, Δ(U) A⟩` real (`im_pair1_hessOp_self`). -/
theorem pair1_valForm1L2_hessLin (hU : LatticeKappa.IsGField G U)
    (f g : LieSpace.L2 hG (Fin 4 × Site n)) :
    pair1 1 (LieSpace.valForm1L2 hG n f) (hessLin 1 hG one_ne_zero U (LieSpace.valForm1L2 hG n g)) =
      (⟪f, levelHessian hG U g⟫ : ℂ) := by
  set H := hessLin 1 hG one_ne_zero U
  set v := LieSpace.valForm1L2 hG n
  have hre : (pair1 1 (v f) (H (v g))).re = ⟪f, levelHessian hG U g⟫ := by
    rw [levelHessian, LieSpace.compressForm1L2, comp_apply, comp_apply,
      LieSpace.inner_projForm1L2]
    rfl
  have hsymm : pair1 1 (v f) (H (v g)) = pair1 1 (v g) (H (v f)) :=
    pair1_hessOp_symm 1 hG one_ne_zero U
      (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem f μ x))
      (fun μ x ↦ G.lie_subset_lieC (LieSpace.valForm1L2_apply_mem g μ x))
  have hd (h) : (pair1 1 (v h) (H (v h))).im = 0 :=
    im_pair1_hessOp_self hG hU (LieSpace.valForm1L2_apply_mem h)
  have hfg := hd (f + g)
  simp only [map_add, pair1_add_left, pair1_add_right, Complex.add_im, hd f, hd g, ← hsymm]
    at hfg
  refine Complex.ext (by rw [hre, Complex.ofReal_re]) ?_
  rw [Complex.ofReal_im]
  linarith

end WilsonLoop

namespace PairConcrete.Data

open Lattices SequenceAverages GaugeGroup SequenceOperators ConcretePairing WilsonLoop

variable {S : SeqDom} {d : Data S N}

local notation "n₀" => SequenceAverages.N0 S

/-- **`1 - Π_D` is the orthogonal projection onto `(ran D)ᗮ`** on the `𝔤`-valued forms, on a
pair whose `Ω_D` is the whole lattice and whose configuration has values in `G`
(`gaugeProjection_valForm1L2`). -/
theorem one_sub_gaugeProjection_valForm1L2 (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    (1 - d.gaugeProjection hG) (LieSpace.valForm1L2 hG _ A) = LieSpace.valForm1L2 hG _
      ((LinearMap.range (covariantDerivative hG 1 d.U))ᗮ.starProjection A) := by
  rw [LinearMap.sub_apply, one_apply_eq_self, gaugeProjection_valForm1L2 hG hΩ hU, ← map_sub,
    Submodule.starProjection_orthogonal_val]

variable [NeZero N]

/-- **The form of the complex `h` on the `𝔤`-valued forms is `a₀²` times that of the real `h`**
(Supplement `S-eq:gauge-invariant-hessian`): on a pair whose `Ω_D` is the whole lattice and whose
configuration has values in `G`, `⟨val B, h_{a₀} val A⟩_{a₀} = a₀² ⟪B, h A⟫`, with `h_{a₀}` the
complex `gaugeInvariantHessian` and `h` the real `WilsonLoop.gaugeInvariantHessian` at the spacing
`1`: the pairing is of degree `4` and `Δ(U)` of degree `-2` in the spacing. -/
theorem pairForm1_valForm1L2_gaugeInvariantHessian (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (A B : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    pairForm1 (aC S) (LieSpace.valForm1L2 hG _ B)
        (d.gaugeInvariantHessian hG (LieSpace.valForm1L2 hG _ A)) =
      aC S ^ 2 * (⟪B, WilsonLoop.gaugeInvariantHessian hG d.U A⟫ : ℂ) := by
  set K := (LinearMap.range (covariantDerivative hG 1 d.U))ᗮ
  set H := levelHessian hG d.U
  have hH : hessLin (aC S) hG (aC_ne S) d.U = (aC S ^ 2)⁻¹ • hessLin 1 hG one_ne_zero d.U := by
    simpa using hessLin_mul_spacing (aC S) 1 hG d.U (by simpa using aC_ne S) one_ne_zero
  have hP : pairForm1 (N := N) (n := n₀) (aC S) = aC S ^ 4 • pairForm1 1 := by
    simpa using pairForm1_mul_spacing (N := N) (n := n₀) (aC S) 1
  have hβ (X Y : LieSpace.L2 hG (Fin 4 × Site n₀)) :
      d.gaugeInvariantHessianForm hG (LieSpace.valForm1L2 hG _ X) (LieSpace.valForm1L2 hG _ Y) =
        aC S ^ 2 * (⟪K.starProjection X, H (K.starProjection Y)⟫ : ℂ) := by
    rw [gaugeInvariantHessianForm, compl₁₂_apply, comp_apply,
      one_sub_gaugeProjection_valForm1L2 hG hΩ hU, one_sub_gaugeProjection_valForm1L2 hG hΩ hU, hH,
      LinearMap.smul_apply, map_smul, hP, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, pairForm1_apply]
    rw [pair1_valForm1L2_hessLin hG hU]
    have := aC_ne S
    field_simp
    rfl
  have hK (X Y) : ⟪K.starProjection X, H (K.starProjection Y)⟫ =
      ⟪Y, WilsonLoop.gaugeInvariantHessian hG d.U X⟫ := by
    rw [WilsonLoop.gaugeInvariantHessian, projCompress_apply,
      ← K.inner_starProjection_left_eq_right, real_inner_comm, isSymmetric_levelHessian]
  have e : ⟪A, WilsonLoop.gaugeInvariantHessian hG d.U B⟫ =
      ⟪B, WilsonLoop.gaugeInvariantHessian hG d.U A⟫ := by
    rw [← isSymmetric_gaugeInvariantHessian hG d.U A B, real_inner_comm]
  rw [pairForm1_symm, gaugeInvariantHessian, PairConcrete.symOp_spec, hβ, hβ, hK, hK, e]
  ring

/-- **The gauge invariant Hessian of the step is `a₀⁻² h` on the `𝔤`-valued forms** (Supplement
`S-eq:gauge-invariant-hessian`: `h = (1 - Π_D)^T 𝐇 (1 - Π_D)`): on a pair whose `Ω_D` is the
whole lattice and whose configuration has values in `G`, the compression `π h_{a₀} val A` to the
`𝔤^c`-valued forms of the complex `gaugeInvariantHessian` (upstream's `Δ(U)` at the spacing `a₀`,
`Π_D` with the compressed Drazin inverse) of a `𝔤`-valued form is `a₀⁻²` times the real
`WilsonLoop.gaugeInvariantHessian` (the compression of the Hessian at the spacing `1` to
`(ran D)ᗮ`) of `A`.  `D` need not be injective. -/
theorem piF1_gaugeInvariantHessian_valForm1L2 (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    piF1 hG d.ΩD (d.gaugeInvariantHessian hG (LieSpace.valForm1L2 hG _ A)) =
      (aC S ^ 2)⁻¹ • LieSpace.valForm1L2 hG _ (WilsonLoop.gaugeInvariantHessian hG d.U A) := by
  have e := piF1_univ_valForm1L2 hG (WilsonLoop.gaugeInvariantHessian hG d.U A)
  rw [← hΩ] at e
  rw [← e, ← map_smul]
  refine piF1_eq_of_forall_pairForm1_valForm1L2 hG _ (a0_pos S) fun B ↦ ?_
  rw [pairForm1_valForm1L2_gaugeInvariantHessian hG hΩ hU, map_smul, smul_eq_mul,
    pairForm1_apply, LieSpace.pair1_valForm1L2]
  have := aC_ne S
  field_simp

/-! ### The Hessian difference `K(U, j)` -/

omit [NeZero N] in
/-- **The form `T(j, λ, A)` of the step is `a₀⁴` times the real one** on the `𝔤`-valued forms
(Supplement `S-eq:hessian-defect`): at a configuration with values in `G`,
`½ ⟨X_λ(A), j⟩_{a₀} = a₀⁴ ⟪A, M_j λ⟫`, the gauge defect of `𝔤`-valued forms being `𝔤`-valued
(`PairConcrete.defect1_mem_lie`) and the pairing of degree `4` in the spacing. -/
theorem hessianDefectForm_valForm1L2 (hU : LatticeKappa.IsGField G d.U)
    (j : LieSpace.L2 hG (Fin 4 × Site n₀)) (l : LieSpace.L2 hG (Site n₀))
    (A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    d.hessianDefectForm (LieSpace.valForm1L2 hG _ j) (LieSpace.valL2 hG _ l)
        (LieSpace.valForm1L2 hG _ A) =
      aC S ^ 4 * (WilsonLoop.hessianDefectForm hG d.U j l A : ℂ) := by
  have hX := LieSpace.valForm1L2_projForm1L2_of_mem (hG := hG)
    (defect1_mem_lie hG hU (LieSpace.valL2_apply_mem l) (LieSpace.valForm1L2_apply_mem A))
  rw [hessianDefectForm_apply, pairForm1_apply, ← hX, LieSpace.pair1_valForm1L2,
    WilsonLoop.hessianDefectForm_apply, inner_hessianDefect, gaugeDefectL2_apply]
  push_cast
  ring

omit [NeZero N] in
/-- **The form of `S-eq:hessian-difference` of the step is `a₀⁵` times the real one** on the
`𝔤`-valued forms: on a pair whose `Ω_D` is the whole lattice and whose configuration has values
in `G`, `β_{a₀}(val A', val A) = a₀⁵ β(A', A)` for a `𝔤`-valued current `j`, the complex `φ` being
`a₀ D⁺` there (`gaugeParameter_valForm1L2`) and `D φ = Π_D` the orthogonal projection onto
`ran D` at every spacing. -/
theorem hessianDifferenceForm_valForm1L2 (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (j A' A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm (LieSpace.valForm1L2 hG _ j)) (LieSpace.valForm1L2 hG _ A')
        (LieSpace.valForm1L2 hG _ A) =
      aC S ^ 5 * (WilsonLoop.hessianDifferenceForm (covariantDerivative hG 1 d.U)
        (WilsonLoop.gaugeParameter hG d.U) (WilsonLoop.hessianDefectForm hG d.U j) A' A : ℂ) := by
  have hDφ (X) : D0L (aC S) d.U (d.gaugeParameter hG (LieSpace.valForm1L2 hG _ X)) =
      LieSpace.valForm1L2 hG _
        (covariantDerivative hG 1 d.U (WilsonLoop.gaugeParameter hG d.U X)) := by
    rw [← gaugeProjection_apply, gaugeProjection_valForm1L2 hG hΩ hU,
      ← LinearMap.comp_apply (covariantDerivative hG 1 d.U),
      covariantDerivative_comp_gaugeParameter]
    rfl
  rw [WilsonLoop.hessianDifferenceForm_apply, hDφ]
  simp only [WilsonLoop.hessianDifferenceForm_apply, gaugeParameter_valForm1L2 hG hΩ hU, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hessianDefectForm_valForm1L2 hG hU]
  push_cast
  ring

omit [NeZero N] in
/-- **The form of `K(U, j)` of the step is `a₀⁵` times that of the real `K(U, j)`** on the
`𝔤`-valued forms (Supplement `S-eq:hessian-difference`): on a pair whose `Ω_D` is the whole
lattice and whose configuration has values in `G`, `⟨val A', K_{a₀}(U, val j) val A⟩_{a₀} =
a₀⁵ ⟪A', K(U, j) A⟫` for `𝔤`-valued `j`, `A'`, `A`, with `K_{a₀}` the complex `hessianDifference`
and `K` the real `WilsonLoop.hessianDifference` at the spacing `1`. -/
theorem pairForm1_valForm1L2_hessianDifference (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (j A' A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    pairForm1 (aC S) (LieSpace.valForm1L2 hG _ A')
        (d.hessianDifference hG (LieSpace.valForm1L2 hG _ j) (LieSpace.valForm1L2 hG _ A)) =
      aC S ^ 5 * (⟪A', WilsonLoop.hessianDifference hG d.U j A⟫ : ℂ) := by
  rw [hessianDifference_form, hessianDifferenceForm_valForm1L2 hG hΩ hU,
    hessianDifferenceForm_valForm1L2 hG hΩ hU, inner_hessianDifference]
  push_cast
  ring

/-- **The Hessian difference `K(U, j)` of the step is `a₀ K(U, j)` on the `𝔤`-valued forms**
(Supplement `S-eq:hessian-difference`, `S-eq:g-one-inverse`): on a pair whose `Ω_D` is the whole
lattice and whose configuration has values in `G`, the compression `π K_{a₀}(U, val j) val A` to
the `𝔤^c`-valued forms of the complex `hessianDifference` (upstream's pairing at the spacing `a₀`,
`φ` with the compressed Drazin inverse) at a `𝔤`-valued current `j` is `a₀` times the real
`WilsonLoop.hessianDifference` (with `φ = D⁺` at the spacing `1`). -/
theorem piF1_hessianDifference_valForm1L2 (hΩ : d.ΩD = Set.univ)
    (hU : LatticeKappa.IsGField G d.U) (j A : LieSpace.L2 hG (Fin 4 × Site n₀)) :
    piF1 hG d.ΩD
        (d.hessianDifference hG (LieSpace.valForm1L2 hG _ j) (LieSpace.valForm1L2 hG _ A)) =
      aC S • LieSpace.valForm1L2 hG _ (WilsonLoop.hessianDifference hG d.U j A) := by
  have e := piF1_univ_valForm1L2 hG (WilsonLoop.hessianDifference hG d.U j A)
  rw [← hΩ] at e
  rw [← e, ← map_smul]
  refine piF1_eq_of_forall_pairForm1_valForm1L2 hG _ (a0_pos S) fun B ↦ ?_
  rw [pairForm1_valForm1L2_hessianDifference hG hΩ hU, map_smul, smul_eq_mul, pairForm1_apply,
    LieSpace.pair1_valForm1L2]
  ring

end PairConcrete.Data

end CoreLean
