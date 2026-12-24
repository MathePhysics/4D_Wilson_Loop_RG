module

public import CoreLean.RetainedLandauOperatorsWardCoefficients
public import CoreLean.WilsonLoop.Core.HessianDifferenceForm
public import CoreLean.WilsonLoop.Core.LevelGaugeAverage
public import CoreLean.WilsonLoop.GaugeGroup.Connected
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse

@[expose] public section

/-!
# The Hessian difference with an independent current

Supplement `S-sec:symbols`, "The operators": the Hessian `𝐇 = Δ(U)` of the Wilson action and its
gauge invariant part `h = (1 - Π_D) 𝐇 (1 - Π_D)` (`S-eq:gauge-invariant-hessian`) differ by
`K = 𝐇 - h = Π_D 𝐇 + 𝐇 Π_D - Π_D 𝐇 Π_D`, and the gauge invariance of the action gives

* `S-eq:hessian-defect`: `⟨A, 𝐇 D λ⟩ = T(J, λ, A)`, with
  `T(J, λ, A) = ½ ⟨i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)], J⟩` linear in the current `J = J(U)`;
* `S-eq:hessian-difference`: with `φ_A = (D^T D)⁻¹ D^T A`,
  `⟨A', K A⟩ = T(J, φ_{A'}, A) + T(J, φ_A, A') - T(J, φ_A, D φ_{A'})`.

The proof of `S-prop:current-terms` (step (b), `S-eq:g-one-inverse`) uses `K(U, j)`, the right side
of `S-eq:hessian-difference` with an independent fine `1`-form `j` in place of `J`.  This file
defines `T` and `K(U, j)` for every `j`, linear in `j`, and proves that at `j = J(U)` they are
`𝐇 D` and `𝐇 - h`.

## Main definitions

* `CoreLean.WilsonLoop.gaugeDefectL2 hG U`: the bilinear map
  `(λ, A) ↦ i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)]` of the `𝔤`-valued forms, the part of
  `X_λ(A)` of the first order in `A` (upstream's `PairConcrete.defect1`, compressed to `𝔤`).
* `CoreLean.WilsonLoop.hessianDefect hG U j`: the operator `M_j = 𝒩_U(j)` from the `0`-forms to
  the `1`-forms with `⟨A, M_j λ⟩ = T(j, λ, A)`, linear in `j`.
* `CoreLean.WilsonLoop.hessianDefectForm hG U j`: the form `T(j, λ, A) = ⟨A, M_j λ⟩`.
* `CoreLean.WilsonLoop.gaugeParameter hG U`: `φ = D⁺`, the pseudo-inverse of `D = D_U`, which is
  `(D^T D)⁻¹ D^T` where `D` is injective (`LinearMap.pinv_eq_of_injective`).
* `CoreLean.WilsonLoop.hessianDifference hG U j`: `K(U, j)`, the symmetric operator
  `M_j φ + φ^T M_j^T - ½ φ^T (D^T M_j + M_j^T D) φ` of the symmetric part of the form
  `S-eq:hessian-difference`, linear in `j`.

## Main statements

* `CoreLean.PairConcrete.defect1_mem_lie`: the gauge defect of `𝔤`-valued forms is `𝔤`-valued.
* `CoreLean.WilsonLoop.inner_hessianDefect`, `CoreLean.WilsonLoop.inner_hessianDefect_eq_re_pair1`:
  `⟨A, M_j λ⟩ = ½ ⟨X_λ(A), j⟩ = T(j, λ, A)`, the form `T` of `S-eq:hessian-defect`.
* `CoreLean.WilsonLoop.inner_hessianDifference`: **`S-eq:hessian-difference`** for every `j`, its
  form being the symmetric part of the source's.
* `CoreLean.WilsonLoop.hessianDefect_current`: **`S-eq:hessian-defect`**, `M_{J(U)} = 𝐇 D`, from
  upstream's `WalkLocal.retainedLandauPhysicalWard`; `hessianDefect_current_of_connected` for a
  compact connected `G`.
* `CoreLean.WilsonLoop.hessianDifference_current`: `K(U, J(U)) = 𝐇 - h`;
  `hessianDifference_current_of_connected` for a compact connected `G`.
* `CoreLean.WilsonLoop.gaugeInvariantHessian_one`: `h(1) = 𝐇(1)`, since `J(1) = 0`.

## Implementation notes

* **The spaces.**  The operators act on the real `ℓ²` spaces of `𝔤`-valued forms of a torus
  (`LieSpace.L2`), at the spacing `1`, as `levelHessian`, `gaugeInvariantHessian` and
  `covariantDerivative`; the current `J(U)` is read there through the projection onto `𝔤`.
* **`φ` on the whole torus.**  The source's `φ_A = (D^T D)⁻¹ D^T A` needs `D` injective, which holds
  on the Bloch cosets (`S-sec:symbols`, "Cosets") but not on the whole torus at `U = 1`.  Here
  `φ = D⁺` is the Moore–Penrose pseudo-inverse (`LinearMap.pinv`), with values in `(ker D)ᗮ` and
  `D φ = Π_D`; where `D` is injective it is the source's (`LinearMap.pinv_eq_of_injective`).

* **`K(U, j)` is symmetric.**  The source's form
  `T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})` is not symmetric for `j ≠ J(U)`: its
  antisymmetric part is `T(j, φ_{A'}, D φ_A) - T(j, φ_A, D φ_{A'})`
  (`hessianDifferenceForm_apply_sub_apply_swap`).  As in Core `def:landau-operators`, where every
  operator is the symmetric operator of its form, `K(U, j)` is the operator of the symmetric part;
  at `j = J(U)` the form is symmetric (`hessianDifferenceForm_apply_swap`) and nothing changes.
  The complex `PairConcrete.Data.hessianDifference` (`Core/StepOperators.lean`) is the same
  operator of the same form.

## References

* Supplement `S-sec:symbols` ("The operators"), `S-eq:gauge-invariant-hessian`,
  `S-eq:hessian-defect`, `S-eq:hessian-difference`; `S-prop:current-terms`, step (b),
  `S-eq:g-one-inverse`; `S-lem:gauge-parameter` for the name of `φ`.
* Core `def:hessian`, `def:current`, `eq:gauge-defect`, `thm:landau-operators`(iv).
-/

open LinearMap
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.PairConcrete

open GaugeGroup

/-- **The gauge defect of `𝔤`-valued forms is `𝔤`-valued** at a configuration with values in `G`:
`i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)] ∈ 𝔤`, since `𝔤` is closed under `(X, Y) ↦ i[X, Y]` and
`Ad(G)`. -/
theorem defect1_mem_lie {N n : ℕ} [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    {U : Config N n} (hU : LatticeKappa.IsGField G U) {l : Form0 N n} (hl : ∀ x, l x ∈ G.lie)
    {A : Form1 N n} (hA : ∀ μ x, A μ x ∈ G.lie) (μ : Fin 4) (x : Site n) :
    defect1 U l A μ x ∈ G.lie := by
  simp only [defect1, LinearMap.mk₂_apply]
  exact hG.sub_mem (hG.bracket_mem _ (hl x) _ (hA μ x))
    (hG.bracket_mem _ (hA μ x) _ (G.Ad_mem_lie (hU μ x) (hl _)))

end CoreLean.PairConcrete

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  (U : Config N n)

local notation "L2₀" => LieSpace.L2 hG (Site n)
local notation "L2₁" => LieSpace.L2 hG (Fin 4 × Site n)

/-! ### The gauge defect -/

/-- **The gauge defect of the `𝔤`-valued forms** (Supplement `S-eq:hessian-defect`): the bilinear
map `(λ, A) ↦ i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)]`, the part of `X_λ(A)` of the first order
in `A`: Core `eq:gauge-defect` without its term quadratic in `λ`.  It is upstream's
`PairConcrete.defect1`, compressed to `𝔤`. -/
def gaugeDefectL2 : L2₀ →ₗ[ℝ] L2₁ →ₗ[ℝ] L2₁ :=
  ((((PairConcrete.defect1 U).restrictScalars₁₂ ℝ ℝ).compl₁₂ (LieSpace.valL2 hG (Site n))
    (LieSpace.valForm1L2 hG n)).compr₂ (LieSpace.projForm1L2 hG n))

omit [NeZero n] in
theorem gaugeDefectL2_apply (l : L2₀) (A : L2₁) :
    gaugeDefectL2 hG U l A =
      LieSpace.projForm1L2 hG n
        (PairConcrete.defect1 U (LieSpace.valL2 hG (Site n) l) (LieSpace.valForm1L2 hG n A)) :=
  rfl

/-! ### The form `T(j, λ, A)` -/

/-- **The operator `M_j` of the form `T(j, λ, A)`** (Supplement `S-eq:hessian-defect`): the linear
map from the `0`-forms to the `1`-forms with `⟨A, M_j λ⟩ = T(j, λ, A) = ½ ⟨X_λ(A), j⟩`
(`inner_hessianDefect`), for an independent `1`-form `j`; linear in `j`.  It is the operator
`𝒩_U(j)` of the Supplement (proof of `S-prop:bare-polarisation`, "`𝐇 D = 𝒩_U(J)`"): at
`j = J(U)` it is `𝐇 D` (`hessianDefect_current`). -/
def hessianDefect : L2₁ →ₗ[ℝ] L2₀ →ₗ[ℝ] L2₁ :=
  LinearMap.mk₂ ℝ (fun j l ↦ (2 : ℝ)⁻¹ • (gaugeDefectL2 hG U l).adjoint j)
    (fun j j' l ↦ by simp [smul_add])
    (fun c j l ↦ by simp [smul_comm c])
    (fun j l l' ↦ by simp [smul_add])
    (fun c j l ↦ by simp [smul_comm c])

/-- **The form `T` of `S-eq:hessian-defect`**: `T(j, λ, A) = ⟨A, M_j λ⟩ = ½ ⟨X_λ(A), j⟩`. -/
theorem inner_hessianDefect (j : L2₁) (l : L2₀) (A : L2₁) :
    ⟪A, hessianDefect hG U j l⟫ = 2⁻¹ * ⟪gaugeDefectL2 hG U l A, j⟫ := by
  simp [hessianDefect, real_inner_smul_right, adjoint_inner_right]

/-- **The form `T(j, λ, A) = ⟨A, M_j λ⟩`** of `S-eq:hessian-defect`, as a bilinear form of
`(λ, A)`, linear in `j`. -/
def hessianDefectForm : L2₁ →ₗ[ℝ] L2₀ →ₗ[ℝ] L2₁ →ₗ[ℝ] ℝ :=
  LinearMap.llcomp ℝ L2₀ L2₁ (L2₁ →ₗ[ℝ] ℝ) (innerₗ L2₁).flip ∘ₗ hessianDefect hG U

@[simp]
theorem hessianDefectForm_apply (j : L2₁) (l : L2₀) (A : L2₁) :
    hessianDefectForm hG U j l A = ⟪A, hessianDefect hG U j l⟫ :=
  rfl

/-- **The form `T` of `S-eq:hessian-defect` in upstream's pairing**:
`T(j, λ, A) = ½ Re ⟨j, i[λ(b_-), A(b)] - i[A(b), Ad(U_b) λ(b_+)]⟩`, with `pair1` at the
spacing `1`. -/
theorem inner_hessianDefect_eq_re_pair1 (j : L2₁) (l : L2₀) (A : L2₁) :
    ⟪A, hessianDefect hG U j l⟫ =
      2⁻¹ * (pair1 1 (LieSpace.valForm1L2 hG n j)
        (PairConcrete.defect1 U (LieSpace.valL2 hG (Site n) l)
          (LieSpace.valForm1L2 hG n A))).re := by
  rw [inner_hessianDefect, real_inner_comm, gaugeDefectL2_apply, LieSpace.inner_projForm1L2]

/-! ### The Hessian difference -/

/-- **The gauge parameter `φ = D⁺`** (Supplement `S-sec:symbols`: `φ_A = (D^T D)⁻¹ D^T A`;
`S-lem:gauge-parameter`): the pseudo-inverse of the covariant derivative `D = D_U` at the
spacing `1`, with `D φ = Π_D` (`covariantDerivative_comp_gaugeParameter`) and values in `(ker D)ᗮ`;
where `D` is injective, `φ = (D^T D)⁻¹ D^T` (`LinearMap.pinv_eq_of_injective`). -/
def gaugeParameter : L2₁ →ₗ[ℝ] L2₀ :=
  (covariantDerivative hG 1 U).pinv

/-- `D φ = Π_D`, the orthogonal projection onto the range of `D`. -/
theorem covariantDerivative_comp_gaugeParameter :
    covariantDerivative hG 1 U ∘ₗ gaugeParameter hG U =
      ((range (covariantDerivative hG 1 U)).starProjection : L2₁ →ₗ[ℝ] L2₁) :=
  comp_pinv _

/-- **The Hessian difference with an independent current** (Supplement `S-eq:hessian-difference`,
`S-eq:g-one-inverse`): `K(U, j) = M_j φ + φ^T M_j^T - ½ φ^T (D^T M_j + M_j^T D) φ`, with `M_j` the
operator of the form `T(j, ·, ·)` (`hessianDefect`) and `φ = D⁺` (`gaugeParameter`), linear in the
fine `1`-form `j`.  It is the symmetric operator of the symmetric part of the right side of
`S-eq:hessian-difference` (`inner_hessianDifference`); the source's form is not symmetric for
`j ≠ J(U)` (`hessianDifferenceForm_apply_sub_apply_swap`), and we take its symmetric part, as in
Core `def:landau-operators`.  At `j = J(U)` it is `𝐇 - h` (`hessianDifference_current`). -/
def hessianDifference : L2₁ →ₗ[ℝ] Module.End ℝ L2₁ where
  toFun j := hessianDefect hG U j ∘ₗ gaugeParameter hG U +
    (gaugeParameter hG U).adjoint ∘ₗ (hessianDefect hG U j).adjoint -
    (2 : ℝ)⁻¹ • (gaugeParameter hG U).adjoint ∘ₗ
      ((covariantDerivative hG 1 U).adjoint ∘ₗ hessianDefect hG U j +
        (hessianDefect hG U j).adjoint ∘ₗ covariantDerivative hG 1 U) ∘ₗ gaugeParameter hG U
  map_add' j j' := by
    simp only [map_add, add_comp, comp_add, smul_add]
    abel
  map_smul' c j := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [map_smul, LinearMap.adjoint.map_smulₛₗ, RingHom.id_apply, starRingEnd_apply,
      star_trivial, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_add]
    module

theorem hessianDifference_apply (j : L2₁) :
    hessianDifference hG U j = hessianDefect hG U j ∘ₗ gaugeParameter hG U +
      (gaugeParameter hG U).adjoint ∘ₗ (hessianDefect hG U j).adjoint -
      (2 : ℝ)⁻¹ • (gaugeParameter hG U).adjoint ∘ₗ
        ((covariantDerivative hG 1 U).adjoint ∘ₗ hessianDefect hG U j +
          (hessianDefect hG U j).adjoint ∘ₗ covariantDerivative hG 1 U) ∘ₗ gaugeParameter hG U :=
  rfl

/-- **`S-eq:hessian-difference`**, for every fine `1`-form `j`: `⟨A', K(U, j) A⟩ = ½ (β(A', A) +
β(A, A'))`, the symmetric part of the form
`β(A', A) = T(j, φ_{A'}, A) + T(j, φ_A, A') - T(j, φ_A, D φ_{A'})` (`hessianDifferenceForm` of `D`,
`φ` and `T(j, λ, A) = ⟨A, M_j λ⟩`, `hessianDefectForm`). -/
theorem inner_hessianDifference (j A' A : L2₁) :
    ⟪A', hessianDifference hG U j A⟫ =
      2⁻¹ * (hessianDifferenceForm (covariantDerivative hG 1 U) (gaugeParameter hG U)
          (hessianDefectForm hG U j) A' A +
        hessianDifferenceForm (covariantDerivative hG 1 U) (gaugeParameter hG U)
          (hessianDefectForm hG U j) A A') := by
  simp only [hessianDifference_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_sub_right, inner_add_right,
    real_inner_smul_right, LinearMap.adjoint_inner_right, hessianDifferenceForm_apply,
    hessianDefectForm_apply]
  rw [real_inner_comm (hessianDefect hG U j _) A, real_inner_comm (hessianDefect hG U j _) A',
    real_inner_comm (hessianDefect hG U j (gaugeParameter hG U A'))
      (covariantDerivative hG 1 U _)]
  ring

/-! ### At the current of the configuration -/

/-- **`S-eq:hessian-defect`**: at a configuration with values in `G` and in `G^c`, `M_{J(U)} = 𝐇 D`,
that is `⟨A, 𝐇 D λ⟩ = T(J(U), λ, A)`, with the current `J(U) = D^*_U F(U)` (upstream's `current`,
Core `def:current`) read on the `𝔤`-valued forms.  This is upstream's
`WalkLocal.retainedLandauPhysicalWard` (the gauge invariance of the action, as in the proof of
Core `thm:landau-operators`(iv)).  For a compact connected `G`, `G ⊂ G^c`
(`GaugeGroup.carrier_le_complexified`), and the second hypothesis follows from the first. -/
theorem hessianDefect_current [NeZero N] (hU : LatticeKappa.IsGField G U)
    (hUc : ∀ μ x, U μ x ∈ G.complexified) :
    hessianDefect hG U (LieSpace.projForm1L2 hG n (current 1 hG U)) =
      levelHessian hG U ∘ₗ covariantDerivative hG 1 U := by
  refine LinearMap.ext fun l ↦ ext_inner_left ℝ fun A ↦ ?_
  have hD (μ : Fin 4) (x : Site n) :
      SequenceOperators.D0L (1 : ℂ) U (LieSpace.valL2 hG (Site n) l) μ x ∈ G.lie := by
    have := MultiscaleAverages.D0L_mem_lie hG hU 1 (lam := LieSpace.valL2 hG (Site n) l)
      (fun x ↦ LieSpace.val_mem _) μ x
    simpa using this
  have hward := (WalkLocal.retainedLandauPhysicalWard 1 hG one_ne_zero U hUc
    (LieSpace.valL2 hG (Site n) l) (fun x ↦ G.lie_subset_lieC (LieSpace.val_mem _))
    (LieSpace.valForm1L2 hG n A) (fun μ x ↦ G.lie_subset_lieC (LieSpace.val_mem _))).2
  have hX := PairConcrete.defect1_mem_lie hG hU (l := LieSpace.valL2 hG (Site n) l)
    (A := LieSpace.valForm1L2 hG n A) (fun _ ↦ LieSpace.val_mem _) (fun _ _ ↦ LieSpace.val_mem _)
  rw [inner_hessianDefect, LieSpace.inner_projForm1L2, gaugeDefectL2_apply,
    LieSpace.valForm1L2_projForm1L2_of_mem hX, LinearMap.comp_apply,
    levelHessian, covariantDerivative, LieSpace.compressForm1L2, LieSpace.compressForm01L2]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply]
  rw [LieSpace.inner_projForm1L2, LieSpace.valForm1L2_projForm1L2_of_mem hD, hward]
  simp

/-- **`S-eq:hessian-defect` for a compact connected `G`**: `M_{J(U)} = 𝐇 D` at a configuration
with values in `G`, which lies in `G^c` (`GaugeGroup.carrier_le_complexified`). -/
theorem hessianDefect_current_of_connected [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hU : LatticeKappa.IsGField G U) :
    hessianDefect hG U (LieSpace.projForm1L2 hG n (current 1 hG U)) =
      levelHessian hG U ∘ₗ covariantDerivative hG 1 U :=
  hessianDefect_current hG U hU fun μ x ↦ G.carrier_le_complexified (hU μ x)

/-- **The Hessian difference at the current of the configuration**: at a configuration with values
in `G` and in `G^c`, `K(U, J(U)) = 𝐇 - h`, the difference of the Hessian and of its gauge invariant
part (Supplement `S-eq:hessian-difference`: `K = 𝐇 - h = Π_D 𝐇 + 𝐇 Π_D - Π_D 𝐇 Π_D`), from the
Ward identity `hessianDefect_current` through `hessianDifferenceForm_eq_sub`. -/
theorem hessianDifference_current [NeZero N] (hU : LatticeKappa.IsGField G U)
    (hUc : ∀ μ x, U μ x ∈ G.complexified) :
    hessianDifference hG U (LieSpace.projForm1L2 hG n (current 1 hG U)) =
      levelHessian hG U - gaugeInvariantHessian hG U := by
  refine LinearMap.ext fun A ↦ ext_inner_left ℝ fun A' ↦ ?_
  set D := covariantDerivative hG 1 U
  set H := levelHessian hG U
  set P : Module.End ℝ L2₁ := ((range D).starProjection : L2₁ →ₗ[ℝ] L2₁)
  have hH := isSymmetric_levelHessian hG U
  have hDφ (X : L2₁) : D (gaugeParameter hG U X) = P X :=
    LinearMap.congr_fun (covariantDerivative_comp_gaugeParameter hG U) X
  have hHV : ∀ X ∈ (⊤ : Submodule ℝ L2₁), ∀ Y ∈ (⊤ : Submodule ℝ L2₁),
      innerₗ L2₁ X (H Y) = innerₗ L2₁ Y (H X) := fun X _ Y _ ↦ by
    simp only [innerₗ_apply_apply]; rw [← hH, real_inner_comm]
  have hward : ∀ X ∈ (⊤ : Submodule ℝ L2₁), ∀ B ∈ (⊤ : Submodule ℝ L2₁),
      innerₗ L2₁ X (H (D (gaugeParameter hG U B))) =
        hessianDefectForm hG U (LieSpace.projForm1L2 hG n (current 1 hG U))
          (gaugeParameter hG U B) X := fun X _ B _ ↦ by
    rw [innerₗ_apply_apply, hessianDefectForm_apply, hessianDefect_current hG U hU hUc]; rfl
  have hK := hessianDifferenceForm_eq_sub _ _ _ hHV D (gaugeParameter hG U)
    (fun _ _ ↦ Submodule.mem_top) _ hward (Submodule.mem_top (x := A')) (Submodule.mem_top (x := A))
  have hsw := hessianDifferenceForm_apply_swap _ _ _ hHV D (gaugeParameter hG U)
    (fun _ _ ↦ Submodule.mem_top) _ hward (Submodule.mem_top (x := A')) (Submodule.mem_top (x := A))
  have hh : gaugeInvariantHessian hG U = (1 - P) * H * (1 - P) := by
    rw [gaugeInvariantHessian, projCompress, Submodule.starProjection_orthogonal']
    rfl
  have hP (X Y : L2₁) : ⟪X, P Y⟫ = ⟪P X, Y⟫ := ((range D).starProjection_isSymmetric X Y).symm
  rw [inner_hessianDifference, ← hsw, ← two_mul, ← mul_assoc, inv_mul_cancel₀ two_ne_zero,
    one_mul, hK, hDφ, hDφ, hh, innerₗ_apply_apply, innerₗ_apply_apply,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self]
  simp only [inner_sub_right, hP, LinearMap.sub_apply, one_apply_eq_self, inner_sub_left]

/-- **The Hessian difference at the current for a compact connected `G`**: `K(U, J(U)) = 𝐇 - h` at
a configuration with values in `G`, which lies in `G^c` (`GaugeGroup.carrier_le_complexified`). -/
theorem hessianDifference_current_of_connected [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hU : LatticeKappa.IsGField G U) :
    hessianDifference hG U (LieSpace.projForm1L2 hG n (current 1 hG U)) =
      levelHessian hG U - gaugeInvariantHessian hG U :=
  hessianDifference_current hG U hU fun μ x ↦ G.carrier_le_complexified (hU μ x)

/-- **At `U = 1` the Hessian is gauge invariant**: `h(1) = 𝐇(1)` (Supplement
`S-eq:hessian-difference`).  The difference `K(U, j)` is linear in `j`, and the current
`J(1) = 0` vanishes (`current_one`), so `𝐇(1) - h(1) = K(1, J(1)) = 0`
(`hessianDifference_current`): the projection `Π_D` onto the gradients drops out. -/
theorem gaugeInvariantHessian_one [NeZero N] :
    gaugeInvariantHessian hG (1 : Config N n) = levelHessian hG 1 := by
  have h := hessianDifference_current hG (1 : Config N n) (fun _ _ ↦ G.carrier.one_mem)
    fun _ _ ↦ G.complexified.one_mem
  rw [current_one, map_zero, map_zero, eq_comm, sub_eq_zero] at h
  exact h.symm

end CoreLean.WilsonLoop
