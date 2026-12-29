module

public import CoreLean.WilsonLoop.Core.HessianNearOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne
public import CoreLean.WilsonLoop.Core.OneLoopCosets
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochAnalytic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochInvariants

/-!
# The functional of the level `0` on the Bloch cosets is analytic near `U = 1`

Supplement `S-sec:symbols`, "Cosets": on a coset `𝒪 ≠ ℤp` of the momentum `p`, which contains no
zero momentum, the covariant derivative `D_U` is injective and the gauge invariant Hessian
`h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` is positive definite on the complement of its range at `U = 1`,
and the functional `F_{0,𝒪}` of the level `0` (`S-def:level-functionals`, with `Q_0 = 1` and
`D̄_0 = D`) is real-analytic in the configuration near `U = 1`, along the configurations fixed by
the translations `T_p`.

## Main statements

* `analyticAt_levelFunctional_blochBlockMap_projCompress`: for analytic families `D`, `A` which
  commute with `T_p`, `A` symmetric, `D` injective on the block `O` at `t₀` and `A` positive
  definite there on the fields of `O` orthogonal to the range of `D`, the functional of the level
  `0` of the blocks on `O` of `h = (1 - Π_D) A (1 - Π_D)` and `D` is analytic at `t₀`.
* `injOn_covariantDerivative_one_blochBlock`, `inner_levelHessian_one_pos_of_mem_blochBlock`: at
  `U = 1`, on a block `O ≠ ℤp`, `D` is injective (at every spacing `a ≠ 0`) and `𝐇 = Δ(1)`
  positive definite on the fields orthogonal to the range of `D`.
* `analyticAt_blochLevelFunctional_zero`: **`F_{0,𝒪}(U)` (level `0`) is analytic** along every
  analytic family of configurations through `1` fixed by `T_p`, on every torus and every block
  `O ≠ ℤp`.

## Implementation notes

Near `t₀` the block of `h` is the compression of the block of `A` by the projection onto the
complement of the range of the block of `D`
(`Representation.IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`), hence analytic
where the block of `D` is injective (`Representation.analyticAt_blochBlockMap_projCompress_apply`);
the functional of the level `0` is then analytic by `analyticAt_levelFunctional_id`.  The
positivity at `U = 1` comes from the harmonic `1`-forms being translation invariant
(`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), hence orthogonal to the blocks `O ≠ ℤp`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-def:level-functionals`, `S-eq:linear-setting`,
  `S-eq:two-brackets`, `S-prop:bare-polarisation`.
-/

@[expose] public section

open Filter Function LinearMap Representation Submodule
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The functional of the level `0` on a block -/

section Block

variable {E X Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup H] [Fintype H]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {ρX : Representation ℝ (Multiplicative H) X} {ρY : Representation ℝ (Multiplicative H) Y}
  {ψ₀ : AddChar H ℂ} {t₀ : E}

/-- **The functional of the level `0` on a Bloch block is analytic** (Supplement `S-sec:symbols`,
"Cosets", `S-def:level-functionals` with `Q_0 = 1`, `D̄_0 = D`): let `D` and `A` be analytic
families of operators which commute with `T_p = ker ψ₀` near `t₀`, `A` symmetric, `ρX` orthogonal,
`D t₀` injective on the block `O`, and `A t₀` positive definite on the fields of the block
orthogonal to the range of `D t₀`.  Then the functional of the level `0` of the blocks on `O` of
`h = (1 - Π_D) A (1 - Π_D)` and of `D` is analytic at `t₀`. -/
theorem analyticAt_levelFunctional_blochBlockMap_projCompress (hρX : ρX.IsUnitary)
    {D : E → Y →ₗ[ℝ] X} {A : E → X →ₗ[ℝ] X} (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀)
    (hA : ∀ x, AnalyticAt ℝ (fun t ↦ A t x) t₀) (hsymm : ∀ᶠ t in 𝓝 t₀, (A t).IsSymmetric)
    (hint : ∀ᶠ t in 𝓝 t₀,
      ρY.IsKerIntertwining ρX ψ₀ (D t) ∧ ρX.IsKerIntertwining ρX ψ₀ (A t))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hinj : Set.InjOn (D t₀) (ρY.blochBlock ψ₀ O))
    (hpos : ∀ x ∈ ρX.blochBlock ψ₀ O, x ∈ (range (D t₀))ᗮ → x ≠ 0 → 0 < ⟪x, A t₀ x⟫) :
    AnalyticAt ℝ (fun t ↦ levelFunctional
      (blochBlockMap ρX ρX ψ₀ ((A t).projCompress (range (D t))ᗮ) O) LinearMap.id
      (blochBlockMap ρY ρX ψ₀ (D t) O)) t₀ := by
  have hD₀ := hint.self_of_nhds.1
  have hinj' : Injective (blochBlockMap ρY ρX ψ₀ (D t₀) O) := hD₀.injective_blochBlockMap hinj
  have hD' := analyticAt_blochBlockMap_apply (ρ := ρY) (σ := ρX) (ψ₀ := ψ₀) hD O
  refine analyticAt_levelFunctional_id hD'
    (analyticAt_blochBlockMap_projCompress_apply hρX hD hA hint hinj')
    (hsymm.mono fun t ht ↦ ?_) (hint.mono fun t ht ↦ ?_) hinj' fun x hx hx0 ↦ ?_
  · rw [blochBlockMap_self]
    exact (ht.projCompress _).compress _
  · rw [ht.2.blochBlockMap_projCompress_orthogonal_range ht.1 hρX O]
    exact projCompress_comp_eq_zero _ _ (le_orthogonal_orthogonal _)
  -- the positivity at `t₀`, on the fields of the block orthogonal to `D(Y_O)`
  have hxD : (x : X) ∈ (range (D t₀))ᗮ := hD₀.mem_orthogonal_range_of_mem_blochBlock hρX x.2
    fun v hv ↦ by
      have h := Submodule.inner_right_of_mem_orthogonal (mem_range_self _ ⟨v, hv⟩) hx
      rwa [Submodule.coe_inner, hD₀.coe_blochBlockMap_apply] at h
  rw [hint.self_of_nhds.2.blochBlockMap_projCompress_orthogonal_range hD₀ hρX O,
    inner_projCompress_apply_of_mem _ _ hx, blochBlockMap_self, inner_compress]
  exact hpos x x.2 hxD fun h0 ↦ hx0 (Subtype.ext h0)

end Block

/-! ### The operators of the level `0` at `U = 1` on the blocks `O ≠ ℤp` -/

section One

open _root_.CoreLean.GaugeGroup SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n) {ψ₀ : AddChar H ℂ}
  {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}

omit [NeZero N] in
/-- **`D = D_1` is injective on the blocks `O ≠ ℤp`** (Supplement `S-sec:symbols`, "Cosets": a
coset `𝒪 ≠ ℤp` contains no zero momentum), at every spacing `a ≠ 0`: the kernel of `D_1`
consists of the translation invariant `0`-forms (`ker_compressForm01L2_D0L_one_le_invariants`),
which are orthogonal to the block (`Representation.IsUnitary.isOrtho_invariants_blochBlock`). -/
theorem injOn_covariantDerivative_one_blochBlock {a : ℝ} (ha : a ≠ 0) (hO : O ≠ ψ₀.blochPair 0) :
    Set.InjOn (covariantDerivative hG a (1 : Config N n))
      ((siteTranslationRep φ hG).blochBlock ψ₀ O) := fun v hv w hw hvw ↦ by
  have hk : v - w ∈ ker (covariantDerivative hG a (1 : Config N n)) := by
    rw [LinearMap.mem_ker, map_sub, hvw, sub_self]
  have hinv := ker_compressForm01L2_D0L_one_le_invariants hG ha φ hk
  have h0 := (isUnitary_siteTranslationRep.isOrtho_invariants_blochBlock ψ₀ hO).inner_eq hinv
    (sub_mem hv hw)
  rwa [inner_self_eq_zero, sub_eq_zero] at h0

/-- **`𝐇 = Δ(1)` is positive definite on the fields of a block `O ≠ ℤp` orthogonal to the range
of `D`** (Supplement `S-sec:symbols`, "Cosets": "`h` is positive on `(ran D)^⊥`, since its kernel
there consists of harmonic `1`-forms, which are constant"): `𝐇(1)` is positive
(`isPositive_levelHessian_one`), and a form `x` with `⟪x, 𝐇 x⟫ = 0` orthogonal to the range of
`D` is in the kernels of `𝐇` and `Dᵀ`, whose intersection consists of translation invariant forms
(`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), orthogonal to the block. -/
theorem inner_levelHessian_one_pos_of_mem_blochBlock (hO : O ≠ ψ₀.blochPair 0)
    {x : LieSpace.L2 hG (Fin 4 × Site n)} (hx : x ∈ (bondTranslationRep φ hG).blochBlock ψ₀ O)
    (hxD : x ∈ (range (covariantDerivative hG 1 (1 : Config N n)))ᗮ) (hx0 : x ≠ 0) :
    0 < ⟪x, levelHessian hG (1 : Config N n) x⟫ := by
  have hP := isPositive_levelHessian_one (N := N) (n := n) hG
  refine (hP.inner_nonneg_right x).lt_of_ne fun h ↦ hx0 ?_
  have hH : x ∈ ker (levelHessian hG (1 : Config N n)) :=
    hP.apply_eq_zero_of_inner_self_eq_zero h.symm
  have hDx : x ∈ ker (covariantDerivative hG 1 (1 : Config N n)).adjoint := by
    refine LinearMap.mem_ker.2 (ext_inner_left ℝ fun y ↦ ?_)
    rw [adjoint_inner_right, inner_zero_right]
    exact Submodule.inner_right_of_mem_orthogonal (mem_range_self _ y) hxD
  have hinv := ker_levelHessian_one_inf_ker_adjoint_le_invariants hG φ ⟨hH, hDx⟩
  have h0 := (isUnitary_bondTranslationRep.isOrtho_invariants_blochBlock ψ₀ hO).inner_eq hinv hx
  rwa [inner_self_eq_zero] at h0

end One

/-! ### The functional of the level `0` along a family of configurations -/

section Family

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The functional `F_{0,𝒪}` of the level `0` on a coset `𝒪 ≠ ℤp` is analytic in the
configuration near `U = 1`** (Supplement `S-sec:symbols`, "Cosets": "for `T_p`-invariant `U`
near `1` these properties persist", and the functionals `F_{0,𝒪}` are real-analytic there): on
every torus, for every finite group `H` acting by the translations `φ` and every character `ψ₀`
of `H`, along every family `U(p)` of configurations analytic at `p₀`, with `U(p₀) = 1`, fixed by
the translations of `T_p = ker ψ₀` near `p₀`, `p ↦ F_{0,O}(U(p))` (`blochLevelFunctional` at the
level `0`, with the gauge invariant Hessian `h(U)` and the covariant derivative `D_U`) is analytic
at `p₀`, on every block `O` of a pair `{𝒪, -𝒪}` with `𝒪 ≠ ℤp`.  The averages `Qs` do not enter at
the level `0`. -/
theorem analyticAt_blochLevelFunctional_zero {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : H →+ Site n) (ψ₀ : AddChar H ℂ) {U : E → Config N n} {p₀ : E}
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (hinv : ∀ᶠ p in 𝓝 p₀, ∀ y ∈ ψ₀.ker, StraightExtension.translate (U p) (φ y) = U p)
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ∈ ψ₀.nonzeroBlochPairs) :
    AnalyticAt ℝ (fun p ↦ blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG)
      (fun _ ↦ siteTranslationRep φ hG) ψ₀ (gaugeInvariantHessian hG (U p))
      (fun _ ↦ covariantDerivative hG 1 (U p)) Qs 0 O) p₀ := by
  have hO' := (ψ₀.mem_nonzeroBlochPairs.1 hO).1
  simp only [blochLevelFunctional, seqComp_zero, blochBlockMap_id, gaugeInvariantHessian]
  refine analyticAt_levelFunctional_blochBlockMap_projCompress isUnitary_bondTranslationRep
    (analyticAt_covariantDerivative_apply hG 1 hU) (analyticAt_levelHessian_apply hG hU)
    (.of_forall fun p ↦ isSymmetric_levelHessian hG (U p)) ?_ ?_ ?_
  · filter_upwards [hinv] with p hp
    exact ⟨isIntertwiningMap_covariantDerivative _ fun k ↦ hp _ (Multiplicative.toAdd k).2,
      isIntertwiningMap_levelHessian _ fun k ↦ hp _ (Multiplicative.toAdd k).2⟩
  · rw [h1, ← Complex.ofReal_one]
    exact injOn_covariantDerivative_one_blochBlock hG φ one_ne_zero hO'
  · rw [h1]
    exact fun x hx hxD hx0 ↦ inner_levelHessian_one_pos_of_mem_blochBlock hG φ hO' hx hxD hx0

end Family

end CoreLean.WilsonLoop
