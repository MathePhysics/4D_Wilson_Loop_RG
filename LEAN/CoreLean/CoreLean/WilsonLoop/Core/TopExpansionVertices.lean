module

public import CoreLean.WilsonLoop.Core.LevelLandauOperatorBlocks
public import CoreLean.WilsonLoop.Core.TopFormAssembly
public import CoreLean.WilsonLoop.Core.VertexCosetFields

/-!
# The vertices of the form of the top level are those of its four terms

Supplement `S-eq:top-expansion`, on the vertices.  The expansion of the transverse form of the top
level is an identity up to the second order in the external field, on the cosets `𝒪 ≠ ℤp` and at the
fields of the cosets.  Its two parts are

* the form of the level is the coefficient `(Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 1` of the constrained
  minimum, exactly, on the blocks `𝒪 ≠ ℤp` and at the fields averaged over `T_p`
  (`Core/LevelLandauOperatorBlocks.lean`);
* this coefficient has the two derivatives of the sum of the four terms at `B = 0`, on the whole
  torus and for all fields (`Core/LevelLandauExpansion.lean`).

A family for which the first difference vanishes has no tested vertices
(`HasTopFibreVertexBoundsAlong.of_comp_realBlochProj`), and the vertices depend only on the two
derivatives (`HasTopFibreVertexBoundsAlong.congr_fderiv`).

## Main statements

* `HasTopFibreVertexBoundsAlong.of_comp_realBlochProj`: families without tested vertices.
* `ZeroCouplingSetting.hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms`: the expansion
  `S-eq:top-expansion` on the vertices, for one setting and one level.

## References

* Supplement `S-lem:top-representation`, `S-prop:top-level` (a), (b), `S-eq:top-expansion`,
  `S-eq:top-vertices`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Filter LinearMap Representation
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Families without tested vertices -/

namespace HasTopFibreVertexBoundsAlong

attribute [local instance] AddAction.prodSnd

variable {D E V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V'] [NormedSpace ℂ V'] [FiniteDimensional ℂ V'] [Fintype D]
  {α : Type*} {K : α → ℕ} [∀ a, NeZero (K a)] {Y V : α → Type*}
  [∀ a, AddAction (Site (K a)) (Y a)] [∀ a, NormedAddCommGroup (V a)]
  [∀ a, NormedSpace ℝ (V a)]
  {l : Filter α} {c : ∀ a, AddAction.FundamentalChart (Site (K a)) D (Y a)}
  {e : ∀ a, RealForm (V a) (Y a → V')}
  {A : ∀ a, Site (K a) → (Fin 4 × Site (K a) → E) → V a →L[ℝ] V a}

/-- **A family which vanishes on the blocks off the coset of `q`, at the fields of the cosets, has
no tested vertices** (Supplement `S-sec:symbols`, "Cosets"): if `A(P_q B) = A(P_q B) P₀` for `B`
near `0`, with `P_q` the average over the translations which fix the plane wave of `q` and `P₀` the
real Bloch projection onto the coset `ℤψ_q`, the vertices at the waves of `q` vanish on the fibres
off `ℤq` (`blochFibre_complexVertex_planeWaveField_eq_zero`). -/
theorem of_comp_realBlochProj [FiniteDimensional ℝ E] [∀ a, FiniteDimensional ℝ (V a)]
    {ρ : ∀ a, Representation ℝ (Multiplicative (Site (K a))) (V a)}
    (hρ : ∀ a, (e a).IsComplexification (ρ a) (translation ℂ V' (Site (K a)) (Y a)))
    (hA : ∀ a q, ContDiffAt ℝ 2 (A a q) 0)
    (h : ∀ a q, ∀ᶠ B in 𝓝 0, (A a q (planeWaveAverage E q B) : V a →ₗ[ℝ] V a) ∘ₗ
      (ρ a).realBlochProj (planeWave q) ((planeWave q).blochPair 0) =
        A a q (planeWaveAverage E q B)) :
    HasTopFibreVertexBoundsAlong l c e A 0 where
  vertex ν X := .of_forall fun a q _ q' hq' ↦ by
    rw [blochFibre_complexVertex_planeWaveField_eq_zero _ _ _ (hρ a) hq'
      ((hA a q).differentiableAt two_ne_zero) (h a q)]
    simp
  vertex' μ X := .of_forall fun a q _ q' hq' ↦ by
    rw [blochFibre_complexVertex_star_planeWaveField_eq_zero _ _ _ (hρ a) hq'
      ((hA a q).differentiableAt two_ne_zero) (h a q)]
    simp
  vertex₂ μ ν X := .of_forall fun a q _ q' hq' ↦ by
    rw [blochFibre_complexVertex₂_star_planeWaveField_eq_zero _ _ _ (hρ a) hq' (hA a q) (h a q)]
    simp

end HasTopFibreVertexBoundsAlong

section Difference

/-! The derivatives of a difference of two families of operators on an arbitrary space, since on
the spaces of the chain the unification is slow. -/

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "clm" => LinearMap.toContinuousLinearMap

/-- **Two families whose difference is a compressed difference of families with the same two
derivatives have the same two derivatives**: if `E = D + p' + r p (f - g) p` and `f`, `g` have the
same first and second derivative at `0`, then so have `E` and `D`. -/
private theorem fderiv_and_fderiv_fderiv_eq_of_eq_add_compression {D E : X → V →L[ℝ] V}
    {p p' : Module.End ℝ V} {r : ℝ} {f g : X → Module.End ℝ V}
    (hE : ∀ x v, E x v = D x v + (p' v + r • p (f x (p v) - g x (p v))))
    (hD : ContDiffAt ℝ 2 D 0) (hf : ContDiffAt ℝ 2 (fun x ↦ clm (f x)) 0)
    (hg : ContDiffAt ℝ 2 (fun x ↦ clm (g x)) 0)
    (h₁ : fderiv ℝ (fun x ↦ clm (f x)) 0 = fderiv ℝ (fun x ↦ clm (g x)) 0)
    (h₂ : fderiv ℝ (fderiv ℝ fun x ↦ clm (f x)) 0 = fderiv ℝ (fderiv ℝ fun x ↦ clm (g x)) 0) :
    fderiv ℝ E 0 = fderiv ℝ D 0 ∧ fderiv ℝ (fderiv ℝ E) 0 = fderiv ℝ (fderiv ℝ D) 0 := by
  -- the compression `T ↦ r p T p`, as a continuous linear map of the operators
  let K : (V →L[ℝ] V) →L[ℝ] V →L[ℝ] V :=
    r • (ContinuousLinearMap.compL ℝ V V V (clm p) ∘L
      (ContinuousLinearMap.compL ℝ V V V).flip (clm p))
  let F : X → V →L[ℝ] V := fun x ↦ K (clm (f x))
  let F' : X → V →L[ℝ] V := fun x ↦ K (clm (g x))
  have hF : ContDiffAt ℝ 2 F 0 := K.contDiff.contDiffAt.comp 0 hf
  have hF' : ContDiffAt ℝ 2 F' 0 := K.contDiff.contDiffAt.comp 0 hg
  have e : E = fun x ↦ D x + (F x - F' x) + clm p' := by
    refine funext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
    rw [hE]
    simp only [F, F', K, _root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap', map_sub, smul_sub]
    abel
  have d {k : X → V →L[ℝ] V} (hk : ContDiffAt ℝ 2 k 0) : DifferentiableAt ℝ k 0 :=
    hk.differentiableAt two_ne_zero
  have e₁ : fderiv ℝ F 0 = fderiv ℝ F' 0 := ContinuousLinearMap.ext fun u ↦ by
    rw [K.fderiv_comp_left_apply (d hf), K.fderiv_comp_left_apply (d hg), h₁]
  have e₂ : fderiv ℝ (fderiv ℝ F) 0 = fderiv ℝ (fderiv ℝ F') 0 :=
    ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [K.fderiv_fderiv_comp_left_apply hf, K.fderiv_fderiv_comp_left_apply hg, h₂]
  have e' : fderiv ℝ E = fderiv ℝ fun x ↦ D x + (F x - F' x) :=
    e ▸ funext fun _ ↦ fderiv_add_const _
  rw [e', fderiv_fun_add (d hD) (d (hF.sub hF')), fderiv_fun_sub (d hF) (d hF'),
    fderiv_fderiv_add hD (hF.sub hF'), fderiv_fderiv_sub hF hF', e₁, e₂, sub_self, sub_self,
    add_zero, add_zero]
  exact ⟨rfl, rfl⟩

end Difference

namespace ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup MultiscaleAverages
open SequenceOperators (aseq)
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {L : ℕ} {P : ZeroCouplingSetting G L} {n m : ℕ}

local notation "lie" => G.lieInput_of_compactSpace
local notation "clm" => LinearMap.toContinuousLinearMap
local notation "cellForm" D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm lie) 2

/-! ### The form on the blocks -/

section Blocks

variable {H : Type*} [AddCommGroup H] [Fintype H]
  {θ : H →+ Site ((P.chainScales n m).cellNum (n + 1))} {ψ₀ : AddChar H ℂ}

variable (P n m θ ψ₀) in
/-- The difference `Δ̃_j - L^{-2j} ((Q (h̃ + D R Dᵀ + QᵀQ)⁻¹ Qᵀ)⁻¹ - 1)` of the transverse form of
the cosets and the coefficient of the constrained minimum. -/
private def formDefect (j : ℕ) (U : Config N (P.chainScales n m).size) :
    Module.End ℝ (LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :=
  P.cosetLevelTransverseForm n m θ ψ₀ U j - (((L : ℝ) ^ j) ^ 2)⁻¹ •
    ((P.cosetLevelLandauOperator n m θ ψ₀ U j).blockFormInverse
      (seqComp (P.chainLevelStep n m U) j) - 1)

variable {j : ℕ}

/-- The difference is analytic along analytic families of configurations through `1`. -/
private theorem analyticAt_formDefect_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : X → Config N (P.chainScales n m).size} {x₀ : X} (hV : Config.AnalyticFamilyAt V x₀)
    (h1 : V x₀ = 1) (hG : ∀ᶠ x in 𝓝 x₀, LatticeKappa.IsGField G (V x)) (hj : j ≤ n + 1)
    (f : LieSpace.L2 lie (Fin 4 × Site (P.levelSize n m j))) :
    AnalyticAt ℝ (fun x ↦ formDefect P n m θ ψ₀ j (V x) f) x₀ := by
  have h : AnalyticAt ℝ (fun x ↦ ((P.cosetLevelLandauOperator n m θ ψ₀ (V x) j).blockFormInverse
      (seqComp (P.chainLevelStep n m (V x)) j) - 1) f) x₀ :=
    (analyticAt_blockFormInverse_cosetLevelLandauOperator_apply θ ψ₀ hV h1 hG hj f).sub
      analyticAt_const
  exact (analyticAt_cosetLevelTransverseForm_apply θ ψ₀ hV h1 hj f).sub
    (h.fun_const_smul (c := (((L : ℝ) ^ j) ^ 2)⁻¹))

/-- **The compressed difference vanishes on the blocks `𝒪 ≠ ℤp`** near `U = 1`, at the
configurations fixed by `T_p` whose blocks are settings `S-eq:linear-setting`. -/
private theorem eventually_transverseCompression_formDefect_comp_realBlochProj {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {V : X → Config N (P.chainScales n m).size}
    (hV : Config.AnalyticFamilyAt V 0) (h1 : V 0 = 1)
    (hG : ∀ᶠ x in 𝓝 0, LatticeKappa.IsGField G (V x)) (hj : j ≤ n + 1)
    (hreg : ∀ᶠ x in 𝓝 0, ∀ i < j,
      IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
        (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU (P.towerConfig n m (V x)) i)) :
    ∀ᶠ x in 𝓝 0, (∀ y ∈ ψ₀.ker, P.IsTopTranslationInvariant n m (V x) (θ y)) →
      (∀ O ∈ ψ₀.nonzeroBlochPairs, P.IsLevelBlochLinearSetting n m
        (fun j ↦ (P.towerTranslationHom n m j).comp θ) ψ₀ (V x) j O) →
      P.cosetLevelTransverseCompression n m θ ψ₀ j (formDefect P n m θ ψ₀ j (V x)) ∘ₗ
          (P.levelBondRep n m θ j).realBlochProj ψ₀ (ψ₀.blochPair 0) =
        P.cosetLevelTransverseCompression n m θ ψ₀ j (formDefect P n m θ ψ₀ j (V x)) := by
  have near {F : Type _} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
      (A : Config N (P.chainScales n m).size → Module.End ℝ F)
      (hA : ∀ f, AnalyticAt ℝ (fun x ↦ A (V x) f) 0) (hu : IsUnit (A 1)) :
      ∀ᶠ x in 𝓝 0, IsUnit (A (V x)) :=
    AnalyticAt.eventually_isUnit_linearMap hA (by rwa [h1])
  filter_upwards [hreg,
    near (P.chainCosetGhostOperator n m θ ψ₀) (analyticAt_chainCosetGhostOperator_apply θ ψ₀ hV)
      (isUnit_chainCosetGhostOperator_one θ ψ₀),
    near (P.chainCosetFeynmanOperator n m θ ψ₀)
      (analyticAt_chainCosetFeynmanOperator_apply θ ψ₀ hV h1)
      (isUnit_chainCosetFeynmanOperator_one θ ψ₀),
    near (P.cosetLevelCovariance n m θ ψ₀ · j) (analyticAt_cosetLevelCovariance_apply θ ψ₀ hV h1 hj)
      (isUnit_cosetLevelCovariance_one θ ψ₀ hj),
    near (P.cosetLevelGhostOperator n m θ ψ₀ · j)
      (analyticAt_cosetLevelGhostOperator_apply θ ψ₀ hV h1 hj)
      (isUnit_cosetLevelGhostOperator_one θ ψ₀ hj),
    near (P.cosetLevelLaplacian n m θ ψ₀ · j) (analyticAt_cosetLevelLaplacian_apply θ ψ₀ hV h1 hj)
      (isUnit_cosetLevelLaplacian_one θ ψ₀ hj),
    near ((P.cosetLevelLandauOperator n m θ ψ₀ · j))
      (analyticAt_cosetLevelLandauOperator_apply θ ψ₀ hV h1 hG hj)
      (isUnit_cosetLevelLandauOperator_one θ ψ₀ hj),
    near (fun U ↦ (P.cosetLevelLandauOperator n m θ ψ₀ U j).averageCovariance
        (seqComp (P.chainLevelStep n m U) j))
      (analyticAt_averageCovariance_cosetLevelLandauOperator_apply θ ψ₀ hV h1 hG hj)
      (isUnit_averageCovariance_cosetLevelLandauOperator_one θ ψ₀ hj),
    eventually_isUnit_constraintLaplacian hV h1 hj] with x hr hu hF hS hΓ' hΓ hT hC hΔ hU hset
  have hT' := isKerIntertwining_one_sub_cosetLevelRangeProj_one (P := P) (θ := θ) (ψ₀ := ψ₀) hj
  have hA : (P.levelBondRep n m θ j).IsKerIntertwining (P.levelBondRep n m θ j) ψ₀
      (formDefect P n m θ ψ₀ j (V x)) :=
    IsIntertwiningMap.sub (isKerIntertwining_cosetLevelTransverseForm hU hj)
      (IsIntertwiningMap.smul (IsIntertwiningMap.sub
        (isKerIntertwining_blockFormInverse_cosetLevelLandauOperator hU hj)
        (isIntertwiningMap_id _)) _)
  refine IsKerIntertwining.comp_realBlochProj_of_blochBlockMap_eq_zero
    (IsIntertwiningMap.comp hT' (IsIntertwiningMap.comp hA hT')) fun O hO ↦ ?_
  by_cases hO' : O ∈ ψ₀.nonzeroBlochPairs
  · rw [IsKerIntertwining.blochBlockMap_comp
      (IsIntertwiningMap.comp hA hT'), hT'.blochBlockMap_comp]
    have h0 : blochBlockMap (P.levelBondRep n m θ j) (P.levelBondRep n m θ j) ψ₀
        (formDefect P n m θ ψ₀ j (V x)) O = 0 := by
      rw [formDefect, blochBlockMap_sub, blochBlockMap_smul,
        blochBlockMap_cosetLevelTransverseForm_eq_levelBlochForm hU hj hu hF hS hΓ' hΓ hO
          (hset O hO'),
        blochBlockMap_blockFormInverse_cosetLevelLandauOperator_sub_one hU hj hu hΔ
          (surjective_seqComp_chainLevelGaugeAverage hj hr) hT hC hO (hset O hO'),
        inv_smul_smul₀ (pow_ne_zero 2 (P.L_pow_pos j).ne'), sub_self]
    rw [h0, LinearMap.zero_comp, LinearMap.comp_zero]
  · have hbot : (P.levelBondRep n m θ j).blochBlock ψ₀ O = ⊥ :=
      blochBlock_eq_bot _ _ fun h ↦ hO' (AddChar.mem_nonzeroBlochPairs.2
        ⟨hO, by simpa using h⟩)
    refine LinearMap.ext fun v ↦ ?_
    have hv : v = 0 := Subtype.ext ((Submodule.mem_bot ℝ).1 (hbot ▸ v.2))
    rw [hv, map_zero, map_zero]

end Blocks

/-! ### The expansion on the vertices -/

section Remainder

variable {j : ℕ} (q : Site ((P.chainScales n m).cellNum (n + 1)))

private theorem contDiffAt_blockFormInverse (hj : j ≤ n + 1) :
    ContDiffAt ℝ 2 (fun B ↦ clm ((P.cosetLevelLandauOperator n m (AddMonoidHom.id _) (planeWave q)
      (P.chainLandauConfig n m B) j).blockFormInverse
        (seqComp (P.chainLevelStep n m (P.chainLandauConfig n m B)) j) - 1)) 0 :=
  (analyticAt_toContinuousLinearMap_iff.2 fun f ↦
    (analyticAt_blockFormInverse_cosetLevelLandauOperator_apply _ _
      (P.analyticAt_chainLandauConfig n m) (P.chainLandauConfig_zero n m)
      (P.eventually_isGField_chainLandauConfig n m) hj f).sub analyticAt_const).contDiffAt

omit [ConnectedSpace G.carrier] in
private theorem contDiffAt_terms (hj : j ≤ n + 1) :
    ContDiffAt ℝ 2 (fun B ↦ clm (P.levelAnalyticTerm n m (P.chainLandauConfig n m B) j +
      P.cosetLevelCurrentTerm n m (AddMonoidHom.id _) (planeWave q) (P.chainLandauConfig n m B) j +
      P.cosetLevelQuadraticTerm n m (AddMonoidHom.id _) (planeWave q)
        (P.chainLandauConfig n m B) j +
      P.cosetLevelMixedTerm n m (AddMonoidHom.id _) (planeWave q)
        (P.chainLandauConfig n m B) j)) 0 := by
  have hV := P.analyticAt_chainLandauConfig n m
  have h1 := P.chainLandauConfig_zero n m
  exact (analyticAt_toContinuousLinearMap_iff.2 fun f ↦
    (((analyticAt_levelAnalyticTerm_apply hV h1 hj f).add
      (analyticAt_cosetLevelCurrentTerm_apply _ _ hV f)).add
        (analyticAt_cosetLevelQuadraticTerm_apply _ _ hV hj f)).add
          (analyticAt_cosetLevelMixedTerm_apply _ _ hV h1 hj f)).contDiffAt

/-- **The difference of the form of the level `j` and its four terms has at `B = 0` the first and
second derivative of the compressed difference of `Δ̃_j` and the coefficient of the constrained
minimum**: the coefficient and the sum of the four terms have the same two derivatives there
(`S-eq:top-expansion`). -/
private theorem fderiv_levelSplitFormFamily_sub_terms
    (hreg : ∀ᶠ B in 𝓝 0, ∀ i < j,
      IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
        (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU
          (P.towerConfig n m (P.chainLandauConfig n m B)) i)) (hj : j ≤ n + 1) :
    letI E := fun B ↦ P.levelSplitFormFamily n m q j B -
      (((L : ℝ) ^ j) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q j B
    letI D := P.levelTransverseTermFamily n m q j
      (formDefect P n m (AddMonoidHom.id _) (planeWave q) j)
    fderiv ℝ E 0 = fderiv ℝ D 0 ∧ fderiv ℝ (fderiv ℝ E) 0 = fderiv ℝ (fderiv ℝ D) 0 := by
  have hV := P.analyticAt_chainLandauConfig n m
  have h1 := P.chainLandauConfig_zero n m
  have hG := P.eventually_isGField_chainLandauConfig n m
  refine fderiv_and_fderiv_fderiv_eq_of_eq_add_compression
    (p := 1 - P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)
    (p' := P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)
    (r := (((L : ℝ) ^ j) ^ 2)⁻¹) (fun B z ↦ ?_)
    (contDiffAt_levelTransverseTermFamily (analyticAt_formDefect_apply hV h1 hG hj))
    (contDiffAt_blockFormInverse q hj) (contDiffAt_terms q hj)
    (fderiv_blockFormInverse_cosetLevelLandauOperator _ _ hV h1 hreg hG hj)
    (fderiv_fderiv_blockFormInverse_cosetLevelLandauOperator _ _ hV h1 hreg hG hj)
  rw [levelTransverseTermsFamily_eq]
  simp only [_root_.sub_apply, _root_.smul_apply, configFamily_apply, cosetLevelSplitForm_eq,
    LinearMap.add_apply, cosetLevelTransverseCompression, formDefect, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_sub]
  abel

end Remainder

/-- **The expansion of the form of the top level** (Supplement `S-eq:top-expansion`) for one setting
and one level: on the tested fibres the vertices of first and second order of `P_T Δ̃_{n+1} P_T` are
`L^{-2(n+1)}` times those of the sum of the four terms.  The configurations `U(B)` in the Landau
gauge are analytic at `B = 0`, where `U(0) = 1`, with values in `G` near `0`
(`analyticAt_chainLandauConfig`, `chainLandauConfig_zero`, `eventually_isGField_chainLandauConfig`).
The hypotheses on them are, for `B` near `0`,

* `hreg`: the averages of `U(B)` below the top level are regular at their steps;
* `hinv`, `hset`: at the fields averaged over the translations `T_p` of a label, `U(B)` is fixed by
  `T_p`, and its blocks `𝒪 ≠ ℤp` are settings `S-eq:linear-setting`. -/
theorem hasTopFibreVertexBoundsAlong_levelSplitFormFamily_sub_terms
    (hreg : ∀ m, ∀ᶠ B in 𝓝 0, ∀ i < n + 1,
      IsRegularStep G (Average.InBall P.r) (P.chainScales n m).blockRadius i
        (Mpow (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU
          (P.towerConfig n m (P.chainLandauConfig n m B)) i))
    (hinv : ∀ m, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0,
      ∀ y ∈ (planeWave q).ker, P.IsTopTranslationInvariant n m
        (P.chainLandauConfig n m (planeWaveAverage (LieSpace lie) q B)) y)
    (hset : ∀ m, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ᶠ B in 𝓝 0,
      ∀ O ∈ (planeWave q).nonzeroBlochPairs,
      P.IsLevelBlochLinearSetting n m
        (fun j ↦ (P.towerTranslationHom n m j).comp (AddMonoidHom.id _)) (planeWave q)
        (P.chainLandauConfig n m (planeWaveAverage (LieSpace lie) q B)) (n + 1) O) :
    HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q B ↦ P.levelSplitFormFamily n m q (n + 1) B -
        (((L : ℝ) ^ (n + 1)) ^ 2)⁻¹ • P.levelTransverseTermsFamily n m q (n + 1) B) 0 := by
  have hV := P.analyticAt_chainLandauConfig n
  have h1 := P.chainLandauConfig_zero n
  have hG := P.eventually_isGField_chainLandauConfig n
  have dD (m q) : ContDiffAt ℝ 2 (P.levelTransverseTermFamily n m q (n + 1)
      (formDefect P n m (AddMonoidHom.id _) (planeWave q) (n + 1))) 0 :=
    contDiffAt_levelTransverseTermFamily (analyticAt_formDefect_apply (hV m) (h1 m) (hG m) le_rfl)
  -- the part which vanishes on the blocks of the cosets
  have hD : HasTopFibreVertexBoundsAlong atTop (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m (n + 1))))
      (fun m q ↦ P.levelTransverseTermFamily n m q (n + 1)
        (formDefect P n m (AddMonoidHom.id _) (planeWave q) (n + 1))) 0 :=
    .of_comp_realBlochProj (ρ := fun m ↦ P.levelBondRep n m (AddMonoidHom.id _) (n + 1))
      (fun m ↦ P.isComplexification_levelBondRep n m (AddMonoidHom.id _) (n + 1)) dD fun m q ↦ by
        filter_upwards [hinv m q, hset m q, (tendsto_planeWaveAverage_nhds_zero _ q).eventually
          (eventually_transverseCompression_formDefect_comp_realBlochProj
            (θ := AddMonoidHom.id _) (ψ₀ := planeWave q) (hV m) (h1 m) (hG m) le_rfl (hreg m))]
          with B hU hs h
        exact h hU hs
  have h (m q) := fderiv_levelSplitFormFamily_sub_terms q (hreg m) le_rfl
  exact hD.congr_fderiv (fun m q ↦ (h m q).1) fun m q ↦ (h m q).2

end ZeroCouplingSetting

end CoreLean.WilsonLoop
