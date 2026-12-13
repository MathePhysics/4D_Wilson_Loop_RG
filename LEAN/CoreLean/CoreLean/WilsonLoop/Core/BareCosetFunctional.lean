import CoreLean.WilsonLoop.Core.BlochLevelZero
import CoreLean.WilsonLoop.Core.GaugeWard
import CoreLean.WilsonLoop.Core.LevelFunctionalIsometry
import CoreLean.WilsonLoop.Core.LevelOperatorsGauge
import CoreLean.WilsonLoop.Core.OneLoopCosets

/-!
# The bare functional on the cosets, and its transversality

Supplement `S-prop:bare-polarisation`: on the bare torus `(ℤ/K)^4`, at the label `q` of a momentum
`ξ`, the functional `-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(U)` of `S-def:level-functionals` at the level `0`
(`bareLevelFunctional`) is read at the configuration `e^{ib}` of the average of `b` over the
translations `T_ξ` which fix the plane wave of `q` (`bareCosetFunctional`), and the coset sum of
`S-sec:symbols` is its symbol at the plane wave of `q` (`bareCosetSymbol`).

Step 4 of the proof of `S-prop:bare-polarisation` shows that these symbols are transverse to the
gradients: "on each coset `F_0` is invariant under the gauge transformations which commute with
`T_ξ`", its first-order coefficient at `U = 1` vanishes, and "differentiating
`⟨∇F₀(U), D_U λ⟩ ≡ 0` at `U = 1` therefore gives `Ψ_0(ξ) v̌(ξ) = 0` on each coset".  Here the
vanishing of the first-order coefficient comes from the invariance under the constant gauge
transformations and the simplicity of `G` (`fderiv_eq_zero_of_comp_adField`), and the
differentiation is the Ward identity `polarisation_bondGradient_eq_zero_of_gauge`.

## Main definitions

* `bareLevelFunctional hG q U`: `-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(U)` at a configuration `U` of the bare
  torus.
* `bareCosetFunctional hG q b`: the same at `U = e^{ib}` for the average of `b` over `T_ξ`.
* `bareCosetSymbol G K ξ`: its symbol at the plane wave of the label of `ξ` on `(ℤ/K)^4`.

## Main statements

* `bareLevelFunctional_gauge`, `bareLevelFunctional_gauge_of_periodic`,
  `bareLevelFunctional_toConfig_gauge`: `F_0` on the cosets is invariant under the gauge
  transformations which commute with `T_ξ`, at every configuration and at the gauge fields.
* `analyticAt_bareCosetFunctional`: it is real analytic at `0` in the exponential chart, hence
  of class `C²` there (`contDiffAt_bareCosetFunctional`).
* `fderiv_bareCosetFunctional`: its first-order coefficient at `U = 1` vanishes, for a simple
  group.
* `vanishesOnGradients_bareCosetFunctional`: its polarisation vanishes on the gradients.
* `annihilates_bareCosetSymbol`: **Step 4 on each torus**, the coset sum `Ψ^{(K)}_0(ξ)`
  annihilates the symbol `v(ξ) = d1sym ξ` of the gradient on both sides.

## Implementation notes

* The gauge invariance holds at every configuration, not only at the gauge fields: the operators
  of the level are covariant (`Core/LevelOperatorsGauge.lean`) and the functional of a level is
  invariant under isometries (`Core/LevelFunctionalIsometry.lean`), also at its junk values.
* The analyticity of `F_0` near `U = 1` on the cosets `𝒪 ≠ ℤξ`, which the Supplement uses without
  proof, is `analyticAt_blochLevelFunctional_zero` on each coset: `e^{ib}` at the average of `b`
  commutes with the translations of `T_ξ` (`translate_bareCosetConfig`), so the operators of the
  level do, and at `U = 1` the covariant derivative is injective and the Hessian positive on the
  complement of the range of `D` on these cosets.

## References

* Supplement `S-prop:bare-polarisation` (Step 4), `S-def:level-functionals`, `S-sec:symbols`.
-/

open Filter Finset Matrix CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N]

/-! ### The bare functional on the cosets -/

section Functional

variable {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

/-- **The bare configuration read on the fields of the cosets of `ξ`** (Supplement
`S-prop:bare-polarisation`, `S-sec:symbols`, "Cosets"): `e^{ib}` at the average of `b` over the
translations `T_ξ` which fix the plane wave of `q` (`planeWaveAverage`), as a configuration of the
bare torus. -/
abbrev bareCosetConfig (q : Site K) (b : Fin 4 × Site K → LieSpace hG) : Config N K :=
  (expField hG 1 (planeWaveAverage _ q b)).toConfig

omit [NeZero N] in
/-- `e^{ib}` at the average of `b` is `1` at `b = 0`. -/
@[simp]
theorem bareCosetConfig_zero (q : Site K) : bareCosetConfig hG q 0 = 1 := by
  simp [bareCosetConfig]

omit [NeZero N] in
/-- **`e^{ib}` at the average of `b` over `T_ξ` is fixed by the translations of `T_ξ`**, the
average being fixed by them (`fieldEquiv_translation_planeWaveAverage`). -/
theorem translate_bareCosetConfig (q : Site K) {y : Site K} (hy : y ∈ (planeWave q).ker)
    (b : Fin 4 × Site K → LieSpace hG) :
    StraightExtension.translate (bareCosetConfig hG q b) y = bareCosetConfig hG q b := by
  funext μ z
  have h := congrFun (fieldEquiv_translation_planeWaveAverage (E := LieSpace hG) hy b) (μ, z)
  have hs : (translateBond y).symm (μ, z) = (μ, z - y) := by
    simp [translateBond, sub_eq_neg_add]
  simp only [LatticeSymm.fieldEquiv_translation, permField_apply, Pi.one_apply, Units.val_one,
    one_smul, hs] at h
  simp only [StraightExtension.translate, bareCosetConfig, GField.toConfig_apply, expField_apply,
    h]
  rfl

omit [NeZero N] in
/-- **`e^{ib}` at the average of `b` is real analytic in `b`** (`analyticAt_expField_apply`, the
average being a continuous linear map). -/
theorem analyticAt_bareCosetConfig_apply (q : Site K) (σ : Fin 4) (w : Site K)
    (b₀ : Fin 4 × Site K → LieSpace hG) :
    AnalyticAt ℝ (fun b ↦ ((bareCosetConfig hG q b σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) b₀ :=
  (analyticAt_expField_apply hG 1 σ w _).comp ((planeWaveAverage _ q).analyticAt b₀)

/-- **The bare functional on the cosets `𝒪 ≠ ℤξ` at a configuration `U`** (Supplement
`S-prop:bare-polarisation`: "`-F_0` … on the bare lattice, coset by coset";
`S-def:level-functionals` at the level `0`): `-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(U)` (`sumBlochLevelFunctional`
at `j = 0`), with the Hessian `h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` (`gaugeInvariantHessian`) and the
covariant derivative `D_U` (`covariantDerivative`) of the bare torus, the translations of the
torus acting on itself.  At the level `0` the averages `Q̃_j` do not enter. -/
def bareLevelFunctional (q : Site K) (U : Config N K) : ℝ :=
  -sumBlochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site K)) hG)
    (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site K)) hG) (planeWave q)
    (gaugeInvariantHessian hG U) (fun _ ↦ covariantDerivative hG 1 U) (fun _ ↦ LinearMap.id) 0

/-- **The bare functional on the cosets `𝒪 ≠ ℤξ`** (Supplement `S-prop:bare-polarisation`):
`-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(e^{ib})` at the average of `b` over `T_ξ` (`bareCosetConfig`). -/
def bareCosetFunctional (q : Site K) (b : Fin 4 × Site K → LieSpace hG) : ℝ :=
  bareLevelFunctional hG q (bareCosetConfig hG q b)

/-- **`F_0` on the cosets is gauge invariant** (Supplement `S-prop:bare-polarisation`, Step 4: "on
each coset `F_0` is invariant under the gauge transformations which commute with `T_ξ`, because
these preserve the cosets and every operator of `F_0` is gauge covariant"): for every
configuration `U` of the bare torus and every gauge transformation `u` with values in `G` such
that `Ad_u` commutes with the translations `T_ξ` which fix the plane wave of `q`, that is
`Ad_{u(x + t)} = Ad_{u(x)}` for these `t`, `F_0(U^u) = F_0(U)`.  This allows `u(x + t)` to differ
from `u(x)` by a central element; for `u` invariant under `T_ξ` it is
`bareLevelFunctional_gauge_of_periodic`.

The operators `h(U^u) = Ad_u h(U) Ad_u⁻¹` and `D_{U^u} = Ad_u D_U Ad_u⁻¹` are conjugate by the
isometries `Ad_u` of the `𝔤`-valued forms (`gaugeInvariantHessian_gauge`,
`covariantDerivative_gauge`), which commute with the translations of `T_ξ`
(`isKerIntertwining_adL2_bond`, `isKerIntertwining_adL2_site`); the functional of a level on the
blocks is invariant under such a conjugation of its operators
(`sumBlochLevelFunctional_of_isometry`). -/
theorem bareLevelFunctional_gauge (q : Site K) (U : Config N K) {u : Site K → G.carrier}
    (hu : ∀ t ∈ (planeWave q).ker, ∀ x,
      LieSpace.adHom hG (u (x + t)) = LieSpace.adHom hG (u x)) :
    bareLevelFunctional hG q (U.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) =
      bareLevelFunctional hG q U := by
  rw [bareLevelFunctional, bareLevelFunctional, neg_inj]
  refine sumBlochLevelFunctional_of_isometry (j := 0) (e₀ := LieSpace.adL2 hG fun b ↦ u b.2)
    (eZ := LieSpace.adL2 hG fun b ↦ u b.2) (eY := LieSpace.adL2 hG u)
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep (isKerIntertwining_adL2_bond hu)
    (isKerIntertwining_adL2_bond hu) (isKerIntertwining_adL2_site hu)
    (gaugeInvariantHessian_gauge hG U u) (fun _ ↦ ?_) (covariantDerivative_gauge hG 1 U u)
  rw [seqComp_zero, LinearMap.id_apply, LinearMap.id_apply]

/-- **`F_0` on the cosets is invariant under the gauge transformations invariant under `T_ξ`**
(`bareLevelFunctional_gauge`). -/
theorem bareLevelFunctional_gauge_of_periodic (q : Site K) (U : Config N K)
    {u : Site K → G.carrier} (hu : ∀ t ∈ (planeWave q).ker, ∀ x, u (x + t) = u x) :
    bareLevelFunctional hG q (U.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) =
      bareLevelFunctional hG q U :=
  bareLevelFunctional_gauge hG q U fun t ht x ↦ by rw [hu t ht x]

/-- **`F_0` on the cosets is gauge invariant on the gauge fields** (`bareLevelFunctional_gauge`
for the configuration of a gauge field, `GField.toConfig_gauge`). -/
theorem bareLevelFunctional_toConfig_gauge (q : Site K) (V : GField G K)
    {u : Site K → G.carrier} (hu : ∀ t ∈ (planeWave q).ker, ∀ x,
      LieSpace.adHom hG (u (x + t)) = LieSpace.adHom hG (u x)) :
    bareLevelFunctional hG q (V.gauge u).toConfig = bareLevelFunctional hG q V.toConfig :=
  bareLevelFunctional_gauge hG q V.toConfig hu

/-- **`F_0` on the cosets is real analytic at the trivial field** (Supplement `S-sec:symbols`,
"Cosets", and `S-prop:bare-polarisation`: on a coset `𝒪 ≠ ℤξ` the functional is real-analytic in
`b` near `0`): on the cosets `𝒪 ≠ ℤξ`, which contain no zero momentum, `D_U` is injective and
`h(U)` positive definite on the complement of the range of `D_U` at `U = 1`, so the determinants
of `S-eq:level-functional` are analytic and positive near `U = 1`.

On each coset this is `analyticAt_blochLevelFunctional_zero`, the configuration `e^{ib}` at the
average of `b` being analytic in `b` (`analyticAt_bareCosetConfig_apply`) and fixed by the
translations of `T_ξ` (`translate_bareCosetConfig`). -/
theorem analyticAt_bareCosetFunctional (q : Site K) :
    AnalyticAt ℝ (bareCosetFunctional hG q) 0 := by
  have key := fun O (hO : O ∈ (planeWave q).nonzeroBlochPairs) ↦
    analyticAt_blochLevelFunctional_zero hG (AddMonoidHom.id (Site K)) (planeWave q)
      (U := bareCosetConfig hG q) (p₀ := 0) (analyticAt_bareCosetConfig_apply hG q · · 0)
      (bareCosetConfig_zero hG q) (.of_forall fun b y hy ↦ translate_bareCosetConfig hG q hy b)
      (fun _ ↦ LinearMap.id) hO
  exact (Finset.analyticAt_fun_sum _ key).neg

/-- **`F_0` on the cosets is of class `C²` at the trivial field**, being real analytic there
(`analyticAt_bareCosetFunctional`). -/
theorem contDiffAt_bareCosetFunctional (q : Site K) :
    ContDiffAt ℝ 2 (bareCosetFunctional hG q) 0 :=
  (analyticAt_bareCosetFunctional hG q).contDiffAt

/-- **The bare functional is invariant under the constant gauge transformations**: `Ad_w`
commutes with the average over `T_ξ`, `e^{i Ad_w b} = w e^{ib} w⁻¹` (`expChart_adHom`), and the
constant gauge transformations commute with the translations (`bareLevelFunctional_gauge`). -/
theorem bareCosetFunctional_comp_adField (q : Site K) (w : G.carrier) :
    bareCosetFunctional hG q ∘ adField hG _ w = bareCosetFunctional hG q := by
  funext b
  have hP : planeWaveAverage _ q (adField hG _ w b) = adField hG _ w (planeWaveAverage _ q b) := by
    funext c
    simp only [planeWaveAverage, fieldMatrixMap_apply, adField_apply, map_sum, map_smul]
  have hexp : expField hG 1 (adField hG _ w (planeWaveAverage _ q b)) =
      (expField hG 1 (planeWaveAverage _ q b)).gauge fun _ ↦ w := by
    funext μ x
    simp only [GField.gauge, expField_apply, adField_apply, Pi.one_apply, mul_one,
      LieSpace.expChart_adHom]
  rw [Function.comp_apply, bareCosetFunctional, bareCosetFunctional, bareCosetConfig, hP, hexp,
    bareLevelFunctional_toConfig_gauge hG q _ (u := fun _ ↦ w) fun _ _ _ ↦ rfl]

/-- **The first-order coefficient of `F_0` at `U = 1` vanishes** (Supplement
`S-prop:bare-polarisation`, Step 4: "a constant mode gives an invariant element of the simple Lie
algebra, which is zero"), for a simple group: the bare functional is invariant under the constant
gauge transformations (`fderiv_eq_zero_of_comp_adField`). -/
theorem fderiv_bareCosetFunctional (hsimple : G.IsSimple) (q : Site K) :
    fderiv ℝ (bareCosetFunctional hG q) 0 = 0 :=
  fderiv_eq_zero_of_comp_adField hsimple fun w ↦ .of_eq (bareCosetFunctional_comp_adField hG q w)

/-- **The polarisation of `F_0` on the cosets vanishes on the gradients** (Supplement
`S-prop:bare-polarisation`, Step 4, "differentiating `⟨∇F₀(U), D_U λ⟩ ≡ 0` at `U = 1`"), for a
compact simple group: the Ward identity `polarisation_bondGradient_eq_zero_of_gauge` for the
subgroup `T_ξ`. -/
theorem vanishesOnGradients_bareCosetFunctional [CompactSpace G.carrier] (hsimple : G.IsSimple)
    (q : Site K) : VanishesOnGradients (bareCosetFunctional hG q) :=
  vanishesOnGradients_of_polarisation fun l B ↦
    polarisation_bondGradient_eq_zero_of_gauge (planeWave q).ker
      (F := fun V ↦ bareLevelFunctional hG q V.toConfig)
      (fun V _ hu ↦ bareLevelFunctional_toConfig_gauge hG q V fun t ht x ↦ by rw [hu t ht x])
      (contDiffAt_bareCosetFunctional hG q)
      (fderiv_bareCosetFunctional hG hsimple q) l B

end Functional

/-! ### The coset sums and their transversality -/

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The coset sum of the bare functional at the momentum `ξ`** (Supplement `S-sec:symbols`,
"Symbols": `|T|⁻¹ Π^{(K)}_{-F_0}(ξ)` on the bare torus `(ℤ/K)^4`): the symbol of
`bareCosetFunctional` at the plane wave of the label of momentum `ξ`; `0` at the momenta of no
label and at `ξ ≡ 0`, where no cosets are formed. -/
def bareCosetSymbol (K : ℕ) [NeZero K] (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (K := K) (fun q ↦ if q = 0 then 0 else
    planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q) ξ

/-- **Step 4 at the plane wave** (Supplement `S-prop:bare-polarisation`, Step 4: "`Ψ_0(ξ) v̌(ξ) = 0`
on each coset"): for a simple group the symbol of the bare functional at the plane wave of `q`
annihilates `v(p) = d1sym p` on both sides, `p` the momentum of `q` (base phases): its matrix
annihilates the gradient `dψ_q = W_q v(p)` of the plane wave (`bondGradient_planeWave`,
`annihilates_polarisationMatrix_bondGradient`). -/
theorem annihilates_planeWaveSymbol_bareCosetFunctional (hsimple : G.IsSimple) {K : ℕ} [NeZero K]
    (q : Site K) :
    (planeWaveSymbol (bareCosetFunctional G.lieInput_of_compactSpace q) q).Annihilates
      (d1sym (momentum q)) := by
  have hF := contDiffAt_bareCosetFunctional G.lieInput_of_compactSpace q
  have hPi := annihilates_polarisationMatrix_bondGradient hF
    (vanishesOnGradients_bareCosetFunctional G.lieInput_of_compactSpace hsimple q) (planeWave q)
  rw [bondGradient_planeWave, ← planeWaveMatrix_mulVec] at hPi
  set M := (planeWaveMatrix q)ᴴ *
    polarisationMatrix (bareCosetFunctional G.lieInput_of_compactSpace q) * planeWaveMatrix q
  have hM : M *ᵥ d1sym (momentum q) = 0 := by
    simp only [M, ← mulVec_mulVec, hPi.mulVec_eq_zero, mulVec_zero]
  have hH : Mᴴ = M := by
    simp only [M, conjTranspose_mul, conjTranspose_conjTranspose,
      (isHermitian_polarisationMatrix hF).eq, Matrix.mul_assoc]
  refine Matrix.Annihilates.smul ⟨hM, ?_⟩ _
  rw [← hH, ← star_mulVec, hM, star_zero]

/-- **Step 4 on each torus** (Supplement `S-prop:bare-polarisation`, Step 4: "`Ψ_0(ξ) v̌(ξ) = 0`
on each coset", and `Ψ_0` Hermitian): for a simple group the coset sum `Ψ^{(K)}_0(ξ)` annihilates
`v(ξ) = d1sym ξ` on both sides, at every momentum `ξ` and on every torus. -/
theorem annihilates_bareCosetSymbol (hsimple : G.IsSimple) (K : ℕ) [NeZero K]
    (ξ : Fin 4 → ℝ) : (bareCosetSymbol G K ξ).Annihilates (d1sym ξ) := by
  refine Matrix.Annihilates.sum fun q hq ↦ ?_
  split_ifs
  · exact annihilates_zero _
  · rw [← (mem_filter.1 hq).2]
    exact annihilates_planeWaveSymbol_bareCosetFunctional G hsimple q

end CoreLean.WilsonLoop
