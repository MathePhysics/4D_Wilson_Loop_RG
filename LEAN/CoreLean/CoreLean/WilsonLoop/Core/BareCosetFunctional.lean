module

public import CoreLean.WilsonLoop.Core.BlochLevelZero
public import CoreLean.WilsonLoop.Core.CoarsePlaneWave
public import CoreLean.WilsonLoop.Core.ExpFieldTranslation
public import CoreLean.WilsonLoop.Core.GaugeWard
public import CoreLean.WilsonLoop.Core.LevelFunctionalIsometry
public import CoreLean.WilsonLoop.Core.LevelOperatorsGauge
public import CoreLean.WilsonLoop.Core.OneLoopCosets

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

* `bareLevelFunctional hG φ ψ₀ U`: `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(U)` at a configuration `U` of the bare
  torus, for the cosets of a character `ψ₀` of a group `H` acting by the translations `φ`.
* `bareKerFunctional hG φ ψ₀ b`: the same at `U = e^{i⟨b⟩}` for the average `⟨b⟩` of `b` over
  `T_p = φ(ker ψ₀)`; for the translations of a coarser lattice it is the bare level of
  `S-prop:one-loop-window`, Step 2.
* `bareCosetFunctional hG q b`: the bare torus acting on itself, `ψ₀` the plane wave of `q`.
* `bareCosetSymbol G K ξ`: its symbol at the plane wave of the label of `ξ` on `(ℤ/K)^4`.

## Main statements

* `bareLevelFunctional_gauge`, `bareLevelFunctional_gauge_of_periodic`,
  `bareLevelFunctional_toConfig_gauge`: `F_0` on the cosets is invariant under the gauge
  transformations which commute with `T_p`, at every configuration and at the gauge fields.
* `analyticAt_bareKerFunctional`: `bareKerFunctional` is real analytic at `0` in the exponential
  chart, hence of class `C²` there (`contDiffAt_bareKerFunctional`).
* `fderiv_bareKerFunctional`: its first-order coefficient at `U = 1` vanishes, for a simple
  group.
* `vanishesOnGradients_bareKerFunctional`: its polarisation vanishes on the gradients.
* `analyticAt_bareCosetFunctional`, `fderiv_bareCosetFunctional`,
  `vanishesOnGradients_bareCosetFunctional`: the same for `bareCosetFunctional`.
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

* Supplement `S-prop:bare-polarisation` (Step 4), `S-prop:one-loop-window` (Step 2),
  `S-def:level-functionals`, `S-sec:symbols`.
-/

@[expose] public section

open Filter Finset Matrix CoreLean.MomentumSymbols
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N]

/-! ### The bare functional on the cosets -/

section Functional

variable {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K] {H : Type*} [AddCommGroup H]
  [Fintype H]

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

omit [NeZero N] [NeZero K] in
/-- **The configuration of a translated field is the translated configuration**:
`e^{i θ_y b} = θ_y e^{ib}` for the translations `θ_y` of the fields (`LatticeSymm.translation`) and
of the configurations (`StraightExtension.translate`), from `expField_fieldEquiv_translation`. -/
theorem toConfig_expField_fieldEquiv_translation (y : Site K) (b : Fin 4 × Site K → LieSpace hG) :
    (expField hG 1 ((LatticeSymm.translation y).fieldEquiv (LieSpace hG) b)).toConfig =
      StraightExtension.translate (expField hG 1 b).toConfig y := by
  rw [expField_fieldEquiv_translation, LatticeSymm.toConfig_pullback_translation_inv]

omit [NeZero N] [NeZero K] in
/-- **`e^{ib}` is fixed by the translations which fix `b`.** -/
theorem translate_expField_toConfig {y : Site K} {b : Fin 4 × Site K → LieSpace hG}
    (hb : (LatticeSymm.translation y).fieldEquiv (LieSpace hG) b = b) :
    StraightExtension.translate (expField hG 1 b).toConfig y = (expField hG 1 b).toConfig := by
  rw [← toConfig_expField_fieldEquiv_translation, hb]

omit [NeZero N] in
/-- **`e^{ib}` at the average of `b` over `T_ξ` is fixed by the translations of `T_ξ`**, the
average being fixed by them (`fieldEquiv_translation_planeWaveAverage`). -/
theorem translate_bareCosetConfig (q : Site K) {y : Site K} (hy : y ∈ (planeWave q).ker)
    (b : Fin 4 × Site K → LieSpace hG) :
    StraightExtension.translate (bareCosetConfig hG q b) y = bareCosetConfig hG q b :=
  translate_expField_toConfig hG (fieldEquiv_translation_planeWaveAverage hy b)

omit [NeZero N] in
/-- **`e^{ib}` at the average of `b` is real analytic in `b`** (`analyticAt_expField_apply`, the
average being a continuous linear map). -/
theorem analyticAt_bareCosetConfig_apply (q : Site K) (σ : Fin 4) (w : Site K)
    (b₀ : Fin 4 × Site K → LieSpace hG) :
    AnalyticAt ℝ (fun b ↦ ((bareCosetConfig hG q b σ w : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) b₀ :=
  (analyticAt_expField_apply hG 1 σ w _).comp ((planeWaveAverage _ q).analyticAt b₀)

/-- **The bare functional on the cosets `𝒪 ≠ ℤp` at a configuration `U`** (Supplement
`S-prop:bare-polarisation`: "`-F_0` … on the bare lattice, coset by coset";
`S-def:level-functionals` at the level `0`; `S-prop:one-loop-window`, Step 2, for the cosets of a
coarser lattice): `-Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(U)` (`sumBlochLevelFunctional` at `j = 0`), with the
Hessian `h(U) = (1 - Π_D) Δ(U) (1 - Π_D)` (`gaugeInvariantHessian`) and the covariant derivative
`D_U` (`covariantDerivative`) of the bare torus, the cosets being those of a character `ψ₀` of a
group `H` acting on the torus by the translations `φ`.  For the bare torus acting on itself and
`ψ₀` the plane wave of `q` these are the cosets of `S-prop:bare-polarisation`
(`bareCosetFunctional`); for the translations of `T^{(k)}` read on the fine lattice, those of
`S-prop:one-loop-window`, Step 2.  At the level `0` the averages `Q̃_j` do not enter. -/
def bareLevelFunctional (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (U : Config N K) : ℝ :=
  -sumBlochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
    (gaugeInvariantHessian hG U) (fun _ ↦ covariantDerivative hG 1 U) (fun _ ↦ LinearMap.id) 0

/-- **The bare functional on the cosets `𝒪 ≠ ℤξ`** (Supplement `S-prop:bare-polarisation`):
`-Σ_{𝒪 ≠ ℤξ} F_{0,𝒪}(e^{ib})` at the average of `b` over `T_ξ` (`bareCosetConfig`), the bare torus
acting on itself.  It is the case `φ = id`, `ψ₀ = ψ_q` of `bareKerFunctional`
(`bareCosetFunctional_eq_bareKerFunctional`). -/
def bareCosetFunctional (q : Site K) (b : Fin 4 × Site K → LieSpace hG) : ℝ :=
  bareLevelFunctional hG (AddMonoidHom.id (Site K)) (planeWave q) (bareCosetConfig hG q b)

/-- **`F_0` on the cosets is gauge invariant** (Supplement `S-prop:bare-polarisation`, Step 4: "on
each coset `F_0` is invariant under the gauge transformations which commute with `T_ξ`, because
these preserve the cosets and every operator of `F_0` is gauge covariant"): for every
configuration `U` of the bare torus and every gauge transformation `u` with values in `G` such
that `Ad_u` commutes with the translations `T_p = φ(ker ψ₀)`, that is
`Ad_{u(x + φ t)} = Ad_{u(x)}` for `t ∈ ker ψ₀`, `F_0(U^u) = F_0(U)`.  This allows `u(x + φ t)` to
differ from `u(x)` by a central element; for `u` invariant under `T_p` it is
`bareLevelFunctional_gauge_of_periodic`.

The operators `h(U^u) = Ad_u h(U) Ad_u⁻¹` and `D_{U^u} = Ad_u D_U Ad_u⁻¹` are conjugate by the
isometries `Ad_u` of the `𝔤`-valued forms (`gaugeInvariantHessian_gauge`,
`covariantDerivative_gauge`), which commute with the translations of `T_p`
(`isKerIntertwining_adL2_bond`, `isKerIntertwining_adL2_site`); the functional of a level on the
blocks is invariant under such a conjugation of its operators
(`sumBlochLevelFunctional_of_isometry`). -/
theorem bareLevelFunctional_gauge (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (U : Config N K)
    {u : Site K → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, LieSpace.adHom hG (u (x + φ t)) = LieSpace.adHom hG (u x)) :
    bareLevelFunctional hG φ ψ₀ (U.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) =
      bareLevelFunctional hG φ ψ₀ U := by
  rw [bareLevelFunctional, bareLevelFunctional, neg_inj]
  refine sumBlochLevelFunctional_of_isometry (j := 0) (e₀ := LieSpace.adL2 hG fun b ↦ u b.2)
    (eZ := LieSpace.adL2 hG fun b ↦ u b.2) (eY := LieSpace.adL2 hG u)
    isUnitary_bondTranslationRep isUnitary_bondTranslationRep (isKerIntertwining_adL2_bond hu)
    (isKerIntertwining_adL2_bond hu) (isKerIntertwining_adL2_site hu)
    (gaugeInvariantHessian_gauge hG U u) (fun _ ↦ ?_) (covariantDerivative_gauge hG 1 U u)
  rw [seqComp_zero, LinearMap.id_apply, LinearMap.id_apply]

/-- **`F_0` on the cosets is invariant under the gauge transformations invariant under `T_p`**
(`bareLevelFunctional_gauge`). -/
theorem bareLevelFunctional_gauge_of_periodic (φ : H →+ Site K) (ψ₀ : AddChar H ℂ)
    (U : Config N K) {u : Site K → G.carrier} (hu : ∀ t ∈ ψ₀.ker, ∀ x, u (x + φ t) = u x) :
    bareLevelFunctional hG φ ψ₀ (U.gauge fun x ↦ (u x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) =
      bareLevelFunctional hG φ ψ₀ U :=
  bareLevelFunctional_gauge hG φ ψ₀ U fun t ht x ↦ by rw [hu t ht x]

/-- **`F_0` on the cosets is gauge invariant on the gauge fields** (`bareLevelFunctional_gauge`
for the configuration of a gauge field, `GField.toConfig_gauge`). -/
theorem bareLevelFunctional_toConfig_gauge (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (V : GField G K)
    {u : Site K → G.carrier}
    (hu : ∀ t ∈ ψ₀.ker, ∀ x, LieSpace.adHom hG (u (x + φ t)) = LieSpace.adHom hG (u x)) :
    bareLevelFunctional hG φ ψ₀ (V.gauge u).toConfig = bareLevelFunctional hG φ ψ₀ V.toConfig :=
  bareLevelFunctional_gauge hG φ ψ₀ V.toConfig hu

/-! ### The bare functional read on the fields of the cosets -/

/-- **The bare functional on the cosets of `ψ₀`, read on the fields** (Supplement
`S-prop:bare-polarisation`; `S-prop:one-loop-window`, Step 2, with `S-lem:level-lift`(iv) at
`j = 0`: `𝔣_0(b) = -F_0(e^{ib})`): `b ↦ -Σ_{𝒪 ≠ ℤp} F_{0,𝒪}(e^{i⟨b⟩})`, `⟨b⟩` the average of `b`
over the translations `T_p = φ(ker ψ₀)` (`kerAverage`).  The average restricts the function to the
fields invariant under `T_p`, on which the Bloch blocks of the cosets are invariant subspaces of
the operators of the level; off them the blocks are not invariant under `h(U)`, whose kernel
changes at `U = 1`, and the functional need not be of class `C²` at `0`. -/
def bareKerFunctional (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (b : Fin 4 × Site K → LieSpace hG) :
    ℝ :=
  bareLevelFunctional hG φ ψ₀ (expField hG 1 (kerAverage _ φ ψ₀ b)).toConfig

/-- **On the bare torus acting on itself the functional is `bareCosetFunctional`**, the average over
`φ(ker ψ_q)` being `planeWaveAverage` (`kerAverage_id_planeWave`). -/
theorem bareCosetFunctional_eq_bareKerFunctional (q : Site K) :
    bareCosetFunctional hG q = bareKerFunctional hG (AddMonoidHom.id (Site K)) (planeWave q) := by
  funext b
  rw [bareKerFunctional, kerAverage_id_planeWave]
  rfl

omit [NeZero N] [Fintype H] in
/-- **`e^{i⟨b⟩}` is fixed by the translations of `T_p`**, the average being fixed by them
(`fieldEquiv_translation_kerAverage`). -/
theorem translate_expField_kerAverage (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) {t : H}
    (ht : t ∈ ψ₀.ker) (b : Fin 4 × Site K → LieSpace hG) :
    StraightExtension.translate (expField hG 1 (kerAverage _ φ ψ₀ b)).toConfig (φ t) =
      (expField hG 1 (kerAverage _ φ ψ₀ b)).toConfig :=
  translate_expField_toConfig hG (fieldEquiv_translation_kerAverage ht b)

/-- **`F_0` on the cosets is real analytic at the trivial field** (Supplement `S-sec:symbols`,
"Cosets", and `S-prop:bare-polarisation`: on a coset `𝒪 ≠ ℤp` the functional is real-analytic in
`b` near `0`): on the cosets `𝒪 ≠ ℤp`, which contain no zero momentum, `D_U` is injective and
`h(U)` positive definite on the complement of the range of `D_U` at `U = 1`, so the determinants
of `S-eq:level-functional` are analytic and positive near `U = 1`.

On each coset this is `analyticAt_blochLevelFunctional_zero`, the configuration `e^{i⟨b⟩}` being
analytic in `b` (`analyticAt_expField_apply`) and fixed by the translations of `T_p`
(`translate_expField_kerAverage`). -/
theorem analyticAt_bareKerFunctional (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) :
    AnalyticAt ℝ (bareKerFunctional hG φ ψ₀) 0 := by
  have key := fun O (hO : O ∈ ψ₀.nonzeroBlochPairs) ↦
    analyticAt_blochLevelFunctional_zero hG φ ψ₀ (p₀ := 0)
      (U := fun b ↦ (expField hG 1 (kerAverage _ φ ψ₀ b)).toConfig)
      (fun σ w ↦ (analyticAt_expField_apply hG 1 σ w _).comp
        ((kerAverage (LieSpace hG) φ ψ₀).analyticAt 0))
      (by simp) (.of_forall fun b _ ht ↦ translate_expField_kerAverage hG φ ψ₀ ht b)
      (fun _ ↦ LinearMap.id) hO
  exact (Finset.analyticAt_fun_sum _ key).neg

/-- **`F_0` on the cosets is of class `C²` at the trivial field**, being real analytic there
(`analyticAt_bareKerFunctional`). -/
theorem contDiffAt_bareKerFunctional (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) :
    ContDiffAt ℝ 2 (bareKerFunctional hG φ ψ₀) 0 :=
  (analyticAt_bareKerFunctional hG φ ψ₀).contDiffAt

/-- **The bare functional is invariant under the constant gauge transformations**: `Ad_w`
commutes with the average over `T_p`, `e^{i Ad_w b} = w e^{ib} w⁻¹` (`expField_one_adField`), and
the constant gauge transformations commute with the translations (`bareLevelFunctional_gauge`). -/
theorem bareKerFunctional_comp_adField (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) (w : G.carrier) :
    bareKerFunctional hG φ ψ₀ ∘ adField hG _ w = bareKerFunctional hG φ ψ₀ := by
  funext b
  rw [Function.comp_apply, bareKerFunctional, bareKerFunctional, kerAverage_adField,
    expField_one_adField,
    bareLevelFunctional_toConfig_gauge hG φ ψ₀ _ (u := fun _ ↦ w) fun _ _ _ ↦ rfl]

/-- **The first-order coefficient of `F_0` at `U = 1` vanishes** (Supplement
`S-prop:bare-polarisation`, Step 4: "a constant mode gives an invariant element of the simple Lie
algebra, which is zero"), for a simple group: the bare functional is invariant under the constant
gauge transformations (`fderiv_eq_zero_of_comp_adField`). -/
theorem fderiv_bareKerFunctional (hsimple : G.IsSimple) (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) :
    fderiv ℝ (bareKerFunctional hG φ ψ₀) 0 = 0 :=
  fderiv_eq_zero_of_comp_adField hsimple fun w ↦
    .of_eq (bareKerFunctional_comp_adField hG φ ψ₀ w)

/-- **The polarisation of `F_0` on the cosets vanishes on the gradients** (Supplement
`S-prop:bare-polarisation`, Step 4, "differentiating `⟨∇F₀(U), D_U λ⟩ ≡ 0` at `U = 1`"), for a
compact simple group: the Ward identity `polarisation_bondGradient_eq_zero_of_gauge` for the
subgroup `T_p = φ(ker ψ₀)`. -/
theorem vanishesOnGradients_bareKerFunctional [CompactSpace G.carrier] (hsimple : G.IsSimple)
    (φ : H →+ Site K) (ψ₀ : AddChar H ℂ) : VanishesOnGradients (bareKerFunctional hG φ ψ₀) :=
  vanishesOnGradients_of_polarisation fun l B ↦
    polarisation_bondGradient_eq_zero_of_gauge (ψ₀.ker.map φ)
      (F := fun V ↦ bareLevelFunctional hG φ ψ₀ V.toConfig)
      (fun V _ hu ↦ bareLevelFunctional_toConfig_gauge hG φ ψ₀ V fun t ht x ↦ by
        rw [hu _ (AddSubgroup.mem_map_of_mem φ ht) x])
      (contDiffAt_bareKerFunctional hG φ ψ₀) (fderiv_bareKerFunctional hG hsimple φ ψ₀) l B

/-! ### The bare torus acting on itself -/

/-- **`F_0` on the cosets of `ξ` is real analytic at the trivial field**
(`analyticAt_bareKerFunctional`). -/
theorem analyticAt_bareCosetFunctional (q : Site K) :
    AnalyticAt ℝ (bareCosetFunctional hG q) 0 := by
  rw [bareCosetFunctional_eq_bareKerFunctional]
  exact analyticAt_bareKerFunctional hG _ _

/-- **`F_0` on the cosets of `ξ` is of class `C²` at the trivial field.** -/
theorem contDiffAt_bareCosetFunctional (q : Site K) :
    ContDiffAt ℝ 2 (bareCosetFunctional hG q) 0 :=
  (analyticAt_bareCosetFunctional hG q).contDiffAt

/-- **`F_0` on the cosets of `ξ` is invariant under the constant gauge transformations**
(`bareKerFunctional_comp_adField`). -/
theorem bareCosetFunctional_comp_adField (q : Site K) (w : G.carrier) :
    bareCosetFunctional hG q ∘ adField hG _ w = bareCosetFunctional hG q := by
  rw [bareCosetFunctional_eq_bareKerFunctional]
  exact bareKerFunctional_comp_adField hG _ _ w

/-- **The first-order coefficient of `F_0` on the cosets of `ξ` at `U = 1` vanishes**, for a simple
group (`fderiv_bareKerFunctional`). -/
theorem fderiv_bareCosetFunctional (hsimple : G.IsSimple) (q : Site K) :
    fderiv ℝ (bareCosetFunctional hG q) 0 = 0 := by
  rw [bareCosetFunctional_eq_bareKerFunctional]
  exact fderiv_bareKerFunctional hG hsimple _ _

/-- **The polarisation of `F_0` on the cosets of `ξ` vanishes on the gradients**, for a compact
simple group (`vanishesOnGradients_bareKerFunctional`). -/
theorem vanishesOnGradients_bareCosetFunctional [CompactSpace G.carrier] (hsimple : G.IsSimple)
    (q : Site K) : VanishesOnGradients (bareCosetFunctional hG q) := by
  rw [bareCosetFunctional_eq_bareKerFunctional]
  exact vanishesOnGradients_bareKerFunctional hG hsimple _ _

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
  exact hPi.conjTranspose_mul_mul.smul _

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
