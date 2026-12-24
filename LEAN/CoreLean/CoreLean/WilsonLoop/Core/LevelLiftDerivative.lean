module

public import CoreLean.WilsonLoop.Core.AdEquivariant
public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.Core.LevelLiftField
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.GaugeGroup.LogChartCovariance

@[expose] public section

/-!
# The derivatives of the lifts of the fields to the levels

Supplement `S-lem:level-lift`(iii) computes the derivative at `0` of the lift
`B_j(B) = (1/i) log M^j(e^{ia₀ℋ_k(B)})` of a field `B` of `T^{(k)}` to the level `j`:
`a_j Q_j H_k - d Λ_j`, with the average `Q_j = Q_j(id)`, the derivative `H_k` of `ℋ_k` (so that
`a₀ H_k` is that of `a₀ ℋ_k`, `S-lem:level-lift`(ii)), and the gradient of a linear map `Λ_j`.
Its proof is the chain rule through `B_0 = a₀ ℋ_k`.  This file proves the chain-rule part of that
statement for the lifts `B'_{j+1}(B) = (1/i) log M^{j+1}(U_{n+1}(e^{iB}))` of
`Core/LevelLiftField.lean`, with the derivative of the lift `B'_0` to the fine lattice in place of
`a₀ H_k`, and that the derivatives act on the components of `𝔤` alike.

* **The fine lift.**  `fineLift P n m B = (1/i) log U_{n+1}(e^{iB})`, the field of the fine
  lattice, is the lift to the level `0` (`B_0 = a₀ ℋ_k` in the source, here moved by `w_B`).  It
  vanishes at `0` and is analytic there, from `ZeroCouplingSetting.analyticAt_levelMinimiser`
  (Core `thm:background-field`(iii), cited and sorried).
* **The chain rule.**  Near `0`, `U_{n+1}(e^{iB}) = e^{i B'_0(B)}`, so
  `B'_{j+1} = ((1/i) log M^{j+1}(e^{i ·})) ∘ B'_0`, and
  `D B'_{j+1}(0) = (L^{j+1} Q_{j+1} - d Λ) ∘ D B'_0(0)` (`exists_hasFDerivAt_levelLift`) by
  `Scales.exists_hasFDerivAt_logField_fieldAverage_expField`.
* **The components.**  The lifts are covariant under the constant gauge transformations:
  `B'_{j+1}(Ad_w ∘ B) = Ad_w ∘ B'_{j+1}(B)` (`levelLift_adField`), from the covariance of the
  moved minimiser (`DomainSeq.stepBackgroundField_gauge_const`), of the averages
  (`fieldAverage_gauge`) and of the logarithm (`LieSpace.logChart_conj`).  For a simple group the
  derivatives therefore act on the components alike, `D B'_{j+1}(0)(v X) = (A v) X`
  (`fderiv_levelLift_smul`, `fderiv_smul_eq_piScalarPart_smul`).

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.fineLift P n m B`: `(1/i) log U_{n+1}(e^{iB})`, the
  lift of `B` to the fine lattice.

## Main statements

* `logField_gauge`: `(1/i) log` of the fields is covariant under the gauge transformations;
  `logField_gauge_const`, `logField_one_gauge_const`: the constant ones.
* `ZeroCouplingSetting.levelLift_eq_logField`, `ZeroCouplingSetting.levelLift_adField`,
  `ZeroCouplingSetting.fineLift_adField`: the lifts and their covariance.
* `analyticAt_fineLift`: the fine lift is analytic at `0`.
* `exists_hasFDerivAt_levelLift`: **the chain-rule part of `S-lem:level-lift`(iii)**,
  `D B'_{j+1}(0) = (L^{j+1} Q_{j+1} - d Λ) ∘ D B'_0(0)`.
* `ZeroCouplingSetting.fderiv_levelLift_smul`, `ZeroCouplingSetting.fderiv_fineLift_smul`: the
  derivatives act on the components alike.
* `Scales.levelAverage_eq_piExtend`, `Scales.piScalarPart_levelAverage`: `Q_j` on the fields with
  values in a vector space `E` is the extension `Q_j ⊗ id_E` of `Q_j` on the real fields, which is
  its scalar part.

## Implementation notes

* **The bridge to `a₀ H_k` is owed.**  The source's `D B_0(0) = a₀ H_k` is
  `S-lem:level-lift`(ii).  The operator `H_0 = G Q^*(Q G Q^*)⁻¹` of Core `eq:second-operators` is
  upstream's `CoreLean.PairConcrete.H0`, on upstream's sequences; its bridge, at the trivial pair,
  to the torus of the chain is not built, so the statement here keeps `D B'_0(0)`, the derivative
  of `(1/i) log` of the moved minimiser, in place of `a₀ H_k`.  The expected identification is
  `D B'_0(0) = a₀ H_k` up to the gradient of the derivative of `(1/i) log w_B` (if `w_B` is
  differentiable in `B` with `w_0 = 1`, as its axial gauge suggests); it is not proved here.  A
  gradient would not matter to the forms of the levels (`polarisationForm_add_bondGradient`), the
  averages mapping gradients to gradients (`Scales.levelAverage_bondGradient`).  What the forms of
  the levels use of it is stated as a cited theorem,
  `exists_piExtend_linearFineLift_eq_minimiserField` (`Core/LevelLiftPolarisation.lean`):
  `D B'_0(0) B = a₀ A + dω` for the minimiser `A = minimiserField B` of `⟨∂A, ∂A⟩` under
  `Q_k A = B`, hence for every minimiser; on the plane waves it gives
  `exists_piExtend_linearFineLift_planeWaveField`.
* **The components.**  The componentwise action is derived from the covariance under the constant
  gauge transformations and Schur's lemma (it needs a simple group), not from the operators: the
  averages `Q_j` act on the components alike by definition (`Scales.piScalarPart_levelAverage`),
  and that `H_k` does at the trivial pair is part of the owed bridge.

## References

* Supplement `S-lem:level-lift`(i), (iii).
* Core `thm:background-field`, `eq:moved-minimiser`, `lem:average`(iii), `lem:logarithm`,
  `prop:relative-average-order`(i), the remark after `def:polarisation`.
-/

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Covariance

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **`(1/i) log` of the fields is covariant under the gauge transformations**: on the bond
`c = (μ, x)`, `(1/i) log (V^u (V₀^u)⁻¹)(c) = Ad_{u(x)} (1/i) log (V V₀⁻¹)(c)` for every gauge
transformation `u` with values in `G`, since `V^u (V₀^u)⁻¹ = u(x) V V₀⁻¹ u(x)⁻¹` on the bond
(`LieSpace.logChart_conj`). -/
theorem logField_gauge (V₀ V : GField G n) (u : Site n → G.carrier) (c : Fin 4 × Site n) :
    logField hG (V₀.gauge u) (V.gauge u) c = LieSpace.adHom hG (u c.2) (logField hG V₀ V c) := by
  rw [logField_apply, logField_apply, ← LieSpace.logChart_conj]
  simp only [GField.gauge, mul_inv_rev, inv_inv]
  group

/-- **`(1/i) log` of the fields is covariant under the constant gauge transformations**:
`(1/i) log (V^w (V₀^w)⁻¹) = Ad_w (1/i) log (V V₀⁻¹)` for `w ∈ G` (`logField_gauge`). -/
theorem logField_gauge_const (V₀ V : GField G n) (w : G.carrier) :
    logField hG (V₀.gauge fun _ ↦ w) (V.gauge fun _ ↦ w) = adField hG _ w (logField hG V₀ V) :=
  funext fun c ↦ logField_gauge hG V₀ V _ c

/-- **`(1/i) log V^w = Ad_w (1/i) log V`** for a constant gauge transformation `w ∈ G`
(`logField_gauge_const` at `V₀ = 1`, which `w` fixes). -/
theorem logField_one_gauge_const (V : GField G n) (w : G.carrier) :
    logField hG 1 (V.gauge fun _ ↦ w) = adField hG _ w (logField hG 1 V) := by
  rw [← logField_gauge_const]
  congr 1
  funext μ x
  simp [GField.gauge]

end Covariance

/-- **The average `Q_i` is the extension of the average of the real fields**: `Q_i` acts on the
fields with values in a real vector space `E` on the components alike, `Q_i(v X) = (Q_i v) X`
(`Scales.comp_levelAverage`; Supplement, before `S-lem:alias-summability`), so it is
`Q_i ⊗ id_E` (`LinearMap.piExtend`).  For `E = ℂ` the average of the complex fields is the
complexification of that of the real fields. -/
theorem Scales.levelAverage_eq_piExtend (S : Scales) (E : Type*) [AddCommGroup E] [Module ℝ E]
    {i : ℕ} (hi : i ≤ S.mT + S.k) :
    S.levelAverage E i hi = LinearMap.piExtend E (S.levelAverage ℝ i hi) :=
  LinearMap.eq_piExtend_of_forall_smul_const fun v X ↦
    (S.comp_levelAverage (LinearMap.toSpanSingleton ℝ E X) hi v).symm

/-- **The scalar part of the average `Q_i` is the average of the real fields**: `Q_i` acts on the
fields with values in a finite-dimensional real vector space `E ≠ 0` on the components alike
(`Scales.levelAverage_eq_piExtend`), so its scalar part (`LinearMap.piScalarPart`) is `Q_i` on the
real fields. -/
theorem Scales.piScalarPart_levelAverage (S : Scales) {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {i : ℕ} (hi : i ≤ S.mT + S.k) :
    LinearMap.piScalarPart (S.levelAverage E i hi) = S.levelAverage ℝ i hi := by
  rw [S.levelAverage_eq_piExtend E hi, LinearMap.piScalarPart_piExtend]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The lift to the fine lattice**: `B'_0(B) = (1/i) log U_{n+1}(e^{iB})`, bond by bond on the
fine lattice of the torus `𝕋_m` of the chain for the step `n + 1` (Supplement `S-lem:level-lift`,
`B_0 = a₀ ℋ_k`, here from the moved minimiser `chainMinimiserField`, which is
`(e^{ia₀ℋ_k(B)})^{w_B}`). -/
def fineLift (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace :=
  logField G.lieInput_of_compactSpace 1 (P.chainMinimiserField n m B)

theorem fineLift_apply (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (c : Fin 4 × Site (P.chainScales n m).size) :
    P.fineLift n m B c =
      LieSpace.logChart G.lieInput_of_compactSpace (P.chainMinimiserField n m B c.1 c.2) := by
  simp [fineLift, logField_apply]

/-- **`B'_0(0) = 0`** on a torus of the chain which admits the step (`chainMinimiserField_zero`). -/
theorem fineLift_zero {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) :
    P.fineLift n m 0 = 0 := by
  rw [fineLift, P.chainMinimiserField_zero h, logField_self]

/-- **The lift `B'_{j+1}` is `(1/i) log` of the average of the moved minimiser**, as a field
(`logField` at the base `1`). -/
theorem levelLift_eq_logField (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelLift n m j B = logField G.lieInput_of_compactSpace 1
      (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) (P.succ_le_chainScales_k m j)
        (P.chainMinimiserField n m B)) := by
  funext c
  simp [levelLift_apply, logField_apply]

/-- **The fine lift is covariant**: `B'_0(Ad_w ∘ B) = Ad_w ∘ B'_0(B)` for `w ∈ G`, on a torus of
the chain which admits the step (`chainMinimiserField_adField`, `logField_one_gauge_const`). -/
theorem fineLift_adField {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.fineLift n m (adField G.lieInput_of_compactSpace _ w B) =
      adField G.lieInput_of_compactSpace _ w (P.fineLift n m B) := by
  rw [fineLift, P.chainMinimiserField_adField h, logField_one_gauge_const, fineLift]

/-- **The lifts to the levels are covariant**: `B'_{j+1}(Ad_w ∘ B) = Ad_w ∘ B'_{j+1}(B)` for
`w ∈ G`, on a torus of the chain which admits the step (Core, the remark after `def:polarisation`,
`lem:average`(iii): `chainMinimiserField_adField`, `fieldAverage_gauge`,
`logField_one_gauge_const`). -/
theorem levelLift_adField {n m : ℕ} (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (j : Fin (n + 1)) (w : G.carrier)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelLift n m j (adField G.lieInput_of_compactSpace _ w B) =
      adField G.lieInput_of_compactSpace _ w (P.levelLift n m j B) := by
  rw [levelLift_eq_logField, P.chainMinimiserField_adField h, fieldAverage_gauge,
    logField_one_gauge_const, levelLift_eq_logField]

/-- **The derivative of the fine lift acts on the components alike** (Core, the remark after
`def:polarisation`): for a simple group, `D B'_0(0)(v X) = (A v) X` with the scalar part `A` of
`D B'_0(0)` (`fineLift_adField`, `fderiv_smul_eq_piScalarPart_smul`). -/
theorem fderiv_fineLift_smul (hsimple : G.IsSimple) {n m : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1))
    (v : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ)
    (X : LieSpace G.lieInput_of_compactSpace) :
    fderiv ℝ (P.fineLift n m) 0 (fun b ↦ v b • X) =
      fun b' ↦ LinearMap.piScalarPart (fderiv ℝ (P.fineLift n m) 0 :
        _ →ₗ[ℝ] Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace)
          v b' • X :=
  fderiv_smul_eq_piScalarPart_smul (f := P.fineLift n m) hsimple
    (fun w ↦ Eventually.of_forall fun B ↦ P.fineLift_adField h w B) v X

/-- **The derivatives of the lifts to the levels act on the components alike** (Core, the remark
after `def:polarisation`): for a simple group, `D B'_{j+1}(0)(v X) = (A v) X` for every real field
`v` of `T^{(n+1)}` and every `X ∈ 𝔤`, with the scalar part `A` of `D B'_{j+1}(0)`
(`levelLift_adField`, `fderiv_smul_eq_piScalarPart_smul`).  This is how Supplement
`S-lem:level-sums` reads `S-lem:level-lift`(iii): on one component `c` of the amplitude in an
orthonormal basis of `𝔤`, the operators acting on the components alike.  The statement holds for
every setting, without the regime; its content is in the regime, where `B'_{j+1}` is
differentiable at `0` (`exists_hasFDerivAt_levelLift`), since elsewhere `fderiv` is the junk value
`0`. -/
theorem fderiv_levelLift_smul (hsimple : G.IsSimple) {n m : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1))
    (v : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ)
    (X : LieSpace G.lieInput_of_compactSpace) :
    fderiv ℝ (P.levelLift n m j) 0 (fun b ↦ v b • X) =
      fun b' ↦ LinearMap.piScalarPart (fderiv ℝ (P.levelLift n m j) 0 :
        _ →ₗ[ℝ] Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) →
          LieSpace G.lieInput_of_compactSpace) v b' • X :=
  fderiv_smul_eq_piScalarPart_smul (f := P.levelLift n m j) hsimple
    (fun w ↦ Eventually.of_forall fun B ↦ P.levelLift_adField h j w B) v X

end ZeroCouplingSetting

/-- **The fine lift is analytic at `0`** (Supplement `S-lem:level-lift`(i) at the level `0`), in the
regime, on every torus of the chain which admits the step: the moved minimiser is analytic at `0`
with the value `1` there (`ZeroCouplingSetting.analyticAt_levelMinimiser`, Core
`thm:background-field`(iii)), and so is the logarithm
(`LieSpace.analyticAt_logChart_comp_of_eq_one`, Core `lem:logarithm`). -/
theorem analyticAt_fineLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → AnalyticAt ℝ (P.fineLift n m) 0 := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser] with P hU n m h
  have h1 := P.chainMinimiserField_zero h
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  simp only [ZeroCouplingSetting.fineLift_apply]
  exact LieSpace.analyticAt_logChart_comp_of_eq_one _ P.isLogRadius (hU n m h n le_rfl c.1 c.2)
    (by simp [h1])

/-- **`e^{i B'_0(B)} = U_{n+1}(e^{iB})` near `0`** in the regime, on every torus of the chain which
admits the step: near `0` the moved minimiser lies in the ball of the logarithm around `1`
(`ZeroCouplingSetting.analyticAt_levelMinimiser`, `ZeroCouplingSetting.chainMinimiserField_zero`),
where `expField_logField` inverts the logarithm. -/
theorem eventually_expField_fineLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ᶠ B in 𝓝 0, expField G.lieInput_of_compactSpace 1 (P.fineLift n m B) =
          P.chainMinimiserField n m B := by
  filter_upwards [ZeroCouplingSetting.analyticAt_levelMinimiser] with P hU n m h
  have h1 := P.chainMinimiserField_zero h
  have hnear (μ : Fin 4) (x : Site (P.chainScales n m).size) :
      ∀ᶠ B in 𝓝 0, ‖((P.chainMinimiserField n m B μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ P.r := by
    refine ((hU n m h n le_rfl μ x).continuousAt.sub continuousAt_const).norm.eventually
      (Iic_mem_nhds ?_)
    change ‖((P.chainMinimiserField n m 0 μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r
    simpa [h1] using P.isLogRadius.pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with B hB
  rw [ZeroCouplingSetting.fineLift,
    expField_logField _ P.isLogRadius fun μ x ↦ by simpa using hB μ x]

/-- **The derivative of the lift to a level is the average of that of the fine lift, up to a
gradient** (the chain-rule part of Supplement `S-lem:level-lift`(iii)): in the regime, on every
torus of the chain which admits the step `n + 1` and at every level `j + 1 ≤ n + 1`, there is a
linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(j+1)}` with
`D B'_{j+1}(0) = (L^{j+1} Q_{j+1} - d Λ) ∘ D B'_0(0)`.  Near `0`, `U_{n+1}(e^{iB})` is
`e^{i B'_0(B)}` (`eventually_expField_fineLift`), so `B'_{j+1}` is
`B ↦ (1/i) log M^{j+1}(e^{iB})` after `B'_0`, whose derivative at `0` is `L^{j+1} Q_{j+1} - d Λ`
(`Scales.exists_hasFDerivAt_logField_fieldAverage_expField`).  The source's `a_j Q_j H_k - d Λ_j`
would follow, with `a_j = L^j a₀`, from the owed identification of `D B'_0(0)` with `a₀ H_k` up to
a gradient (`S-lem:level-lift`(ii) and the gauge transformation `w_B`; implementation notes of
the file, with upstream's `CoreLean.PairConcrete.H0` as the route to `H_k`), cited in the form
`exists_piExtend_linearFineLift_eq_minimiserField` (`Core/LevelLiftPolarisation.lean`). -/
theorem exists_hasFDerivAt_levelLift [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        ∃ Λ : (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
            (Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace),
          HasFDerivAt (P.levelLift n m j)
            (((((P.chainScales n m).L ^ ((j : ℕ) + 1) : ℕ) : ℝ) •
                (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) ((j : ℕ) + 1)
                  (by have := P.succ_le_chainScales_k m j; omega) -
              bondGradient (LieSpace G.lieInput_of_compactSpace) ∘ₗ Λ).toContinuousLinearMap.comp
              (fderiv ℝ (P.fineLift n m) 0)) 0 := by
  filter_upwards [eventually_expField_fineLift, analyticAt_fineLift] with P hE hB n m h j
  obtain ⟨Λ, hΛ⟩ := Scales.exists_hasFDerivAt_logField_fieldAverage_expField
    G.lieInput_of_compactSpace (P.chainScales n m) P.isLogRadius (P.succ_le_chainScales_k m j)
  rw [show (0 : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) =
    P.fineLift n m 0 from (P.fineLift_zero h).symm] at hΛ
  refine ⟨Λ, HasFDerivAt.congr_of_eventuallyEq
    (HasFDerivAt.comp 0 hΛ (hB n m h).differentiableAt.hasFDerivAt) ?_⟩
  filter_upwards [hE n m h] with B hB
  rw [Function.comp_apply, ZeroCouplingSetting.levelLift_eq_logField, hB]

end CoreLean.WilsonLoop
