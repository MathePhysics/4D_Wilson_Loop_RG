module

public import CoreLean.WilsonLoop.Core.AverageTranslation
public import CoreLean.WilsonLoop.Core.CosetOperatorTranslation
public import CoreLean.WilsonLoop.Core.LevelFunctionalIsometry
public import CoreLean.WilsonLoop.Core.LevelOperatorsGauge
public import CoreLean.WilsonLoop.Core.MultiscaleBridge
public import CoreLean.WilsonLoop.Core.SequenceAveragesCovariance

/-!
# The operators of the levels at transformed configurations are conjugate

Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background", and `S-prop:bare-polarisation`, Step 4: "every operator of `F_0` is gauge
covariant".  The data `(h, D̄_j, Q̃_j)` of the levels at a configuration `U` (Supplement
`S-def:level-functionals`; `gaugeInvariantHessian`, `levelGaugeAction`, `levelStep`) are carried
to the data at a transformed configuration by isometries of the forms of each level:

* at the translate `θ_t U` by a translation which acts on every level `T^{(i)}`, `i ≤ J`
  (`L t_{i+1} = t_i`), by the translations `θ_{t_i}` of the forms of the levels;
* at the gauge transform `U^u`, by the conjugations `Ad_{u ∘ L^i}` of the forms of the levels, where
  the transports which the steps read are means (`StepTransportsGood`).

When these isometries commute with the translations `T_p = ker ψ₀` of the cosets, the functionals
`F_{j,𝒪}` of the levels on the cosets and the terms `𝒥^{(j)}_𝒪` of the current are unchanged
(`IsLevelConjugate`).  This is the covariance which makes the coset sums of the levels invariant
under the translations and the constant gauge transformations, as `bareLevelFunctional_translate`
and `bareLevelFunctional_gauge` are at the level `0`.

## Main definitions

* `IsLevelConjugate ρZ ρY ψ₀ J (h, D̄, Q̃) (h', D̄', Q̃')`: the data of the levels `i ≤ J` are
  conjugate by linear isometries which commute with `T_p`.
* `MultiscaleAverages.StepTransportsGood h m k inN log U J`: the transports of the averaged
  configurations `M^i(U)`, `i < J`, which the steps read are means.

## Main statements

* `IsLevelConjugate.blochLevelFunctional_eq`, `IsLevelConjugate.sumBlochLevelFunctional_eq`,
  `IsLevelConjugate.blochCurrentTerm_eq`: **the functionals of the levels and the terms of the
  current on the cosets are invariant under a conjugation of the data**.
* `isTranslationCovariant_levelGaugeAction`, `isTranslationCovariant_levelStep`,
  `isTranslationCovariant_seqComp_levelStep`: `D̄_i`, `Q̃_i` and `Q_i` are covariant under the
  translations of the levels, at every configuration.
* `isLevelConjugate_translate`: the data at `θ_t U` are conjugate to those at `U`.
* `levelGaugeAction_gauge`, `levelStep_gauge`: `D̄_i(U^u) Ad_{u ∘ L^i} = Ad_{u ∘ L^i} D̄_i(U)` and
  `Q̃_i(U^u) Ad_{u ∘ L^i} = Ad_{u ∘ L^{i+1}} Q̃_i(U)`.
* `isLevelConjugate_gauge`: the data at `U^u` are conjugate to those at `U` where the steps read
  means and `Ad_{u ∘ L^i}` commutes with `T_p`.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-def:level-functionals`, `S-eq:current-term`,
  `S-prop:bare-polarisation` (Step 4), `S-prop:one-loop-window` (Step 2).
* Core `lem:average`(iii), (iv), `prop:relative-average`(ii), `lem:covariance`(ii).
-/

@[expose] public section

open LinearMap Representation
open CoreLean.MultiscaleAverages CoreLean.StraightExtension CoreLean.RelativeAverage

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### Conjugate data of the levels -/

/-- **The inverse of an intertwining linear equivalence is intertwining.** -/
theorem _root_.Representation.IsIntertwiningMap.linearEquiv_symm {k G V W : Type*}
    [CommSemiring k] [Monoid G] [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W} {e : V ≃ₗ[k] W}
    (he : ρ.IsIntertwiningMap σ (e : V →ₗ[k] W)) : σ.IsIntertwiningMap ρ (e.symm : W →ₗ[k] V) :=
  ⟨fun g w ↦ e.injective <| by
    have := he.isIntertwining g (e.symm w)
    simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this ⊢
    exact this.symm⟩

section Conjugate

variable {H : Type*} [AddCommGroup H] {Zs Ys : ℕ → Type*}
  [∀ j, NormedAddCommGroup (Zs j)] [∀ j, InnerProductSpace ℝ (Zs j)]
  [∀ j, NormedAddCommGroup (Ys j)] [∀ j, InnerProductSpace ℝ (Ys j)]
  (ρZ : ∀ j, Representation ℝ (Multiplicative H) (Zs j))
  (ρY : ∀ j, Representation ℝ (Multiplicative H) (Ys j)) (ψ₀ : AddChar H ℂ) (J : ℕ)
  (h h' : Zs 0 →ₗ[ℝ] Zs 0) (Dbar Dbar' : ∀ j, Ys j →ₗ[ℝ] Zs j)
  (Qs Qs' : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1))

/-- **The data of the levels `i ≤ J` are conjugate by isometries which commute with `T_p`**
(Supplement `S-sec:symbols`, "Cosets"; `S-def:level-functionals`): there are linear isometry
equivalences `e_{Z,i}` of the fields `Z_i` and `e_{Y,i}` of the gauge fields `Ȳ_i` of the levels,
commuting with the translations `T_p = ker ψ₀` for `i ≤ J`, such that `h' e_{Z,0} = e_{Z,0} h`,
`Q̃'_i e_{Z,i} = e_{Z,i+1} Q̃_i` for `i < J` and `D̄'_i e_{Y,i} = e_{Z,i} D̄_i` for `i ≤ J`.  The
data need not commute with `T_p`.  At the transformed configurations of a translation or a gauge
transformation the data of the levels are conjugate (`isLevelConjugate_translate`,
`isLevelConjugate_gauge`), so that the functionals of the levels on the cosets are unchanged
(`IsLevelConjugate.blochLevelFunctional_eq`). -/
def IsLevelConjugate : Prop :=
  ∃ (eZ : ∀ i, Zs i ≃ₗᵢ[ℝ] Zs i) (eY : ∀ i, Ys i ≃ₗᵢ[ℝ] Ys i),
    (∀ i ≤ J, (ρZ i).IsKerIntertwining (ρZ i) ψ₀ ((eZ i).toLinearEquiv : Zs i →ₗ[ℝ] Zs i)) ∧
    (∀ i ≤ J, (ρY i).IsKerIntertwining (ρY i) ψ₀ ((eY i).toLinearEquiv : Ys i →ₗ[ℝ] Ys i)) ∧
    (∀ x, h' (eZ 0 x) = eZ 0 (h x)) ∧ (∀ i < J, ∀ x, Qs' i (eZ i x) = eZ (i + 1) (Qs i x)) ∧
    ∀ i ≤ J, ∀ y, Dbar' i (eY i y) = eZ i (Dbar i y)

variable {ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs'}

namespace IsLevelConjugate

/-- The data of the levels are conjugate to themselves, by the identities. -/
theorem refl : IsLevelConjugate ρZ ρY ψ₀ J h h Dbar Dbar Qs Qs :=
  ⟨fun _ ↦ LinearIsometryEquiv.refl ℝ _, fun _ ↦ LinearIsometryEquiv.refl ℝ _,
    fun _ _ ↦ isIntertwiningMap_id _, fun _ _ ↦ isIntertwiningMap_id _, fun _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The conjugacy of the levels up to `J` gives it up to every `J' ≤ J`. -/
theorem mono (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs') {J' : ℕ} (hJ : J' ≤ J) :
    IsLevelConjugate ρZ ρY ψ₀ J' h h' Dbar Dbar' Qs Qs' :=
  let ⟨eZ, eY, heZ, heY, hh, hQ, hD⟩ := hc
  ⟨eZ, eY, fun i hi ↦ heZ i (hi.trans hJ), fun i hi ↦ heY i (hi.trans hJ), hh,
    fun i hi ↦ hQ i (hi.trans_le hJ), fun i hi ↦ hD i (hi.trans hJ)⟩

/-- **The conjugacy of the levels is symmetric**: the inverse isometries conjugate the data back. -/
theorem symm (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs') :
    IsLevelConjugate ρZ ρY ψ₀ J h' h Dbar' Dbar Qs' Qs :=
  let ⟨eZ, eY, heZ, heY, hh, hQ, hD⟩ := hc
  ⟨fun i ↦ (eZ i).symm, fun i ↦ (eY i).symm,
    fun i hi ↦ (heZ i hi).linearEquiv_symm, fun i hi ↦ (heY i hi).linearEquiv_symm,
    fun x ↦ (eZ 0).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply, ← hh, LinearIsometryEquiv.apply_symm_apply],
    fun i hi x ↦ (eZ (i + 1)).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply, ← hQ i hi, LinearIsometryEquiv.apply_symm_apply],
    fun i hi y ↦ (eZ i).injective <| by
      rw [LinearIsometryEquiv.apply_symm_apply, ← hD i hi, LinearIsometryEquiv.apply_symm_apply]⟩

/-- **Conjugacies of the levels compose.** -/
theorem trans {h'' : Zs 0 →ₗ[ℝ] Zs 0} {Dbar'' : ∀ j, Ys j →ₗ[ℝ] Zs j}
    {Qs'' : ∀ j, Zs j →ₗ[ℝ] Zs (j + 1)} (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs')
    (hc' : IsLevelConjugate ρZ ρY ψ₀ J h' h'' Dbar' Dbar'' Qs' Qs'') :
    IsLevelConjugate ρZ ρY ψ₀ J h h'' Dbar Dbar'' Qs Qs'' :=
  let ⟨eZ, eY, heZ, heY, hh, hQ, hD⟩ := hc
  let ⟨eZ', eY', heZ', heY', hh', hQ', hD'⟩ := hc'
  ⟨fun i ↦ (eZ i).trans (eZ' i), fun i ↦ (eY i).trans (eY' i),
    fun i hi ↦ (heZ' i hi).comp (heZ i hi), fun i hi ↦ (heY' i hi).comp (heY i hi),
    fun x ↦ by simp only [LinearIsometryEquiv.trans_apply, hh', hh],
    fun i hi x ↦ by simp only [LinearIsometryEquiv.trans_apply, hQ' i hi, hQ i hi],
    fun i hi y ↦ by simp only [LinearIsometryEquiv.trans_apply, hD' i hi, hD i hi]⟩

variable [Fintype H] [∀ j, FiniteDimensional ℝ (Zs j)] [∀ j, FiniteDimensional ℝ (Ys j)]

/-- **The functional of a level on a block is invariant under a conjugation of the data**
(Supplement `S-def:level-functionals` on the blocks of `S-sec:symbols`, "Cosets"): the composites
`Q_j = Q̃_{j-1} ⋯ Q̃_0` are conjugate (`seqComp_comp_of_comp_eq`), and the functional of a level
on a block is invariant under isometries commuting with `T_p`
(`blochLevelFunctional_of_isometry`). -/
theorem blochLevelFunctional_eq (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs')
    (hZ : ∀ i, (ρZ i).IsUnitary) {j : ℕ} (hj : j ≤ J)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochLevelFunctional ρZ ρY ψ₀ h' Dbar' Qs' j O = blochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j O :=
  let ⟨eZ, _, heZ, heY, hh, hQ, hD⟩ := hc
  blochLevelFunctional_of_isometry (hZ 0) (hZ j) (heZ 0 (Nat.zero_le _)) (heZ j hj) (heY j hj)
    hh (fun x ↦ LinearMap.congr_fun (seqComp_comp_of_comp_eq (f := Qs')
      (g := fun i ↦ ((eZ i).toLinearEquiv : Zs i →ₗ[ℝ] Zs i)) (p := Qs)
      fun i hi ↦ LinearMap.ext (hQ i (hi.trans_le hj))) x) (hD j hj) O

/-- **The functional of a level on the cosets `𝒪 ≠ ℤp` is invariant under a conjugation of the
data** (`blochLevelFunctional_eq`, summed over the blocks). -/
theorem sumBlochLevelFunctional_eq (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs')
    (hZ : ∀ i, (ρZ i).IsUnitary) {j : ℕ} (hj : j ≤ J) :
    sumBlochLevelFunctional ρZ ρY ψ₀ h' Dbar' Qs' j =
      sumBlochLevelFunctional ρZ ρY ψ₀ h Dbar Qs j :=
  Finset.sum_congr rfl fun O _ ↦ hc.blochLevelFunctional_eq hZ hj O

/-- **The term of the current on a block is invariant under a conjugation of the data of the
levels `j` and `j + 1`** (Supplement `S-eq:current-term`), when the logarithms of the
normalisations agree on the block: `𝒥^{(j)}_O = log Z^{(j)}_O - (F_{j+1,O} - F_{j,O})`
(`blochLevelFunctional_eq`). -/
theorem blochCurrentTerm_eq (hc : IsLevelConjugate ρZ ρY ψ₀ J h h' Dbar Dbar' Qs Qs')
    (hZ : ∀ i, (ρZ i).IsUnitary) {j : ℕ} (hj : j + 1 ≤ J)
    {logZ logZ' : ℕ → Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀) → ℝ}
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hlog : logZ' j O = logZ j O) :
    blochCurrentTerm ρZ ρY ψ₀ h' Dbar' Qs' logZ' j O =
      blochCurrentTerm ρZ ρY ψ₀ h Dbar Qs logZ j O := by
  rw [blochCurrentTerm, blochCurrentTerm, hlog, hc.blochLevelFunctional_eq hZ hj,
    hc.blochLevelFunctional_eq hZ (Nat.le_of_succ_le hj)]

end IsLevelConjugate

end Conjugate

/-! ### The levels at a translated configuration -/

section Translation

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {H K : Type*} [AddCommGroup H]
  [AddCommGroup K]

/-- **The translations through `θ` commute with those through `ψ`** on the `𝔤`-valued `0`-forms
of a torus, the torus being commutative (`isIntertwiningMap_siteTranslationRep_id`). -/
theorem isIntertwiningMap_siteTranslationRep_translationRep {n : ℕ} (ψ : H →+ Site n)
    (θ : K →+ Site n) (g : Multiplicative K) :
    (siteTranslationRep ψ hG).IsIntertwiningMap (siteTranslationRep ψ hG)
      (siteTranslationRep θ hG g) :=
  isIntertwiningMap_siteTranslationRep_id hG ψ (.ofAdd (θ g.toAdd))

/-- **The translations through `θ` commute with those through `ψ`** on the `𝔤`-valued `1`-forms
of a torus (`isIntertwiningMap_bondTranslationRep_id`). -/
theorem isIntertwiningMap_bondTranslationRep_translationRep {n : ℕ} (ψ : H →+ Site n)
    (θ : K →+ Site n) (g : Multiplicative K) :
    (bondTranslationRep ψ hG).IsIntertwiningMap (bondTranslationRep ψ hG)
      (bondTranslationRep θ hG g) :=
  isIntertwiningMap_bondTranslationRep_id hG ψ (.ofAdd (θ g.toAdd))

variable [NeZero N] {h m k : ℕ} {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
  (ψ : ∀ i, H →+ Site (nn h m k i)) (ψ₀ : AddChar H ℂ)

omit [NeZero N] in
/-- **The coarse gauge action `D̄_j` is covariant under the translations of the levels**
(Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function
of the background"; Core `lem:average`(iv)): for translations `θ_i` of the levels `T^{(i)}`,
`i ≤ j ≤ k`, which the steps carry to each other (`L θ_{i+1} = θ_i`),
`D̄_j(θ_{-θ_0 g} U) = θ_j(g) D̄_j(U) θ_j(g)⁻¹` for every configuration `U`: the averaged
configuration is translated (`MultiscaleAverages.Mpow_translate`) and `D_V` is covariant
(`isTranslationCovariant_covariantDerivative`). -/
theorem isTranslationCovariant_levelGaugeAction {j : ℕ} (hj : j ≤ k)
    (θ : ∀ i, K →+ Site (nn h m k i)) (hθ : ∀ i < j, ∀ a, up h m k i (θ (i + 1) a) = θ i a) :
    IsTranslationCovariant (θ 0) (siteTranslationRep (θ j) hG) (bondTranslationRep (θ j) hG)
      fun U ↦ levelGaugeAction hG h m k inN log U j :=
  ⟨fun g U ↦ by
    have hM := Mpow_translate h m k inN log hj (fun i ↦ θ i (-g.toAdd))
      (fun i hi ↦ hθ i hi _) U j le_rfl
    simp only [map_neg] at hM
    change covariantDerivative hG _ (Mpow h m k inN log (translate U (-θ 0 g.toAdd)) j) = _
    rw [hM]
    exact (isTranslationCovariant_covariantDerivative hG (θ j) _).apply_translate g _⟩

omit [NeZero N] in
/-- **The step `Q̃_j` is covariant under the translations of the levels** (Supplement
`S-sec:symbols`, "Cosets"; Core `lem:average`(iv), `prop:relative-average`): for translations
`θ_i` of the levels `T^{(i)}`, `i ≤ j + 1 ≤ k`, which the steps carry to each other,
`Q̃_j(θ_{-θ_0 g} U) = θ_{j+1}(g) Q̃_j(U) θ_j(g)⁻¹` for every configuration `U`: the averaged
configuration is translated (`MultiscaleAverages.Mpow_translate`) and so is the linear part of the
relative average (`MultiscaleAverages.Qstep_translate`). -/
theorem isTranslationCovariant_levelStep {j : ℕ} (hj : j < k) (θ : ∀ i, K →+ Site (nn h m k i))
    (hθ : ∀ i ≤ j, ∀ a, up h m k i (θ (i + 1) a) = θ i a) :
    IsTranslationCovariant (θ 0) (bondTranslationRep (θ j) hG) (bondTranslationRep (θ (j + 1)) hG)
      fun U ↦ levelStep hG h m k inN log U j := by
  refine ⟨fun g U ↦ eq_linHom_apply_iff.2 ?_⟩
  have hM := Mpow_translate h m k inN log hj.le (fun i ↦ θ i (-g.toAdd))
    (fun i hi ↦ hθ i hi.le _) U j le_rfl
  simp only [map_neg] at hM
  rw [levelStep, levelStep, levelStepAt, levelStepAt, hM]
  refine compressForm1L2_comp_bondTranslationRep (θ j) (θ (j + 1)) g fun B ↦ ?_
  have e := Qstep_translate h m k hj (θ (j + 1) (-g.toAdd)) (Mpow h m k inN log U j) B
  rw [hθ j le_rfl] at e
  simp only [map_neg] at e
  simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply]
  rw [show (fun μ x ↦ B μ (θ j g.toAdd + x)) = translateForm (-θ j g.toAdd) B by
    funext μ x; rw [translateForm_apply, sub_neg_eq_add, add_comm x], e]
  funext μ x
  rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, translateForm_apply,
    sub_neg_eq_add, add_comm x]

omit [NeZero N] in
/-- **The composite `Q_j = Q̃_{j-1} ⋯ Q̃_0` of the steps is covariant under the translations of the
levels** (`isTranslationCovariant_levelStep`, `IsTranslationCovariant.comp`), for `j ≤ k`. -/
theorem isTranslationCovariant_seqComp_levelStep {j : ℕ} (hj : j ≤ k)
    (θ : ∀ i, K →+ Site (nn h m k i)) (hθ : ∀ i < j, ∀ a, up h m k i (θ (i + 1) a) = θ i a) :
    IsTranslationCovariant (θ 0) (bondTranslationRep (θ 0) hG) (bondTranslationRep (θ j) hG)
      fun U ↦ seqComp (levelStep hG h m k inN log U) j := by
  induction j with
  | zero => exact IsTranslationCovariant.one _ _
  | succ j ih =>
    exact (isTranslationCovariant_levelStep hG (by omega) θ fun i hi ↦ hθ i (by omega)).comp
      (ih (by omega) fun i hi ↦ hθ i (by omega))

/-- **The data of the levels at a translated configuration are conjugate to those at `U`**
(Supplement `S-sec:symbols`, "Cosets": "every operator above is a translation-covariant function of
the background"; Core `lem:average`(iv)): for translations `θ_i` of the levels `T^{(i)}`,
`i ≤ J ≤ k`, which the steps carry to each other (`L θ_{i+1} = θ_i`), the data `h`, `D̄_i`, `Q̃_i`
of the levels at the translate `θ_{θ_0 a} U` are conjugate to those at `U` by the translations
`θ_{-θ_i a}` of the forms of the levels, which commute with the translations `T_p` of the cosets of
any family `ψ` of translations of the levels. The averaged configurations are translated,
`M^i(θ_{θ_0 a} U) = θ_{θ_i a} M^i(U)` (`MultiscaleAverages.Mpow_translate`), and `h`, `D̄_i`,
`Q̃_i` are covariant (`isTranslationCovariant_gaugeInvariantHessian`,
`isTranslationCovariant_levelGaugeAction`, `isTranslationCovariant_levelStep`). This holds at
every configuration, for every domain and logarithm of the averages. -/
theorem isLevelConjugate_translate {J : ℕ} (hJ : J ≤ k) (θ : ∀ i, K →+ Site (nn h m k i))
    (hθ : ∀ i < J, ∀ a, up h m k i (θ (i + 1) a) = θ i a) (U : Config N (nn h m k 0)) (a : K) :
    IsLevelConjugate (fun i ↦ bondTranslationRep (ψ i) hG) (fun i ↦ siteTranslationRep (ψ i) hG)
      ψ₀ J (gaugeInvariantHessian hG U) (gaugeInvariantHessian hG (translate U (θ 0 a)))
      (levelGaugeAction hG h m k inN log U)
      (levelGaugeAction hG h m k inN log (translate U (θ 0 a)))
      (levelStep hG h m k inN log U) (levelStep hG h m k inN log (translate U (θ 0 a))) := by
  set g : Multiplicative K := .ofAdd (-a)
  have hg (i : ℕ) : -θ i g.toAdd = θ i a := by rw [toAdd_ofAdd, map_neg, neg_neg]
  refine ⟨fun i ↦ (isUnitary_bondTranslationRep (φ := θ i) (hG := hG)).linearIsometryEquiv g,
    fun i ↦ (isUnitary_siteTranslationRep (φ := θ i) (hG := hG)).linearIsometryEquiv g,
    fun i _ ↦
      (isIntertwiningMap_bondTranslationRep_translationRep hG (ψ i) (θ i) g).comp_monoidHom _,
    fun i _ ↦
      (isIntertwiningMap_siteTranslationRep_translationRep hG (ψ i) (θ i) g).comp_monoidHom _,
    fun x ↦ ?_, fun i hi x ↦ ?_, fun i hi y ↦ ?_⟩
  · have e := eq_linHom_apply_iff.1
      ((isTranslationCovariant_gaugeInvariantHessian hG (θ 0)).apply_translate g U)
    rw [hg] at e
    exact LinearMap.congr_fun e x
  · have e := eq_linHom_apply_iff.1 ((isTranslationCovariant_levelStep hG (inN := inN)
      (log := log) (hi.trans_le hJ) θ
      fun i' hi' ↦ hθ i' (by omega)).apply_translate g U)
    rw [hg] at e
    exact LinearMap.congr_fun e x
  · have e := eq_linHom_apply_iff.1 ((isTranslationCovariant_levelGaugeAction hG (inN := inN)
      (log := log) (hi.trans hJ) θ
      fun i' hi' ↦ hθ i' (by omega)).apply_translate g U)
    rw [hg] at e
    exact LinearMap.congr_fun e y

end Translation

end CoreLean.WilsonLoop

/-! ### The levels at a gauge transformed configuration -/

namespace CoreLean.MultiscaleAverages

open RelativeAverage WilsonLoop

variable {N : ℕ} {h m k : ℕ}

/-- **The transports which the steps of the levels below `J` read are means** (Core
`lem:group-mean`, `prop:relative-average`(ii)): at every level `i < J` every site of `T^{(i)}` is
good for the averaged configuration `M^i(U)` (`RelativeAverage.GoodAt`: the quotients of the
transports lie in the domain of `Log` and their exponents in the ball of `lem:group-mean`), and the
loops of every bond lie in the domain of `Log` (`RelativeAverage.LoopsGood`). These are the
conditions of the gauge covariance of the linear part of the relative average
(`RelativeAverage.Qlin_gauge`), at every bond of the levels; they hold at `U = 1`
(`stepTransportsGood_one`). -/
def StepTransportsGood (inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop)
    (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (U : Config N (nn h m k 0))
    (J : ℕ) : Prop :=
  ∀ i < J, ∀ y : Site (nn h m k i),
    GoodAt (Mpow h m k inN log U i) y h ∧ ∀ κ, LoopsGood (Mpow h m k inN log U i) y κ h

variable {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {U : Config N (nn h m k 0)}
  {J : ℕ}

theorem StepTransportsGood.mono (hU : StepTransportsGood inN log U J) {J' : ℕ} (hJ : J' ≤ J) :
    StepTransportsGood inN log U J' :=
  fun i hi ↦ hU i (hi.trans_le hJ)

/-- **At `U = 1` the steps read means** (`MultiscaleAverages.Mpow_inBall_one`,
`RelativeAverage.goodAt_oneC`, `RelativeAverage.loopsGood_oneC`). -/
theorem stepTransportsGood_one (r : ℝ) (hJ : J ≤ k) :
    StepTransportsGood (Average.InBall r) Average.logU (1 : Config N (nn h m k 0)) J :=
  fun i hi y ↦ by
    rw [Mpow_inBall_one (hi.le.trans hJ), ← oneC_eq_one]
    exact ⟨goodAt_oneC y h, fun κ ↦ loopsGood_oneC y κ h⟩

end CoreLean.MultiscaleAverages

namespace CoreLean.WilsonLoop

section Gauge

open scoped Matrix.Norms.L2Operator
open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {h m k : ℕ} (r : ℝ)
  (U : Config N (nn h m k 0)) (u : Site (nn h m k 0) → G.carrier)

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **`D̄_i` is gauge covariant** (Core `lem:average`(iii), `lem:covariance`(ii)): for a gauge
transformation `u` with values in `G`, `D̄_i(U^u) Ad_{u ∘ L^i} = Ad_{u ∘ L^i} D̄_i(U)`, `u ∘ L^i`
the restriction of `u` to the sites of `T^{(i)}` (`SFCov.ups`): the averaged configurations are
covariant, `M^i(U^u) = M^i(U)^{u ∘ L^i}` (`MultiscaleAverages.Mpow_inBall_gauge`), and so is the
covariant derivative (`covariantDerivative_gauge`). -/
theorem levelGaugeAction_gauge {i : ℕ} (hi : i ≤ k) (f : LieSpace.L2 hG (Site (nn h m k i))) :
    levelGaugeAction hG h m k (Average.InBall r) Average.logU (U.gauge fun x ↦ (u x : GLN)) i
        (adL2 hG (fun y ↦ u (SFCov.ups h m k i y)) f) =
      adL2 hG (fun b ↦ u (SFCov.ups h m k i b.2))
        (levelGaugeAction hG h m k (Average.InBall r) Average.logU U i f) := by
  rw [levelGaugeAction, levelGaugeAction,
    Mpow_inBall_gauge U (u := fun x ↦ (u x : GLN)) (fun x ↦ (u x).2) i hi]
  exact covariantDerivative_gauge hG _ _ (fun y ↦ u (SFCov.ups h m k i y)) f

omit [NeZero N] in
/-- **`Q̃_i` is gauge covariant where the step reads means** (Core `prop:relative-average`(ii),
`lem:average`(iii)): for a gauge transformation `u` with values in `G`,
`Q̃_i(U^u) Ad_{u ∘ L^i} = Ad_{u ∘ L^{i+1}} Q̃_i(U)`, when the transports of `M^i(U)` which the step
reads are means (`RelativeAverage.GoodAt`, `RelativeAverage.LoopsGood`): the averaged configurations
are covariant (`MultiscaleAverages.Mpow_inBall_gauge`), and so is the linear part of the relative
average at each bond (`RelativeAverage.Qlin_gauge`, `Ad_u` being an isometry of the matrices for
`u ∈ G`, `GaugeGroup.opNorm_Ad`). -/
theorem levelStep_gauge {i : ℕ} (hi : i < k)
    (hg : ∀ y, GoodAt (Mpow h m k (Average.InBall r) Average.logU U i) y h)
    (hl : ∀ y κ, LoopsGood (Mpow h m k (Average.InBall r) Average.logU U i) y κ h)
    (f : LieSpace.L2 hG (Fin 4 × Site (nn h m k i))) :
    levelStep hG h m k (Average.InBall r) Average.logU (U.gauge fun x ↦ (u x : GLN)) i
        (adL2 hG (fun b ↦ u (SFCov.ups h m k i b.2)) f) =
      adL2 hG (fun b ↦ u (SFCov.ups h m k (i + 1) b.2))
        (levelStep hG h m k (Average.InBall r) Average.logU U i f) := by
  have hAd (x) (X : Matrix (Fin N) (Fin N) ℂ) : ‖Ad (u x : GLN) X‖ ≤ 2 * ‖X‖ := by
    rw [opNorm_Ad (u x).2]
    linarith [norm_nonneg X]
  rw [levelStep, levelStep, levelStepAt, levelStepAt,
    Mpow_inBall_gauge U (u := fun x ↦ (u x : GLN)) (fun x ↦ (u x).2) i hi.le]
  set V := Mpow h m k (Average.InBall r) Average.logU U i
  set v : Site (nn h m k i) → GLN := (fun x ↦ (u x : GLN)) ∘ SFCov.ups h m k i
  have hT (A : Form1 N (nn h m k i)) :
      ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qstep h m k i (V.gauge v)).restrictScalars ℝ)
          (AdF1 (fun x ↦ (u (SFCov.ups h m k i x) : GLN)) A) =
        AdF1 (fun x ↦ (u (SFCov.ups h m k (i + 1) x) : GLN))
          ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • Qstep h m k i V).restrictScalars ℝ A) := by
    funext κ y
    simp only [LinearMap.coe_restrictScalars, LinearMap.smul_apply, Pi.smul_apply, Qstep_apply,
      AdF1]
    change _ • Qlin (V.gauge v) _ κ h (AdF v A) = _
    rw [Qlin_gauge v (hg _) (hg _) (hl _ _) (hAd _) (hAd _), Ad_smul]
    rfl
  exact compressForm1L2_adL2 (u := fun y ↦ u (SFCov.ups h m k i y))
    (u' := fun y ↦ u (SFCov.ups h m k (i + 1) y)) hT f

variable {H : Type*} [AddCommGroup H] (ψ : ∀ i, H →+ Site (nn h m k i)) (ψ₀ : AddChar H ℂ)

/-- **The data of the levels at a gauge transformed configuration are conjugate to those at `U`**
(Supplement `S-prop:bare-polarisation`, Step 4: "every operator of `F_0` is gauge covariant", at
every level; Core `lem:average`(iii), `prop:relative-average`(ii)): for a gauge transformation `u`
with values in `G` whose conjugations `Ad_{u ∘ L^i}` on the levels `i ≤ J` commute with the
translations `T_p = ker ψ₀` (`hu`; for instance a constant `u`), the data `h`, `D̄_i`, `Q̃_i` of the
levels at `U^u` are conjugate to those at `U` by `Ad_{u ∘ L^i}`, where the steps below `J` read
means (`MultiscaleAverages.StepTransportsGood`; `gaugeInvariantHessian_gauge`,
`levelGaugeAction_gauge`, `levelStep_gauge`). -/
theorem isLevelConjugate_gauge {J : ℕ} (hJ : J ≤ k)
    (hU : StepTransportsGood (Average.InBall r) Average.logU U J)
    (hu : ∀ i ≤ J, ∀ t ∈ ψ₀.ker, ∀ x,
      adHom hG (u (SFCov.ups h m k i (x + ψ i t))) = adHom hG (u (SFCov.ups h m k i x))) :
    IsLevelConjugate (fun i ↦ bondTranslationRep (ψ i) hG) (fun i ↦ siteTranslationRep (ψ i) hG)
      ψ₀ J (gaugeInvariantHessian hG U)
      (gaugeInvariantHessian hG (U.gauge fun x ↦ (u x : GLN)))
      (levelGaugeAction hG h m k (Average.InBall r) Average.logU U)
      (levelGaugeAction hG h m k (Average.InBall r) Average.logU (U.gauge fun x ↦ (u x : GLN)))
      (levelStep hG h m k (Average.InBall r) Average.logU U)
      (levelStep hG h m k (Average.InBall r) Average.logU (U.gauge fun x ↦ (u x : GLN))) := by
  refine ⟨fun i ↦ adL2 hG fun b ↦ u (SFCov.ups h m k i b.2),
    fun i ↦ adL2 hG fun y ↦ u (SFCov.ups h m k i y),
    fun i hi ↦ ?_, fun i hi ↦ ?_, fun x ↦ ?_, fun i hi x ↦ ?_, fun i hi y ↦ ?_⟩
  · exact isKerIntertwining_adL2_bond (φ := ψ i) (u := fun y ↦ u (SFCov.ups h m k i y)) (hu i hi)
  · exact isKerIntertwining_adL2_site (φ := ψ i) (u := fun y ↦ u (SFCov.ups h m k i y)) (hu i hi)
  · exact gaugeInvariantHessian_gauge hG U u x
  · exact levelStep_gauge hG r U u (hi.trans_le hJ) (fun y ↦ (hU i hi y).1)
      (fun y ↦ (hU i hi y).2) x
  · exact levelGaugeAction_gauge hG r U u (hi.trans hJ) y

end Gauge

end CoreLean.WilsonLoop
