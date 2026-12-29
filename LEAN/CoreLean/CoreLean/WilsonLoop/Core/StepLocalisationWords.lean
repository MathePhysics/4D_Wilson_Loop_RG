module

public import CoreLean.WilsonLoop.Core.StepWordExpansion

@[expose] public section

/-!
# The expansion of the words at the step `n`

[WL] `lem:word-expansion` for the empty family at the step `k ≥ 1`, on the term without
large-field regions ([WL] `sec:localisation-expansion`, "The expansion of a word",
`eq:word-expansion` with `𝔅 = ∅`): the product of the leading words of closed loops at the minimal
configuration at the block field is `Σ_𝔜 w(∅, 𝔜)`, with the transports
`π_c(e^{iη𝐇(s, B')}U_{n+1}(b))` formed with a field `𝐇` of the localisation expansion of the step
(`IsLocalisationField`, `Core/StepLocalisationField.lean`).  The words of closed loops are gauge
invariant, and (a′) identifies the minimal configuration at the block field with
`e^{iη𝐇(1, B')}U_{n+1}` up to a gauge transformation, so that the general expansion of
`Core/WordExpansionStep.lean` applies.  This file states it at the minimal configuration at the
block field, at the configuration of integration `U_n(A)` of a fluctuation `A`, and in the settings
of the localisation expansion and of `thm:step-identity`.

## Main statements

* `HistoryTests.BoundaryChangeStep.IsLocalisationField.prod_ntrL_hol_eq_sum`: [WL]
  `lem:word-expansion` for the empty family at the step: the product of the leading words of
  closed loops at the minimal configuration at the block field is `Σ_𝔜 w(∅, 𝔜)`.
* `HistoryTests.BoundaryChangeStep.IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum`: the
  same at the configuration of integration `U_n(A)` of a fluctuation `A`, the minimal
  configuration at the block field of `B'(A)` (`oldBackground_eq_blockBackground`).
  `prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` takes the bound `g_n‖A‖_∞ ≤ a` in place
  of `‖B'(A)‖_∞ < ε`, and
  `LocalisationNumbers.IsCoordinateThreshold.prod_ntrL_hol_oldBackground_eq_sum` states it in the
  setting of the localisation expansion, at any step.
* `HistoryTests.StepIdentitySetting.prod_ntrL_hol_oldBackground_fibreStep_eq_sum`: the same in the
  setting of `thm:step-identity`, at the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` and on the
  domain `g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n` of the integral over `A`, the coordinate setting of the step
  discharged (`StepIdentitySetting.isCoordinateStep_fibreStep`).

## Implementation notes

* **The range.**  The sum runs over the families `𝔜` of connected, pairwise separated unions of
  cubes of `π_n` each of which contains the initial site of the positive bond carrying a fine bond
  of a loop ([WL]'s range): the cubes of the transport along `b` are `{Δ_b}`.
* **The term of `𝔜 = ∅`** is the product of the leading words at `U_{n+1}`, those of the step
  `n + 1` (`IsArcFamily.expansionTerm_moveTransport_empty_eq_prod`).
* **Families with insertions.**  The statements for every family `𝔅` with covariant insertions
  are in `Core/StepWordExpansion.lean`; each statement of this file is its counterpart there at
  `𝔅 = ∅`, with the zero insertions `0` (`CovariantInsertionFamily.instZero`), through
  `IsArcFamily.prod_ntrL_hol_eq_sum_of_word_eq_sum`.

## References

* [WL], `sec:localisation-expansion`: "The expansion of a word", `lem:word-expansion`.
* Core (`BALABAN_CORE.tex`): `prop:action-fluctuation`, `thm:background-field`,
  `thm:fluctuation-coordinates`, the proof of `lem:step-term`.
-/

open Finset PiTensorProduct

open scoped TensorProduct Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup CyclicArc

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The expansion of the words at the step -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {R ε εᵣ CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **[WL] `lem:word-expansion` for the empty family at the step `n`** ([WL]
`sec:localisation-expansion`, "The expansion of a word", `eq:word-expansion` with `𝔅 = ∅`): for a
field `𝐇` of the localisation expansion of the step (`IsLocalisationField`, given by
`exists_stepLocalisationField`), closed loops `γ_c` of the fine lattice with representations `π_c`
and a field `B'` with values in `𝔤` and `‖B'‖ < ε`, the product `Π_c ntr π_c(U(γ_c))` of the
leading words at the minimal configuration `U` at the block field `e^{iB'}V^{(n)}` is
`Σ_𝔜 w(∅, 𝔜)`, the sum over the families `𝔜` of connected, pairwise separated unions of cubes of
`π_n` each of which contains the initial site of the positive bond carrying a fine bond of a loop
([WL]'s range), of the terms formed with the transports `π_c(e^{iη𝐇(s, B')}U_{n+1}(b))`,
`η = L^{-n}`.  The words of closed loops are gauge invariant, and (a′) identifies the minimal
configuration with `e^{iη𝐇(1, B')}U_{n+1}` up to a gauge transformation
(`IsArcFamily.prod_ntrL_hol_eq_sum_of_move_eq_smul`).  Its term of `𝔜 = ∅` is the product of the
leading words at `U_{n+1}`, those of the step `n + 1`
(`IsArcFamily.expansionTerm_moveTransport_empty_eq_prod`). -/
theorem IsLocalisationField.prod_ntrL_hol_eq_sum (hF : S.IsLocalisationField R ε εᵣ CH F)
    (hG : G.LieInput) [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q))
    (B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) (hB' : ∀ μ x, B' μ x ∈ G.lie)
    (hB'ε : ‖B'‖ < min ε εᵣ) :
    ∏ c, ntrL (π c ((S.blockBackground B' hB').hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background B' π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum _ π _ _ <|
    hF.word_blockBackground_eq_sum hG π hγ h
      (fun _ ↦ isClassFunction_ntrL) 0 0 one_lt_two B' hB' hB'ε
      CovariantInsertionFamily.analyticOnMovedPairs_zero

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration** ([WL]
`sec:localisation-expansion`, "The expansion of a word", with `𝔅 = ∅`): for a field `𝐇` of the
localisation expansion of the step, closed loops `γ_c` of the fine lattice with representations
`π_c` and a fluctuation `A` of the step whose field `B'(A) = g_nCA - hD̃(g_nCA)` (`moveField`) has
`‖B'(A)‖ < ε`, the product `Π_c ntr π_c(U_n(A)(γ_c))` of the leading words at the configuration of
integration `U_n(A)` (`oldBackground`) is `Σ_𝔜 w(∅, 𝔜)`, with the transports
`π_c(e^{iη𝐇(s, B'(A))}U_{n+1}(b))`.  The configuration of integration is the minimal configuration
at the block field of `B'(A)` (`oldBackground_eq_blockBackground`), at which
`prod_ntrL_hol_eq_sum` expands the words. -/
theorem IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum
    (hF : S.IsLocalisationField R ε εᵣ CH F) (hG : G.LieInput)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q)) (A : S.unitBonds → GaugeGroup.LieSpace S.P.hG)
    (hA : ‖S.moveField A‖ < min ε εᵣ) :
    ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum _ π _ _ <|
    hF.word_oldBackground_eq_sum hG π hγ h
      (fun _ ↦ isClassFunction_ntrL) 0 0 one_lt_two A hA
      CovariantInsertionFamily.analyticOnMovedPairs_zero

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, on the
fluctuations with `g_n‖A‖_∞ ≤ a`** ([WL] `sec:localisation-expansion`: `g_n‖A‖_∞` small enough
that `‖B'(A)‖_∞ < ε`): for a step in the coordinate setting at `a_8` (`IsCoordinateStep`: a
reference family of the step whose set `𝒲` contains `W = M(V_n)`, and the first condition
`(2 + 4L³C_ul)a_8 ≤ a_7` of `eq:coordinates-constant`), for `g_n ≥ 0`,
`0 ≤ a ≤ a_8` with `(7/6)(1 + 2L³C_ul)a < ε` and a fluctuation `A` with `g_n‖A‖_∞ ≤ a`, the bound
`‖B'(A)‖_∞ ≤ (7/6)(1 + 2L³C_ul)a` (`norm_moveField_le`) gives the hypothesis of
`prod_ntrL_hol_oldBackground_eq_sum`. -/
theorem IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain
    (hF : S.IsLocalisationField R ε εᵣ CH F) (hG : G.LieInput)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q)) {ε' a a₈ : ℝ} (hS : S.IsCoordinateStep ε' a₈)
    (hg : 0 ≤ S.g) (ha : 0 ≤ a) (haa₈ : a ≤ a₈)
    (haε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a < min ε εᵣ)
    {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG} (hA : A ∈ fluctDomain S.P.hG S.g a) :
    ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum _ π _ _ <|
    hF.word_oldBackground_eq_sum_of_mem_fluctDomain hG π hγ h
      (fun _ ↦ isClassFunction_ntrL) 0 0 one_lt_two hS hg ha haa₈ haε hA
      CovariantInsertionFamily.analyticOnMovedPairs_zero

end HistoryTests.BoundaryChangeStep

/-! ### The expansion of the words in the setting of the localisation expansion -/

namespace LocalisationNumbers.IsCoordinateThreshold

variable [NeZero N] {r : ℝ} {L : ℕ} {P : LocalisationNumbers G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {H : HistoryTests C G} {n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ}
  {κ₁ ε₁ R ε εᵣ CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, in the
setting of the localisation expansion** ([WL] `sec:localisation-expansion`, "The expansion of a
word", with `𝔅 = ∅`; Core `thm:fluctuation-coordinates`): at any step of the order `n` (not only
the step of a fibre of `thm:step-identity`) in the setting of the localisation expansion with
numbers `P` whose threshold gives the coordinate setting, for a field `𝐇` of the localisation
expansion of the step (`Holds.exists_isLocalisationField`), `g_n ≥ 0`, closed loops `γ_c` of the
fine lattice with representations `π_c`, a number `a ≥ 0` with `(2 + 4L³C_ul)a ≤ a_7` and
`(7/6)(1 + 2L³C_ul)a < ε`, and a fluctuation `A` with `g_n‖A‖_∞ ≤ a`, the product
`Π_c ntr π_c(U_n(A)(γ_c))` of the leading words at the configuration of integration is
`Σ_𝔜 w(∅, 𝔜)`, with the transports `π_c(e^{iη𝐇(s, B'(A))}U_{n+1}(b))`.  The step is in the
coordinate setting at `a` (`isCoordinateStep_div`), and
`IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` applies. -/
theorem prod_ntrL_hol_oldBackground_eq_sum {e₀ R₀ : ℕ} (hP : P.IsCoordinateThreshold hr hG e₀ R₀)
    (hKe : e₀ ≤ K.eM₁) (hKR : R₀ ≤ K.R₂)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁)
    (hF : S.IsLocalisationField R ε εᵣ CH F)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q)) {a : ℝ} (hg : 0 ≤ S.g) (ha : 0 ≤ a)
    (ha₇ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a ≤ unitFixedRadius H.cubeTest.r C.L)
    (haε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a < min ε εᵣ)
    {A : S.unitBonds → GaugeGroup.LieSpace S.P.hG} (hA : A ∈ fluctDomain S.P.hG S.g a) :
    ∏ c, ntrL (π c ((S.oldBackground A).hol (γ c)) : Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ S.background (S.moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum _ π _ _ <|
    hP.word_oldBackground_eq_sum π hγ h
      (fun _ ↦ isClassFunction_ntrL) 0 0 one_lt_two hKe hKR hS hF hg ha ha₇ haε hA
      CovariantInsertionFamily.analyticOnMovedPairs_zero

end LocalisationNumbers.IsCoordinateThreshold

/-! ### The expansion of the words in the setting of the step identity -/

namespace HistoryTests.StepIdentitySetting

variable [NeZero N] {r : ℝ} {L : ℕ} {H : HistoryTests C G} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc n : ℕ}
  {ℓ : Label C n} {hk : n < C.k} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)
  {σ : ℓ.StepChoice hk} {Vout : ℓ.stepOutBonds σ.region → G.carrier}
  {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
  {R ε εᵣ CH : ℝ} {F : LocalisationField G C.size (C.cellNum n) (C.pi n hk.le).Idx}

/-- **[WL] `lem:word-expansion` for the empty family at the configuration of integration, in the
setting of `thm:step-identity`** ([WL] `sec:localisation-expansion`; Core, the proof of
`lem:step-term`): at the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` (`fibreStep`), for a field
`𝐇` of the localisation expansion of that step and a fluctuation `A` of the domain of the integral
over `A` of `eq:step-identity`, `g_n‖A‖_∞ ≤ (π/2)C₁₂ε_n`, the product of the leading words at the
configuration of integration `U_n(A)` is `Σ_𝔜 w(∅, 𝔜)`, if `(7/6)(1 + 2L³C_ul)(π/2)C₁₂ε_n < ε`.
The step is in the coordinate setting (`isCoordinateStep_fibreStep`) at the radius `(π/2)C₁₂ε_n`
(`FluctuationScaleHyp.mul_stepRadius_le`), and
`IsLocalisationField.prod_ntrL_hol_oldBackground_eq_sum_of_mem_fluctDomain` applies. -/
theorem prod_ntrL_hol_oldBackground_fibreStep_eq_sum (hw : w ∈ T.regularSet σ.region Vout)
    (hF : (T.fibreStep σ w Vout).IsLocalisationField R ε εᵣ CH F)
    [DecidablePred (wallGraph (ZMod (C.pi n hk.le).num)).IsComponentFamily]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
    {γ : κ → List (Bond C.size)} {x : κ → Site C.size} (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    {Q : Type*} [DecidableEq Q] {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
    (h : IsArcFamily ints (∅ : Finset Q))
    (hε : 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * H.stepRadius O n < min ε εᵣ)
    {A : ℓ.regionUnitBonds σ.region → GaugeGroup.LieSpace H.cubeTest.hG}
    (hA : A ∈ fluctDomain H.cubeTest.hG T.g (H.stepRadius O n)) :
    ∏ c, ntrL (π c (((T.fibreStep σ w Vout).oldBackground A).hol (γ c)) :
        Matrix (Fin (d c)) (Fin (d c)) ℂ) =
      ∑ 𝔜 ∈ (C.pi n hk.le).activeFamilies ints ∅
          (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅),
        h.expansionTerm (C.pi n hk.le) (fun b ↦ {(C.pi n hk.le).cubeOf b.posCoord.2}) (fun _ ↦ ∅)
          (fun _ ↦ ntrL) (F.moveTransport hG ((C.L : ℂ) ^ n)⁻¹ (T.fibreStep σ w Vout).background
            ((T.fibreStep σ w Vout).moveField A) π)
          (fun _ W ↦ isEmptyElim W) 𝔜 :=
  h.prod_ntrL_hol_eq_sum_of_word_eq_sum _ π _ _ <|
    T.word_oldBackground_fibreStep_eq_sum π hγ h
      (fun _ ↦ isClassFunction_ntrL) 0 0 one_lt_two hw hF hε hA
      CovariantInsertionFamily.analyticOnMovedPairs_zero

end HistoryTests.StepIdentitySetting

end WilsonLoop

end CoreLean
