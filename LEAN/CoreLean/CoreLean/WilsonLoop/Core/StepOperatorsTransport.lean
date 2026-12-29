module

public import CoreLean.WilsonLoop.Core.PairOperatorsTransport
public import CoreLean.WilsonLoop.Core.StepForm

/-!
# The operators of the step with an independent current along a transport

The operators of the step of Supplement `S-prop:current-terms`(b) (`Core/StepOperators.lean`) are
built, as those of Core `def:landau-operators`, from the configuration and the averages of a pair,
but with an independent current `j`: `φ`, `Π_D`, `h`, `K(U, j)`, `Δ'_π(U, j)`, `Δ^{(2)}_π(U, j)`,
`X(U, j)`, `G₁(U, j)⁻¹`, and the compressed Drazin inverses `G₁(U, j)` and `H₁(U, j)`.  This file
proves that a `Data.Transport` from a pair `d` to a pair `d'` (`Core/PairOperatorsTransport.lean`:
the gauge action, `Data.AveragesCovariant.transport`, and the symmetries of the lattice,
`transport_torusUnitData_act`) intertwines each of them, the current `j` going to `e₁ j`.

## Main statements

* `Data.Transport.withCurrent`: a transport of the pairs is one of the pairs with the currents `j`
  and `e₁ j`.
* `Data.Transport.gaugeParameter_map`, `gaugeProjection_map`, `hessianDifference_map`,
  `deltaPiAt_map`, `delta2piAt_map`, `stepDefect_map`: `φ`, `Π_D`, `K(U, j)`, `Δ'_π(U, j)`,
  `Δ^{(2)}_π(U, j)` and `X(U, j)` are intertwined.
* `Data.Transport.gaugeInvariantHessian_map`: `h` is intertwined where the Hessian is, before
  compression (the gauge action).
* `Data.Transport.compress_gaugeInvariantHessian_map`: `h` is intertwined on the compressed forms
  where `D` maps the compressed `0`-forms to compressed `1`-forms.
* `Data.Transport.compress_stepG1Inv_map`, `stepG1_eq`, `stepH1_eq`: `G₁(U, j)⁻¹` on the
  compressed forms, `G₁(U, j)` and `H₁(U, j)` are intertwined where `h` is intertwined on the
  compressed forms.
* `Data.Transport.hessianDifferenceWith_map`, `stepDefectWith_map`,
  `gaugeInvariantHessianWith_map`, `stepG1InvWith_map`, `stepG1With_eq`: the operators built with
  any gauge parameter (`Data.stepG1With`) are intertwined for gauge parameters intertwined by
  `(e₀, e₁)`, where the Hessian is intertwined; the statements for `φ` are their instances.
* `Data.Transport.blockOperatorOf_eq`: `(Q G₁ Q^*)⁻¹ - 𝖺` is intertwined along intertwined `G₁`.
* `LinearEquiv.commute_of_eq_conj`: an operator equal to its conjugate by `e` commutes with `e`
  (the form of these statements for a transport from a pair to itself).

## Implementation notes

* **`h` on the compressed forms.**  `h = (1 - Π_D)^T 𝐇 (1 - Π_D)` reads the Hessian `𝐇` on the
  forms `(1 - Π_D) A`, and a transport intertwines only the compressed Hessian `π 𝐇 π`
  (`Data.Transport.hess_map`).  The statements on `G₁(U, j)` therefore take as a hypothesis that
  `h` is intertwined on the compressed forms.  This follows where the Hessian itself is
  intertwined (the gauge action, `gaugeInvariantHessian_map`), and where `D` maps the compressed
  `0`-forms (the values of `φ`) to compressed `1`-forms, so that `(1 - Π_D) A` is compressed for a
  compressed `A` (`compress_gaugeInvariantHessian_map`).  The intended use of the second case is
  the torus (`Ω_D` the whole lattice) at a configuration in `G^c`, for the symmetries of the
  lattice; that `D` keeps the compressed forms there is not yet proved.  Since `G₁(U, j)` reads
  `G₁(U, j)⁻¹` only through its compression, this is enough
  (`CompressedInverse.cdrazin_conj_of_compress`).

## References

* Supplement `S-prop:current-terms` (step (b)), `S-eq:g-one-inverse`; Core
  `def:landau-operators`, the proof of `thm:unit-lattice`(iv).
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

/-- **An endomorphism equal to its conjugate by `e` commutes with `e`** (`LinearEquiv.eq_conj_iff`):
the form of the statements of this file for a transport from a pair to itself. -/
theorem LinearEquiv.commute_of_eq_conj {R V : Type*} [CommSemiring R] [AddCommMonoid V]
    [Module R V] {e : V ≃ₗ[R] V} {T : Module.End R V} (h : T = e.conj T) :
    Commute T e.toLinearMap :=
  LinearMap.ext fun x ↦ (e.eq_conj_iff.1 h) x

namespace CoreLean.PairConcrete

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse ConcretePairing
  CriticalSequence

variable {N : ℕ} {S : SeqDom}

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

namespace Data.Transport

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {d d' : Data S N}
  {e₀ : Form0 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form0 N (SequenceAverages.N0 S)}
  {e₁ : Form1 N (SequenceAverages.N0 S) ≃ₗ[ℂ] Form1 N (SequenceAverages.N0 S)}
  {eB : (BPt S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (BPt S → Matrix (Fin N) (Fin N) ℂ)}
  {eL : (LBond S → Matrix (Fin N) (Fin N) ℂ) ≃ₗ[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ)}
  (ht : d.Transport hG d' e₀ e₁ eB eL)

include ht

/-- **A transport of the pairs is one of the pairs with other currents** `j` and `e₁ j`: the
current enters a transport only through `J_eq`. -/
theorem withCurrent (j : F1) :
    Data.Transport hG { d with J := j } { d' with J := e₁ j } e₀ e₁ eB eL :=
  { ht with J_eq := rfl }

/-! ### `φ`, `Π_D` and `K(U, j)` -/

/-- **`φ = (D^*D)ᴰ D^*` is intertwined**: `φ(d') e₁ = e₀ φ(d)`. -/
theorem gaugeParameter_map (A : F1) :
    d'.gaugeParameter hG (e₁ A) = e₀ (d.gaugeParameter hG A) := by
  have hDD : Ds1L (aC S) d'.U ∘ₗ D0L (aC S) d'.U = e₀.conj (Ds1L (aC S) d.U ∘ₗ D0L (aC S) d.U) :=
    (e₀.eq_conj_iff).2 fun l ↦ by simp only [LinearMap.comp_apply, ht.D0L_map, ht.Ds1L_map]
  rw [Data.gaugeParameter, Data.gaugeParameter, LinearMap.comp_apply, LinearMap.comp_apply,
    ht.Ds1L_map, hDD, (e₀.eq_conj_iff).2 ht.piF0_map, cdrazin_conj, LinearEquiv.conj_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **`Π_D = D φ` is intertwined.** -/
theorem gaugeProjection_map (A : F1) :
    d'.gaugeProjection hG (e₁ A) = e₁ (d.gaugeProjection hG A) := by
  rw [Data.gaugeProjection_apply, Data.gaugeProjection_apply, ht.gaugeParameter_map, ht.D0L_map]

/-- **The form `T(j, λ, A) = ½ ⟨X_λ(A), j⟩` is invariant**, the current going to `e₁ j`. -/
theorem hessianDefectForm_map (j : F1) (l : F0) (A : F1) :
    d'.hessianDefectForm (e₁ j) (e₀ l) (e₁ A) = d.hessianDefectForm j l A := by
  rw [Data.hessianDefectForm_apply, Data.hessianDefectForm_apply, ht.defect1_map,
    ht.pairForm1_map]

/-- **The form of `S-eq:hessian-difference` for intertwined gauge parameters is invariant**, the
current going to `e₁ j`. -/
theorem hessianDifferenceFormWith_map {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (j A' A : F1) :
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d'.U) φ' (d'.hessianDefectForm (e₁ j)) (e₁ A')
        (e₁ A) =
      WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) φ (d.hessianDefectForm j) A' A := by
  simp only [WilsonLoop.hessianDifferenceForm_apply, hφ, ht.D0L_map, ht.hessianDefectForm_map]

/-- **The form of `S-eq:hessian-difference` is invariant**, the current going to `e₁ j`. -/
theorem hessianDifferenceForm_map (j A' A : F1) :
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d'.U) (d'.gaugeParameter hG)
        (d'.hessianDefectForm (e₁ j)) (e₁ A') (e₁ A) =
      WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm j) A' A :=
  ht.hessianDifferenceFormWith_map ht.gaugeParameter_map j A' A

omit ht [NeZero N] in
/-- `symOp_map_of_isometry` at the pairing `⟨·,·⟩` of `1`-forms. -/
private theorem symOp_map (he : ∀ x y, pairForm1 (aC S) (e₁ x) (e₁ y) = pairForm1 (aC S) x y)
    {β β' : BilinForm ℂ F1} (hβ : ∀ x y, β' (e₁ x) (e₁ y) = β x y) (A : F1) :
    symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β' (e₁ A) =
      e₁ (symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β A) :=
  symOp_map_of_isometry e₁ he hβ A

omit ht [NeZero N] in
/-- `symOpLinear_map_of_isometry` at the pairing `⟨·,·⟩` of `1`-forms. -/
private theorem symOpLinear_map (he : ∀ x y, pairForm1 (aC S) (e₁ x) (e₁ y) = pairForm1 (aC S) x y)
    {β β' : BilinForm ℂ F1} (hβ : ∀ x y, β' (e₁ x) (e₁ y) = β x y) (A : F1) :
    symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β' (e₁ A) =
      e₁ (symOpLinear (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β A) :=
  symOpLinear_map_of_isometry e₁ he hβ A

/-- **`K_φ(U, j)` is intertwined for intertwined gauge parameters**:
`K_{φ'}(d', e₁ j) e₁ = e₁ K_φ(d, j)`. -/
theorem hessianDifferenceWith_map {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (j A : F1) :
    d'.hessianDifferenceWith φ' (e₁ j) (e₁ A) = e₁ (d.hessianDifferenceWith φ j A) :=
  symOpLinear_map ht.pairForm1_map (ht.hessianDifferenceFormWith_map hφ j) A

/-- **`K(U, j)` is intertwined**: `K(d', e₁ j) e₁ = e₁ K(d, j)`. -/
theorem hessianDifference_map (j A : F1) :
    d'.hessianDifference hG (e₁ j) (e₁ A) = e₁ (d.hessianDifference hG j A) :=
  ht.hessianDifferenceWith_map ht.gaugeParameter_map j A

/-! ### `Δ'_π(U, j)`, `Δ^{(2)}_π(U, j)` and `X(U, j)` -/

/-- **`Δ'_π(U, j)` is intertwined**, the current going to `e₁ j`. -/
theorem deltaPiAt_map (j A : F1) :
    d'.deltaPiAt hG (e₁ j) (e₁ A) = e₁ (d.deltaPiAt hG j A) := by
  rw [Data.deltaPiAt_eq_DeltaPi, Data.deltaPiAt_eq_DeltaPi]
  exact (ht.withCurrent j).DeltaPi_map A

/-- **`Δ^{(2)}(U, j)` is intertwined**, the current going to `e₁ j` and `H` being that of the
pair. -/
theorem delta2At_map (j A : F1) :
    d'.delta2At hG (e₁ j) (e₁ A) = e₁ (d.delta2At hG j A) :=
  symOpLinear_map ht.pairForm1_map (fun x y ↦ by
    simp only [currentPairing_apply, LinearMap.compr₂_apply, LinearMap.smul_apply, ht.C2_map,
      ht.Hpi_map, map_smul, ht.pairForm1_map]) A

/-- **`Δ^{(2)}_π(U, j) = 𝒫^T Δ^{(2)}(U, j) 𝒫` is intertwined.** -/
theorem delta2piAt_map (j A : F1) :
    d'.delta2piAt hG (e₁ j) (e₁ A) = e₁ (d.delta2piAt hG j A) := by
  simp only [Data.delta2piAt_apply, LinearMap.comp_apply, ht.Pcal_map, ht.delta2At_map,
    ht.PcalT_map]

/-- **`X_φ(U, j) = K_φ(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)` is intertwined for intertwined gauge
parameters.** -/
theorem stepDefectWith_map {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A)) (j A : F1) :
    d'.stepDefectWith hG φ' (e₁ j) (e₁ A) = e₁ (d.stepDefectWith hG φ j A) := by
  simp only [Data.stepDefectWith, LinearMap.sub_apply, ht.hessianDifferenceWith_map hφ,
    ht.deltaPiAt_map, ht.delta2piAt_map, map_sub]

/-- **`X(U, j) = K(U, j) - Δ'_π(U, j) - Δ^{(2)}_π(U, j)` is intertwined.** -/
theorem stepDefect_map (j A : F1) :
    d'.stepDefect hG (e₁ j) (e₁ A) = e₁ (d.stepDefect hG j A) :=
  ht.stepDefectWith_map ht.gaugeParameter_map j A

/-- **`DRD^*` is intertwined.** -/
theorem DRD_map (A : F1) : DRD S hG d' (e₁ A) = e₁ (DRD S hG d A) := by
  simp only [DRD, LinearMap.comp_apply, ht.Ds1L_map, ht.Rs_map, ht.D0L_map]

/-! ### `h` and `G₁(U, j)⁻¹` -/

/-- `1 - Π_D` is intertwined. -/
private theorem one_sub_gaugeProjection_map (A : F1) :
    (1 - d'.gaugeProjection hG) (e₁ A) = e₁ ((1 - d.gaugeProjection hG) A) := by
  rw [LinearMap.sub_apply, one_apply_eq_self, ht.gaugeProjection_map, LinearMap.sub_apply,
    one_apply_eq_self, map_sub]

/-- **The form of `h_φ` is invariant for intertwined gauge parameters, where the Hessian is
intertwined**, before compression. -/
theorem gaugeInvariantHessianFormWith_map {φ φ' : F1 →ₗ[ℂ] F0}
    (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
    (x y : F1) :
    d'.gaugeInvariantHessianFormWith hG φ' (e₁ x) (e₁ y) =
      d.gaugeInvariantHessianFormWith hG φ x y := by
  simp only [Data.gaugeInvariantHessianFormWith_apply, hφ, ht.D0L_map, ← map_sub, hhess,
    ht.pairForm1_map]

/-- **`h_φ = (1 - Dφ)^T 𝐇 (1 - Dφ)` is intertwined for intertwined gauge parameters, where the
Hessian is**, before compression. -/
theorem gaugeInvariantHessianWith_map {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
    (A : F1) :
    d'.gaugeInvariantHessianWith hG φ' (e₁ A) = e₁ (d.gaugeInvariantHessianWith hG φ A) :=
  symOp_map ht.pairForm1_map (ht.gaugeInvariantHessianFormWith_map hφ hhess) A

/-- **`G₁(U, j)⁻¹ = h_φ + DRD^* + 𝖺Q^*Q + X_φ(U, j)` is intertwined for intertwined gauge
parameters, where the Hessian is**, the current going to `e₁ j`. -/
theorem stepG1InvWith_map {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
    (j A : F1) :
    d'.stepG1InvWith hG φ' (e₁ j) (e₁ A) = e₁ (d.stepG1InvWith hG φ j A) := by
  simp only [Data.stepG1InvWith, LinearMap.add_apply, map_add,
    ht.gaugeInvariantHessianWith_map hφ hhess, ht.DRD_map, ht.constraintOp_map,
    ht.stepDefectWith_map hφ]

/-- **`G₁(U, j)` for intertwined gauge parameters is intertwined, where the Hessian is**:
`G₁^{φ'}(d', e₁ j) = e₁ G₁^φ(d, j) e₁⁻¹`. -/
theorem stepG1With_eq {φ φ' : F1 →ₗ[ℂ] F0} (hφ : ∀ A, φ' (e₁ A) = e₀ (φ A))
    (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
    (j : F1) : d'.stepG1With hG φ' (e₁ j) = e₁.conj (d.stepG1With hG φ j) :=
  cdrazin_conj_of_compress e₁ ((e₁.eq_conj_iff).2 ht.piF1_map) ((e₁.eq_conj_iff).2 fun A ↦ by
    simp only [mul_apply_eq_comp, ht.piF1_map, ht.stepG1InvWith_map hφ hhess])

/-- **`h = (1 - Π_D)^T 𝐇 (1 - Π_D)` is intertwined where the Hessian is**, before compression (as
for the gauge action, `SFCov.hessOp_gauge_of_mem_lieCStabilizer`). -/
theorem gaugeInvariantHessian_map
    (hhess : ∀ A, hessLin (aC S) hG (aC_ne S) d'.U (e₁ A) = e₁ (hessLin (aC S) hG (aC_ne S) d.U A))
    (A : F1) :
    d'.gaugeInvariantHessian hG (e₁ A) = e₁ (d.gaugeInvariantHessian hG A) :=
  ht.gaugeInvariantHessianWith_map ht.gaugeParameter_map hhess A

omit ht [NeZero N] in
/-- Where `D` maps the compressed `0`-forms to compressed `1`-forms, `(1 - Π_D) A` is compressed
for a compressed `A`. -/
private theorem piF1_one_sub_gaugeProjection
    (hD : ∀ l, piF1 hG d.ΩD (D0L (aC S) d.U (piF0 hG d.ΩD l)) = D0L (aC S) d.U (piF0 hG d.ΩD l))
    (A : F1) :
    piF1 hG d.ΩD ((1 - d.gaugeProjection hG) (piF1 hG d.ΩD A)) =
      (1 - d.gaugeProjection hG) (piF1 hG d.ΩD A) := by
  have hφ : ∀ x, piF0 hG d.ΩD (d.gaugeParameter hG x) = d.gaugeParameter hG x := fun x ↦
    P_cdrazin (fun l ↦ piF0_idem hG d.ΩD l) _
  rw [LinearMap.sub_apply, one_apply_eq_self, map_sub, piF1_idem, Data.gaugeProjection_apply,
    ← hφ, hD]

/-- **The Hessian is invariant between compressed forms**:
`⟨e₁ π u, 𝐇(d') e₁ π v⟩ = ⟨π u, 𝐇(d) π v⟩` (`Data.Transport.hess_map`, `π` being symmetric). -/
theorem pairForm1_hessLin_compress_map (u v : F1) :
    pairForm1 (aC S) (e₁ (piF1 hG d.ΩD u))
        (hessLin (aC S) hG (aC_ne S) d'.U (e₁ (piF1 hG d.ΩD v))) =
      pairForm1 (aC S) (piF1 hG d.ΩD u) (hessLin (aC S) hG (aC_ne S) d.U (piF1 hG d.ΩD v)) := by
  rw [← ht.piF1_map u, piF1_symm, ht.hess_map, ht.pairForm1_map, ← piF1_symm]

/-- **The form of `h` is invariant on the compressed forms**, where `D` maps the compressed
`0`-forms to compressed `1`-forms. -/
theorem gaugeInvariantHessianForm_compress_map
    (hD : ∀ l, piF1 hG d.ΩD (D0L (aC S) d.U (piF0 hG d.ΩD l)) = D0L (aC S) d.U (piF0 hG d.ΩD l))
    (x y : F1) :
    d'.gaugeInvariantHessianForm hG (e₁ (piF1 hG d.ΩD x)) (e₁ (piF1 hG d.ΩD y)) =
      d.gaugeInvariantHessianForm hG (piF1 hG d.ΩD x) (piF1 hG d.ΩD y) := by
  have h := ht.pairForm1_hessLin_compress_map ((1 - d.gaugeProjection hG) (piF1 hG d.ΩD x))
    ((1 - d.gaugeProjection hG) (piF1 hG d.ΩD y))
  rw [piF1_one_sub_gaugeProjection hD, piF1_one_sub_gaugeProjection hD] at h
  simpa only [Data.gaugeInvariantHessianForm, LinearMap.compl₁₂_apply, LinearMap.comp_apply,
    ht.one_sub_gaugeProjection_map] using h

/-- **`h` is intertwined on the compressed forms**: `π h(d') π e₁ = e₁ π h(d) π`, where `D` maps
the compressed `0`-forms to compressed `1`-forms (the hypothesis `hD`); a transport intertwines
only the compressed Hessian.  The intended use is the torus at a configuration in `G^c`, for the
symmetries of the lattice; `hD` is not yet proved there. -/
theorem compress_gaugeInvariantHessian_map
    (hD : ∀ l, piF1 hG d.ΩD (D0L (aC S) d.U (piF0 hG d.ΩD l)) = D0L (aC S) d.U (piF0 hG d.ΩD l))
    (A : F1) :
    piF1 hG d'.ΩD (d'.gaugeInvariantHessian hG (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.gaugeInvariantHessian hG (piF1 hG d.ΩD A))) := by
  refine sub_eq_zero.1 ((pairForm1_nondegenerate (a0_pos S)).2 _ fun y' ↦ ?_)
  obtain ⟨y, rfl⟩ := e₁.surjective y'
  rw [map_sub, sub_eq_zero, ← piF1_symm, ht.piF1_map, ht.pairForm1_map, ← piF1_symm,
    pairForm1_symm, pairForm1_symm (aC S) (piF1 hG d.ΩD y)]
  simp only [Data.gaugeInvariantHessian, symOp_spec, ht.gaugeInvariantHessianForm_compress_map hD]

/-- `h` is intertwined on the compressed forms where it is intertwined. -/
theorem compress_gaugeInvariantHessian_map_of_map
    (hh : ∀ A, d'.gaugeInvariantHessian hG (e₁ A) = e₁ (d.gaugeInvariantHessian hG A)) (A : F1) :
    piF1 hG d'.ΩD (d'.gaugeInvariantHessian hG (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.gaugeInvariantHessian hG (piF1 hG d.ΩD A))) := by
  rw [hh, ht.piF1_map]

/-- **`G₁(U, j)⁻¹ = h + DRD^* + 𝖺Q^*Q + X(U, j)` is intertwined on the compressed forms**, the
current going to `e₁ j`, where `h` is intertwined on the compressed forms
(`compress_gaugeInvariantHessian_map`, `compress_gaugeInvariantHessian_map_of_map`). -/
theorem compress_stepG1Inv_map
    (hh : ∀ A, piF1 hG d'.ΩD (d'.gaugeInvariantHessian hG (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.gaugeInvariantHessian hG (piF1 hG d.ΩD A))))
    (j A : F1) :
    piF1 hG d'.ΩD (d'.stepG1Inv hG (e₁ j) (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.stepG1Inv hG j (piF1 hG d.ΩD A))) := by
  simp only [Data.stepG1Inv, LinearMap.add_apply, map_add, hh, ht.DRD_map, ht.constraintOp_map,
    ht.stepDefect_map, ht.piF1_map]

/-! ### `G₁(U, j)`, `H₁(U, j)` and `(Q G₁ Q^*)⁻¹ - 𝖺` -/

/-- **`G₁(U, j)` is intertwined**: `G₁(d', e₁ j) = e₁ G₁(d, j) e₁⁻¹`, where `h` is intertwined on
the compressed forms; `G₁(U, j)` reads `G₁(U, j)⁻¹` only through its compression
(`CompressedInverse.cdrazin_conj_of_compress`). -/
theorem stepG1_eq
    (hh : ∀ A, piF1 hG d'.ΩD (d'.gaugeInvariantHessian hG (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.gaugeInvariantHessian hG (piF1 hG d.ΩD A))))
    (j : F1) : d'.stepG1 hG (e₁ j) = e₁.conj (d.stepG1 hG j) :=
  cdrazin_conj_of_compress e₁ ((e₁.eq_conj_iff).2 ht.piF1_map) ((e₁.eq_conj_iff).2 fun A ↦ by
    simp only [mul_apply_eq_comp, ht.piF1_map, ht.compress_stepG1Inv_map hh])

/-- **`H = G Q^*(Q G Q^*)ᴰ` is intertwined along intertwined operators `G`** (the block form of
`Data.Transport.H1_eq`). -/
theorem hdrazin_eq {G₁ G₁' : Module.End ℂ F1} (hG₁ : G₁' = e₁.conj G₁) :
    hdrazin (piFun hG (LBond S)) G₁' (Qseq S d'.inN d'.log d'.U)
        (QseqStar S d'.inN d'.log d'.U) =
      eL.arrowCongr e₁ (hdrazin (piFun hG (LBond S)) G₁ (Qseq S d.inN d.log d.U)
        (QseqStar S d.inN d.log d.U)) := by
  rw [hG₁, ht.Qseq_eq, ht.QseqStar_eq, ← hdrazin_conj e₁ eL, ← (eL.eq_conj_iff).2 ht.piL_map]

/-- **`H₁(U, j)` is intertwined**: `H₁(d', e₁ j) e_L = e₁ H₁(d, j)`, where `h` is intertwined on
the compressed forms. -/
theorem stepH1_eq
    (hh : ∀ A, piF1 hG d'.ΩD (d'.gaugeInvariantHessian hG (e₁ (piF1 hG d.ΩD A))) =
      e₁ (piF1 hG d.ΩD (d.gaugeInvariantHessian hG (piF1 hG d.ΩD A))))
    (j : F1) : d'.stepH1 hG (e₁ j) = eL.arrowCongr e₁ (d.stepH1 hG j) :=
  ht.hdrazin_eq (ht.stepG1_eq hh j)

/-- **`(Q G₁ Q^*)ᴰ - 𝖺` is intertwined along intertwined operators `G₁`** (the block form of
`Data.Transport.blockOperator_eq`). -/
theorem blockOperatorOf_eq {G₁ G₁' : Module.End ℂ F1} (hG₁ : G₁' = e₁.conj G₁) :
    blockOperatorOf hG S d' G₁' = eL.conj (blockOperatorOf hG S d G₁) := by
  have hM : Qseq S d'.inN d'.log d'.U ∘ₗ G₁' ∘ₗ QseqStar S d'.inN d'.log d'.U =
      eL.conj (Qseq S d.inN d.log d.U ∘ₗ G₁ ∘ₗ QseqStar S d.inN d.log d.U) := by
    rw [hG₁, ht.Qseq_eq, ht.QseqStar_eq]
    ext
    simp
  rw [blockOperatorOf, blockOperatorOf, hM, map_sub, ← cdrazin_conj,
    ← (eL.eq_conj_iff).2 ht.piL_map, (eL.eq_conj_iff).2 ht.constraintMul_map]

end Data.Transport

end CoreLean.PairConcrete
