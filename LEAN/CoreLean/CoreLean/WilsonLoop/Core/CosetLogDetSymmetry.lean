module

public import CoreLean.WilsonLoop.Core.BareCosetConfigSymmetry
public import CoreLean.WilsonLoop.Core.BareFibreIntegrand
public import CoreLean.WilsonLoop.Core.FormPullbackL2
public import CoreLean.WilsonLoop.Core.HessianLatticeSymmStabilizer
public import CoreLean.WilsonLoop.Core.LatticeSymmSignedPerm
public import CoreLean.WilsonLoop.Core.PlaneWaveSymbolSymmetry
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockAddEquiv

/-!
# The coset sums of `log det` under the symmetries of the lattice

The coset sum `Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪` of an operator of the configurations
(`cosetLogDet`, Supplement `S-sec:symbols`, "Cosets") is invariant under the isometries which
carry the translations of `ker ψ_q` to those of `ker ψ_{q'}` along an automorphism `R` of the
torus with `ψ_{q'} ∘ R = ψ_q`, and the operator at `e^{i P_q b}` to the operator at
`e^{i P_{q'} b'}` (`cosetLogDet_eq_of_isometry`): such an isometry carries the Bloch blocks of `q`
onto those of `q'`, with the same determinants (`Representation.sum_nonzeroBlochPairs_of_addEquiv`).
The isometry may depend on the configuration, and the operators need not commute with the
translations.

This is how the functionals of the cosets are invariant under the symmetries `h : x ↦ R x + t` of
the lattice (Supplement, the remark after `S-lem:angular-coefficient`: "`B_F` is invariant under
the lattice symmetries"; Core `prop:polarisation`(ii)): the label `q` goes to `R q`
(`planeWave_piLinearEquiv`), and the operators at the transported configuration are conjugate to
those at `U = e^{i P_q b}` by the pull-backs of the forms along `h⁻¹` at `U`
(`LatticeSymm.formPullbackL2`, `LatticeSymm.sitePullbackL2`), which carry the translations of
`ker ψ_q` to those of `ker ψ_{Rq}`, `U` being invariant under these.  For the Feynman gauge and
ghost operators of the cosets this is `cosetFeynmanGaugeOperator_fieldEquiv` and
`cosetGhostOperator_fieldEquiv`.

## Main statements

* `cosetLogDet_eq_of_isometry`: **the coset sums of `log det` are invariant under the isometries
  which carry the translations and the operators**.
* `isKerIntertwining_formPullbackL2_inv`, `isKerIntertwining_sitePullbackL2_inv`: the pull-backs
  along `h⁻¹` carry the translations of `ker ψ_q` to those of `ker ψ_{Rq}`.
* `cosetFeynmanGaugeOperator_fieldEquiv`, `cosetGhostOperator_fieldEquiv`: the Feynman gauge and
  ghost operators of the cosets at the transported fields are conjugate to those at the fields by
  the pull-backs along `h⁻¹`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), the remark after
  `S-lem:angular-coefficient`; Core `def:grid-maps`(iii), `prop:polarisation`(ii).
-/

@[expose] public section

open Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site K)
local notation "L2S" => LieSpace.L2 hG (Site K)

section General

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ρ : Representation ℝ (Multiplicative (Site K)) V} {A A' : Config N K → Module.End ℝ V}
  {q q' : Site K} {x x' : Fin 4 × Site K → LieSpace hG}

omit [NeZero N] in
/-- **The coset sums of `log det` are invariant under the isometries which carry the translations
and the operators** (Supplement `S-sec:symbols`, "Cosets"): let `R` be an automorphism of the
torus with `ψ_{q'} ∘ R = ψ_q`, and `e` a linear isometry with `e T_s = T_{R s} e` for the
translations `s ∈ ker ψ_q` and `A'(e^{i P_{q'} b'}) e = e A(e^{i P_q b})`.  Then
`Σ_{𝒪 ≠ ℤp'} log det A'(e^{i P_{q'} b'})_𝒪 = Σ_{𝒪 ≠ ℤp} log det A(e^{i P_q b})_𝒪`
(`Representation.sum_nonzeroBlochPairs_of_addEquiv`). -/
theorem cosetLogDet_eq_of_isometry (R : Site K ≃+ Site K)
    (hq : (planeWave q').compAddMonoidHom R = planeWave q) (e : V ≃ₗᵢ[ℝ] V)
    (he : ρ.IsKerIntertwining (ρ.comp (R : Site K →+ Site K).toMultiplicative) (planeWave q)
      (e.toLinearEquiv : V →ₗ[ℝ] V))
    (hA : ∀ v, A' (bareCosetConfig hG q' x') (e v) = e (A (bareCosetConfig hG q x) v)) :
    cosetLogDet hG ρ A' q' x' = cosetLogDet hG ρ A q x := by
  rw [cosetLogDet_apply, cosetLogDet_apply]
  exact sum_nonzeroBlochPairs_of_addEquiv Real.log e hq he hA

end General

/-! ### The operators of the cosets under the symmetries of the lattice -/

section Symmetry

variable (h : LatticeSymm K) (q : Site K) (b : Fin 4 × Site K → LieSpace hG)

omit [NeZero N] in
/-- **The pull-back of the `1`-forms along `h⁻¹` at `U = e^{i P_q b}` carries the translations of
`ker ψ_q` to those of `ker ψ_{Rq}`**: `e T_s = T_{R s} e` for `s ∈ ker ψ_q`, `U` being invariant
under these (`translate_bareCosetConfig`, `LatticeSymm.formPullbackL2_inv_bondTranslationRep`). -/
theorem isKerIntertwining_formPullbackL2_inv :
    (bondTranslationRep (AddMonoidHom.id (Site K)) hG).IsKerIntertwining
      ((bondTranslationRep (AddMonoidHom.id (Site K)) hG).comp
        ((h.linearPart.piLinearEquiv (ZMod K) (ZMod K)).toAddEquiv :
          Site K →+ Site K).toMultiplicative) (planeWave q)
      ((h⁻¹.formPullbackL2 hG (isGField_bareCosetConfig hG q b)).toLinearEquiv : L2B →ₗ[ℝ] L2B) :=
  ⟨fun g v ↦ h.formPullbackL2_inv_bondTranslationRep hG _
    (translate_bareCosetConfig hG q g.toAdd.2 b) v⟩

omit [NeZero N] in
/-- **The pull-back of the `0`-forms along `h⁻¹` carries the translations of `ker ψ_q` to those of
`ker ψ_{Rq}`**: `e T_s = T_{R s} e`, for every `s`
(`LatticeSymm.sitePullbackL2_inv_siteTranslationRep`). -/
theorem isKerIntertwining_sitePullbackL2_inv :
    (siteTranslationRep (AddMonoidHom.id (Site K)) hG).IsKerIntertwining
      ((siteTranslationRep (AddMonoidHom.id (Site K)) hG).comp
        ((h.linearPart.piLinearEquiv (ZMod K) (ZMod K)).toAddEquiv :
          Site K →+ Site K).toMultiplicative) (planeWave q)
      ((h⁻¹.sitePullbackL2 hG).toLinearEquiv : L2S →ₗ[ℝ] L2S) :=
  ⟨fun _ v ↦ h.sitePullbackL2_inv_siteTranslationRep hG _ v⟩

/-- **The Feynman gauge operator of the cosets is covariant under the symmetries of the lattice**
(Core `prop:polarisation`(ii), the proof; Supplement, the remark after
`S-lem:angular-coefficient`): for a symmetry `h : x ↦ R x + t`, the pull-back `e` of the
`1`-forms along `h⁻¹` at `U = e^{i P_q b}` carries `𝐇 + D Dᵀ + Q₀` at `U` and the label `q` to
`𝐇 + D Dᵀ + Q₀` at `e^{i P_{Rq} h b}` and the label `R q`.  The configuration
`e^{i P_{Rq} h b}` is the pull-back of `U` along `h⁻¹` (`LatticeSymm.bareCosetConfig_fieldEquiv`),
at which `𝐇` and `D Dᵀ` are carried by `e` (`LatticeSymm.levelHessian_act_formPullbackL2`,
`LatticeSymm.covariantDerivative_act_sitePullbackL2`,
`LatticeSymm.adjoint_covariantDerivative_act_formPullbackL2`), and `Q₀`, the real Bloch projection
of the coset `ℤp`, goes to that of `ℤ(Rp)` (`Representation.comp_realBlochProj_of_addEquiv`).  The
isometry is not `fieldEquiv`, which is `e` at `U = 1` only. -/
theorem cosetFeynmanGaugeOperator_fieldEquiv (v : L2B) :
    cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K))
        (planeWave (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q))
        (bareCosetConfig hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)
          (h.fieldEquiv (LieSpace hG) b))
        (h⁻¹.formPullbackL2 hG (isGField_bareCosetConfig hG q b) v) =
      h⁻¹.formPullbackL2 hG (isGField_bareCosetConfig hG q b)
        (cosetFeynmanGaugeOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
          (bareCosetConfig hG q b) v) := by
  have hU := isGField_bareCosetConfig hG q b
  have hQ := LinearMap.congr_fun (comp_realBlochProj_of_addEquiv
    (h.compAddMonoidHom_planeWave_linearPart q) (isKerIntertwining_formPullbackL2_inv hG h q b)
    ((planeWave q).blochPair 0)) v
  rw [AddChar.finsetCongr_cosetAddEquiv_blochPair_zero] at hQ
  rw [h.bareCosetConfig_fieldEquiv]
  simp only [cosetFeynmanGaugeOperator, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [h⁻¹.levelHessian_act_formPullbackL2 hG hU,
    h⁻¹.adjoint_covariantDerivative_act_formPullbackL2 hG hU,
    h⁻¹.covariantDerivative_act_sitePullbackL2 hG hU]
  exact congrArg _ hQ.symm

omit [NeZero N] in
/-- **The ghost operator of the cosets is covariant under the symmetries of the lattice** (Core
`prop:polarisation`(ii), the proof): for a symmetry `h : x ↦ R x + t`, the pull-back
`λ ↦ λ ∘ h⁻¹` of the `0`-forms carries `Dᵀ D + P₀` at `U = e^{i P_q b}` and the label `q` to
`Dᵀ D + P₀` at `e^{i P_{Rq} h b}` and the label `R q` (`LatticeSymm.bareCosetConfig_fieldEquiv`,
`LatticeSymm.covariantDerivative_act_sitePullbackL2`,
`LatticeSymm.adjoint_covariantDerivative_act_formPullbackL2`,
`Representation.comp_realBlochProj_of_addEquiv`). -/
theorem cosetGhostOperator_fieldEquiv (v : L2S) :
    cosetGhostOperator hG (AddMonoidHom.id (Site K))
        (planeWave (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q))
        (bareCosetConfig hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)
          (h.fieldEquiv (LieSpace hG) b)) (h⁻¹.sitePullbackL2 hG v) =
      h⁻¹.sitePullbackL2 hG (cosetGhostOperator hG (AddMonoidHom.id (Site K)) (planeWave q)
        (bareCosetConfig hG q b) v) := by
  have hU := isGField_bareCosetConfig hG q b
  have hP := LinearMap.congr_fun (comp_realBlochProj_of_addEquiv
    (h.compAddMonoidHom_planeWave_linearPart q) (isKerIntertwining_sitePullbackL2_inv hG h q)
    ((planeWave q).blochPair 0)) v
  rw [AddChar.finsetCongr_cosetAddEquiv_blochPair_zero] at hP
  rw [h.bareCosetConfig_fieldEquiv]
  simp only [cosetGhostOperator, LinearMap.add_apply, LinearMap.comp_apply, map_add]
  rw [h⁻¹.covariantDerivative_act_sitePullbackL2 hG hU,
    h⁻¹.adjoint_covariantDerivative_act_formPullbackL2 hG hU]
  exact congrArg _ hP.symm

end Symmetry

end CoreLean.WilsonLoop
