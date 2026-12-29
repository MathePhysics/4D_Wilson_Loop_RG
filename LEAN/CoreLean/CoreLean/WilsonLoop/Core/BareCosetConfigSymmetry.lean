module

public import CoreLean.WilsonLoop.Core.BareCosetFunctional
public import CoreLean.WilsonLoop.Core.FormPullbackL2
public import CoreLean.WilsonLoop.Core.ZeroCouplingCovariance
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.AverageMap
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockAddEquiv

/-!
# The configurations of the cosets under the symmetries of the lattice

A symmetry `h : x ↦ R x + t` of the torus conjugates the translations, `h T_s h⁻¹ = T_{R s}`
(`LatticeSymm.preBond_add`), and `R` carries the translations `T_p` which fix the plane wave of `q`
onto those which fix the plane wave of `R q` (`AddChar.map_ker_of_compAddMonoidHom_eq`).  Hence the
action of `h` on the fields carries the average over `T_p` to the average over `T_{Rp}`
(`LatticeSymm.fieldEquiv_planeWaveAverage`), and the configuration `e^{i P_q b}` of the cosets
(`bareCosetConfig`) to its pull-back along `h⁻¹` (`LatticeSymm.bareCosetConfig_fieldEquiv`):
`e^{i P_{Rq} h b} = (h⁻¹)^* e^{i P_q b}` (Supplement, the remark after `S-lem:angular-coefficient`;
Core, the proof of `prop:polarisation`(ii)).

## Main statements

* `LatticeSymm.fieldEquiv_fieldMatrixMap_translationAverage`: `h A_S = A_{R S} h` for the average
  `A_S` over the translations of a subgroup `S`.
* `LatticeSymm.fieldEquiv_planeWaveAverage`: `h P_q = P_{Rq} h`.
* `LatticeSymm.bareCosetConfig_fieldEquiv`: `e^{i P_{Rq} h b} = (h⁻¹)^* e^{i P_q b}`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `S-sec:symbols` ("Cosets"), the remark after
  `S-lem:angular-coefficient`; Core `def:grid-maps`(iii), `prop:polarisation`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

namespace LatticeSymm

variable {n : ℕ} (h : LatticeSymm n)

/-- **A symmetry conjugates the translations of the positive bonds**, read on the pre-images:
`h_*⁻¹(μ, R s + y)` is `h_*⁻¹(μ, y)` translated by `s` (`imageBond_add`). -/
theorem preBond_add (μ : Fin 4) (s y : Site n) :
    h.preBond (μ, h.linearPart.piLinearEquiv (ZMod n) (ZMod n) s + y) =
      ((h.preBond (μ, y)).1, s + (h.preBond (μ, y)).2) := by
  have e := h.imageBond_add (h.preBond (μ, y)).1 s (h.preBond (μ, y)).2
  simp only [Prod.mk.eta, imageBond_preBond] at e
  rw [← e, preBond_imageBond]

variable [NeZero n] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The plane waves along the linear part `R` of a symmetry of the lattice: `ψ_{Rq} ∘ R = ψ_q`
(`planeWave_piLinearEquiv`; Supplement `S-sec:symbols`, "Cosets", along the symmetries of
`S-lem:angular-coefficient`). -/
@[simp]
theorem compAddMonoidHom_planeWave_linearPart (q : Site n) :
    (planeWave (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q)).compAddMonoidHom
        (h.linearPart.piLinearEquiv (ZMod n) (ZMod n)).toAddEquiv = planeWave q :=
  AddChar.ext _ _ fun x ↦ planeWave_piLinearEquiv h.linearPart q x

/-- **A symmetry carries the average over the translations of `S` to the average over those of
`R S`**: `h A_S B = A_{R S} h B`, `A_S` the average over the translations of a subgroup `S`
(`translationAverage`), `h` acting on the fields (`fieldEquiv`) and `R` its linear part.  The image
`R S` is given as a subgroup `S'`, so that it may be one which is equal to `R S` without being so by
definition. -/
theorem fieldEquiv_fieldMatrixMap_translationAverage {S S' : AddSubgroup (Site n)}
    (hS : S.map ((h.linearPart.piLinearEquiv (ZMod n) (ZMod n)).toAddEquiv : Site n →+ Site n) = S')
    (B : Fin 4 × Site n → E) :
    h.fieldEquiv E (fieldMatrixMap E (translationAverage S) B) =
      fieldMatrixMap E (translationAverage S') (h.fieldEquiv E B) := by
  classical
  funext ⟨μ, y⟩
  rw [fieldEquiv_apply, fieldMatrixMap_translationAverage_apply,
    fieldMatrixMap_translationAverage_apply]
  have hφ : ∀ y', ∀ s ∈ S, (h.preBond (μ, y' -
      (h.linearPart.piLinearEquiv (ZMod n) (ZMod n)).toAddEquiv s)).2 = (h.preBond (μ, y')).2 - s :=
    fun y' s _ ↦ by
      rw [sub_eq_neg_add, ← map_neg, sub_eq_neg_add]
      exact congrArg Prod.snd (h.preBond_add μ (-s) y')
  have hf : (fun y' ↦ h.fieldEquiv E B (μ, y')) = (h.dirSign (h.perm.symm μ) : ℝ) •
      ((fun z ↦ B (h.perm.symm μ, z)) ∘ fun y' ↦ (h.preBond (μ, y')).2) := by
    funext y'
    have e : (h.preBond (μ, y')).1 = h.perm.symm μ := h.preBond_fst (μ, y')
    rw [fieldEquiv_apply, Pi.smul_apply, Function.comp_apply, bondSign, ← e]
  rw [hf, AddSubgroup.average_smul, Pi.smul_apply, AddSubgroup.average_comp_of_map_sub _ hS hφ,
    preBond_fst]
  rfl

/-- **A symmetry carries the average over the translations which fix the plane wave of `q` to the
average over those which fix the plane wave of `R q`**: `h P_q = P_{Rq} h` (Supplement
`S-sec:symbols`, "Cosets"; `R ker ψ_q = ker ψ_{Rq}`, `planeWave_piLinearEquiv`). -/
theorem fieldEquiv_planeWaveAverage (q : Site n) (B : Fin 4 × Site n → E) :
    h.fieldEquiv E (planeWaveAverage E q B) =
      planeWaveAverage E (h.linearPart.piLinearEquiv (ZMod n) (ZMod n) q) (h.fieldEquiv E B) :=
  h.fieldEquiv_fieldMatrixMap_translationAverage
    (AddChar.map_ker_of_compAddMonoidHom_eq _ (h.compAddMonoidHom_planeWave_linearPart q)) B

end LatticeSymm

/-! ### The configurations of the cosets -/

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {K : ℕ} [NeZero K]

/-- The configuration `e^{i P_q b}` of the cosets has its values in `G`. -/
theorem isGField_bareCosetConfig (q : Site K) (b : Fin 4 × Site K → LieSpace hG) :
    LatticeKappa.IsGField G (bareCosetConfig hG q b) :=
  fun μ x ↦ (expField hG 1 (planeWaveAverage _ q b) μ x).2

/-- **The configuration of the cosets under a symmetry of the lattice** (Supplement, the remark
after `S-lem:angular-coefficient`; Core, the proof of `prop:polarisation`(ii)): for
`h : x ↦ R x + t`, `e^{i P_{Rq} h b}` is the pull-back of `e^{i P_q b}` along `h⁻¹`.  The averages
are carried (`LatticeSymm.fieldEquiv_planeWaveAverage`), and `e^{i h B}` is the pull-back of
`e^{iB}` along `h⁻¹` (`LatticeSymm.expChart_fieldEquiv`). -/
theorem LatticeSymm.bareCosetConfig_fieldEquiv (h : LatticeSymm K) (q : Site K)
    (b : Fin 4 × Site K → LieSpace hG) :
    bareCosetConfig hG (h.linearPart.piLinearEquiv (ZMod K) (ZMod K) q)
        (h.fieldEquiv (LieSpace hG) b) =
      AverageHolo.act h⁻¹.bond (bareCosetConfig hG q b) := by
  have e1 (A : Fin 4 × Site K → LieSpace hG) :
      expField hG 1 A = fun μ x ↦ LieSpace.expChart (A (μ, x)) := by
    funext μ x
    rw [expField_apply, Pi.one_apply, Pi.one_apply, mul_one]
  rw [bareCosetConfig, bareCosetConfig, ← h.fieldEquiv_planeWaveAverage, e1, e1,
    LatticeSymm.expChart_fieldEquiv]
  rfl

end CoreLean.WilsonLoop
