module

public import CoreLean.CriticalSequence
public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.LieCCompression
public import CoreLean.WilsonLoop.Core.DifferencesOneMap
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOne
public import CoreLean.WilsonLoop.Core.SequenceOperatorsLie

/-!
# The operators of the `1`-forms of a sequence at the trivial configuration preserve `𝔤`

At the trivial configuration `U = 1` the average `Q(1)` and the Hessian `Δ(1)` of a sequence (Core
`def:operators`, `def:hessian`) act on the values only through real coefficients: they commute with
the pointwise real linear maps (`Qseq_one_map`, `hessLin_one_map`).  So they preserve the `𝔤`-valued
functions (`GaugeGroup.preservesLie_of_comp_comm`), the `1`-forms being read through the currying
`Form1 N n = Fin 4 → Site n → M_N(ℂ) ≃ (Fin 4 × Site n → M_N(ℂ))` (`LinearEquiv.curry`,
`GaugeGroup.preservesLie_uncurry_of_comp_comm`, `GaugeGroup.preservesLie_comp_curry_of_comp_comm`).

The transpose `Q(1)^*` for the real trace pairings commutes with `π` (`π` is symmetric for the
pairings, `ConcretePairing.transpose_map_of_symm`) and with the conjugate transpose
(`ConcretePairing.transpose_star`), so it preserves `𝔤` too
(`GaugeGroup.LieSpace.preservesLie_of_piFun_star`: `𝔤` is the set of the Hermitian elements of
`𝔤^c`).  With the operators of the `0`-forms (`Core/SequenceOperatorsLie.lean`, at every
configuration with values in `G` whose averages have transports in `G`) this gives the same for
`Δ_𝖺(1)` and `G(1) = (Δ_𝖺(1))⁻¹` on the torus (Core `def:operators`(iv)).  This is the hypothesis
under which the compressed inverses are the inverses of the real compressions
(`GaugeGroup.LieSpace.compressL2_cinv_piFun`).

## Main statements

* `SequenceAverages.preservesLie_Qseq_one`, `SequenceAverages.preservesLie_QseqStar_one`: the
  average `Q(1)` and its transpose preserve `𝔤`.
* `SequenceOperators.preservesLie_hessLin_one`: so does the Hessian at a real spacing.
* `SequenceOperators.preservesLie_DeltaA_one`, `SequenceOperators.preservesLie_Gs_one`: so do the
  operators of the `1`-forms on the torus at `U = 1`; `G = (Δ_𝖺)⁻¹` is the compressed inverse of
  `Δ_𝖺` for `π` through the currying (`SequenceOperators.conj_Gs_univ`).

## References

* Core `def:operators`, `def:hessian`, `def:landau-operators`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex GaugeGroup ConcretePairing CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

variable {G : GaugeGroup N} (hG : G.LieInput)

namespace SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

variable {n : ℕ}

/-! ### The Hessian -/

/-- **`Δ(1)` preserves the `𝔤`-valued `1`-forms** at a real spacing (Core `def:hessian`,
`def:operators`(iv); `hessLin_one_map`), read through the currying. -/
theorem preservesLie_hessLin_one [NeZero N] [NeZero n] (a : ℝ) (ha : (a : ℂ) ≠ 0) :
    PreservesLie G ((curryF n).symm.conj (hessLin (a : ℂ) hG ha (1 : Config N n))) :=
  preservesLie_uncurry_of_comp_comm hG fun f A ↦ hessLin_one_map hG ha f A

end SequenceOperators

namespace SequenceAverages

open SequenceOperators

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

include hG in
/-- **`Q(1)` preserves the `𝔤`-valued `1`-forms** (Core `def:operators`(i); `Qseq_one_map`), read
through the currying. -/
theorem preservesLie_Qseq_one (hlog : log 1 = 0) :
    PreservesLie G (Qseq S inN log 1 ∘ₗ (curryF (N0 S)).toLinearMap) :=
  preservesLie_comp_curry_of_comp_comm hG fun f A ↦ Qseq_one_map S hlog f A

/-- **`Q(1)^*` commutes with `π`** (Core `def:landau-operators`(ii)): `Q(1)` does
(`Qseq_one_piF1`) and `π` is symmetric for the pairings (`CriticalSequence.piF1_symm`,
`CriticalSequence.piFun_symm`). -/
theorem QseqStar_one_piFun [NeZero N] (hlog : log 1 = 0) (μ : LBond S → Mat) :
    QseqStar S inN log 1 (piFun hG (LBond S) μ) =
      piF1 hG Set.univ (QseqStar S inN log 1 μ) :=
  transpose_map_of_symm _ (CriticalSequence.piF1_symm hG Set.univ _)
    (CriticalSequence.piFun_symm hG _) (Qseq_one_piF1 S hG hlog) μ

include hG in
/-- **`Q(1)^*` preserves the `𝔤`-valued functions** (Core `def:landau-operators`(ii)), read
through the currying: it commutes with
`π` (`QseqStar_one_piFun`) and with the conjugate transpose (`QseqStar_one_star`). -/
theorem preservesLie_QseqStar_one [NeZero N] (hlog : log 1 = 0) :
    PreservesLie G ((curryF (N0 S)).symm.toLinearMap ∘ₗ QseqStar S inN log 1) :=
  LieSpace.preservesLie_of_piFun_star hG
    (fun μ ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, QseqStar_one_piFun hG S hlog,
        piF1_univ_eq_conj, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply])
    (fun μ ↦ by
      rw [LinearMap.comp_apply, QseqStar_one_star S hlog]
      rfl)

include hG in
/-- **`Q^*𝖺Q` at `U = 1` preserves the `𝔤`-valued `1`-forms** (Core `def:operators`(i)), read
through the currying: the
weights `𝖺 a_c^{-2}` are real (`ConcretePairing.preservesLie_mulW`). -/
theorem preservesLie_constraintOp_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ) :
    PreservesLie G ((curryF (N0 S)).symm.conj (constraintOp S inN log 1 (aa : ℂ))) :=
  (preservesLie_QseqStar_one hG S hlog).comp <|
    (ConcretePairing.preservesLie_mulW hG fun _ ↦ by simp).comp
      (preservesLie_Qseq_one hG S hlog)

end SequenceAverages

namespace SequenceOperators

open SequenceAverages

variable (S : SeqDom) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}

/-! ### The operators of the `1`-forms -/

/-- **`Δ_𝖺(1) = Δ(1) + D(1)R(1)D^*(1) + Q^*𝖺Q` preserves the `𝔤`-valued `1`-forms** on the torus
(Core `def:operators`(iv)), read through the currying. -/
theorem preservesLie_DeltaA_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ)
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    PreservesLie G
      ((curryF (SequenceAverages.N0 S)).symm.conj (DeltaA S hG inN log 1 aa Set.univ ha)) := by
  have h1 := LatticeKappa.IsGField.one (G := G) (n := SequenceAverages.N0 S)
  rw [DeltaA, map_add, map_add]
  exact ((preservesLie_hessLin_one hG _ ha).add hG ((preservesLie_D0L hG h1 _).comp
    ((preservesLie_Rs hG h1 (hasTransportsIn_one hlog) aa).comp (preservesLie_Ds1L hG h1 _)))).add
    hG (preservesLie_constraintOp_one hG S hlog aa)

/-- **`G(U) = (Δ_𝖺(U))⁻¹` on the torus, read through the currying**, is the compressed inverse of
`Δ_𝖺(U)` for the projection `π` onto `𝔤^c` (Core `def:operators`(iv); `cinv_piF1_univ`). -/
theorem conj_Gs_univ [NeZero N] (U : Config N (SequenceAverages.N0 S)) (aa : ℝ)
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    (curryF (SequenceAverages.N0 S)).symm.conj (Gs S hG inN log U aa Set.univ ha) =
      cinv (piFun hG (Fin 4 × Site (SequenceAverages.N0 S)))
        ((curryF (SequenceAverages.N0 S)).symm.conj (DeltaA S hG inN log U aa Set.univ ha)) := by
  rw [Gs, cinv_piF1_univ, LinearEquiv.conj_symm_conj]

/-- **`G(1) = (Δ_𝖺(1))⁻¹` preserves the `𝔤`-valued `1`-forms** on the torus (Core
`def:operators`(iv)), read through the currying: it is the compressed inverse of `Δ_𝖺(1)` for `π`
(`conj_Gs_univ`, `PreservesLie.cinv_piFun`). -/
theorem preservesLie_Gs_one [NeZero N] (hlog : log 1 = 0) (aa : ℝ)
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0) :
    PreservesLie G
      ((curryF (SequenceAverages.N0 S)).symm.conj (Gs S hG inN log 1 aa Set.univ ha)) := by
  rw [conj_Gs_univ]
  exact (preservesLie_DeltaA_one hG S hlog aa ha).cinv_piFun hG

end SequenceOperators

end CoreLean
