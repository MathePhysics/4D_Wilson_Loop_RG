module

public import CoreLean.SFAnalyticG
public import CoreLean.SFAnalyticGp
public import CoreLean.WilsonLoop.Core.CompressedInverseAnalytic
public import CoreLean.WilsonLoop.Core.LandauOperatorsTendsto
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic

/-!
# The operators of Core `def:landau-operators` are analytic in the pair

Core `def:landau-operators` builds the operators of a pair `(U, J)` from the configuration and the
current: the covariant derivatives `D`, `D^*`, the Hessian `𝐇 = Δ(U)`, the averages `Q`, `Q'` and
their transposes, the quadratic part `𝖢^{(2)}` of the averages, and the inner inverses
`G' = (Δ'_𝖺)⁻¹`, `(Q'G'²Q'^*)⁻¹`, `G_π = (Δ_𝖺 - Δ'_π)⁻¹` and `(Q G_π Q^*)⁻¹`; then the outer
inverse `G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` of (iv).  This file shows that along a real analytic
family of pairs whose inputs are analytic (`PairConcrete.Data.InputsAnalyticAt`) all these
operators are real analytic, where the inner inverses exist at the base point
(`PairConcrete.Data.InnerLandauInvertible`), and `G_1` where it exists there as well.  This is the
argument of Supplement `S-prop:current-terms`(c), "the operators are real-analytic functions of
the link variables", for the global inverses of a step near the trivial configuration: they are
built from the pair by compositions and inverses which are units at the base point.  It is the
analytic counterpart of `Core/LandauOperatorsTendsto.lean`, whose proofs it follows step by step.

## Main definitions

* `CoreLean.PairConcrete.Data.InputsAnalyticAt`: the configurations, the currents, the averages
  `Q`, `Q'` and `𝖢^{(2)}` of a family of pairs are real analytic at a point.

## Main statements

* `CoreLean.PairConcrete.analyticAt_d0L_apply`, `analyticAt_ds1L_apply`,
  `analyticAt_hessLin_apply`, `analyticAt_defect1_apply`, `analyticAt_defect3_apply`: the
  operators built from the configuration alone are real analytic along real analytic families of
  configurations.
* `CoreLean.PairConcrete.Data.InputsAnalyticAt.analyticAt_g1_apply`: **`G_1` is analytic in the
  pair**, where the inverses exist at the base point; likewise `Gp`, `Rs`, `DA`, `DeltaPi`, `Gpi`,
  `Hpi`, `Delta2`, `Pcal`, `PcalT`, `Delta2pi`.

## Implementation notes

The family of pairs is `d₀.withPair (V t) (j t)`: the parameters `inN`, `log`, `𝖺` and `Ω_D`
are those of `d₀`, which need not be the pair at the base point.  The configuration, the Hessian
and the covariant derivatives are holomorphic in the links everywhere
(`SFAnalytic.hessOp_analyticAt_of_links`, `SFBounds.Dfw_analyticAt_of_links`,
`SFBounds.Dbw_analyticAt_of_links`), so only the analyticity of the configuration is asked for
them (`Config.analyticAt_comp_of_forall_analyticAt`); the averages are analytic only where the
transports are holomorphic and the loops lie in the domain of the logarithm, so their analyticity
is an input.

## References

* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`.
* Supplement `S-prop:current-terms` (a), (c).
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace PairConcrete

open SequenceOperators

/-! ### The operators of the configuration -/

section Config

variable [NeZero n] {V : E → Config N n}
  (hV : ∀ μ x, AnalyticAt ℝ
    (fun t ↦ ((V t μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) t₀)
include hV

/-- **The covariant derivative `D_U λ` is real analytic along real analytic families of
configurations** (`SFBounds.Dfw_analyticAt_of_links`). -/
theorem analyticAt_d0L_apply (a : ℂ) (lam : Form0 N n) :
    AnalyticAt ℝ (fun t ↦ D0L a (V t) lam) t₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ D0L a W lam)
    (fun _ _ hW _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦
      SFBounds.Dfw_analyticAt_of_links a (f := fun _ ↦ lam) hW (fun _ ↦ analyticAt_const) μ x) hV

/-- **The covariant divergence `D^*_U A` is real analytic along real analytic families of
configurations** (`SFBounds.Dbw_analyticAt_of_links`). -/
theorem analyticAt_ds1L_apply (a : ℂ) (A : Form1 N n) :
    AnalyticAt ℝ (fun t ↦ Ds1L a (V t) A) t₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ Ds1L a W A)
    (fun _ _ hW _ ↦ analyticAt_pi_iff.2 fun x ↦ by
      simp only [Ds1L_apply, Ds1]
      exact Finset.analyticAt_fun_sum _ fun μ _ ↦
        SFBounds.Dbw_analyticAt_of_links a (f := fun _ ↦ A μ) hW (fun _ ↦ analyticAt_const) μ x) hV

/-- **The Hessian `𝐇 = Δ(U)` is real analytic along real analytic families of configurations**
(`SFAnalytic.hessOp_analyticAt_of_links`). -/
theorem analyticAt_hessLin_apply [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {a : ℂ}
    (ha : a ≠ 0) (A : Form1 N n) : AnalyticAt ℝ (fun t ↦ hessLin a hG ha (V t) A) t₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ hessLin a hG ha W A)
    (fun _ _ hW _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦
      SFAnalytic.hessOp_analyticAt_of_links hG a hW A μ x) hV

/-- **`(λ, B) ↦ i[λ(b_-), B(b)] - i[B(b), Ad_{U(b)}λ(b_+)]` is real analytic** along real
analytic families of configurations (`SFBounds.Ad_analyticAt`). -/
theorem analyticAt_defect1_apply (lam : Form0 N n) (B : Form1 N n) :
    AnalyticAt ℝ (fun t ↦ defect1 (V t) lam B) t₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ defect1 W lam B)
    (fun W X₀ hW _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ by
      change AnalyticAt ℂ (fun X ↦ Complex.I • brk (lam x) (B μ x) -
        Complex.I • brk (B μ x) (Ad (W X μ x) (lam (x + unit n μ)))) X₀
      have hAd := SFBounds.Ad_analyticAt (hW μ x)
        (analyticAt_const (v := lam (x + unit n μ)))
      exact analyticAt_const.sub ((analyticAt_const.fun_mul hAd).fun_sub
        (hAd.fun_mul analyticAt_const)).fun_const_smul) hV

/-- **`(λ, λ') ↦ -i[λ(b_-), (D_U λ')(b)]` is real analytic** along real analytic families of
configurations. -/
theorem analyticAt_defect3_apply (a : ℂ) (lam lam' : Form0 N n) :
    AnalyticAt ℝ (fun t ↦ defect3 a (V t) lam lam') t₀ :=
  Config.analyticAt_comp_of_forall_analyticAt (F := fun W ↦ defect3 a W lam lam')
    (fun W X₀ hW _ ↦ analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ by
      change AnalyticAt ℂ (fun X ↦ -(Complex.I • brk (lam x) (D0 a (W X) lam' μ x))) X₀
      have hD := SFBounds.Dfw_analyticAt_of_links a (f := fun _ ↦ lam') hW
        (fun _ ↦ analyticAt_const) μ x
      exact ((analyticAt_const.fun_mul hD).fun_sub (hD.fun_mul analyticAt_const)
        ).fun_const_smul.neg) hV

end Config

namespace Data

open Lattices SequenceAverages CompressedInverse ConcretePairing SequenceIndex

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-- **The inputs of the operators of a family of pairs are real analytic** at `t₀` (Core
`def:landau-operators`): the values of the configurations `V t`, the currents `j t`, the averages
`Q(V t)`, `Q'(V t)` and the quadratic parts `𝖢^{(2)}(V t)` of the averages (with the group mean
and the logarithm of `d₀`) are real analytic in `t` at `t₀`.  The other operators of the pairs
`d₀.withPair (V t) (j t)` are holomorphic in the configuration. -/
structure InputsAnalyticAt (d₀ : Data S N) (V : E → Config N (SequenceAverages.N0 S))
    (j : E → Form1 N (SequenceAverages.N0 S)) (t₀ : E) : Prop where
  /-- The values of the configurations are analytic. -/
  analyticAt_config : ∀ μ x, AnalyticAt ℝ
    (fun t ↦ ((V t μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) t₀
  /-- The currents are analytic. -/
  analyticAt_current : AnalyticAt ℝ j t₀
  /-- The averages `Q` are analytic. -/
  analyticAt_qseq : ∀ A, AnalyticAt ℝ (fun t ↦ Qseq S d₀.inN d₀.log (V t) A) t₀
  /-- The averages `Q'` of the `0`-forms are analytic. -/
  analyticAt_qpseq : ∀ lam, AnalyticAt ℝ (fun t ↦ Qpseq S d₀.inN d₀.log (V t) lam) t₀
  /-- The quadratic parts `𝖢^{(2)}` of the averages are analytic. -/
  analyticAt_c2 : ∀ A B, AnalyticAt ℝ (fun t ↦ C2 S d₀.inN d₀.log (V t) A B) t₀

namespace InputsAnalyticAt

variable {d₀ : Data S N} {V : E → Config N (SequenceAverages.N0 S)}
  {j : E → Form1 N (SequenceAverages.N0 S)}
  (h : InputsAnalyticAt d₀ V j t₀) (hin : (d₀.withPair (V t₀) (j t₀)).InnerLandauInvertible hG)
include h

omit [NeZero N] in
/-- **`Q^*` is analytic in the pair**: the transpose of the analytic `Q` for the pairings. -/
theorem analyticAt_qseqStar_apply (μ : LBond S → Mat) :
    AnalyticAt ℝ (fun t ↦ QseqStar S d₀.inN d₀.log (V t) μ) t₀ :=
  analyticAt_transpose_apply _ _ _ h.analyticAt_qseq μ

omit [NeZero N] in
/-- **`Q'^*` is analytic in the pair**: the transpose of the analytic `Q'` for the pairings. -/
theorem analyticAt_qpseqStar_apply (μ : BPt S → Mat) :
    AnalyticAt ℝ (fun t ↦ QpseqStar S d₀.inN d₀.log (V t) μ) t₀ :=
  analyticAt_transpose_apply _ _ _ h.analyticAt_qpseq μ

omit [NeZero N] in
/-- **`Δ'_𝖺 = D^*D + Q'^*𝖺Q'` is analytic in the pair.** -/
theorem analyticAt_deltaP_apply (lam : F0) :
    AnalyticAt ℝ (fun t ↦ DeltaP S d₀.inN d₀.log (V t) d₀.aa lam) t₀ := by
  simp only [DeltaP, constraintOp0, LinearMap.add_apply, LinearMap.comp_apply]
  refine (AnalyticAt.linearMap_apply_apply (analyticAt_ds1L_apply h.analyticAt_config _)
    (analyticAt_d0L_apply h.analyticAt_config _ lam)).add ?_
  exact .linearMap_apply_apply h.analyticAt_qpseqStar_apply <|
    .linearMap_apply_apply (fun _ ↦ analyticAt_const) (h.analyticAt_qpseq lam)

include hin

/-- **`G' = (Δ'_𝖺)⁻¹` is analytic in the pair**, where `Δ'_𝖺` is invertible at the base point. -/
theorem analyticAt_gp_apply (lam : F0) :
    AnalyticAt ℝ (fun t ↦ Gp S hG d₀.inN d₀.log (V t) d₀.aa d₀.ΩD lam) t₀ :=
  analyticAt_cinv_apply _ h.analyticAt_deltaP_apply hin.isUnit_deltaP lam

/-- **`R = I - P` is analytic in the pair**, where `G'` and `(Q'G'²Q'^*)⁻¹` exist at the base
point. -/
theorem analyticAt_rs_apply (lam : F0) :
    AnalyticAt ℝ (fun t ↦ Rs S hG d₀.inN d₀.log (V t) d₀.aa d₀.ΩD lam) t₀ :=
  analyticAt_rop_apply _ _ (h.analyticAt_gp_apply hG hin) h.analyticAt_qpseq
    h.analyticAt_qpseqStar_apply hin.isUnit_mop lam

/-- **`Δ_𝖺 = 𝐇 + DRD^* + Q^*𝖺Q` is analytic in the pair.** -/
theorem analyticAt_dA_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ DA S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [DA, DeltaA, constraintOp, LinearMap.add_apply, LinearMap.comp_apply, withPair_inN,
    withPair_log, withPair_U, withPair_aa, withPair_ΩD]
  refine ((analyticAt_hessLin_apply h.analyticAt_config hG _ A).add ?_).add ?_
  · exact .linearMap_apply_apply (analyticAt_d0L_apply h.analyticAt_config _) <|
      .linearMap_apply_apply (h.analyticAt_rs_apply hG hin)
        (analyticAt_ds1L_apply h.analyticAt_config _ A)
  · exact .linearMap_apply_apply h.analyticAt_qseqStar_apply <|
      .linearMap_apply_apply (fun _ ↦ analyticAt_const) (h.analyticAt_qseq A)

/-- **`λ_A = G'RD^*A` is analytic in the pair.** -/
theorem analyticAt_lamL_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ lamL S hG (d₀.withPair (V t) (j t)) A) t₀ :=
  .linearMap_apply_apply (h.analyticAt_gp_apply hG hin) <|
    .linearMap_apply_apply (h.analyticAt_rs_apply hG hin)
      (analyticAt_ds1L_apply h.analyticAt_config _ A)

/-- **The gauge defect `X(A, B)` is analytic in the pair.** -/
theorem analyticAt_gaugeDefect_apply (A B : F1) :
    AnalyticAt ℝ (fun t ↦ gaugeDefect S hG (d₀.withPair (V t) (j t)) A B) t₀ := by
  simp only [gaugeDefect, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    withPair_U]
  exact (AnalyticAt.linearMap_apply_apply₂ (fun lam B' ↦ analyticAt_defect1_apply
      h.analyticAt_config lam B') (h.analyticAt_lamL_apply hG hin A) analyticAt_const).add
    (AnalyticAt.linearMap_apply_apply₂ (fun lam lam' ↦ analyticAt_defect3_apply
      h.analyticAt_config _ lam lam') (h.analyticAt_lamL_apply hG hin A)
      (h.analyticAt_lamL_apply hG hin B))

/-- **`Δ'_π` is analytic in the pair.** -/
theorem analyticAt_deltaPi_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ DeltaPi S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [DeltaPi]
  refine analyticAt_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [betaPi, LinearMap.compr₂_apply, LinearMap.BilinForm.flip_apply, withPair_J]
  exact AnalyticAt.linearMap_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ analyticAt_const) (h.analyticAt_gaugeDefect_apply hG hin A B) h.analyticAt_current

/-- **`Δ_𝖺 - Δ'_π` is analytic in the pair.** -/
theorem analyticAt_dA_sub_deltaPi_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ (DA S hG (d₀.withPair (V t) (j t)) -
      DeltaPi S hG (d₀.withPair (V t) (j t))) A) t₀ := by
  simp only [LinearMap.sub_apply]
  exact (h.analyticAt_dA_apply hG hin A).sub (h.analyticAt_deltaPi_apply hG hin A)

/-- **`G_π = (Δ_𝖺 - Δ'_π)⁻¹` is analytic in the pair**, where the inner inverses exist at the base
point. -/
theorem analyticAt_gpi_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ Gpi S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [Gpi, withPair_ΩD]
  exact analyticAt_cinv_apply _ (h.analyticAt_dA_sub_deltaPi_apply hG hin)
    hin.isUnit_dA_sub_deltaPi A

/-- **`H = G_π Q^*(Q G_π Q^*)⁻¹` is analytic in the pair**, where the inner inverses exist at the
base point. -/
theorem analyticAt_hpi_apply (μ : LBond S → Mat) :
    AnalyticAt ℝ (fun t ↦ Hpi S hG (d₀.withPair (V t) (j t)) μ) t₀ := by
  simp only [Hpi, withPair_inN, withPair_log, withPair_U]
  exact analyticAt_hop_apply _ (h.analyticAt_gpi_apply hG hin) h.analyticAt_qseq
    h.analyticAt_qseqStar_apply hin.isUnit_qseq_gpi_qseqStar μ

/-- **`Δ^{(2)}` is analytic in the pair**, where the inner inverses exist at the base point. -/
theorem analyticAt_delta2_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ Delta2 S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [Delta2]
  refine analyticAt_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [beta2, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.flip_apply, withPair_inN, withPair_log, withPair_U, withPair_J]
  exact AnalyticAt.linearMap_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ analyticAt_const) ((AnalyticAt.linearMap_apply_apply
      (f := fun t ↦ Hpi S hG (d₀.withPair (V t) (j t))) (h.analyticAt_hpi_apply hG hin)
        (h.analyticAt_c2 A B)).fun_const_smul (c := (2 : ℂ))) h.analyticAt_current

/-- **`𝒫 = I - DG'RD^*` is analytic in the pair**, where the inner inverses exist at the base
point. -/
theorem analyticAt_pcal_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ Pcal S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [Pcal, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, withPair_U]
  exact analyticAt_const.sub (.linearMap_apply_apply (analyticAt_d0L_apply h.analyticAt_config _)
    (h.analyticAt_lamL_apply hG hin A))

/-- **`𝒫^T = I - DRG'D^*` is analytic in the pair**, where the inner inverses exist at the base
point. -/
theorem analyticAt_pcalT_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ PcalT S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [PcalT, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply,
    withPair_inN, withPair_log, withPair_U, withPair_aa, withPair_ΩD]
  exact analyticAt_const.sub <| .linearMap_apply_apply
    (analyticAt_d0L_apply h.analyticAt_config _) <|
      .linearMap_apply_apply (h.analyticAt_rs_apply hG hin) <|
        .linearMap_apply_apply (h.analyticAt_gp_apply hG hin)
          (analyticAt_ds1L_apply h.analyticAt_config _ A)

/-- **`Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫` is analytic in the pair**, where the inner inverses exist at the
base point. -/
theorem analyticAt_delta2pi_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ Delta2pi S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [Delta2pi, LinearMap.comp_apply]
  exact .linearMap_apply_apply (h.analyticAt_pcalT_apply hG hin) <|
    .linearMap_apply_apply (h.analyticAt_delta2_apply hG hin) (h.analyticAt_pcal_apply hG hin A)

/-- **`G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is analytic in the pair**, where the inner inverses exist
at the base point. -/
theorem analyticAt_dA_sub_deltaPi_sub_delta2pi_apply (A : F1) :
    AnalyticAt ℝ (fun t ↦ (DA S hG (d₀.withPair (V t) (j t)) -
      DeltaPi S hG (d₀.withPair (V t) (j t)) - Delta2pi S hG (d₀.withPair (V t) (j t))) A) t₀ := by
  simp only [LinearMap.sub_apply]
  exact ((h.analyticAt_dA_apply hG hin A).sub (h.analyticAt_deltaPi_apply hG hin A)).sub
    (h.analyticAt_delta2pi_apply hG hin A)

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` is analytic in the pair** (Supplement
`S-prop:current-terms`(c)), where the inner inverses and `G_1` exist at the base point. -/
theorem analyticAt_g1_apply
    (hG1 : (d₀.withPair (V t₀) (j t₀)).LandauInvertible hG) (A : F1) :
    AnalyticAt ℝ (fun t ↦ G1 S hG (d₀.withPair (V t) (j t)) A) t₀ := by
  simp only [G1, withPair_ΩD]
  exact analyticAt_cinv_apply _ (h.analyticAt_dA_sub_deltaPi_sub_delta2pi_apply hG hin)
    hG1.isUnit_G1 A

end InputsAnalyticAt

end Data

end PairConcrete

end CoreLean
