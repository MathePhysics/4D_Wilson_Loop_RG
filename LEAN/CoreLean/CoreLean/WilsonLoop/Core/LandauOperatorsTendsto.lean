module

public import CoreLean.WilsonLoop.Core.CompressedInverseTendsto
public import CoreLean.WilsonLoop.Core.HessianContinuous
public import CoreLean.WilsonLoop.Core.LevelOperatorsNearOne
public import CoreLean.WilsonLoop.Core.StepOperators

/-!
# The operators of Core `def:landau-operators` converge with the pair

Core `def:landau-operators` builds the operators of a pair `(U, J)` from the configuration and the
current: the covariant derivatives `D`, `D^*`, the Hessian `𝐇 = Δ(U)`, the averages `Q`, `Q'` and
their transposes, the quadratic part `𝖢^{(2)}` of the averages, and the inner inverses
`G' = (Δ'_𝖺)⁻¹`, `(Q'G'²Q'^*)⁻¹`, `G_π = (Δ_𝖺 - Δ'_π)⁻¹` and `(Q G_π Q^*)⁻¹`; then the outer ones
`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` and `(Q G_1 Q^*)⁻¹` of (iv).  This file shows that along a family
of pairs whose inputs converge (`PairConcrete.Data.InputsTendsto`) all these operators converge,
as soon as the inner inverses exist at the limit (`PairConcrete.Data.InnerLandauInvertible`); and
that the outer inverses then exist along the family where they exist at the limit
(`PairConcrete.Data.InputsTendsto.eventually_landauInvertible`).  This is the argument of
Supplement `S-prop:current-terms`(a), (c) for the invertibility of the operators of a step near the
trivial configuration: they are built from the pair by compositions and inverses which are units at
the limit, so they converge, and invertibility is an open condition.

At a pair with the current `J = 0` the corrections `Δ'_π` and `Δ^{(2)}` vanish
(`Data.deltaPi_eq_zero`, `Data.delta2_eq_zero`), so that the inverses of the pair are those of
`Δ_𝖺` alone (`Data.innerLandauInvertible_iff_of_J_eq_zero`,
`Data.landauInvertible_iff_of_J_eq_zero`).

## Main definitions

* `CoreLean.PairConcrete.Data.withPair`: the pair `(U, J)` with the parameters of a pair.
* `CoreLean.PairConcrete.Data.InputsTendsto`: the configurations, the currents, the averages `Q`,
  `Q'` and `𝖢^{(2)}` of a family of pairs converge to those of a pair.
* `CoreLean.PairConcrete.Data.InnerLandauInvertible`: the inner inverses of Core
  `def:landau-operators` exist at a pair.

## Main statements

* `CoreLean.PairConcrete.Data.InputsTendsto.tendsto_g1_apply`: **`G_1` converges with the pair**,
  where the inverses exist at the limit; likewise `Gp`, `Rs`, `DA`, `DeltaPi`, `Gpi`, `Hpi`,
  `Delta2pi`.
* `CoreLean.PairConcrete.Data.InputsTendsto.eventually_landauInvertible`: **the inverses of Core
  `def:landau-operators`(iv) exist along a converging family of pairs** where they exist at the
  limit, with the inner inverses.
* `CoreLean.PairConcrete.Data.InputsTendsto.eventually_innerLandauInvertible`: so do the inner
  inverses.
* `CoreLean.PairConcrete.Data.landauInvertible_iff_of_J_eq_zero`,
  `CoreLean.PairConcrete.Data.innerLandauInvertible_iff_of_J_eq_zero`: at the current `0` the
  inverses are those of `Δ_𝖺`.

## Implementation notes

The family of pairs is `d₀.withPair (V i) (j i)`: the parameters `inN`, `log`, `𝖺` and `Ω_D`
are those of the limit `d₀`.  The configuration, the Hessian and the covariant derivatives are
continuous in the configuration everywhere (`continuous_hessOp`, `continuous_D0L_apply`,
`continuous_ds1L_apply`), so only the convergence of the configuration is asked for them; the
averages are continuous only where the transports are means and the loops lie in the domain of
the logarithm, so their convergence is an input.

In the names of the theorems the operators of upstream are written in lower camel case, as Mathlib
does for definitions: `tendsto_deltaPi_apply` is about `DeltaPi`, `tendsto_dA_apply` about `DA`.

## References

* Core `def:operators`, `def:landau-operators`, `thm:landau-operators`.
* Supplement `S-prop:current-terms` (a), (c).
-/

@[expose] public section

open Filter Topology

noncomputable section

variable {ι : Type*} {l : Filter ι}

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace SequenceOperators

/-- **The covariant divergence `D^*_U A` is continuous in the configuration.** -/
theorem continuous_ds1L_apply [NeZero n] (a : ℂ) (A : Form1 N n) :
    Continuous fun U : Config N n ↦ Ds1L a U A := by
  refine continuous_pi fun x ↦ ?_
  change Continuous fun U : Config N n ↦ ∑ μ, Dbw a U μ (A μ) x
  exact continuous_finsetSum _ fun μ _ ↦ continuous_Dbw_apply a continuous_id continuous_const μ x

end SequenceOperators

namespace PairConcrete

open SequenceOperators

/-- **`(λ, B) ↦ i[λ(b_-), B(b)] - i[B(b), Ad_{U(b)}λ(b_+)]` is continuous in the configuration.** -/
theorem continuous_defect1_apply [NeZero n] (lam : Form0 N n) (B : Form1 N n) :
    Continuous fun U : Config N n ↦ defect1 U lam B := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  have hU : Continuous fun U : Config N n ↦ U μ x := continuous_apply_apply μ x
  change Continuous fun U : Config N n ↦ Complex.I • brk (lam x) (B μ x) -
    Complex.I • brk (B μ x) (Ad (U μ x) (lam (x + unit n μ)))
  unfold brk
  fun_prop

/-- **`(λ, λ') ↦ -i[λ(b_-), (D_U λ')(b)]` is continuous in the configuration.** -/
theorem continuous_defect3_apply [NeZero n] (a : ℂ) (lam lam' : Form0 N n) :
    Continuous fun U : Config N n ↦ defect3 a U lam lam' := by
  refine continuous_pi fun μ ↦ continuous_pi fun x ↦ ?_
  have hD : Continuous fun U : Config N n ↦ D0 a U lam' μ x :=
    (continuous_apply_apply μ x).comp (continuous_D0L_apply a lam')
  change Continuous fun U : Config N n ↦ -(Complex.I • brk (lam x) (D0 a U lam' μ x))
  unfold brk
  fun_prop

namespace Data

open Lattices SequenceAverages CompressedInverse ConcretePairing SequenceIndex

variable {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "F0" => Form0 N (SequenceAverages.N0 S)
local notation "F1" => Form1 N (SequenceAverages.N0 S)

/-! ### The pair at another configuration and current -/

section WithPair

omit [NeZero N]

/-- **The pair `(U, J)` with the parameters of `d`**: the data `d` with the configuration `U` and
the current `J`; the group mean, the logarithm, `𝖺` and `Ω_D` are those of `d`. -/
def withPair (d : Data S N) (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) : Data S N :=
  { d with U := U, J := J }

variable (d : Data S N) (U : Config N (SequenceAverages.N0 S)) (J : Form1 N (SequenceAverages.N0 S))

@[simp] theorem withPair_inN : (d.withPair U J).inN = d.inN := rfl
@[simp] theorem withPair_log : (d.withPair U J).log = d.log := rfl
@[simp] theorem withPair_U : (d.withPair U J).U = U := rfl
@[simp] theorem withPair_J : (d.withPair U J).J = J := rfl
@[simp] theorem withPair_aa : (d.withPair U J).aa = d.aa := rfl
@[simp] theorem withPair_ΩD : (d.withPair U J).ΩD = d.ΩD := rfl

@[simp] theorem withPair_self : d.withPair d.U d.J = d := rfl

end WithPair

/-- **The inputs of the operators of a family of pairs converge** to those of the pair `d₀`
(Core `def:landau-operators`): along the filter `l`, the configurations `V i` converge to `d₀.U`,
the currents `j i` to `d₀.J`, and the averages `Q(V i)`, `Q'(V i)` and the quadratic parts
`𝖢^{(2)}(V i)` of the averages (with the group mean and the logarithm of `d₀`) converge pointwise
to those at `d₀.U`.  The other operators of the pairs `d₀.withPair (V i) (j i)` are continuous in
the configuration. -/
structure InputsTendsto (l : Filter ι) (d₀ : Data S N) (V : ι → Config N (SequenceAverages.N0 S))
    (j : ι → Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- The configurations converge. -/
  tendsto_config : Tendsto V l (𝓝 d₀.U)
  /-- The currents converge. -/
  tendsto_current : Tendsto j l (𝓝 d₀.J)
  /-- The averages `Q` converge pointwise. -/
  tendsto_qseq : ∀ A, Tendsto (fun i ↦ Qseq S d₀.inN d₀.log (V i) A) l
    (𝓝 (Qseq S d₀.inN d₀.log d₀.U A))
  /-- The averages `Q'` of the `0`-forms converge pointwise. -/
  tendsto_qpseq : ∀ lam, Tendsto (fun i ↦ Qpseq S d₀.inN d₀.log (V i) lam) l
    (𝓝 (Qpseq S d₀.inN d₀.log d₀.U lam))
  /-- The quadratic parts `𝖢^{(2)}` of the averages converge pointwise. -/
  tendsto_c2 : ∀ A B, Tendsto (fun i ↦ C2 S d₀.inN d₀.log (V i) A B) l
    (𝓝 (C2 S d₀.inN d₀.log d₀.U A B))

/-- **The inner inverses of Core `def:landau-operators` exist at the pair**: the compressed
`Δ'_𝖺 = D^*D + Q'^*𝖺Q'` (whose compressed inverse is `G'`, `def:operators`(ii)), the compressed
`Q'G'²Q'^*` (whose inverse enters `P` and `R = I - P`, `def:operators`(iii)), the compressed
`Δ_𝖺 - Δ'_π` (whose compressed inverse is `G_π`, `def:landau-operators`(ii)) and the compressed
`Q G_π Q^*` (whose inverse enters `H`, `def:landau-operators`(iii)) are invertible.  Together with
`Data.LandauInvertible`, these are all the inverses of the operators `G_1`, `H_1` of the pair. -/
structure InnerLandauInvertible (d : Data S N) : Prop where
  /-- The compressed `Δ'_𝖺` is invertible. -/
  isUnit_deltaP : IsUnit (ckern (piF0 hG d.ΩD) (DeltaP S d.inN d.log d.U d.aa))
  /-- The compressed `Q'G'²Q'^*` is invertible. -/
  isUnit_mop : IsUnit (ckern (piFun hG (BPt S))
    (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD) (Qpseq S d.inN d.log d.U)
      (QpseqStar S d.inN d.log d.U)))
  /-- The compressed `Δ_𝖺 - Δ'_π` is invertible. -/
  isUnit_dA_sub_deltaPi : IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d - DeltaPi S hG d))
  /-- The compressed `Q G_π Q^*` is invertible. -/
  isUnit_qseq_gpi_qseqStar : IsUnit (ckern (piFun hG (LBond S))
    (Qseq S d.inN d.log d.U ∘ₗ Gpi S hG d ∘ₗ QseqStar S d.inN d.log d.U))

/-! ### The operators converge with the pair -/

namespace InputsTendsto

variable {d₀ : Data S N} {V : ι → Config N (SequenceAverages.N0 S)}
  {j : ι → Form1 N (SequenceAverages.N0 S)}
  (h : InputsTendsto l d₀ V j) (hin : d₀.InnerLandauInvertible hG)
include h

omit [NeZero N] in
theorem tendsto_d0L_apply (lam : F0) :
    Tendsto (fun i ↦ D0L (aC S) (V i) lam) l (𝓝 (D0L (aC S) d₀.U lam)) :=
  ((continuous_D0L_apply _ lam).tendsto _).comp h.tendsto_config

omit [NeZero N] in
theorem tendsto_ds1L_apply (A : F1) :
    Tendsto (fun i ↦ Ds1L (aC S) (V i) A) l (𝓝 (Ds1L (aC S) d₀.U A)) :=
  ((continuous_ds1L_apply _ A).tendsto _).comp h.tendsto_config

theorem tendsto_hessLin_apply (A : F1) :
    Tendsto (fun i ↦ hessLin (aC S) hG (aC_ne S) (V i) A) l
      (𝓝 (hessLin (aC S) hG (aC_ne S) d₀.U A)) :=
  ((continuous_hessOp _ hG continuous_id A).tendsto _).comp h.tendsto_config

omit [NeZero N] in
theorem tendsto_qseqStar_apply (μ : LBond S → Mat) :
    Tendsto (fun i ↦ QseqStar S d₀.inN d₀.log (V i) μ) l
      (𝓝 (QseqStar S d₀.inN d₀.log d₀.U μ)) :=
  tendsto_transpose_apply _ _ _ h.tendsto_qseq μ

omit [NeZero N] in
theorem tendsto_qpseqStar_apply (μ : BPt S → Mat) :
    Tendsto (fun i ↦ QpseqStar S d₀.inN d₀.log (V i) μ) l
      (𝓝 (QpseqStar S d₀.inN d₀.log d₀.U μ)) :=
  tendsto_transpose_apply _ _ _ h.tendsto_qpseq μ

omit [NeZero N] in
/-- **`Δ'_𝖺 = D^*D + Q'^*𝖺Q'` converges with the pair.** -/
theorem tendsto_deltaP_apply (lam : F0) :
    Tendsto (fun i ↦ DeltaP S d₀.inN d₀.log (V i) d₀.aa lam) l
      (𝓝 (DeltaP S d₀.inN d₀.log d₀.U d₀.aa lam)) := by
  simp only [DeltaP, constraintOp0, LinearMap.add_apply, LinearMap.comp_apply]
  refine (LinearMap.tendsto_apply_apply h.tendsto_ds1L_apply (h.tendsto_d0L_apply lam)).add ?_
  refine LinearMap.tendsto_apply_apply h.tendsto_qpseqStar_apply ?_
  exact ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (h.tendsto_qpseq lam)

include hin

/-- **`G' = (Δ'_𝖺)⁻¹` converges with the pair**, where `Δ'_𝖺` is invertible at the limit. -/
theorem tendsto_gp_apply (lam : F0) :
    Tendsto (fun i ↦ Gp S hG d₀.inN d₀.log (V i) d₀.aa d₀.ΩD lam) l
      (𝓝 (Gp S hG d₀.inN d₀.log d₀.U d₀.aa d₀.ΩD lam)) :=
  tendsto_cinv_apply _ h.tendsto_deltaP_apply hin.isUnit_deltaP lam

/-- **`R = I - P` converges with the pair**, where `G'` and `(Q'G'²Q'^*)⁻¹` exist at the limit. -/
theorem tendsto_rs_apply (lam : F0) :
    Tendsto (fun i ↦ Rs S hG d₀.inN d₀.log (V i) d₀.aa d₀.ΩD lam) l
      (𝓝 (Rs S hG d₀.inN d₀.log d₀.U d₀.aa d₀.ΩD lam)) :=
  tendsto_rop_apply _ _ (h.tendsto_gp_apply hG hin) h.tendsto_qpseq h.tendsto_qpseqStar_apply
    hin.isUnit_mop lam

/-- **`Δ_𝖺 = 𝐇 + DRD^* + Q^*𝖺Q` converges with the pair.** -/
theorem tendsto_dA_apply (A : F1) :
    Tendsto (fun i ↦ DA S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (DA S hG d₀ A)) := by
  simp only [DA, DeltaA, constraintOp, LinearMap.add_apply, LinearMap.comp_apply, withPair_inN,
    withPair_log, withPair_U, withPair_aa, withPair_ΩD]
  refine ((h.tendsto_hessLin_apply hG A).add ?_).add ?_
  · exact LinearMap.tendsto_apply_apply h.tendsto_d0L_apply <|
      LinearMap.tendsto_apply_apply (h.tendsto_rs_apply hG hin) (h.tendsto_ds1L_apply A)
  · exact LinearMap.tendsto_apply_apply h.tendsto_qseqStar_apply <|
      ((LinearMap.continuous_of_finiteDimensional _).tendsto _).comp (h.tendsto_qseq A)

/-- **`λ_A = G'RD^*A` converges with the pair.** -/
theorem tendsto_lamL_apply (A : F1) :
    Tendsto (fun i ↦ lamL S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (lamL S hG d₀ A)) :=
  LinearMap.tendsto_apply_apply (h.tendsto_gp_apply hG hin) <|
    LinearMap.tendsto_apply_apply (h.tendsto_rs_apply hG hin) (h.tendsto_ds1L_apply A)

/-- **The gauge defect `X(A, B)` converges with the pair.** -/
theorem tendsto_gaugeDefect_apply (A B : F1) :
    Tendsto (fun i ↦ gaugeDefect S hG (d₀.withPair (V i) (j i)) A B) l
      (𝓝 (gaugeDefect S hG d₀ A B)) := by
  simp only [gaugeDefect, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply,
    withPair_U]
  refine (LinearMap.tendsto_apply_apply₂ (fun lam B ↦ ?_) (h.tendsto_lamL_apply hG hin A)
    tendsto_const_nhds).add (LinearMap.tendsto_apply_apply₂ (fun lam lam' ↦ ?_)
      (h.tendsto_lamL_apply hG hin A) (h.tendsto_lamL_apply hG hin B))
  · exact ((continuous_defect1_apply lam B).tendsto _).comp h.tendsto_config
  · exact ((continuous_defect3_apply _ lam lam').tendsto _).comp h.tendsto_config

/-- **`Δ'_π` converges with the pair.** -/
theorem tendsto_deltaPi_apply (A : F1) :
    Tendsto (fun i ↦ DeltaPi S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (DeltaPi S hG d₀ A)) := by
  simp only [DeltaPi]
  refine tendsto_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [betaPi, LinearMap.compr₂_apply, LinearMap.BilinForm.flip_apply, withPair_J]
  exact LinearMap.tendsto_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ tendsto_const_nhds) (h.tendsto_gaugeDefect_apply hG hin A B) h.tendsto_current

/-- **`Δ_𝖺 - Δ'_π` converges with the pair.** -/
theorem tendsto_dA_sub_deltaPi_apply (A : F1) :
    Tendsto (fun i ↦ (DA S hG (d₀.withPair (V i) (j i)) -
      DeltaPi S hG (d₀.withPair (V i) (j i))) A) l (𝓝 ((DA S hG d₀ - DeltaPi S hG d₀) A)) := by
  simp only [LinearMap.sub_apply]
  exact (h.tendsto_dA_apply hG hin A).sub (h.tendsto_deltaPi_apply hG hin A)

/-- **`G_π = (Δ_𝖺 - Δ'_π)⁻¹` converges with the pair**, where the inner inverses exist at the
limit. -/
theorem tendsto_gpi_apply (A : F1) :
    Tendsto (fun i ↦ Gpi S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (Gpi S hG d₀ A)) := by
  simp only [Gpi, withPair_ΩD]
  exact tendsto_cinv_apply _ (h.tendsto_dA_sub_deltaPi_apply hG hin) hin.isUnit_dA_sub_deltaPi A

/-- **`H = G_π Q^*(Q G_π Q^*)⁻¹` converges with the pair**, where the inner inverses exist at the
limit. -/
theorem tendsto_hpi_apply (μ : LBond S → Mat) :
    Tendsto (fun i ↦ Hpi S hG (d₀.withPair (V i) (j i)) μ) l (𝓝 (Hpi S hG d₀ μ)) := by
  simp only [Hpi, withPair_inN, withPair_log, withPair_U]
  exact tendsto_hop_apply _ (h.tendsto_gpi_apply hG hin) h.tendsto_qseq h.tendsto_qseqStar_apply
    hin.isUnit_qseq_gpi_qseqStar μ

/-- **`Δ^{(2)}` converges with the pair**, where the inner inverses exist at the limit. -/
theorem tendsto_delta2_apply (A : F1) :
    Tendsto (fun i ↦ Delta2 S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (Delta2 S hG d₀ A)) := by
  simp only [Delta2]
  refine tendsto_symOp_apply _ _ (fun A B ↦ ?_) A
  simp only [beta2, LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.flip_apply, withPair_inN, withPair_log, withPair_U, withPair_J]
  exact LinearMap.tendsto_apply_apply₂ (β := fun _ ↦ pairForm1 (aC S))
    (fun _ _ ↦ tendsto_const_nhds) ((LinearMap.tendsto_apply_apply
      (T := fun i ↦ Hpi S hG (d₀.withPair (V i) (j i))) (h.tendsto_hpi_apply hG hin)
        (h.tendsto_c2 A B)).const_smul (2 : ℂ)) h.tendsto_current

/-- **`𝒫 = I - DG'RD^*` converges with the pair**, where the inner inverses exist at the
limit. -/
theorem tendsto_pcal_apply (A : F1) :
    Tendsto (fun i ↦ Pcal S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (Pcal S hG d₀ A)) := by
  simp only [Pcal, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, withPair_U]
  exact tendsto_const_nhds.sub
    (LinearMap.tendsto_apply_apply h.tendsto_d0L_apply (h.tendsto_lamL_apply hG hin A))

/-- **`𝒫^T = I - DRG'D^*` converges with the pair**, where the inner inverses exist at the
limit. -/
theorem tendsto_pcalT_apply (A : F1) :
    Tendsto (fun i ↦ PcalT S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (PcalT S hG d₀ A)) := by
  simp only [PcalT, LinearMap.sub_apply, one_apply_eq_self, LinearMap.comp_apply, withPair_inN,
    withPair_log, withPair_U, withPair_aa, withPair_ΩD]
  exact tendsto_const_nhds.sub <| LinearMap.tendsto_apply_apply h.tendsto_d0L_apply <|
    LinearMap.tendsto_apply_apply (h.tendsto_rs_apply hG hin) <|
      LinearMap.tendsto_apply_apply (h.tendsto_gp_apply hG hin) (h.tendsto_ds1L_apply A)

/-- **`Δ^{(2)}_π = 𝒫^T Δ^{(2)} 𝒫` converges with the pair**, where the inner inverses exist at
the limit. -/
theorem tendsto_delta2pi_apply (A : F1) :
    Tendsto (fun i ↦ Delta2pi S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (Delta2pi S hG d₀ A)) := by
  simp only [Delta2pi, LinearMap.comp_apply]
  exact LinearMap.tendsto_apply_apply (h.tendsto_pcalT_apply hG hin) <|
    LinearMap.tendsto_apply_apply (h.tendsto_delta2_apply hG hin) (h.tendsto_pcal_apply hG hin A)

/-- **`G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` converges with the pair**, where the inner inverses exist
at the limit. -/
theorem tendsto_dA_sub_deltaPi_sub_delta2pi_apply (A : F1) :
    Tendsto (fun i ↦ (DA S hG (d₀.withPair (V i) (j i)) - DeltaPi S hG (d₀.withPair (V i) (j i)) -
      Delta2pi S hG (d₀.withPair (V i) (j i))) A) l
      (𝓝 ((DA S hG d₀ - DeltaPi S hG d₀ - Delta2pi S hG d₀) A)) := by
  simp only [LinearMap.sub_apply]
  exact ((h.tendsto_dA_apply hG hin A).sub (h.tendsto_deltaPi_apply hG hin A)).sub
    (h.tendsto_delta2pi_apply hG hin A)

/-- **`G_1 = (Δ_𝖺 - Δ'_π - Δ^{(2)}_π)⁻¹` converges with the pair**, where the inner inverses and
`G_1` exist at the limit. -/
theorem tendsto_g1_apply
    (hG1 : IsUnit (ckern (piF1 hG d₀.ΩD) (DA S hG d₀ - DeltaPi S hG d₀ - Delta2pi S hG d₀)))
    (A : F1) :
    Tendsto (fun i ↦ G1 S hG (d₀.withPair (V i) (j i)) A) l (𝓝 (G1 S hG d₀ A)) := by
  simp only [G1, withPair_ΩD]
  exact tendsto_cinv_apply _ (h.tendsto_dA_sub_deltaPi_sub_delta2pi_apply hG hin) hG1 A

/-- **The inverses of Core `def:landau-operators`(iv) exist along a converging family of pairs**
(Supplement `S-prop:current-terms`(a), (c)): if the inputs of the pairs converge to those of `d₀`
and all the inverses of the operators of `d₀` exist, then the compressed
`Δ_𝖺 - Δ'_π - Δ^{(2)}_π` and `Q G_1 Q^*` of the pairs are invertible along the filter.  They
converge to those of `d₀` (`tendsto_dA_sub_deltaPi_sub_delta2pi_apply`, `tendsto_g1_apply`), and
invertibility is an open condition (`CompressedInverse.eventually_isUnit_ckern`). -/
theorem eventually_landauInvertible (hout : d₀.LandauInvertible hG) :
    ∀ᶠ i in l, (d₀.withPair (V i) (j i)).LandauInvertible hG := by
  have hQ (μ : LBond S → Mat) : Tendsto (fun i ↦ (Qseq S d₀.inN d₀.log (V i) ∘ₗ
      G1 S hG (d₀.withPair (V i) (j i)) ∘ₗ QseqStar S d₀.inN d₀.log (V i)) μ) l
      (𝓝 ((Qseq S d₀.inN d₀.log d₀.U ∘ₗ G1 S hG d₀ ∘ₗ QseqStar S d₀.inN d₀.log d₀.U) μ)) :=
    LinearMap.tendsto_apply_apply h.tendsto_qseq <| LinearMap.tendsto_apply_apply
      (h.tendsto_g1_apply hG hin hout.isUnit_G1) (h.tendsto_qseqStar_apply μ)
  filter_upwards [eventually_isUnit_ckern _ (h.tendsto_dA_sub_deltaPi_sub_delta2pi_apply hG hin)
    hout.isUnit_G1, eventually_isUnit_ckern _ hQ hout.isUnit_QG1Q] with i h₁ h₂
  exact ⟨h₁, h₂⟩

/-- **The inner inverses of Core `def:landau-operators` exist along a converging family of
pairs** where they exist at the limit: the operators which they invert converge, and
invertibility is an open condition. -/
theorem eventually_innerLandauInvertible :
    ∀ᶠ i in l, (d₀.withPair (V i) (j i)).InnerLandauInvertible hG := by
  have hQ (μ : LBond S → Mat) : Tendsto (fun i ↦ (Qseq S d₀.inN d₀.log (V i) ∘ₗ
      Gpi S hG (d₀.withPair (V i) (j i)) ∘ₗ QseqStar S d₀.inN d₀.log (V i)) μ) l
      (𝓝 ((Qseq S d₀.inN d₀.log d₀.U ∘ₗ Gpi S hG d₀ ∘ₗ QseqStar S d₀.inN d₀.log d₀.U) μ)) :=
    LinearMap.tendsto_apply_apply h.tendsto_qseq <| LinearMap.tendsto_apply_apply
      (h.tendsto_gpi_apply hG hin) (h.tendsto_qseqStar_apply μ)
  filter_upwards [eventually_isUnit_ckern _ h.tendsto_deltaP_apply hin.isUnit_deltaP,
    eventually_isUnit_ckern _ (tendsto_mop_apply (h.tendsto_gp_apply hG hin) h.tendsto_qpseq
      h.tendsto_qpseqStar_apply) hin.isUnit_mop,
    eventually_isUnit_ckern _ (h.tendsto_dA_sub_deltaPi_apply hG hin) hin.isUnit_dA_sub_deltaPi,
    eventually_isUnit_ckern _ hQ hin.isUnit_qseq_gpi_qseqStar] with i h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

end InputsTendsto

/-! ### At the current `0` -/

section CurrentZero

variable {hG} {d : Data S N}

omit [NeZero N] in
/-- **`Δ'_π = 0` at the current `0`**: its form is `⟨X(A), J⟩`. -/
theorem deltaPi_eq_zero (hJ : d.J = 0) : DeltaPi S hG d = 0 := by
  have hβ : betaPi S hG d = 0 := by
    ext A B
    simp [betaPi, hJ]
  rw [DeltaPi, hβ]
  ext A
  simp [symOp]

/-- **`Δ^{(2)} = 0` at the current `0`**: its form is `2⟨H𝖢^{(2)}(A), J⟩`. -/
theorem delta2_eq_zero (hJ : d.J = 0) : Delta2 S hG d = 0 := by
  have hβ : beta2 S hG d = 0 := by
    ext A B
    simp [beta2, hJ]
  rw [Delta2, hβ]
  ext A
  simp [symOp]

/-- **At the current `0`, `G_π` is `G = (Δ_𝖺)⁻¹`.** -/
theorem gpi_eq_gs (hJ : d.J = 0) : Gpi S hG d = Gs S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) := by
  rw [Gpi, deltaPi_eq_zero hJ, sub_zero]
  rfl

/-- **At the current `0`, the operator `G_1⁻¹ = Δ_𝖺 - Δ'_π - Δ^{(2)}_π` is `Δ_𝖺`.** -/
theorem dA_sub_deltaPi_sub_delta2pi_eq_dA (hJ : d.J = 0) :
    DA S hG d - DeltaPi S hG d - Delta2pi S hG d = DA S hG d := by
  rw [deltaPi_eq_zero hJ, Delta2pi, delta2_eq_zero hJ]
  ext A
  simp

/-- **At the current `0` the inner inverses are those of `Δ'_𝖺`, `Q'G'²Q'^*`, `Δ_𝖺` and
`Q G Q^*`**, `G = (Δ_𝖺)⁻¹`. -/
theorem innerLandauInvertible_iff_of_J_eq_zero (hJ : d.J = 0) :
    d.InnerLandauInvertible hG ↔
      IsUnit (ckern (piF0 hG d.ΩD) (DeltaP S d.inN d.log d.U d.aa)) ∧
      IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG d.inN d.log d.U d.aa d.ΩD)
        (Qpseq S d.inN d.log d.U) (QpseqStar S d.inN d.log d.U))) ∧
      IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d)) ∧
      IsUnit (ckern (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
        Gs S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) ∘ₗ QseqStar S d.inN d.log d.U)) := by
  rw [← gpi_eq_gs hJ, ← sub_zero (DA S hG d), ← deltaPi_eq_zero (hG := hG) hJ]
  exact ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

/-- **At the current `0` the inverses of Core `def:landau-operators`(iv) are those of `Δ_𝖺` and
`Q G Q^*`**, `G = (Δ_𝖺)⁻¹`. -/
theorem landauInvertible_iff_of_J_eq_zero (hJ : d.J = 0) :
    d.LandauInvertible hG ↔
      IsUnit (ckern (piF1 hG d.ΩD) (DA S hG d)) ∧
      IsUnit (ckern (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
        Gs S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) ∘ₗ QseqStar S d.inN d.log d.U)) := by
  have e := dA_sub_deltaPi_sub_delta2pi_eq_dA (hG := hG) hJ
  refine ⟨fun h ↦ ⟨by rw [← e]; exact h.1, ?_⟩, fun h ↦ ⟨by rw [e]; exact h.1, ?_⟩⟩
  · have := h.2
    rwa [G1, e] at this
  · rw [G1, e]
    exact h.2

end CurrentZero

end Data

end PairConcrete

end CoreLean
