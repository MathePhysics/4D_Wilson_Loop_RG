module

public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.Core.SequenceAveragesNearOne
public import CoreLean.WilsonLoop.Core.LandauOperatorsStar
public import CoreLean.WilsonLoop.Core.SequenceBondAverageOnto
public import CoreLean.WilsonLoop.Core.SequenceLandauKernelOne
public import CoreLean.WilsonLoop.Proof.BlockAverage

/-!
# The operators of a sequence at the trivial configuration

The operators of Core `def:operators` and `def:landau-operators` of a sequence of domains `S`,
near and at the trivial configuration `U = 1`:

* the averages `Q(U)`, `Q'(U)` and the quadratic parts `𝖢^{(2)}(U)` of the averages, with the
  group mean on the closed ball of radius `r > 0` and the logarithm `logU`, are continuous at
  `U = 1`: the ball is a neighbourhood of `1`, where the loops of the averages lie for `U` near
  `1`, and the logarithm is holomorphic near `1` (Core `prop:relative-average`(i),
  `lem:average-domain`(ii); `CoreLean.WilsonLoop.Core.SequenceAveragesNearOne`);
* at `U = 1`, with the Dirichlet domain the whole torus and `𝖺 > 0`, the compressed operators
  `Δ'_𝖺(1)`, `Q'G'(1)²Q'(1)^*`, `Δ_𝖺(1)` and `Q(1) G(1) Q(1)^*` are invertible (Core
  `def:operators`, `thm:landau-operators`; Supplement `S-prop:current-terms`(c),
  `S-lem:coercive-step`).  At `U = 1` the loops are trivial, so that for a logarithm with
  `log 1 = 0` the averages `M` of `1` are `1` whatever the domain `inN` of the logarithm
  (`Average.avg` is `expU(iβ)·1` with `β = 0`, or `1`): the operators at `1` do not depend on
  `inN` and `log`.

These are the inputs of the invertibility of the operators of a step near the trivial
configuration (`PairConcrete.Data.InputsTendsto`, `PairConcrete.Data.InnerLandauInvertible`).

## Main statements

The continuity statements and the invertibility of `Δ'_𝖺(1)`, `Q'G'(1)²Q'^*` and `Δ_𝖺(1)` are
proved, the last through the triviality of the common kernel of its three terms
(`SequenceOperators.eq_zero_of_D1_Qseq_Rs_eq_zero`), and that of `Q G(1) Q^*` through the
surjectivity of `Q(1)` (`SequenceAverages.surjective_Qseq_one`).

* `SequenceAverages.continuousAt_qseq_one`, `SequenceOperators.continuousAt_qpseq_one`,
  `PairConcrete.continuousAt_c2_one`: `Q(U)`, `Q'(U)` and `𝖢^{(2)}(U)` are continuous at `1`.
* `SequenceOperators.isUnit_ckern_deltaP_one`, `SequenceOperators.isUnit_ckern_mop_one`,
  `SequenceOperators.isUnit_ckern_deltaA_one`,
  `SequenceOperators.isUnit_ckern_qseq_gs_qseqStar_one`:
  the compressed `Δ'_𝖺(1)`, `Q'G'(1)²Q'^*`, `Δ_𝖺(1)` and `Q G(1) Q^*` are invertible.

## Implementation notes

The statements are made for every sequence of domains `S`.  For the operators at `1` the
determining set `𝐁` of `S` is nonempty (`Ω_0` is the torus and `Ω_{k+1} = ∅`, so that the last
nonempty domain contains a point of its layer), which is what makes the constants carry the mass
of `Q'^*𝖺Q'`.  The theorem names write upstream's operators in lower camel case
(`isUnit_ckern_deltaP_one` is about `DeltaP`).

## References

* Core `def:operators`, `def:landau-operators`, `prop:relative-average`, `lem:average-domain`,
  `thm:landau-operators`.
* Supplement `S-prop:current-terms` (c), `S-lem:coercive-step`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices SequenceIndex CompressedInverse ConcretePairing

/-! ### Continuity at `U = 1` -/

namespace SequenceAverages

/-- **The average `Q(U)` of a sequence is continuous at `U = 1`** (Core `prop:relative-average`(i),
`lem:average-domain`(ii)), with the group mean on the ball of radius `r > 0`: near `1` the loops
of the averages lie in the ball and the logarithm is holomorphic there, so that `Q(U)` is
holomorphic near `1` (`SequenceAverages.eventually_Qseq_LogM_eq_inBall_of_eq_one`,
`SequenceAverages.analyticAt_Qseq_LogM_of_eq_one`, read through the chart `B ↦ e^{iB}`). -/
theorem continuousAt_qseq_one (S : SeqDom) {r : ℝ} (hr : 0 < r) (A : Form1 N (N0 S)) :
    ContinuousAt (fun U ↦ Qseq S (Average.InBall r) Average.logU U A) 1 := by
  have hU := RelativeAverage.moveC_analyticAt (1 : Config N (N0 S)) 0
  have h1 := AverageHolo.moveC_zero (1 : Config N (N0 S))
  refine AverageHolo.continuousAt_comp_moveC_iff.1
    ((analyticAt_Qseq_LogM_of_eq_one S hU h1 A).continuousAt.congr ?_)
  filter_upwards [eventually_Qseq_LogM_eq_inBall_of_eq_one S hU h1 hr] with B hB
  rw [hB]

end SequenceAverages

namespace SequenceOperators

/-- **The average `Q'(U)` of the `0`-forms of a sequence is continuous at `U = 1`** (Core
`def:operators`(i), `lem:average-domain`(ii)), with the group mean on the ball of radius `r > 0`:
near `1` it is the holomorphic average
(`SequenceOperators.eventually_Qpseq_LogM_eq_inBall_of_eq_one`,
`SequenceOperators.analyticAt_Qpseq_LogM_of_eq_one`). -/
theorem continuousAt_qpseq_one (S : SeqDom) {r : ℝ} (hr : 0 < r)
    (lam : Form0 N (SequenceAverages.N0 S)) :
    ContinuousAt (fun U ↦ Qpseq S (Average.InBall r) Average.logU U lam) 1 := by
  have hU := RelativeAverage.moveC_analyticAt (1 : Config N (SequenceAverages.N0 S)) 0
  have h1 := AverageHolo.moveC_zero (1 : Config N (SequenceAverages.N0 S))
  refine AverageHolo.continuousAt_comp_moveC_iff.1
    ((analyticAt_Qpseq_LogM_of_eq_one S hU h1 lam).continuousAt.congr ?_)
  filter_upwards [eventually_Qpseq_LogM_eq_inBall_of_eq_one S hU h1 hr] with B hB
  rw [hB]

end SequenceOperators

namespace PairConcrete

/-- **The quadratic part `𝖢^{(2)}(U)` of the averages of a sequence is continuous at `U = 1`**
(Core `def:landau-operators`(iii) and the remark after it: `𝖢^{(2)}` is the second derivative at
`0` of the averages `B^{(j)}`, jointly holomorphic in the configuration and the form near
`(1, 0)`), with the group mean on the ball of radius `r > 0`
(`PairConcrete.eventually_C2_LogM_eq_inBall_of_eq_one`,
`PairConcrete.analyticAt_C2_LogM_of_eq_one`). -/
theorem continuousAt_c2_one (S : SeqDom) {r : ℝ} (hr : 0 < r)
    (A B : Form1 N (SequenceAverages.N0 S)) :
    ContinuousAt (fun U ↦ C2 S (Average.InBall r) Average.logU U A B) 1 := by
  have hU := RelativeAverage.moveC_analyticAt (1 : Config N (SequenceAverages.N0 S)) 0
  have h1 := AverageHolo.moveC_zero (1 : Config N (SequenceAverages.N0 S))
  refine AverageHolo.continuousAt_comp_moveC_iff.1
    ((analyticAt_C2_LogM_of_eq_one S hU h1 A B).continuousAt.congr ?_)
  filter_upwards [eventually_C2_LogM_eq_inBall_of_eq_one S hU h1 hr] with B' hB
  rw [hB]

end PairConcrete

/-! ### Invertibility at `U = 1` -/

namespace SequenceOperators

variable [NeZero N] (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
  {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
  {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} {aa : ℝ}

/-- **The compressed `Δ'_𝖺(1) = D^*D + Q'^*𝖺Q'` of a sequence is invertible** on the whole torus
(Core `def:operators`(ii), `thm:landau-operators`(i): `G'` exists), for `𝖺 > 0` and a logarithm
with `log 1 = 0`: at `U = 1` the kernel of `D` on the forms with values in `𝔤^c` consists of the
constants, which carry the mass of `Q'^*𝖺Q'`, the weights `𝖺_j` being positive
(`SequenceOperators.eq_zero_of_pairForm0_star_DeltaP_one`,
`CompressedInverse.isUnit_ckern_of_star`). -/
theorem isUnit_ckern_deltaP_one (hlog : log 1 = 0) (ha : 0 < aa) :
    IsUnit (ckern (piF0 hG Set.univ) (DeltaP S inN log 1 aa)) :=
  isUnit_ckern_of_star (pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ)) (piF0_idem hG _)
    (SequenceSymmetry.piF0_symm hG _ _) (piF0_star hG _) fun _ _ h ↦
      eq_zero_of_pairForm0_star_DeltaP_one S hlog ha h

/-- **The compressed `Q'G'(1)²Q'^*` of a sequence is invertible** on the whole torus (Core
`def:operators`(iii): the inverse in `P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'`), for `𝖺 > 0` and a logarithm
with `log 1 = 0`: `G'(1)` is positive definite and `Q'(1)` is onto, the blocks of the points of
`𝐁` being disjoint (`SequenceOperators.eq_zero_of_pairB_star_Mop_one`,
`SequenceOperators.surjective_Qpseq_one`). -/
theorem isUnit_ckern_mop_one (hlog : log 1 = 0) (ha : 0 < aa) :
    IsUnit (ckern (piFun hG (BPt S)) (Mop (Gp S hG inN log 1 aa Set.univ) (Qpseq S inN log 1)
      (QpseqStar S inN log 1))) :=
  isUnit_ckern_of_star (pairB S N) (piFun_idem hG _) (CriticalSequence.piFun_symm hG _)
    (piFun_star hG _) fun _ hμ h ↦
      eq_zero_of_pairB_star_Mop_one S hG hlog (isUnit_ckern_deltaP_one S hG hlog ha) hμ h

/-- **`Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` is definite on the `1`-forms with values in `𝔤^c`** (Core
`def:operators`(iv), `thm:landau-operators`(iv); Supplement `S-prop:current-terms`(c): "`G(1)⁻¹`
positive", and the proof of `S-lem:coercive-step`: at `(1, 0)`,
`G(1)⁻¹ = 𝐇(1) + ∂R∂^* + 𝖺Q^*Q`), for `𝖺 > 0` and a logarithm with `log 1 = 0`:
`⟨A^*, Δ_𝖺(1)A⟩ = 0` forces `A = 0`.  The three terms are nonnegative on `(A^*, A)`, so that
they vanish (`D1_Qseq_Rs_eq_zero_of_pairForm1_star_DeltaA_one`), and they have no common kernel
on the compressed forms (`eq_zero_of_D1_Qseq_Rs_eq_zero`). -/
theorem eq_zero_of_pairForm1_star_DeltaA_one (hlog : log 1 = 0) (ha : 0 < aa)
    {A : Form1 N (SequenceAverages.N0 S)} (hA : piF1 hG Set.univ A = A)
    (h : pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (star A)
      (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) A) = 0) : A = 0 := by
  have hK := isUnit_ckern_deltaP_one S hG hlog ha (inN := inN)
  have hKM := isUnit_ckern_mop_one S hG hlog ha (inN := inN)
  obtain ⟨hD, hQ, hR⟩ := D1_Qseq_Rs_eq_zero_of_pairForm1_star_DeltaA_one S hG hlog ha hK hKM h
  exact eq_zero_of_D1_Qseq_Rs_eq_zero S hG hlog hK hA hD hQ hR

/-- **The compressed `Δ_𝖺(1) = 𝐇(1) + DRD^* + Q^*𝖺Q` of a sequence is invertible** on the whole
torus (Core `def:operators`(iv), `thm:landau-operators`(iv)), for `𝖺 > 0` and a logarithm with
`log 1 = 0`: it is definite on the compressed forms (`eq_zero_of_pairForm1_star_DeltaA_one`,
`CompressedInverse.isUnit_ckern_of_star`). -/
theorem isUnit_ckern_deltaA_one (hlog : log 1 = 0) (ha : 0 < aa) :
    IsUnit (ckern (piF1 hG Set.univ)
      (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S))) :=
  isUnit_ckern_of_star (pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ)) (piF1_idem hG _)
    (CriticalSequence.piF1_symm hG _ _) (piF1_star hG _) fun _ hA h ↦
      eq_zero_of_pairForm1_star_DeltaA_one S hG hlog ha hA h

/-- **`Δ_𝖺(1)` commutes with the conjugate transpose**, for a logarithm with `log 1 = 0` and
`𝖺 > 0` (`DeltaA_one_star_of_isUnit`). -/
theorem DeltaA_one_star (hlog : log 1 = 0) (ha : 0 < aa) (A : Form1 N (SequenceAverages.N0 S)) :
    DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) (star A) =
      star (DeltaA S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) A) :=
  DeltaA_one_star_of_isUnit S hG hlog (isUnit_ckern_deltaP_one S hG hlog ha)
    (isUnit_ckern_mop_one S hG hlog ha) A

/-- **The compressed `Q(1) G(1) Q(1)^*` of a sequence is invertible** on the whole torus (Core
`thm:landau-operators`(iv); Supplement `S-prop:current-terms`(c), `S-lem:coercive-step`), for
`𝖺 > 0` and a logarithm with `log 1 = 0`: `(μ^*, QGQ^*μ) = ⟨w^*, Δ_𝖺(1)w⟩` for `w = GQ^*μ`
(`CompressedInverse.pair_star_cinv`), which vanishes only for `w = 0`
(`eq_zero_of_pairForm1_star_DeltaA_one`), that is for `πQ^*μ = 0`
(`CompressedInverse.P_eq_zero_of_cinv_eq_zero`), and then `μ = 0` as `Q(1)` is onto
(`SequenceAverages.surjective_Qseq_one`,
`ConcretePairing.pair_star_self_eq_zero_of_proj_transpose`). -/
theorem isUnit_ckern_qseq_gs_qseqStar_one (hlog : log 1 = 0) (ha : 0 < aa) :
    IsUnit (ckern (piFun hG (LBond S)) (SequenceAverages.Qseq S inN log 1 ∘ₗ
      Gs S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) ∘ₗ
        SequenceAverages.QseqStar S inN log 1)) := by
  set d : PairConcrete.Data S N := ⟨inN, log, 1, 0, aa, Set.univ⟩
  have hK := isUnit_ckern_deltaA_one S hG hlog ha (inN := inN)
  have hwLB : ∀ c : LBond S, (0 : ℂ) < ((c.ac ^ 4 : ℝ) : ℂ) := fun c ↦ by
    exact_mod_cast pow_pos (LBond.ac_pos c) 4
  refine isUnit_ckern_of_star (pairLB S N) (piFun_idem hG _) (CriticalSequence.piFun_symm hG _)
    (piFun_star hG _) fun μ hμ h ↦ ?_
  set v := SequenceAverages.QseqStar S inN log 1 μ
  -- `⟨v^*, Gv⟩ = (μ^*, QGQ^*μ) = 0`, and `⟨v^*, Gv⟩ = ⟨w^*, Δ_𝖺w⟩` for `w = Gv`
  have h1 : pairForm1 ((SequenceAverages.a0 S : ℝ) : ℂ) (star v)
      (Gs S hG inN log 1 aa Set.univ (PairConcrete.aC_ne S) v) = 0 := by
    rw [← SequenceAverages.QseqStar_one_star S hlog, SequenceAverages.QseqStar_spec]
    exact h
  rw [Gs, pair_star_cinv _ (piF1_idem hG _) (CriticalSequence.piF1_symm hG _ _) (piF1_star hG _)
    (fun a b ha' hb ↦ SequenceSymmetry.DA_symm S hG d (isUnit_ckern_deltaP_one S hG hlog ha)
      (isUnit_ckern_mop_one S hG hlog ha) a b ha' hb)
    (DeltaA_one_star S hG hlog ha) hK] at h1
  have hw := eq_zero_of_pairForm1_star_DeltaA_one S hG hlog ha (P_cinv (piF1_idem hG _) _) h1
  refine (wpair_star_self_eq_zero_iff hwLB).1 <|
    pair_star_self_eq_zero_of_proj_transpose _ (pairLB S N) (pairLB_symm S N)
      (SequenceAverages.QseqStar_spec S inN log 1) (CriticalSequence.piF1_symm hG _ _)
      (SequenceAverages.surjective_Qseq_one S hlog)
      (SequenceAverages.Qseq_one_piF1 S hG hlog) (by rw [piFun_star, hμ])
      (P_eq_zero_of_cinv_eq_zero (piF1_idem hG _) hK hw)

end SequenceOperators

end CoreLean
