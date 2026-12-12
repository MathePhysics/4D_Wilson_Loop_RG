import CoreLean.WilsonLoop.Core.GaussianNormalisationDilation
import CoreLean.WilsonLoop.Core.LevelMinimiserDilation
import CoreLean.WilsonLoop.Core.SecondOrderDilation
import CoreLean.WilsonLoop.Core.TorusSequenceDilation
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The coefficients at zero coupling in infinite volume

[WL] `lem:infinite-volume`(iii): the coefficient `b_{n+1}` of the step `n + 1` at zero coupling,
the limit of the moments of the family of order zero along the chain `𝔗_∞`
(`zeroCouplingCoeff`), differs from the moment on every torus which admits the step by at most the
bound `2 C_* M^6 C_9 E_0 e^{-δ_4 ℓ_𝕋/(4 a_{n+1})}` of Core `cor:infinite-volume-coefficient`
(`eq:infinite-volume-coefficient`), with `δ_4 = (4M)^{-1}`.  This file states that rate, carries it
to every level `j + 1 ≤ n + 1` of the tori of the chain for the step `n + 1`, the form in which the
proof of Supplement `S-prop:gaussian-total` uses it, and derives from it that the limit exists.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment P n m j`: the moment
  `β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` of the functional of the level `j + 1` on the torus `𝕋_m` of
  the chain for the step `n + 1`; at the last level it is `β(F_m) = zeroCouplingMoment P n m`
  (`levelMoment_last`).

## Main statements

* `CoreLean.WilsonLoop.exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le` (sorried): the rate
  of [WL] `lem:infinite-volume`(iii), `|β(F_m) - b_{n+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{n+1})}` on the tori
  of the chain which admit the step `n + 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMoment_eq_zeroCouplingMoment` (sorried): the moment
  of the level `j + 1` on `𝕋_m` of the step `n + 1` is the moment `β(F_{m+n-j})` of the step
  `j + 1`, on the same torus (ledger row 430).
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le`: the rate at every level,
  `|β(f_{j+1}) - b_{j+1}| ≤ C e^{-ℓ_𝕋/(16 M a_{j+1})}`, from the two.
* `CoreLean.WilsonLoop.exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform`: the same bound
  uniformly in the step and the level, `C e^{-L^{m+1}/8}`, the side of `𝕋_m` in the units of the
  step being at least `2L^{e+m+1}`.
* `CoreLean.WilsonLoop.tendsto_zeroCouplingMoment`, `exists_tendsto_zeroCouplingMoment`: the moments
  `β(F_m)` converge to `b_{n+1}` along the chain.

## Implementation notes

* **The re-indexing.**  `b_{j+1}` is defined on the chain of the step `j + 1`
  (`Scales.torusChain` with `k = j + 1`), while the functional of the level `j + 1` lives on the
  tori of the chain of every later step `n + 1`, which have `k = n + 1` (ledger row 430).  The two
  are the same physical tori (`𝕋_m` of the step `n + 1` is `𝕋_{m+n-j}` of the step `j + 1`,
  `Scales.cellNum_torusChain_add_sub`), but not the same `Scales`.  The source compares the moment
  on the torus `𝕋` of the step `k` with `b_j` directly ("by Paper, Lemma `P-lem:infinite-volume`
  (iii)", the proof of `S-prop:gaussian-total`); here the analytic statement is the source's, at
  the step itself (`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`), and the
  identification of the moments of the two chains is the separate statement
  `levelMoment_eq_zeroCouplingMoment`, the dilation covariance of the construction (the two
  readings of the torus are in the units `a_{n+1} = 1` and `a_{j+1} = 1`), which the source uses
  as a change of units.  The statement at every level needs no transport between different
  `Scales`; its proof uses the identification.
* **The quantities of the rate.**  In the units of `a_{n+1}` the side `ℓ_𝕋 / a_{n+1}` of the torus
  is the number `(P.chainScales n m).cellNum (n + 1)` of points per side of `T^{(n+1)}`
  (`Scales.cellNum`, `Scales.AdmitsStep`), and `M = L^e` is the block size of the setting.  With
  `δ_4 = (4M)^{-1}` (the proof of Core `lem:polarisation-covering`) the exponent of
  `eq:infinite-volume-coefficient` is `δ_4 ℓ_𝕋 / (4 a_{n+1}) = cellNum (n + 1) / (16 L^e)`, as
  stated.  The constant `2 C_* M^6 C_9 E_0` depends on `L`, `G`, `M` and on the constants of the
  family of order zero, which are those of Core `thm:small-field-step` at every step (Supplement
  `S-lem:zero-order-family`); it is the number `C` of the statement, uniform in the step and the
  torus.
* **The group.**  The statements keep the Core's compact connected group with a simple Lie algebra
  (`G.IsSimple`), which Core `prop:polarisation`, `lem:polarisation-covering`,
  `cor:infinite-volume-coefficient` and `thm:small-field-step` assume.  The polarisation
  coefficient here (`polarisationCoeff`) averages over a basis of `𝔤` and is defined without it,
  so the rate may hold without simplicity; dropping the hypothesis is left to the proof of the
  rate.

## References

* [WL] `lem:infinite-volume`(iii), `eq:beta-definition`, `eq:beta-split`, Section 4.1.
* Core `cor:infinite-volume-coefficient`, `eq:infinite-volume-coefficient`,
  `lem:polarisation-covering`.
* Supplement `S-lem:zero-order-family`, the proof of `S-prop:gaussian-total` ("The symbols").
-/

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The moment of the level `j + 1`** on the torus `𝕋_m` of the chain for the step `n + 1`:
`β(f_{j+1}) = Σ_x Π_{12}(x) x₁ x₂` ([WL] `eq:polarisation-coefficient`, `polarisationBeta`) of the
functional `f_{j+1}(B) = log Z^{(j)}(U_{j+1}(e^{iB}))` of the level (`levelFunction`), in the units
of `a_{j+1}`: by [WL] `lem:zero-coupling-family`, the moment of the family `𝐄^{(j+1)}_0` of order
zero of the step `j + 1` on that torus.  At the last level it is `β(F_m)` (`levelMoment_last`). -/
def levelMoment (n m : ℕ) (j : Fin (n + 1)) : ℝ :=
  polarisationBeta (d := 2) (P.levelFunction n m j)

/-- The moment of the last level is `β(F_m)`. -/
@[simp]
theorem levelMoment_last (n m : ℕ) : P.levelMoment n m (Fin.last n) = zeroCouplingMoment P n m :=
  rfl

/-- **The moment of the level `j + 1` on `𝕋_m` of the step `n + 1` is `β(F_{m+n-j})` of the step
`j + 1`** (ledger row 430), on a torus which admits the step `n + 1`.  The two tori have the same
lattices `T^{(i)}` (`Scales.cellNum_torusChain_add_sub`), and the objects of the level `j + 1`
(the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, the moved minimiser `U_{j+1}(e^{iB})`, the
normalisation `Z^{(j)}`) are read on them in two scales, with `k = n + 1` and `k = j + 1` steps.

*What the statement rests on.*  The objects do not depend on the scales through `m_𝕋 + k`, `L`
and `cellNum` only.  Our own objects do (`Site`, `Config`, `Data`, `DomainSeq`, `Scales.grid`,
`Scales.cells`; `S.k` enters only as a bound on the indices, and the layers `i > j + 1` of the
torus sequence are empty, so that the constraints `fieldsWithData` and the regularity
`IsRegularData` are the same), but the metric of the construction is that of the units `a_k = 1`:
`Scales.spacing i = L^{i-k}`, which gives the current `J = current a₀` of `torusUnitData`, and
upstream's sequence (`DomainSeq.toSeqDom`, `RetainedUnit.oldSeq`), which records `k` and `m_𝕋`
apart, with the torus `Tor (ellT L m_𝕋)` of side `2L^{m_𝕋}` and the spacings `sp L k i`.  The two
readings differ by the dilation of all the lengths by `L^{n-j}`.  The statement is therefore the
dilation covariance of the construction, that is the change of units of the source ([WL], the
proof of `lem:infinite-volume`: "the core's units at the top order `n` are those of the step `n`,
in which `a_n = 1`").  The form `Δ^{(j)}` of Core `eq:unit-form` is of degree `0` under the
dilation: the pairing `Σ_c a_c⁴` against `(Q G_1 Q^*)^{-1} ∼ a^{-2}` and `𝖺 a_c^{-2}`
(`PairConcrete.constraintMul`) on `a_j^{-1} B` (`layerEmbed`, Core `def:unit-form`), the
current term `a_0⁴ ⟨H_1 ⋯, J⟩` with `J ∼ a_0^{-3}`, and the unscaled gauge fixing `𝐆^{(2)}`; and
`β` would not change even under a common factor of the three terms, which changes `log Z^{(j)}`
by a constant.  The operators inside `G_1` and the action of the minimiser are upstream's, written
in the Core's conventions, and are not audited here.  The minimiser (`axialMinimiser`) is a
choice, which is the same on the two readings by its uniqueness (`eq_axialMinimiser`) under the
hypotheses of `thm:minimiser`, which the admissibility of the step gives on both tori
(`fitsBlock_of_admitsStep`); `β` reads the germ at `0` only.  At the last level the statement is
`levelMoment_last`. -/
theorem levelMoment_eq_zeroCouplingMoment {n m : ℕ}
    (h : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (j : Fin (n + 1)) :
    P.levelMoment n m j = zeroCouplingMoment P j (m + (n - j)) := by
  -- Planned use: the dilation covariance of the construction (survey dilation-covariance,
  -- steps 3–5).  Every operator of `Z^{(j)}` is homogeneous in the spacings
  -- (`Lattice/SpacingHomogeneity.lean`); the torus sequences of the two readings are dilations of
  -- each other by `L^{n-j}` (`Core/TorusSequenceDilation.lean`), and the index sets are transported
  -- along `IsDilation.lbondEquiv`/`bptEquiv`, `crd_lbondEquiv` and the pairings' `λ⁴`.  With the
  -- covariance of the pair operators the two readings give the same form `Δ^{(j)}` and the same
  -- minimiser: the averages are unchanged under the change of units (`Mpow_cast`, `Bseq_cast`),
  -- and the operators of a sequence and of a pair are conjugate up to their degree
  -- (`Core/SequenceOperatorsDilation.lean`, `Core/PairOperatorsDilation.lean`), up to the
  -- operators `(QG_1Q^*)⁻¹ - 𝖺` and `H_1` through which `Δ^{(j)}` reads the pair
  -- (`Core/SecondOrderDilation.lean`).  The minimiser is
  -- the same field in both readings (`levelMinimiser_eq_cast`, `Core/LevelMinimiserDilation.lean`:
  -- the torus sequences, the mean rules and the data `e^{iB}` of the two readings are related, and
  -- `axialMinimiser_cast` identifies the minimiser of the transported data by its uniqueness).
  -- The normalisation `Z^{(j)}` at the transported minimiser is that of the second reading
  -- (`Scales.IsDilation.gaussianNormalisation_cast`, `Core/GaussianNormalisationDilation.lean`:
  -- the form `Δ^{(j)}` is of degree `0`, `UnitFormData.IsDilation.unitForm_eq`).  Owed for its
  -- use: `β` is invariant under the transport of the unit fields `B`.
  have _ := @current_mul_spacing
  have _ := @hessLin_mul_spacing
  have _ := @Lap_mul_spacing
  have _ := @ConcretePairing.mulW_smul.{0}
  have _ := @expMul_mul_spacing
  have _ := @SequenceOperators.pairForm0_mul_spacing
  have _ := @ConcretePairing.pairForm1_mul_spacing
  have _ := @ConcretePairing.transpose_smul_forms.{0, 0}
  have _ := @PairConcrete.symOp_smul_forms.{0}
  have _ := @DomainSeq.isDilation_torus_toSeqDom_torusChain
  have _ := @Lattices.SeqDom.IsDilation.oldSeq
  have _ := @Lattices.SeqDom.IsDilation.crd_lbondEquiv
  have _ := @Lattices.SeqDom.IsDilation.pairLB_comp_symm
  have _ := @Lattices.SeqDom.IsDilation.pairB_comp_symm
  have _ := @Lattices.SeqDom.IsDilation.crd_bptEquiv
  have _ := @DomainSeq.dilationFactor_torus_toSeqDom_torusChain
  have _ := @PairConcrete.Bseq_cast
  have _ := @Lattices.SeqDom.IsDilation.Gs_eq
  have _ := @Lattices.SeqDom.IsDilation.Ps_eq
  have _ := @Lattices.SeqDom.IsDilation.Hpi_eq
  have _ := @Lattices.SeqDom.IsDilation.Pcal_eq
  have _ := @Lattices.SeqDom.IsDilation.PcalT_eq
  have _ := @Lattices.SeqDom.IsDilation.data_J_current
  have _hU := P.levelMinimiser_eq_cast h j.is_le
  have _ := @Lattices.SeqDom.IsDilation.blockOperator_eq
  have _ := @Lattices.SeqDom.IsDilation.H1_eq
  have _ := @Scales.IsDilation.gaussianNormalisation_cast
  sorry

/-- The factor of the rate at the level `i ≤ n + 1` of `𝕋_m`, `e^{-cellNum i / (16 L^e)}`, is at
most `e^{-L^{m+1}/8}`, the factor of the step `n + 1`: `T^{(i)}` has at least the `2L^{e+m+1}`
points per side of `T^{(n+1)}` (`Scales.cellNum_succ_torusChain_le_cellNum`). -/
theorem exp_neg_cellNum_div_le {n m i : ℕ} (hi : i ≤ n + 1) :
    Real.exp (-((P.chainScales n m).cellNum i : ℝ) / (16 * L ^ P.e)) ≤
      Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  have hL : (0 : ℝ) < L ^ P.e := pow_pos (by exact_mod_cast P.odd_L.pos) _
  have hle : (2 * L ^ (P.e + m + 1) : ℝ) ≤ (P.chainScales n m).cellNum i := by
    exact_mod_cast Scales.cellNum_succ_torusChain_le_cellNum hi
  refine Real.exp_le_exp.2 ?_
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  calc (L : ℝ) ^ (m + 1) / 8 * (16 * L ^ P.e) = 2 * L ^ (P.e + m + 1) := by ring
    _ ≤ _ := hle

end ZeroCouplingSetting

/-- **The rate of the limit `b_{n+1}`** ([WL] `lem:infinite-volume`(iii) for the family of order
zero, with Supplement `S-lem:zero-order-family`, Core `cor:infinite-volume-coefficient` and
`lem:pair-terms`(iii)): in the regime there is a number `C ≥ 0` such that on every torus `𝕋_m` of
the chain which admits the step `n + 1` the moment `β(F_m)` differs from
`b_{n+1} = zeroCouplingCoeff P n` by at most

`C e^{-δ_4 ℓ_𝕋 / (4 a_{n+1})} = C e^{-cellNum (n + 1) / (16 M)}`,

Core `eq:infinite-volume-coefficient` with `δ_4 = (4M)^{-1}`, `M = L^e`, and `ℓ_𝕋 / a_{n+1}` the
number of points per side of `T^{(n+1)}`; the source's constant is `C = 2 C_* M^6 C_9 E_0`, with the
bound `E_0` of the family of order zero.  The tori are those of `𝔗_∞` which admit the step: the
shift of the chain drops only tori of side at most `2L^e < 64 L^e` in the units of `a_{n+1}`, which
admit no step.  The Lie algebra is simple, as in the Core; the polarisation coefficient of Lean
may make this unnecessary (`Core/ZeroCouplingLimit.lean`, implementation notes). -/
theorem exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        |zeroCouplingMoment P n m - zeroCouplingCoeff P n| ≤
          C * Real.exp (-((P.chainScales n m).cellNum (n + 1) : ℝ) / (16 * L ^ P.e)) := by
  sorry

/-- **The rate of the limit `b_{j+1}` at every level** of the tori of the chain for the step
`n + 1` which admit that step:
`|β(f_{j+1}) - b_{j+1}| ≤ C e^{-δ_4 ℓ_𝕋 / (4 a_{j+1})} = C e^{-cellNum (j + 1) / (16 M)}`, the form
in which the proof of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii) on the
torus of the step `n + 1`.  It is the rate `exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`
of the step `j + 1` on the torus `𝕋_{m+n-j}` of its chain, which is the same torus
(`Scales.cellNum_torusChain_add_sub`, `levelMoment_eq_zeroCouplingMoment`). -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤
          C * Real.exp (-((P.chainScales n m).cellNum (j + 1) : ℝ) / (16 * L ^ P.e)) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  refine ⟨C, hC, fun n m hm j ↦ ?_⟩
  have hcell := Scales.cellNum_torusChain_add_sub (hL := P.odd_L) (h3 := P.three_le_L) (e := P.e)
    (m := m) j.is_le (j + 1)
  have hj : (P.chainScales j (m + (n - j))).AdmitsStep (L ^ P.e) (j + 1) := by
    unfold Scales.AdmitsStep
    rw [hcell]
    exact hm.of_le (Nat.succ_le_succ j.is_le)
  rw [P.levelMoment_eq_zeroCouplingMoment hm j]
  simpa only [hcell] using h j (m + (n - j)) hj

/-- **The rate of the limit `b_{j+1}`, uniformly in the step and the level**: the bound of
`exists_abs_levelMoment_sub_zeroCouplingCoeff_le` is at most `C e^{-L^{m+1}/8}` on the torus `𝕋_m`
of the chain for any step `n + 1`, since `T^{(j+1)}` has at least the `2L^{e+m+1}` points per side
of `T^{(n+1)}` (`Scales.cellNum_succ_torusChain_le_cellNum`).  This is the form in which the proof
of Supplement `S-prop:gaussian-total` uses [WL] `lem:infinite-volume`(iii), with an error which
depends on the side of the torus in the units of the step only. -/
theorem exists_abs_levelMoment_sub_zeroCouplingCoeff_le_uniform [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ C : ℝ, 0 ≤ C ∧ ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) → ∀ j : Fin (n + 1),
        |P.levelMoment n m j - zeroCouplingCoeff P j| ≤
          C * Real.exp (-((L : ℝ) ^ (m + 1) / 8)) := by
  filter_upwards [exists_abs_levelMoment_sub_zeroCouplingCoeff_le hsimple] with P ⟨C, hC, h⟩
  refine ⟨C, hC, fun n m hm j ↦ (h n m hm j).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  exact P.exp_neg_cellNum_div_le (Nat.succ_le_succ j.is_le)

/-- **The moments `β(F_m)` converge to `b_{n+1}`** along the chain, in the regime
([WL] `lem:infinite-volume`(iii)): the rate
`exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le`, at most `C e^{-L^{m+1}/8}`, on the tori
which admit the step, which are eventually all (`Scales.eventually_admitsStep_torusChain`). -/
theorem tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      Tendsto (zeroCouplingMoment P n) atTop (𝓝 (zeroCouplingCoeff P n)) := by
  filter_upwards [exists_abs_zeroCouplingMoment_sub_zeroCouplingCoeff_le hsimple] with
    P ⟨C, hC, h⟩ n
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := P.three_le_L; omega)
  have hexp : Tendsto (fun m : ℕ ↦ C * Real.exp (-((L : ℝ) ^ (m + 1) / 8))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp <|
      ((tendsto_pow_atTop_atTop_of_one_lt hL).comp (tendsto_add_atTop_nat 1)).atTop_div_const
        (by norm_num : (0 : ℝ) < 8)).const_mul C)
  refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
    ?_ hexp
  filter_upwards [Scales.eventually_admitsStep_torusChain] with m hm
  rw [Real.dist_eq]
  exact (h n m hm).trans (mul_le_mul_of_nonneg_left (P.exp_neg_cellNum_div_le le_rfl) hC)

/-- **The limit `b_{n+1}` exists** ([WL] `lem:infinite-volume`(iii)), in the regime: the moments
`β(F_m)` converge along the chain (`tendsto_zeroCouplingMoment`). -/
theorem exists_tendsto_zeroCouplingMoment [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n : ℕ,
      ∃ b : ℝ, Tendsto (zeroCouplingMoment P n) atTop (𝓝 b) :=
  (tendsto_zeroCouplingMoment hsimple).mono fun _ h n ↦ ⟨_, h n⟩

end CoreLean.WilsonLoop
