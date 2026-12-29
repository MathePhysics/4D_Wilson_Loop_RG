module

public import CoreLean.WilsonLoop.Core.StepWalkWidths
public import CoreLean.SeqDomExponents
public import CoreLean.WilsonLoop.Core.LocalisationAdmissible
public import CoreLean.WilsonLoop.Core.StepDataBridge

/-!
# The walks of the setting of a step

The setting of a step of a sequence of domains (`DomainSeq.IsStepSetting`, Core
`def:step-setting`) is upstream's setting of the walks of Core `prop:parameter-field` and
`lem:background-admissible` (`IsSeparatedWalkStep`) for the sequence regarded with the block size `M/L`, as
soon as `M/L` is at least the walk block of the constants of the walks
(`LocalisationWalkConstants.walkBlock`); the background of the step is then small for the walks
and its quadruple is admissible on the torus.

## Main statements

* `CoreLean.Lattices.SeqDom.ten_mul_pow_lt_pow_mT_of_lt`: `10 L^m < L^{m_𝕋}` for `m < m_𝕋` and
  `L > 10`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isWalkStep_reblock`: the setting of a step with
  `M ≥ L·M_walk` makes the sequence regarded with the block size `M/L` a walk step.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.regularField_stepBackground_reblock`: the
  background of the step is regular with the constant `max(B₃, 0) ε₁` on every reblocked
  sequence.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.walkConfig_admissible_stepBackground_reblock`:
  Core `lem:background-admissible` at the background of the step: the background is small for the
  walks of the reblocked sequence and its quadruple `(U, 0, 0, J(U))` is admissible on the torus.
* `CoreLean.WilsonLoop.LocalisationWalkConstants.twelve_le_walkSeq`,
  `CoreLean.WilsonLoop.LocalisationWalkConstants.twelve_mul_le_walkSeq_R`: the size conditions of
  the grid of the walk sequence of a walk step.

## Implementation notes

* **The block size `M/L`.**  The walks live on the sequence regarded with the block size
  `M/L = L^{e-1}` (`DomainSeq.reblock`), as in `LocalisationWalkConstants.Supplies.exists_chart`:
  this gives the strict inequality `10 M/L < ℓ_𝕋` of `lem:background-admissible` even on the
  smallest torus `M = L^{m_𝕋}`.  Reblocking keeps the domains, so the regularity of the background
  on `D.toSeqDom` is its regularity on the reblocked sequence by definition.
* **Sequences of domains, not the steps of the history.**  The statements are about a sequence of
  domains of the scales in the setting of a step, not about the steps of the history of the
  boundary changes (`HistoryTests.BoundaryChangeStep`); the latter are such a sequence
  (`HistoryTests.BoundaryChangeStep.IsLocalisationSetting.isStepSetting`), so that the statements
  serve both the localisation expansion (`exists_chart`) and the expansion of the remainder of a
  step (`lem:remainder-local`).
* **The cutoff.**  The hypothesis on the block size is `L·M_walk ≤ M`, independent of `κ₁`; a block
  size of `def:block-size` for the data of the walks satisfies it
  (`LocalisationWalkConstants.walkBlock_mul_le`), and it gives the walk exponent `w ≤ e - 1`
  (`LocalisationWalkConstants.w_le_sub_one_of_walkBlock_mul_le`).

## References

* Core `def:step-setting`, `def:parameter-operators`, `def:unit-walks`,
  `lem:background-admissible`, `eq:background-admissible`, `prop:parameter-field`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace Lattices.SeqDom

/-- `10 L^m < L^{m_𝕋}` for `m < m_𝕋` and `L > 10` (compare `SeqDom.ten_mul_pow_lt_pow_mT`, which
asks `L^{m+3} ≤ M` instead). -/
theorem ten_mul_pow_lt_pow_mT_of_lt (S : SeqDom) (hL : 10 < S.L) {m : ℕ} (hm : m < S.mT) :
    10 * S.L ^ m < S.L ^ S.mT :=
  calc 10 * S.L ^ m < S.L * S.L ^ m := Nat.mul_lt_mul_of_pos_right hL (pow_pos S.Lpos m)
    _ = S.L ^ (m + 1) := (pow_succ' _ _).symm
    _ ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.Lpos hm

end Lattices.SeqDom

namespace WilsonLoop

open Lattices WalkLocal WalkFamilies RetainedUnit RetainedGauge WalkBridge SequenceAverages

namespace LocalisationWalkConstants

variable {L : ℕ} (W : LocalisationWalkConstants L) {ϱ : ℝ} {S : SeqDom} {n : ℕ}

/-- **The block size of the grid of the walk sequence is at least `12`**: it is `M_w = L^{w}`. -/
theorem twelve_le_walkSeq (h : IsSeparatedWalkStep L W.w ϱ W.P.size.R_sf S n) (hw : W.w ≤ S.mM) :
    12 ≤ (walkSeq S n W.w hw (retained_base_cells hw)).L ^
      (walkSeq S n W.w hw (retained_base_cells hw)).mM := by
  change 12 ≤ S.L ^ W.w
  rw [h.L_eq]
  exact W.twelve_le

/-- **The separation of the walk sequence is at least `12 L`**: it is at least `R_sf ≥ 21 L`
(`IsSeparatedWalkStep.le_walkR`). -/
theorem twelve_mul_le_walkSeq_R (h : IsSeparatedWalkStep L W.w ϱ W.P.size.R_sf S n) (hw : W.w ≤ S.mM) :
    12 * (walkSeq S n W.w hw (retained_base_cells hw)).L ≤
      (walkSeq S n W.w hw (retained_base_cells hw)).R := by
  refine le_trans ?_ (W.P.size.R_sf_ge.trans (h.le_walkR hw (retained_base_cells hw)))
  change 12 * S.L ≤ 21 * L
  rw [h.L_eq]
  omega

end LocalisationWalkConstants

namespace DomainSeq

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  [NeZero R] {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}
  {L : ℕ} {W : LocalisationWalkConstants L}

/-- **The setting of a step is a walk step at the block size `M/L`** (Core `def:step-setting`,
`def:parameter-operators`(i), `def:unit-walks`): in the setting of a step of the order `n < k`
with `L·M_walk ≤ M = L^e`, the sequence regarded with the block size `L^{e-1}` is upstream's walk
step `IsSeparatedWalkStep L w 1 R_sf`. -/
theorem IsStepSetting.isWalkStep_reblock (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hL : S.L = L) (hn : n < S.k) (hb : W.walkBlock * L ≤ L ^ e) :
    IsSeparatedWalkStep L W.w 1 W.P.size.R_sf (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom n := by
  have hL1 : 1 < L := lt_of_lt_of_le (by decide) W.hL
  have he1 : 1 ≤ e := by
    by_contra h0
    rw [show e = 0 by omega, pow_zero] at hb
    nlinarith [W.walkBlock_pos]
  refine W.isWalkStep_of_walkBlock_le hL hn ?_ ?_ ?_
  · change S.toTorus (D.Ω (n + 2)) = ∅
    rw [hset.Ω_eq_empty, Scales.toTorus_empty]
  · exact hset.twentySeven_le_R.trans (Nat.le_mul_of_pos_right _ (pow_pos S.L_pos _))
  · refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < L)
    change _ ≤ L ^ (e - 1) * L
    rwa [← pow_succ, Nat.sub_add_cancel he1]

omit [CompactSpace G.carrier] in
/-- **`10 M/L < ℓ_𝕋`** on the sequence regarded with the block size `M/L = L^{e-1}`, for
`L > 10` and `e ≥ 1` (the strict size condition of `lem:background-admissible`). -/
theorem ten_mul_pow_lt_reblock (D : DomainSeq S e he R) (hL : 10 < S.L) (he1 : 1 ≤ e) :
    10 * (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom.L ^
        (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom.mM <
      (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom.L ^
        (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom.mT :=
  SeqDom.ten_mul_pow_lt_pow_mT_of_lt _ hL (by change e - 1 < S.mT; omega)

/-- **The background of a step is regular on every reblocked sequence, for all numbers** (Core
`thm:minimiser`(i): `U_{n+1} ∈ 𝔘(B₃ ε₁)`, and the remark after it): in the setting of a step with
`L ≤ M_c`, for every transport rule, the background is regular with the constant
`max(B₃, 0) ε₁` on every reblocked sequence.  Reblocking keeps the domains, so this is
`IsStepSetting.mem_regularFields_max_stepBackgroundField` (`restrict_univ_mem_regularFields_iff`);
for `B₃ ≥ 0` and `ε₁ ≤ a^v_1` it is `IsStepSetting.regularField_stepBackground`. -/
theorem IsStepSetting.regularField_stepBackground_reblock [NeZero N]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (𝔱 : TransportRule G S) {m : ℕ} (hm : m ≤ e) :
    RegularField (D.reblock m hm).toSeqDom hG
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.reblock m hm).size_eq_N0)
      (max B₃ 0 * ε₁) :=
  (restrict_univ_mem_regularFields_iff hG hset.max_mul_nonneg _).1
    (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱)

/-- **The background of a step is admissible for the walks** (Core `lem:background-admissible`,
`eq:background-admissible`, at the background `U_{n+1}` of `thm:minimiser`): for constants of the
walks with the threshold `c` of `LocalisationWalkConstants.AdmitsBackground`, in the setting of a
step of the order `n < k` with `L ≤ M_c`, `L·M_walk ≤ M`, `max(B₃, 0) ε₁ ≤ c` and
`L³ max(B₃, 0) ε₁ < γ`, and for every transport rule: on the walk sequence `T` of the sequence
regarded with the block size `M/L`, the background is small for the walks, and its quadruple
`(U_{n+1}, 0, 0, J(U_{n+1}))` is admissible on the torus for `𝔔_X` with the radius `γ`.  For
`B₃ ≥ 0` the number `max(B₃, 0) ε₁` is the Core's `B₃ ε₁`. -/
theorem IsStepSetting.walkConfig_admissible_stepBackground_reblock [NeZero N]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hL : S.L = L) (hn : n < S.k)
    (hLMc : S.L ≤ Mc) (𝔱 : TransportRule G S) {c : ℝ}
    (ha : W.AdmitsBackground hG c) (hb : W.walkBlock * L ≤ L ^ e) (hc : max B₃ 0 * ε₁ ≤ c)
    {γ : ℝ} (hγ : (L : ℝ) ^ 3 * (max B₃ 0 * ε₁) < γ) (hw : W.w ≤ e - 1) :
    let A := (D.reblock (e - 1) (Nat.sub_le e 1)).toSeqDom
    let T := walkSeq A n W.w hw (retained_base_cells hw)
    let U := (D.stepBackground hr hG 𝔱 a₀v a₁v V).cast
      (D.reblock (e - 1) (Nat.sub_le e 1)).size_eq_N0
    ∀ (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) (hD : GridDirichlet T hM hR Set.univ),
      WalkConfig G T Set.univ W.aw U ∧
      WalkFamilies.Admissible hD (200 * L)
        (QXT (hM := hM) (hR := hR) G W.ccube W.cE (50 * L) γ (1 / 2)) Set.univ
        (Quad.ofPair U (current (PairConcrete.aC T) hG U)) := by
  intro A T U hM hR hD
  have hs := hset.isWalkStep_reblock hL hn hb
  have h10 : 10 * A.L ^ A.mM < A.L ^ A.mT :=
    D.ten_mul_pow_lt_reblock (hL ▸ lt_of_lt_of_le (by decide) W.hL)
      (by have := hs.add_two_le_mM; change _ ≤ e - 1 at this; omega)
  exact ha hs h10 hw hM hR hD U hset.max_mul_nonneg hc
    (hset.regularField_stepBackground_reblock hLMc 𝔱 _) hγ

end DomainSeq

end WilsonLoop

end CoreLean
