module

public import CoreLean.WilsonLoop.Core.SingleLayerHolder
public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# The Hölder norm of a sum of a regular and a small function

The source `K^B = k_r + k_s - D_{U^B}A'` of the gradient of run B is the sum of a part with a Hölder
bound, `k_r - D_{U^B}A'`, and a part `k_s` which is small in the supremum only.  Two sites of the
lattice have at least the distance `a_{-1}`, so the Hölder quotients of the second part are at most
`2 (a_n/a_{-1})^{β₀}` times its supremum.

## Main statements

* `WalkLocal.retainedTripleSetHolder_le_of_split`: the norm `retainedTripleSetHolder` of such a sum,
  for a sequence with a single layer.
* `TwoRunStep.holder_gradientSourceB_le_of_split`: the norm of a component of `K^B` at the
  plaquettes of `Y(σ)`, from a decomposition at these plaquettes.

## Implementation notes

The decomposition and the bounds of its parts are hypotheses, at the sites of the set only.  The
bound of the Hölder quotients is asked for every shortest path between two sites of the set, also
for a path which leaves the set.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradients`, `lem:moved-curvature`,
  `eq:moved-curvature`.
* Core `def:divergence-kinds`(iv).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages Transports LatticePaths WilsonLoop

/-- At a distance `d ≥ 1` the Hölder weight at the scale `s` is at least `s^{-β}`. -/
private theorem one_le_rpow_mul_div_rpow {s d β : ℝ} (hs : 0 < s) (hd : 1 ≤ d) (hβ : 0 ≤ β) :
    1 ≤ s ^ β * (d / s) ^ β := by
  rw [← Real.mul_rpow hs.le (by positivity), mul_div_cancel₀ _ hs.ne']
  exact Real.one_le_rpow hd hβ

namespace WalkLocal

variable {N : ℕ} {S : SeqDom} {ι : Type} {Y : Set (Tor (ellT S.L S.mT))} {n : ℕ}
  {V : Config N (SequenceAverages.N0 S)} {β σ M H b : ℝ}
  {f R P : ι → Form0 N (SequenceAverages.N0 S)}

/-- **The Hölder norm of a sum of a regular and a small function** on a set `Y`, for a gauge field
`V` and a single layer `n`.  Let `f = R + P` at the sites of `Y`, where `a_n^{-σ} R` is at most `M`
with Hölder quotients at most `H`, and `a_n^{-σ} P` is at most `b`.  Two sites have at least the
distance `a_0`, so the quotients of `a_n^{-σ} P` are at most `2 b (a_n/a_0)^β`, as for `k_s` in the
proof of Supplement `prop:two-run-gradients`. -/
theorem retainedTripleSetHolder_le_of_split (hsc : ∀ x, S.toDomSeq.sc x = n)
    (hV : V.IsGaugeField) (hβ : 0 ≤ β) (hM : 0 ≤ M) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (hf : ∀ i x, S.ef x ∈ Y → f i x = R i x + P i x)
    (hR : ∀ i x, S.ef x ∈ Y → (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖R i x‖ ≤ M)
    (hP : ∀ i x, S.ef x ∈ Y → (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖P i x‖ ≤ b)
    (hh : ∀ i x x' γ, S.ef x ∈ Y → S.ef x' ∈ Y → IsShortest x x' γ → 0 < Blocks.d1 x x' →
      Blocks.d1 x x' ≤ S.L ^ n → (a0 S * (S.L : ℝ) ^ n) ^ (-σ) * ‖Ad (V.hol γ) (R i x') - R i x‖ ≤
        H * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β) :
    retainedTripleSetHolder Y V (fun _ ↦ 1) β σ f ≤
      M + b + (H + 2 * b * ((S.L : ℝ) ^ n) ^ β) := by
  have hs : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  set u := (a0 S * (S.L : ℝ) ^ n) ^ (-σ)
  have hu : 0 < u := Real.rpow_pos_of_pos (mul_pos (a0_pos S) hs) _
  refine (retainedTripleSetHolder_le_of_forall hsc rfl (M := (M + b) / u)
    (c := (H + 2 * b * ((S.L : ℝ) ^ n) ^ β) / u) (by positivity) (by positivity)
    (fun i x hx ↦ ?_) fun i x x' γ hx hx' _ hγ h₀ h₁ ↦ ?_).trans_eq ?_
  · rw [le_div_iff₀' hu, hf i x hx]
    calc u * ‖R i x + P i x‖ ≤ u * (‖R i x‖ + ‖P i x‖) := by gcongr; exact norm_add_le _ _
      _ ≤ M + b := by rw [mul_add]; exact add_le_add (hR i x hx) (hP i x hx)
  · set t := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n) ^ β
    have ht : 1 ≤ ((S.L : ℝ) ^ n) ^ β * t :=
      one_le_rpow_mul_div_rpow hs (by exact_mod_cast h₀) hβ
    have hPP : u * ‖Ad (V.hol γ) (P i x') - P i x‖ ≤ 2 * b := by
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hu.le).trans ?_
      rw [SupportCont.opNorm_Ad_unitary (hol_isU hV _), mul_add, two_mul]
      exact add_le_add (hP i x' hx') (hP i x hx)
    rw [div_mul_eq_mul_div, le_div_iff₀' hu, hf i x hx, hf i x' hx', Ad_add, add_sub_add_comm]
    calc _ ≤ u * ‖Ad (V.hol γ) (R i x') - R i x‖ + u * ‖Ad (V.hol γ) (P i x') - P i x‖ := by
          rw [← mul_add]; gcongr; exact norm_add_le _ _
      _ ≤ H * t + 2 * b * (((S.L : ℝ) ^ n) ^ β * t) :=
          add_le_add (hh i x x' γ hx hx' hγ h₀ h₁)
            (hPP.trans (le_mul_of_one_le_right (by positivity) ht))
      _ = _ := by ring
  · rw [← add_div, mul_div_cancel₀ _ hu.ne']

end WalkLocal

namespace WilsonLoop.TwoRunStep

open WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}
  (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}

/-- `a_{-1} L^{n+1} = a_n`. -/
theorem a0_fine_mul_pow : a0 T.shift.fine * (T.shift.fine.L : ℝ) ^ (T.n + 1) = T.spacing :=
  (mul_comm _ _).trans (T.A.sp_shift T.n)

/-- A site of run B is the first corner of a plaquette of `Y(σ)` if its point is in
`plaquettesB`. -/
@[simp]
theorem ef_mem_plaquettesB {μ μ' : Fin 4} {x : Site (SequenceAverages.N0 T.shift.fine)} :
    T.shift.fine.ef x ∈ T.plaquettesB Yc σ μ μ' ↔ PlaqIn (T.sitesB Yc σ) μ μ' x :=
  (emb_injective T.shift.fine.Lpos (SequenceAverages.N0_eq T.shift.fine)).mem_set_image

/-- **The Hölder norm of a component of `K^B` from a decomposition** (Supplement
`eq:two-run-gradients`, the bound of `K^B`).  At the plaquettes `p_{μμ'}` of `Y(σ)` let
`K^B_{μμ'} = R + P`, where `a_n² R` is at most `M` with Hölder quotients of the exponent `β₀` at
most `H` in the unit `a_n`, and `a_n² P` is at most `B a_{-1}/a_n`, `a_n/a_{-1} = L^{n+1}`.  Then
the norm of `K^B_{μμ'}` is at most `M + B a_{-1}/a_n + H + 2B (a_{-1}/a_n)^{1-β₀}`.

The decomposition and its bounds are assumed here; they are expected from `lem:moved-curvature` and
the norm of `A'`, with `R = k_r - D_{U^B}A'` and `P = k_s`, `M` and `H` of the order `r` and `B` of
the order `αr`. -/
theorem holder_gradientSourceB_le_of_split {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {μ μ' : Fin 4}
    {R P : Form0 N (SequenceAverages.N0 T.shift.fine)} {M H B : ℝ}
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hB : 0 ≤ B)
    (hK : ∀ x, PlaqIn (T.sitesB Yc σ) μ μ' x →
      (T.gradientSourceB Yc σ s A').1 μ μ' x = R x + P x)
    (hR : ∀ x, PlaqIn (T.sitesB Yc σ) μ μ' x → T.spacing ^ 2 * ‖R x‖ ≤ M)
    (hP : ∀ x, PlaqIn (T.sitesB Yc σ) μ μ' x →
      T.spacing ^ 2 * ‖P x‖ ≤ B / (T.shift.fine.L : ℝ) ^ (T.n + 1))
    (hh : ∀ x y γ, PlaqIn (T.sitesB Yc σ) μ μ' x → PlaqIn (T.sitesB Yc σ) μ μ' y →
      IsShortest x y γ → 0 < Blocks.d1 x y → Blocks.d1 x y ≤ T.shift.fine.L ^ (T.n + 1) →
        T.spacing ^ 2 * ‖Ad (T.quadB.U.hol γ) (R y) - R x‖ ≤
          H * ((Blocks.d1 x y : ℝ) / (T.shift.fine.L : ℝ) ^ (T.n + 1)) ^ ν.β₀) :
    retainedTripleSetHolder (S := T.shift.fine) (T.plaquettesB Yc σ μ μ') T.quadB.U
        (fun _ ↦ 1) ν.β₀ (-2) (fun _ : Unit ↦ (T.gradientSourceB Yc σ s A').1 μ μ') ≤
      M + B / (T.shift.fine.L : ℝ) ^ (T.n + 1) +
        (H + 2 * B * ((T.shift.fine.L : ℝ) ^ (T.n + 1)) ^ (ν.β₀ - 1)) := by
  have hq : (0 : ℝ) < (T.shift.fine.L : ℝ) ^ (T.n + 1) :=
    pow_pos (by exact_mod_cast T.shift.fine.Lpos) _
  have hu : (a0 T.shift.fine * (T.shift.fine.L : ℝ) ^ (T.n + 1)) ^ (-(-2 : ℝ)) =
      T.spacing ^ 2 := by
    rw [T.a0_fine_mul_pow, neg_neg, Real.rpow_two]
  refine (retainedTripleSetHolder_le_of_split (R := fun _ ↦ R) (P := fun _ ↦ P)
    T.isFullB.sc_eq T.gauge.gauge (ν.β_pos.trans ν.β_lt_β₀).le hM hH (by positivity)
    (fun _ x hx ↦ hK x (T.ef_mem_plaquettesB.1 hx))
    (fun _ x hx ↦ hu ▸ hR x (T.ef_mem_plaquettesB.1 hx))
    (fun _ x hx ↦ hu ▸ hP x (T.ef_mem_plaquettesB.1 hx))
    fun _ x y γ hx hy hγ h₀ h₁ ↦ hu ▸ hh x y γ (T.ef_mem_plaquettesB.1 hx)
      (T.ef_mem_plaquettesB.1 hy) hγ h₀ h₁).trans_eq ?_
  rw [Real.rpow_sub_one hq.ne']
  ring

end WilsonLoop.TwoRunStep

end CoreLean
