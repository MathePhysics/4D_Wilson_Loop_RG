module

public import CoreLean.RemGaugeY
public import CoreLean.WalkIsWide

/-!
# The gauge-fixing terms at an admissible background

The proof of `lem:remainder-local` (Balaban Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The
gauge fixing and the Jacobian") takes the function `G_y` of a point `y` of `T^{(n+1)}` holomorphic
on a polydisc `‖A‖_∞ < r_*` with `|G_y| ≤ C L⁴`, with `r_*` independent of the block size.
Upstream's `WalkFamilies.gaugeY_Y` (`RemGaugeY.lean`) proves this along a family of quadruples
`Quad.move U (v + φ w)`, on a set `Y_s` containing the ball about `y`, under two smallness
conditions on `g A`.  This file gives the form at one background on the torus: at the averages
`V^{(n)} = Mⁿ(U)` of a configuration `U` whose quadruple `(U, 0, 0, J)` is admissible on the
whole torus for a family of local domains small on the cubes, `G_y` is holomorphic and bounded by
`3 L⁴` on the polydisc `‖gA‖_∞ < ρ`, with `ρ > 0` depending on `G`, `h = (L - 1)/2` and `r_M`
only.

## Main statements

* `CoreLean.WalkFamilies.Quad.ofPair_eq_move`: the quadruple of a pair is the moved quadruple
  with no move.
* `CoreLean.WalkFamilies.qXT_zero_subset_qSmall`: the local domains `𝔔_X(□, 0)` on the torus are
  small on `□̃⁹` with the constant `c_E`.
* `CoreLean.WalkFamilies.exists_analyticAt_gaugeYW_of_admissible`: `G_y` at an admissible
  background is holomorphic and bounded by `3 L⁴` on a polydisc of a radius depending on `G`, `h`
  and `r_M` only.

## References

* Core, the proof of `lem:remainder-local`, `def:walk-expansion`, `lem:background-admissible`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SequenceAverages WalkBridge WalkLocal RetainedUnit MultiscaleAverages RetainedGauge

variable {N : ℕ}

/-- **The quadruple of a pair is the moved quadruple with no move**: `(U, 0, 0, J)` is
`Quad.move U (0, 0, 0, J)`, the configuration `e^{ia₀·0}U = U`. -/
theorem Quad.ofPair_eq_move {S : SeqDom} (U : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S)) : Quad.ofPair U J = Quad.move U (0, 0, 0, J) := by
  simp only [Quad.ofPair, Quad.move, smul_zero, AverageHolo.moveC_zero]

variable [NeZero N]

omit [NeZero N] in
/-- **The local domains `𝔔_X(□, 0)` on the torus are small on `□̃⁹` with the constant `c_E`**
(`cor:landau-block-inverse`): `𝔔_X(□, 0) ⊆ 𝔔_Y(□, 0) ⊆ QSmall c_E 9 □`. -/
theorem qXT_zero_subset_qSmall {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    (G : GaugeGroup N) (ccube cE : ℝ) (RX : ℕ) (γ β : ℝ) (q : Cube S hM hR) :
    QXT (hM := hM) (hR := hR) G ccube cE RX γ β q 0 ⊆ QSmall G cE 9 q := fun _ hΦ ↦ by
  have hΦ := hΦ.1
  simp only [QY] at hΦ
  exact hΦ.2

/-- **The function of a point at an admissible background is holomorphic and bounded on a
polydisc** (Core, the proof of `lem:remainder-local`, "The gauge fixing and the Jacobian": `G_y` is
holomorphic on `g ‖A‖_∞ < r_*` with `|G_y| ≤ C L⁴ ‖B'‖²_∞`, `r_*` independent of `M`): for a
gauge group `G`, a half block size `h` with `L = 2h + 1 ≥ 28` and a radius `r_M > 0`, there are a
threshold `c > 0` and a radius `ρ > 0` with the following property.  For a sequence `S` with the
half block size `h`, the walk sequence of its order `n < k` with the block exponent `m_w`, under
upstream's size conditions of the walks, a family `𝔔` of local domains with `𝔔(□, 0)` small on
`□̃⁹` with the constant `c`, and a configuration `U` whose quadruple `(U, 0, 0, J)` is admissible
for `𝔔` on the torus: the function `G_y = gaugeYW` of every point `y` of `T^{(n+1)}` at the averages
`V^{(n)} = Mⁿ(U)` (`Vq`), for coarse bonds in `𝖼(𝒪)`, is holomorphic at every `A₀` with
`‖g A₀‖_∞ < ρ` and bounded there by `3 (2h + 1)⁴ = 3 L⁴`.

Upstream's `gaugeY_Y` with no move (`Quad.ofPair_eq_move`), on `Y_s` the torus; `ρ` is chosen so
that its two smallness conditions hold, and it depends on `G`, `h` and `r_M` only.  Off `Γ_{n+1}`
the function is zero.  The Core's bound `C L⁴ ‖B'‖²_∞` is not stated: `3 L⁴` is upstream's. -/
theorem exists_analyticAt_gaugeYW_of_admissible (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) {rM : ℝ} (hrM : 0 < rM) :
    ∃ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ}, n < S.k → ∀ (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw →
      8 ≤ S.R → 22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (J : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      Admissible hD RW 𝔔 Set.univ (Quad.ofPair U J) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n))
        (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) →
      ∀ (y : Site (nn (hS S) S.mT S.k (n + 1))) (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      ‖(g : ℂ) • A₀‖ < ρ →
        AnalyticAt ℂ (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k U n) g y) A₀ ∧
        ‖gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k U n) g y A₀‖ ≤
          3 * (2 * (hS S : ℝ) + 1) ^ 4 := by
  obtain ⟨c, Cb, c', hc, -, hc', HG⟩ :=
    gaugeY_Y G hGc (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) h h28 rM hrM
  -- the radius: `K ρ < a_7` and `K ρ + 2L³ C_ul (K ρ)² ≤ c'` for `K = 1 + 2L³C_b`
  set K := 1 + 2 * Lr h ^ 3 * Cb
  have hev : ∀ᶠ x : ℝ in 𝓝 0, K * x < a7 h rM ∧
      K * x + 2 * Lr h ^ 3 * (Cul h rM * (K * x) ^ 2) < c' := by
    refine (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_).and
      (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_)
    · simpa using a7_pos hrM
    · simpa using hc'
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨c, hc, ρ, hρ, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR8 h22 RW 𝔔 h𝔔 U J hadm cset bset hcO y
    g A₀ hA
  subst hSh
  by_cases hy : levelPoint S (n + 1) y ∈ S.Γ (n + 1)
  swap
  · have h0 : gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k U n) g y = 0 := by
      funext A
      simp only [gaugeYW, hy, ite_false, Pi.zero_apply]
    rw [h0]
    exact ⟨analyticAt_const, by simp only [Pi.zero_apply, norm_zero]; positivity⟩
  -- the two smallness conditions of `gaugeY_Y` at `x = ‖g A₀‖`
  have hx := hρ' (y := ‖(g : ℂ) • A₀‖) (by
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)])
  -- `gaugeY_Y` along the constant family `w ↦ (0, 0, 0, J)`
  have hU : (Quad.move U ((0, 0, 0, J) + (0 : ℂ →L[ℂ] _) 0)).U = U := by
    rw [map_zero, add_zero, ← Quad.ofPair_eq_move]
    rfl
  haveI : Fact (S.IsWide (Set.univ :
      Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))) := ⟨Or.inl rfl⟩
  have H := HG S rfl hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW) 𝔔 h𝔔 U (0, 0, 0, J)
    (W := ℂ) 0 cset bset hcO y hy (RW := RW) Set.univ (fun _ _ ↦ Set.mem_univ _) 0
    (by rwa [map_zero, add_zero, ← Quad.ofPair_eq_move]) g A₀ hx.1 hx.2.le
  -- the function of `A` is that of `(w, A)` along `A ↦ (0, A)`
  have hlin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) ↦ ((0 : ℂ), A)) A₀ :=
    analyticAt_const.prod analyticAt_id
  have hV : Vq (hS S) S.mT S.k U n =
      Vq (hS S) S.mT S.k (Quad.move U ((0, 0, 0, J) + (0 : ℂ →L[ℂ] _) 0)).U n :=
    congrArg (fun W : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ↦
      Vq (hS S) S.mT S.k W n) hU.symm
  constructor
  · convert H.1.comp hlin using 1
    funext A
    exact congrArg (fun V ↦ gaugeYW S n cset bset rM V g y A) hV
  · convert H.2 using 4

end WalkFamilies

end CoreLean
