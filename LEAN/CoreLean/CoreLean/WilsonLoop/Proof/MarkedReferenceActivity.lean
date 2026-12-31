module

public import CoreLean.WilsonLoop.Core.VacuumBound
public import CoreLean.WilsonLoop.Proof.MarkedSize

/-!
# The marked activity with the reference exponential — [WL] `lem:group-weight`

In the proof of [WL] `lem:group-weight` ("The other factors") the marked activity `H̃(M)` of a
marked polymer enters the product `eq:group-product` multiplied by the exponential `e^{-Ψ_∘(M)}`
of the reference gas. Its bound `eq:marked-size` has three amplitudes; the polymer vertex of
`eq:polymer-activity` has two, `c_a ρ_k` without touched members and `ϖ_k` otherwise, and the
factor `e^{c #(M)}` which pays for the exponential by Core `lem:fluctuation-kp`(ii).

## Main statements

* `MarkedWord.componentCount_pos`: a nonempty set of groups has a component.
* `MarkedWord.markedAmplitude_le`: `𝔞(M) ≤ 𝔞_v` in each of the three cases of
  `eq:marked-size`, for `max (a⁽¹⁾_k, (b_k/ε_H)²) ≤ α` and `b_k/ε_H ≤ ϖ_k ≤ 1`.
* `CubeGrid.IsVacuumBounded.norm_exp_neg_psi_le`: `|e^{-Ψ(M)}| ≤ e^{c #(M)}`.
* `MarkedWord.norm_exp_neg_psi_smul_le`: a tensor with the bound `eq:marked-size`, multiplied
  by `e^{-Ψ(M)}`, has the bound `eq:polymer-activity` without the cluster factors.
* `MarkedWord.norm_exp_neg_psi_smul_markedActivity_le`: the same for the marked activity of
  `prop:marked-size`, at an evaluation of case (b).

## Implementation notes

The vacuum activities `H₀` are any activities with the vacuum bound, at `κ ≥ κ_vac`: in [WL]
those of the reference point, which are also those of
`StepGroup.exists_clusterBounds_clusterWeight`.
The member bounds `f` are real numbers, nonnegative on the touched members; the product over the
touched members is not assumed positive. The union `M` need not be connected.

## References

[WL] `prop:marked-polymers`, `prop:marked-size`, `eq:marked-size`, `eq:marked-size-ca`,
`eq:vertex-constants`, `eq:polymer-activity`, `lem:group-weight`; Core `lem:fluctuation-kp`(ii).
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

open _root_.CoreLean.PolymerGrid Cubes

/-- **`|e^{-Ψ(M)}| ≤ e^{c #(M)}`** (Core `lem:fluctuation-kp`(ii), [WL] `lem:group-weight`), with
`c = (9/64) e^{-4κ}` (`CoreLean.PolymerGrid.cKP`), for vacuum-bounded activities at
`κ ≥ κ_vac`. -/
theorem CubeGrid.IsVacuumBounded.norm_exp_neg_psi_le {n : ℕ} [NeZero n] {g : CubeGrid n}
    {P : Finset (Finset g.Idx)} {H : P → ℂ} {κ : ℝ} (h : g.IsVacuumBounded κ H)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ) (M : Finset g.Idx) :
    ‖Complex.exp (-Psi P H M)‖ ≤ Real.exp (cKP κ * #M) := by
  rw [Complex.norm_exp, Complex.neg_re]
  exact Real.exp_le_exp.2 ((neg_le_abs _).trans
    ((Complex.abs_re_le_norm _).trans (h.norm_psi_le hP hκ M)))

namespace MarkedWord

variable {n : ℕ} {g : CubeGrid n} {J : Type} {U : Type*}
  (w : MarkedWord g J U) {s : Finset J}

/-- A nonempty set of groups has at least one component: `n(M) ≥ 1` in [WL]
`prop:marked-size`. -/
theorem componentCount_pos (hs : s.Nonempty) : 0 < w.componentCount s :=
  sum_pos (fun i _ ↦ card_pos.2 (w.nonempty i)) hs

variable [DecidableEq U] {a b ϖ α : ℝ}

/-- **`𝔞(M) ≤ 𝔞_v`** ([WL] `lem:group-weight`, "The other factors"): each of the three
amplitudes of `eq:marked-size` is at most the amplitude of `eq:polymer-activity`, `α` without
touched members and `ϖ` otherwise, for `max (a, b²) ≤ α` and `0 ≤ b ≤ ϖ ≤ 1`. In [WL],
`a = a⁽¹⁾_k`, `b = b_k/ε_H`, `ϖ = ϖ_k` and `α = c_a ρ_k` (`eq:marked-size-ca`). -/
theorem markedAmplitude_le (hs : s.Nonempty) (hb : 0 ≤ b) (hbϖ : b ≤ ϖ) (hϖ : ϖ ≤ 1)
    (hα : max a (b ^ 2) ≤ α) :
    w.markedAmplitude s a b ϖ ≤ if w.touched s = ∅ then α else ϖ := by
  have hn := w.componentCount_pos hs
  unfold markedAmplitude
  by_cases ht : w.touched s = ∅
  · simp only [ht, true_and, ↓reduceIte]
    split_ifs with h1
    · exact le_max_left _ _ |>.trans hα
    · have h2 : 2 ≤ w.componentCount s := by omega
      exact (pow_le_pow_of_le_one hb (hbϖ.trans hϖ) h2).trans (le_max_right _ _ |>.trans hα)
  · simp only [ht, false_and, ↓reduceIte]
    exact pow_le_of_le_one (hb.trans hbϖ) hϖ hn.ne'

/-- **The marked factor of a polymer vertex** ([WL] `lem:group-weight`, "The other factors"):
a tensor `Y` with the bound `eq:marked-size` of a marked activity, at the amplitudes `a`, `b`,
`ϖ`, the rate `κ'` of the cubes of the components and the rate `r` of the cubes of `M`,
multiplied by the exponential `e^{-Ψ(M)}` of vacuum-bounded activities, has the bound
`eq:polymer-activity` without the cluster factors: the amplitude `α` or `ϖ`, and the factor
`e^{c #(M)}` of Core `lem:fluctuation-kp`(ii) joined to `e^{-r #(M)}`. -/
theorem norm_exp_neg_psi_smul_le [NeZero n] {G : CubeGrid n} {P : Finset (Finset G.Idx)}
    {H₀ : P → ℂ} {M : Finset G.Idx} {f : U → ℝ} {κ κ' r : ℝ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {Y : V} (hs : s.Nonempty) (hP : ∀ Z ∈ P, Cubes.IsConn Z)
    (hκ : kappaVac ≤ κ) (hH₀ : G.IsVacuumBounded κ H₀) (hf : ∀ W ∈ w.touched s, 0 ≤ f W)
    (hb : 0 ≤ b) (hbϖ : b ≤ ϖ) (hϖ : ϖ ≤ 1) (hα : max a (b ^ 2) ≤ α)
    (hY : ‖Y‖ ≤ w.markedAmplitude s a b ϖ * Real.exp (-κ' * w.cubeCount s) *
      Real.exp (-r * #M) * ∏ W ∈ w.touched s, f W) :
    ‖Complex.exp (-Psi P H₀ M) • Y‖ ≤
      (if w.touched s = ∅ then α else ϖ) * Real.exp (-(r - cKP κ) * #M) *
        Real.exp (-κ' * w.cubeCount s) * ∏ W ∈ w.touched s, f W := by
  have hf₀ : 0 ≤ ∏ W ∈ w.touched s, f W := prod_nonneg hf
  have hY' : ‖Y‖ ≤ (if w.touched s = ∅ then α else ϖ) * Real.exp (-κ' * w.cubeCount s) *
      Real.exp (-r * #M) * ∏ W ∈ w.touched s, f W := by
    refine hY.trans ?_
    gcongr
    exact w.markedAmplitude_le hs hb hbϖ hϖ hα
  calc
    _ = ‖Complex.exp (-Psi P H₀ M)‖ * ‖Y‖ := norm_smul _ _
    _ ≤ Real.exp (cKP κ * #M) * ((if w.touched s = ∅ then α else ϖ) *
        Real.exp (-κ' * w.cubeCount s) * Real.exp (-r * #M) * ∏ W ∈ w.touched s, f W) :=
      mul_le_mul (hH₀.norm_exp_neg_psi_le hP hκ M) hY' (norm_nonneg _) (Real.exp_pos _).le
    _ = _ := by
      rw [show -(r - cKP κ) * (#M : ℝ) = -r * #M + cKP κ * #M by ring, Real.exp_add]
      ring

section Activity

variable [NeZero n] {G : CubeGrid n} {F W : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [MeasurableSpace F] [FiniteDimensional ℝ F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {T ι P : Type} {E : J → Type} [Fintype T]
  [DecidableEq T] [Fintype ι] [Fintype J] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [∀ i, MeasurableSpace (E i)]
  [∀ i, FiniteDimensional ℂ (E i)] [∀ i, BorelSpace (E i)]
  {K : FluctuationGeometry T ι J g.Idx} {D : FluctuationData T F P ι J E} {c : FibrePairing F W}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}
  {ν : Seminorm ℝ F} {𝓛 : Set P} {p : MarkedScales}

/-- **The marked activity with the reference exponential** ([WL] `lem:group-weight`, "The other
factors"): at an evaluation with the Core operators of case (b), including the background,
`‖e^{-Ψ(M)} H̃(M)‖` is at most the activity `eq:polymer-activity` of the polymer vertex without
the cluster factors,

`𝔞_v e^{c #(M)} e^{-κ' #(G_M)} e^{-r_κ #(M)} Π_{W ∈ 𝔅(M)} B_W`,

with `κ' = κ₁ - 3 - c_κ`, `r_κ = κ/360`, and `𝔞_v = α` without touched members, `ϖ = r'`
otherwise (`eq:vertex-constants`). The bound `eq:marked-size` is `norm_markedActivity_le`; the
amplitude `α` is any bound of `a⁽¹⁾_k` and `r²`, `c_a ρ_k` in [WL]
(`MarkedScales.singleAmplitude_le_amplitudeConst_mul_rho`). The activities `H₀` are any
vacuum-bounded activities at `κ_vac ≤ κ₀`, in [WL] those of the reference point. -/
theorem norm_exp_neg_psi_smul_markedActivity_le {M : Finset G.Idx}
    {γf CB CA δI X κ₁ r r' e κ₀ α : ℝ} {B : U → ℝ} {s : Finset J} {Q : Finset (Finset G.Idx)}
    {H₀ : Q → ℂ} (hc : IsActivityTermConstants.{0} c γf CB p.cA CA)
    (h : IsActivitySetting K D (PiTensorProduct.tprodL ℂ) ν 𝓛 p.κ p.E₀ p.εV p.t
      (4 * p.κ) δI p.M X p.cA CA)
    (hO : IsActivityOperatorsOn c K O M (4 * p.κ) 𝓛 γf (p.cA / p.M ^ 4) CB)
    (hA : IsActivitySumSetting g G K p.κ (4 * p.κ))
    (hp : p.DataConditions (G.side / g.side)) (hχ : D.IsEvenCutoffs) (hl : l ∈ 𝓛)
    (hM : IsInternallyMarked (K.markedCover g G) M)
    (hs : s = marksIn (K.markedCover g G) M)
    (hY : w.TensorEstimates s K D ν 𝓛 p.t κ₁ r r' e B)
    (hQ : ∀ Z ∈ Q, Cubes.IsConn Z) (hκ₀ : kappaVac ≤ κ₀) (hH₀ : G.IsVacuumBounded κ₀ H₀)
    (hr' : r' ≤ 1) (hα : max (p.singleAmplitude (G.side / g.side) r e) (r ^ 2) ≤ α) :
    ‖Complex.exp (-Psi Q H₀ M) • D.markedActivity K c O l M‖ ≤
      (if w.touched s = ∅ then α else r') * Real.exp (-(p.κ / 360 - cKP κ₀) * #M) *
        Real.exp (-(κ₁ - 3 - supportCost (G.side / g.side) p.κ) * w.cubeCount s) *
        ∏ u ∈ w.touched s, B u := by
  have hsn : s.Nonempty := hs ▸ hM.2.elim fun x _ ↦ ⟨x.1, x.2⟩
  exact w.norm_exp_neg_psi_smul_le hsn hQ hκ₀ hH₀ (fun u _ ↦ hY.member_nonneg u) hY.nonneg hY.le
    hr' hα (w.norm_markedActivity_le hc h hO hA hp hχ hl hM hs hY)

end Activity

end MarkedWord

end CoreLean.WilsonLoop
