module

public import CoreLean.WilsonLoop.Proof.CrossTotalRun
public import CoreLean.WilsonLoop.Proof.InsertionDeviation
public import CoreLean.WilsonLoop.Proof.RemainderSum
public import CoreLean.WilsonLoop.Proof.RunBackgroundPair
public import CoreLean.WilsonLoop.Proof.ScaleSums

/-!
# The total of the insertions at the stopping step — [WL] `eq:insertion-total`, `lem:term-bound`

[WL] `eq:insertion-total` puts, for an ensemble `𝒞` and the stopping step `K'`,

`I_*(𝒞) = P_{K'}(𝒞) [2 c_σ C_χ (1 + 2κ_s) B₃ S_w ρ̄ ε_{K'} / min(α_{0,K'}, α_{1,K'})
  + 2 C_{S'} ρ̄ S_wr(c_att N_q / M)] + A^×(𝒞)`,

with `S_w = Σ_{t ≥ 1} (t + 1)³ e^{-η_w t}`, `S_wr(b) = Σ_{i ≥ 0} L^i e^{-b L^i}`, a bound `ρ̄`
of the amplitudes `ρ_j` of the steps and the total `A^×(𝒞)` of the cross species
(`eq:cross-total`), and
`lem:term-bound` states that on the term `ℓ₀` the sum over the families is at most
`e^{I_*(𝒞)} - 1`.

This file defines `I_*(𝒞)` for the run of a tube setting and proves that step: for a dressed loop
of the class with the bounds of the run at the step `K'`, on a term without large-field regions,
the exponent of `eq:family-sum` (`DressedLoopForm.IsDressed.norm_familySum_le_of_plaqDev_le`) is
at most `I_*(𝒞)`.

## Main definitions

* `wrapSum`: `S_wr(b) = Σ_{i ≥ 0} L^i e^{-b L^i}`.
* `ParameterConstants.TubeSetting.insertionTotal`: `I_*(𝒞)`, as a function of the bound `e` of the
  plaquettes of the background in the units of the stopping step (see below).

## Main statements

* `ParameterConstants.TubeSetting.card_loopTraversals_loopPath_le`: the loops of an ensemble have
  at most `P_{K'}(𝒞)` traversals of the step `K'`.
* `ParameterConstants.TubeSetting.wrapBound_runBounds_le`: the wrapping term of the run is at
  most `2 C_{S'} ρ̄ S_wr(c_att N^{(K')} / M)`.
* `ParameterConstants.TubeSetting.sum_traversals_add_sum_crossBound_le_insertionTotal`: the
  deviation and wrapping terms summed over the traversals, plus the cross species with weights at
  most their growth factors, are at most `I_*(𝒞)`, for deviations at most `S_w e`.
* `ParameterConstants.TubeSetting.exponent_runBounds_le_insertionTotal`: the exponent of the class
  for the bounds of the run is at most `I_*(𝒞)`.
* `DressedLoopForm.IsDressed.norm_familySum_le_exp_insertionTotal_sub_one`: **[WL]
  `lem:term-bound` on `ℓ₀`**, `|Σ_{𝔅 ≠ ∅} Q w| ≤ e^{I_*(𝒞)} - 1`, from which the bound
  `|𝒲| ≤ |κ| e^{Σ_j ε_j} e^{I_*(𝒞)}` of the loop follows
  (`StoppingTerms.TrivialTermBound.norm_dressedLoop_le`).
* `ParameterConstants.ChainRunSetting.TermField.norm_familySum_le_exp_insertionTotal_sub_one`: the
  same at a field of the support of a term of a chain run without large-field regions, where the
  bound of the plaquettes of the background is that of the run.

## Implementation notes

* **The bound of the plaquettes of the background: `ε̄` and `ε`.**  [WL] takes
  `|∂U_{K'} - 1| ≤ 2 c_h (1 + 2κ_s) B₃ ε_{K'} L^{-2K'}` on `ℓ₀` from Core `lem:old-tests`(ii), which
  gives the factor `e = 2 c_σ (1 + 2κ_s) B₃ ε_{K'}` of `eq:insertion-total`.  That lemma bounds the
  backgrounds of the labels which a step forms.  Along a chain run the bound which is proved for
  the background of every term without large-field regions is
  `|∂U_n - 1| ≤ K_b ε̄_n (a₀/a_n)²` (Core `prop:history-regular`(ii),
  `ParameterConstants.ChainRunSetting.TermField.plaq_backgroundConfig_le`), with the threshold
  `ε̄_n` of the backgrounds of the cascade and `K_b = 3 B₃ + 5 C₃₄ + 5`, that is `e = K_b ε̄_n`.
  On a term with large-field regions a plaquette meeting `Ω_n` may lie in the layer `n - 1`, which
  costs one factor `L²`; the regular sum of every term is bounded with `e = L² max(K_b, 1) ε̄_n`
  (`ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le`).
  The definition therefore takes the number `e` with `(a_{K'}/a₀)² |∂U_{K'} - 1| ≤ e` as an
  argument, and the statements for a dressed loop of the class take that bound as a hypothesis.
  With either value `I_*(𝒞)` has the bound which
  [WL] uses (`eq:nonvanishing-quantities`, `Proof/InsertionTotalRate.lean`), since `ε̄_n` is
  `ĝ_n` times a power of `log ĝ_n⁻²`, as `ε_n` is.
* The period in `S_wr` is `N^{(K')}`, the number of the sites of the lattice of the step `K'` per
  side (`CubeSystem.cellNum`), for which the periods of the steps `j ≤ K'` are
  `N^{(j)} = N^{(K')} L^{K'-j}`; [WL] writes `N_q`.
* The bounds `ρ̄`, `𝔞̄`, `S^𝐑(ḡ)` of the amplitudes of the steps are numbers of the statements,
  with the inequalities at the steps as hypotheses, as in `Proof/CrossTotalRun.lean`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:sup-amplitudes`,
  `eq:insertion-total`, `eq:cross-total`, `lem:term-bound`.
* Core, `lem:old-tests`(ii), `prop:history-regular`(ii).
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The sum of the wrapping terms -/

/-- **`S_wr(b) = Σ_{i ≥ 0} L^i e^{-b L^i}`** ([WL], before `eq:insertion-total`). -/
def wrapSum (L b : ℝ) : ℝ := ∑' i : ℕ, L ^ i * Real.exp (-(b * L ^ i))

/-- The series `S_wr(b)` converges for `b > 0` and `L ≥ 2` ([WL] `lem:scale-sums`). -/
theorem summable_wrapSum {L b : ℝ} (hb : 0 < b) (hL : 2 ≤ L) :
    Summable fun i : ℕ ↦ L ^ i * Real.exp (-(b * L ^ i)) := by
  simpa using summable_scale_mul_exp one_pos hb hL

theorem wrapSum_nonneg {L : ℝ} (hL : 0 ≤ L) (b : ℝ) : 0 ≤ wrapSum L b :=
  tsum_nonneg fun i ↦ by positivity

/-- **The wrapping terms of the steps, summed** ([WL], the proof of `lem:term-bound`: "with
`i = K' - j` the last term of `eq:insertion-bound` is at most `2 C_{S'} ρ̄ Σ_{i ≥ 0} L^i
e^{-c_att N_q L^i/M}`"): `Σ_{1 ≤ j ≤ n} L^{n-j} ρ_j e^{-b L^{n-j}} ≤ ρ̄ S_wr(b)` for `ρ_j ≤ ρ̄`. -/
theorem sum_Icc_pow_mul_exp_le_wrapSum {L b : ℝ} (hb : 0 < b) (hL : 2 ≤ L) {n : ℕ} {ρ : ℕ → ℝ}
    {rhobar : ℝ} (h0 : 0 ≤ rhobar) (hρ : ∀ j ∈ Icc 1 n, ρ j ≤ rhobar) :
    ∑ j ∈ Icc 1 n, L ^ (n - j) * ρ j * Real.exp (-(b * L ^ (n - j))) ≤ rhobar * wrapSum L b := by
  have hL0 : (0 : ℝ) ≤ L := by linarith
  set f : ℕ → ℝ := fun i ↦ L ^ i * Real.exp (-(b * L ^ i)) with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i ↦ by positivity
  have hinj : Set.InjOn (fun j ↦ n - j) (Icc 1 n : Finset ℕ) := fun j hj j' hj' h ↦ by
    have := (mem_Icc.1 hj).2
    have := (mem_Icc.1 hj').2
    simp only at h
    omega
  calc ∑ j ∈ Icc 1 n, L ^ (n - j) * ρ j * Real.exp (-(b * L ^ (n - j)))
      ≤ ∑ j ∈ Icc 1 n, rhobar * f (n - j) := by
        refine sum_le_sum fun j hj ↦ ?_
        rw [mul_right_comm, mul_comm (L ^ (n - j) * _)]
        exact mul_le_mul_of_nonneg_right (hρ j hj) (hf0 _)
    _ = rhobar * ∑ i ∈ (Icc 1 n).image fun j ↦ n - j, f i := by
        rw [← mul_sum, sum_image hinj]
    _ ≤ rhobar * wrapSum L b :=
        mul_le_mul_of_nonneg_left ((summable_wrapSum hb hL).sum_le_tsum _ fun i _ ↦ hf0 i) h0

variable {N : ℕ} {G : GaugeGroup N}

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {Λ : ℝ}
  (c : DressedRunConstants Λ PC.A₁ PC.p₀) (x : ℕ → ℝ) {j₀ : ℕ}
  (E : Ensemble (S.cubeSystem.cellNum j₀) G)

/-- **The total of the insertions** ([WL] `eq:insertion-total`), for the ensemble `𝒞` on the
lattice `𝕋_q` of the order `j₀ = K - q`, the history `x`, the stopping step `K' ≤ j₀`, the bounds
`ρ̄`, `𝔞̄`, `S^𝐑(ḡ)` of the amplitudes of the steps, and a bound `e` of the plaquettes of the
background in the units of the step `K'`, `(a_{K'}/a₀)² |∂U_{K'} - 1| ≤ e`:

`I_*(𝒞) = P_{K'}(𝒞) [C_χ S_w ρ̄ e / min(α_{0,K'}, α_{1,K'}) + 2 C_{S'} ρ̄ S_wr(c_att N^{(K')}/M)]
  + A^×(𝒞)`,

with `S_w = Σ_{t ≥ 1} (t + 1)³ e^{-η_w t}` (`tailSum`), `S_wr` (`wrapSum`), the perimeter
`P_{K'}(𝒞) = a_{K'} P_q(𝒞)`, `a_{K'} = L^{j₀-K'}`, and the total `A^×(𝒞)` of the cross species
(`crossTotal`).  In [WL], `e = 2 c_σ (1 + 2κ_s) B₃ ε_{K'}`; on a chain run the bounds which are
proved are `e = K_b ε̄_{K'}` on the terms without large-field regions and
`e = L² max(K_b, 1) ε̄_{K'}` on every term (module docstring). -/
def insertionTotal (K' : ℕ) (e rhobar abar SR : ℝ) : ℝ :=
  E.perimeterSum * (L : ℝ) ^ (j₀ - K') *
      (c.Cχ * tailSum c.tailRate 1 * rhobar * e /
          min ((S.parameterSystem x).α₀ K') ((S.parameterSystem x).α₁ K') +
        2 * c.CS' * rhobar *
          wrapSum L (c.catt * S.cubeSystem.cellNum K' / S.cubeSystem.M)) +
    S.crossTotal c E K' abar SR

variable {S c x E} in
/-- `I_*(𝒞) ≥ 0` at a step `K' ≤ k` of the run. -/
theorem insertionTotal_nonneg {K' : ℕ} (hK' : K' ≤ S.k) {e rhobar abar SR : ℝ} (he : 0 ≤ e)
    (hρ : 0 ≤ rhobar) (habar : 0 ≤ abar) (hSR : 0 ≤ SR) :
    0 ≤ S.insertionTotal c x E K' e rhobar abar SR := by
  have := c.Cχ_nonneg
  have := c.CS'_nonneg
  have := tailSum_nonneg c.tailRate 1
  have := wrapSum_nonneg (Nat.cast_nonneg L)
    (c.catt * S.cubeSystem.cellNum K' / S.cubeSystem.M)
  have := lt_min ((S.parameterSystem x).α₀_pos K' hK') ((S.parameterSystem x).α₁_pos K' hK')
  have := crossTotal_nonneg (S := S) (c := c) (E := E) K' habar hSR
  unfold insertionTotal
  positivity

/-- The length of a path does not change when it is read on a lattice of the same size. -/
theorem _root_.CoreLean.WilsonLoop.length_cast_bonds {n m : ℕ} (h : n = m)
    (γ : List (Bond n)) : (h ▸ γ).length = γ.length := by
  subst h
  rfl

/-- The loop `C_c` of an ensemble has `L^{j₀} P(C_c)` bonds on the fine lattice. -/
theorem length_loopPath (hj : j₀ ≤ S.mT + S.k) (i : Fin E.loops.length) :
    (S.loopPath hj E i).length = L ^ j₀ * E.loops[i].1.perimeter := by
  rw [loopPath, List.length_map, length_refinePath]
  rfl

/-- **The traversals of the step `K'` of the loops of an ensemble** ([WL], the proof of
`lem:term-bound`: "the sum over the `P_{K'}(𝒞)` traversals of the step `K'`"): their number is at
most `P_{K'}(𝒞) = L^{j₀-K'} P_q(𝒞)`. -/
theorem card_loopTraversals_loopPath_le (hj : j₀ ≤ S.mT + S.k) {K' : ℕ} (hK : K' ≤ j₀) :
    (loopTraversals (S.loopPath hj E) (L ^ K')).card ≤ E.perimeterSum * L ^ (j₀ - K') := by
  have hs : 0 < L ^ K' := pow_pos S.cubeSystem.L_pos _
  refine (card_loopTraversals_le _ hs).trans (le_of_eq ?_)
  have key : ∀ s q : ℕ, 0 < s → (s * q + s - 1) / s = q := fun s q hs ↦
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega)
      (by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q s]; omega)
  have e : ∀ i : Fin E.loops.length,
      ((S.loopPath hj E i).length + L ^ K' - 1) / L ^ K' =
        E.loops[i].1.perimeter * L ^ (j₀ - K') := fun i ↦ by
    rw [S.length_loopPath E hj i,
      show L ^ j₀ = L ^ K' * L ^ (j₀ - K') by rw [← pow_add]; congr 1; omega, mul_assoc,
      key _ _ hs, mul_comm]
  rw [sum_congr rfl fun i _ ↦ e i, ← sum_mul, Ensemble.perimeterSum]
  congr 1
  rw [← Fin.sum_univ_getElem (E.loops.map fun p ↦ p.1.perimeter)]
  exact Fintype.sum_equiv (finCongr (List.length_map _).symm) _ _ fun i ↦ by simp

variable {S c x E} in
/-- **The wrapping term of the run** ([WL], the proof of `lem:term-bound`): the periods of the
torus in the units of the steps `j ≤ n` are `N^{(j)} = N^{(n)} L^{n-j}`, so that, for amplitudes
`ρ_j ≤ ρ̄` at the steps `1 ≤ j ≤ n`, the last term of `eq:insertion-bound` at the step `n` is at
most `2 C_{S'} ρ̄ S_wr(c_att N^{(n)}/M)`. -/
theorem wrapBound_runBounds_le {n : ℕ} (hn : n ≤ S.mT + S.k) (hL : 2 ≤ L) {rhobar : ℝ}
    (h0 : 0 ≤ rhobar)
    (hρ : ∀ j ∈ Icc 1 n, c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar) :
    (S.runBounds c x E n).wrapBound ≤ 2 * c.CS' * rhobar *
      wrapSum L (c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M) := by
  have hLpos : 0 < L := by omega
  have hM : (0 : ℝ) < S.cubeSystem.M := by exact_mod_cast pow_pos S.cubeSystem.L_pos _
  have hN : (0 : ℝ) < S.cubeSystem.cellNum n := by
    have : 0 < S.cubeSystem.cellNum n := by
      change 0 < 2 * S.cubeSystem.L ^ _
      exact Nat.mul_pos two_pos (pow_pos S.cubeSystem.L_pos _)
    exact_mod_cast this
  have hb : 0 < c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M := by
    have := c.catt_pos
    positivity
  have hcell : ∀ j ∈ Icc 1 n, (S.cubeSystem.cellNum j : ℝ) =
      S.cubeSystem.cellNum n * (L : ℝ) ^ (n - j) := fun j hj ↦ by
    exact_mod_cast S.cellNum_eq_cellNum_mul_pow (mem_Icc.1 hj).2 hn
  have key := sum_Icc_pow_mul_exp_le_wrapSum (L := (L : ℝ)) hb (by exact_mod_cast hL) h0 hρ
  calc (S.runBounds c x E n).wrapBound
      = 2 * c.CS' * ∑ j ∈ Icc 1 n, (L : ℝ) ^ (n - j) *
          c.params.rho ((S.parameterSystem x).coupling j) *
            Real.exp (-(c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M * (L : ℝ) ^ (n - j))) := by
        rw [runBounds_wrapBound, mul_sum]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hcell j hj]
        ring_nf
    _ ≤ 2 * c.CS' * (rhobar *
          wrapSum L (c.catt * S.cubeSystem.cellNum n / S.cubeSystem.M)) :=
        mul_le_mul_of_nonneg_left key (mul_nonneg zero_le_two c.CS'_nonneg)
    _ = _ := by ring

variable {S c x E} in
/-- **Summing the insertion bounds over the traversals and adding the cross species** ([WL], the
proof of `lem:term-bound`: "summing over the traversals and adding the cross species,
`Σ_𝔫 ν^{(K')}_𝔫 + A^×(𝒞) ≤ I_*(𝒞)`").  Let `K' ≤ k` be a step of the run with `K' ≤ j₀`, `L ≥ 3`,
let `ρ_j ≤ ρ̄` at the steps `j ≤ K'`, `𝔞_j ≤ 𝔞̄` and `𝔢̄(g_j) ≤ S^𝐑(ḡ)` at the steps
`1 ≤ j ≤ K'`, and, if `𝒞` has two loops or more, let `ν_× d_×/M ≥ 1` and `ν d_×/(2 u_⋆ M) ≥ 1`.
For deviations `D_𝔫 ≤ S_w e` at the traversals `𝔫` of the step `K'` (in the units of that step)
and weights `0 ≤ g_j ≤ 2^{K'-j+1}` of the cross species, the sum over the traversals of the
deviation and wrapping terms of `eq:insertion-bound` plus `Σ_j g_j A^×_j` is at most `I_*(𝒞)`.
The term `ℓ₀` (`exponent_runBounds_le_insertionTotal`) and the ordinary groups of every term
(`regularInsertionTotal_le_insertionTotal`) are the two cases. -/
theorem sum_traversals_add_sum_crossBound_le_insertionTotal (hj : j₀ ≤ S.mT + S.k) {K' : ℕ}
    (hK' : K' ≤ S.k) (hK : K' ≤ j₀) (hL : 3 ≤ L) {e rhobar abar SR : ℝ} (he : 0 ≤ e)
    (hρ : ∀ j ≤ K', c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 K', c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 K', rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    {D : Fin E.loops.length × ℕ → ℝ}
    (hD : ∀ 𝔫 ∈ loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ K'),
      D 𝔫 ≤ tailSum c.tailRate 1 * e)
    {g : ℕ → ℝ} (hg0 : ∀ j ∈ Icc 1 K', 0 ≤ g j) (hg : ∀ j ∈ Icc 1 K', g j ≤ 2 ^ (K' - j + 1))
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m)) :
    ∑ 𝔫 ∈ loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ K'),
          ((S.runBounds c x E K').devCoeff * D 𝔫 + (S.runBounds c x E K').wrapBound) +
        ∑ j ∈ Icc 1 K', g j * (S.runBounds c x E K').crossBound j ≤
      S.insertionTotal c x E K' e rhobar abar SR := by
  have hb := S.runBounds_nonneg c x E hK'
  have hρ0 : 0 ≤ rhobar := (c.params.rho_nonneg _).trans (hρ 0 (Nat.zero_le _))
  have hcard : ((loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ K')).card : ℝ) ≤
      E.perimeterSum * (L : ℝ) ^ (j₀ - K') := by
    exact_mod_cast S.card_loopTraversals_loopPath_le E hj hK
  have hwrap := wrapBound_runBounds_le (S := S) (c := c) (x := x) (E := E)
    (hK'.trans (Nat.le_add_left _ _)) (by omega) hρ0 fun j hj ↦ hρ j (mem_Icc.1 hj).2
  -- the bound of one traversal, and that it is nonnegative
  have hterm {D' : ℝ} (hD' : D' ≤ tailSum c.tailRate 1 * e) :
      (S.runBounds c x E K').devCoeff * D' + (S.runBounds c x E K').wrapBound ≤
        c.Cχ * tailSum c.tailRate 1 * rhobar * e /
            min ((S.parameterSystem x).α₀ K') ((S.parameterSystem x).α₁ K') +
          2 * c.CS' * rhobar *
            wrapSum L (c.catt * S.cubeSystem.cellNum K' / S.cubeSystem.M) :=
    add_le_add (runBounds_devCoeff_mul_le hK' he hD' (hρ K' le_rfl)) hwrap
  have hterm0 := (add_nonneg (mul_nonneg hb.devCoeff
    (mul_nonneg (tailSum_nonneg c.tailRate 1) he)) hb.wrapBound).trans (hterm le_rfl)
  rw [insertionTotal]
  refine add_le_add ?_ (sum_mul_crossBound_runBounds_le_crossTotal x K' le_rfl hK hL habar hSR
    hα hα' hg0 hg h₁ h₂)
  refine (sum_le_card_nsmul _ _ _ fun 𝔫 h𝔫 ↦ hterm (hD 𝔫 h𝔫)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard hterm0

variable {S c x E} in
/-- **The exponent of the class for the bounds of the run is at most `I_*(𝒞)`** ([WL], the proof
of `lem:term-bound`, "The term `ℓ₀`": "summing over the traversals and adding the cross species,
`Σ_𝔫 ν^{(K')}_𝔫 + A^×(𝒞) ≤ I_*(𝒞)`").  Let `K' ≤ k` be a step of the run with `K' ≤ j₀`, `L ≥ 3`,
let `ρ_j ≤ ρ̄` at the steps `j ≤ K'`, `𝔞_j ≤ 𝔞̄` and `𝔢̄(g_j) ≤ S^𝐑(ḡ)` at the steps
`1 ≤ j ≤ K'`, let `δ ≥ 0` be a bound of the deviations of the plaquettes of the background with
`(a_{K'}/a₀)² δ ≤ e`, and, if `𝒞` has two loops or more, let `ν_× d_×/M ≥ 1` and
`ν d_×/(2 u_⋆ M) ≥ 1`.  Then the exponent of
`DressedLoopForm.IsDressed.norm_familySum_le_of_plaqDev_le` for the bounds of the run at the step
`K'` and the loops of `𝒞` is at most `I_*(𝒞)`: the case of equal deviations and unit weights of
`sum_traversals_add_sum_crossBound_le_insertionTotal`. -/
theorem exponent_runBounds_le_insertionTotal (hj : j₀ ≤ S.mT + S.k) {K' : ℕ} (hK' : K' ≤ S.k)
    (hK : K' ≤ j₀) (hL : 3 ≤ L) {δ e rhobar abar SR : ℝ} (hδ : 0 ≤ δ)
    (hδe : ((L : ℝ) ^ K') ^ 2 * δ ≤ e)
    (hρ : ∀ j ≤ K', c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 K', c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 K', rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m)) :
    (loopTraversals (S.loopPath hj E) (S.cubeSystem.L ^ K')).card *
          ((S.runBounds c x E K').devCoeff * (((S.cubeSystem.L ^ K' : ℕ) : ℝ) ^ 2 *
            (tailSum c.tailRate 1 * δ)) + (S.runBounds c x E K').wrapBound) +
        ∑ j ∈ Icc 1 K', (S.runBounds c x E K').crossBound j ≤
      S.insertionTotal c x E K' e rhobar abar SR := by
  have hdev : ((S.cubeSystem.L ^ K' : ℕ) : ℝ) ^ 2 * (tailSum c.tailRate 1 * δ) ≤
      tailSum c.tailRate 1 * e := by
    rw [cubeSystem_L, Nat.cast_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hδe (tailSum_nonneg c.tailRate 1)
  have h := sum_traversals_add_sum_crossBound_le_insertionTotal hj hK' hK hL
    ((by positivity : (0 : ℝ) ≤ _).trans hδe) hρ habar hSR hα hα' (fun _ _ ↦ hdev)
    (g := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) (fun _ _ ↦ one_le_pow₀ one_le_two) h₁ h₂
  simpa only [sum_const, nsmul_eq_mul, one_mul] using h

end ParameterConstants.TubeSetting

namespace DressedLoopForm.IsDressed

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {Λ : ℝ}
  {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ : ℕ}
  {E : Ensemble (S.cubeSystem.cellNum j₀) G} {hj : j₀ ≤ S.mT + S.k} {K' : ℕ}
  {t : CoreTerm S.cubeSystem G K'} {d : Fin E.loops.length → ℕ}
  {π : ∀ i, UnitaryRep G (d i)} {F : DressedLoopForm t (S.loopPath hj E) (d := d)} {a : ℂ}
  {hG : G.LieInput}

/-- **[WL] `lem:term-bound`, the sum over the families on `ℓ₀`**: for a dressed loop of the class
with the bounds of the run at the step `K' ≤ k`, for the loops of the ensemble `𝒞`, on a term
without large-field regions whose background has, at a field `y` of the support, plaquettes with
`(a_{K'}/a₀)² |∂U_{K'} - 1| ≤ e`,

`|Σ_{𝔅 ≠ ∅} Q_{K'}(𝔅) w_{K'}(𝔅)| ≤ e^{I_*(𝒞)} - 1`

(`ParameterConstants.TubeSetting.insertionTotal`), under the conditions of
`ParameterConstants.TubeSetting.exponent_runBounds_le_insertionTotal` on the amplitudes of the
steps and on the distance of the loops.  In [WL], `e = 2 c_σ (1 + 2κ_s) B₃ ε_{K'}`; on a chain run
`e = K_b ε̄_{K'}`
(`ParameterConstants.ChainRunSetting.TermField.norm_familySum_le_exp_insertionTotal_sub_one`). -/
theorem norm_familySum_le_exp_insertionTotal_sub_one
    (h : F.IsDressed π c.toDressedLoopConstants (S.runBounds c x E K') a hG) (hΛ : 0 < Λ)
    (hK' : K' ≤ S.k) (hK : K' ≤ j₀) (hL : 3 ≤ L) (hZ : t.label.NoLargeFields) {y : t.Field}
    (hy : t.integrand y ≠ 0) {e rhobar abar SR : ℝ} (he : 0 ≤ e)
    (hU : ∀ p ∈ plaquettesMeeting (t.label.Ω K'),
      ((S.cubeSystem.L : ℝ) ^ K') ^ 2 * (plaqDev (t.backgroundField y) p : ℝ) ≤ e)
    (hρ : ∀ j ≤ K', c.params.rho ((S.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 K', c.params.amplitude (S.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 K', rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((S.parameterSystem x).coupling j) ≤ SR)
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / S.cubeSystem.M * ((L : ℝ) ^ (j₀ - K') * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * S.cubeSystem.M) * ((L : ℝ) ^ (j₀ - K') * m)) :
    ‖F.familySum π a hG y‖ ≤
      Real.exp (S.insertionTotal c x E K' e rhobar abar SR) - 1 := by
  have hLK : (0 : ℝ) < ((S.cubeSystem.L : ℝ) ^ K') ^ 2 := by
    have : (0 : ℝ) < S.cubeSystem.L := by exact_mod_cast S.cubeSystem.L_pos
    positivity
  have hU' : ∀ p ∈ plaquettesMeeting (t.label.Ω K'),
      (plaqDev (t.backgroundField y) p : ℝ) ≤ e / ((S.cubeSystem.L : ℝ) ^ K') ^ 2 :=
    fun p hp ↦ (le_div_iff₀' hLK).2 (hU p hp)
  refine (h.norm_familySum_le_of_plaqDev_le hΛ (S.runBounds_nonneg c x E hK') hZ hy
    (div_nonneg he hLK.le) hU').trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
  exact ParameterConstants.TubeSetting.exponent_runBounds_le_insertionTotal hj hK' hK hL
    (div_nonneg he hLK.le) (mul_div_cancel₀ e hLK.ne').le hρ habar hSR hα hα' h₁ h₂

end DressedLoopForm.IsDressed

namespace ParameterConstants.ChainRunSetting.TermField

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TermField) {Λ : ℝ}
  {c : DressedRunConstants Λ PC.A₁ PC.p₀} {x : ℕ → ℝ} {j₀ : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum j₀) G} {hj : j₀ ≤ Z.setting.mT + Z.setting.k}
  {d : Fin E.loops.length → ℕ} {π : ∀ i, UnitaryRep G (d i)}
  {F : DressedLoopForm z.term (Z.setting.loopPath hj E) (d := d)} {a : ℂ} {hG : G.LieInput}

/-- The bound `K_b ε̄_n` of the plaquettes of the background is nonnegative, if there is a term
without large-field regions. -/
theorem Kb_mul_cascadeBackgroundThreshold_nonneg (hZ : z.term.label.NoLargeFields) :
    0 ≤ Hc.Kb P.K.B₃ *
      PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n := by
  obtain ⟨p, hp⟩ : ∃ p : Fin 4 × Fin 4, p.1 ≠ p.2 := ⟨(0, 1), by decide⟩
  exact le_trans (mul_nonneg (by positivity) (NNReal.coe_nonneg _))
    (z.plaqDev_le_of_noLargeFields hZ 0 hp)

/-- **[WL] `lem:term-bound`, the sum over the families on `ℓ₀`, on a chain run**: at a field of
the support of a term of the step `n` without large-field regions, for a dressed loop of the class
with the bounds of the run at the step `n` and the loops of the ensemble `𝒞`,

`|Σ_{𝔅 ≠ ∅} Q_n(𝔅) w_n(𝔅)| ≤ e^{I_*(𝒞)} - 1`, with `e = K_b ε̄_n` in `I_*(𝒞)`

(`ParameterConstants.TubeSetting.insertionTotal`): the plaquettes of the background of the term
satisfy `(a_n/a₀)² |∂U_n - 1| ≤ K_b ε̄_n` (Core `prop:history-regular`(ii),
`plaqDev_le_of_noLargeFields`), with the threshold `ε̄_n` of the backgrounds of the cascade and
`K_b = 3 B₃ + 5 C₃₄ + 5`.  [WL] `eq:insertion-total` has `2 c_σ (1 + 2κ_s) B₃ ε_n` in the place
of `K_b ε̄_n` (from Core `lem:old-tests`(ii), which bounds the backgrounds of the labels formed by
a step). -/
theorem norm_familySum_le_exp_insertionTotal_sub_one
    (h : F.IsDressed π c.toDressedLoopConstants (Z.setting.runBounds c x E z.n) a hG)
    (hΛ : 0 < Λ) (hK : z.n ≤ j₀) (hL : 3 ≤ L) (hZ : z.term.label.NoLargeFields)
    {rhobar abar SR : ℝ}
    (hρ : ∀ j ≤ z.n, c.params.rho ((Z.setting.parameterSystem x).coupling j) ≤ rhobar)
    (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 z.n,
      c.params.amplitude (Z.setting.parameterSystem x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 z.n, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((Z.setting.parameterSystem x).coupling j) ≤ SR)
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * ((L : ℝ) ^ (j₀ - z.n) * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * Z.setting.cubeSystem.M) * ((L : ℝ) ^ (j₀ - z.n) * m)) :
    ‖F.familySum π a hG z.y‖ ≤
      Real.exp (Z.setting.insertionTotal c x E z.n
        (Hc.Kb P.K.B₃ *
          PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n)
        rhobar abar SR) - 1 := by
  refine h.norm_familySum_le_exp_insertionTotal_sub_one hΛ z.n_le hK hL hZ z.integrand_ne_zero
    (z.Kb_mul_cascadeBackgroundThreshold_nonneg hZ) (fun p hp ↦ ?_) hρ habar hSR hα hα' h₁ h₂
  exact z.plaqDev_le_of_noLargeFields hZ p.1
    (mem_plaquettesMeeting.1 hp).1.ne

end ParameterConstants.ChainRunSetting.TermField

end CoreLean.WilsonLoop
