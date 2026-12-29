module

public import CoreLean.OpNorm
public import CoreLean.WilsonLoop.Core.CoarseLoop
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.WilsonLoop.Lattice.StraightComposition
public import CoreLean.WilsonLoop.Proof.Observable
public import CoreLean.WilsonLoop.Proof.ObservableCast
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The Wilson loops of a nearly flat field and of its average — [WL] `cor:background-stopping`

At the stopping step `K'` the leading words of the dressed loop on the term `ℓ₀` are the Wilson
loops `χ_i(U_{K'}(V)(C_i))` of the background field, a field of the fine lattice, while the leading
term of the identity at the stopping scale contains the Wilson loops `W_{χ_i}(C_i; V)` of the field
`V = M^{K'}(U_{K'}(V))` of the lattice `𝕋_{j_q}` ([WL] `sec:coarse-loop`).  The fine plaquettes of
the background are within `2 B₃ ε_{K'} L^{-2K'}` of `1` in the Hilbert–Schmidt norm (Core
`lem:old-tests`(ii)), and [WL] `lem:coarse-loop` gives ([WL] `cor:background-stopping`)

`|χ_i(U_{K'}(C_i)) - W_{χ_i}(C_i; V)| ≤ e^{x(C_i)} - 1`,
`|∏ᵢ χ_i(U_{K'}(C_i)) - W_𝒞(V)| ≤ ∑ᵢ (e^{x(C_i)} - 1)`,

with `x(C) = 2 c_π a₄ c_h (1 + 2κ_s) B₃ P_{K'}(C) ε_{K'}`, if
`2 a₄ c_h (1 + 2κ_s) B₃ ε_{K'} ≤ min (1/10, log (1 + r_G))` (`eq:chart-stopping`).

This file proves these as statements of lattice gauge theory: for an ensemble of loops of a
lattice with `n` sites per side, read on the lattice `s` times finer (in [WL] the lattice
`𝕋_{j_q}`, `s = L^{j_q - q}`, on which a loop `C` has `P_{K'}(C) = s P_q(C)` bonds), and *every*
field `U` with values in `G` of the lattice `k` steps finer again whose plaquettes are within
`b L^{-2k}` of `1` in the Hilbert–Schmidt norm, with `a₄ c_h b ≤ min (1/10, log (1 + r_G))`.  [WL]
applies them to the background, with `k = K'` and `b = 2 (1 + 2κ_s) B₃ ε_{K'}`.

## Main statements

* `CoreLean.WilsonLoop.Loop.hol_cast_eq_hol_refinePathPow`: the Wilson loop of a field of the
  lattice `k` steps finer, read on the lattice `L^k s` times finer than that of the loop.
* `CoreLean.WilsonLoop.Loop.norm_character_hol_sub_character_hol_averagePow_le_exp`:
  [WL] `eq:coarse-loop` for a loop read on the lattice `s` times finer.
* `CoreLean.WilsonLoop.plaqBound_of_plaqDev_le`: plaquettes within `β` of `1` in the
  Hilbert–Schmidt norm are within `c_h β` of `1` in the operator norm, `c_h = √N`.
* `CoreLean.WilsonLoop.Loop.norm_character_hol_sub_character_hol_averagePow_le_of_plaqDev_le`:
  **[WL] `eq:background-stopping`**.
* `CoreLean.WilsonLoop.Ensemble.norm_castObservable_sub_observable_averagePow_le`:
  **[WL] `cor:background-stopping`** for the observable of an ensemble.

## Implementation notes

* [WL] states the corollary "on the term `ℓ₀`, for every real `V` in the support of `ϱ_{ℓ₀}`";
  the leading words `f^{(i)}_{K'}` and the background are not yet defined in Lean
  (`ParameterConstants.TubeSetting.StoppingTermsData`).  Here the statement is for every field
  with the plaquette bound which the proof of [WL] takes from Core `lem:old-tests`(ii), so that it
  applies to the background once that is defined.
* `L ≥ 15` in the place of `L ≥ 21`, as in `Core/CoarseLoop.lean`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:coarse-loop`,
  `lem:coarse-loop`, `cor:background-stopping`, `eq:chart-stopping`, `eq:background-stopping`.
* Core, `lem:old-tests`(ii), `lem:norms`(i).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open LatticePaths

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Plaquettes close to `1` in the Hilbert–Schmidt norm are close to `1` in the operator norm**
(Core `lem:norms`(i), `‖X‖ ≤ c_h |X|` with `c_h = √N`): if `|V(∂p) - 1| ≤ β` for every plaquette,
then `‖V(∂p) - 1‖ ≤ √N β`. -/
theorem plaqBound_of_plaqDev_le {n : ℕ} [NeZero n] {V : GField G n} {β : ℝ}
    (h : ∀ p : Site n × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 → (plaqDev V p : ℝ) ≤ β) :
    PlaqBound V.toConfig Set.univ (Real.sqrt N * β) := fun μ ν x hμν _ ↦
  (opNorm_le_sqrt_mul_hs _).trans
    (mul_le_mul_of_nonneg_left (h (x, μ, ν) hμν) (Real.sqrt_nonneg _))

/-- **The Wilson loop of a field of the lattice `k` steps finer**: for a loop `C` of the lattice
with `n` sites per side and a gauge field `U` of the lattice `k` steps finer than the lattice
with `s n` sites per side, the transport of `U`, read as a field of the lattice with `L^k s n`
sites per side, around `C` is the transport of `U` around `C` read first on the lattice `s` times
finer and then on the lattice `k` steps finer. -/
theorem Loop.hol_cast_eq_hol_refinePathPow {L n : ℕ} [NeZero L] [NeZero n] (s : ℕ)
    [NeZero (s * n)] (k : ℕ)
    (U : GField G (fineSize L (s * n) k)) (h : fineSize L (s * n) k = L ^ k * s * n)
    (C : Loop n) :
    C.hol (L ^ k * s) (U.cast h) = U.hol (refinePathPow L k (refinePath s C.bonds)) := by
  have h₁ : fineSize L (s * n) k = L ^ k * (s * n) := fineSize_eq L (s * n) k
  have h₂ : L ^ k * (s * n) = L ^ k * s * n := (mul_assoc _ _ _).symm
  have : NeZero (L ^ k * (s * n)) := ⟨h₁ ▸ NeZero.ne (fineSize L (s * n) k)⟩
  rw [GField.hol_refinePathPow k U h₁, GField.hol_refinePath_refinePath (L ^ k) s _ h₂,
    GField.cast_cast]
  rfl

section CoarseLoop

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ} [NeZero L]

include hr in
/-- **[WL] `eq:coarse-loop` for a loop read on a finer lattice.**  Let `L ≥ 15` be odd, `C` a loop
of the lattice with `n` sites per side, read on the lattice `s` times finer, and `U` a gauge field
with values in `G` of the lattice `k` steps finer again, whose plaquettes are all within `t` of
`1`, with `a₄ L^{2k} t ≤ min (1/10, log (1 + r_G))`.  Then for every irreducible unitary
representation `π` with the character `χ`,
`|χ(U(C)) - χ((M^k U)(C))| ≤ e^{c_π a₄ (s P) L^{2k} t} - 1`, `P` the number of the bonds of `C`
(`norm_character_hol_sub_character_hol_averagePow_le_exp` for the path of `s P` bonds). -/
theorem Loop.norm_character_hol_sub_character_hol_averagePow_le_exp (hL : Odd L)
    (hL15 : 15 ≤ L) (k : ℕ) {n : ℕ} [NeZero n] (s : ℕ) [NeZero (s * n)]
    {U : GField G (fineSize L (s * n) k)} {t : ℝ} (hU : PlaqBound U.toConfig Set.univ t)
    (ht : 0 ≤ t) (hs : a₄ * (L : ℝ) ^ (2 * k) * t ≤ min (1 / 10) (Real.log (1 + r)))
    (h : fineSize L (s * n) k = L ^ k * s * n) (C : Loop n) (π : Irrep G) :
    ‖π.character (C.hol (L ^ k * s) (U.cast h)) -
        π.character (C.hol s (averagePow G hr L k U))‖ ≤
      Real.exp (π.repConst * a₄ * (s * C.perimeter : ℕ) * (L : ℝ) ^ (2 * k) * t) - 1 := by
  rw [Loop.hol_cast_eq_hol_refinePathPow s k U h C]
  have e := _root_.CoreLean.WilsonLoop.norm_character_hol_sub_character_hol_averagePow_le_exp hr
    hL hL15 k hU ht hs π (refinePath s C.bonds)
  rw [length_refinePath] at e
  exact e

include hr in
/-- **[WL] `cor:background-stopping`, `eq:background-stopping`**, for one loop.  Let `L ≥ 15` be
odd, `C` a loop of the lattice with `n` sites per side, read on the lattice `s` times finer (on
which it has `s P` bonds), and `U` a gauge field with values in `G` of the lattice `k` steps finer
again, whose plaquettes are within `b L^{-2k}` of `1` in the Hilbert–Schmidt norm, with
`a₄ c_h b ≤ min (1/10, log (1 + r_G))`, `c_h = √N` (`eq:chart-stopping`).  Then for every
irreducible unitary representation `π` with the character `χ`,
`|χ(U(C)) - χ((M^k U)(C))| ≤ e^{x} - 1` with `x = c_π a₄ c_h b (s P)`.

In [WL], `U = U_{K'}(V)` is the background on the term `ℓ₀`, `M^{K'} U = V`, `k = K'`,
`b = 2 (1 + 2κ_s) B₃ ε_{K'}` (Core `lem:old-tests`(ii)) and `s P = P_{K'}(C)`. -/
theorem Loop.norm_character_hol_sub_character_hol_averagePow_le_of_plaqDev_le (hL : Odd L)
    (hL15 : 15 ≤ L) (k : ℕ) {n : ℕ} [NeZero n] (s : ℕ) [NeZero (s * n)]
    {U : GField G (fineSize L (s * n) k)} {b : ℝ} (hb : 0 ≤ b)
    (hU : ∀ p : Site (fineSize L (s * n) k) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 →
      (plaqDev U p : ℝ) ≤ b / (L : ℝ) ^ (2 * k))
    (hs : a₄ * Real.sqrt N * b ≤ min (1 / 10) (Real.log (1 + r)))
    (h : fineSize L (s * n) k = L ^ k * s * n) (C : Loop n) (π : Irrep G) :
    ‖π.character (C.hol (L ^ k * s) (U.cast h)) -
        π.character (C.hol s (averagePow G hr L k U))‖ ≤
      Real.exp (π.repConst * a₄ * Real.sqrt N * b * (s * C.perimeter : ℕ)) - 1 := by
  have hLpos : (0 : ℝ) < (L : ℝ) ^ (2 * k) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have e : a₄ * (L : ℝ) ^ (2 * k) * (Real.sqrt N * (b / (L : ℝ) ^ (2 * k))) =
      a₄ * Real.sqrt N * b := by
    field_simp
  have key := Loop.norm_character_hol_sub_character_hol_averagePow_le_exp hr hL hL15 k s
    (plaqBound_of_plaqDev_le hU) (by positivity) (by rw [e]; exact hs) h C π
  refine key.trans_eq ?_
  congr 2
  field_simp

include hr in
/-- **[WL] `cor:background-stopping`** for the observable of an ensemble.  Let `L ≥ 15` be odd,
`𝒞` an ensemble of loops of the lattice with `n` sites per side, read on the lattice `s` times
finer, and `U` a gauge field with values in `G` of the lattice `k` steps finer again, whose
plaquettes are within `b L^{-2k}` of `1` in the Hilbert–Schmidt norm, with
`a₄ c_h b ≤ min (1/10, log (1 + r_G))`, `c_h = √N` (`eq:chart-stopping`).  Then
`|W_𝒞(U) - W_𝒞(M^k U)| ≤ ∑ᵢ (e^{x(Cᵢ)} - 1)` with `x(C) = c_π a₄ c_h b (s P(C))`:
the product of the Wilson loops of `U` differs from the observable of its `k`-fold average by at
most the sum of the bounds of the loops (`|∏ᵢ aᵢ - ∏ᵢ bᵢ| ≤ ∑ᵢ |aᵢ - bᵢ|` for numbers of modulus
at most one).

In [WL], `∏ᵢ f^{(i)}_{K'} = W_𝒞(U_{K'}(V))` is the product of the leading words on the term `ℓ₀`
and `W_𝒞(V)` the observable of the leading term of `eq:stopping-identity-leading`. -/
theorem Ensemble.norm_castObservable_sub_observable_averagePow_le (hL : Odd L) (hL15 : 15 ≤ L)
    (k : ℕ) {n : ℕ} [NeZero n] (s : ℕ) [NeZero (s * n)] {U : GField G (fineSize L (s * n) k)}
    {b : ℝ} (hb : 0 ≤ b)
    (hU : ∀ p : Site (fineSize L (s * n) k) × Fin 4 × Fin 4, p.2.1 ≠ p.2.2 →
      (plaqDev U p : ℝ) ≤ b / (L : ℝ) ^ (2 * k))
    (hs : a₄ * Real.sqrt N * b ≤ min (1 / 10) (Real.log (1 + r)))
    (h : fineSize L (s * n) k = L ^ k * s * n) (E : Ensemble n G) :
    ‖E.castObservable (L ^ k * s) h U - E.observable s (averagePow G hr L k U)‖ ≤
      (E.loops.map fun p ↦
        Real.exp (p.2.repConst * a₄ * Real.sqrt N * b * (s * p.1.perimeter : ℕ)) - 1).sum := by
  refine (List.norm_prod_map_sub_prod_map_le E.loops
    (fun p _ ↦ p.2.norm_character_le_one _) (fun p _ ↦ p.2.norm_character_le_one _)).trans ?_
  exact List.sum_le_sum fun p _ ↦
    Loop.norm_character_hol_sub_character_hol_averagePow_le_of_plaqDev_le hr hL hL15 k s hb hU hs
      h p.1 p.2

end CoarseLoop

end WilsonLoop

end CoreLean
