import CoreLean.WilsonLoop.Core.GaussianTotal

/-!
# The one-loop total: the forms of the window and their estimates

Steps 1–3 of the proof of Supplement `S-prop:one-loop-window` write the polarisation of the
Gaussian total `ℒ_k` at a plane wave of momentum `p` as the sum of three forms, in the limit along
the chain `𝔗_∞` (`S-eq:window-identity` and its limit, Step 2):

* the symbol `Π_{F_k}(p)` of the functional of the top level, bounded on compact sets of momenta
  with `p ≢ 0`, `2p ≢ 0` (`S-prop:top-level`);
* the alias sum `Π_{-F_0}(B^*, B) = |T^{(k)}| Σ_l ⟨ĉ(l), Ψ̃_0(a_0(p + l)) ĉ(l)⟩` of the bare
  polarisation `Ψ̃_0` read on the curvatures `ĉ(l)` of the minimiser at the aliases
  (`S-eq:bare-from-top-definition`), which is `c ln(1/η_k²) ⟨B^*, Δ_k B⟩` up to `C_F(p)`
  (`S-prop:bare-from-top`);
* the sum over the levels `Π_{𝒥_k}(B^*, B) = Σ_m R_m(V_m)` of the forms of the symbols
  `Π^{(m-1)}_𝒥` of the terms of the current, read on the fields of the levels
  (`S-prop:current-total`), which is bounded.

This file defines the two forms in momentum space, for any symbols, states the properties of the
symbols which the source proves (`S-prop:bare-polarisation`, `S-prop:current-terms`) as named
predicates, proves `S-prop:current-total` from `S-lem:level-sums` and states
`S-prop:bare-from-top`; and it states Steps 1–2, the decomposition of the Gaussian total into the
three forms in the limit along the chain.  `Core/OneLoopWindow.lean` composes them into the one-loop
total (`exists_gaussianTotal_symbol_sub_oneLoop_le`).

## Main definitions

* `CoreLean.WilsonLoop.bareFromTopForm Ψ r p c`: `Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l)`, the form
  `|T^{(k)}|⁻¹ Π_{-F_0}(B^*, B)` of `S-eq:bare-from-top-definition` for a symbol `Ψ` of `2`-forms,
  `2r + 1 = L^k`, `a_0 = L^{-k}`.
* `CoreLean.WilsonLoop.currentTotalForm S k R q c`: `|T^{(k)}|⁻¹ Σ_{m ≤ k} R_m(V_m)` with the
  symbols `r_m = R_{m-1}` (`S-prop:current-total`).
* `CoreLean.WilsonLoop.IsBarePolarisationSymbol c Ψ`: `Ψ(ξ) = c ln(1/|ξ|²) + R_0(ξ)` with `R_0`
  bounded on `[-π, π]^4 \ 0` (the conclusion of `S-prop:bare-polarisation`).
* `CoreLean.WilsonLoop.IsCurrentTermSymbol R C`: the symbol annihilates the gradients and
  `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`, `‖R(θ)‖ ≤ C` (the conclusion of `S-prop:current-terms`).

## Main statements

* `norm_currentTotalForm_le`: **`S-prop:current-total`**, `|Π_{𝒥_k}| ≤ C_𝒥 |T^{(k)}| ‖B̂‖²`, from
  `S-lem:level-sums` (`norm_sum_symbolForm_levelField_le`).
* `exists_norm_bareFromTopForm_sub_le`: **`S-prop:bare-from-top`** (sorried).
* `exists_gaussianTotal_symbol_sub_windowForms_le`: **Steps 1–2 of `S-prop:one-loop-window`**,
  with the symbols of `S-prop:top-level`, `S-prop:bare-polarisation` and `S-prop:current-terms`
  (sorried).

## Implementation notes

* **The symbols are not yet defined.**  The source's symbols `Π_{F_k}(p)`, `Ψ̃_0` and
  `Π^{(j)}_𝒥` are the infinite-volume limits of the polarisations of the functionals `F_k`, `F_0`
  and `𝒥^{(j)}` on the Bloch cosets of `p` (`Core/OneLoopCosets.lean`: `blochLevelFunctional`,
  `blochCurrentTerm`), at the configuration `U(τ) = e^{i a_0 𝓗_k(τ B)}` in the Landau gauge.  These
  need the operators of the construction on the tori of the chain (`D_U`, the gauge invariant
  Hessian `h = (1 - Π_D) 𝐇 (1 - Π_D)`, the linearised averages `Q̃_j(U)`, the coarse gauge actions
  `D̄_j`, the restriction of `log Z^{(j)}` to the cosets) and the Landau-gauge configuration, which
  are not yet defined on our lattice.  Until they are, Steps 1–2 are stated with the three symbols
  existentially quantified, together with the properties which `S-prop:top-level`,
  `S-prop:bare-polarisation` and `S-prop:current-terms` prove of them: one statement, implied by
  the source's.  The two estimates whose proofs are reductions to those properties,
  `S-prop:bare-from-top` and `S-prop:current-total`, are stated and proved here for every symbol
  with the properties.
* **Amplitudes.**  As in `Core/GaussianTotal.lean`, the amplitude is one component `c ∈ ℂ^4` of the
  source's `B̂ ∈ (𝔤^c)^4` in an orthonormal basis of `𝔤`, `‖B̂‖² = nsq c`, and the forms are those
  of the source divided by `|T^{(k)}|`.
* **`2`-forms.**  The curvature `ĉ(l)` is indexed by all pairs `(μ, ν)`, with `‖ĉ‖² = ½ Σ_{μν}`;
  so the form of a symbol `Ψ` of `2`-forms is `½ ĉ^* Ψ ĉ`, and `Ψ = 1` gives `‖ĉ(l)‖²`.  The
  source's `Ψ̃_0` acts on `ran d̂`, where `ĉ(l)` lies; a symbol on the whole space with the same
  restriction (for instance `c ln(1/|ξ|²)` on the complement) has the same form and the same bound
  of `R_0`.  The diagonal unitary of `S-eq:bare-from-top-definition` which moves the phases of the
  `2`-forms commutes with the multiple of `1`, so the predicate holds for the conjugated symbol.

## References

* Supplement `S-prop:one-loop-window` (Steps 1–3, `S-eq:window-identity`,
  `S-eq:window-estimate`), `S-prop:top-level`, `S-prop:bare-from-top`
  (`S-eq:bare-from-top-definition`, `S-eq:bare-from-top`), `S-prop:bare-polarisation`
  (`S-eq:bare-polarisation`), `S-prop:current-total`, `S-prop:current-terms`, `S-lem:level-sums`,
  `S-lem:alias-summability`, `S-lem:infinite-volume`.
-/

open Filter Matrix CoreLean.MomentumSymbols CoreLean.MomentumMinimal
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The form of the bare polarisation seen from the level `k` -/

/-- **The form of the bare functional seen from the level `k`** (Supplement
`S-eq:bare-from-top-definition`, divided by `|T^{(k)}|`): for a symbol `Ψ` of `2`-forms,
`Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l)`, the sum over the aliases `p + l`, `l = 2πm`, `m ∈ box r`, of the
curvatures `ĉ(l)` of the minimiser (`aliasCurvature`), with the bare momenta `a_0(p + l)`,
`a_0 = (2r + 1)⁻¹ = L^{-k}`.  The factor `½` makes `½ ĉ^* ĉ = ‖ĉ‖² = Σ_{μ<ν} |ĉ_{μν}|²`. -/
def bareFromTopForm (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) (r : ℕ)
    (p : Fin 4 → ℝ) (c : Fin 4 → ℂ) : ℂ :=
  ∑ m ∈ box r, (1 / 2 : ℂ) * (star (fun x : Fin 4 × Fin 4 ↦ aliasCurvature r p c m x.1 x.2) ⬝ᵥ
    (Ψ (((2 * r + 1 : ℕ) : ℝ)⁻¹ • shift p m) *ᵥ fun x ↦ aliasCurvature r p c m x.1 x.2))

/-- **The form of the bare polarisation** (Supplement `S-prop:bare-polarisation`,
`S-eq:bare-polarisation`): `Ψ(ξ) = c ln(1/|ξ|²) · 1 + R_0(ξ)` with
`sup_{ξ ∈ [-π, π]^4 \ 0} ‖R_0(ξ)‖ < ∞`, `|ξ|² = Σ_μ ξ_μ²`.  The norm is the operator norm of
`ℂ^{4×4}`. -/
def IsBarePolarisationSymbol (c : ℝ)
    (Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ) : Prop :=
  ∃ C : ℝ, ∀ ξ : Fin 4 → ℝ, ξ ≠ 0 → (∀ μ, |ξ μ| ≤ Real.pi) →
    ‖Ψ ξ - ((c * Real.log (1 / ∑ μ, ξ μ ^ 2) : ℝ) : ℂ) • 1‖ ≤ C

/-- **The bare functional seen from the level `k`** (Supplement `S-prop:bare-from-top`,
`S-eq:bare-from-top`, divided by `|T^{(k)}|`): for a symbol `Ψ` of the form of
`S-prop:bare-polarisation` with the coefficient `c₀` and a compact set `𝒦` of momenta which does
not contain `0`, there is a number `C_F ≥ 0` such that for every `k`, with `2r + 1 = L^k`, every
`p ∈ 𝒦 ∩ [-π, π]^4` and every amplitude `c`,
`|Σ_l ½ ĉ(l)^* Ψ(a_0(p + l)) ĉ(l) - c₀ ln(1/η_k²) Δ̂_k(p)[c]| ≤ C_F |c|²`, `η_k = (2r + 1)⁻¹`.

The source states the bound with a number `C_F(p)` for each momentum `p ≠ 0` of `T^{(k)}`, which
depends on `p` through `|ln |p||` only, and takes its supremum over a compact set in Step 3 of
`S-prop:one-loop-window`; the statement here gives the uniform bound on every compact set of
`p ≠ 0` of `[-π, π]^4`, which contains the source's (`𝒦 = {p}`) and is the form Step 3 uses.

The proof (owed) is the source's: `ln(1/|ξ|²) = ln(1/η_k²) + ln(1/|p + l|²)`; the first term gives
`c₀ ln(1/η_k²) Σ_l ‖ĉ(l)‖² = c₀ ln(1/η_k²) Δ̂_k(p)[c]` (`S-lem:alias-summability`(i), here
`fibreEnergy_aliasMinimiser` with `aliasCurvature_eq`); the second is at most
`c₀ C'(p) (Σ_l |p + l|^{1/4} ‖ĉ(l)‖)² ≤ c₀ C'(p) C(1/4)² |c|²` (`S-eq:alias-summability`,
`sum_rpow_mul_aliasCurvatureNorm_le`); and `R_0` contributes at most
`sup ‖R_0‖ Δ̂_k(p)[c] ≤ sup ‖R_0‖ γ'_1 |v(p)|² |c|²` (`S-eq:coarse-action-bounds`).  It uses no
result of the maintainers' HOLD (Core §10–11): the lift of the bare polarisation to the level `k`
(`S-lem:level-lift`(iv), which rests on Core `thm:background-field` and `lem:minimal-sums`) is part
of Steps 1–2 (`exists_gaussianTotal_symbol_sub_windowForms_le`), not of this statement. -/
theorem exists_norm_bareFromTopForm_sub_le {c₀ : ℝ}
    {Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ}
    (hΨ : IsBarePolarisationSymbol c₀ Ψ) {𝒦 : Set (Fin 4 → ℝ)} (h𝒦 : IsCompact 𝒦)
    (h0 : (0 : Fin 4 → ℝ) ∉ 𝒦) :
    ∃ CF : ℝ, 0 ≤ CF ∧ ∀ r : ℕ, ∀ p ∈ 𝒦, (∀ μ, |p μ| ≤ Real.pi) → ∀ c : Fin 4 → ℂ,
      ‖bareFromTopForm Ψ r p c -
          ((c₀ * Real.log (((2 * r + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) *
            (star c ⬝ᵥ (minimalSymbol r p *ᵥ c))‖ ≤ CF * nsq c := by
  sorry

/-! ### The total of the terms of the current -/

/-- **The form of the total of the terms of the current** (Supplement `S-prop:current-total`,
divided by `|T^{(k)}|`): `|T^{(k)}|⁻¹ Σ_{m=1}^k R_m(V_m)` with the forms `R_m` of the levels
(`symbolForm`, `S-eq:level-form-symbol`) of the symbols `r_m = R_{m-1}`, read at the momenta `θ`
of `T^{(m)}` in its units, on the fields `V_m` of the levels which the plane wave `c e^{ip·y}` of
momentum `p = momentum q` of `T^{(k)}` induces (`levelField`). -/
def currentTotalForm (S : Scales) (k : ℕ) (R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ)
    (q : Site (S.cellNum k)) (c : Fin 4 → ℂ) : ℂ :=
  ((S.cellNum k : ℂ) ^ 4)⁻¹ *
    ∑ j : Fin k, symbolForm (fun θ ↦ R j (momentum θ)) (levelField S k (j + 1) q c)

/-- **The bounds of the symbol of a term of the current** (Supplement `S-prop:current-terms` and
steps (e), (f) of its proof): the symbol `R = Π^{(j)}_𝒥` annihilates the gradients on both sides,
`R(θ) v(θ) = 0 = v(θ)^* R(θ)` with `v(θ) = (e^{iθ_μ} - 1)_μ`, and `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`,
`‖R(θ)‖ ≤ C` for all `θ`, with `|θ|² = Σ_μ θ_μ²`. -/
structure IsCurrentTermSymbol (R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ) (C : ℝ) : Prop where
  /-- The symbol annihilates the pure gauge fields, on both sides (steps (e), (f), the symbol
  being Hermitian). -/
  annihilates : ∀ θ, (R θ).Annihilates (d1sym θ)
  /-- `‖R(θ)‖ ≤ C |θ|³` for `|θ| ≤ π`. -/
  norm_le_cube : ∀ θ, ∑ μ, θ μ ^ 2 ≤ Real.pi ^ 2 → ‖R θ‖ ≤ C * (∑ μ, θ μ ^ 2) ^ (3 / 2 : ℝ)
  /-- `‖R(θ)‖ ≤ C` for all `θ`. -/
  norm_le : ∀ θ, ‖R θ‖ ≤ C

/-- **The constant `C_𝒥` of `S-prop:current-total`**: `π² C(1/4)² C_R / (4(1 - L^{-1/2}))` with
`C_R = π^{1/2} C`, the source's `π^{5/2} C(1/4)² C / (4(1 - L^{-1/2}))`. -/
def currentTotalConst (L : ℕ) (C : ℝ) : ℝ :=
  Real.pi ^ 2 * aliasConst (1 / 4) ^ 2 * (C * (Real.pi ^ 2) ^ (1 / 4 : ℝ)) /
    (4 * (1 - (L : ℝ) ^ (-(2 * (1 / 4 : ℝ)))))

theorem currentTotalConst_nonneg {L : ℕ} (hL : 1 < L) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ currentTotalConst L C := by
  have : (L : ℝ) ^ (-(2 * (1 / 4 : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hL) (by norm_num)
  unfold currentTotalConst
  exact div_nonneg (by positivity) (by linarith)

/-- **The symbol of a term of the current has the relations `S-eq:level-symbols`** with `α = 1/4`,
`C_R = π^{1/2} C` and `ε = 0` on the momenta of a level (the proof of Supplement
`S-prop:current-total`, "The symbols"): `|θ|³ ≤ π^{1/2} |θ|^{5/2}` for `|θ| ≤ π` and
`1 ≤ π^{1/2} |θ|^{5/2}` for `|θ| ≥ π`. -/
theorem IsCurrentTermSymbol.isLevelSymbol {R : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ}
    (hR : IsCurrentTermSymbol R C) (hC : 0 ≤ C) (K : ℕ) [NeZero K] :
    IsLevelSymbol (fun θ : Site K ↦ R (momentum θ)) (1 / 4) (C * (Real.pi ^ 2) ^ (1 / 4 : ℝ))
      0 := by
  refine ⟨fun θ ↦ hR.annihilates _, fun θ _ ↦ ?_⟩
  set s := ∑ μ, momentum θ μ ^ 2
  have hs : 0 ≤ s := by positivity
  have hπ : 1 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [add_zero, show (1 + 1 / 4 : ℝ) = 5 / 4 by norm_num, mul_assoc]
  rcases le_total s (Real.pi ^ 2) with h | h
  · refine (hR.norm_le_cube _ h).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [show (3 / 2 : ℝ) = 1 / 4 + 5 / 4 by norm_num, Real.rpow_add' hs (by norm_num)]
    gcongr
  · refine (hR.norm_le _).trans (le_mul_of_one_le_right hC ?_)
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hπ (by norm_num))
      (Real.one_le_rpow (hπ.trans h) (by norm_num))

/-- **The total of the terms of the current** (Supplement `S-prop:current-total`, divided by
`|T^{(k)}|`): for symbols `R_j` with the bounds of `S-prop:current-terms` with a constant `C ≥ 0`,
`|T^{(k)}|⁻¹ |Σ_{m=1}^k R_m(V_m)| ≤ C_𝒥 ‖B̂‖²`, with `C_𝒥` independent of `k` and of the torus
(`currentTotalConst`), for every momentum `p ≠ 0` of `T^{(k)}`.  The proof is the source's:
the symbols have the relations `S-eq:level-symbols` with `α = 1/4` and `ε = 0`
(`IsCurrentTermSymbol.isLevelSymbol`), and `S-lem:level-sums` (`norm_sum_symbolForm_levelField_le`)
gives the bound.  It uses no result of the maintainers' HOLD; `S-prop:current-terms`, whose proof
rests on Core `def:unit-form` (Core §10–11, HOLD), enters only through the hypothesis on `R`, which
Steps 1–2 supply (`exists_gaussianTotal_symbol_sub_windowForms_le`). -/
theorem norm_currentTotalForm_le (S : Scales) {k : ℕ} (hk : k ≤ S.mT + S.k)
    {R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ j, IsCurrentTermSymbol (R j) C) {q : Site (S.cellNum k)} (hq : q ≠ 0)
    (c : Fin 4 → ℂ) :
    ‖currentTotalForm S k R q c‖ ≤ currentTotalConst S.L C * nsq c := by
  have hK : (0 : ℝ) < (S.cellNum k : ℝ) ^ 4 := pow_pos (Nat.cast_pos.2 (NeZero.pos _)) 4
  have h := norm_sum_symbolForm_levelField_le S hk (fun j : Fin k ↦ fun θ ↦ R j (momentum θ))
    (by norm_num) (by norm_num) (by positivity) le_rfl
    (fun j ↦ (hR j).isLevelSymbol hC (S.cellNum (j + 1))) hq c
  rw [currentTotalForm, norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hK]
  refine h.trans_eq ?_
  simp only [mul_zero, zero_div, add_zero, currentTotalConst]
  ring

/-! ### Steps 1–2: the decomposition of the Gaussian total -/

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **Steps 1–2 of the one-loop window** (Supplement `S-prop:one-loop-window`, Step 1:
`S-eq:window-identity` on each torus; Step 2: its limit along the chain), with the symbols of the
three functionals and their properties: there is a symbol `Ψ` of the bare polarisation
(`S-prop:bare-polarisation`, `IsBarePolarisationSymbol` with the one-loop coefficient `c`), and in
the regime there are symbols `R_j = Π^{(j)}_𝒥` of the terms of the current with the bounds of
`S-prop:current-terms` with one constant, and for every compact set `𝒦` of momenta with `p ≢ 0`
and `2p ≢ 0` modulo `2π` a number `C_T` (`S-prop:top-level`) such that for every step `n + 1` and
`p ∈ 𝒦` there is a matrix `T = Π_{F_{n+1}}(p)` with `‖T‖ ≤ C_T` and numbers `ε(m) → 0` with
`|c^* Π̂_ℒ(p) c - (c^* T c + Π_{-F_0}[c] + Π_{𝒥}[c])| ≤ ε(m) |c|²`
on every torus `𝕋_m` of the chain which admits the step and on which `p` is a momentum, for every
amplitude `c`, with the forms `bareFromTopForm` and `currentTotalForm` of the source.

This composes, in the form in which Step 3 uses them, the following steps of the source:
* Step 1: `S-prop:gaussian-total` (`ℒ_k = Σ_{j<k} log Z^{(j)} + const`), the gauge invariance of
  `Z^{(j)}` and `S-lem:level-lift`(i) (the passage to `U(τ) = e^{i a_0 𝓗_k(τB)}`), the
  decomposition into the Bloch cosets of `p` and the telescoping by `S-eq:current-term`
  (`sum_sum_log_eq_sumBlochLevelFunctional_add`, `Core/OneLoopCosets.lean`);
* Step 2: the block of the cosets `ℤp` tends to `0`; the coset sums of `F_k` converge to
  `Π_{F_k}(p)` (the proof of `S-prop:top-level`); those of `-F_0` and `𝒥^{(j)}` are read on the
  lifts `a_0 H_k B`, `a_{j+1} Q_{j+1} H_k B` (`S-lem:level-lift`(iv)) and converge to the alias
  sums (`S-lem:infinite-volume`, `tendsto_finiteVolumeSum`);
* the properties of the limits: `S-prop:top-level` (`‖Π_{F_k}(p)‖ ≤ C_T(𝒦)`),
  `S-prop:bare-polarisation` and `S-prop:current-terms` (with steps (e), (f) of its proof).

**HOLD.**  This statement depends on results of the maintainers' HOLD: `S-lem:level-lift`(i) and
(iv) rest on Core `thm:background-field` (l.6931) and `lem:minimal-sums`; `S-prop:top-level` on
Core `thm:background-field` through `S-lem:top-taylor`; `S-prop:current-terms` on Core
`def:unit-form` (l.7796).  It is left as a sorry.

**Deviation.**  The source's symbols are definite objects, the limits of the polarisations of
`F_k`, `F_0` and `𝒥^{(j)}` on the cosets at `U(τ)`; they are existentially quantified here, since
the operators of the construction on the tori of the chain and the Landau-gauge configuration
`U(τ)`, from which they are built, are not yet defined (see the module docstring).  The statement
is implied by the source's; splitting it into its three propositions needs those definitions. -/
theorem exists_gaussianTotal_symbol_sub_windowForms_le [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) :
    ∃ Ψ : (Fin 4 → ℝ) → Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ,
      IsBarePolarisationSymbol G.oneLoopCoefficient Ψ ∧
      ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ CJ : ℝ, 0 ≤ CJ ∧
        ∃ R : ℕ → (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℂ, (∀ j, IsCurrentTermSymbol (R j) CJ) ∧
        ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
          (∀ p ∈ 𝒦, (fun i ↦ (p i : Real.Angle)) ≠ 0 ∧
            (fun i ↦ ((2 * p i : ℝ) : Real.Angle)) ≠ 0) →
          ∃ CT : ℝ, 0 ≤ CT ∧ ∀ n : ℕ, ∀ p ∈ 𝒦, ∃ T : Matrix (Fin 4) (Fin 4) ℂ, ‖T‖ ≤ CT ∧
            ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
              ∀ m : ℕ, (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
                ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), momentum q = p →
                  ∀ c : Fin 4 → ℂ,
                    ‖star c ⬝ᵥ (polarisationSymbol (P.gaussianTotal n m) (planeWave q) *ᵥ c) -
                        (star c ⬝ᵥ (T *ᵥ c) + bareFromTopForm Ψ (Blocks.half L (n + 1)) p c +
                          currentTotalForm (P.chainScales n m) (n + 1) R q c)‖ ≤
                      ε m * nsq c := by
  sorry

end CoreLean.WilsonLoop
