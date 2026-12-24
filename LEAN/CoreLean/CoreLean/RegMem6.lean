module

public import CoreLean.RegMem5
public import CoreLean.CubeBall

@[expose] public section

/-! # `lem:regular-membership`(iii): the plaquettes of the pair

BALABAN_CORE.tex (`959793639893`), proof of `lem:regular-membership`, the conditions (ii) and (iii): "Let `p` be a
plaquette of `X` … `a_j‖A'(b)‖ ⩽ n'` on the bonds of `p`, the differences of `A'` at `x` which are formed on the bonds
of `p` are at most `n'a_j^{−2}`, and `√Nt, n' ⩽ 1/512`. So Corollary `cor:moved-plaquette`, with the configuration
`U`, the form `A'`, the unit `a_j`, and `ρ ≔ n'`, gives `‖𝐔(∂p) − U(∂p)‖ ⩽ 10n'(a₀/a_j)²`, and therefore
`|𝐔(∂p) − id| ⩽ (t + 10√Nn')(a₀/a_j)² ⩽ α₀(a₀/a_j)²` (Lemma `lem:norms`(i))."

For a pair `(𝐔, 𝐉)` on the bonds of a set `X` with `𝐔 = e^{ia₀A'}U`: `pairConfig = move U A' a₀` (`pairConfig_eq_move'`),
and `|𝐔(∂p) − id| ⩽ (t + 10ρ)(a₀/a_j)²` at the plaquettes of `X` (`space_moved_plaq`; the normalised Hilbert–Schmidt
norm is at most the operator norm, `hs_le_opNorm`, so the factor `√N` of the core is not needed). This is
`cube_moved_plaq` for a general set and scale.
* `pairConfig_eq_move'`, `space_moved_plaq`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
/-- **The configuration of a pair `𝐔 = e^{ia₀A'}U` on the bonds of `X` is `e^{ia₀A'}U`.** -/
theorem pairConfig_eq_move' (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    (U : SupportedConfig S (fineSet S X) N) (A' : XBonds S X → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) :
    pairConfig S q = MovedPlaquette.move (supportedConfigValue S (fineSet S X) U) (formValue S X A') (a0 S) := by
  funext μ x
  by_cases h : (μ, x) ∈ supportBondSet S (fineSet S X)
  · simp only [pairConfig, supportedConfigValue, MovedPlaquette.move, formValue, dite_eq_left h, smul_smul, hrep]
  · simp only [pairConfig, supportedConfigValue, MovedPlaquette.move, formValue, dite_eq_right h, smul_zero, expU_zero,
      mul_one]

/-- **The plaquettes of `e^{ia₀A'}U` in `X`** for `a_j‖A'(b)‖ ⩽ ρ` and `a_j²‖∇_UA'‖ ⩽ ρ` (see the module
documentation). -/
theorem space_moved_plaq {G : GaugeGroup N} (S : SeqDom) {X : Set (Tor (ellT S.L S.mT))} (j : ℕ)
    {U : SupportedConfig S (fineSet S X) N} (hU : ∀ b, U b ∈ G.carrier) {t : ℝ} (ht : 0 ≤ t)
    (hplU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
      hs ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : Mat) - 1) ≤ t * (a0 S / sp S.L S.k j) ^ 2)
    (q : PairOn (N := N) S X) (A' : XBonds S X → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hA : sp S.L S.k j * sup1On S X (formValue S X A') ≤ ρ)
    (hD : sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) (formValue S X A') ≤ ρ)
    (hsm : Real.sqrt N * t ≤ 1 / 512) (hρs : ρ ≤ 1 / 512)
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hμν : μ ≠ ν) (hP : PlaqIn (fineSet S X) μ ν x) :
    hs ((plaq (pairConfig S q) μ ν x : Mat) - 1) ≤ (t + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 := by
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
  have hle : a0 S ≤ sp S.L S.k j := by
    unfold sp a0
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
    have h2 := eta_pos (k := S.k) S.Lpos
    nlinarith only [h1, h2]
  have hUG : LatticeKappa.IsGField G (supportedConfigValue S (fineSet S X) U) := fun κ y => by
    unfold supportedConfigValue
    split_ifs
    · exact hU _
    · exact G.carrier.one_mem
  have hbond : ∀ κ (y : Site (SequenceAverages.N0 S)), (κ, y) ∈ supportBondSet S (fineSet S X) →
      sp S.L S.k j * ‖formValue S X A' κ y‖ ≤ ρ := fun κ y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) =>
      q.2 ∈ bondsOf (fineSet S X) q.1) (f := fun q => ‖formValue S X A' q.1 q.2‖)
      (a := (κ, y)) hy) hsp.le).trans hA
  have hgrad : ∀ κ ν' (y : Site (SequenceAverages.N0 S)), PlaqIn (fineSet S X) κ ν' y →
      sp S.L S.k j ^ 2 * ‖MovedPlaquette.Dcov (supportedConfigValue S (fineSet S X) U)
        (formValue S X A') (a0 S) κ ν' y‖ ≤ ρ := fun κ ν' y hy =>
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) =>
      PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
      (f := fun q => ‖Transports.gradU (aC S) (supportedConfigValue S (fineSet S X) U)
        (formValue S X A') (q.1, q.2.1) q.2.2‖) (a := (κ, ν', y)) hy) (sq_nonneg _)).trans hD
  have hb1 := hbond μ x ⟨hP.1, hP.2.1⟩
  have hb2 := hbond ν (x + unit _ μ) ⟨hP.2.1, hP.2.2.2⟩
  have hb3 := hbond μ (x + unit _ ν) ⟨hP.2.2.1, by have h4 := hP.2.2.2; rwa [add_right_comm] at h4⟩
  have hb4 := hbond ν x ⟨hP.1, hP.2.2.1⟩
  obtain ⟨hhs, hmv⟩ := MovedPlaquette.moved_plaquette G hN _ hUG (formValue S X A') μ ν x ha hle ht hρ
    (hplU μ ν x hμν hP) hb1 hb2 hb3 hb4 (hgrad μ ν x hP) (hgrad ν μ x (plaqIn_swap hP)) hsm hρs
  rw [pairConfig_eq_move' S q U A' hrep]
  set P₁ := ((plaq (MovedPlaquette.move (supportedConfigValue S (fineSet S X) U) (formValue S X A') (a0 S))
    μ ν x : GLN) : Mat)
  set P₀ := ((plaq (supportedConfigValue S (fineSet S X) U) μ ν x : GLN) : Mat)
  have e : P₁ - 1 = (P₁ - P₀) + (P₀ - 1) := by abel
  rw [e]
  calc hs ((P₁ - P₀) + (P₀ - 1)) ≤ hs (P₁ - P₀) + hs (P₀ - 1) := hs_add_le _ _
    _ ≤ 10 * ρ * (a0 S / sp S.L S.k j) ^ 2 + t * (a0 S / sp S.L S.k j) ^ 2 :=
        add_le_add (hhs.trans hmv) (hplU μ ν x hμν hP)
    _ = (t + 10 * ρ) * (a0 S / sp S.L S.k j) ^ 2 := by ring

end RetainedSmallField
end CoreLean

end
