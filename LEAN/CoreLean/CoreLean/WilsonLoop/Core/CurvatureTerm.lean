module

public import CoreLean.WilsonLoop.Core.CurvatureCommBound

/-!
# The curvature term on two lattices

Supplement, `lem:curvature-term`: the defect of the polarised Hessian of Core `eq:hessian-form`
between the fine lattice, at the configuration `V` and the spacing `a`, and the coarse lattice, at
`V'` and `aL`, on the averages `Q(V)T`, `Q(V)B`, is the pairing of `∇_V T` with a source `s'₁`
plus the pairing of `T` with a source `s'₀`, for every test `T` in the enlarged cube, with
`|s'₁| + ℓ|s'₀| ≤ C α (L a ℓ / J²)(sup|∇B| + ℓ⁻¹ sup|B|)` at a bond of the shell `ℓ`.

## Main definitions

* `curvSource1On`, `curvSource0On`: the sums of the sources of the real plaquette summand
  (`CurvatureDefectReal.lean`) and of the commutator summand (`CurvatureDefectComm.lean`).

## Main statements

* `hessBil_defect_on_eq`: the identity of **`lem:curvature-term`**, exact for every test in the
  enlarged cube.
* `exists_curvatureTerm_sources`: the estimate of **`lem:curvature-term`**, the bounds of the
  same sources. The two statements together are the lemma.

## References

Supplement `def:two-local-sequences`, `lem:curvature-term`; Core `eq:hessian-form`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix
open Finset

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths RegularAverages BlockHolonomies Transports

namespace MultiscaleAverages

variable {N : ℕ} {h m k j : ℕ}

/-- The source `s'₁` of Supplement `lem:curvature-term`, paired with `(∇_V T)_{μν}`. -/
def curvSource1On (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) : Form2 N (nn h m k j) :=
  realSource1On hj a V V' B Ω + commSource1On a V V' B Ω

/-- The source `s'₀` of Supplement `lem:curvature-term`, paired with `T`. -/
def curvSource0On (hj : j < k) (a : ℂ) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) : Form1 N (nn h m k j) :=
  realSource0On hj a V V' B Ω + commSource0On a V V' B Ω

/-- **Supplement `lem:curvature-term`, the identity.** For every test `T` carried by the bonds
whose boxes lie in the enlarged cube `Ω`, the defect of the polarised Hessian is the pairing of
`∇_V T` with `s'₁` plus the pairing of `T` with `s'₀`. -/
theorem hessBil_defect_on_eq (hj : j < k) {a : ℂ} (ha : a ≠ 0) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j))
    (Ω : Set (Site (nn h m k j))) (T : Form1 N (nn h m k j))
    (hT : ∀ μ s, T μ s ≠ 0 → PlaqBoxesIn h m k j Ω (fun R ↦ s ∈ R ∧ s + unit _ μ ∈ R)) :
    hessBil (a * (2 * h + 1 : ℕ)) (Qstep h m k j V T) (Qstep h m k j V B) V' -
      hessBil a T B V =
    (∑ μ, ∑ ν, pair0 a (gradU a V T (μ, ν)) (curvSource1On hj a V V' B Ω μ ν)) +
      pair1 a T (curvSource0On hj a V V' B Ω) := by
  have e₁ (μ ν : Fin 4) : pair0 a (gradU a V T (μ, ν)) (curvSource1On hj a V V' B Ω μ ν) =
      pair0 a (gradU a V T (μ, ν)) (realSource1On hj a V V' B Ω μ ν) +
        pair0 a (gradU a V T (μ, ν)) (commSource1On a V V' B Ω μ ν) :=
    pair0_add_right' a _ _ _
  rw [hessBil_eq_realPart_add, hessBil_eq_realPart_add, curvSource0On, pair1_add_right]
  simp only [e₁, sum_add_distrib]
  have hr := hessBil_realPart_defect_on_eq a hj V V' B Ω T hT
  have hc := hessBil_commPart_defect_on_eq ha V V' B Ω T hT
  linear_combination hr + hc

/-- **Supplement `lem:curvature-term`, the estimate.** There are `c > 0` and `C`, depending on
`N` and `L = 2h + 1` only, such that in the setting of Supplement `def:two-local-sequences` (the
plaquettes of `V` at most `ω = 6α(a/J)²` on the enlarged cube `Ω`, `J = a_j` the shared spacing,
the coarse bonds equal to the average where both blocks lie in `Ω`), at every fine site `s` of the
shell `ℓ`, `a ≤ ℓ ≤ L J`, the sources satisfy
`|s'₁(s)| + ℓ|s'₀(s)| ≤ C α (L a ℓ / J²)(P + ℓ⁻¹ M)`, with `M`, `P` bounds of `B` and `∇_V B`
within `2L - 1` fine steps of `s`, less than the `4a₀` of the source.

This is the second half of the lemma: the first, that the same sources `curvSource1On`,
`curvSource0On` give the defect of the polarised Hessian for every test in `Ω`, is
`hessBil_defect_on_eq`. The sources depend on `B` only, not on the test. -/
theorem exists_curvatureTerm_sources (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 2 ≤ m + (k - j) →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a J ℓ α M P : ℝ} {Ω : Set (Site (nn h m k j))} {s : Site (nn h m k j)}
      {B : Form1 N (nn h m k j)}, 0 < a → a ≤ J → a ≤ ℓ → ℓ ≤ (2 * h + 1 : ℕ) * J →
    0 ≤ α → α ≤ c → 0 ≤ M → 0 ≤ P →
    PlaqBoundHS V Ω (6 * α * (a / J) ^ 2) →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    (∀ ρ z, Blocks.dinf z s ≤ 4 * h + 1 → ‖B ρ z‖ ≤ M) →
    (∀ q z, Blocks.dinf z s ≤ 4 * h + 1 → ‖gradU a V B q z‖ ≤ P) →
    ∀ μ ν, ‖curvSource1On hj a V V' B Ω μ ν s‖ + ℓ * ‖curvSource0On hj a V V' B Ω ν s‖ ≤
      C * (α * ((2 * h + 1 : ℕ) * a * ℓ / J ^ 2)) * (P + ℓ⁻¹ * M) := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_realSourceOn_shell_bound N h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := exists_commSourceOn_shell_bound N h hh
  refine ⟨min c₁ c₂, C₁ + C₂, lt_min hc₁ hc₂, add_nonneg hC₁ hC₂, ?_⟩
  intro m k j hj hm V V' hV hV' a J ℓ α M P Ω s B ha haJ haℓ hℓJ hα hαc hM hP hp he hB hg μ ν
  have h₁ := H₁ hj hm hV hV' ha haJ haℓ hℓJ hα (hαc.trans (min_le_left _ _)) hM hP hp he hB hg μ ν
  have h₂ := H₂ hj hm hV hV' ha haJ haℓ hℓJ hα (hαc.trans (min_le_right _ _)) hM hP hp he hB hg
    μ ν
  have hℓ : 0 ≤ ℓ := ha.le.trans haℓ
  calc ‖curvSource1On hj a V V' B Ω μ ν s‖ + ℓ * ‖curvSource0On hj a V V' B Ω ν s‖
      ≤ (‖realSource1On hj a V V' B Ω μ ν s‖ + ℓ * ‖realSource0On hj a V V' B Ω ν s‖) +
        (‖commSource1On a V V' B Ω μ ν s‖ + ℓ * ‖commSource0On a V V' B Ω ν s‖) := by
        have h₃ := norm_add_le (realSource1On hj a V V' B Ω μ ν s) (commSource1On a V V' B Ω μ ν s)
        have h₄ := mul_le_mul_of_nonneg_left
          (norm_add_le (realSource0On hj a V V' B Ω ν s) (commSource0On a V V' B Ω ν s)) hℓ
        simp only [curvSource1On, curvSource0On, Pi.add_apply]
        linarith
    _ ≤ _ := by linarith [add_le_add h₁ h₂]

end MultiscaleAverages

end CoreLean
