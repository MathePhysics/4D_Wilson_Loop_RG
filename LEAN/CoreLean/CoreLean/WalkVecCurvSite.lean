/-
The curvature term of `K(h)` at a site (BALABAN_CORE.tex, `lem:vector-commutator`(i), the term `[h, Δ'(𝐔)]` with
`eq:cube-plaquettes`), on the fine model: a plaquette of `𝐔` whose four bonds are those of the gauge transform `V^u`,
`u` unitary, has `‖𝐔(∂p) - 1‖ = ‖V(∂p) - 1‖` (`plaq_congr`, `plaq_gauge`); with the plaquettes at `(μ, x)` within
`ω ≤ ½` of `1`, the links with `‖Ad‖ ≤ 2`, the variation of `h` on them at most `2|a|m`, and the components of `A`
at most `M` there, `comm_curv_bound` gives `252N√N|a|^{-2}ω(2|a|mM)`.

* `plaq_U_eq`; `curv_site`.
-/
module

public import CoreLean.WalkVecCurv
public import CoreLean.SmallPlaquettes

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open SmallPlaquettes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A plaquette of a configuration which is a unitary gauge transform on its bonds.** -/
lemma plaq_U_eq {n : ℕ} [NeZero n] (U V : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (μ ν : Fin 4) (y : Site n)
    (h1 : U μ y = V.gauge u μ y) (h2 : U ν (y + unit n μ) = V.gauge u ν (y + unit n μ))
    (h3 : U μ (y + unit n ν) = V.gauge u μ (y + unit n ν)) (h4 : U ν y = V.gauge u ν y) :
    ‖((plaq U μ ν y : GLN) : Mat) - 1‖ = ‖((plaq V μ ν y : GLN) : Mat) - 1‖ := by
  rw [plaq_congr U (V.gauge u) μ ν y h1 h2 h3 h4, plaq_gauge]
  have e : (((u y * plaq V μ ν y * (u y)⁻¹ : GLN)) : Mat) - 1 = Ad (u y) (((plaq V μ ν y : GLN) : Mat) - 1) := by
    simp only [Ad, Units.val_mul, mul_sub, sub_mul, mul_one]
    rw [Units.mul_inv]
  rw [e, SupportCont.opNorm_Ad_unitary (hu y)]

/-- **The curvature term of `K(h)` at a site** from the plaquettes, the links, `h`, and `A` near the site. -/
theorem curv_site [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {a : ℂ} (ha : a ≠ 0)
    (hn : 1 < n) (U : Config N n) (h : Site n → ℂ) (A : Form1 N n) (μ : Fin 4) (x : Site n) {m M ω : ℝ}
    (hm : 0 ≤ m) (hω : ω ≤ 1 / 2)
    (hP : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω)
    (hAd : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ∀ X : Mat, ‖Ad (U μ' y) X‖ ≤ 2 * ‖X‖ ∧ ‖Ad (U ν' y) X‖ ≤ 2 * ‖X‖)
    (hh : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖h x - h y‖ ≤ 2 * ‖a‖ * m ∧ ‖h x - h (y + unit n μ')‖ ≤ 2 * ‖a‖ * m ∧
        ‖h x - h (y + unit n ν')‖ ≤ 2 * ‖a‖ * m)
    (hA : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖A μ' y‖ ≤ M ∧ ‖A ν' (y + unit n μ')‖ ≤ M ∧ ‖A μ' (y + unit n ν')‖ ≤ M ∧ ‖A ν' y‖ ≤ M) :
    ‖h x • hessOp' a hG U A μ x - hessOp' a hG U (fun ν z => h z • A ν z) μ x‖ ≤
      252 * ((N : ℝ) * Real.sqrt N) * (‖a‖ ^ 2)⁻¹ * ω * (2 * ‖a‖ * m * M) :=
  comm_curv_bound a hG ha hn U h A μ x hm
    (fun μ' ν' y hlt hc => ⟨(hP μ' ν' y hlt hc).trans hω,
      (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (hP μ' ν' y hlt hc)⟩) hAd hh hA

end WalkLocal
end CoreLean

end
