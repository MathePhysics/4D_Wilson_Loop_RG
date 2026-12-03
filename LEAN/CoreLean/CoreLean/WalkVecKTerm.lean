/-
The commutator `K(h)v` of the factor `V_□` at a site (BALABAN_CORE.tex, `lem:vector-commutator`(i) at the walk
configuration, `eq:commutator-vector-bound`), on the fine model with the spacing `a`: the operator
`A_s = Δ(𝐔) + DD^* + Q^*𝖺Q` of `G_□` (`DeltaAD = A_s - DP_DD^*`), and `‖hA_sv - A_s(hv)‖(μ, x) ≤ 10B + C_c + C_q` with
the product commutators `B = 8m(2G) + m₂M_x` (`commDD_site`), the curvature term `C_c` (`curv_site`), and the
constraint term `C_q` (`comm_constraint_bound`, with the kernel bound `K` of `Q_at`).

* `Kterm_site`.
-/
import CoreLean.WalkVecKSite
import CoreLean.WalkVecCurvSite
import CoreLean.WalkVecConstr

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SFBounds SequenceOperators WalkCommutators SmallPlaquettes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

set_option maxHeartbeats 1600000 in
/-- **`K(h)v` at a site.** -/
theorem Kterm_site (T : SeqDom) [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hn : 1 < SequenceAverages.N0 T)
    (U : Config N (SequenceAverages.N0 T)) (h : Site (SequenceAverages.N0 T) → ℝ)
    (v : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (μ : Fin 4) (x : Site (SequenceAverages.N0 T)) (aa : ℂ)
    {a m m₂ G' Mx ω M' K Mq : ℝ} (ha : 0 < a) (hm : 0 ≤ m) (hω : ω ≤ 1 / 2) (hK : 0 ≤ K) (hMq : 0 ≤ Mq)
    (η : ℕ × Site (SequenceAverages.N0 T) × Fin 4 → ℝ)
    (hlink : ∀ μ z (Z : Mat), ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (h1 : ∀ b κ z, |h (z + sh b κ) - h z| ≤ a * m)
    (h2 : ∀ b₁ κ₁ b₂ κ₂, |h (x + sh b₁ κ₁ + sh b₂ κ₂) - h (x + sh b₁ κ₁) - h (x + sh b₂ κ₂) + h x| ≤ a ^ 2 * m₂)
    (hGd : ∀ k ν z, Blocks.dinf z x ≤ 2 → ‖Dfw (a : ℂ) U ν (v k) z‖ ≤ G')
    (hMx : ∀ k, ‖v k x‖ ≤ Mx)
    (hP : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x → ‖((plaq U μ' ν' y : GLN) : Mat) - 1‖ ≤ ω)
    (hhp : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖((h x : ℝ) : ℂ) - ((h y : ℝ) : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m ∧
        ‖((h x : ℝ) : ℂ) - ((h (y + unit _ μ') : ℝ) : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m ∧
        ‖((h x : ℝ) : ℂ) - ((h (y + unit _ ν') : ℝ) : ℂ)‖ ≤ 2 * ‖(a : ℂ)‖ * m)
    (hAp : ∀ μ' ν' y, μ' < ν' → Contains μ' ν' y μ x →
      ‖v μ' y‖ ≤ M' ∧ ‖v ν' (y + unit _ μ')‖ ≤ M' ∧ ‖v μ' (y + unit _ ν')‖ ≤ M' ∧ ‖v ν' y‖ ≤ M')
    (hQ : ∀ (B : Fin 4 → Site (SequenceAverages.N0 T) → Mat) (q : ℕ × Site (SequenceAverages.N0 T) × Fin 4),
      q ∈ QB T → ‖Qat T U B q‖ ≤ K * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq T q.1 q.2.1 q.2.2, ‖B b.2 b.1‖)
    (hη : ∀ q ∈ QB T, (x, μ) ∈ Bq T q.1 q.2.1 q.2.2 → ∀ b ∈ Bq T q.1 q.2.1 q.2.2, |h b.1 - h q.2.1| ≤ η q)
    (hAq : ∀ q ∈ QB T, (x, μ) ∈ Bq T q.1 q.2.1 q.2.2 → ∀ b ∈ Bq T q.1 q.2.1 q.2.2, ‖v b.2 b.1‖ ≤ Mq) :
    ‖((h x : ℝ) : ℂ) • (hessOp (a : ℂ) hG U v μ x + D0 (a : ℂ) U (Ds1 (a : ℂ) U v) μ x +
        SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U aa v μ x) -
      (hessOp (a : ℂ) hG U (mulF1 (fun z => ((h z : ℝ) : ℂ)) v) μ x +
        D0 (a : ℂ) U (Ds1 (a : ℂ) U (mulF1 (fun z => ((h z : ℝ) : ℂ)) v)) μ x +
        SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U aa
          (mulF1 (fun z => ((h z : ℝ) : ℂ)) v) μ x)‖ ≤
      10 * (8 * m * (2 * G') + m₂ * Mx) +
        252 * ((N : ℝ) * Real.sqrt N) * (‖(a : ℂ)‖ ^ 2)⁻¹ * ω * (2 * ‖(a : ℂ)‖ * m * M') +
        N * ‖aa‖ * ((SequenceAverages.a0 T) ^ 2)⁻¹ *
          ∑ q ∈ (QB T).filter (fun q => (x, μ) ∈ Bq T q.1 q.2.1 q.2.2),
            ((T.L : ℝ) ^ q.1) ^ 2 * (((T.L : ℝ) ^ q.1) ^ 4)⁻¹ * (16 * K ^ 2 * η q * Mq) := by
  have hBc : ∀ (b₁ : Bool) κ₁ (b₂ : Bool) κ₂ k,
      ‖commDD (a : ℂ) (sD b₁ U κ₁) (sD b₂ U κ₂) (fun z => ((h z : ℝ) : ℂ)) (v k) x‖ ≤
        8 * m * (2 * G') + m₂ * Mx := fun b₁ κ₁ b₂ κ₂ k =>
    (commDD_site T U h (v k) x b₁ κ₁ b₂ κ₂ ha hm hlink h1 (h2 b₁ κ₁ b₂ κ₂) (hGd k)).trans
      (by have hm₂ : 0 ≤ m₂ := by
            have := h2 true 0 true 0
            have h0 := abs_nonneg (h (x + sh true 0 + sh true 0) - h (x + sh true 0) - h (x + sh true 0) + h x)
            have ha2 : 0 < a ^ 2 := by positivity
            nlinarith
          gcongr; exact hMx k)
  refine Kvec_bound (a : ℂ) hG U (SequenceAverages.constraintOp T (fun _ => True) (fun W => LogM (W : Mat)) U aa)
    (fun z => ((h z : ℝ) : ℂ)) v μ x (fun ν _ => ⟨hBc false ν true ν μ, hBc false ν true μ ν⟩)
    (fun ν => hBc true μ false ν ν) ?_ ?_
  · exact curv_site hG (Complex.ofReal_ne_zero.2 ha.ne') hn U _ v μ x hm hω hP
      (fun μ' ν' y hlt hc Z => ⟨(hlink μ' y Z).1, (hlink ν' y Z).1⟩) hhp hAp
  · exact comm_constraint_bound T U aa h v μ x hK hMq η hQ hη hAq

end WalkLocal
end CoreLean

end
