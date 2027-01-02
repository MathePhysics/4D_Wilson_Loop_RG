module

public import CoreLean.WilsonLoop.Core.BoundaryMove
import CoreLean.WilsonLoop.Proof.BranchRadius

/-!
# A boundary field along a chain of steps

In a step the boundary field `b` of an older term is replaced by its transport `𝒯_𝐇(b)` (Core
`lem:boundary-transport`).  As a function of `b` in the complex Banach space `𝔤ᶜ` the transport is
holomorphic, it maps the ball of the order `n + 1` into that of the order `n` (Core
`prop:boundary-potentials`(i)), and it is small at zero.  By the inequality of Schwarz and Pick a
boundary field which starts in a quarter of its ball then stays in a third of every later ball, if
the transports move it little enough.  This is the uniform radius in the paragraph before Supplement
`eq:boundary-radius`, for a branch which consists of steps only.

## Main statements

* `MoveConst.differentiableOn_fieldTransport`: the transport is holomorphic in the boundary field.
* `MoveConst.mapsTo_fieldTransport`: it maps the ball of one order into that of the next.
* `MoveConst.norm_fieldTransport_zero_le`: its value at zero.
* `MoveConst.norm_le_third_of_steps`: the boundary field stays in a third of its ball.

## Implementation notes

The last theorem treats steps only.  For a branch with operations in between, the first three give
the hypotheses of `Complex.norm_le_third_of_chain_of_pos_zero` at the steps.
-/

public section

open scoped Matrix.Norms.L2Operator
open Metric Set

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex MultiscaleAverages RegularAverages WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

variable {G : GaugeGroup N} {h₀ : ℕ} {c C : ℝ}

section Step

variable {S : SeqDom} {U₀ : Config N (SequenceAverages.N0 S)}
  {A H : Form1 N (SequenceAverages.N0 S)} {α t : ℝ} {𝔅 : Set (BPt S)} {n : ℕ} {p₁ p₂ : BPt S}
  {μ : Fin 4} {y : Site (nn (SequenceAverages.hS S) S.mT S.k n)}
  (hG : G.LieInput) (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hs : SmallMove G S c U₀ A H α 𝔅)
  (hB : MoveBlocks S U₀ α 𝔅 n p₁ p₂ μ y) (ht : 0 ≤ t) (htc : t ≤ c)
  (hHt : ∀ ρ x, x ∈ twoBlocks S p₁ p₂ → x + unit _ ρ ∈ twoBlocks S p₁ p₂ →
    vectorBlockSpacing S x * ‖H ρ x‖ ≤ t)

include K hS hs hB ht htc hHt

/-- **The transport is holomorphic in the boundary field** (Core `lem:boundary-transport`(i)), on
the closed ball of radius `1 / 16` of `𝔤ᶜ`. -/
theorem MoveConst.differentiableOn_fieldTransport :
    DifferentiableOn ℂ (fun b : G.lieCSubmodule hG ↦ fieldTransport S U₀ A H n μ y b)
      (closedBall 0 (1 / 16)) := by
  intro b hb
  have hT := (K.field S hS U₀ A H α 𝔅 hs n p₁ p₂ μ y hB t ht htc hHt b
    ((GaugeGroup.mem_lieCSubmodule hG).1 b.2) (by simpa using hb)).2.2.differentiableAt
  have hι : DifferentiableAt ℂ
      (fun b : G.lieCSubmodule hG ↦ ((A, H, (b : Mat)) : Forms[S] × Forms[S] × Mat)) b :=
    (differentiableAt_const A).prodMk
      ((differentiableAt_const H).prodMk (G.lieCSubmodule hG).subtypeL.differentiableAt)
  exact (hT.comp b hι).differentiableWithinAt

/-- **A step maps the ball of the order `m + 1` into the ball of the order `m`** (Core
`prop:boundary-potentials`(i)): the radii are `d * (1 + lam * 2⁻¹ ^ (m + 1)) / 2` with `lam ≤ 1` and
`d * (1 + lam' * 2⁻¹ ^ m) / 2` with `7 / 8 ≤ lam'`, where `m` counts the orders above that of the
bond.

The bound `C * t ≤ 3 / 8 * (d * 2⁻¹ ^ (m + 1))` of the displacement is assumed here (expected from
Core `eq:boundary-potentials-transport`). -/
theorem MoveConst.mapsTo_fieldTransport {d lam lam' : ℝ} {m : ℕ} (hd : 0 < d) (hd' : d ≤ 1 / 16)
    (hl : lam ≤ 1) (hl' : 7 / 8 ≤ lam') (hsz : 8 * (C * t) ≤ 3 * (d * 2⁻¹ ^ (m + 1))) :
    MapsTo (fieldTransport S U₀ A H n μ y)
      (G.lieC ∩ ball 0 (d * (1 + lam * 2⁻¹ ^ (m + 1)) / 2))
      (G.lieC ∩ ball 0 (d * (1 + lam' * 2⁻¹ ^ m) / 2)) := by
  rintro b ⟨hb, hbn⟩
  rw [mem_ball_zero_iff] at hbn
  have hε : 0 < d * 2⁻¹ ^ (m + 1) := by positivity
  have hεd : d * 2⁻¹ ^ (m + 1) ≤ d :=
    mul_le_of_le_one_right hd.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hlam : lam * (d * 2⁻¹ ^ (m + 1)) ≤ d * 2⁻¹ ^ (m + 1) := mul_le_of_le_one_left hε.le hl
  have hlam' : 7 / 8 * (d * 2⁻¹ ^ (m + 1)) ≤ lam' * (d * 2⁻¹ ^ (m + 1)) := by gcongr
  obtain ⟨hdist, hmem, -⟩ :=
    K.field S hS U₀ A H α 𝔅 hs n p₁ p₂ μ y hB t ht htc hHt b hb (by linarith)
  refine ⟨hmem, mem_ball_zero_iff.2 ?_⟩
  have htri := norm_le_norm_add_norm_sub' (fieldTransport S U₀ A H n μ y b) b
  have hpow : d * (1 + lam' * 2⁻¹ ^ m) / 2 = d / 2 + lam' * (d * 2⁻¹ ^ (m + 1)) := by ring
  rw [hpow]
  linarith

/-- **The transport of the zero boundary field** has norm at most `C * t` (Core
`lem:boundary-transport`(i)). -/
theorem MoveConst.norm_fieldTransport_zero_le : ‖fieldTransport S U₀ A H n μ y 0‖ ≤ C * t := by
  simpa using (K.field S hS U₀ A H α 𝔅 hs n p₁ p₂ μ y hB t ht htc hHt 0
    (GaugeGroup.lie_subset_lieC G.zero_mem_lie) (by simp)).1

end Step

/-- **A boundary field stays in a third of its ball along the steps** (Supplement, the paragraph
before `eq:boundary-radius`, for a branch of `m` steps): let `b (k + 1)` be the transport of `b k`
at a fixed bond in the step `k < m`, where the ball of `b k` has the radius
`d * (1 + lam k * 2⁻¹ ^ (m - k)) / 2` with a margin `7 / 8 ≤ lam k ≤ 1`.  If `b 0` lies in `𝔤ᶜ` and
in a quarter of its ball, then every `b k` lies in `𝔤ᶜ` and in a third of its ball.

Each step lowers the order by one; an order which a branch skips can be entered as a step with
`H k = 0` and `t k = 0`, whose transport is the identity on `𝔤ᶜ` for `‖b‖ ≤ 1 / 16`.

Assumed here are the start in a quarter of the ball (expected from Core `def:other-terms` and
`lem:step-term`) and the bound `C * t k ≤ 2⁻¹ ^ (m - k) / 256 * d` of the displacements (expected
from Core `eq:boundary-potentials-transport` with a smaller prefactor, for small coupling). -/
theorem MoveConst.norm_le_third_of_steps (hG : G.LieInput) (K : MoveConst G h₀ c C) {m n : ℕ}
    {d : ℝ} {lam : ℕ → ℝ} (hlam : ∀ k ≤ m, 7 / 8 ≤ lam k ∧ lam k ≤ 1) (hd : 0 < d)
    (hd' : d ≤ 1 / 16) {S : ℕ → SeqDom} {U₀ : ∀ k, Cfg[(S k)]}
    {A H : ∀ k, Forms[(S k)]} {𝔅 : ∀ k, Set (BPt (S k))} {α t : ℕ → ℝ} {p₁ p₂ : ∀ k, BPt (S k)}
    {μ : Fin 4} {y : ∀ k, Site (nn (SequenceAverages.hS (S k)) (S k).mT (S k).k n)} {b : ℕ → Mat}
    (hS : ∀ k < m, MoveSeq h₀ (S k))
    (hs : ∀ k < m, SmallMove G (S k) c (U₀ k) (A k) (H k) (α k) (𝔅 k))
    (hB : ∀ k < m, MoveBlocks (S k) (U₀ k) (α k) (𝔅 k) n (p₁ k) (p₂ k) μ (y k))
    (ht : ∀ k < m, 0 ≤ t k ∧ t k ≤ c ∧ C * t k ≤ 2⁻¹ ^ (m - k) / 256 * d)
    (hHt : ∀ k < m, ∀ ρ x, x ∈ twoBlocks (S k) (p₁ k) (p₂ k) →
      x + unit _ ρ ∈ twoBlocks (S k) (p₁ k) (p₂ k) → vectorBlockSpacing (S k) x * ‖H k ρ x‖ ≤ t k)
    (hb : ∀ k < m, b (k + 1) = fieldTransport (S k) (U₀ k) (A k) (H k) n μ (y k) (b k))
    (h0 : b 0 ∈ G.lieC) (h0' : ‖b 0‖ ≤ d * (1 + lam 0 * 2⁻¹ ^ m) / 2 / 4) {k : ℕ} (hk : k ≤ m) :
    b k ∈ G.lieC ∧ ‖b k‖ ≤ d * (1 + lam k * 2⁻¹ ^ (m - k)) / 2 / 3 := by
  set T : ℕ → Mat → Mat := fun k ↦ fieldTransport (S k) (U₀ k) (A k) (H k) n μ (y k)
  set r : ℕ → ℝ := fun k ↦ d * (1 + lam k * 2⁻¹ ^ (m - k)) / 2 with hr
  have hr_gt : ∀ k ≤ m, d / 2 < r k := fun k hk ↦ by
    have h1 : 0 < d * (lam k * 2⁻¹ ^ (m - k)) :=
      mul_pos hd (mul_pos (by linarith [(hlam k hk).1]) (by positivity))
    simp only [hr]
    linarith
  have hr_le : ∀ k ≤ m, r k ≤ 1 / 16 := fun k hk ↦ by
    have h2 : lam k * 2⁻¹ ^ (m - k) ≤ 1 :=
      (mul_le_of_le_one_left (by positivity) (hlam k hk).2).trans
        (pow_le_one₀ (by norm_num) (by norm_num))
    have : d * (lam k * 2⁻¹ ^ (m - k)) ≤ d := mul_le_of_le_one_right hd.le h2
    simp only [hr]
    linarith
  have hr₀ : 0 < r 0 := (half_pos hd).trans (hr_gt 0 (Nat.zero_le m))
  have hmaps : ∀ k < m, MapsTo (T k) (G.lieC ∩ ball 0 (r k)) (G.lieC ∩ ball 0 (r (k + 1))) :=
    fun k hk ↦ by
      obtain ⟨ht₀, htc, htd⟩ := ht k hk
      have he : m - k = m - (k + 1) + 1 := by lia
      have hε : 0 < d * 2⁻¹ ^ (m - (k + 1) + 1) := by positivity
      rw [he] at htd
      simpa only [← he] using K.mapsTo_fieldTransport (hS k hk) (hs k hk) (hB k hk) ht₀ htc
        (hHt k hk) (m := m - (k + 1)) hd hd' (hlam k hk.le).2 (hlam (k + 1) hk).1 (by linarith)
  have hmem : ∀ k ≤ m, b k ∈ G.lieC ∩ ball 0 (r k) := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ ⟨h0, mem_ball_zero_iff.2 (h0'.trans_lt (div_lt_self hr₀ (by norm_num)))⟩
    | succ k ih => exact fun hk ↦ hb k hk ▸ hmaps k hk (ih (by lia))
  -- a continuous projection to `𝔤ᶜ` turns the transports into maps between balls of `𝔤ᶜ`
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (G.lieCSubmodule hG)
  have hPcoe : ∀ x ∈ G.lieC, (P x : Mat) = x := fun x hx ↦
    congrArg Subtype.val (hP ⟨x, (GaugeGroup.mem_lieCSubmodule hG).2 hx⟩)
  have hPnorm : ∀ x ∈ G.lieC, ‖P x‖ = ‖x‖ := fun x hx ↦ by rw [← Submodule.norm_coe, hPcoe x hx]
  have hball : ∀ k < m, ∀ z : G.lieCSubmodule hG, z ∈ ball 0 (r k) →
      T k z ∈ G.lieC ∩ ball 0 (r (k + 1)) := fun k hk z hz ↦
    hmaps k hk ⟨(GaugeGroup.mem_lieCSubmodule hG).1 z.2, by simpa using hz⟩
  have key := Complex.norm_le_third_of_chain_of_pos_zero (n := m) (r := r)
    (E := fun _ ↦ G.lieCSubmodule hG) (f := fun k z ↦ P (T k z)) (v := fun k ↦ P (b k))
    (q := fun k ↦ m - (k + 1)) hr₀
    (fun k hk ↦ P.differentiable.comp_differentiableOn <|
      (K.differentiableOn_fieldTransport hG (hS k hk) (hs k hk) (hB k hk) (ht k hk).1
        (ht k hk).2.1 (hHt k hk)).mono
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_le k hk.le))))
    (fun k hk z hz ↦ by
      obtain ⟨hzmem, hzball⟩ := hball k hk z hz
      exact mem_ball_zero_iff.2 ((hPnorm _ hzmem).trans_lt (mem_ball_zero_iff.1 hzball)))
    (fun k hk ↦
      congrArg P ((hb k hk).trans (congrArg (T k) (hPcoe _ (hmem k hk.le).1).symm)))
    ((hPnorm _ h0).trans_le h0')
    (fun k hk ↦ by
      have hzmem := (hball k hk 0 (mem_ball_self ((half_pos hd).trans (hr_gt k hk.le)))).1
      refine (hPnorm _ hzmem).trans_le ?_
      calc ‖T k (0 : G.lieCSubmodule hG)‖ ≤ C * t k :=
            K.norm_fieldTransport_zero_le (hS k hk) (hs k hk) (hB k hk) (ht k hk).1 (ht k hk).2.1
              (hHt k hk)
        _ ≤ 2⁻¹ ^ (m - (k + 1)) / 256 * (d / 2) := (ht k hk).2.2.trans_eq (by
          rw [show m - k = m - (k + 1) + 1 by lia, pow_succ]; ring)
        _ ≤ 2⁻¹ ^ (m - (k + 1)) / 256 * r (k + 1) := by gcongr; exact (hr_gt (k + 1) hk).le)
    (fun e ↦ (Finset.card_le_one.2 fun i hi j hj ↦ by
      simp only [Finset.mem_filter, Finset.mem_range] at hi hj
      lia).trans one_le_two) k hk
  exact ⟨(hmem k hk).1, (hPnorm _ (hmem k hk).1).symm.trans_le key⟩

end CoreLean.WilsonLoop
