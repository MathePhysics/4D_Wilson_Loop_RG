module

public import CoreLean.WilsonLoop.ForMathlib.Topology.Sequences.Pi
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# Matrix entries of contractions converge along a common subsequence

For a sequence of Hilbert spaces `H K`, contractions `A K m` indexed by a countable type and
vectors `v K i` of norm at most `1`, the matrix entries `⟪v K i, A K m (v K j)⟫` lie in the closed
unit disc, and there are countably many of them: they converge along a common subsequence
(`exists_strictMono_forall_tendsto_of_isCompact`).

## Main statements

* `exists_strictMono_tendsto_inner`: the common subsequence.

A Mathlib candidate, next to `Mathlib/Analysis/InnerProductSpace/Basic.lean`.
-/

@[expose] public section

open Filter Topology

open scoped InnerProductSpace

/-- **Matrix entries converge along a common subsequence**: for contractions `A K m` of inner
product spaces `H K`, indexed by a countable type, and vectors `v K i` of norm at most `1`, there
is a subsequence `φ` along which every matrix entry `⟪v K i, A K m (v K j)⟫` converges.  The
entries lie in the closed unit disc, and there are countably many of them
(`exists_strictMono_forall_tendsto_of_isCompact`). -/
theorem exists_strictMono_tendsto_inner {𝕜 : Type*} [RCLike 𝕜] {Λ : Type*} [Countable Λ]
    {H : ℕ → Type*} [∀ K, NormedAddCommGroup (H K)] [∀ K, InnerProductSpace 𝕜 (H K)]
    {v : ∀ K, ℕ → H K} (hv : ∀ K i, ‖v K i‖ ≤ 1) {A : ∀ K, Λ → H K →L[𝕜] H K}
    (hA : ∀ K m, ‖A K m‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m i j, ∃ a : 𝕜,
      Tendsto (fun K ↦ ⟪v K i, A K m (v K j)⟫_𝕜) (map φ atTop) (𝓝 a) := by
  obtain ⟨φ, hφ, a, -, h⟩ := exists_strictMono_forall_tendsto_of_isCompact
    (s := fun _ : Λ × ℕ × ℕ ↦ Metric.closedBall (0 : 𝕜) 1) (fun _ ↦ isCompact_closedBall _ _)
    (x := fun K p ↦ ⟪v K p.2.1, A K p.1 (v K p.2.2)⟫_𝕜) fun K p ↦ by
      rw [mem_closedBall_zero_iff]
      calc ‖⟪v K p.2.1, A K p.1 (v K p.2.2)⟫_𝕜‖
          ≤ ‖v K p.2.1‖ * (‖A K p.1‖ * ‖v K p.2.2‖) :=
            (norm_inner_le_norm _ _).trans (by gcongr; exact (A K p.1).le_opNorm _)
        _ ≤ 1 * (1 * 1) := by gcongr <;> simp [hv, hA]
        _ = 1 := by norm_num
  exact ⟨φ, hφ, fun m i j ↦ ⟨a (m, i, j), tendsto_map'_iff.2 (h (m, i, j))⟩⟩
