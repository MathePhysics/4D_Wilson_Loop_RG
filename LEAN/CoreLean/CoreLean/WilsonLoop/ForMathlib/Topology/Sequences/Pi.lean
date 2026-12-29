module

public import Mathlib.Topology.Bases
public import Mathlib.Topology.Sequences

/-!
# A common convergent subsequence of countably many sequences

Countably many sequences, each in a compact subset of a first-countable space, converge along a
common subsequence: the sequence of their tuples lies in the compact product, which is
first-countable as a countable product
(`TopologicalSpace.instFirstCountableTopologyForallOfCountable`), so it has a convergent
subsequence (`IsCompact.tendsto_subseq`).  This replaces the diagonal argument.

## Main statements

* `exists_strictMono_forall_tendsto_of_isCompact`: the common convergent subsequence.

A Mathlib candidate, for `Mathlib/Topology/Sequences.lean`.
-/

@[expose] public section

open Filter Topology

/-- **A common convergent subsequence of countably many sequences** (the diagonal argument):
if `x n i ∈ s i` for all `n` and `i`, with `s i` compact in a first-countable space and `i` in a
countable type, then along some subsequence `φ` every `x (φ n) i` converges, to a limit in `s i`. -/
theorem exists_strictMono_forall_tendsto_of_isCompact {ι : Type*} [Countable ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, FirstCountableTopology (X i)] {s : ∀ i, Set (X i)}
    (hs : ∀ i, IsCompact (s i)) {x : ℕ → ∀ i, X i} (hx : ∀ n i, x n i ∈ s i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ∀ i, X i, (∀ i, a i ∈ s i) ∧
      ∀ i, Tendsto (fun n ↦ x (φ n) i) atTop (𝓝 (a i)) := by
  obtain ⟨a, ha, φ, hφ, h⟩ :=
    (isCompact_univ_pi hs).tendsto_subseq fun n ↦ Set.mem_univ_pi.2 (hx n)
  exact ⟨φ, hφ, a, Set.mem_univ_pi.1 ha, tendsto_pi_nhds.1 h⟩
