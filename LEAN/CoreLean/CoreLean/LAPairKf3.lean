module

public import CoreLean.LAOldConstituents
public import CoreLean.LACritK

@[expose] public section

/-! # The constituents of the third kind at the critical pair

BALABAN_CORE.tex, proof of `prop:localised-action`: "the fourth [term is formed] at the quadruple of the critical pair
`q^Y`", over "those of the third kind [...] with `Y₀^{∼2} = Y`", and "In the fourth term `□₀ ⊂ Y₀ ⊂ Y^{∼−2}`, and
`□ ∈ 𝒢_{n+1}`": at the pairs of (ii) only the cubes of the step occur.

* `consK3top`: the constituents of the third kind whose cubes are cubes of the step (`𝒢_{n+1}`, scale `n`).
* `critKf`: the function of a constituent of the third kind at a critical pair `(𝐔^Y, J(𝐔^Y))` with the real part `U₀`
  and the form `𝓗`, formed with the gauges `gg` of the cubes (`critK`); `0` on the constituents of the first two kinds.
* `mem_consK3top`: a constituent of `consK3top` is a good cube of the step. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The constituents of the third kind of the cubes of the step.** -/
def consK3top (S : SeqDom) (n : ℕ) : Finset (ConsIdx S n) :=
  (consK3 S n).filter fun i => match i with
    | .inr ⟨m, _⟩ => (m : ℕ) = n
    | .inl _ => False

/-- **The function of a constituent of the third kind at a critical pair** (see the module documentation). -/
def critKf {hG : G.LieInput} {S : SeqDom} {n : ℕ} (hj : n < S.k) (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {α₀ α₁ : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
      CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 α₀ α₁ (baseSite S m k.1))
    (UY U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S)) :
    ConsIdx S n → Form1 N (SequenceAverages.N0 S) → ℂ
  | .inl _ => fun _ => 0
  | .inr ⟨m, k⟩ => critK Q OD E β m k cZ (gg m k) UY U₀ F

/-- **A constituent of `consK3top` is a good cube of the step.** -/
theorem mem_consK3top {S : SeqDom} {n : ℕ} {i : ConsIdx S n} (hi : i ∈ consK3top S n) :
    ∃ k : {k : Fin 4 → Fin (stepQ S (Fin.last n)) // IsGood S (Fin.last n) k}, i = .inr ⟨Fin.last n, k⟩ := by
  unfold consK3top at hi
  obtain ⟨-, hm⟩ := Finset.mem_filter.1 hi
  rcases i with a | ⟨m, k⟩
  · exact hm.elim
  · have e : m = Fin.last n := Fin.ext hm
    subst e
    exact ⟨k, rfl⟩

/-- There are constituents of the third kind on the cubes of the step only for `n ≥ 1`. -/
theorem one_le_of_mem_consK3top {S : SeqDom} {n : ℕ} {i : ConsIdx S n} (hi : i ∈ consK3top S n) : 1 ≤ n := by
  obtain ⟨h, hm⟩ := Finset.mem_filter.1 hi
  obtain ⟨⟨m, k⟩, hx, rfl⟩ := Finset.mem_map.1 h
  exact (Finset.mem_filter.1 hx).2.1.trans_eq hm

/-- **The constituents of the step are constituents of the third kind.** -/
theorem consK3top_sub (S : SeqDom) (n : ℕ) : consK3top S n ⊆ consK3 S n := Finset.filter_subset _ _

/-- **A constituent of `consK3` is a good cube of a level `m ⩾ 1`.** -/
theorem mem_consK3_inr {S : SeqDom} {n : ℕ} {i : ConsIdx S n} (hi : i ∈ consK3 S n) :
    ∃ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) ∧ i = .inr ⟨m, k⟩ := by
  unfold consK3 at hi
  obtain ⟨⟨m, k⟩, hx, rfl⟩ := Finset.mem_map.1 hi
  exact ⟨m, k, (Finset.mem_filter.1 hx).2.1, rfl⟩

end RetainedSmallField
end CoreLean
