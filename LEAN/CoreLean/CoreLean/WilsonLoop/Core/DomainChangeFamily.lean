module

public import CoreLean.WilsonLoop.Core.DomainChangeClasses
public import CoreLean.CoverInfinite

@[expose] public section

/-!
# The families of regular terms under a change of the domains of the reference sequence

Core, `def:regular-terms`, `def:reference-coefficient`: the conditions on a family of regular terms, the chart of the torus, and the coefficient of the polarisation read the lattice, the grids,
the constants, and the spaces of pairs. They are the same for two sequences on one torus for which the spaces of pairs agree.

* `OldFamily.changeDomains`, `ZoneChart.changeDomains`: the corresponding families and charts.
* `isRefCoefficient_changeDomains`: a reference coefficient over one sequence is one over the other.
-/

open Set Filter Topology Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField SequenceIndex WalkFamilies

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4
set_option hygiene false in
local notation "chQ" => PairSetting.changeDomains R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG S} {j : ℕ} {α₀ α₁ E₀ κ : ℝ}

/-- The spaces of pairs over the two sequences are equal. -/
theorem PairsAgreeAt.mem_iff (hQ : PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 < α₁) {X : Set (Tor (ellT S.L S.mT))}
    {q : RetainedSmallField.PairOn (N := N) S X} : q ∈ pairSpace₂ Q j X α₀ α₁ ↔ (show RetainedSmallField.PairOn (N := N) (S') X from q) ∈ pairSpace₂ (chQ Q) j X α₀ α₁ :=
  exists_congr fun U => exists_congr fun A' => hQ hα₀ hα₁ le_rfl le_rfl X q U A'

/-- **The class of the pairs of a family over the sequence with other domains.** -/
def TermDomain.changeDomains (𝔡 : TermDomain Q j α₀ α₁) (hQ : PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 < α₁) :
    TermDomain (chQ Q) j α₀ α₁ where
  set := 𝔡.set
  arg := 𝔡.arg
  set_sub X _ hq := (hQ.mem_iff hα₀ hα₁).1 (𝔡.set_sub X hq)
  over := 𝔡.over
  over_set := 𝔡.over_set
  interior_mem X q hq q' hq' := 𝔡.interior_mem X q hq q' ((hQ.mem_iff hα₀ hα₁).2 hq')
  gauge_mem X q hq w hw h := 𝔡.gauge_mem X q hq w hw ((hQ.mem_iff hα₀ hα₁).2 h)
  over_interior X q U hq q' hq' := 𝔡.over_interior X q U hq q' ((hQ.mem_iff hα₀ hα₁).2 hq')
  over_gauge X q U hq w hw h := 𝔡.over_gauge X q U hq w hw ((hQ.mem_iff hα₀ hα₁).2 h)
  trivial_arg := 𝔡.trivial_arg
  arg_interior := 𝔡.arg_interior
  move_mem X hX q U hq A' hr A ψ hA hψ hF h5 h6 A'' hr' :=
    𝔡.move_mem X hX q U hq A' ((hQ (by linarith only [hα₀]) (by linarith only [hα₁]) (by linarith only [hα₀]) (by linarith only [hα₁]) X q U A').2 hr) A ψ hA hψ
      ⟨hF.sup, hF.grad, hF.holder⟩ h5 h6 A'' ((hQ hα₀ hα₁ le_rfl le_rfl X _ U A'').2 hr')

/-- **The family of regular terms over the sequence with other domains**: the same terms on the same pairs. -/
def OldFamily.changeDomains (T : OldFamily Q j α₀ α₁ E₀ κ) (hQ : PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 < α₁) :
    OldFamily (chQ Q) j α₀ α₁ E₀ κ where
  dom := TermDomain.changeDomains T.dom hQ hα₀ hα₁
  E := T.E
  holo := T.holo
  gauge_inv := T.gauge_inv
  bound := T.bound
  sum_covariant hj := (T.sum_covariant hj).imp fun _ h => ⟨h.1, fun r => h.2 ⟨r.P, r.t, r.t_mem⟩⟩
  grid_covariant := T.grid_covariant
  perm_covariant := T.perm_covariant
  interior_local := T.interior_local

/-- **The chart of a zone over the sequence with other domains**: the sequence of the zone is the same. -/
def ZoneChart.changeDomains {Z : Set (Tor (ellT S.L S.mT))} {hj : j ≤ S.k} (c : ZoneChart S Q Z j hj) : ZoneChart (S') (chQ Q) Z j hj where
  hΩ := c.hΩ
  D := c.D
  F₀ := c.F₀
  move := c.move
  inner := c.inner
  cont := c.cont
  cov := c.cov

/-- **A reference coefficient over one sequence is one over the other.** -/
theorem isRefCoefficient_changeDomains {a₆ C₂₀ δ Ct Cs : ℝ} {hj : j ≤ S.k} {c : ZoneChart S Q univ j hj} {T : OldFamily Q j α₀ α₁ E₀ κ} {β ℓr : ℝ}
    (h : Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs S Q hj c T β ℓr) (hQ : PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁) (hα₀ : 0 ≤ α₀) (hα₁ : 0 < α₁) :
    Cover.IsRefCoefficient a₆ C₂₀ δ Ct Cs (S') (chQ Q) hj (ZoneChart.changeDomains c) (OldFamily.changeDomains T hQ hα₀ hα₁) β ℓr :=
  ⟨h.1, fun P hP => h.2 P hP⟩

end CoreLean.WilsonLoop
