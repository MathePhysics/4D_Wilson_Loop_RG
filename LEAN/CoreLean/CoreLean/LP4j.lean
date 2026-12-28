module

public import CoreLean.LPV1a
public import CoreLean.P3B14b
public import CoreLean.LP4i

@[expose] public section

/-! # `lem:layer-pair`(iv), LP4j: the restriction of `𝐔^Y` to `□₀` is minimal for `𝖲_□`

`prop:comparison`(i), in the form of its last statement, for the sequence `𝖲_Y` (support `Y`) and the minimal sequence
`𝖲_□` of `□₀` (support `□₀`): the domains of `𝖲_□` lie in those of `𝖲_Y` (`□₀ ⊂ Ω_l ∩ Y^{∼−2}`, where the domains of
`𝖲_Y` are those of the given sequence), and the data of a configuration regular with a small `α` on `Y` are regular on
`□₀` (`supported_regular_data_of_plaq`), so that the orbit clause of `P₀` applies on `𝖲_□`.
* `minimalDomain_subset_X`, `tildeIter_mono`, `cube_nest` (the minimality itself: LP4k). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem minimalDomain_subset_X (S : SeqDom) (m₁ mc : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    ∀ j, 1 ≤ j → minimalDomain S m₁ mc X j ⊆ X
  | 0, h => absurd h (by norm_num)
  | 1, _ => minimalDomain_one_subset S m₁ mc X
  | j + 2, _ => (minimalDomain_succ_subset S m₁ mc X (j + 1)).trans (minimalDomain_subset_X S m₁ mc X (j + 1) (by omega))

theorem tildeIter_mono (S : SeqDom) (s : ℝ) (X : Set (Tor (ellT S.L S.mT))) {m n : ℕ} (h : m ≤ n) :
    tildeIter S s m X ⊆ tildeIter S s n X := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans fun z hz => ?_
    simp only [tildeIter, Function.iterate_succ_apply'] at hz ⊢
    exact Or.inl hz

/-- **The domains of `𝖲_□` lie in those of `𝖲_Y`.** -/
theorem cube_nest {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S) (hn : n < S.k)
    (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (Y : Set (Tor (ellT S.L S.mT))) {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n + 1) (hl : l ≤ S.k)
    {Qc : Set (Tor (ellT S.L S.mT))}
    (h8 : tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l)
    (h5 : tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y) :
    let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
    let D := derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0
    ∀ j (y : Tor (ellT S.L S.mT)), y ∈ D.Ω j → y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y j := by
  intro Q0 D j y hy
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · unfold localisedDomain; simp only [if_true]; exact mem_univ _
  by_cases hjl : j ≤ l
  · have hyD : y ∈ minimalDomain S Q.P.m₁ Q.mc Q0 j := by
      rw [minimalSeq_Ω hl Q.mc_le hjl] at hy; exact hy
    have hyQ : y ∈ Q0 := minimalDomain_subset_X S Q.P.m₁ Q.mc Q0 j hj hyD
    have hyΩ : y ∈ S.Ω j := S.Ω_anti hjl (h8 (tildeIter_mono S _ Qc (by norm_num) hyQ))
    have hy1 : y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y :=
      tilde_tildeNeg_two S hs hMpos hp Y (Or.inl (h5 hyQ))
    exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy1 hj (by omega) hyΩ
  · rw [minimalSeq_Ω_of_lt hl Q.mc_le (by omega)] at hy
    exact absurd hy (Set.notMem_empty _)

end RetainedSmallField
end CoreLean

end
