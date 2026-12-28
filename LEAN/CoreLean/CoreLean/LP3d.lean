module

public import CoreLean.P3B13b
public import CoreLean.P3B14b
public import CoreLean.LP3b
public import CoreLean.LP3c

@[expose] public section

/-! # `lem:layer-pair`(iii), LP3d: the blocks of the sites of `Y^{∼−2}`

The first paragraph of the proof of `lem:layer-pair`: a site `x` of `Y^{∼−2}` lies in the block `Δ(y)` of a point `y` of
a layer `j ≤ n + 1` of `𝖲_Y`. Every point of `Δ(y)` is within `a_j ≤ a_{n+1} ≤ ½Ma_n` of `x`, hence in `Y^{∼−1}`
(`near_tildeNeg_two`), where the domains of `𝖲_Y` are those of the given sequence (`localised_layer_of_tildeNeg`); so
`y` is a point of the layer `j` of the given sequence as well.
* `layer_iff_of_tildeNeg`, `block_of_tildeNeg_two`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- At a point of `Y^{∼−1}` the domains of `𝖲_Y` are those of the given sequence. -/
theorem layer_iff_of_tildeNeg {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT)))
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) (i : ℕ) :
    y ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y i ↔ y ∈ S.Ω i := by
  constructor
  · exact fun h => localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y i h
  · intro h
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; unfold localisedDomain; simp only [if_true]; exact mem_univ _
    · by_cases hi : i ≤ n + 1
      · exact localised_layer_of_tildeNeg S hn Q.m₁_le hmc hM hy hpos hi h
      · exfalso
        have h2 : S.Ω i ⊆ S.Ω (n + 2) := S.Ω_anti (by omega)
        rw [hS2] at h2
        exact h2 h

/-- **The block of a site of `Y^{∼−2}`** (see the module documentation). -/
theorem block_of_tildeNeg_two {hG : G.LieInput} (S : SeqDom) (n : ℕ) (Q : PairSetting hG S)
    (hn : n < S.k) (hS2 : S.Ω (n + 2) = ∅) (h27 : 27 ≤ S.R) (hmc : Q.mc ≤ S.mM)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (Y : Set (Tor (ellT S.L S.mT))) :
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    ∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      (determiningBlockOfFine TY x).val.1 ≤ n + 1 ∧
      (∀ z, z ∈ S.Δy (determiningBlockOfFine TY x).val → z ∈ tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y) ∧
      (determiningBlockOfFine TY x).val ∈ S.detSet := by
  intro SY TY x hx
  set s := gridSide S (S.L ^ S.mM) n with hsdef
  have hs : 0 < s := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  set p := determiningBlockOfFine TY x with hpdef
  have hxp : S.ef x ∈ S.Δy p.val := mem_determiningBlockOfFine TY x
  have hyΓ : p.val.2 ∈ TY.Γ p.val.1 := p.property.2
  have hyΩ : p.val.2 ∈ localisedDomain S Q.P.m₁ Q.mc (n + 1) Y p.val.1 := hyΓ.1.1
  -- the layer of `y` is at most `n + 1`
  have hjn : p.val.1 ≤ n + 1 := by
    by_contra hj
    rw [localisedDomain_empty S Q.P.m₁ Q.mc (n + 1) Y (by omega : n + 1 < p.val.1)] at hyΩ
    exact hyΩ
  -- `a_j ≤ s/2`
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have heta : 0 < eta S.L S.k := by
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    simpa [Lattices.sp] using this
  have hLM : (2 * S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
    have h2 : 2 * S.L ≤ S.L ^ S.mM := by nlinarith
    exact_mod_cast h2
  have hsp : sp S.L S.k p.val.1 ≤ s / 2 := by
    have h1 : sp S.L S.k p.val.1 ≤ sp S.L S.k (n + 1) := by
      simp only [Lattices.sp]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hjn) heta.le
    have h2 : sp S.L S.k (n + 1) = S.L * sp S.L S.k n := by simp only [Lattices.sp, pow_succ]; ring
    have h3 : s = ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := rfl
    have h4 : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
    rw [h3]
    nlinarith
  have hdx : dist (S.ef x) p.val.2 ≤ sp S.L S.k p.val.1 / 2 := S.mem_Δ_dist hxp
  have hsp0 : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  -- the point and the block lie in `Y^{∼−1}`
  have hy1 : p.val.2 ∈ tildeNeg S s 1 Y := by
    refine near_tildeNeg_two S hs hMpos hp hx ?_
    exact le_trans (le_of_eq (dist_comm _ _)) (by linarith only [hdx, hsp, hsp0])
  refine ⟨hjn, fun z hz => ?_, ?_⟩
  · refine near_tildeNeg_two S hs hMpos hp hx ?_
    have hdz : dist z p.val.2 ≤ sp S.L S.k p.val.1 / 2 := S.mem_Δ_dist hz
    have h1 := dist_triangle z p.val.2 (S.ef x)
    have h2 := dist_comm (S.ef x) p.val.2
    linarith only [h1, h2, hdz, hdx, hsp]
  · refine ⟨p.property.1, ⟨localisedDomain_subset S Q.P.m₁ Q.mc (n + 1) Y _ hyΩ, hyΓ.1.2⟩, fun h => ?_⟩
    exact hyΓ.2 ((layer_iff_of_tildeNeg S n Q hn hS2 hmc hM Y hy1 (p.val.1 + 1)).2 h)

end RetainedSmallField
end CoreLean

end
