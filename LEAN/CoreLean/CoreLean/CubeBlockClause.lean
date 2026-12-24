module

public import CoreLean.CubeRepCharts

@[expose] public section

/-! # `prop:cube-gauge`, CG9f: `ū(x) = u(y)` on the blocks of the determining set

The last sentence of `prop:cube-gauge`: "In Definition `def:cube-gauge`(iii) the transformation `ū` is `ū(x) = u(y)` at the
sites `x` of the block `Δ(y)` of a point `y` of the determining set of the minimal sequence of `□₀` of the order `n + 1`."
Let `𝐔` and `𝐔^u` be representatives and `ū` equal to `u` at the points of the determining set with
`𝐔₀(𝐔^u) = 𝐔₀(𝐔)^ū` on the bonds of `□₀`. A block `Δ(y)` of the scale `0` is its point (`layer_zero_site`). On a block of
the scale `≥ 1`, which lies in `□₀`, both derived minimisers are in the axial gauge (`cubeDerived_axial`, with the charts
of `cube_derived_rep`), their averages lie in the charts of the mean (`cube_rep_charts`), and `𝐔₀(𝐔^u)` agrees with
`𝐔₀(𝐔)^ū` on the bonds of the block, so that `ū` is constant on it (`block_const_of_axial_charts`), equal to its value
`u(y)` at the centre (`cube_block_clause`). The same argument is the uniqueness of `ū` in (iii).
* `cube_block_clause`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **`ū(x) = u(y)` on the blocks of the determining set.** -/
theorem cube_block_clause (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (_ : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A' (u : Site (SequenceAverages.N0 S) → Matˣ) U' A'' (ub : Site (SequenceAverages.N0 S) → Matˣ),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S u q) U' A'' →
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)),
        ub (crd S 0 y.val.2) = u (crd S 0 y.val.2)) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k (gaugePair S u q) U' μ x = (cubeDerived Q n hn k q U).gauge ub μ x) →
      ∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), ∀ x,
        S.ef x ∈ (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Δy y.val →
        ub x = u (crd S 0 y.val.2) := by
  obtain ⟨c₁, hc₁, hCh⟩ := cube_rep_charts G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₂, hc₂, hDR⟩ := cube_derived_rep G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm q U A' u U' A'' ub hq hq' hfix hgauge
    y x hx
  have hcc₁ : c₁₁ ≤ c₁ := hc₁₁₀.trans (min_le_left _ _)
  have hcc₂ : c₁₁ ≤ c₂ := hc₁₁₀.trans (min_le_right _ _)
  let p : BPt (cubeT S Q n hn k) := y
  have hxp : (cubeT S Q n hn k).ef x ∈ (cubeT S Q n hn k).Δy p.val := hx
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | hpos
  · -- a block of the scale `0` is its point
    have hdet : determiningBlockOfFine (cubeT S Q n hn k) x = p := determiningBlockOfFine_eq (cubeT S Q n hn k) x p hxp
    have hxc := layer_zero_site (cubeT S Q n hn k) x (by rw [hdet]; exact h0)
    rw [hdet] at hxc
    rw [hxc]
    exact hfix y
  -- a block of the scale `≥ 1`
  obtain ⟨hD, hBl⟩ := hDR c₁₁ hc₁₁ hcc₂ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
  obtain ⟨hD', hBl'⟩ := hDR c₁₁ hc₁₁ hcc₂ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm _ U' A'' hq'
  have hAx := cubeDerived_axial Q n hn k q U hD hBl
  have hAx' := cubeDerived_axial Q n hn k (gaugePair S u q) U' hD' hBl'
  have hag : AgreesOnDeterminingBlock (cubeT S Q n hn k) p 0 (cubeDerived (S := S) Q n hn k (gaugePair S u q) U')
      ((cubeDerived (S := S) Q n hn k q U).gauge ub) := fun μ z hz hz' =>
    hgauge μ z ⟨block_subset_cube0 Q hn k p hpos hz, block_subset_cube0 Q hn k p hpos hz'⟩
  have h := block_const_of_axial_charts (cubeT S Q n hn k) p ub hAx hAx' hag
    (hCh c₁₁ hc₁₁ hcc₁ S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm q U A' hq p hpos)
    (hCh c₁₁ hc₁₁ hcc₁ S Q hSL hSame hϱ hM h10 n hn k c hα₀ hα₁ hsm _ U' A'' hq' p hpos) x hxp
  rw [h]
  exact hfix y

end RetainedSmallField
end CoreLean

end
