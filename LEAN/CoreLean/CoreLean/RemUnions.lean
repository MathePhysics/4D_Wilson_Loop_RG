module

public import CoreLean.UnitFormLocal
public import CoreLean.WalkExpansionParameters
public import CoreLean.RemCountCubes
public import CoreLean.RemainderTaylor
public import CoreLean.RemWeightAlg
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The unions of the gauge-fixing and the Jacobian terms

`lem:remainder-local`, proof: "Assign these functions to `Y_y`, `Y_c`, `Y_b`, respectively, the unions of the cubes of
`π_n` meeting the open `ℓ^∞`-ball of radius `Ma_n/2` about `z = y, c_-, b_-`. Each union … contains at most `2⁴`
cubes." The union of a point `x` is `ballCells (Ma_n) x` (F599): it carries the ball (`ballCells_ball`), has at most
`2⁴` cells, which lie on the lattice of the cells of `π_n`; at most `M⁴#(Y)` blocks have the union `Y`
(`card_blocks_le`), and at most `128M⁴` Jacobian terms (`card_terms_le`).
* `yUnion`, `rUnion`, `yUnion_ball`, `rUnion_ballC`, `rUnion_ballB`, `card_yUnion_le`, `card_rUnion_le`,
  `yUnion_sub`, `rUnion_sub`, `card_yUnion_filter_le`, `rUnion_eq`, `card_rUnion_filter_le`. -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **The union of a block `y` of `T^{(n+1)}`**: the cells of side `Ma_n` which carry the `½Ma_n`-ball about its point. -/
def yUnion (S : SeqDom) (n : ℕ) (y : Site (nn (hS S) S.mT S.k (n + 1))) : Finset (Tor (ellT S.L S.mT)) :=
  StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S (n + 1) y)

/-- **The union of a bond `c` of `T^{(n+1)}` or `b` of `T^{(n)}`**: the cells which carry the `½Ma_n`-ball about the
point `c_-`, respectively `b_-`. -/
def rUnion (S : SeqDom) (n : ℕ) :
    (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n) → Finset (Tor (ellT S.L S.mT)) :=
  Sum.elim (fun c => StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S n (cb (hS S) S.mT S.k n c).2))
    (fun b => StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S n b.2))

variable (S : SeqDom) (n : ℕ)

lemma side_pos : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
  have := S.Lpos
  exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)

/-- **The union of a block carries the ball about its point.** -/
theorem yUnion_ball (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (y : Site (nn (hS S) S.mT S.k (n + 1))) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (hY : yUnion S n y = Y)
    (z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hz : dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2) :
    z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
      (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) := by
  rw [← hY]
  exact StepCubes.ballCells_ball (side_pos S n) _ _ hz

/-- **The union of a bond of `T^{(n+1)}` carries the ball about its point.** -/
theorem rUnion_ballC (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (c : Fin 4 × CoarseL (hS S) S.mT S.k n) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (hY : rUnion S n (Sum.inl c) = Y)
    (z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hz : dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n (cb (hS S) S.mT S.k n c).2) <
      ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2) :
    z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
      (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) := by
  rw [← hY]
  exact StepCubes.ballCells_ball (side_pos S n) _ _ hz

/-- **The union of a bond of `T^{(n)}` carries the ball about its point.** -/
theorem rUnion_ballB (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (b : Fin 4 × FineL (hS S) S.mT S.k n) (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (hY : rUnion S n (Sum.inr b) = Y)
    (z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hz : dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S n b.2) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2) :
    z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
      (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) := by
  rw [← hY]
  exact StepCubes.ballCells_ball (side_pos S n) _ _ hz

theorem card_yUnion_le (y : Site (nn (hS S) S.mT S.k (n + 1))) : (yUnion S n y).card ≤ 16 :=
  StepCubes.card_ballCells_le _ _

theorem card_rUnion_le (r : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n)) :
    (rUnion S n r).card ≤ 16 := by
  rcases r with c | b
  · exact StepCubes.card_ballCells_le _ _
  · exact StepCubes.card_ballCells_le _ _

/-- **The unions consist of cells of `π_n`.** -/
theorem yUnion_sub (hmn : S.mM + n ≤ S.mT + S.k) (y : Site (nn (hS S) S.mT S.k (n + 1))) :
    yUnion S n y ⊆ (lat_piSide_finite (S := S) hmn).toFinset := fun c hc => by
  rw [Set.Finite.mem_toFinset]
  exact StepCubes.ballCells_lat _ _ c hc

theorem rUnion_sub (hmn : S.mM + n ≤ S.mT + S.k)
    (r : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n)) :
    rUnion S n r ⊆ (lat_piSide_finite (S := S) hmn).toFinset := fun c hc => by
  rw [Set.Finite.mem_toFinset]
  rcases r with b | b
  · exact StepCubes.ballCells_lat _ _ c hc
  · exact StepCubes.ballCells_lat _ _ c hc

/-- **At most `M⁴#(Y)` blocks of `Γ_{n+1}` have the union `Y`.** -/
theorem card_yUnion_filter_le (hn : n + 1 ≤ S.k) (hmM : 1 ≤ S.mM) (hmn : S.mM + n ≤ S.mT + S.k)
    (Y : Finset (Tor (ellT S.L S.mT))) (hY : Y ⊆ (lat_piSide_finite (S := S) hmn).toFinset) :
    (((Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
        levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y)).card : ℝ) ≤
      ((S.L : ℝ) ^ S.mM) ^ 4 * Y.card := by
  have h1 := card_blocks_le S hn hmM hmn Y (fun c hc => by
    have := hY hc
    rwa [Set.Finite.mem_toFinset] at this)
  have h2 : ((Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y)).card ≤
      (Finset.univ.filter fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
        StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S (n + 1) y) = Y).card := by
    refine Finset.card_le_card fun y hy => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact hy.2
  have h3 : ((S.L ^ (S.mM - 1)) ^ 4 : ℕ) ≤ (S.L ^ S.mM) ^ 4 :=
    Nat.pow_le_pow_left (Nat.pow_le_pow_right S.Lpos (Nat.sub_le _ _)) 4
  have h4 : (((Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y)).card : ℕ) ≤
      Y.card * (S.L ^ S.mM) ^ 4 := (h2.trans h1).trans (Nat.mul_le_mul_left _ h3)
  have h5 : ((((Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y)).card : ℕ) : ℝ) ≤
      ((Y.card * (S.L ^ S.mM) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h4
  push_cast at h5
  linarith only [h5]

theorem rUnion_eq (r : (Fin 4 × CoarseL (hS S) S.mT S.k n) ⊕ (Fin 4 × FineL (hS S) S.mT S.k n)) :
    rUnion S n r = StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (termPoint S n r) := by
  rcases r with c | b <;> rfl

/-- **At most `128M⁴` Jacobian terms have the union `Y`.** -/
theorem card_rUnion_filter_le (hn : n < S.k) (hmn : S.mM + n ≤ S.mT + S.k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (Y : Finset (Tor (ellT S.L S.mT))) (hY : Y ⊆ (lat_piSide_finite (S := S) hmn).toFinset) :
    (((cset.disjSum bset).filter (fun r => rUnion S n r = Y)).card : ℝ) ≤ 128 * ((S.L : ℝ) ^ S.mM) ^ 4 := by
  by_cases hY16 : Y.card ≤ 16
  · have hsub : (cset.disjSum bset).filter (fun r => rUnion S n r = Y) ⊆
        (cset.disjSum bset).filter fun r => termPoint S n r ∈
          ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))), cell (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) c := by
      intro r hr
      obtain ⟨hrR, hrY⟩ := Finset.mem_filter.1 hr
      refine Finset.mem_filter.2 ⟨hrR, ?_⟩
      have h := StepCubes.ballCells_self (side_pos S n) (termPoint S n r)
      rw [← rUnion_eq, hrY] at h
      exact h
    have h1 := (Finset.card_le_card hsub).trans (card_terms_le S hmn hn cset bset Y fun c hc => by
      have := hY hc
      rwa [Set.Finite.mem_toFinset] at this)
    have h2 : 8 * (Y.card * (S.L ^ S.mM) ^ 4) ≤ 128 * (S.L ^ S.mM) ^ 4 := by
      have := Nat.mul_le_mul_right ((S.L ^ S.mM) ^ 4) hY16
      linarith only [this]
    have h3 : ((((cset.disjSum bset).filter (fun r => rUnion S n r = Y)).card : ℕ) : ℝ) ≤
        ((128 * (S.L ^ S.mM) ^ 4 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
    push_cast at h3
    exact h3
  · have he : (cset.disjSum bset).filter (fun r => rUnion S n r = Y) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun r _ hr => hY16 ?_
      rw [← hr]
      exact card_rUnion_le S n r
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

/-- `card_yUnion_filter_le` for every `Y`: a union of a block consists of cells of `π_n`. -/
theorem card_yUnion_filter_le' (hn : n + 1 ≤ S.k) (hmM : 1 ≤ S.mM) (hmn : S.mM + n ≤ S.mT + S.k)
    (Y : Finset (Tor (ellT S.L S.mT))) :
    (((Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
        levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y)).card : ℝ) ≤
      ((S.L : ℝ) ^ S.mM) ^ 4 * Y.card := by
  by_cases hY : Y ⊆ (lat_piSide_finite (S := S) hmn).toFinset
  · exact card_yUnion_filter_le S n hn hmM hmn Y hY
  · have he : (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
        levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => yUnion S n y = Y) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y _ hy => hY (hy ▸ yUnion_sub S n hmn y)
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

/-- `card_rUnion_filter_le` for every `Y`. -/
theorem card_rUnion_filter_le' (hn : n < S.k) (hmn : S.mM + n ≤ S.mT + S.k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (Y : Finset (Tor (ellT S.L S.mT))) :
    (((cset.disjSum bset).filter (fun r => rUnion S n r = Y)).card : ℝ) ≤ 128 * ((S.L : ℝ) ^ S.mM) ^ 4 := by
  by_cases hY : Y ⊆ (lat_piSide_finite (S := S) hmn).toFinset
  · exact card_rUnion_filter_le S n hn hmn cset bset Y hY
  · have he : (cset.disjSum bset).filter (fun r => rUnion S n r = Y) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun r _ hr => hY (hr ▸ rUnion_sub S n hmn r)
    rw [he, Finset.card_empty, Nat.cast_zero]
    positivity

end WalkFamilies
end CoreLean
