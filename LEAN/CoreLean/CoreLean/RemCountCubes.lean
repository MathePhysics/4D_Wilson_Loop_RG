module

public import CoreLean.RemCountTerms
public import CoreLean.RemStepCells

@[expose] public section

/-! # The number of the cube terms and of the gauge-fixing terms with a given union

`lem:remainder-local`(iii): "there are at most `2⁴#(Y)` cubes `□` with `Y_c(□) ⊂ Y`, and at most `M⁴#(Y)` blocks with
`Y_y = Y`" (F600).
* The cube of the step with the corner index `k` has in `Y_c(□)` the cell of `π_n` centred at its corner `ka`
  (`corner_mem_stepCells`), and distinct corners give distinct cells (`corner_injective`, `ka` with `0 ≤ k < q`,
  `qa = ℓ_𝕋`), so at most `#(Y)` cubes have `Y_c(□) ⊆ Y` (`card_cubes_sub_le`).
* A block `y` of `T^{(n+1)}` whose union, the cells carrying the `½Ma_n`-ball about its point, is `Y` has its point in
  a cell of `Y` (`ballCells_self`); a cell of side `Ma_n = L^{m_M − 1}a_{n+1}` contains `(L^{m_M − 1})⁴` points of
  `T^{(n+1)}`, so at most `(L^{m_M − 1})⁴#(Y)` blocks have the union `Y` (`card_blocks_le`, `card_sites_cells`).
* `corner_mem_stepCells`, `corner_injective`, `card_cubes_sub_le`, `card_blocks_le`. -/

open scoped Classical
open Finset

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices SeqDom

variable (S : SeqDom)

/-- **The cell centred at the corner `ka` lies in `Y_c(□)`.** -/
theorem corner_mem_stepCells (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) :
    (fun ν => ((((k ν : ℕ) : ℝ) * stepSide S n : ℝ) : AddCircle (ellT S.L S.mT))) ∈ stepCells S n k := by
  refine mem_image.2 ⟨fun _ => 1, mem_univ _, ?_⟩
  funext ν
  congr 1
  simp

/-- **Distinct corners are distinct points of the torus.** -/
theorem corner_injective {n : ℕ} (hn : n ≤ S.k) :
    Function.Injective fun k : Fin 4 → Fin (stepQ S n) =>
      (fun ν => ((((k ν : ℕ) : ℝ) * stepSide S n : ℝ) : AddCircle (ellT S.L S.mT))) := by
  intro k k' he
  have hp := ellT_eq_stepQ S hn
  have ha := stepSide_pos S n
  funext ν
  have e := congrFun he ν
  have hmem : ∀ m : Fin (stepQ S n), ((m : ℕ) : ℝ) * stepSide S n ∈ Set.Ico (0 : ℝ) (0 + ellT S.L S.mT) := by
    intro m
    refine ⟨by positivity, ?_⟩
    rw [zero_add, hp]
    have : ((m : ℕ) : ℝ) < (stepQ S n : ℝ) := by exact_mod_cast m.isLt
    nlinarith
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (k ν)) (hmem (k' ν))).1 e
  have h2 : ((k ν : ℕ) : ℝ) = ((k' ν : ℕ) : ℝ) := by
    have := mul_right_cancel₀ ha.ne' this
    exact this
  exact Fin.ext (by exact_mod_cast h2)

/-- **At most `#(Y)` cubes of the step have `Y_c(□) ⊆ Y`.** -/
theorem card_cubes_sub_le {n : ℕ} (hn : n ≤ S.k) (Y : Finset (Tor (ellT S.L S.mT))) :
    (univ.filter fun k : Fin 4 → Fin (stepQ S n) => stepCells S n k ⊆ Y).card ≤ Y.card := by
  refine card_le_card_of_injOn (fun k : Fin 4 → Fin (stepQ S n) =>
    (fun ν => ((((k ν : ℕ) : ℝ) * stepSide S n : ℝ) : AddCircle (ellT S.L S.mT)))) (fun k hk => ?_)
    (fun k _ k' _ h => corner_injective S hn h)
  exact (mem_filter.1 hk).2 (corner_mem_stepCells S n k)

end StepCubes

namespace RetainedUnit

open Lattices SeqDom RetainedGauge SequenceAverages SequenceIndex MultiscaleAverages

/-- **At most `(L^{m_M − 1})⁴#(Y)` blocks of `T^{(n+1)}` have the union `Y`**, the union of a block being the cells of
side `Ma_n` carrying the `½Ma_n`-ball about its point. -/
theorem card_blocks_le (S : SeqDom) {n : ℕ} (hn : n + 1 ≤ S.k) (hmM : 1 ≤ S.mM) (hmn : S.mM + n ≤ S.mT + S.k)
    (Y : Finset (Tor (ellT S.L S.mT)))
    (hY : ∀ c ∈ Y, c ∈ Lat (ellT S.L S.mT) (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n)) :
    (univ.filter fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S (n + 1) y) = Y).card ≤
      Y.card * (S.L ^ (S.mM - 1)) ^ 4 := by
  have hside : ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = ((S.L ^ (S.mM - 1) : ℕ) : ℝ) * sp S.L S.k (n + 1) := by
    have e : S.mM = S.mM - 1 + 1 := by omega
    simp only [sp]
    push_cast
    conv_lhs => rw [e]
    ring
  have ha : 0 < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n := by
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    have : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
    positivity
  have hsub : (univ.filter fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
      StepCubes.ballCells (((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n) (levelPoint S (n + 1) y) = Y) ⊆
      univ.filter fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
        levelPoint S (n + 1) y ∈ ⋃ c ∈ (Y : Set (Tor (ellT S.L S.mT))),
          cell (((S.L ^ (S.mM - 1) : ℕ) : ℝ) * sp S.L S.k (n + 1)) c := by
    intro y hy
    have hyY := (mem_filter.1 hy).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    have h := StepCubes.ballCells_self ha (levelPoint S (n + 1) y)
    rw [hyY, hside] at h
    exact h
  refine (card_le_card hsub).trans (card_sites_cells S (m := S.mM - 1) (by omega) hn Y fun c hc => ?_)
  rw [← hside]
  exact hY c hc

end RetainedUnit
end CoreLean
