module

public import CoreLean.ParamLocE
public import CoreLean.ParamLocalisationA

@[expose] public section

/-!
# `eq:parameter-localisation`, B: the union of the components of `Y(σ)` which meet `Y_c` splits `Y(σ)`

`Y(σ)` is the union of the cells of `Y_c` and of `σ` (`def:parameter-operators`(iii)); `Y₀(σ)` is the union of its
connected components which contain a cube of `Y_c` (the cells joined by steps `± a` through cells of `Y(σ)` to a cell
of `Y_c`, `reachCells`). Every enlarged cube `□̃^{r+9} ⊆ Y(σ)` of a walk lies in `Y₀(σ)` or is disjoint from it
(`splitBy_reach`): its cells are cells of `Y(σ)` (every site lies in exactly one cell, `cell_unique`) and are joined
through its cells (`enl_cells_reach`).
* `reachCells`, `Y0Set`, `splitBy_reach`. -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The cells of `Y(σ)` joined to a cell of `Y_c` through cells of `Y(σ)`. -/
def reachCells (m n : ℕ) (Ycells σ : Set Torus) : Set Torus :=
  {c | ∃ c₀ ∈ Ycells, Relation.ReflTransGen (StepIn (ellT S.L S.mT) (piSide (S := S) m n) (Ycells ∪ σ)) c₀ c}

/-- **`Y₀(σ)`**: the union of the cells joined to `Y_c` inside `Y(σ)`. -/
def Y0Set (m n : ℕ) (Ycells σ : Set Torus) : Set Torus :=
  ⋃ c ∈ reachCells (S := S) m n Ycells σ, cell (piSide (S := S) m n) c

/-- **`Y₀(σ)` splits `Y(σ)`.** -/
theorem splitBy_reach {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {Ycells σ : Set Torus}
    (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n)) (hσL : σ ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c) :
    SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' Y0Set (S := S) m n Ycells σ) := by
  set a := piSide (S := S) m n
  intro q hq r hr hY
  set Q := enl q (r + 9)
  -- the cell of a site of `Y(σ)` is a cell of `Y(σ)`
  have hcellY : ∀ x : Fine, x ∈ YSigma (S := S) m n Yc σ → ∃ c ∈ Ycells ∪ σ, S.ef x ∈ cell a c := by
    intro x hx
    simp only [YSigma, Set.mem_preimage, Set.mem_union, Set.mem_iUnion] at hx
    rcases hx with hx | ⟨c, hc, hx⟩
    · rw [hYc] at hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨c, hc, hx⟩ := hx
      exact ⟨c, Or.inl hc, hx⟩
    · exact ⟨c, Or.inr hc, hx⟩
  have hYσL : Ycells ∪ σ ⊆ Lat (ellT S.L S.mT) a := Set.union_subset hYL hσL
  -- the cells of `□̃^{r+9}` are cells of `Y(σ)`
  have hcells : enlCells a q (r + 9) ⊆ Ycells ∪ σ := by
    rintro d ⟨hdL, y, hy, hyd⟩
    obtain ⟨c, hc, hyc⟩ := hcellY y (hY hy)
    rw [cell_unique hmn hdL (hYσL hc) hyd hyc]
    exact hc
  -- a site of `□̃^{r+9}` lies in `Y₀(σ)` iff its cell is joined to `Y_c`
  have hiff : ∀ x ∈ Q, ∀ c ∈ Ycells ∪ σ, S.ef x ∈ cell a c →
      (S.ef x ∈ Y0Set (S := S) m n Ycells σ ↔ c ∈ reachCells (S := S) m n Ycells σ) := by
    intro x _ c hc hxc
    constructor
    · intro h
      simp only [Y0Set, Set.mem_iUnion] at h
      obtain ⟨c', hc', hxc'⟩ := h
      have hc'L : c' ∈ Lat (ellT S.L S.mT) a := by
        obtain ⟨c₀, hc₀, hpath⟩ := hc'
        rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨b, -, hb⟩
        · rw [h]; exact hYL hc₀
        · exact hYσL hb.2.1
      rw [← cell_unique hmn hc'L (hYσL hc) hxc' hxc]
      exact hc'
    · intro h
      simp only [Y0Set, Set.mem_iUnion]
      exact ⟨c, h, hxc⟩
  -- two sites of `□̃^{r+9}`: their cells are joined through cells of `Y(σ)`
  have hjoin : ∀ x ∈ Q, ∀ x' ∈ Q, S.ef x ∈ Y0Set (S := S) m n Ycells σ → S.ef x' ∈ Y0Set (S := S) m n Ycells σ := by
    intro x hx x' hx' h
    obtain ⟨c, hc, hxc⟩ := hcellY x (hY hx)
    obtain ⟨c', hc', hxc'⟩ := hcellY x' (hY hx')
    have hpath := reach_mono hcells (enl_cells_reach hmn q (r + 9) ⟨hYσL hc, x, hx, hxc⟩ ⟨hYσL hc', x', hx', hxc'⟩)
    obtain ⟨c₀, hc₀, hp0⟩ := (hiff x hx c hc hxc).1 h
    exact (hiff x' hx' c' hc' hxc').2 ⟨c₀, hc₀, hp0.trans hpath⟩
  by_cases hex : ∃ x ∈ Q, S.ef x ∈ Y0Set (S := S) m n Ycells σ
  · obtain ⟨x, hx, hxY⟩ := hex
    left
    intro x' hx'
    exact hjoin x hx x' hx' hxY
  · right
    rw [Set.disjoint_left]
    intro x' hx' hx'Y
    exact hex ⟨x', hx', hx'Y⟩

end WalkFamilies
end CoreLean
