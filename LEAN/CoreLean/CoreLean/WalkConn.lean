module

public import CoreLean.XPlus
public import CoreLean.CellBox

@[expose] public section

/-!
# The cells which meet `X⁺(ω)` form a connected union

The step of the proof of `lem:determinant-polymers`(i): the cells of a grid of the torus which meet `X⁺(ω)` are
joined by steps `± a` in one coordinate through such cells (`walk_cells_reach`). The cells which meet one closed cube
`Q_l` are so joined (`cell_ball_reach`); two consecutive cubes of the walk have enlarged cubes `□̃^{r+4}` with a common
site, which lies in `Q_l ∩ Q_{l+1}`, and the cell of this point meets both; so every cell which meets some `Q_l` is
joined to a fixed cell which meets `Q_0`, by induction along the walk.
-/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The cells of the grid of side `a` which meet `X⁺(ω)`. -/
def walkCells (a : ℝ) (n : ℕ) (ω : RWalk hD RW) : Set Torus :=
  {c | c ∈ Lat (ellT S.L S.mT) a ∧ (cell a c ∩ Xplus n ω).Nonempty}

lemma exists_lift_torus (y : Torus) : ∃ yt : Fin 4 → ℝ, projT (ellT S.L S.mT) yt = y := by
  choose yt hyt using fun ν => QuotientAddGroup.mk_surjective (y ν)
  exact ⟨yt, funext hyt⟩

lemma StepIn_symm {p a : ℝ} {C : Set (Tor p)} {u v : Tor p} (h : StepIn p a C u v) : StepIn p a C v u := by
  obtain ⟨hu, hv, μ, h⟩ := h
  exact ⟨hv, hu, μ, h.symm⟩

lemma reach_symm {p a : ℝ} {C : Set (Tor p)} {u v : Tor p}
    (h : Relation.ReflTransGen (StepIn p a C) u v) : Relation.ReflTransGen (StepIn p a C) v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (StepIn_symm hab) ih

lemma reach_mono {p a : ℝ} {C C' : Set (Tor p)} (hC : C ⊆ C') {u v : Tor p}
    (h : Relation.ReflTransGen (StepIn p a C) u v) : Relation.ReflTransGen (StepIn p a C') u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.tail ih (StepIn.mono hC hab)

/-- **The cells which meet `X⁺(ω)` are joined by steps `± a` through such cells.** -/
theorem walk_cells_reach {a : ℝ} (ha : 0 < a) {K : ℕ} (hp : ellT S.L S.mT = K * a) (n : ℕ) (ω : RWalk hD RW)
    {c c' : Torus} (hc : c ∈ walkCells a n ω) (hc' : c' ∈ walkCells a n ω) :
    Relation.ReflTransGen (StepIn (ellT S.L S.mT) a (walkCells a n ω)) c c' := by
  set C := walkCells (S := S) (hD := hD) a n ω
  -- the radius and the centre of `Q_l`
  set ρ : ℕ → ℝ := fun l => if h : l < ω.cubes.length then
    ((((ω.cubes[l]).2 : ℕ) : ℝ) + 10) * sM S (ω.cubes[l]).1.1 + sp S.L S.k n else 0 with hρdef
  have hρ0 : ∀ l, 0 ≤ ρ l := fun l => by
    simp only [hρdef]
    split_ifs
    · have := sM_pos (S := S) (ω.cubes[l]).1.1
      have := Lattices.sp_pos (k := S.k) S.Lpos n
      positivity
    · exact le_rfl
  have hlift : ∀ l, ∃ yt : Fin 4 → ℝ, l < ω.cubes.length →
      projT (ellT S.L S.mT) yt = cubeC hM hR (q := (ω.cubes[l]!).1) := fun l =>
    let ⟨yt, h⟩ := exists_lift_torus (S := S) (cubeC hM hR (q := (ω.cubes[l]!).1))
    ⟨yt, fun _ => h⟩
  choose yt hyt using hlift
  -- `Q_l` is the closed ball of radius `ρ l` about `π(yt l)`
  have hQ : ∀ l (hl : l < ω.cubes.length), walkCP n ω l = Metric.closedBall (projT (ellT S.L S.mT) (yt l)) (ρ l) :=
    fun l hl => by
      rw [walkCP_of_lt n ω hl, hyt l hl]
      simp only [hρdef, hl, ↓reduceDIte, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hl,
        Option.getD_some]
  have hQX : ∀ l, l < ω.cubes.length → walkCP n ω l ⊆ Xplus n ω := fun l hl x hx =>
    (mem_Xω_walkCP n ω x).1 ⟨l, by omega, hx⟩
  have hsub : ∀ l (hl : l < ω.cubes.length),
      ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt l)) (ρ l) ⊆ C := fun l hl d ⟨hd, x, hx1, hx2⟩ =>
    ⟨hd, x, hx1, hQX l hl (by rw [hQ l hl]; exact hx2)⟩
  have h0 : 0 < ω.cubes.length := length_pos ω
  -- a fixed cell which meets `Q_0`
  obtain ⟨c₀, hc₀L, hc₀⟩ := cells_cover ha (projT (ellT S.L S.mT) (yt 0))
  have hc₀B : c₀ ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt 0)) (ρ 0) :=
    ⟨hc₀L, _, hc₀, Metric.mem_closedBall_self (hρ0 0)⟩
  -- every cell which meets `Q_l` is joined to `c₀`
  have key : ∀ l (hl : l < ω.cubes.length) (d : Torus),
      d ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt l)) (ρ l) →
      Relation.ReflTransGen (StepIn (ellT S.L S.mT) a C) d c₀ := by
    intro l
    induction l with
    | zero =>
      intro hl d hd
      exact reach_mono (hsub 0 hl) (cell_ball_reach ha hp (hρ0 0) hd hc₀B)
    | succ l ih =>
      intro hl d hd
      have hl' : l < ω.cubes.length := by omega
      -- a common site of the enlarged cubes of the consecutive cubes
      obtain ⟨x, hx1, hx2⟩ := List.isChain_iff_getElem.1 ω.chain l hl
      have hmem : ∀ j (hj : j < ω.cubes.length) {z : Fine}, z ∈ enl (ω.cubes[j]).1 ((ω.cubes[j]).2 + 4) →
          S.ef z ∈ Metric.closedBall (projT (ellT S.L S.mT) (yt j)) (ρ j) := fun j hj z hz => by
        rw [← hQ j hj]
        refine walkC_sub_walkCP n ω j ?_
        rw [walkC_of_lt ω hj]
        exact ⟨z, tcube_mono S _ _ (by omega) hz, rfl⟩
      obtain ⟨c₁, hc₁L, hc₁⟩ := cells_cover ha (S.ef x)
      have hB1 : c₁ ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt l)) (ρ l) :=
        ⟨hc₁L, _, hc₁, hmem l hl' hx1⟩
      have hB2 : c₁ ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt (l + 1))) (ρ (l + 1)) :=
        ⟨hc₁L, _, hc₁, hmem (l + 1) hl hx2⟩
      exact Relation.ReflTransGen.trans (reach_mono (hsub (l + 1) hl)
        (cell_ball_reach ha hp (hρ0 (l + 1)) hd hB2)) (ih hl' c₁ hB1)
  -- the cells of `c` and `c'` meet some `Q_l`
  have hball : ∀ d ∈ C, ∃ l, ∃ hl : l < ω.cubes.length,
      d ∈ ballCells (ellT S.L S.mT) a (projT (ellT S.L S.mT) (yt l)) (ρ l) := by
    rintro d ⟨hdL, y, hy1, hy2⟩
    obtain ⟨l, hl, hyl⟩ := (mem_Xω_walkCP n ω y).2 hy2
    have hl' : l < ω.cubes.length := by omega
    exact ⟨l, hl', hdL, y, hy1, by rw [← hQ l hl']; exact hyl⟩
  obtain ⟨l, hl, hd⟩ := hball c hc
  obtain ⟨l', hl', hd'⟩ := hball c' hc'
  exact Relation.ReflTransGen.trans (key l hl c hd) (reach_symm (key l' hl' c' hd'))

end WalkFamilies

end CoreLean
