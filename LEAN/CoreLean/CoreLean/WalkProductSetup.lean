module

public import CoreLean.WalkLinkCount

@[expose] public section

/-! # `lem:walk-expansion-product`: the walks as abstract walks of `WalkProduct`

BALABAN_CORE.tex, l. 9780. The abstract theorems of `WalkProduct` (`product_bound`, `product_unlinked`) are stated for a
type of walks closed under composition. Walks with radii are closed under composition only when the junction cubes meet;
the distance `d_ω` is defined from the cubes alone. So the abstract walks are the nonempty lists of cubes of `𝒟` with
radii (`CubeList`), composed by concatenation (`walksB`), with `first`, `last` the points of `𝐁` in the enlarged cubes
`□̃^{r+4}` of the first and the last cube and `d_ω` the least weighted length of a path through the enlarged cubes
`□̃^{r+9}` in their order; the setting of the points is `retainedCompositionSetting`.

* `CubeList.dF_le`, `CubeList.dist_append_le`: `d ≤ d_ω`, `d_{ωω'}(y, y') ≤ d_ω(y, y'') + d_{ω'}(y'', y')`;
* `RWalk.toCL`, `RWalk.dist_toCL`, `toCL_append`: a walk as a cube list;
* `sum_exp_dB_le`: `eq:summation` with `α = ¼` on the points of `𝐁`;
* `IsWalkFamily.toBound`, `bound_of_Bound`: (W1) of a family and the abstract `Bound`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)

variable (hD) in
/-- Nonempty lists of cubes of `𝒟` with radii: formal walks, composed by concatenation. -/
def CubeList := {l : List (Cube S hM hR × ℕ) // l ≠ [] ∧ ∀ c ∈ l, (toDomainsDirichlet S hM hR hD).InD c.1}

/-- The lengths of the paths through the enlarged cubes `□̃^{r+9}` of a cube list, in their order. -/
def CubeList.costs (l : CubeList hD) (y y' : Fine) : Set ℝ :=
  {d | ∃ z : ℕ → Fine, (∀ i (h : i < l.1.length), z i ∈ enl (l.1[i]).1 ((l.1[i]).2 + 9)) ∧
    d = pathCost y y' l.1.length z}

/-- `d_ω` of a cube list. -/
def CubeList.dist (l : CubeList hD) (y y' : Fine) : ℝ := sInf (l.costs y y')

lemma CubeList.costs_nonempty (l : CubeList hD) (y y' : Fine) : (l.costs y y').Nonempty := by
  classical
  have hex : ∀ i (h : i < l.1.length), ∃ x : Fine, x ∈ enl (l.1[i]).1 ((l.1[i]).2 + 9) :=
    fun i h => exists_mem_enl hD (l.2.2 _ (List.getElem_mem h)) _
  let z : ℕ → Fine := fun i => if h : i < l.1.length then (hex i h).choose else
    (hex 0 (List.length_pos_of_ne_nil l.2.1)).choose
  exact ⟨_, z, fun i h => by simp only [z, dif_pos h]; exact (hex i h).choose_spec, rfl⟩

lemma CubeList.costs_bdd (l : CubeList hD) (y y' : Fine) : BddBelow (l.costs y y') :=
  ⟨0, by rintro d ⟨z, -, rfl⟩; exact pathCost_nonneg y y' _ z⟩

/-- **`d(y, y') ≤ d_ω(y, y')`.** -/
lemma CubeList.dF_le (l : CubeList hD) (y y' : Fine) : S.dF y y' ≤ l.dist y y' :=
  le_csInf (l.costs_nonempty y y') (by rintro d ⟨z, -, rfl⟩; exact dF_le_pathCost y y' _ z)

/-- The concatenation of two cube lists. -/
def CubeList.app (l l' : CubeList hD) : CubeList hD :=
  ⟨l.1 ++ l'.1, by simp [l.2.1], fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact l.2.2 c h
    · exact l'.2.2 c h⟩

/-- **`d_{ωω'}(y, y') ≤ d_ω(y, y'') + d_{ω'}(y'', y')`.** -/
lemma CubeList.dist_app_le (l l' : CubeList hD) (y y'' y' : Fine) :
    (l.app l').dist y y' ≤ l.dist y y'' + l'.dist y'' y' := by
  have hn : 0 < l.1.length := List.length_pos_of_ne_nil l.2.1
  have hn' : 0 < l'.1.length := List.length_pos_of_ne_nil l'.2.1
  have key : ∀ a ∈ l.costs y y'', ∀ b ∈ l'.costs y'' y', (l.app l').dist y y' ≤ a + b := by
    rintro a ⟨z, hz, rfl⟩ b ⟨z', hz', rfl⟩
    refine csInf_le ((l.app l').costs_bdd y y') ⟨fun i => if i < l.1.length then z i else
      z' (i - l.1.length), fun i hi => ?_, rfl⟩ |>.trans ?_
    · have hi2 : i < (l.1 ++ l'.1).length := hi
      change (if i < l.1.length then z i else z' (i - l.1.length)) ∈
        enl ((l.1 ++ l'.1)[i]'hi2).1 (((l.1 ++ l'.1)[i]'hi2).2 + 9)
      have hi3 := hi2
      rw [List.length_append] at hi3
      by_cases hi' : i < l.1.length
      · rw [if_pos hi', List.getElem_append_left hi']
        exact hz i hi'
      · rw [if_neg hi', List.getElem_append_right (by omega)]
        exact hz' _ (by omega)
    · show pathCost y y' (l.1 ++ l'.1).length _ ≤ _
      rw [List.length_append]
      exact pathCost_append y y'' y' hn hn' z z'
  have h1 : ∀ b ∈ l'.costs y'' y', (l.app l').dist y y' - b ≤ l.dist y y'' :=
    fun b hb => le_csInf (l.costs_nonempty y y'') fun a ha => by linarith [key a ha b hb]
  have h2 : (l.app l').dist y y' - l.dist y y'' ≤ l'.dist y'' y' :=
    le_csInf (l'.costs_nonempty y'' y') fun b hb => by linarith [h1 b hb]
  linarith

lemma CubeList.app_head (l l' : CubeList hD) : (l.app l').1.head (l.app l').2.1 = l.1.head l.2.1 :=
  List.head_append_of_ne_nil l.2.1

lemma CubeList.app_getLast (l l' : CubeList hD) :
    (l.app l').1.getLast (l.app l').2.1 = l'.1.getLast l'.2.1 :=
  List.getLast_append_of_ne_nil _ l'.2.1

open Classical in
variable (hD) in
/-- **The cube lists as abstract walks** over the points of `𝐁`. -/
def walksB : WalkProduct.Walks (Bp S) (CubeList hD) where
  first l := Finset.univ.filter fun y : Bp S => y.1 ∈ enl (l.1.head l.2.1).1 ((l.1.head l.2.1).2 + 4)
  last l := Finset.univ.filter fun y : Bp S => y.1 ∈ enl (l.1.getLast l.2.1).1 ((l.1.getLast l.2.1).2 + 4)
  dw l y y' := l.dist y.1 y'.1
  comp := CubeList.app
  first_comp l l' := by rw [CubeList.app_head]
  last_comp l l' := by rw [CubeList.app_getLast]
  dw_comp l l' y y'' y' := CubeList.dist_app_le l l' y.1 y''.1 y'.1

/-- A walk as a cube list. -/
def RWalk.toCL (ω : RWalk hD RW) : CubeList hD := ⟨ω.cubes, ω.ne, fun c hc => (ω.mem c hc).1⟩

lemma RWalk.dist_toCL (ω : RWalk hD RW) (y y' : Fine) : ω.dist y y' = ω.toCL.dist y y' := ω.dist_eq y y'

lemma toCL_append (ω ω' : RWalk hD RW) (h) : (ω.append ω' h).toCL = (walksB hD).comp ω.toCL ω'.toCL := rfl

open Classical in
lemma mem_first_toCL (ω : RWalk hD RW) (y : Bp S) :
    y ∈ (walksB hD).first ω.toCL ↔ y.1 ∈ enl ω.first.1 (ω.first.2 + 4) := by
  simp [walksB, RWalk.toCL, RWalk.first]

open Classical in
lemma mem_last_toCL (ω : RWalk hD RW) (y : Bp S) :
    y ∈ (walksB hD).last ω.toCL ↔ y.1 ∈ enl ω.last.1 (ω.last.2 + 4) := by
  simp [walksB, RWalk.toCL, RWalk.last]

/-- **`eq:summation` with `α = ¼` on the points of `𝐁`**: `Σ_{y''} e^{-δd(y, y'')/4} ≤ c₁(¼, δ)`. -/
lemma sum_exp_dB_le {δ : ℝ} (hδ : 0 < δ)
    (hRM : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) :
    ∑ y'' : Bp S, Real.exp (-(δ / 4 * (retainedCompositionSetting S).d y y'')) ≤ (S.toContSeq).c1 (1 / 4) δ := by
  classical
  have h := S.summation_fine (α := 1 / 4) (δ := δ) (by norm_num) hδ hRM y.2
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun y'' _ => ?_) h
  show Real.exp (-(δ / 4 * dB S y y'')) = Real.exp (-(1 / 4 * δ * S.dF y.1 y''.1))
  simp only [dB]
  ring_nf

open Classical in
/-- **(W1) of a family as the abstract `Bound`** (the additional decay `0`). -/
lemma IsWalkFamily.toBound {G : GaugeGroup N} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*}
    {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
    (h : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) {ι : I} {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (ω ι).X Φ) :
    WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) (κ₁.blk Φ.U) (κ₂.blk Φ.U) (K ι Φ)
      (ω ι).toCL (b ι) p δ 0 := by
  intro f
  refine ⟨fun y hy => h.vanishes_first ι Φ hΦ f y fun h' => hy ((mem_first_toCL _ y).2 h'), fun y hy => ?_⟩
  refine (h.bound ι Φ hΦ f y ((mem_first_toCL _ y).1 hy)).trans (le_of_eq ?_)
  simp only [zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr ?_ fun y' _ => ?_
  · ext y'; rw [mem_last_toCL]; simp
  · rw [RWalk.dist_toCL]; rfl

open Classical in
/-- **The abstract `Bound` as (W1)** at a walk: the vanishing off the first enlarged cube and the bound
`eq:walk-expansion-term`. -/
lemma bound_of_Bound {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] {n₁ : E₁ → Bp S → ℝ} {n₂ : E₂ → Bp S → ℝ} {T : E₁ → E₂} {ω : RWalk hD RW} {b : ℝ}
    {p : ℤ} {δ : ℝ}
    (h : WalkProduct.Bound (retainedCompositionSetting S) (walksB hD) n₁ n₂ T ω.toCL b p δ 0) :
    (∀ f (y : Bp S), y.1 ∉ enl ω.first.1 (ω.first.2 + 4) → n₂ (T f) y = 0) ∧
    ∀ f (y : Bp S), y.1 ∈ enl ω.first.1 (ω.first.2 + 4) →
      n₂ (T f) y ≤ b * vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
          Real.exp (-(δ * ω.dist y.1 y'.1)) * n₁ f y' := by
  refine ⟨fun f y hy => (h f).1 y fun h' => hy ((mem_first_toCL _ y).1 h'), fun f y hy => ?_⟩
  refine ((h f).2 y ((mem_first_toCL _ y).2 hy)).trans (le_of_eq ?_)
  simp only [zero_mul, add_zero]
  congr 1
  refine Finset.sum_congr ?_ fun y' _ => ?_
  · ext y'; rw [mem_last_toCL]; simp
  · rw [RWalk.dist_toCL]; rfl

end WalkFamilies
end CoreLean

end
