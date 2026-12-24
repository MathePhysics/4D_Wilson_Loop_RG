module

public import CoreLean.WalkConn

@[expose] public section

/-! # Wall-connected sets of cells

`prop:localised-action`(i) sums over the domains `Y ∈ 𝐃_n`, the connected unions of cubes of `π_n`; its proof
("the centres are connected unions of cubes of `π_n`", the constituent expansion over "the connected unions
`Y₀ ⊃ Y_𝔠`") uses that every term of the potential lives on a connected union. On the torus `Tor p` with the cells of
side `a` about the points of a lattice, a set `C` of centres is *wall-connected* (`WConn`) if any two of its points are
joined by steps `± a` in one coordinate through `C`, the relation `StepIn` of the walk layer.

* `WConn.union`: two wall-connected sets with a common point have a wall-connected union.
* `WConn.reach`: a wall-connected set `C₀` together with a set `σ` each of whose points is joined to `C₀` inside
  `C₀ ∪ σ` is wall-connected (the cube terms and the constituents, whose parameters `σ` are joined to the centre).
* `WConn.image`: the image of a wall-connected set under a map which sends a step to an equal point or to a step is
  wall-connected (the cubes of `π_n` containing the cubes of a finer grid).
* `int_box_wconn`: the lattice points `π(V a)`, `V_ν` in an interval of `ℤ`, are wall-connected, one coordinate being changed at a time
  (the `2⁴` cells `ballCells`, the `4⁴` cells `stepCells`); `lat_ball_wconn`: so are the lattice points in a closed ball. -/

open Set

noncomputable section

namespace CoreLean
namespace Lattices

open WalkFamilies

variable {p : ℝ}

/-- **Wall-connected**: any two points of `C` are joined by steps `± a` in one coordinate through `C`. -/
def WConn (a : ℝ) (C : Set (Tor p)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, Relation.ReflTransGen (StepIn p a C) u v

lemma WConn.union {a : ℝ} {A B : Set (Tor p)} (hA : WConn a A) (hB : WConn a B) (hAB : (A ∩ B).Nonempty) :
    WConn a (A ∪ B) := by
  obtain ⟨w, hwA, hwB⟩ := hAB
  have hA' : ∀ u ∈ A, ∀ v ∈ A, Relation.ReflTransGen (StepIn p a (A ∪ B)) u v := fun u hu v hv =>
    reach_mono subset_union_left (hA u hu v hv)
  have hB' : ∀ u ∈ B, ∀ v ∈ B, Relation.ReflTransGen (StepIn p a (A ∪ B)) u v := fun u hu v hv =>
    reach_mono subset_union_right (hB u hu v hv)
  rintro u (hu | hu) v (hv | hv)
  · exact hA' u hu v hv
  · exact (hA' u hu w hwA).trans (hB' w hwB v hv)
  · exact (hB' u hu w hwB).trans (hA' w hwA v hv)
  · exact hB' u hu v hv

/-- **A set joined to a wall-connected set inside the union is wall-connected with it.** -/
lemma WConn.reach {a : ℝ} {C₀ σ : Set (Tor p)} (h₀ : WConn a C₀)
    (hσ : ∀ c ∈ σ, ∃ c₀ ∈ C₀, Relation.ReflTransGen (StepIn p a (C₀ ∪ σ)) c₀ c) : WConn a (C₀ ∪ σ) := by
  have hbase : ∀ u ∈ C₀ ∪ σ, ∃ u₀ ∈ C₀, Relation.ReflTransGen (StepIn p a (C₀ ∪ σ)) u₀ u := by
    rintro u (hu | hu)
    · exact ⟨u, hu, Relation.ReflTransGen.refl⟩
    · exact hσ u hu
  intro u hu v hv
  obtain ⟨u₀, hu₀, hu'⟩ := hbase u hu
  obtain ⟨v₀, hv₀, hv'⟩ := hbase v hv
  exact (reach_symm hu').trans ((reach_mono subset_union_left (h₀ u₀ hu₀ v₀ hv₀)).trans hv')

/-- **The image of a wall-connected set** under a map which sends each step to one point or to a step. -/
lemma WConn.image {a a' : ℝ} {p' : ℝ} {C : Set (Tor p)} (h : WConn a C) (f : Tor p → Tor p')
    (hf : ∀ u v, StepIn p a C u v → f u = f v ∨ StepIn p' a' (f '' C) (f u) (f v)) : WConn a' (f '' C) := by
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  induction h u hu v hv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    rcases hf _ _ hst with he | hs
    · rw [← he]; exact ih hst.1
    · exact (ih hst.1).tail hs

/-- The lattice point `π(V a)` of an integer vector. -/
def latPt (a : ℝ) (V : Fin 4 → ℤ) : Tor p := projT p fun ν => (V ν : ℝ) * a

lemma latPt_update_succ (a : ℝ) (V : Fin 4 → ℤ) (ν : Fin 4) :
    latPt (p := p) a (Function.update V ν (V ν + 1)) = latPt a V + Pi.single ν ((a : ℝ) : AddCircle p) := by
  funext μ
  rcases eq_or_ne μ ν with rfl | hμ
  · simp only [latPt, projT, Function.update_self, Pi.add_apply, Pi.single_eq_same]
    rw [← AddCircle.coe_add]
    push_cast
    ring_nf
  · simp [latPt, projT, Function.update_of_ne hμ, Pi.single_eq_of_ne hμ]

/-- **An integer box is wall-connected**: the lattice points `π(V a)` with `V_ν` in an interval of `ℤ` for every `ν`,
one coordinate being changed by `± 1` at a time. -/
theorem int_box_wconn (a : ℝ) (P : Fin 4 → ℤ → Prop)
    (hP : ∀ ν x y z, P ν x → P ν y → x ≤ z → z ≤ y → P ν z) :
    WConn (p := p) a (latPt a '' {V | ∀ ν, P ν (V ν)}) := by
  set B := {V : Fin 4 → ℤ | ∀ ν, P ν (V ν)}
  set C := latPt (p := p) a '' B
  have hline : ∀ (m : ℕ) (V : Fin 4 → ℤ) (ν : Fin 4) (t : ℤ), (t - V ν).natAbs = m → V ∈ B → P ν t →
      Relation.ReflTransGen (StepIn p a C) (latPt a V) (latPt a (Function.update V ν t)) := by
    intro m
    induction m with
    | zero =>
      intro V ν t hm _ _
      rw [show t = V ν by omega, Function.update_eq_self]
    | succ m ih =>
      intro V ν t hm hV ht
      have hupd : ∀ e : ℤ, Function.update (Function.update V ν (V ν + e)) ν t = Function.update V ν t := fun e =>
        Function.update_idem _ _ _
      rcases lt_or_gt_of_ne (show t ≠ V ν by omega) with hlt | hgt
      · set V' := Function.update V ν (V ν + -1)
        have hV' : V' ∈ B := fun μ => by
          rcases eq_or_ne μ ν with rfl | hμ
          · simp only [V', Function.update_self]; exact hP μ t (V μ) _ ht (hV μ) (by omega) (by omega)
          · simp only [V', Function.update_of_ne hμ]; exact hV μ
        have hback : Function.update V' ν (V' ν + 1) = V := by
          funext μ
          rcases eq_or_ne μ ν with rfl | hμ
          · simp [V']
          · simp [V', Function.update_of_ne hμ]
        have hstep : latPt (p := p) a V = latPt a V' + Pi.single ν ((a : ℝ) : AddCircle p) := by
          rw [← latPt_update_succ, hback]
        have h2 := ih V' ν t (by simp only [V', Function.update_self]; omega) hV' ht
        rw [hupd] at h2
        exact Relation.ReflTransGen.head ⟨⟨V, hV, rfl⟩, ⟨V', hV', rfl⟩, ν, Or.inr hstep⟩ h2
      · set V' := Function.update V ν (V ν + 1)
        have hV' : V' ∈ B := fun μ => by
          rcases eq_or_ne μ ν with rfl | hμ
          · simp only [V', Function.update_self]; exact hP μ (V μ) t _ (hV μ) ht (by omega) (by omega)
          · simp only [V', Function.update_of_ne hμ]; exact hV μ
        have h2 := ih V' ν t (by simp only [V', Function.update_self]; omega) hV' ht
        rw [hupd] at h2
        exact Relation.ReflTransGen.head ⟨⟨V, hV, rfl⟩, ⟨V', hV', rfl⟩, ν, Or.inl (latPt_update_succ a V ν)⟩ h2
  have hupd : ∀ V ∈ B, ∀ ν t, P ν t →
      Relation.ReflTransGen (StepIn p a C) (latPt a V) (latPt a (Function.update V ν t)) ∧
        Function.update V ν t ∈ B := fun V hV ν t ht =>
    ⟨hline _ V ν t rfl hV ht, fun μ => by
      rcases eq_or_ne μ ν with rfl | hμ
      · simpa using ht
      · simpa [Function.update_of_ne hμ] using hV μ⟩
  rintro _ ⟨V, hV, rfl⟩ _ ⟨V', hV', rfl⟩
  obtain ⟨h0, hV0⟩ := hupd V hV 0 (V' 0) (hV' 0)
  obtain ⟨h1, hV1⟩ := hupd _ hV0 1 (V' 1) (hV' 1)
  obtain ⟨h2, hV2⟩ := hupd _ hV1 2 (V' 2) (hV' 2)
  obtain ⟨h3, -⟩ := hupd _ hV2 3 (V' 3) (hV' 3)
  have e : V' = Function.update (Function.update (Function.update (Function.update V 0 (V' 0)) 1 (V' 1)) 2 (V' 2))
      3 (V' 3) := by
    funext ν
    fin_cases ν <;> simp
  rw [e]
  exact ((h0.trans h1).trans h2).trans h3

/-- **The lattice points in a closed ball are wall-connected.** -/
theorem lat_ball_wconn {a : ℝ} (ha : 0 < a) {K : ℕ} (hp : p = K * a) (yt : Fin 4 → ℝ) {R : ℝ} (hR : 0 ≤ R) :
    WConn a {c : Tor p | c ∈ Lat p a ∧ dist c (projT p yt) ≤ R} := by
  have e : {c : Tor p | c ∈ Lat p a ∧ dist c (projT p yt) ≤ R} =
      latPt a '' {V | ∀ ν, (fun ν (x : ℤ) => |(x : ℝ) * a - yt ν| ≤ R) ν (V ν)} := by
    ext c
    constructor
    · rintro ⟨hc, hd⟩
      obtain ⟨Kv, rfl, hKv⟩ := lat_int_of_dist hp hc hd
      exact ⟨Kv, hKv, rfl⟩
    · rintro ⟨V, hV, rfl⟩
      refine ⟨latC_mul' a V, ?_⟩
      refine (dist_projT_le _ _).trans (norm_le_of_coord' hR fun ν => ?_)
      exact hV ν
  rw [e]
  refine int_box_wconn (p := p) a (fun ν (x : ℤ) => |(x : ℝ) * a - yt ν| ≤ R) fun ν x y z hx hy hxz hzy => ?_
  have hxz' : (x : ℝ) * a ≤ (z : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hxz) ha.le
  have hzy' : (z : ℝ) * a ≤ (y : ℝ) * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hzy) ha.le
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith only [hx.1, hy.2, hxz', hzy']

end Lattices
end CoreLean
