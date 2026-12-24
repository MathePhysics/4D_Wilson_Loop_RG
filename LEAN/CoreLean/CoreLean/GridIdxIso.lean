module

public import CoreLean.ContractedCoarse
public import CoreLean.ClusterRestrict
public import CoreLean.ClusterGrid

@[expose] public section

/-! # Unions of cubes which correspond under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`: "The grid map carries the cubes of `π_n` and of `π_{n+1}` in `Z`, the
domains of `𝐃_n` in `Z` (Definition `def:localisation`, which refers to the cubes and their walls only), and the operation
`Z_0 ↦ Z'_0`". On the indices of the cubes the map is a map `φ` which permutes the coordinates of the offsets between touching cubes of a
set `X` by a permutation `σ`, and the map `ψ` of the inverse grid map permutes them by `σ⁻¹`.
* `IdxIso`: the two maps; `touch_iff`, `adj_iff`, `tilde_image`, `conn_image`, `notSim_image`;
* `IdxIso.EX_image`: the function `𝖤(X)` of `eq:polymer-logarithm` at corresponding activities. -/

open scoped Classical

noncomputable section

namespace CoreLean
namespace Contracted
namespace Grid

open PolymerGrid

variable {g g' : Grid}

/-- The cube at the offset `δ`. -/
abbrev ofz (g : Grid) (δ : Fin 4 → ℤ) : g.Idx := fun ν => (δ ν : ZMod g.n)

/-- **Two maps of cubes, inverse to one another on `X` and `X'`, which carry the offsets of touching cubes by a permutation of the
coordinates.** -/
structure IdxIso (g g' : Grid) (φ : g.Idx → g'.Idx) (ψ : g'.Idx → g.Idx) (X : Finset g.Idx) (X' : Finset g'.Idx) : Prop where
  maps : ∀ c ∈ X, φ c ∈ X'
  maps' : ∀ c ∈ X', ψ c ∈ X
  li : ∀ c ∈ X, ψ (φ c) = c
  ri : ∀ c ∈ X', φ (ψ c) = c
  step : ∃ σ : Equiv.Perm (Fin 4),
    (∀ c ∈ X, ∀ δ : Fin 4 → ℤ, (∀ ν, |δ ν| ≤ 1) → c + ofz g δ ∈ X → φ (c + ofz g δ) = φ c + ofz g' (δ ∘ σ.symm)) ∧
    ∀ c ∈ X', ∀ δ : Fin 4 → ℤ, (∀ ν, |δ ν| ≤ 1) → c + ofz g' δ ∈ X' → ψ (c + ofz g' δ) = ψ c + ofz g (δ ∘ σ)

namespace IdxIso

variable {φ : g.Idx → g'.Idx} {ψ : g'.Idx → g.Idx} {X : Finset g.Idx} {X' : Finset g'.Idx}

theorem symm (h : IdxIso g g' φ ψ X X') : IdxIso g' g ψ φ X' X := ⟨h.maps', h.maps, h.ri, h.li, by
  obtain ⟨σ, h1, h2⟩ := h.step
  exact ⟨σ.symm, h2, h1⟩⟩

variable (h : IdxIso g g' φ ψ X X')
include h

lemma injOn : Set.InjOn φ X := fun c hc d hd e => by rw [← h.li c hc, e, h.li d hd]

lemma image_sub {Y : Finset g.Idx} (hY : Y ⊆ X) : Y.image φ ⊆ X' := fun c hc => by
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hc
  exact h.maps d (hY hd)

lemma image_image {Y : Finset g.Idx} (hY : Y ⊆ X) : (Y.image φ).image ψ = Y := by
  rw [Finset.image_image]
  refine (Finset.image_congr fun c hc => ?_).trans Finset.image_id
  exact h.li c (hY hc)

lemma mem_image_iff {Y : Finset g.Idx} (hY : Y ⊆ X) {c : g.Idx} (hc : c ∈ X) : φ c ∈ Y.image φ ↔ c ∈ Y :=
  ⟨fun hm => by obtain ⟨d, hd, e⟩ := Finset.mem_image.1 hm; rwa [← h.injOn (hY hd) hc e], Finset.mem_image_of_mem φ⟩

lemma image_univ : X.image φ = X' :=
  (h.image_sub subset_rfl).antisymm fun c hc => Finset.mem_image.2 ⟨ψ c, h.maps' c hc, h.ri c hc⟩

lemma touch {c d : g.Idx} (hc : c ∈ X) (hd : d ∈ X) (ht : Touch c d) : Touch (φ c) (φ d) := by
  obtain ⟨σ, hs, -⟩ := h.step
  obtain ⟨δ, hδ, rfl⟩ := touch_iff_int.1 ht
  exact touch_iff_int.2 ⟨δ ∘ σ.symm, fun ν => hδ _, hs c hc δ hδ hd⟩

lemma touch_iff {c d : g.Idx} (hc : c ∈ X) (hd : d ∈ X) : Touch (φ c) (φ d) ↔ Touch c d :=
  ⟨fun ht => by
    have := h.symm.touch (h.maps c hc) (h.maps d hd) ht
    rwa [h.li c hc, h.li d hd] at this, h.touch hc hd⟩

lemma adj {c d : g.Idx} (hc : c ∈ X) (hd : d ∈ X) (ha : (wallGraph (ZMod g.n)).Adj c d) :
    (wallGraph (ZMod g'.n)).Adj (φ c) (φ d) := by
  obtain ⟨σ, hs, -⟩ := h.step
  obtain ⟨hne, ⟨μ, b⟩, hp⟩ := ha
  refine ⟨fun e => hne (h.injOn hc hd e), (σ μ, b), ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin 4 → ℤ, δ = Pi.single μ (if b then 1 else -1) := ⟨_, rfl⟩
  have h1 : ∀ g₀ : Grid, ∀ a : g₀.Idx, ∀ μ, wallNbr (ZMod g₀.n) a (μ, b) =
      a + ofz g₀ (Pi.single μ (if b then 1 else -1)) := fun g₀ a μ => by
    funext ν
    by_cases hν : ν = μ
    · subst hν; cases b <;> simp [wallNbr, ofz, sub_eq_add_neg]
    · cases b <;> simp [wallNbr, ofz, hν]
  have h2 : ∀ ν, |δ ν| ≤ 1 := fun ν => by
    rw [hδ]
    by_cases hν : ν = μ
    · subst hν; cases b <;> simp
    · simp [hν]
  have h3 : δ ∘ σ.symm = Pi.single (σ μ) (if b then 1 else -1) := by
    funext ν
    rw [hδ, Function.comp_apply, Pi.single_apply, Pi.single_apply]
    simp only [Equiv.symm_apply_eq]
  rw [h1, ← hδ] at hp
  rw [h1, ← h3]
  subst hp
  exact hs c hc δ h2 hd

lemma adj_iff {c d : g.Idx} (hc : c ∈ X) (hd : d ∈ X) :
    (wallGraph (ZMod g'.n)).Adj (φ c) (φ d) ↔ (wallGraph (ZMod g.n)).Adj c d :=
  ⟨fun ha => by
    have := h.symm.adj (h.maps c hc) (h.maps d hd) ha
    rwa [h.li c hc, h.li d hd] at this, h.adj hc hd⟩

/-- **The operation `Y ↦ Y^∼`** is carried, for `Y^∼ ⊆ X`. -/
theorem tilde_image {Y : Finset g.Idx} (hY : tilde Y ⊆ X) : tilde (Y.image φ) = (tilde Y).image φ := by
  ext c'
  constructor
  · intro hc'
    obtain ⟨-, d', hd', ht⟩ := Finset.mem_filter.1 hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    obtain ⟨δ, hδ, rfl⟩ := touch_iff_int.1 ht
    obtain ⟨σ, hs, -⟩ := h.step
    have h1 : d + ofz g (δ ∘ σ) ∈ tilde Y :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, touch_iff_int.2 ⟨δ ∘ σ, fun ν => hδ _, rfl⟩⟩
    refine Finset.mem_image.2 ⟨_, h1, (hs d (hY (subset_tilde Y hd)) (δ ∘ σ) (fun ν => hδ _) (hY h1)).trans ?_⟩
    rw [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
  · intro hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨-, d, hd, ht⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, φ d, Finset.mem_image_of_mem φ hd, h.touch (hY (subset_tilde Y hd)) (hY hc) ht⟩

/-- **Connected unions of cubes** are carried to connected ones. -/
theorem conn_image {Y : Finset g.Idx} (hY : Y ⊆ X) (hc : g.Conn Y) : g'.Conn (Y.image φ) := by
  let f : (wallGraph (ZMod g.n)).induce (Y : Set g.Idx) →g (wallGraph (ZMod g'.n)).induce ((Y.image φ : Finset g'.Idx) : Set g'.Idx) :=
    { toFun := fun c => ⟨φ c.1, Finset.mem_coe.2 (Finset.mem_image_of_mem φ c.2)⟩
      map_rel' := fun {c d} hcd => h.adj (hY c.2) (hY d.2) hcd }
  refine SimpleGraph.Connected.map f (fun c' => ?_) hc
  obtain ⟨c, hc, e⟩ := Finset.mem_image.1 (Finset.mem_coe.1 c'.2)
  exact ⟨⟨c, hc⟩, Subtype.ext e⟩

theorem conn_iff {Y : Finset g.Idx} (hY : Y ⊆ X) : g'.Conn (Y.image φ) ↔ g.Conn Y :=
  ⟨fun hc => by
    have := h.symm.conn_image (h.image_sub hY) hc
    rwa [h.image_image hY] at this, h.conn_image hY⟩

theorem notSim_image {Y Z : Finset g.Idx} (hY : Y ⊆ X) (hZ : Z ⊆ X) : NotSim (Y.image φ) (Z.image φ) ↔ NotSim Y Z := by
  constructor
  · rintro ⟨c', hc', d', hd', hcd⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hd'
    exact ⟨c, hc, d, hd, hcd.imp (h.injOn (hY hc) (hZ hd)) (h.adj_iff (hY hc) (hZ hd)).1⟩
  · rintro ⟨c, hc, d, hd, hcd⟩
    exact ⟨φ c, Finset.mem_image_of_mem φ hc, φ d, Finset.mem_image_of_mem φ hd,
      hcd.imp (congrArg φ) (h.adj_iff (hY hc) (hZ hd)).2⟩

/-- **The paths in `Z`** are carried. -/
lemma path_image {Z : Finset g.Idx} (hZ : Z ⊆ X) {c d : g.Idx}
    (hp : Relation.ReflTransGen (fun u v => (wallGraph (ZMod g.n)).Adj u v ∧ u ∈ Z ∧ v ∈ Z) c d) :
    Relation.ReflTransGen (fun u v => (wallGraph (ZMod g'.n)).Adj u v ∧ u ∈ Z.image φ ∧ v ∈ Z.image φ) (φ c) (φ d) :=
  hp.lift φ fun _ _ ⟨ha, hu, hv⟩ =>
    ⟨h.adj (hZ hu) (hZ hv) ha, Finset.mem_image_of_mem φ hu, Finset.mem_image_of_mem φ hv⟩

/-- **`𝖤(X)`** (`eq:polymer-logarithm`) is formed from the polymers in `X`, their cubes, their walls, and the activities:
it is the same for corresponding activities. -/
theorem EX_image {W : Finset g.Idx} (hW : W ⊆ X) {H : Finset g.Idx → ℂ} {H' : Finset g'.Idx → ℂ}
    (hH : ∀ Z, g.Conn Z → Z ⊆ W → H' (Z.image φ) = H Z) :
    TreeGraph.EX (incP (Finset.univ.filter fun Z' => g'.Conn Z' ∧ Z' ⊆ W.image φ)) Subtype.val (fun Z => H' Z.1) (W.image φ) =
      TreeGraph.EX (incP (Finset.univ.filter fun Z => g.Conn Z ∧ Z ⊆ W)) Subtype.val (fun Z => H Z.1) W := by
  have hsub : ∀ Z : {Z // Z ∈ Finset.univ.filter fun Z => g.Conn Z ∧ Z ⊆ W}, Z.1 ⊆ X := fun Z =>
    (Finset.mem_filter.1 Z.2).2.2.trans hW
  have hsub' : ∀ Z : {Z // Z ∈ Finset.univ.filter fun Z' => g'.Conn Z' ∧ Z' ⊆ W.image φ}, Z.1 ⊆ X' := fun Z =>
    (Finset.mem_filter.1 Z.2).2.2.trans (h.image_sub hW)
  let e : {Z // Z ∈ Finset.univ.filter fun Z => g.Conn Z ∧ Z ⊆ W} ≃
      {Z // Z ∈ Finset.univ.filter fun Z' => g'.Conn Z' ∧ Z' ⊆ W.image φ} :=
    { toFun := fun Z => ⟨Z.1.image φ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        h.conn_image (hsub Z) (Finset.mem_filter.1 Z.2).2.1, Finset.image_subset_image (Finset.mem_filter.1 Z.2).2.2⟩⟩
      invFun := fun Z => ⟨Z.1.image ψ, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        h.symm.conn_image (hsub' Z) (Finset.mem_filter.1 Z.2).2.1, by
          have := Finset.image_subset_image (f := ψ) (Finset.mem_filter.1 Z.2).2.2
          rwa [h.image_image hW] at this⟩⟩
      left_inv := fun Z => Subtype.ext (h.image_image (hsub Z))
      right_inv := fun Z => Subtype.ext (h.symm.image_image (hsub' Z)) }
  unfold TreeGraph.EX
  refine tsum_congr fun k => ?_
  unfold TreeGraph.unionTerm
  refine congrArg _ ((((Equiv.refl (Fin (k + 1))).arrowCongr e).sum_comp _).symm.trans (Finset.sum_congr rfl fun Z _ => ?_))
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = ((Equiv.refl (Fin (k + 1))).arrowCongr e) Z := ⟨_, rfl⟩
  have hi : ∀ i, (Z' i).1 = (Z i).1.image φ := fun i => by rw [hZ']; rfl
  rw [← hZ']
  have h1 : TreeGraph.unionOf Subtype.val Z' = (TreeGraph.unionOf Subtype.val Z).image φ := by
    unfold TreeGraph.unionOf
    ext c
    simp only [Finset.mem_sup, Finset.mem_image, hi, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, d, hd, e⟩ => ⟨d, ⟨i, hd⟩, e⟩, fun ⟨d, ⟨i, hd⟩, e⟩ => ⟨i, d, hd, e⟩⟩
  have h2 : TreeGraph.unionOf Subtype.val Z ⊆ X := Finset.sup_le fun i _ => hsub (Z i)
  have h3 : TreeGraph.unionOf Subtype.val Z' = W.image φ ↔ TreeGraph.unionOf Subtype.val Z = W := by
    rw [h1]
    exact ⟨fun hh => by rw [← h.image_image h2, hh, h.image_image hW], fun hh => by rw [hh]⟩
  have h4 : ∀ i, H' (Z' i).1 = H (Z i).1 := fun i => by
    rw [hi]; exact hH _ (Finset.mem_filter.1 (Z i).2).2.1 (Finset.mem_filter.1 (Z i).2).2.2
  have h5 : ∀ i j, incP _ (Z' i) (Z' j) ↔ incP _ (Z i) (Z j) := fun i j => by
    show NotSim (Z' i).1 (Z' j).1 ↔ NotSim (Z i).1 (Z j).1
    rw [hi, hi]; exact h.notSim_image (hsub (Z i)) (hsub (Z j))
  have h6 : TreeGraph.ursS (incP _) Z' = TreeGraph.ursS (incP _) Z := by
    have h7 : ∀ e, TreeGraph.fp (incP _) Z' e = TreeGraph.fp (incP _) Z e := fun e => by
      have h8 := exists_congr fun i => exists_congr fun j => and_congr_right fun _ : e = s(i, j) => h5 i j
      unfold TreeGraph.fp
      split_ifs with a b b
      · rfl
      · exact absurd (h8.1 a) b
      · exact absurd (h8.2 b) a
      · rfl
    unfold TreeGraph.ursS
    exact Finset.sum_congr rfl fun g _ => Finset.prod_congr rfl fun e _ => h7 e
  simp only [h3, h4, h6]

end IdxIso

end Grid
end Contracted
end CoreLean
