module

public import CoreLean.StepActLAGeo
public import CoreLean.GridDG3
public import CoreLean.ParamLocalisationB
public import CoreLean.WilsonLoop.Core.LocDomainGrid

/-!
# The cubes of `π_n` as a grid of cubes of the lattice

The potentials of a step are indexed by finite sets of indices of the cubes of `π_n` (`scaleGrid`), and
`lem:constituent-potentials`, `lem:ranged-constituents` (Core, `BALABAN_CORE.tex`) are proved for the grids `CubeGrid`
of the lattice. The indices of the two are the same.

* `stepGrid`: the grid `π_n` as a `CubeGrid`; `linSize_stepGrid`: the linear sizes agree on connected sets.
* `gcells`: the centres of the cubes of a finite set of indices; `gctr_injective`, `mem_gset`, `gset_eq_gcells`.
* `linked_of_mem_reachCells`: a cube joined to `R` inside `X` through the walls is linked to a cube of `R` in `X`.
-/

@[expose] public section

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open WalkFamilies Lattices SeqDom SequenceAverages RetainedSmallField MultiscaleAverages

/-! ### The centres of a grid -/

section Centres

variable {s : ℝ} {K : ℕ} [NeZero K] {p : ℝ}

/-- The centre of the cube of the index `k` on the torus of the period `p = sK`. -/
abbrev ctrP (s : ℝ) (K : ℕ) (p : ℝ) (k : Fin 4 → ZMod K) : Tor p :=
  fun ν ↦ ((s * ((k ν).val : ℝ) : ℝ) : AddCircle p)

theorem ctrP_injective (hs : 0 < s) (h : s * K = p) : Function.Injective (ctrP s K p) := by
  subst h
  exact fun _ _ hab ↦ DomainGrid.centre_injective hs hab

theorem ctrP_mem_lat (h : s * K = p) (k : Fin 4 → ZMod K) : ctrP s K p k ∈ Lat p s := by
  subst h
  exact DomainGrid.centre_mem_lat k

/-- Two cubes whose centres differ by a side in one direction are equal or share a wall. -/
theorem eq_or_adj_of_ctrP (hs : 0 < s) (h : s * K = p) {k k' : Fin 4 → ZMod K} {μ : Fin 4}
    (hk : ctrP s K p k' = ctrP s K p k + Pi.single μ ((s : ℝ) : AddCircle p)) :
    k = k' ∨ (wallGraph (ZMod K)).Adj k k' := by
  subst h
  have h1 : k' = wallNbr (ZMod K) k (μ, true) :=
    DomainGrid.centre_injective hs (hk.trans (DomainGrid.centre_wallNbr k μ).symm)
  by_cases hkk : k = k'
  · exact Or.inl hkk
  · exact Or.inr ⟨hkk, _, h1⟩

/-- A chain of steps through the walls of the cubes of `X` links their indices. -/
theorem linked_of_reflTransGen_stepIn (hs : 0 < s) (h : s * K = p) {X : Finset (Fin 4 → ZMod K)}
    {k : Fin 4 → ZMod K} {z : Tor p}
    (hz : Relation.ReflTransGen (StepIn p s (ctrP s K p '' (X : Set (Fin 4 → ZMod K)))) (ctrP s K p k) z) :
    ∃ k', ctrP s K p k' = z ∧ Cubes.Linked X k k' := by
  induction hz with
  | refl => exact ⟨k, rfl, Relation.ReflTransGen.refl⟩
  | @tail u w _ huw ih =>
    obtain ⟨a, rfl, ha⟩ := ih
    obtain ⟨⟨a', ha', haa⟩, ⟨b, hb, rfl⟩, μ, hμ⟩ := huw
    obtain rfl := ctrP_injective hs h haa
    refine ⟨b, rfl, ?_⟩
    have h1 : a' = b ∨ (wallGraph (ZMod K)).Adj a' b := by
      rcases hμ with hμ | hμ
      · exact eq_or_adj_of_ctrP hs h hμ
      · exact (eq_or_adj_of_ctrP hs h hμ).imp Eq.symm fun h ↦ h.symm
    rcases h1 with rfl | h1
    · exact ha
    · exact ha.tail ⟨h1, Finset.mem_coe.1 ha', Finset.mem_coe.1 hb⟩

end Centres

/-! ### The grid `π_n` -/

variable (S : SeqDom) {n : ℕ}

/-- **The grid `π_n` as a grid of cubes of the lattice**, of the side `M L^n` in units of the spacing. -/
def stepGrid (hn : n ≤ S.k) : CubeGrid (SequenceAverages.N0 S) where
  side := S.L ^ (S.mM + n)
  num := scaleCells S n
  odd_side := by
    have : Odd S.L := ⟨hS S, by rw [SequenceAverages.L_eq S]⟩
    exact this.pow
  side_mul_num := by
    have := S.mM_le
    simp only [scaleCells, SequenceAverages.N0, nn, Nat.sub_zero, ← SequenceAverages.L_eq]
    rw [mul_left_comm, ← pow_add]
    congr 2
    omega

variable {S}

/-- The centres of the cubes with the indices in `X`. -/
def gcells (S : SeqDom) (n : ℕ) (X : Finset (scaleGrid S n).Idx) : Finset (Tor (ellT S.L S.mT)) := X.image (gctr S n)

theorem gctr_injective (hn : n ≤ S.k) : Function.Injective (gctr S n) :=
  ctrP_injective (gridSide_pos S S.mM n) (scale_period S hn)

theorem gcells_subset_lat (hn : n ≤ S.k) (X : Finset (scaleGrid S n).Idx) :
    (gcells S n X : Set (Tor (ellT S.L S.mT))) ⊆ Lat (ellT S.L S.mT) (piSide (S := S) S.mM n) := fun c hc ↦ by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc)
  rw [← GridMaps.gridSide_eq_piSide]
  exact ctrP_mem_lat (scale_period S hn) k

theorem gctr_mem_gcells (hn : n ≤ S.k) {X : Finset (scaleGrid S n).Idx} {c : (scaleGrid S n).Idx} :
    gctr S n c ∈ gcells S n X ↔ c ∈ X :=
  ⟨fun h ↦ by
    obtain ⟨d, hd, hdc⟩ := Finset.mem_image.1 h
    exact gctr_injective hn hdc ▸ hd, fun h ↦ Finset.mem_image_of_mem _ h⟩

theorem gset_eq_gcells (X : Finset (scaleGrid S n).Idx) :
    gset S n X = ⋃ c ∈ gcells S n X, cell (piSide (S := S) S.mM n) c := by
  rw [← GridMaps.gridSide_eq_piSide]
  unfold gset gcells
  ext x
  simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and]

theorem gcells_union (X Y : Finset (scaleGrid S n).Idx) : gcells S n (X ∪ Y) = gcells S n X ∪ gcells S n Y :=
  Finset.image_union _ _

theorem gcells_mono {X Y : Finset (scaleGrid S n).Idx} (h : X ⊆ Y) : gcells S n X ⊆ gcells S n Y :=
  Finset.image_subset_image h

/-- **A cube joined to `R` inside `X` is linked to a cube of `R` in `X`.** -/
theorem linked_of_mem_reachCells (hn : n ≤ S.k) {X R : Finset (scaleGrid S n).Idx} {c : (scaleGrid S n).Idx}
    {A B : Set (Tor (ellT S.L S.mT))} (hA : A = gcells S n R) (hB : A ∪ B = gcells S n X)
    (hc : gctr S n c ∈ reachCells (S := S) S.mM n A B) : ∃ r ∈ R, Cubes.Linked X r c := by
  obtain ⟨c₀, hc₀, hpath⟩ := hc
  rw [hA] at hc₀
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc₀)
  rw [hB, gcells, Finset.coe_image, ← GridMaps.gridSide_eq_piSide] at hpath
  obtain ⟨c', hc', hl⟩ := linked_of_reflTransGen_stepIn (gridSide_pos S S.mM n) (scale_period S hn) hpath
  exact ⟨r, hr, gctr_injective hn hc' ▸ hl⟩

/-- **The linear size `d_n`** of a connected set of cubes is that of the grid of the lattice. -/
theorem linSize_stepGrid (hn : n ≤ S.k) {X : Finset (scaleGrid S n).Idx} (hX : Cubes.IsConn X) :
    (stepGrid S hn).linSize X = linearSize S n (gset S n X) := by
  rw [linearSize_eq_size S hn, ← scaleCubesIn_eq S hn, cubesIn_gset hn]
  exact ((stepGrid S hn).linSize_eq_size_of_eq_empty_or_isConn (Or.inr hX)).trans
    (size_indep_side (by exact_mod_cast CubeGrid.side_pos _) (gridSide_pos S S.mM n) X)

end CoreLean.WilsonLoop

end
