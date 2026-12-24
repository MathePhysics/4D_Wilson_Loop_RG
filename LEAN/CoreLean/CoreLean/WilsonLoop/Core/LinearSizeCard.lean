module

public import CoreLean.WilsonLoop.Core.LinearSizeBounds

@[expose] public section

/-!
# The linear size of a union of `k` cubes is at most `k` minus its number of components

The Core's `def:localisation`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) measures a
connected union `X` of cubes of side `s` by `d(X) = s⁻¹ inf |G|`, the infimum over the connected
finite unions `G ⊆ X` of segments which meet every cube of `X`.  The first step of the proof of
`lem:pair-terms` bounds it by the number of the cubes: "for a connected union `X` of cubes of a
grid of side `s` we have `d(X) ≤ #(X) - 1`: a spanning tree of the graph whose vertices are the
cubes of `X` and whose edges join the cubes which share a wall has `#(X) - 1` edges, and the union
of the segments of the length `s` which join the centres of the cubes of its edges through a common
wall lies in `X`, meets every cube, and is connected".

## Main statements

* `CoreLean.Contracted.Grid.exists_seg_centre_wallNbr`: the centres of two cubes which share a
  wall are joined by a segment of the length `s` in their union.
* `CoreLean.Contracted.Grid.join_pieces_of_seg`: connected pieces covering a connected union of
  cubes are joined by `#pieces - 1` segments, when pieces of equal or adjacent cubes are joined by
  segments of a length of at most `ℓ`.  Upstream's `CoreLean.Contracted.Grid.join_pieces` is the
  case `ℓ = 3s`.
* `CoreLean.Contracted.Grid.d_empty_le_card_sub_one`: `d(X) ≤ #(X) - 1` for a connected `X`.
* `CoreLean.WilsonLoop.CubeGrid.linSize_le_card_sub_card_components`,
  `CoreLean.WilsonLoop.CubeGrid.linSize_le_card_sub_one`: `d(X) ≤ #(X) - n` for a union with `n`
  components, and `d(X) ≤ #(X) - 1` for a connected union (the first step of the proof of
  `lem:pair-terms`).

## Implementation notes

* The spanning tree of the Core is replaced by the induction of upstream's `join_pieces`, which
  adds one cube at a time, joined to a cube already reached through a common wall; the segments
  added are those of a spanning tree.  `join_pieces_of_seg` takes the segments joining two pieces
  as a hypothesis, so that it covers both the segments of length `3s` between arbitrary points of
  upstream's `join_pieces` and the segments of length `s` between centres used here.

## References

* Core, `def:localisation`(iii), `eq:contracted-size`, `lem:pair-terms` (the first step of its
  proof, "The sets `X_c`").
-/

open Set

noncomputable section

namespace CoreLean.Contracted.Grid

variable {g : Grid}

/-! ### The segment between the centres of two cubes which share a wall -/

/-- **The centres of two cubes which share a wall are joined by a segment of the length of the
side in their union** (Core, the first step of the proof of `lem:pair-terms`): the segment from
`a c` to `a c ± a e_μ`. -/
lemma exists_seg_centre_wallNbr (c : g.Idx) (p : Fin 4 × Bool) :
    ∃ σ : Seg, segSet g.s g.N σ ⊆ g.cube c ∪ g.cube (wallNbr (ZMod g.n) c p) ∧
      g.centre c ∈ segSet g.s g.N σ ∧ g.centre (wallNbr (ZMod g.n) c p) ∈ segSet g.s g.N σ ∧
      eu σ.2 = g.a := by
  have ha := g.ha
  set e : ℝ := if p.2 then 1 else -1 with he_def
  have he : |e| = 1 := by by_cases h : p.2 <;> simp [he_def, h]
  set v : Fin 4 → ℝ := fun ν ↦ g.a * (e * (Pi.single p.1 (1 : ℝ) : Fin 4 → ℝ) ν) with hv_def
  have hcw : g.centre (wallNbr (ZMod g.n) c p) = proj g.s g.N (g.lift c + v) := centre_wallNbr c p
  -- the coordinates of `θ v` are at most `|θ| a`
  have hv : ∀ (θ : ℝ) ν, |(θ • v) ν| ≤ |θ| * g.a := fun θ ν ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hv_def, abs_mul, he, abs_of_pos ha]
    by_cases h : ν = p.1
    · subst h; simp
    · simp only [Pi.single_apply, h, ↓reduceIte, mul_zero, abs_zero]
      positivity
  refine ⟨(g.lift c, v), ?_, ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [centre]⟩,
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hcw]⟩, ?_⟩
  · rintro _ ⟨θ, ⟨h0, h1⟩, rfl⟩
    rcases le_total θ (1 / 2) with hθ | hθ
    · refine Or.inl (proj_mem_cube (norm_le_of_coord (by linarith) fun ν ↦ ?_))
      rw [add_sub_cancel_left]
      exact (hv θ ν).trans (by rw [abs_of_nonneg h0]; nlinarith)
    · refine Or.inr ?_
      rw [cube, hcw]
      refine proj_mem_closedBall (norm_le_of_coord (by linarith) fun ν ↦ ?_)
      have e1 : g.lift c + θ • v - (g.lift c + v) = (θ - 1) • v := by
        rw [sub_smul, one_smul]; abel
      rw [e1]
      exact (hv (θ - 1) ν).trans (by rw [abs_of_nonpos (by linarith)]; nlinarith)
  · have hsum : ∑ ν, v ν ^ 2 = g.a ^ 2 := by
      have : ∀ ν, v ν ^ 2 = if ν = p.1 then g.a ^ 2 else 0 := fun ν ↦ by
        by_cases h : ν = p.1
        · subst h
          have : e ^ 2 = 1 := by rw [← sq_abs, he, one_pow]
          simp only [hv_def, Pi.single_eq_same, mul_one]
          simp [mul_pow, this]
        · simp [hv_def, Pi.single_apply, h]
      simp [this]
    simp only [eu, hsum, Real.sqrt_sq ha.le]

/-! ### Joining pieces -/

/-- **Joining pieces** (generalising upstream's `CoreLean.Contracted.Grid.join_pieces`, which is
the case `ℓ = 3a` by `exists_seg_adj`): preconnected pieces `A p`, `p ∈ P`, whose cube sets `C p`
cover a connected union `Z`, are joined by segments in `Z` of a total length of at most
`ℓ (#P - 1)`, provided that for two pieces `p`, `q` with cubes `c ∈ C p`, `c' ∈ C q` which are
equal or share a wall there is a segment in `c' ∪ c` of a length of at most `ℓ` which meets both
`A q` and `A p`. -/
theorem join_pieces_of_seg {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    (A : ι → Set g.T) (C : ι → Finset g.Idx) {Z : Finset g.Idx}
    (hZ : ((wallGraph (ZMod g.n)).induce (Z : Set g.Idx)).Connected)
    (hA : ∀ p ∈ P, IsPreconnected (A p)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hseg : ∀ p ∈ P, ∀ q ∈ P, ∀ c ∈ C p, ∀ c' ∈ C q, c' = c ∨ (wallGraph (ZMod g.n)).Adj c' c →
      ∃ σ : Seg, segSet g.s g.N σ ⊆ g.cube c' ∪ g.cube c ∧ (segSet g.s g.N σ ∩ A q).Nonempty ∧
        (segSet g.s g.N σ ∩ A p).Nonempty ∧ eu σ.2 ≤ ℓ)
    (hCZ : ∀ p ∈ P, C p ⊆ Z) (hcov : ∀ c ∈ Z, ∃ p ∈ P, c ∈ C p)
    (hCne : ∀ p ∈ P, (C p).Nonempty) :
    ∃ J : Finset Seg, (∀ σ ∈ J, segSet g.s g.N σ ⊆ g.cubes Z) ∧
      ∑ σ ∈ J, eu σ.2 ≤ ℓ * ((P.card : ℝ) - 1) ∧
      IsPreconnected ((⋃ p ∈ P, A p) ∪ ⋃ σ ∈ J, segSet g.s g.N σ) := by
  classical
  -- the pieces of `B ⊆ P`, joined, are joined to the others one at a time
  have key : ∀ k : ℕ, ∀ B ⊆ P, B.Nonempty → (P \ B).card = k →
      (∃ J : Finset Seg, (∀ σ ∈ J, segSet g.s g.N σ ⊆ g.cubes Z) ∧
        ∑ σ ∈ J, eu σ.2 ≤ ℓ * ((B.card : ℝ) - 1) ∧
        IsPreconnected ((⋃ p ∈ B, A p) ∪ ⋃ σ ∈ J, segSet g.s g.N σ)) →
      ∃ J : Finset Seg, (∀ σ ∈ J, segSet g.s g.N σ ⊆ g.cubes Z) ∧
        ∑ σ ∈ J, eu σ.2 ≤ ℓ * ((P.card : ℝ) - 1) ∧
        IsPreconnected ((⋃ p ∈ P, A p) ∪ ⋃ σ ∈ J, segSet g.s g.N σ) := by
    intro k
    induction k with
    | zero =>
      intro B hBP _ hk hJ
      obtain rfl : B = P := Finset.Subset.antisymm hBP (Finset.sdiff_eq_empty_iff_subset.1
        (Finset.card_eq_zero.1 hk))
      exact hJ
    | succ k ih =>
      intro B hBP hB hk ⟨J, hJZ, hJl, hJc⟩
      have hPB : (P \ B).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨p, hp, q, hq, c, hc, c', hc', hadj⟩ :=
        exists_adjacent_piece C hZ hBP hB hPB hCZ hcov hCne
      have hpP := (Finset.mem_sdiff.1 hp).1
      have hpB := (Finset.mem_sdiff.1 hp).2
      obtain ⟨σ, hσ, ⟨y, hyσ, hyA⟩, ⟨x, hxσ, hxA⟩, hσl⟩ :=
        hseg p hpP q (hBP hq) c hc c' hc' hadj
      refine ih (insert p B) (Finset.insert_subset hpP hBP) (Finset.insert_nonempty _ _) ?_
        ⟨insert σ J, ?_, ?_, ?_⟩
      · rw [Finset.sdiff_insert, Finset.card_erase_of_mem hp]; omega
      · intro τ hτ
        rcases Finset.mem_insert.1 hτ with rfl | hτ
        · exact hσ.trans (union_subset (cube_subset_cubes (hCZ q (hBP hq) hc'))
            (cube_subset_cubes (hCZ p hpP hc)))
        · exact hJZ τ hτ
      · by_cases hσJ : σ ∈ J
        · rw [Finset.insert_eq_of_mem hσJ, Finset.card_insert_of_notMem hpB]
          push_cast; nlinarith
        · rw [Finset.sum_insert hσJ, Finset.card_insert_of_notMem hpB]
          push_cast; linarith
      · have e : (⋃ r ∈ insert p B, A r) ∪ ⋃ τ ∈ insert σ J, segSet g.s g.N τ =
            (((⋃ r ∈ B, A r) ∪ ⋃ τ ∈ J, segSet g.s g.N τ) ∪ segSet g.s g.N σ) ∪ A p := by
          rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
          ext; simp only [mem_union]; tauto
        rw [e]
        refine IsPreconnected.union x (Or.inr hxσ) hxA ?_ (hA p hpP)
        refine IsPreconnected.union y (Or.inl (mem_iUnion₂.2 ⟨q, hq, hyA⟩)) hyσ hJc ?_
        exact isPreconnected_segSet' σ
  obtain ⟨p0, hp0⟩ := hP
  refine key _ {p0} (Finset.singleton_subset_iff.2 hp0) (Finset.singleton_nonempty _) rfl
    ⟨∅, by simp, by simp, ?_⟩
  simpa using hA p0 hp0

/-! ### `d(X) ≤ #(X) - 1` -/

/-- **The centres of the cubes of a connected union are joined by `#(X) - 1` segments of the length
of the side** (Core, the first step of the proof of `lem:pair-terms`), in the union. -/
theorem exists_centre_segs {X : Finset g.Idx}
    (hX : ((wallGraph (ZMod g.n)).induce (X : Set g.Idx)).Connected) :
    ∃ J : Finset Seg, (∀ σ ∈ J, segSet g.s g.N σ ⊆ g.cubes X) ∧
      ∑ σ ∈ J, eu σ.2 ≤ g.a * ((X.card : ℝ) - 1) ∧
      IsPreconnected ((⋃ c ∈ X, ({g.centre c} : Set g.T)) ∪ ⋃ σ ∈ J, segSet g.s g.N σ) := by
  classical
  obtain ⟨⟨c, hc⟩⟩ := hX.nonempty
  refine join_pieces_of_seg (g := g) X ⟨c, hc⟩ (fun c ↦ {g.centre c}) (fun c ↦ {c}) hX
    (fun _ _ ↦ isPreconnected_singleton) g.ha.le (fun p _ q _ d hd d' hd' hadj ↦ ?_)
    (fun c hc ↦ Finset.singleton_subset_iff.2 hc) (fun c hc ↦ ⟨c, hc, Finset.mem_singleton_self c⟩)
    (fun c _ ↦ Finset.singleton_nonempty c)
  obtain rfl := Finset.mem_singleton.1 hd
  obtain rfl := Finset.mem_singleton.1 hd'
  rcases hadj with rfl | ⟨-, r, rfl⟩
  · refine ⟨pt (g.lift d'), ?_, ?_, ?_, by simpa [pt, eu_zero] using g.ha.le⟩
    · rw [segSet_pt, singleton_subset_iff]
      exact Or.inl (centre_mem_cube d')
    · exact ⟨g.centre d', by rw [segSet_pt]; rfl, rfl⟩
    · exact ⟨g.centre d', by rw [segSet_pt]; rfl, rfl⟩
  · obtain ⟨σ, hσ, h0, h1, hl⟩ := exists_seg_centre_wallNbr (g := g) d' r
    exact ⟨σ, hσ, ⟨_, h0, rfl⟩, ⟨_, h1, rfl⟩, hl.le⟩

/-- **`d(X) ≤ #(X) - 1` for a connected union `X` of cubes** (Core, the first step of the proof of
`lem:pair-terms`): the centres of its cubes and the segments of `exists_centre_segs` form an
admissible family of `eq:contracted-size`, of a length of at most `a (#(X) - 1)`. -/
theorem d_empty_le_card_sub_one {X : Finset g.Idx}
    (hX : ((wallGraph (ZMod g.n)).induce (X : Set g.Idx)).Connected) :
    g.d X ∅ ≤ (X.card : ℝ) - 1 := by
  classical
  obtain ⟨J, hJX, hJl, hJc⟩ := exists_centre_segs hX
  set S := J ∪ X.image fun c ↦ pt (g.lift c)
  have hU : (⋃ σ ∈ S, segSet g.s g.N σ) =
      (⋃ c ∈ X, ({g.centre c} : Set g.T)) ∪ ⋃ σ ∈ J, segSet g.s g.N σ := by
    simp only [S, Finset.set_biUnion_union, Finset.set_biUnion_finset_image, segSet_pt]
    rw [union_comm]
    rfl
  have hS : g.Adm X ∅ S := by
    refine ⟨fun σ hσ ↦ ?_, fun c hc ↦ ⟨pt (g.lift c), Finset.mem_union_right _
      (Finset.mem_image_of_mem _ hc), g.centre c, by rw [segSet_pt]; rfl, centre_mem_cube c⟩, ?_⟩
    · rcases Finset.mem_union.1 hσ with h | h
      · exact hJX σ h
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 h
        rw [segSet_pt, singleton_subset_iff]
        exact cube_subset_cubes hc (centre_mem_cube c)
    · rwa [cubes_empty, union_empty, hU]
  -- the cost: the points cost nothing, and a segment at most its length
  have hcost : g.cost ∅ S ≤ g.a * ((X.card : ℝ) - 1) := by
    refine (sum_union_le' _ _ fun σ ↦ lenOut_nonneg _ σ).trans ?_
    rw [Finset.sum_eq_zero (s := X.image _) fun σ hσ ↦ by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hσ
      exact lenOut_pt _ _, add_zero]
    exact (Finset.sum_le_sum fun σ _ ↦ lenOut_le_eu _ σ).trans hJl
  exact le_of_mul_le_mul_left ((a_mul_d_le hS).trans hcost) g.ha

end CoreLean.Contracted.Grid

namespace CoreLean.WilsonLoop.CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g : CubeGrid n}

/-- **`d(X) ≤ #(X) - n` for a union `X` of cubes with `n` components** (Core,
`def:localisation`(iii), and the first step of the proof of `lem:pair-terms` on each component):
`d(X)` is the sum of `d(C) ≤ #(C) - 1` over the components `C`. -/
theorem linSize_le_card_sub_card_components (X : Finset g.Idx) :
    g.linSize X ≤ (X.card : ℝ) - (components X).card := by
  calc g.linSize X = ∑ C ∈ components X, g.toContracted.d C ∅ := by
        simp only [linSize, linSizeRel, Finset.empty_inter]
    _ ≤ ∑ C ∈ components X, ((C.card : ℝ) - 1) := Finset.sum_le_sum fun C hC ↦
        Contracted.Grid.d_empty_le_card_sub_one (isConn_of_mem_components hC)
    _ = (X.card : ℝ) - (components X).card := by
        rw [Finset.sum_sub_distrib, ← Nat.cast_sum, sum_card_components]
        simp

/-- **`d(X) ≤ #(X) - 1` for a connected union `X` of cubes** (Core, the first step of the proof
of `lem:pair-terms`). -/
theorem linSize_le_card_sub_one {X : Finset g.Idx} (hX : IsConn X) :
    g.linSize X ≤ (X.card : ℝ) - 1 := by
  simpa [card_components_of_isConn hX] using linSize_le_card_sub_card_components (g := g) X

end CoreLean.WilsonLoop.CubeGrid
