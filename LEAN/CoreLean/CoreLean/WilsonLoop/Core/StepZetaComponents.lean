module

public import CoreLean.WilsonLoop.Core.StepGrouping
public import CoreLean.WilsonLoop.Core.StepGroupingFactors
public import CoreLean.WilsonLoop.Core.TouchComponents
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetBiUnion

/-!
# The weight of the failed tests of a step, component by component — `lem:step-weight-components`

The weight `ζ(Ω^c_{n+1})` of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-weights`(i); `HistoryTests.stepZeta`) is the sum over the pairs `(𝖯, 𝖰)` of unions of
cubes of `𝗌_{n+1}` whose region `eq:new-omega` is `Ω_{n+1}`.  The complement of the region is
`𝖰'^{∼2} ∪ 𝖯'^{∼4} ∪ Z'^{∼8}_n`, and each of the enlargements lies in the components of the
complement which contain the enlarged cubes.  So the pairs correspond to the families of pairs
`(𝖯 ∩ 𝒞, 𝖰 ∩ 𝒞)` for the components `𝒞` of the complement, joined by chains of touching cubes
(`Cubes.touchComponents`), and `ζ(Ω^c_{n+1})` is the product over the components of the sums of the
products of the factors which belong to the cubes and the points in `𝒞`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsPiecePair`: the conditions on the pair `(𝖯_k, 𝖰_k)` of a component.
* `CoreLean.WilsonLoop.Label.piecePairs`: the pairs of a component.
* `CoreLean.WilsonLoop.HistoryTests.zetaPiece`: the factors of the term of a pair in `ζ(Ω^c_{n+1})`
  which belong to the cubes and the points in a union `𝒞` of cubes of `𝗋_{n+1}`.

## Main statements

* `Label.newΩ_eq_iff_isPiecePair`: the correspondence, for a region `Ω_{n+1}` of a step: `(𝖯, 𝖰)`
  is a pair with this region iff its cubes lie in the complement and, for every component `𝒞`,
  `(𝖯 ∩ 𝒞, 𝖰 ∩ 𝒞)` is a pair of the component.
* `HistoryTests.stepZeta_eq_prod_touchComponents`: `lem:step-weight-components`.

## References

* Core, `lem:step-weight-components`, `def:step-regions`(i)–(iv), `eq:new-omega`,
  `def:step-weights`(i).
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

namespace Label

variable {C : CubeSystem} {ord : ℕ} (ℓ : Label C ord) (hk : ord < C.k)

/-- `X'`, for a union `X` of cubes of `𝗌_{n+1}` (Core, `def:step-regions`). -/
local notation "pr" => meet (C.s (ord + 1) hk) (C.r (ord + 1) hk)

/-- The cubes of `𝗌_{n+1}` in a union of cubes of `𝗋_{n+1}`. -/
local notation "rf" => refine (C.s (ord + 1) hk) (C.r (ord + 1) hk)

variable {P Q : Finset (C.s (ord + 1) hk).Idx} {Ω X : Finset (C.r (ord + 1) hk).Idx}

/-- The complement of `D₂` is `𝖯'^∼ ∪ Z'^{∼5}_n`. -/
theorem compl_D₂ : (ℓ.D₂ hk P)ᶜ = enlarge (pr P) ∪ enlargeIter 5 (ℓ.Zp hk) :=
  compl_compl _

/-- The complement of `D₃` is `𝖯'^{∼2} ∪ Z'^{∼6}_n` (Core, `lem:step-weight-components`). -/
theorem compl_D₃ : (ℓ.D₃ hk P)ᶜ = enlargeIter 2 (pr P) ∪ enlargeIter 6 (ℓ.Zp hk) := by
  rw [D₃, compl_shrink, compl_D₂, enlargeIter_union, ← enlargeIter_one (pr P),
    enlargeIter_enlargeIter, enlargeIter_enlargeIter]

/-- **The complement of the region `Ω_{n+1}`** (Core, `eq:new-omega`): it is
`𝖰'^{∼2} ∪ 𝖯'^{∼4} ∪ Z'^{∼8}_n`. -/
theorem compl_newΩ : (ℓ.newΩ hk P Q)ᶜ =
    enlargeIter 2 (pr Q) ∪ (enlargeIter 4 (pr P) ∪ enlargeIter 8 (ℓ.Zp hk)) := by
  rw [newΩ, compl_compl, compl_D₂, enlargeIter_union, ← enlargeIter_one (pr P),
    enlargeIter_enlargeIter, enlargeIter_enlargeIter]

/-- **The pairs of a component** (Core, `lem:step-weight-components`): `𝖯_k` and `𝖰_k` are unions of
cubes of `𝗌_{n+1}` in `𝒞_k` with `𝖯_k ⊆ D₁`, no cube of `𝖰_k` lies in `𝖯_k'^{∼2} ∪ Z'^{∼6}_n`, that
is `𝖰_k ⊆ D₃(𝖯_k)` (`compl_D₃`), and `𝖰_k'^{∼2} ∪ 𝖯_k'^{∼4} ∪ (Z'^{∼8}_n ∩ 𝒞_k) = 𝒞_k`. -/
structure IsPiecePair (X : Finset (C.r (ord + 1) hk).Idx) (P Q : Finset (C.s (ord + 1) hk).Idx) :
    Prop where
  subset_left : P ⊆ rf (ℓ.D₁ hk ∩ X)
  subset_right : Q ⊆ rf (ℓ.D₃ hk P ∩ X)
  eq : enlargeIter 2 (pr Q) ∪ (enlargeIter 4 (pr P) ∪ enlargeIter 8 (ℓ.Zp hk) ∩ X) = X

variable {ℓ hk}

/-- The enlargement of the part of `X'` in a touch-closed part `𝒞` of a union which contains it. -/
private theorem enlargeIter_meet_inter (hX : IsTouchClosed X Ωᶜ)
    {Y : Finset (C.s (ord + 1) hk).Idx} {k : ℕ} (hY : enlargeIter k (pr Y) ⊆ Ωᶜ) :
    enlargeIter k (pr (Y ∩ rf X)) = enlargeIter k (pr Y) ∩ X := by
  rw [hX.meet_inter (C.s_side_dvd_r hk) ((subset_enlargeIter k _).trans hY),
    hX.enlargeIter_inter hY]

/-- `D₂` in a component of the complement of the region reads the part of `𝖯` in it only. -/
theorem D₂_inter_eq (hX : IsTouchClosed X Ωᶜ) (hP : enlargeIter 4 (pr P) ⊆ Ωᶜ) :
    ℓ.D₂ hk (P ∩ rf X) ∩ X = ℓ.D₂ hk P ∩ X := by
  have h := enlargeIter_meet_inter (k := 1) hX
    ((enlargeIter_mono_left (by omega : 1 ≤ 4) _).trans hP)
  rw [enlargeIter_one, enlargeIter_one] at h
  ext c
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hc ↦ ?_
  simp only [D₂, h, mem_inter, mem_compl, mem_union, hc, and_true]

/-- `D₃` in a component of the complement of the region reads the part of `𝖯` in it only. -/
theorem D₃_inter_eq (hX : IsTouchClosed X Ωᶜ) (hP : enlargeIter 4 (pr P) ⊆ Ωᶜ) :
    ℓ.D₃ hk (P ∩ rf X) ∩ X = ℓ.D₃ hk P ∩ X := by
  have h := enlargeIter_meet_inter (k := 2) hX
    ((enlargeIter_mono_left (by omega : 2 ≤ 4) _).trans hP)
  have hc : ∀ P c, c ∈ ℓ.D₃ hk P ↔ c ∉ enlargeIter 2 (pr P) ∪ enlargeIter 6 (ℓ.Zp hk) :=
    fun P c ↦ by rw [← compl_D₃, mem_compl, not_not]
  ext c
  rw [mem_inter, mem_inter]
  refine and_congr_left fun hcX ↦ ?_
  simp only [hc, h, mem_inter, mem_union, hcX, and_true]

/-- `Z'^{∼8}_n` lies in the complement of every region of a step. -/
theorem enlargeIter_eight_Zp_subset_compl (hΩ : Ω ∈ ℓ.newRegions hk) :
    enlargeIter 8 (ℓ.Zp hk) ⊆ Ωᶜ := by
  obtain ⟨P, -, Q, -, rfl⟩ := mem_newRegions.1 hΩ
  rw [compl_newΩ]
  exact subset_union_right.trans subset_union_right

/-- **The pairs with a region are the families of pairs of its components** (Core,
`lem:step-weight-components`, the first statement): for a region `Ω_{n+1}` of a step, `(𝖯, 𝖰)` is a
pair of `def:step-regions` with this region if and only if the cubes of `𝖯` and `𝖰` lie in the
complement of `Ω_{n+1}` and `(𝖯 ∩ 𝒞, 𝖰 ∩ 𝒞)` is a pair of `𝒞` for every component `𝒞` of the
complement. -/
theorem newΩ_eq_iff_isPiecePair (hΩ : Ω ∈ ℓ.newRegions hk) :
    (P ⊆ rf (ℓ.D₁ hk) ∧ Q ⊆ rf (ℓ.D₃ hk P) ∧ ℓ.newΩ hk P Q = Ω) ↔
      P ⊆ rf Ωᶜ ∧ Q ⊆ rf Ωᶜ ∧
        ∀ X ∈ touchComponents Ωᶜ, ℓ.IsPiecePair hk X (P ∩ rf X) (Q ∩ rf X) := by
  have hself : ∀ Y : Finset (C.s (ord + 1) hk).Idx, Y ⊆ rf (pr Y) := fun Y ↦ subset_refine_meet Y
  constructor
  · rintro ⟨hP, hQ, h⟩
    rw [← compl_inj_iff, compl_newΩ] at h
    have hP4 : enlargeIter 4 (pr P) ⊆ Ωᶜ := h ▸ subset_union_left.trans subset_union_right
    have hQ2 : enlargeIter 2 (pr Q) ⊆ Ωᶜ := h ▸ subset_union_left
    refine ⟨(hself P).trans (refine_mono ((subset_enlargeIter 4 _).trans hP4)),
      (hself Q).trans (refine_mono ((subset_enlargeIter 2 _).trans hQ2)), fun X hX ↦ ?_⟩
    have hX := isTouchClosed_of_mem_touchComponents hX
    refine ⟨?_, ?_, ?_⟩
    · rw [refine_inter]
      exact inter_subset_inter hP Subset.rfl
    · rw [D₃_inter_eq hX hP4, refine_inter]
      exact inter_subset_inter hQ Subset.rfl
    · rw [enlargeIter_meet_inter hX hQ2, enlargeIter_meet_inter hX hP4, ← union_inter_distrib_right,
        ← union_inter_distrib_right, h]
      exact inter_eq_right.2 hX.subset
  · rintro ⟨hP, hQ, h⟩
    -- the enlargements lie in the complement, component by component
    have hsub : ∀ (k : ℕ) (Y : Finset (C.s (ord + 1) hk).Idx), Y ⊆ rf Ωᶜ →
        (∀ X ∈ touchComponents Ωᶜ, enlargeIter k (pr (Y ∩ rf X)) ⊆ X) →
          enlargeIter k (pr Y) ⊆ Ωᶜ := by
      intro k Y hY hk' c hc
      obtain ⟨d, hd, hdc⟩ := mem_enlargeIter.1 hc
      obtain ⟨q, hqd, y, hy, hyq⟩ := mem_meet.1 hd
      obtain ⟨X, hX, hyX⟩ := exists_mem_touchComponents (mem_refine.1 (hY hy))
      refine (isTouchClosed_of_mem_touchComponents hX).subset (hk' X hX (mem_enlargeIter.2
        ⟨d, mem_meet.2 ⟨q, hqd, y, mem_inter.2 ⟨hy, mem_refine.2 hyX⟩, hyq⟩, hdc⟩))
    have hP4 : enlargeIter 4 (pr P) ⊆ Ωᶜ := hsub 4 P hP fun X hX ↦ by
      conv_rhs => rw [← (h X hX).eq]
      exact subset_union_left.trans subset_union_right
    have hQ2 : enlargeIter 2 (pr Q) ⊆ Ωᶜ := hsub 2 Q hQ fun X hX ↦ by
      conv_rhs => rw [← (h X hX).eq]
      exact subset_union_left
    refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_, compl_injective ?_⟩
    · obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents (mem_refine.1 (hP hc))
      have := (h X hX).subset_left (mem_inter.2 ⟨hc, mem_refine.2 hcX⟩)
      exact mem_refine.2 (mem_inter.1 (mem_refine.1 this)).1
    · obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents (mem_refine.1 (hQ hc))
      have := (h X hX).subset_right (mem_inter.2 ⟨hc, mem_refine.2 hcX⟩)
      rw [D₃_inter_eq (isTouchClosed_of_mem_touchComponents hX) hP4] at this
      exact mem_refine.2 (mem_inter.1 (mem_refine.1 this)).1
    · rw [compl_newΩ]
      refine Subset.antisymm (union_subset hQ2 (union_subset hP4
        (enlargeIter_eight_Zp_subset_compl hΩ))) fun c hc ↦ ?_
      obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents hc
      have hX' := isTouchClosed_of_mem_touchComponents hX
      have h' := (h X hX).eq
      rw [enlargeIter_meet_inter hX' hQ2, enlargeIter_meet_inter hX' hP4,
        ← union_inter_distrib_right, ← union_inter_distrib_right] at h'
      exact (mem_inter.1 (h'.symm.subset hcX)).1

open Classical in
variable (ℓ hk) in
/-- The pairs `(𝖯_k, 𝖰_k)` of a component `𝒞` (`Label.IsPiecePair`). -/
def piecePairs (X : Finset (C.r (ord + 1) hk).Idx) :
    Finset (Finset (C.s (ord + 1) hk).Idx × Finset (C.s (ord + 1) hk).Idx) :=
  univ.filter fun p ↦ ℓ.IsPiecePair hk X p.1 p.2

@[simp]
theorem mem_piecePairs {p : Finset (C.s (ord + 1) hk).Idx × Finset (C.s (ord + 1) hk).Idx} :
    p ∈ ℓ.piecePairs hk X ↔ ℓ.IsPiecePair hk X p.1 p.2 := by
  simp [piecePairs]

/-- The points of `𝖯¹ \ Ω` in the cubes of a component of the complement of `Ω`. -/
theorem gaugePointsOff_eq_biUnion :
    ℓ.gaugePointsOff hk P Ω = (touchComponents Ωᶜ).biUnion fun X ↦
      (C.cells (ord + 1) hk).pointsIn ((C.r (ord + 1) hk).unionSites (ℓ.D₂ hk P ∩ X)) := by
  ext y
  simp only [mem_biUnion, gaugePointsOff, gaugePoints, mem_filter, mem_univ, true_and, mem_pointsIn,
    mem_unionSites, mem_inter]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨X, hX, hy⟩ := exists_mem_touchComponents (mem_compl.2 h')
    exact ⟨X, hX, h, hy⟩
  · rintro ⟨X, hX, h, hy⟩
    exact ⟨h, mem_compl.1 ((isTouchClosed_of_mem_touchComponents hX).subset hy)⟩

end Label

/-! ### `lem:step-weight-components` -/

namespace HistoryTests

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  (H : HistoryTests C G) (ℓ : Label C n) (hk : n < C.k) (g : ℝ)
  {Ω : Finset (C.r (n + 1) hk).Idx}

/-- **The factors of a pair which belong to a component** (Core, `lem:step-weight-components`): for
a union `𝒞` of cubes of `𝗋_{n+1}` and a pair `(𝖯_k, 𝖰_k)`, the product of the factors of
`χ(D₁ \ 𝖯) χ^c(𝖯)` and `χ(D₃ \ 𝖰) χ^c(𝖰)` (`def:step-weights`(i), `HistoryTests.zetaTerm`) which
belong to the cubes of `𝗌_{n+1}` in `𝒞`, and of the weight of the gauge fixing at the points of
`T^{(n+1)}` in `D₂ ∩ 𝒞`; `D₂` and `D₃` are read at `𝖯_k` (`Label.D₂_inter_eq`,
`Label.D₃_inter_eq`). -/
def zetaPiece (X : Finset (C.r (n + 1) hk).Idx) (P Q : Finset (C.s (n + 1) hk).Idx)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) : ℝ :=
  softTerm H.κs (H.ε (n + 1)) (fun c ↦ H.cubeTest.test (n + 1) hk c W)
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk ∩ X)) P *
    softTerm H.κs (2 * H.ϑ n) (fun c ↦ H.deviation n hk c V)
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P ∩ X)) Q *
    H.𝔱.gaugeFixingWeight n hk g (H.ε n).toReal
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites (ℓ.D₂ hk P ∩ X))) V

/-- The sites of disjoint unions of cubes have no common points. -/
private theorem disjoint_pointsIn {X X' : Finset (C.r (n + 1) hk).Idx} (h : Disjoint X X') :
    Disjoint ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites X))
      ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites X')) :=
  disjoint_left.2 fun _ hy hy' ↦
    disjoint_left.1 h (mem_unionSites.1 (mem_pointsIn.1 hy)) (mem_unionSites.1 (mem_pointsIn.1 hy'))

variable {ℓ hk}

/-- **The term of a pair is the product of the factors of its components** (Core, the proof of
`lem:step-weight-components`): every cube of `𝗌_{n+1}` not contained in `Ω_{n+1}` and every point of
`𝖯¹ \ Ω_{n+1}` lies in exactly one component. -/
theorem zetaTerm_eq_prod {P Q : Finset (C.s (n + 1) hk).Idx}
    (hP : P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk))
    (hQ : Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) (h : ℓ.newΩ hk P Q = Ω)
    (V : GField G (C.cellNum n)) (W : GField G (C.cellNum (n + 1))) :
    H.zetaTerm ℓ hk g Ω P Q V W = ∏ X ∈ touchComponents Ωᶜ, H.zetaPiece ℓ hk g X
      (P ∩ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X)
      (Q ∩ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X) V W := by
  have hΩ : Ω ∈ ℓ.newRegions hk := Label.mem_newRegions.2 ⟨P, hP, Q, hQ, h⟩
  obtain ⟨hPΩ, hQΩ, -⟩ := (Label.newΩ_eq_iff_isPiecePair hΩ).1 ⟨hP, hQ, h⟩
  have hP4 : enlargeIter 4 (meet (C.s (n + 1) hk) (C.r (n + 1) hk) P) ⊆ Ωᶜ := by
    rw [← h, Label.compl_newΩ]
    exact subset_union_left.trans subset_union_right
  have hdisj : ∀ D : Finset (C.r (n + 1) hk).Idx,
      (touchComponents Ωᶜ : Set (Finset (C.r (n + 1) hk).Idx)).PairwiseDisjoint fun X ↦
        refine (C.s (n + 1) hk) (C.r (n + 1) hk) (D ∩ X) := fun D ↦
    (pairwiseDisjoint_refine_touchComponents Ωᶜ).mono_on fun _ _ ↦
      refine_mono inter_subset_right
  have hoff : ∀ {Y D}, Y ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) D →
      Y ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ωᶜ →
        Y \ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω = Y ∧
          Y ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) D \
            refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω := fun hD hΩ' ↦ by
    have hd : ∀ c ∈ _, c ∉ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ω := fun c hc hcΩ ↦
      mem_compl.1 (mem_refine.1 (hΩ' hc)) (mem_refine.1 hcΩ)
    exact ⟨sdiff_eq_self_of_disjoint (disjoint_left.2 hd), fun c hc ↦ mem_sdiff.2 ⟨hD hc, hd c hc⟩⟩
  rw [zetaTerm_eq, (hoff hP hPΩ).1, (hoff hQ hQΩ).1, refine_sdiff_refine_eq_biUnion,
    refine_sdiff_refine_eq_biUnion, Label.gaugePointsOff_eq_biUnion,
    softTerm_biUnion _ _ _ (hdisj _)
      ((hoff hP hPΩ).2.trans (refine_sdiff_refine_eq_biUnion Ω _).subset),
    softTerm_biUnion _ _ _ (hdisj _)
      ((hoff hQ hQΩ).2.trans (refine_sdiff_refine_eq_biUnion Ω _).subset),
    TransportRule.gaugeFixingWeight_biUnion _ _ _ _ _ fun X hX X' hX' hne ↦
      disjoint_pointsIn hk ((disjoint_of_mem_touchComponents hX hX' hne).mono inter_subset_right
        inter_subset_right),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun X hX ↦ ?_
  have hX := isTouchClosed_of_mem_touchComponents hX
  rw [zetaPiece, Label.D₃_inter_eq hX hP4, Label.D₂_inter_eq hX hP4, refine_inter, refine_inter,
    ← inter_assoc, ← inter_assoc, inter_eq_left.2 hP, inter_eq_left.2 hQ]

/-- **`lem:step-weight-components`** (Core): for a region `Ω_{n+1}` of a step and the components
`𝒞_1, …, 𝒞_p` of its complement, joined by chains of touching cubes,
`ζ(Ω^c_{n+1}) = ∏_k ζ_{𝒞_k}`, where `ζ_{𝒞_k}` is the sum over the pairs `(𝖯_k, 𝖰_k)` of the
component of the products of the factors which belong to the cubes and the points in `𝒞_k`.  The
correspondence of the pairs is `Label.newΩ_eq_iff_isPiecePair`. -/
theorem stepZeta_eq_prod_touchComponents (hΩ : Ω ∈ ℓ.newRegions hk) (V : GField G (C.cellNum n))
    (W : GField G (C.cellNum (n + 1))) :
    H.stepZeta ℓ hk g Ω V W = ∏ X ∈ touchComponents Ωᶜ,
      ∑ p ∈ ℓ.piecePairs hk X, H.zetaPiece ℓ hk g X p.1 p.2 V W := by
  classical
  have hsub : ∀ X ∈ touchComponents Ωᶜ, ∀ p ∈ ℓ.piecePairs hk X,
      p.1 ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X ∧
        p.2 ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X := fun X _ p hp ↦
    have h := Label.mem_piecePairs.1 hp
    ⟨h.subset_left.trans (refine_mono inter_subset_right),
      h.subset_right.trans (refine_mono inter_subset_right)⟩
  have hd := pairwiseDisjoint_refine_touchComponents (g := C.s (n + 1) hk) Ωᶜ
  rw [prod_sum_eq_sum_powerset_biUnion hd hd hsub, stepZeta, biUnion_refine_touchComponents]
  -- the pairs with the region `Ω` are those whose parts are pairs of the components
  have hmem : ∀ P Q : Finset (C.s (n + 1) hk).Idx,
      ((P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ωᶜ ∧
          Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) Ωᶜ) ∧ ∀ X ∈ touchComponents Ωᶜ,
            (P ∩ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X,
              Q ∩ refine (C.s (n + 1) hk) (C.r (n + 1) hk) X) ∈ ℓ.piecePairs hk X) ↔
        P ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₁ hk) ∧
          Q ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P) ∧ ℓ.newΩ hk P Q = Ω :=
    fun P Q ↦ by
      rw [Label.newΩ_eq_iff_isPiecePair hΩ, and_assoc]
      simp only [Label.mem_piecePairs]
  refine .symm <| (sum_congr rfl fun p hp ↦ ?_).trans (sum_finset_product' _ _ _ fun p ↦ ?_)
  · simp only [mem_filter, mem_product, mem_powerset] at hp
    obtain ⟨hP, hQ, h⟩ := (hmem _ _).1 hp
    exact (H.zetaTerm_eq_prod g hP hQ h V W).symm
  · simp only [mem_filter, mem_product, mem_powerset]
    exact hmem _ _

end HistoryTests

end WilsonLoop

end CoreLean
