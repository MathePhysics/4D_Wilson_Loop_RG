module

public import CoreLean.WilsonLoop.Core.CascadeComponents

@[expose] public section

/-!
# The weight of the failed tests component by component

The weight `ζ(Ω^c_{n+1})` of a step is a sum over the pairs `(𝖯, 𝖰)` of unions of cubes of `𝗌_{n+1}` with the region `Ω_{n+1}`, of products of
factors which belong to the cubes and the points outside `Ω_{n+1}`.  For a union `Λ` of cubes in `Ω_{n+1}` the pairs correspond to the families of pairs
in the components of the complement of `Λ`, so that the sum of the products is the product over the components of the sums (Core,
`lem:step-weight-components`, there for `Λ = Ω_{n+1}`).
-/

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Cubes

variable {m : ℕ} [NeZero m] {Λ X T : Finset (Fin 4 → ZMod m)} {c : Fin 4 → ZMod m}

/-- **An enlargement which lies in the complement of `Λ`, in a component**: it is the enlargement of the part in the component. -/
theorem mem_enlargeIter_inter_iff (hX : X ∈ touchComponents Λᶜ) (hc : c ∈ X) :
    ∀ {k : ℕ}, enlargeIter k T ⊆ Λᶜ → (c ∈ enlargeIter k T ↔ c ∈ enlargeIter k (T ∩ X)) := by
  intro k h
  refine ⟨fun h1 => ?_, fun h1 => enlargeIter_mono inter_subset_left k h1⟩
  induction k generalizing c with
  | zero => exact mem_inter.2 ⟨h1, hc⟩
  | succ k ih =>
    have hk : enlargeIter k T ⊆ Λᶜ := (enlargeIter_mono_left k.le_succ T).trans h
    rw [enlargeIter_succ] at h1 ⊢
    obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 h1
    exact mem_enlarge.2 ⟨d, ih (mem_of_touch hX hc (mem_compl.1 (hk hd)) hdc.symm) hk hd, hdc⟩

/-- The enlargement of the part in a component lies in the component. -/
theorem enlargeIter_inter_subset (hX : X ∈ touchComponents Λᶜ) : ∀ {k : ℕ}, enlargeIter k T ⊆ Λᶜ → enlargeIter k (T ∩ X) ⊆ X := by
  intro k h
  induction k with
  | zero => exact inter_subset_right
  | succ k ih =>
    have hk : enlargeIter k T ⊆ Λᶜ := (enlargeIter_mono_left k.le_succ T).trans h
    intro c hc
    have hcΛ := h (enlargeIter_mono inter_subset_left (k + 1) hc)
    rw [enlargeIter_succ] at hc
    obtain ⟨d, hd, hdc⟩ := mem_enlarge.1 hc
    exact mem_of_touch hX (ih hk hd) (mem_compl.1 hcΛ) hdc

/-- **A product over indices with a cube outside `Λ` is a product over the components.** -/
theorem prod_eq_prod_components {ι : Type*} {I : Finset ι} (κ : ι → Fin 4 → ZMod m) (h : ∀ i ∈ I, κ i ∉ Λ) (f : ι → ℝ) :
    ∏ i ∈ I, f i = ∏ X ∈ touchComponents Λᶜ, ∏ i ∈ I.filter (κ · ∈ X), f i := by
  classical
  rw [← prod_fiberwise_of_maps_to (t := touchComponents Λᶜ) (g := fun i => touchComponent Λᶜ (κ i)) fun i hi =>
    mem_touchComponents.2 ⟨_, mem_compl.2 (h i hi), rfl⟩]
  refine prod_congr rfl fun X hX => prod_congr (filter_congr fun i hi => ⟨fun h1 => ?_, fun h1 => touchComponent_eq_of_mem_touchComponents hX h1⟩)
    fun _ _ => rfl
  rw [← h1]
  exact self_mem_touchComponent (mem_compl.2 (h i hi))

end Cubes

open Cubes CubeGrid

/-- **A soft term is a product over the components.** -/
theorem softTerm_eq_prod_components {m : ℕ} [NeZero m] {Λ : Finset (Fin 4 → ZMod m)} {ι : Type*} [DecidableEq ι] {κs : ℝ} {t : ℝ≥0∞} {f : ι → ℝ≥0∞}
    {s P : Finset ι} (κ : ι → Fin 4 → ZMod m) (hs : ∀ i ∈ s, κ i ∉ Λ) (hP : ∀ i ∈ P, κ i ∉ Λ) :
    softTerm κs t f s P = ∏ X ∈ touchComponents Λᶜ, softTerm κs t f (s.filter (κ · ∈ X)) (P.filter (κ · ∈ X)) := by
  simp only [softTerm]
  rw [prod_mul_distrib, prod_eq_prod_components κ (fun i hi => hs i (mem_sdiff.1 hi).1), prod_eq_prod_components κ hP]
  congr 1
  refine prod_congr rfl fun X _ => prod_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_sdiff]
  tauto

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (Ω : Finset (C.r (n + 1) hk).Idx)

/-- The cube of `𝗋_{n+1}` of a cube of `𝗌_{n+1}`. -/
abbrev sCube (c : (C.s (n + 1) hk).Idx) : (C.r (n + 1) hk).Idx := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c

/-- The cube of `𝗋_{n+1}` of a point of `T^{(n+1)}`. -/
abbrev cellCube (y : (C.cells (n + 1) hk).Idx) : (C.r (n + 1) hk).Idx := (C.r (n + 1) hk).cubeOf ((C.cells (n + 1) hk).centre y)

/-- **The factors of a pair `(𝖯, 𝖰)` in `ζ(Ω^c_{n+1})` which belong to a union `X` of cubes of `𝗋_{n+1}`** (Core, `def:step-weights`(i)), for the values
`f`, `f'` of the two tests and the factors `θ` of the gauge fixing at the points of `T^{(n+1)}`. -/
def zetaPart (κs : ℝ) (t t' : ℝ≥0∞) (f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞) (θ : (C.cells (n + 1) hk).Idx → ℝ) (X : Finset (C.r (n + 1) hk).Idx)
    (P Q : Finset (C.s (n + 1) hk).Idx) : ℝ :=
  softTerm κs t f ((refine _ _ (ℓ.D₁ hk) \ refine _ _ Ω).filter (sCube hk · ∈ X)) ((P \ refine _ _ Ω).filter (sCube hk · ∈ X)) *
    softTerm κs t' f' ((refine _ _ (ℓ.D₃ hk P) \ refine _ _ Ω).filter (sCube hk · ∈ X)) ((Q \ refine _ _ Ω).filter (sCube hk · ∈ X)) *
    ∏ y ∈ (ℓ.gaugePointsOff hk P Ω).filter (cellCube hk · ∈ X), θ y

open Classical in
/-- **The pairs of a component `X`** (Core, `lem:step-weight-components`): the pairs of unions of cubes of `𝗌_{n+1}` in `X`, `𝖯 ⊆ D₁`, `𝖰 ⊆ D₃`, whose
enlargements lie in `X` and whose region agrees with `Ω_{n+1}` in `X`. -/
def zetaPairs (X : Finset (C.r (n + 1) hk).Idx) : Finset (Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx) :=
  univ.filter fun p => (∀ c ∈ p.1, sCube hk c ∈ X ∧ sCube hk c ∈ ℓ.D₁ hk) ∧ (∀ c ∈ p.2, sCube hk c ∈ X ∧ sCube hk c ∈ ℓ.D₃ hk p.1) ∧
    enlargeIter 4 (meet _ (C.r (n + 1) hk) p.1) ⊆ X ∧ enlargeIter 2 (meet _ (C.r (n + 1) hk) p.2) ⊆ X ∧ ∀ c ∈ X, c ∈ ℓ.newΩ hk p.1 p.2 ↔ c ∈ Ω

variable {ℓ hk Ω} {Λ X : Finset (C.r (n + 1) hk).Idx} {P Q : Finset (C.s (n + 1) hk).Idx}

theorem mem_zetaPairs {p : Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx} : p ∈ ℓ.zetaPairs hk Ω X ↔
    (∀ c ∈ p.1, sCube hk c ∈ X ∧ sCube hk c ∈ ℓ.D₁ hk) ∧ (∀ c ∈ p.2, sCube hk c ∈ X ∧ sCube hk c ∈ ℓ.D₃ hk p.1) ∧
      enlargeIter 4 (meet _ (C.r (n + 1) hk) p.1) ⊆ X ∧ enlargeIter 2 (meet _ (C.r (n + 1) hk) p.2) ⊆ X ∧
        ∀ c ∈ X, c ∈ ℓ.newΩ hk p.1 p.2 ↔ c ∈ Ω := by
  simp only [zetaPairs, mem_filter, mem_univ, true_and]

/-! ### The regions in the complement -/

theorem notMem_D₂_iff {c : (C.r (n + 1) hk).Idx} : c ∉ ℓ.D₂ hk P ↔ c ∈ enlargeIter 1 (meet _ (C.r (n + 1) hk) P) ∨ c ∈ enlargeIter 5 (ℓ.Zp hk) := by
  rw [D₂, mem_compl, not_not, mem_union, enlargeIter_one]

theorem compl_D₂_eq_enlargeIter : (ℓ.D₂ hk P)ᶜ = enlargeIter 1 (meet _ (C.r
    (n + 1) hk) P) ∪ enlargeIter 5 (ℓ.Zp hk) := by
  ext c
  rw [mem_compl, notMem_D₂_iff, mem_union]

theorem notMem_D₃_iff {c : (C.r (n + 1) hk).Idx} : c ∉ ℓ.D₃ hk P ↔ c ∈ enlargeIter 2 (meet _ (C.r (n + 1) hk) P) ∨ c ∈ enlargeIter 6 (ℓ.Zp hk) := by
  rw [D₃, shrink, mem_compl, not_not, compl_D₂_eq_enlargeIter, enlargeIter_union,
      enlargeIter_enlargeIter, enlargeIter_enlargeIter, mem_union]

theorem notMem_newΩ_iff {c : (C.r (n + 1) hk).Idx} : c ∉ ℓ.newΩ hk P Q ↔
    c ∈ enlargeIter 2 (meet _ (C.r (n + 1) hk) Q) ∨ c ∈ enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ∨ c ∈ enlargeIter 8 (ℓ.Zp hk) := by
  rw [newΩ, mem_compl, not_not, compl_D₂_eq_enlargeIter, enlargeIter_union, enlargeIter_enlargeIter,
      enlargeIter_enlargeIter, mem_union, mem_union]

/-- The cubes which meet the part of `𝖯` in a component. -/
theorem meet_inter_eq (hX : X ∈ touchComponents Λᶜ) (h : meet _ (C.r (n + 1) hk) P ⊆ Λᶜ) :
    meet _ (C.r (n + 1) hk) P ∩ X = meet _ (C.r (n + 1) hk) (P.filter (sCube hk · ∈ X)) := by
  ext c
  rw [mem_inter, mem_meet, mem_meet]
  constructor
  · rintro ⟨⟨q, rfl, d, hd, hdq⟩, hc⟩
    have h1 : sCube hk d ∉ Λ := mem_compl.1 (h (cover_subset_meet _ (mem_cover.2 ⟨d, hd, rfl⟩)))
    exact ⟨q, rfl, d, mem_filter.2 ⟨hd, mem_of_touch hX hc h1 (Touch.parent (C.s_side_dvd_r hk) hdq).symm⟩, hdq⟩
  · rintro ⟨q, rfl, d, hd, hdq⟩
    have h1 := h (mem_meet.2 ⟨q, rfl, d, (mem_filter.1 hd).1, hdq⟩)
    exact ⟨⟨q, rfl, d, (mem_filter.1 hd).1, hdq⟩, mem_of_touch hX (mem_filter.1 hd).2 (mem_compl.1 h1) (Touch.parent (C.s_side_dvd_r hk) hdq)⟩

theorem mem_enlargeIter_meet_iff (hX : X ∈ touchComponents Λᶜ) {k : ℕ} (h : enlargeIter k (meet _ (C.r (n + 1) hk) P) ⊆ Λᶜ)
    {c : (C.r (n + 1) hk).Idx} (hc : c ∈ X) : c ∈ enlargeIter k (meet _ (C.r (n + 1) hk) P) ↔
      c ∈ enlargeIter k (meet _ (C.r (n + 1) hk) (P.filter (sCube hk · ∈ X))) := by
  rw [mem_enlargeIter_inter_iff hX hc h, meet_inter_eq hX ((subset_enlargeIter k _).trans h)]

/-- The set `D₂` in a component is formed from the part of `𝖯` there. -/
theorem mem_D₂_iff (hX : X ∈ touchComponents Λᶜ) (h : enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ⊆ Λᶜ) {c : (C.r (n + 1) hk).Idx} (hc : c ∈ X) :
    c ∈ ℓ.D₂ hk P ↔ c ∈ ℓ.D₂ hk (P.filter (sCube hk · ∈ X)) := by
  rw [← not_iff_not, notMem_D₂_iff, notMem_D₂_iff, mem_enlargeIter_meet_iff hX ((enlargeIter_mono_left (by omega) _).trans h) hc]

theorem mem_D₃_iff (hX : X ∈ touchComponents Λᶜ) (h : enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ⊆ Λᶜ) {c : (C.r (n + 1) hk).Idx} (hc : c ∈ X) :
    c ∈ ℓ.D₃ hk P ↔ c ∈ ℓ.D₃ hk (P.filter (sCube hk · ∈ X)) := by
  rw [← not_iff_not, notMem_D₃_iff, notMem_D₃_iff, mem_enlargeIter_meet_iff hX ((enlargeIter_mono_left (by omega) _).trans h) hc]

theorem mem_newΩ_iff (hX : X ∈ touchComponents Λᶜ) (h : enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ⊆ Λᶜ)
    (h' : enlargeIter 2 (meet _ (C.r (n + 1) hk) Q) ⊆ Λᶜ) {c : (C.r (n + 1) hk).Idx} (hc : c ∈ X) :
    c ∈ ℓ.newΩ hk P Q ↔ c ∈ ℓ.newΩ hk (P.filter (sCube hk · ∈ X)) (Q.filter (sCube hk · ∈ X)) := by
  rw [← not_iff_not, notMem_newΩ_iff, notMem_newΩ_iff, mem_enlargeIter_meet_iff hX h hc, mem_enlargeIter_meet_iff hX h' hc]

/-! ### The factors -/

variable {κs : ℝ} {t t' : ℝ≥0∞} {f f' : (C.s (n + 1) hk).Idx → ℝ≥0∞} {θ : (C.cells (n + 1) hk).Idx → ℝ}

/-- **The product of the factors of a pair is a product over the components.** -/
theorem zetaPart_univ_eq_prod (hΛ : Λ ⊆ Ω) :
    ℓ.zetaPart hk Ω κs t t' f f' θ univ P Q = ∏ X ∈ touchComponents Λᶜ, ℓ.zetaPart hk Ω κs t t' f f' θ X P Q := by
  have h1 : ∀ T : Finset (C.s (n + 1) hk).Idx, ∀ c ∈ T \ refine _ _ Ω, sCube hk c ∉ Λ := fun T c hc h => (mem_sdiff.1 hc).2 (mem_refine.2 (hΛ h))
  have h2 : ∀ y ∈ ℓ.gaugePointsOff hk P Ω, cellCube hk y ∉ Λ := fun y hy h => (mem_filter.1 hy).2 (mem_unionSites.2 (hΛ h))
  simp only [zetaPart, mem_univ, filter_true]
  rw [prod_mul_distrib, prod_mul_distrib, softTerm_eq_prod_components (sCube hk) (h1 _) (h1 _), softTerm_eq_prod_components (sCube hk) (h1 _) (h1 _),
    prod_eq_prod_components (cellCube hk) h2]

/-- **The factors of a component are formed from the parts of the pair in the component.** -/
theorem zetaPart_eq_filter (hX : X ∈ touchComponents Λᶜ) (h : enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ⊆ Λᶜ) :
    ℓ.zetaPart hk Ω κs t t' f f' θ X P Q =
      ℓ.zetaPart hk Ω κs t t' f f' θ X (P.filter (sCube hk · ∈ X)) (Q.filter (sCube hk · ∈ X)) := by
  have e : ∀ T : Finset (C.s (n + 1) hk).Idx, (T \ refine _ _ Ω).filter (sCube hk · ∈ X) =
      (T.filter (sCube hk · ∈ X) \ refine _ _ Ω).filter (sCube hk · ∈ X) := fun T => by
    ext c
    simp only [mem_filter, mem_sdiff]
    tauto
  have e3 : (refine (C.s (n + 1) hk) _ (ℓ.D₃ hk P) \ refine _ _ Ω).filter (sCube hk · ∈ X) =
      (refine (C.s (n + 1) hk) _ (ℓ.D₃ hk (P.filter (sCube hk · ∈ X))) \ refine _ _ Ω).filter (sCube hk · ∈ X) := by
    ext c
    simp only [mem_filter, mem_sdiff, mem_refine]
    exact and_congr_left fun hc => and_congr_left fun _ => mem_D₃_iff hX h hc
  have eg : (ℓ.gaugePointsOff hk P Ω).filter (cellCube hk · ∈ X) =
      (ℓ.gaugePointsOff hk (P.filter (sCube hk · ∈ X)) Ω).filter (cellCube hk · ∈ X) := by
    ext y
    simp only [gaugePointsOff, gaugePoints, mem_filter, mem_univ, true_and, mem_unionSites]
    exact and_congr_left fun hc => and_congr_left fun _ => mem_D₂_iff hX h hc
  rw [zetaPart, zetaPart, ← e P, ← e Q, e3, eg]

/-! ### The pairs -/

/-- The enlargements of a pair with the region `Ω` lie in the complement of `Ω`. -/
theorem enlargeIter_meet_subset (h : ℓ.newΩ hk P Q = Ω) :
    enlargeIter 4 (meet _ (C.r (n + 1) hk) P) ⊆ Ωᶜ ∧ enlargeIter 2 (meet _ (C.r (n + 1) hk) Q) ⊆ Ωᶜ :=
  ⟨fun _ hc => mem_compl.2 (h ▸ notMem_newΩ_iff.2 (Or.inr (Or.inl hc))), fun _ hc => mem_compl.2 (h ▸ notMem_newΩ_iff.2 (Or.inl hc))⟩

/-- The parts of a pair with the region `Ω` are pairs of the components. -/
theorem filter_mem_zetaPairs (hΛ : Λ ⊆ Ω) (hP : P ⊆ refine _ _ (ℓ.D₁ hk)) (hQ : Q ⊆ refine _ _ (ℓ.D₃ hk P)) (h : ℓ.newΩ hk P Q = Ω)
    (hX : X ∈ touchComponents Λᶜ) : (P.filter (sCube hk · ∈ X), Q.filter (sCube hk · ∈ X)) ∈ ℓ.zetaPairs hk Ω X := by
  obtain ⟨h1, h2⟩ := enlargeIter_meet_subset h
  have h1' := h1.trans (compl_subset_compl.2 hΛ)
  have h2' := h2.trans (compl_subset_compl.2 hΛ)
  refine mem_zetaPairs.2 ⟨fun c hc => ⟨(mem_filter.1 hc).2, mem_refine.1 (hP (mem_filter.1 hc).1)⟩, fun c hc => ⟨(mem_filter.1 hc).2, ?_⟩,
    ?_, ?_, fun c hc => ?_⟩
  · exact (mem_D₃_iff hX h1' (mem_filter.1 hc).2).1 (mem_refine.1 (hQ (mem_filter.1 hc).1))
  · rw [← meet_inter_eq hX ((subset_enlargeIter 4 _).trans h1')]
    exact enlargeIter_inter_subset hX h1'
  · rw [← meet_inter_eq hX ((subset_enlargeIter 2 _).trans h2')]
    exact enlargeIter_inter_subset hX h2'
  · rw [← mem_newΩ_iff hX h1' h2' hc, h]

/-- The enlargement of the cubes which meet a union is the union of the enlargements. -/
theorem mem_enlargeIter_meet_biUnion {ι : Type*} {s : Finset ι} {p : ι → Finset (C.s (n + 1) hk).Idx} {k : ℕ} {c : (C.r (n + 1) hk).Idx} :
    c ∈ enlargeIter k (meet _ (C.r (n + 1) hk) (s.biUnion p)) ↔ ∃ i ∈ s, c ∈ enlargeIter k (meet _ (C.r (n + 1) hk) (p i)) := by
  simp only [mem_enlargeIter, mem_meet, mem_biUnion]
  constructor
  · rintro ⟨_, ⟨q, rfl, d, ⟨i, hi, hd⟩, h1⟩, h2⟩
    exact ⟨i, hi, _, ⟨q, rfl, d, hd, h1⟩, h2⟩
  · rintro ⟨i, hi, _, ⟨q, rfl, d, hd, h1⟩, h2⟩
    exact ⟨_, ⟨q, rfl, d, ⟨i, hi, hd⟩, h1⟩, h2⟩

/-- The part in a component of a union of unions of cubes in the components. -/
theorem filter_biUnion_eq {p : touchComponents Λᶜ → Finset (C.s (n + 1) hk).Idx} (hp : ∀ X, ∀ c ∈ p X, sCube hk c ∈ X.1) (X : touchComponents Λᶜ) :
    (univ.biUnion p).filter (sCube hk · ∈ X.1) = p X := by
  ext c
  simp only [mem_filter, mem_biUnion, mem_univ, true_and]
  refine ⟨?_, fun h => ⟨⟨X, h⟩, hp X c h⟩⟩
  rintro ⟨⟨Y, hY⟩, hc⟩
  have e : Y = X := Subtype.ext (by_contra fun hne => disjoint_left.1 (disjoint_of_mem_touchComponents Y.2 X.2 hne) (hp Y c hY) hc)
  exact e ▸ hY

/-- **The union of pairs of the components is a pair with the region `Ω`.** -/
theorem biUnion_pairs (hΛ : Λ ⊆ Ω) (hΩ : Ω ∈ ℓ.newRegions hk) {φ : touchComponents Λᶜ → Finset (C.s (n + 1) hk).Idx × Finset (C.s (n + 1) hk).Idx}
    (hφ : ∀ X, φ X ∈ ℓ.zetaPairs hk Ω X.1) : univ.biUnion (fun X => (φ X).1) ⊆ refine _ _ (ℓ.D₁ hk) ∧
      univ.biUnion (fun X => (φ X).2) ⊆ refine _ _ (ℓ.D₃ hk (univ.biUnion fun X => (φ X).1)) ∧
      ℓ.newΩ hk (univ.biUnion fun X => (φ X).1) (univ.biUnion fun X => (φ X).2) = Ω := by
  have h := fun X => mem_zetaPairs.1 (hφ X)
  have hXΛ : ∀ X : touchComponents Λᶜ, X.1 ⊆ Λᶜ := fun X => subset_of_mem_touchComponents X.2
  have h1 : enlargeIter 4 (meet _ (C.r (n + 1) hk) (univ.biUnion fun X => (φ X).1)) ⊆ Λᶜ := fun c hc => by
    obtain ⟨X, -, hX⟩ := mem_enlargeIter_meet_biUnion.1 hc
    exact hXΛ X ((h X).2.2.1 hX)
  have h2 : enlargeIter 2 (meet _ (C.r (n + 1) hk) (univ.biUnion fun X => (φ X).2)) ⊆ Λᶜ := fun c hc => by
    obtain ⟨X, -, hX⟩ := mem_enlargeIter_meet_biUnion.1 hc
    exact hXΛ X ((h X).2.2.2.1 hX)
  have e1 := filter_biUnion_eq (p := fun X => (φ X).1) fun X c hc => ((h X).1 c hc).1
  have e2 := filter_biUnion_eq (p := fun X => (φ X).2) fun X c hc => ((h X).2.1 c hc).1
  refine ⟨fun c hc => ?_, fun c hc => ?_, ?_⟩
  · obtain ⟨X, -, hX⟩ := mem_biUnion.1 hc
    exact mem_refine.2 ((h X).1 c hX).2
  · obtain ⟨X, -, hX⟩ := mem_biUnion.1 hc
    have h3 := (h X).2.1 c hX
    exact mem_refine.2 ((mem_D₃_iff X.2 h1 h3.1).2 (by rw [e1 X]; exact h3.2))
  · ext c
    by_cases hc : c ∈ Λ
    · refine iff_of_true (not_not.1 fun h3 => ?_) (hΛ hc)
      rcases notMem_newΩ_iff.1 h3 with h4 | h4 | h4
      · exact mem_compl.1 (h2 h4) hc
      · exact mem_compl.1 (h1 h4) hc
      · obtain ⟨P₀, -, Q₀, -, h5⟩ := mem_newRegions.1 hΩ
        exact notMem_newΩ_iff.2 (Or.inr (Or.inr h4)) (h5 ▸ hΛ hc)
    · obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents (mem_compl.2 hc)
      rw [mem_newΩ_iff hX h1 h2 hcX, e1 ⟨X, hX⟩, e2 ⟨X, hX⟩]
      exact (h ⟨X, hX⟩).2.2.2.2 c hcX

open Classical in
/-- **`lem:step-weight-components`** (Core): the sum over the pairs with the region `Ω_{n+1}` of the products of their factors is the product over the
components of the sums over the pairs of the components. -/
theorem sum_zetaPart_eq_prod (hΛ : Λ ⊆ Ω) (hΩ : Ω ∈ ℓ.newRegions hk) :
    ∑ P ∈ (refine _ _ (ℓ.D₁ hk)).powerset, ∑ Q ∈ (refine _ _ (ℓ.D₃ hk P)).powerset.filter (fun Q => ℓ.newΩ hk P Q = Ω),
        ℓ.zetaPart hk Ω κs t t' f f' θ univ P Q =
      ∏ X : touchComponents Λᶜ, ∑ p ∈ ℓ.zetaPairs hk Ω X.1, ℓ.zetaPart hk Ω κs t t' f f' θ X.1 p.1 p.2 := by
  rw [prod_univ_sum, sum_sigma']
  have hmem : ∀ x : (_ : Finset (C.s (n + 1) hk).Idx) × Finset (C.s (n + 1) hk).Idx,
      x ∈ (refine _ _ (ℓ.D₁ hk)).powerset.sigma (fun P => (refine _ _ (ℓ.D₃ hk P)).powerset.filter fun Q => ℓ.newΩ hk P Q = Ω) ↔
        x.1 ⊆ refine _ _ (ℓ.D₁ hk) ∧ x.2 ⊆ refine _ _ (ℓ.D₃ hk x.1) ∧ ℓ.newΩ hk x.1 x.2 = Ω := fun x => by
    simp only [mem_sigma, mem_powerset, mem_filter]
  -- a union of cubes outside `Λ` is the union of its parts in the components
  have hun : ∀ T : Finset (C.s (n + 1) hk).Idx, meet _ (C.r (n + 1) hk) T ⊆ Λᶜ →
      (univ.biUnion fun X : touchComponents Λᶜ => T.filter (sCube hk · ∈ X.1)) = T := fun T hT => by
    ext c
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    refine ⟨fun ⟨_, h, _⟩ => h, fun h => ?_⟩
    obtain ⟨X, hX, hcX⟩ := exists_mem_touchComponents (hT (cover_subset_meet _ (mem_cover.2 ⟨c, h, rfl⟩)))
    exact ⟨⟨X, hX⟩, h, hcX⟩
  refine sum_bij' (fun x _ X => (x.1.filter (sCube hk · ∈ X.1), x.2.filter (sCube hk · ∈ X.1)))
    (fun φ _ => ⟨univ.biUnion fun X => (φ X).1, univ.biUnion fun X => (φ X).2⟩) (fun x hx => ?_) (fun φ hφ => ?_) (fun x hx => ?_) (fun φ hφ => ?_)
    fun x hx => ?_
  · obtain ⟨h1, h2, h3⟩ := (hmem x).1 hx
    exact Fintype.mem_piFinset.2 fun X => filter_mem_zetaPairs hΛ h1 h2 h3 X.2
  · exact (hmem _).2 (biUnion_pairs hΛ hΩ (Fintype.mem_piFinset.1 hφ))
  · obtain ⟨-, -, h3⟩ := (hmem x).1 hx
    obtain ⟨h4, h5⟩ := enlargeIter_meet_subset h3
    exact Sigma.ext (hun _ ((subset_enlargeIter 4 _).trans (h4.trans (compl_subset_compl.2 hΛ))))
      (heq_of_eq (hun _ ((subset_enlargeIter 2 _).trans (h5.trans (compl_subset_compl.2 hΛ)))))
  · have h := fun X => mem_zetaPairs.1 (Fintype.mem_piFinset.1 hφ X)
    exact funext fun X => Prod.ext (filter_biUnion_eq (p := fun X => (φ X).1) (fun X c hc => ((h X).1 c hc).1) X)
      (filter_biUnion_eq (p := fun X => (φ X).2) (fun X c hc => ((h X).2.1 c hc).1) X)
  · obtain ⟨-, -, h3⟩ := (hmem x).1 hx
    rw [zetaPart_univ_eq_prod hΛ, ← prod_coe_sort]
    exact prod_congr rfl fun X _ => zetaPart_eq_filter X.2 ((enlargeIter_meet_subset h3).1.trans (compl_subset_compl.2 hΛ))

end Label

end WilsonLoop

end CoreLean

end
