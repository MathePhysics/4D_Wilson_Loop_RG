module

public import CoreLean.LAA2Lift
public import CoreLean.WilsonLoop.Core.RangedConstituents

@[expose] public section

/-!
# The potentials of constituents with a range under a map of the cubes

Core (`BALABAN_CORE.tex`), the end of the step on the grid maps of the proof of `prop:r-potentials-pairs`: "the functions `f_𝔠` of the
constituents correspond under the bijection of the terms and of the cubes, the terms of `lem:ranged-constituents` are formed from their
values and from the cubes of `Y` and of the sets `Y^♮_𝔠`, and the numbers agree". The sets `Ȳ(𝔠, σ)` are formed from the adjacency of
the cubes (`rangedHulls`), so a map of the cubes which is injective and preserves the adjacency carries them.

* `CubeMap`: a map of the cubes of a set `D`, injective on `D`, with the same adjacent pairs.
* `CubeMap.isConn_image`, `CubeMap.components_image`, `CubeMap.rangedHulls_image`: it carries the connected unions, the components, and
  the unions `Ȳ(𝔠, σ)`.
* `rangedPotential_transport`: the potentials of `Y` and of its image agree.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes ParamExp

/-- **A map of the cubes of `D`** which is injective and carries the adjacent pairs of `D`, and no others, to adjacent pairs. -/
structure CubeMap {m m' : ℕ} (φ : (Fin 4 → ZMod m) → (Fin 4 → ZMod m')) (D : Finset (Fin 4 → ZMod m)) : Prop where
  inj : Set.InjOn φ D
  adj : ∀ a ∈ D, ∀ b ∈ D, (wallGraph (ZMod m')).Adj (φ a) (φ b) ↔ (wallGraph (ZMod m)).Adj a b

namespace CubeMap

section Sets

variable {m m' : ℕ} {φ : (Fin 4 → ZMod m) → (Fin 4 → ZMod m')} {D X Y Z : Finset (Fin 4 → ZMod m)} {a b : Fin 4 → ZMod m}
  (h : CubeMap φ D)
include h

theorem mem_image (hX : X ⊆ D) (ha : a ∈ D) : φ a ∈ X.image φ ↔ a ∈ X :=
  ⟨fun hm ↦ by
    obtain ⟨b, hb, e⟩ := Finset.mem_image.1 hm
    exact h.inj (hX hb) ha e ▸ hb, Finset.mem_image_of_mem φ⟩

theorem image_subset (hX : X ⊆ D) (hY : Y ⊆ D) : X.image φ ⊆ Y.image φ ↔ X ⊆ Y :=
  ⟨fun hs a ha ↦ (h.mem_image hY (hX ha)).1 (hs (Finset.mem_image_of_mem φ ha)), Finset.image_subset_image⟩

theorem image_inj (hX : X ⊆ D) (hY : Y ⊆ D) : X.image φ = Y.image φ ↔ X = Y :=
  ⟨fun e ↦ Subset.antisymm ((h.image_subset hX hY).1 e.subset) ((h.image_subset hY hX).1 e.superset), fun e ↦ e ▸ rfl⟩

theorem image_inter (hX : X ⊆ D) (hY : Y ⊆ D) : X.image φ ∩ Y.image φ = (X ∩ Y).image φ :=
  (Finset.image_inter_of_injOn X Y (h.inj.mono (Set.union_subset (coe_subset.2 hX) (coe_subset.2 hY)))).symm

theorem card_image (hX : X ⊆ D) : #(X.image φ) = #X := Finset.card_image_of_injOn (h.inj.mono (coe_subset.2 hX))

/-- The set of the cubes of `D` with images in the image of `X` is `X`. -/
theorem filter_mem_image (hX : X ⊆ D) : D.filter (fun a ↦ φ a ∈ X.image φ) = X := by
  ext a
  rw [mem_filter]
  exact ⟨fun ⟨ha, hm⟩ ↦ (h.mem_image hX ha).1 hm, fun ha ↦ ⟨hX ha, Finset.mem_image_of_mem φ ha⟩⟩

theorem linked_image (hX : X ⊆ D) (hab : Linked X a b) : Linked (X.image φ) (φ a) (φ b) :=
  Relation.ReflTransGen.lift φ (fun u v ⟨h1, hu, hv⟩ ↦
    ⟨(h.adj u (hX hu) v (hX hv)).2 h1, Finset.mem_image_of_mem φ hu, Finset.mem_image_of_mem φ hv⟩) _ _ hab

theorem exists_of_linked_image (hX : X ⊆ D) (ha : a ∈ X) {b' : Fin 4 → ZMod m'} (hab : Linked (X.image φ) (φ a) b') :
    ∃ b ∈ X, φ b = b' ∧ Linked X a b := by
  induction hab with
  | refl => exact ⟨a, ha, rfl, Relation.ReflTransGen.refl⟩
  | tail _ hst ih =>
    obtain ⟨b, hb, rfl, hl⟩ := ih
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hst.2.2
    exact ⟨c, hc, rfl, Relation.ReflTransGen.tail hl ⟨(h.adj b (hX hb) c (hX hc)).1 hst.1, hb, hc⟩⟩

theorem component_image (hX : X ⊆ D) (ha : a ∈ X) : component (X.image φ) (φ a) = (component X a).image φ := by
  ext b'
  refine mem_component.trans ⟨?_, fun hm ↦ ?_⟩
  · rintro ⟨-, hl⟩
    obtain ⟨b, hb, rfl, hab⟩ := h.exists_of_linked_image hX ha hl
    exact Finset.mem_image_of_mem φ (mem_component.2 ⟨hb, hab⟩)
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨hb, hl⟩ := mem_component.1 hb
    exact ⟨Finset.mem_image_of_mem φ hb, h.linked_image hX hl⟩

/-- **The components of the image** are the images of the components. -/
theorem components_image (hX : X ⊆ D) : components (X.image φ) = (components X).image (Finset.image φ) := by
  ext C'
  rw [mem_components, Finset.mem_image]
  constructor
  · rintro ⟨a', ha', rfl⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ha'
    exact ⟨component X a, mem_components.2 ⟨a, ha, rfl⟩, (h.component_image hX ha).symm⟩
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_components.1 hC
    exact ⟨φ a, Finset.mem_image_of_mem φ ha, h.component_image hX ha⟩

/-- **The image is connected** if and only if the set is. -/
theorem isConn_image [NeZero m] [NeZero m'] (hX : X ⊆ D) : IsConn (X.image φ) ↔ IsConn X := by
  constructor <;> intro hc
  · have e := (h.components_image hX).symm.trans (components_eq_singleton hc)
    obtain ⟨c', hc'⟩ := hc.nonempty
    obtain ⟨c, hcX, -⟩ := Finset.mem_image.1 hc'
    have hC := mem_components.2 ⟨c, hcX, rfl⟩
    have h1 : (component X c).image φ = X.image φ := Finset.mem_singleton.1 (e ▸ Finset.mem_image_of_mem _ hC)
    exact (h.image_inj ((component_subset X c).trans hX) hX).1 h1 ▸ isConn_of_mem_components hC
  · refine isConn_of_mem_components (X := X.image φ) ?_
    rw [h.components_image hX, components_eq_singleton hc, Finset.image_singleton]
    exact Finset.mem_singleton_self _

end Sets

section Hulls

variable {n n' : ℕ} {g : CubeGrid n} {g' : CubeGrid n'} {φ : g.Idx → g'.Idx} {D Y₀ Yn C W 𝒜 : Finset g.Idx} {𝒜' : Finset g'.Idx}
  {P : g.Idx → ℕ} {P' : g'.Idx → ℕ} {σ₀ : Finset g.Idx} {σ₀' : Finset g'.Idx} {σ : Finset {Δ // Δ ∈ σ₀}} {σ' : Finset {Δ // Δ ∈ σ₀'}}
  (h : CubeMap φ D)
include h

theorem isLink_image [NeZero n] [NeZero n'] (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D) (hC : C ⊆ D) (hW : W ⊆ D) (hP : ∀ q ∈ Yn, P' (φ q) = P q) :
    IsLink (Y₀.image φ) (Yn.image φ) P' (C.image φ) (W.image φ) ↔ IsLink Y₀ Yn P C W := by
  unfold IsLink
  rw [h.image_subset hW hYn, h.isConn_image hW, h.image_inter hW hY₀, h.image_inter hC hYn, h.card_image hW,
    Finset.image_nonempty]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q', hq', hqW, hcard⟩
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hq'
    have hqn := (mem_inter.1 hq).2
    exact ⟨q, hq, (h.mem_image hW (hYn hqn)).1 hqW, hP q hqn ▸ hcard⟩
  · rintro ⟨q, hq, hqW, hcard⟩
    exact ⟨φ q, Finset.mem_image_of_mem φ hq, Finset.mem_image_of_mem φ hqW, (hP q (mem_inter.1 hq).2).symm ▸ hcard⟩

theorem farComponents_image (hY₀ : Y₀ ⊆ D) (hσ : paramCubes σ ⊆ D) (hσσ : paramCubes σ' = (paramCubes σ).image φ) :
    farComponents (Y₀.image φ) σ' = (farComponents Y₀ σ).image (Finset.image φ) := by
  have hsub := union_subset hY₀ hσ
  have e : components (Y₀.image φ ∪ paramCubes σ') = (components (Y₀ ∪ paramCubes σ)).image (Finset.image φ) := by
    rw [hσσ, ← Finset.image_union]
    exact h.components_image hsub
  ext C'
  refine mem_filter.trans ⟨fun ⟨hC', hn⟩ ↦ ?_, fun hC' ↦ ?_⟩
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (e ▸ hC')
    exact Finset.mem_image_of_mem _ (mem_filter.2 ⟨hC, fun hs ↦ hn (Finset.image_subset_image hs)⟩)
  · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 hC'
    obtain ⟨hC, hn⟩ := mem_filter.1 hC
    exact ⟨e ▸ Finset.mem_image_of_mem _ hC, fun hs ↦ hn ((h.image_subset hY₀ ((subset_of_mem_components hC).trans hsub)).1 hs)⟩

theorem isEffective_image (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D) (hσ : paramCubes σ ⊆ D) (hσσ : paramCubes σ' = (paramCubes σ).image φ)
    (h𝒜 : ∀ q ∈ D, φ q ∈ 𝒜' ↔ q ∈ 𝒜) :
    IsEffective 𝒜' (Y₀.image φ) (Yn.image φ) σ' ↔ IsEffective 𝒜 Y₀ Yn σ := by
  have hsub := union_subset hY₀ hσ
  have e : components (Y₀.image φ ∪ paramCubes σ') = (components (Y₀ ∪ paramCubes σ)).image (Finset.image φ) := by
    rw [hσσ, ← Finset.image_union]
    exact h.components_image hsub
  unfold IsEffective
  rw [e, Finset.forall_mem_image]
  refine forall₂_congr fun C hC ↦ ?_
  have hCD := (subset_of_mem_components hC).trans hsub
  unfold IsReadComponent
  rw [h.image_subset hY₀ hCD, h.image_inter hCD hYn, Finset.image_nonempty]
  refine or_congr_right (and_congr_right fun _ ↦ ⟨?_, ?_⟩)
  · rintro ⟨q', hq'⟩
    obtain ⟨hqC, h𝒜'⟩ := mem_inter.1 hq'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hqC
    exact ⟨q, mem_inter.2 ⟨hq, (h𝒜 q (hCD hq)).1 h𝒜'⟩⟩
  · rintro ⟨q, hq⟩
    obtain ⟨hq, hq𝒜⟩ := mem_inter.1 hq
    exact ⟨φ q, mem_inter.2 ⟨Finset.mem_image_of_mem φ hq, (h𝒜 q (hCD hq)).2 hq𝒜⟩⟩

/-- **The unions `Ȳ(𝔠, σ)` of the image** are the images of the unions `Ȳ(𝔠, σ)`. -/
theorem rangedHulls_image [NeZero n] [NeZero n'] (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D) (hσ : paramCubes σ ⊆ D)
    (hσσ : paramCubes σ' = (paramCubes σ).image φ) (hP : ∀ q ∈ Yn, P' (φ q) = P q) :
    rangedHulls (Y₀.image φ) (Yn.image φ) P' σ' = (rangedHulls Y₀ Yn P σ).image (Finset.image φ) := by
  have hfar := h.farComponents_image hY₀ hσ hσσ
  have hCD : ∀ C ∈ farComponents Y₀ σ, C ⊆ D := fun C hC ↦
    (subset_of_mem_components (mem_filter.1 hC).1).trans (union_subset hY₀ hσ)
  have hhull : ∀ (L : Finset g.Idx → Finset g.Idx) (L' : Finset g'.Idx → Finset g'.Idx),
      (∀ C ∈ farComponents Y₀ σ, L' (C.image φ) = (L C).image φ) → linkHull (Y₀.image φ) σ' L' = (linkHull Y₀ σ L).image φ :=
    fun L L' hL ↦ by
      unfold linkHull
      rw [hfar, hσσ, Finset.image_union, Finset.image_union, Finset.image_biUnion, Finset.biUnion_image]
      exact congrArg _ (Finset.biUnion_congr rfl hL)
  ext Y'
  refine mem_rangedHulls.trans ⟨?_, fun hY' ↦ ?_⟩
  · rintro ⟨L', hL', rfl⟩
    have hsubL : ∀ C ∈ farComponents Y₀ σ, L' (C.image φ) = (D.filter fun a ↦ φ a ∈ L' (C.image φ)).image φ := fun C hC ↦ by
      obtain ⟨B, hB, e⟩ := Finset.subset_image_iff.1 (hL' _ (hfar ▸ Finset.mem_image_of_mem _ hC)).1
      rw [← e, h.filter_mem_image ((coe_subset.1 hB).trans hYn)]
    refine Finset.mem_image.2 ⟨linkHull Y₀ σ fun C ↦ D.filter fun a ↦ φ a ∈ L' (C.image φ), mem_rangedHulls.2 ⟨_, fun C hC ↦ ?_, rfl⟩,
      (hhull _ L' hsubL).symm⟩
    refine (h.isLink_image hY₀ hYn (hCD C hC) (filter_subset _ _) hP).1 ?_
    rw [← hsubL C hC]
    exact hL' _ (hfar ▸ Finset.mem_image_of_mem _ hC)
  · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
    obtain ⟨L, hL, rfl⟩ := mem_rangedHulls.1 hY
    have hLL : ∀ C ∈ farComponents Y₀ σ, (L (D.filter fun a ↦ φ a ∈ C.image φ)).image φ = (L C).image φ := fun C hC ↦ by
      rw [h.filter_mem_image (hCD C hC)]
    refine ⟨fun C' ↦ (L (D.filter fun a ↦ φ a ∈ C')).image φ, fun C' hC' ↦ ?_, hhull L _ hLL⟩
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.1 (hfar ▸ hC')
    refine (congrArg (IsLink _ _ P' _) (hLL C hC)).mpr ?_
    exact (h.isLink_image hY₀ hYn (hCD C hC) ((hL C hC).1.trans hYn) hP).2 (hL C hC)

omit h in
theorem subset_of_mem_hulls [NeZero n] {Y : Finset g.Idx} (hY : Y ∈ rangedHulls Y₀ Yn P σ) : Y ⊆ Y₀ ∪ paramCubes σ ∪ Yn := by
  obtain ⟨L, hL, rfl⟩ := mem_rangedHulls.1 hY
  exact union_subset_union_right (biUnion_subset.2 fun C hC ↦ (hL C hC).1)

/-- `Y` is one of the unions `Ȳ(𝔠, σ)` if and only if its image is one of those of the image. -/
theorem image_mem_rangedHulls_iff [NeZero n] [NeZero n'] {Y : Finset g.Idx} (hY : Y ⊆ D) (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D)
    (hσ : paramCubes σ ⊆ D) (hσσ : paramCubes σ' = (paramCubes σ).image φ) (hP : ∀ q ∈ Yn, P' (φ q) = P q) :
    Y.image φ ∈ rangedHulls (Y₀.image φ) (Yn.image φ) P' σ' ↔ Y ∈ rangedHulls Y₀ Yn P σ := by
  rw [h.rangedHulls_image hY₀ hYn hσ hσσ hP]
  refine ⟨fun hm ↦ ?_, fun hm ↦ Finset.mem_image_of_mem _ hm⟩
  obtain ⟨Y₁, hY₁, e⟩ := Finset.mem_image.1 hm
  exact (h.image_inj ((subset_of_mem_hulls hY₁).trans (union_subset (union_subset hY₀ hσ) hYn)) hY).1 e ▸ hY₁

theorem card_rangedHulls_image [NeZero n] [NeZero n'] (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D)
    (hσ : paramCubes σ ⊆ D) (hσσ : paramCubes σ' = (paramCubes σ).image φ) (hP : ∀ q ∈ Yn, P' (φ q) = P q) :
    #(rangedHulls (Y₀.image φ) (Yn.image φ) P' σ') = #(rangedHulls Y₀ Yn P σ) := by
  rw [h.rangedHulls_image hY₀ hYn hσ hσσ hP]
  have hsub := union_subset (union_subset hY₀ hσ) hYn
  exact Finset.card_image_of_injOn fun Y₁ hY₁ Y₂ hY₂ e ↦
    (h.image_inj ((subset_of_mem_hulls hY₁).trans hsub) ((subset_of_mem_hulls hY₂).trans hsub)).1 e

end Hulls

end CubeMap

section Potential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n n' : ℕ} [NeZero n] [NeZero n'] {g : CubeGrid n} {g' : CubeGrid n'}
  {φ : g.Idx → g'.Idx} {D Y : Finset g.Idx} {ι ι' : Type*} {T : Finset ι} {T' : Finset ι'} {𝒜 : Finset g.Idx} {𝒜' : Finset g'.Idx}
  {Yc Yn σ₀ : ι → Finset g.Idx} {Yc' Yn' σ₀' : ι' → Finset g'.Idx} {P : ι → g.Idx → ℕ} {P' : ι' → g'.Idx → ℕ}
  {f : ∀ c, ({Δ // Δ ∈ σ₀ c} → ℂ) → E} {f' : ∀ c, ({Δ // Δ ∈ σ₀' c} → ℂ) → E} {R : ℝ}

open Classical in
/-- **The terms of two functions which agree at corresponding parameters** of the cubes of `σ` and of its image. -/
theorem CubeMap.term_image [CompleteSpace E] (h : CubeMap φ D) (hR : 1 < R) {τ₀ : Finset g.Idx} {τ₀' : Finset g'.Idx}
    {σ : Finset {Δ // Δ ∈ τ₀}} {σ' : Finset {Δ // Δ ∈ τ₀'}} (hσ : paramCubes σ ⊆ D) (hσσ : paramCubes σ' = (paramCubes σ).image φ)
    {f : ({Δ // Δ ∈ τ₀} → ℂ) → E} {f' : ({Δ // Δ ∈ τ₀'} → ℂ) → E}
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ f s) (hf' : ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ f' s)
    (hrel : ∀ s s', (∀ Δ, ‖s Δ‖ < R) → (∀ Δ, ‖s' Δ‖ < R) → (∀ Δ ∉ σ, s Δ = 0) → (∀ Δ ∉ σ', s' Δ = 0) →
      (∀ Δ ∈ σ, ∀ Δ' ∈ σ', φ Δ.1 = Δ'.1 → s' Δ' = s Δ) → f' s' = f s) :
    term univ.toList σ' f' 0 = term univ.toList σ f 0 := by
  have hR0 : 0 < R := one_pos.trans hR
  have hm : ∀ Δ : σ, φ Δ.1.1 ∈ paramCubes σ' := fun Δ ↦ hσσ ▸ mem_image_of_mem φ (mem_paramCubes.2 ⟨Δ.1.2, Δ.2⟩)
  let e : σ ≃ σ' := Equiv.ofBijective (fun Δ ↦ ⟨⟨φ Δ.1.1, (mem_paramCubes.1 (hm Δ)).choose⟩, (mem_paramCubes.1 (hm Δ)).choose_spec⟩)
    ⟨fun Δ₁ Δ₂ he ↦ Subtype.ext (Subtype.ext (h.inj (hσ (mem_paramCubes.2 ⟨Δ₁.1.2, Δ₁.2⟩)) (hσ (mem_paramCubes.2 ⟨Δ₂.1.2, Δ₂.2⟩))
      (congrArg (fun x : σ' ↦ x.1.1) he))), fun Δ' ↦ by
      have h1 : Δ'.1.1 ∈ (paramCubes σ).image φ := hσσ ▸ mem_paramCubes.2 ⟨Δ'.1.2, Δ'.2⟩
      obtain ⟨q, hq, hqe⟩ := Finset.mem_image.1 h1
      obtain ⟨hq0, hqσ⟩ := mem_paramCubes.1 hq
      exact ⟨⟨⟨q, hq0⟩, hqσ⟩, Subtype.ext (Subtype.ext hqe)⟩⟩
  have he : ∀ Δ, (e Δ).1.1 = φ Δ.1.1 := fun _ ↦ rfl
  have hext : ∀ {α : Type _} [Fintype α] [DecidableEq α] (τ : Finset α) (s : α → ℂ), (∀ Δ ∉ τ, s Δ = 0) → extendSig τ (restrSig τ s) = s :=
    fun τ s hs ↦ by
      funext Δ
      by_cases hΔ : Δ ∈ τ
      · exact (extendSig_apply τ _ ⟨Δ, hΔ⟩).trans (restrSig_apply τ s ⟨Δ, hΔ⟩)
      · rw [hs Δ hΔ]; exact dite_eq_right hΔ
  have han : ∀ v ∈ openPoly (κ := σ) R, AnalyticAt ℂ (f ∘ extendSig σ) v := fun v hv ↦
    AnalyticAt.comp (hf _ (GridMaps.norm_extendSig_lt σ hR0 hv)) (GridMaps.extendSig_analyticAt σ v)
  have han' : ∀ v ∈ openPoly (κ := σ') R, AnalyticAt ℂ (f' ∘ extendSig σ') v := fun v hv ↦
    AnalyticAt.comp (hf' _ (GridMaps.norm_extendSig_lt σ' hR0 hv)) (GridMaps.extendSig_analyticAt σ' v)
  have h1 : term univ.toList σ f 0 = term univ.toList σ ((f ∘ extendSig σ) ∘ restrSig σ) 0 :=
    term_congr_on _ σ hR hf (fun p hp ↦ AnalyticAt.comp (han _ fun i ↦ hp i.1) ((restrSig σ).analyticAt p))
      fun p _ hp0 ↦ (congrArg f (hext σ p hp0)).symm
  have h2 : term univ.toList σ' f' 0 = term univ.toList σ' ((f' ∘ extendSig σ') ∘ restrSig σ') 0 :=
    term_congr_on _ σ' hR hf' (fun p hp ↦ AnalyticAt.comp (han' _ fun i ↦ hp i.1) ((restrSig σ').analyticAt p))
      fun p _ hp0 ↦ (congrArg f' (hext σ' p hp0)).symm
  rw [h1, h2]
  refine term_transport hR σ σ' e (nodup_toList _) (fun i ↦ mem_toList.2 (mem_univ i)) (nodup_toList _)
    (fun i ↦ mem_toList.2 (mem_univ i)) han han' fun v hv ↦ ?_
  refine hrel _ _ (GridMaps.norm_extendSig_lt σ hR0 hv) (GridMaps.norm_extendSig_lt σ' hR0 fun i ↦ hv _) (fun Δ hΔ ↦ dite_eq_right hΔ) (fun Δ hΔ ↦ dite_eq_right hΔ) fun Δ hΔ Δ' hΔ' hφ ↦ ?_
  refine (extendSig_apply σ' _ ⟨Δ', hΔ'⟩).trans (Eq.trans (congrArg v ?_) (extendSig_apply σ v ⟨Δ, hΔ⟩).symm)
  exact (Equiv.symm_apply_eq e).2 (Subtype.ext (Subtype.ext hφ.symm))

open Classical in
/-- **The part of one constituent**: the terms of the sets `σ` with `Y` among the unions `Ȳ(𝔠, σ)`, and those of the image. -/
theorem rangedPart_image [CompleteSpace E] (h : CubeMap φ D) (hR : 1 < R) (hY : Y ⊆ D) {Y₀ Yn τ₀ : Finset g.Idx} {τ₀' : Finset g'.Idx}
    {P : g.Idx → ℕ} {P' : g'.Idx → ℕ} (h𝒜 : ∀ q ∈ D, φ q ∈ 𝒜' ↔ q ∈ 𝒜) (hY₀ : Y₀ ⊆ D) (hYn : Yn ⊆ D)
    (hτ₀ : ∀ q ∈ D, φ q ∈ τ₀' ↔ q ∈ τ₀) (hP : ∀ q ∈ Yn, P' (φ q) = P q) {f : ({Δ // Δ ∈ τ₀} → ℂ) → E} {f' : ({Δ // Δ ∈ τ₀'} → ℂ) → E}
    (hf : ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ f s) (hf' : ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ f' s)
    (hrel : ∀ s s', (∀ Δ, ‖s Δ‖ < R) → (∀ Δ, ‖s' Δ‖ < R) → (∀ Δ, Δ.1 ∉ Y → s Δ = 0) →
      (∀ Δ, Δ.1 ∉ Y.image φ → s' Δ = 0) → (∀ Δ Δ', Δ.1 ∈ Y → φ Δ.1 = Δ'.1 → s' Δ' = s Δ) → f' s' = f s) :
    ∑ σ : Finset {Δ // Δ ∈ τ₀} with IsEffective 𝒜 Y₀ Yn σ ∧ Y ∈ rangedHulls Y₀ Yn P σ,
        (#(rangedHulls Y₀ Yn P σ) : ℂ)⁻¹ • term univ.toList σ f 0 =
      ∑ σ' : Finset {Δ // Δ ∈ τ₀'} with IsEffective 𝒜' (Y₀.image φ) (Yn.image φ) σ' ∧
          Y.image φ ∈ rangedHulls (Y₀.image φ) (Yn.image φ) P' σ',
        (#(rangedHulls (Y₀.image φ) (Yn.image φ) P' σ') : ℂ)⁻¹ • term univ.toList σ' f' 0 := by
  -- the image of a set of parameters
  let i : Finset {Δ // Δ ∈ τ₀} → Finset {Δ // Δ ∈ τ₀'} := fun σ ↦ univ.filter fun Δ ↦ Δ.1 ∈ (paramCubes σ).image φ
  have hi : ∀ σ : Finset {Δ // Δ ∈ τ₀}, paramCubes σ ⊆ Y → paramCubes (i σ) = (paramCubes σ).image φ := fun σ hσ ↦ by
    ext q'
    refine mem_paramCubes.trans ⟨fun ⟨_, hq⟩ ↦ (mem_filter.1 hq).2, fun hq' ↦ ?_⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hq'
    exact ⟨(hτ₀ q (hY (hσ hq))).2 (mem_paramCubes.1 hq).choose, mem_filter.2 ⟨mem_univ _, hq'⟩⟩
  have hsub : ∀ σ : Finset {Δ // Δ ∈ τ₀}, Y ∈ rangedHulls Y₀ Yn P σ → paramCubes σ ⊆ Y := fun σ hσ ↦
    paramCubes_subset_of_mem_rangedHulls hσ
  refine sum_nbij i (fun σ hσ ↦ ?_) (fun σ₁ h₁ σ₂ h₂ he ↦ ?_) (fun σ' hσ' ↦ ?_) fun σ hσ ↦ ?_
  · obtain ⟨-, he, hh⟩ := mem_filter.1 hσ
    have h1 := hsub σ hh
    exact mem_filter.2 ⟨mem_univ _, (h.isEffective_image hY₀ hYn (h1.trans hY) (hi σ h1) h𝒜).2 he,
      (h.image_mem_rangedHulls_iff hY hY₀ hYn (h1.trans hY) (hi σ h1) hP).2 hh⟩
  · have h1 := hsub σ₁ (mem_filter.1 h₁).2.2
    have h2 := hsub σ₂ (mem_filter.1 h₂).2.2
    exact map_injective _ ((h.image_inj (h1.trans hY) (h2.trans hY)).1 ((hi σ₁ h1).symm.trans ((congrArg paramCubes he).trans (hi σ₂ h2))))
  · obtain ⟨-, he, hh⟩ := mem_filter.1 hσ'
    obtain ⟨B, hB, hBe⟩ := subset_image_iff.1 (paramCubes_subset_of_mem_rangedHulls hh)
    have hBY : B ⊆ Y := coe_subset.1 hB
    have hBτ : ∀ q ∈ B, q ∈ τ₀ := fun q hq ↦
      (hτ₀ q (hY (hBY hq))).1 (mem_paramCubes.1 (hBe ▸ mem_image_of_mem φ hq)).choose
    have hBσ : paramCubes (univ.filter fun Δ : {Δ // Δ ∈ τ₀} ↦ Δ.1 ∈ B) = B := by
      ext q
      exact mem_paramCubes.trans ⟨fun ⟨_, hq⟩ ↦ (mem_filter.1 hq).2, fun hq ↦ ⟨hBτ q hq, mem_filter.2 ⟨mem_univ _, hq⟩⟩⟩
    have h1 : paramCubes (univ.filter fun Δ : {Δ // Δ ∈ τ₀} ↦ Δ.1 ∈ B) ⊆ Y := hBσ.symm ▸ hBY
    have h2 : paramCubes σ' = (paramCubes (univ.filter fun Δ : {Δ // Δ ∈ τ₀} ↦ Δ.1 ∈ B)).image φ := by rw [hBσ, hBe]
    exact ⟨_, mem_coe.2 (mem_filter.2 ⟨mem_univ _, (h.isEffective_image hY₀ hYn (h1.trans hY) h2 h𝒜).1 he,
      (h.image_mem_rangedHulls_iff hY hY₀ hYn (h1.trans hY) h2 hP).1 hh⟩), map_injective _ ((hi _ h1).trans h2.symm)⟩
  · obtain ⟨-, -, hh⟩ := mem_filter.1 hσ
    have h1 := hsub σ hh
    rw [h.card_rangedHulls_image hY₀ hYn (h1.trans hY) (hi σ h1) hP]
    refine congrArg _ (h.term_image hR (h1.trans hY) (hi σ h1) hf hf' fun s s' hs hs' h0 h0' hss ↦ ?_).symm
    refine hrel s s' hs hs' (fun Δ hΔ ↦ h0 Δ fun hm ↦ hΔ (h1 (mem_paramCubes.2 ⟨Δ.2, hm⟩))) (fun Δ hΔ ↦ h0' Δ fun hm ↦ hΔ ?_)
      fun Δ Δ' hΔ hφ ↦ ?_
    · exact image_subset_image h1 (hi σ h1 ▸ mem_paramCubes.2 ⟨Δ.2, hm⟩)
    · by_cases hm : Δ ∈ σ
      · exact hss Δ hm Δ' (mem_filter.2 ⟨mem_univ _, hφ ▸ mem_image_of_mem φ (mem_paramCubes.2 ⟨Δ.2, hm⟩)⟩) hφ
      · rw [h0 Δ hm]
        refine h0' Δ' fun hm' ↦ hm ?_
        have h3 := (h.mem_image (h1.trans hY) (hY hΔ)).1 (hφ.symm ▸ (mem_filter.1 hm').2)
        exact (mem_paramCubes.1 h3).choose_spec

open Classical in
/-- **The potentials of `Y` and of its image agree** (see the module documentation). The constituents `c` with `Y_𝔠 ⊆ Y` correspond
to those of the second family with centres in the image of `Y`; their sets are carried, and their functions agree at corresponding
parameters which vanish outside `Y`. -/
theorem rangedPotential_transport [CompleteSpace E] (h : CubeMap φ D) (hR : 1 < R) (hY : Y ⊆ D) (e : ι → ι')
    (hT : ∀ c ∈ T, Yc c ⊆ Y → e c ∈ T') (hinj : ∀ c ∈ T, Yc c ⊆ Y → ∀ d ∈ T, Yc d ⊆ Y → e c = e d → c = d)
    (hsurj : ∀ c' ∈ T', Yc' c' ⊆ Y.image φ → ∃ c ∈ T, Yc c ⊆ Y ∧ e c = c')
    (h𝒜 : ∀ q ∈ D, φ q ∈ 𝒜' ↔ q ∈ 𝒜) (hYc : ∀ c ∈ T, Yc c ⊆ Y → Yc' (e c) = (Yc c).image φ)
    (hYn : ∀ c ∈ T, Yc c ⊆ Y → Yn c ⊆ D ∧ Yn' (e c) = (Yn c).image φ)
    (hσ₀ : ∀ c ∈ T, Yc c ⊆ Y → ∀ q ∈ D, φ q ∈ σ₀' (e c) ↔ q ∈ σ₀ c)
    (hP : ∀ c ∈ T, Yc c ⊆ Y → ∀ q ∈ Yn c, P' (e c) (φ q) = P c q)
    (hf : ∀ c ∈ T, Yc c ⊆ Y → ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ (f c) s)
    (hf' : ∀ c ∈ T, Yc c ⊆ Y → ∀ s, (∀ Δ, ‖s Δ‖ < R) → AnalyticAt ℂ (f' (e c)) s)
    (hrel : ∀ c ∈ T, Yc c ⊆ Y → ∀ s s', (∀ Δ, ‖s Δ‖ < R) → (∀ Δ, ‖s' Δ‖ < R) → (∀ Δ, Δ.1 ∉ Y → s Δ = 0) →
      (∀ Δ, Δ.1 ∉ Y.image φ → s' Δ = 0) → (∀ Δ Δ', Δ.1 ∈ Y → φ Δ.1 = Δ'.1 → s' Δ' = s Δ) → f' (e c) s' = f c s) :
    rangedPotential T' 𝒜' Yc' Yn' σ₀' P' f' (Y.image φ) = rangedPotential T 𝒜 Yc Yn σ₀ P f Y := by
  unfold rangedPotential
  rw [← sum_filter_of_ne (s := T) (p := fun c ↦ Yc c ⊆ Y), ← sum_filter_of_ne (s := T') (p := fun c' ↦ Yc' c' ⊆ Y.image φ)]
  · refine (sum_nbij e (fun c hc ↦ ?_) (fun c hc d hd he ↦ ?_) (fun c' hc' ↦ ?_) fun c hc ↦ ?_).symm
    · obtain ⟨hc, hcY⟩ := mem_filter.1 hc
      exact mem_filter.2 ⟨hT c hc hcY, hYc c hc hcY ▸ image_subset_image hcY⟩
    · obtain ⟨hc, hcY⟩ := mem_filter.1 hc
      obtain ⟨hd, hdY⟩ := mem_filter.1 hd
      exact hinj c hc hcY d hd hdY he
    · obtain ⟨hc', hcY⟩ := mem_filter.1 hc'
      obtain ⟨c, hc, hcY, he⟩ := hsurj c' hc' hcY
      exact ⟨c, mem_coe.2 (mem_filter.2 ⟨hc, hcY⟩), he⟩
    · obtain ⟨hc, hcY⟩ := mem_filter.1 hc
      rw [hYc c hc hcY, (hYn c hc hcY).2]
      exact rangedPart_image h hR hY h𝒜 (hcY.trans hY) (hYn c hc hcY).1 (hσ₀ c hc hcY) (hP c hc hcY) (hf c hc hcY) (hf' c hc hcY)
        (hrel c hc hcY)
  · intro c' _ hne
    by_contra hn
    exact hne (sum_eq_zero fun σ hσ ↦ absurd (subset_of_mem_rangedHulls (mem_filter.1 hσ).2.2) hn)
  · intro c _ hne
    by_contra hn
    exact hne (sum_eq_zero fun σ hσ ↦ absurd (subset_of_mem_rangedHulls (mem_filter.1 hσ).2.2) hn)

end Potential

end CoreLean.WilsonLoop

end
