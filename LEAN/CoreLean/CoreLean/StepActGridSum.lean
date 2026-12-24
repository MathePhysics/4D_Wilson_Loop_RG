module

public import CoreLean.GridIdxIso
public import CoreLean.StepActTerm
public import CoreLean.StepActSum

@[expose] public section

/-! # The pairs `(𝐃, P)` of an activity under a grid map

BALABAN_CORE.tex, proof of `prop:activity-locality`, step "The expansion": the cubes of `π_n` and `π_{n+1}` in a polymer `Z`,
the domains, the bonds of `S_0(Z_0)`, and the operation `Z_0 ↦ Z'_0` correspond to those of the image `Z'`; so the pairs
`(𝐃, P)` of the activities of `Z` and `Z'` correspond, with their unions `Z_0(𝐃, P)`, and the terms `𝖥(Z_0; A)` agree.
* `SumCorr`: the cubes, the bonds (through the relation `Rel`), and the domains which meet `Λ`, `Λ'`; it is symmetric (`SumCorr.symm`);
* `SumCorr.coarse_map`, `Z0_map`, `S₀_map`, `pairs_fwd`, `sum_pairs`: the sums over the pairs agree;
* `TermCorr`: the cut-offs, the potentials, and the marked factors; `TermCorr.actTerm_map`: the terms of a pair agree. -/

open Set MeasureTheory
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- **Two products over finite sets whose elements correspond through a relation.** -/
@[to_additive /-- **Two sums over finite sets whose elements correspond through a relation.** -/]
lemma prod_rel {α β M : Type*} [CommMonoid M] {s : Finset α} {t : Finset β} {R : α → β → Prop}
    (h₁ : ∀ a ∈ s, ∃ b ∈ t, R a b) (h₂ : ∀ b ∈ t, ∃ a ∈ s, R a b) (u : ∀ a b c, R a b → R a c → b = c)
    (u' : ∀ a b c, R a c → R b c → a = b) {f : α → M} {g : β → M} (h : ∀ a ∈ s, ∀ b ∈ t, R a b → f a = g b) :
    ∏ a ∈ s, f a = ∏ b ∈ t, g b :=
  Finset.prod_bij (fun a ha => (h₁ a ha).choose) (fun a ha => (h₁ a ha).choose_spec.1)
    (fun a ha b hb e => u' a b _ (h₁ a ha).choose_spec.2 (e ▸ (h₁ b hb).choose_spec.2))
    (fun b hb => by
      obtain ⟨a, ha, hab⟩ := h₂ b hb
      exact ⟨a, ha, u a _ _ (h₁ a ha).choose_spec.2 hab⟩)
    fun a ha => h a ha _ (h₁ a ha).choose_spec.1 (h₁ a ha).choose_spec.2

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex PartitionUnity MultiscaleAverages RetainedSmallField ActStep RetainedGauge Contracted
  Contracted.Grid

variable {N : ℕ} [NeZero N]

/-- Two cubes with a common point touch, for a torus with any description of its period. -/
lemma touch_of_point (g : Grid) {p : ℝ} (hp : g.s * g.N = p) {c c' : g.Idx} {x : Tor p}
    (hx : x ∈ cell g.a (fun ν => ((g.a * ((c ν).val : ℝ) : ℝ) : AddCircle p)))
    (hx' : x ∈ cell g.a (fun ν => ((g.a * ((c' ν).val : ℝ) : ℝ) : AddCircle p))) : Touch c c' := by
  subst hp
  exact touch_iff_inter.2 ⟨x, hx, hx'⟩

/-- The point `y` of `T^{(n)}` lies in the cube `c` of `π_n`. -/
abbrev InC (S : SeqDom) (n : ℕ) (y : Site (nn (hS S) S.mT S.k n)) (c : (scaleGrid S n).Idx) : Prop :=
  levelPoint S n y ∈ cell (gridSide S (S.L ^ S.mM) n) (gctr S n c)

lemma mem_gset_iff {S : SeqDom} {n : ℕ} {y : Site (nn (hS S) S.mT S.k n)} {Y : Finset (scaleGrid S n).Idx} :
    levelPoint S n y ∈ gset S n Y ↔ ∃ c ∈ Y, InC S n y c := by
  unfold gset
  simp only [mem_iUnion, exists_prop]

section Corr

variable {G : GaugeGroup N} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k} {hj' : n + 1 ≤ S'.k}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Λ' : Finset (scaleGrid S' (n + 1)).Idx} {Sb : Set (Bd S n)} {Sb' : Set (Bd S' n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm Gm' : Type*} {κ E₀ εV t : ℝ} {d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t} {d' : FluctData G S' n Λ' Sb' 𝓛 𝔸 Gm' κ E₀ εV t}
  {𝔊₁ : Finset Gm} {𝔊₂ : Finset Gm'} {φ : (scaleGrid S n).Idx → (scaleGrid S' n).Idx}
  {ψ : (scaleGrid S' n).Idx → (scaleGrid S n).Idx} {φ₁ : (scaleGrid S (n + 1)).Idx → (scaleGrid S' (n + 1)).Idx}
  {ψ₁ : (scaleGrid S' (n + 1)).Idx → (scaleGrid S (n + 1)).Idx} {Z : Finset (scaleGrid S (n + 1)).Idx}
  {Z' : Finset (scaleGrid S' (n + 1)).Idx} {Rel : Bd S n → Bd S' n → Prop}

/-- **Corresponding sets of the sums which define the activities of `Z` and `Z'`**: the maps of the cubes of `π_n` in `Z`
and of `π_{n+1}`, the relation `Rel` of the bonds, the domains, and the sets of the marked factors. -/
structure SumCorr (hj : n + 1 ≤ S.k) (hj' : n + 1 ≤ S'.k) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
    (d' : FluctData G S' n Λ' Sb' 𝓛 𝔸 Gm' κ E₀ εV t) (𝔊₁ : Finset Gm) (𝔊₂ : Finset Gm')
    (φ : (scaleGrid S n).Idx → (scaleGrid S' n).Idx) (ψ : (scaleGrid S' n).Idx → (scaleGrid S n).Idx)
    (φ₁ : (scaleGrid S (n + 1)).Idx → (scaleGrid S' (n + 1)).Idx) (ψ₁ : (scaleGrid S' (n + 1)).Idx → (scaleGrid S (n + 1)).Idx)
    (Z : Finset (scaleGrid S (n + 1)).Idx) (Z' : Finset (scaleGrid S' (n + 1)).Idx) (Rel : Bd S n → Bd S' n → Prop) : Prop where
  iso : IdxIso (scaleGrid S n) (scaleGrid S' n) φ ψ (fineSet hj Z) (fineSet hj' Z')
  iso₁ : IdxIso (scaleGrid S (n + 1)) (scaleGrid S' (n + 1)) φ₁ ψ₁ Z Z'
  Kφ : ∀ c ∈ fineSet hj Z, K (scaleCells_succ S' hj') (φ c) = φ₁ (K (scaleCells_succ S hj) c)
  uniq : ∀ b b' c', Rel b b' → Rel b c' → b' = c'
  uniq' : ∀ b c b', Rel b b' → Rel c b' → b = c
  ex : ∀ Y, coarseSet S hj Y ⊆ Z → ∀ b ∈ S₀ S n Sb Y, ∃ b', Rel b b'
  ex' : ∀ Y', coarseSet S' hj' Y' ⊆ Z' → ∀ b' ∈ S₀ S' n Sb' Y', ∃ b, Rel b b'
  relS : ∀ b b', Rel b b' → (b' ∈ Sb' ↔ b ∈ Sb)
  cell₁ : ∀ b b', Rel b b' → ∀ c ∈ fineSet hj Z, (InC S' n b'.2 (φ c) ↔ InC S n b.2 c)
  cell₂ : ∀ b b', Rel b b' → ∀ c ∈ fineSet hj Z, (InC S' n (b'.2 + unit _ b'.1) (φ c) ↔ InC S n (b.2 + unit _ b.1) c)
  dom : ∀ Y ⊆ fineSet hj Z, (Meets Λ' (Y.image φ) ↔ Meets Λ Y)
  sub : 𝔊₁.biUnion d.D ⊆ fineSet hj Z
  marks : 𝔊₂.biUnion d'.D = (𝔊₁.biUnion d.D).image φ

/-- `Z_0^{∼3}` lies in the cubes of `Z` if `Z'_0 ⊆ Z`. -/
lemma tilde3_sub {Y : Finset (scaleGrid S n).Idx} (h : coarseSet S hj Y ⊆ Z) : tilde (tilde (tilde Y)) ⊆ fineSet hj Z :=
  fun _ hc => Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_image_of_mem _ hc)⟩

lemma coarseSet_mono {Y Y' : Finset (scaleGrid S n).Idx} (h : Y ⊆ Y') : coarseSet S hj Y ⊆ coarseSet S hj Y' :=
  prime_mono (tilde_mono (tilde_mono h))

namespace SumCorr

/-- **The correspondence is symmetric.** -/
theorem symm (H : SumCorr hj hj' d d' 𝔊₁ 𝔊₂ φ ψ φ₁ ψ₁ Z Z' Rel) :
    SumCorr hj' hj d' d 𝔊₂ 𝔊₁ ψ φ ψ₁ φ₁ Z' Z fun b' b => Rel b b' where
  iso := H.iso.symm
  iso₁ := H.iso₁.symm
  Kφ := fun c' hc' => by
    have hc := H.iso.maps' c' hc'
    have h1 := H.Kφ _ hc
    rw [H.iso.ri c' hc'] at h1
    rw [h1]
    exact (H.iso₁.li _ (Finset.mem_filter.1 hc).2).symm
  uniq := fun b' b c h h' => H.uniq' b c b' h h'
  uniq' := fun b' c' b h h' => H.uniq b b' c' h h'
  ex := H.ex'
  ex' := H.ex
  relS := fun b' b h => (H.relS b b' h).symm
  cell₁ := fun b' b h c' hc' => by
    have h1 := H.cell₁ b b' h _ (H.iso.maps' c' hc')
    rw [H.iso.ri c' hc'] at h1
    exact h1.symm
  cell₂ := fun b' b h c' hc' => by
    have h1 := H.cell₂ b b' h _ (H.iso.maps' c' hc')
    rw [H.iso.ri c' hc'] at h1
    exact h1.symm
  dom := fun Y' hY' => by
    have h1 := H.dom _ (H.iso.symm.image_sub hY')
    rw [H.iso.symm.image_image hY'] at h1
    exact h1.symm
  sub := by rw [H.marks]; exact H.iso.image_sub H.sub
  marks := by rw [H.marks]; exact (H.iso.image_image H.sub).symm

variable (H : SumCorr hj hj' d d' 𝔊₁ 𝔊₂ φ ψ φ₁ ψ₁ Z Z' Rel)

include H

/-- **The operation `Z_0 ↦ Z'_0` is carried.** -/
theorem coarse_map {Y : Finset (scaleGrid S n).Idx} (h : coarseSet S hj Y ⊆ Z) :
    coarseSet S' hj' (Y.image φ) = (coarseSet S hj Y).image φ₁ := by
  have h3 := tilde3_sub (hj := hj) h
  unfold coarseSet prime
  rw [H.iso.tilde_image ((subset_tilde _).trans ((subset_tilde _).trans h3)), H.iso.tilde_image ((subset_tilde _).trans h3),
    H.iso.tilde_image h3]
  exact Finset.image_image.trans ((Finset.image_congr fun c hc => H.Kφ c (h3 hc)).trans Finset.image_image.symm)

lemma coarse_sub {Y : Finset (scaleGrid S n).Idx} (h : coarseSet S hj Y ⊆ Z) : coarseSet S' hj' (Y.image φ) ⊆ Z' := by
  rw [H.coarse_map h]; exact H.iso₁.image_sub h

/-- **The sets `S_0(Y)` correspond.** -/
theorem S₀_map {Y : Finset (scaleGrid S n).Idx} (hY : Y ⊆ fineSet hj Z) {b : Bd S n} {b' : Bd S' n} (h : Rel b b') :
    b' ∈ S₀ S' n Sb' (Y.image φ) ↔ b ∈ S₀ S n Sb Y := by
  have key : ∀ (y : Site (nn (hS S) S.mT S.k n)) (y' : Site (nn (hS S') S'.mT S'.k n)),
      (∀ c ∈ fineSet hj Z, (InC S' n y' (φ c) ↔ InC S n y c)) →
        (levelPoint S' n y' ∈ gset S' n (Y.image φ) ↔ levelPoint S n y ∈ gset S n Y) := fun y y' hy => by
    rw [mem_gset_iff, mem_gset_iff]
    constructor
    · rintro ⟨c', hc', h1⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
      exact ⟨c, hc, (hy c (hY hc)).1 h1⟩
    · rintro ⟨c, hc, h1⟩
      exact ⟨φ c, Finset.mem_image_of_mem _ hc, (hy c (hY hc)).2 h1⟩
  exact and_congr (H.relS b b' h) (and_congr (key _ _ (H.cell₁ b b' h)) (key _ _ (H.cell₂ b b' h)))

/-- The bonds of `S_0(Y)` have images in `S_0'(τY)`. -/
lemma total {Y : Finset (scaleGrid S n).Idx} (h : coarseSet S hj Y ⊆ Z) {b : Bd S n} (hb : b ∈ S₀ S n Sb Y) :
    ∃ b' ∈ S₀ S' n Sb' (Y.image φ), Rel b b' := by
  obtain ⟨b', hb'⟩ := H.ex Y h b hb
  exact ⟨b', (H.S₀_map (subset_fineSet hj h) hb').2 hb, hb'⟩

lemma total' {Y : Finset (scaleGrid S n).Idx} (h : coarseSet S hj Y ⊆ Z) {b' : Bd S' n} (hb : b' ∈ S₀ S' n Sb' (Y.image φ)) :
    ∃ b ∈ S₀ S n Sb Y, Rel b b' := by
  obtain ⟨b, hb'⟩ := H.ex' _ (H.coarse_sub h) b' hb
  exact ⟨b, (H.S₀_map (subset_fineSet hj h) hb').1 hb, hb'⟩

/-- `Y_0(𝐃)` is carried. -/
lemma Y0_map (D : Finset (Finset (scaleGrid S n).Idx)) :
    d'.Y0 𝔊₂ (D.image (Finset.image φ)) = (d.Y0 𝔊₁ D).image φ := by
  unfold FluctData.Y0
  rw [Finset.image_union, H.marks]
  congr 1
  ext c'
  simp only [Finset.mem_biUnion, Finset.mem_image, id]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, hc⟩
    obtain ⟨c, hcY, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨c, ⟨Y, hY, hcY⟩, rfl⟩
  · rintro ⟨c, ⟨Y, hY, hc⟩, rfl⟩
    exact ⟨_, ⟨Y, hY, rfl⟩, Finset.mem_image_of_mem _ hc⟩

/-- **`Z_0(𝐃, P)` is carried.** -/
theorem Z0_map {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)} {P' : Finset (Bd S' n)}
    (hsub : coarseSet S hj (d.Z0 𝔊₁ D P) ⊆ Z) (h₁ : ∀ b ∈ P, ∃ b' ∈ P', Rel b b') (h₂ : ∀ b' ∈ P', ∃ b ∈ P, Rel b b') :
    d'.Z0 𝔊₂ (D.image (Finset.image φ)) P' = (d.Z0 𝔊₁ D P).image φ := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  have hn' : n ≤ S'.k := Nat.le_of_succ_le hj'
  have h3 := tilde3_sub (hj := hj) hsub
  have h1 : tilde (d.Z0 𝔊₁ D P) ⊆ fineSet hj Z := ((subset_tilde _).trans (subset_tilde _)).trans h3
  have h0 : d.Z0 𝔊₁ D P ⊆ fineSet hj Z := (subset_tilde _).trans h1
  -- a cube with an end of an image bond
  have key : ∀ (y : Site (nn (hS S) S.mT S.k n)) (y' : Site (nn (hS S') S'.mT S'.k n)),
      (∀ c ∈ fineSet hj Z, (InC S' n y' (φ c) ↔ InC S n y c)) → (∀ c, InC S n y c → c ∈ d.Z0 𝔊₁ D P) →
        ∀ c', InC S' n y' c' → c' ∈ (d.Z0 𝔊₁ D P).image φ := fun y y' hy hin c' hc' => by
    obtain ⟨c, hc⟩ := cubesAt_nonempty (S := S) hn (levelPoint S n y)
    have h4 : InC S n y c := (Finset.mem_filter.1 hc).2
    have h5 := hin c h4
    have h6 : Touch (φ c) c' := touch_of_point (scaleGrid S' n) (scaleGrid_period S' hn') ((hy c (h0 h5)).2 h4) hc'
    have h7 : c' ∈ tilde ((d.Z0 𝔊₁ D P).image φ) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, φ c, Finset.mem_image_of_mem _ h5, h6⟩
    rw [H.iso.tilde_image h1] at h7
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 h7
    exact Finset.mem_image_of_mem _ (hin e ((hy e (h1 he)).1 hc'))
  ext c'
  constructor
  · intro hc'
    rcases Finset.mem_union.1 hc' with h4 | h4
    · rw [H.Y0_map D] at h4
      exact Finset.image_subset_image Finset.subset_union_left h4
    · obtain ⟨-, b', hb', h5⟩ := Finset.mem_filter.1 h4
      obtain ⟨b, hb, hbb⟩ := h₂ b' hb'
      rcases h5 with h5 | h5
      · exact key _ _ (H.cell₁ b b' hbb) (fun c hc => Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inl hc⟩)) c' h5
      · exact key _ _ (H.cell₂ b b' hbb) (fun c hc => Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr hc⟩)) c' h5
  · intro hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hc'
    rcases Finset.mem_union.1 hc with h4 | h4
    · refine Finset.mem_union_left _ ?_
      rw [H.Y0_map D]
      exact Finset.mem_image_of_mem _ h4
    · obtain ⟨-, b, hb, h5⟩ := Finset.mem_filter.1 h4
      obtain ⟨b', hb', hbb⟩ := h₁ b hb
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b', hb',
        h5.imp (H.cell₁ b b' hbb c (h0 hc)).2 (H.cell₂ b b' hbb c (h0 hc)).2⟩)

omit H in
/-- The pairs `p = (𝐃, P)` and `p' = (𝐃', P')` correspond. -/
def PRel (hj : n + 1 ≤ S.k) (Z : Finset (scaleGrid S (n + 1)).Idx) (φ : (scaleGrid S n).Idx → (scaleGrid S' n).Idx)
    (Rel : Bd S n → Bd S' n → Prop) (p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n))
    (p' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)) : Prop :=
  (∀ Y ∈ p.1, Y ⊆ fineSet hj Z) ∧ p'.1 = p.1.image (Finset.image φ) ∧ (∀ b ∈ p.2, ∃ b' ∈ p'.2, Rel b b') ∧
    ∀ b' ∈ p'.2, ∃ b ∈ p.2, Rel b b'

lemma dom_back {D : Finset (Finset (scaleGrid S n).Idx)} (hD : ∀ Y ∈ D, Y ⊆ fineSet hj Z) :
    (D.image (Finset.image φ)).image (Finset.image ψ) = D := by
  rw [Finset.image_image]
  exact (Finset.image_congr fun Y hY => H.iso.image_image (hD Y hY)).trans Finset.image_id

lemma prel_symm {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)}
    {p' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)} (h : PRel hj Z φ Rel p p') :
    PRel hj' Z' ψ (fun b' b => Rel b b') p' p := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun Y' hY' => ?_, ?_, h4, h3⟩
  · rw [h2] at hY'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
    exact H.iso.image_sub (h1 Y hY)
  · rw [h2]; exact (H.dom_back h1).symm

lemma prel_uniq {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)}
    {p' q' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)} (h : PRel hj Z φ Rel p p') (h' : PRel hj Z φ Rel p q') :
    p' = q' := by
  have key : ∀ {p' q' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)}, PRel hj Z φ Rel p p' → PRel hj Z φ Rel p q' →
      p'.2 ⊆ q'.2 := fun h h' b' hb' => by
    obtain ⟨b, hb, h1⟩ := h.2.2.2 b' hb'
    obtain ⟨c', hc', h2⟩ := h'.2.2.1 b hb
    rwa [H.uniq b b' c' h1 h2]
  exact Prod.ext (h.2.1.trans h'.2.1.symm) ((key h h').antisymm (key h' h))

/-- **A pair of the activity of `Z` corresponds to a pair of the activity of `Z'`.** -/
theorem pairs_fwd {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} (hp : p ∈ d.pairs hj 𝔊₁ Z) :
    ∃ p' ∈ d'.pairs hj' 𝔊₂ Z', PRel hj Z φ Rel p p' := by
  have hn : n ≤ S.k := Nat.le_of_succ_le hj
  obtain ⟨-, hD, hP, hne, hsub, hcov⟩ := Finset.mem_filter.1 hp
  have h0 : d.Z0 𝔊₁ p.1 p.2 ⊆ fineSet hj Z := subset_fineSet hj hsub
  have hY0 : d.Y0 𝔊₁ p.1 ⊆ fineSet hj Z := Finset.subset_union_left.trans h0
  have hYs : ∀ Y ∈ p.1, Y ⊆ fineSet hj Z := fun Y hY c hc =>
    hY0 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩))
  -- the bonds of `P` lie in `S_0(Z_0)`
  have hPS : ∀ b ∈ p.2, b ∈ S₀ S n Sb (d.Z0 𝔊₁ p.1 p.2) := fun b hb => by
    obtain ⟨c, hc⟩ := cubesAt_nonempty (S := S) hn (levelPoint S n b.2)
    obtain ⟨e, he⟩ := cubesAt_nonempty (S := S) hn (levelPoint S n (b.2 + unit _ b.1))
    exact ⟨(hP b hb).1, mem_gset_iff.2 ⟨c, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb,
      Or.inl (Finset.mem_filter.1 hc).2⟩), (Finset.mem_filter.1 hc).2⟩, mem_gset_iff.2 ⟨e, Finset.mem_union_right _
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr (Finset.mem_filter.1 he).2⟩), (Finset.mem_filter.1 he).2⟩⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Finset (Bd S' n), P' = Finset.univ.filter fun b' => ∃ b ∈ p.2, Rel b b' := ⟨_, rfl⟩
  have h₁ : ∀ b ∈ p.2, ∃ b' ∈ P', Rel b b' := fun b hb => by
    obtain ⟨b', hb'⟩ := H.ex _ hsub b (hPS b hb)
    exact ⟨b', by rw [hP']; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, hb'⟩, hb'⟩
  have h₂ : ∀ b' ∈ P', ∃ b ∈ p.2, Rel b b' := fun b' hb' => by rw [hP'] at hb'; exact (Finset.mem_filter.1 hb').2
  have hZ0 := H.Z0_map hsub h₁ h₂
  refine ⟨(p.1.image (Finset.image φ), P'), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun Y' hY' => ?_, fun b' hb' => ?_, ?_, ?_⟩,
    hYs, rfl, h₁, h₂⟩
  · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hY'
    exact (H.dom Y (hYs Y hY)).2 (hD Y hY)
  · obtain ⟨b, hb, hbb⟩ := h₂ b' hb'
    refine ⟨(H.relS b b' hbb).2 (hP b hb).1, fun h => (hP b hb).2 ?_⟩
    rw [H.Y0_map p.1] at h
    exact (H.S₀_map hY0 hbb).1 h
  · rw [hZ0]; exact hne.image φ
  · rw [hZ0]
    refine ⟨H.coarse_sub hsub, fun C' hC' => ?_⟩
    rw [H.coarse_map hsub]
    obtain ⟨C₁, hC₁, hp'⟩ := hcov _ (H.iso₁.maps' C' hC')
    have h1 := H.iso₁.path_image subset_rfl hp'
    rw [H.iso₁.image_univ, H.iso₁.ri C' hC'] at h1
    exact ⟨φ₁ C₁, Finset.mem_image_of_mem _ hC₁, h1⟩

/-- **The sums over the pairs agree** if the terms of corresponding pairs do. -/
theorem sum_pairs {E : Type*} [AddCommMonoid E] {f : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n) → E}
    {f' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n) → E}
    (h : ∀ p ∈ d.pairs hj 𝔊₁ Z, ∀ p' ∈ d'.pairs hj' 𝔊₂ Z', PRel hj Z φ Rel p p' → f' p' = f p) :
    ∑ p' ∈ d'.pairs hj' 𝔊₂ Z', f' p' = ∑ p ∈ d.pairs hj 𝔊₁ Z, f p := by
  refine (sum_rel (R := PRel hj Z φ Rel) (fun p hp => H.pairs_fwd hp) (fun p' hp' => ?_) (fun _ _ _ => H.prel_uniq)
    (fun p q p' h1 h2 => H.symm.prel_uniq (H.prel_symm h1) (H.prel_symm h2)) fun p hp p' hp' hpp => (h p hp p' hp' hpp).symm).symm
  obtain ⟨p, hp, h1⟩ := H.symm.pairs_fwd hp'
  exact ⟨p, hp, H.symm.prel_symm h1⟩

lemma card_map {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)}
    {p' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)} (h : PRel hj Z φ Rel p p') : p'.2.card = p.2.card := by
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact (sum_rel (R := Rel) h.2.2.1 h.2.2.2 H.uniq H.uniq' fun _ _ _ _ _ => rfl).symm

end SumCorr

/-- **Corresponding data of the terms**: the cut-offs, the potentials, and the marked factors
(`eq:potentials-transported`; `prop:activity-locality`(ii)). -/
structure TermCorr (hj : n + 1 ≤ S.k) (hj' : n + 1 ≤ S'.k) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
    (d' : FluctData G S' n Λ' Sb' 𝓛 𝔸 Gm' κ E₀ εV t) (𝔊₁ : Finset Gm) (𝔊₂ : Finset Gm')
    (φ : (scaleGrid S n).Idx → (scaleGrid S' n).Idx) (ψ : (scaleGrid S' n).Idx → (scaleGrid S n).Idx)
    (φ₁ : (scaleGrid S (n + 1)).Idx → (scaleGrid S' (n + 1)).Idx) (ψ₁ : (scaleGrid S' (n + 1)).Idx → (scaleGrid S (n + 1)).Idx)
    (Z : Finset (scaleGrid S (n + 1)).Idx) (Z' : Finset (scaleGrid S' (n + 1)).Idx) (Rel : Bd S n → Bd S' n → Prop)
    (ν : Gm → Gm') : Prop extends SumCorr hj hj' d d' 𝔊₁ 𝔊₂ φ ψ φ₁ ψ₁ Z Z' Rel where
  hν : Set.InjOn ν 𝔊₁
  h𝔊 : 𝔊₂ = 𝔊₁.image ν
  hD : ∀ g ∈ 𝔊₁, d'.D (ν g) = (d.D g).image φ
  χ : ∀ b b', Rel b b' → b ∈ Sb → d'.χ b' = d.χ b
  V : ∀ Y, Meets Λ Y → coarseSet S hj Y ⊆ Z → ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n Sb Y) t,
    ∀ B' ∈ SmallFd G (S₀ S' n Sb' (Y.image φ)) t, (∀ b b', Rel b b' → B' b'.1 b'.2 = B b.1 b.2) → d'.V (Y.image φ) l B' = d.V Y l B
  X : ∀ g ∈ 𝔊₁, ∀ l ∈ 𝓛, ∀ B ∈ SmallFd G (S₀ S n Sb (d.D g)) t,
    ∀ B' ∈ SmallFd G (S₀ S' n Sb' ((d.D g).image φ)) t, (∀ b b', Rel b b' → B' b'.1 b'.2 = B b.1 b.2) → d'.X (ν g) l B' = d.X g l B

/-- **The terms `𝖥(Z_0; A)` of corresponding pairs agree** at corresponding fields. -/
theorem TermCorr.actTerm_map {ν : Gm → Gm'} (H : TermCorr hj hj' d d' 𝔊₁ 𝔊₂ φ ψ φ₁ ψ₁ Z Z' Rel ν) (ht : 0 < t)
    {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} {p' : Finset (Finset (scaleGrid S' n).Idx) × Finset (Bd S' n)}
    (hp : p ∈ d.pairs hj 𝔊₁ Z) (hpp : SumCorr.PRel hj Z φ Rel p p') {l : Pr} (hl : l ∈ 𝓛) {B : Fd N S n} {B' : Fd N S' n}
    (hB : ∀ μ y, B μ y ∈ G.lie) (hB' : ∀ μ y, B' μ y ∈ G.lie) (hBB : ∀ b b', Rel b b' → B' b'.1 b'.2 = B b.1 b.2) :
    d'.actTerm 𝔊₂ l p'.1 (d'.cutF 𝔊₂ p'.1 p'.2) B' = d.actTerm 𝔊₁ l p.1 (d.cutF 𝔊₁ p.1 p.2) B := by
  obtain ⟨-, hD, hP, -, hsub, -⟩ := Finset.mem_filter.1 hp
  obtain ⟨hYs, hp1, h₁, h₂⟩ := hpp
  have h0 : d.Z0 𝔊₁ p.1 p.2 ⊆ fineSet hj Z := subset_fineSet hj hsub
  have hY0c : coarseSet S hj (d.Y0 𝔊₁ p.1) ⊆ Z := (coarseSet_mono Finset.subset_union_left).trans hsub
  have hY0 : d'.Y0 𝔊₂ p'.1 = (d.Y0 𝔊₁ p.1).image φ := by rw [hp1]; exact H.toSumCorr.Y0_map p.1
  have hYc : ∀ Y ∈ p.1, coarseSet S hj Y ⊆ Z := fun Y hY => by
    have h1 : Y ⊆ d.Y0 𝔊₁ p.1 := fun c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
    have h2 : coarseSet S hj Y ⊆ coarseSet S hj (d.Y0 𝔊₁ p.1) := coarseSet_mono h1
    exact h2.trans hY0c
  have hgc : ∀ g ∈ 𝔊₁, coarseSet S hj (d.D g) ⊆ Z := fun g hg => by
    have h1 : d.D g ⊆ d.Y0 𝔊₁ p.1 := fun c hc => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)
    have h2 : coarseSet S hj (d.D g) ⊆ coarseSet S hj (d.Y0 𝔊₁ p.1) := coarseSet_mono h1
    exact h2.trans hY0c
  by_cases hbig : ∃ b ∈ S₀ S n Sb (d.Y0 𝔊₁ p.1), t ≤ ‖B b.1 b.2‖
  · -- a value above the threshold: both cut-offs vanish
    obtain ⟨b, hb, hbt⟩ := hbig
    obtain ⟨b', hb', hbb⟩ := H.toSumCorr.total hY0c hb
    unfold FluctData.actTerm
    rw [(d.cutF_factor ht le_rfl 𝔊₁ p.1 p.2).zero B hB ⟨b, hb, hbt⟩, (d'.cutF_factor ht le_rfl 𝔊₂ p'.1 p'.2).zero B' hB'
      ⟨b', by rw [hY0]; exact hb', by rw [hBB b b' hbb]; exact hbt⟩, zero_smul, zero_smul]
  · have hs : ∀ b ∈ S₀ S n Sb (d.Y0 𝔊₁ p.1), ‖B b.1 b.2‖ < t := fun b hb => not_le.1 fun h => hbig ⟨b, hb, h⟩
    have hs' : ∀ b' ∈ S₀ S' n Sb' (d'.Y0 𝔊₂ p'.1), ‖B' b'.1 b'.2‖ < t := fun b' hb' => by
      rw [hY0] at hb'
      obtain ⟨b, hb, hbb⟩ := H.toSumCorr.total' hY0c hb'
      rw [hBB b b' hbb]; exact hs b hb
    obtain ⟨a1, a2⟩ := d.small_parts ht 𝔊₁ p.1 hB hs
    obtain ⟨b1, b2⟩ := d'.small_parts ht 𝔊₂ p'.1 hB' hs'
    -- the parts of the fields correspond
    have hcut : ∀ Y, coarseSet S hj Y ⊆ Z → ∀ b b', Rel b b' →
        cut (S₀ S' n Sb' (Y.image φ)) B' b'.1 b'.2 = cut (S₀ S n Sb Y) B b.1 b.2 := fun Y hY b b' hbb =>
      if_congr (H.toSumCorr.S₀_map (subset_fineSet hj hY) hbb) (hBB b b' hbb) rfl
    -- the cut-offs
    have e1 : d'.cutF 𝔊₂ p'.1 p'.2 B' = d.cutF 𝔊₁ p.1 p.2 B := by
      unfold FluctData.cutF
      rw [hY0]
      have e2 := prod_rel (R := Rel) (s := Finset.univ.filter (· ∈ S₀ S n Sb (d.Y0 𝔊₁ p.1)))
        (t := Finset.univ.filter (· ∈ S₀ S' n Sb' ((d.Y0 𝔊₁ p.1).image φ))) (fun b hb => by
          obtain ⟨b', hb', h⟩ := H.toSumCorr.total hY0c (Finset.mem_filter.1 hb).2
          exact ⟨b', Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'⟩, h⟩) (fun b' hb' => by
          obtain ⟨b, hb, h⟩ := H.toSumCorr.total' hY0c (Finset.mem_filter.1 hb').2
          exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, h⟩) H.uniq H.uniq'
        (f := fun b => d.χ b (B b.1 b.2)) (g := fun b' => d'.χ b' (B' b'.1 b'.2)) fun b hb b' _ h => by
          rw [H.χ b b' h (Finset.mem_filter.1 hb).2.1, hBB b b' h]
      have e3 := prod_rel (R := Rel) h₁ h₂ H.uniq H.uniq' (f := fun b => 1 - d.χ b (B b.1 b.2))
        (g := fun b' => 1 - d'.χ b' (B' b'.1 b'.2)) fun b hb b' _ h => by rw [H.χ b b' h (hP b hb).1, hBB b b' h]
      rw [e2, e3]
    -- the potentials
    have e4 : d'.mayer l p'.1 B' = d.mayer l p.1 B := by
      unfold FluctData.mayer
      rw [hp1, Finset.prod_image fun Y hY Y' hY' e => by
        rw [← H.iso.image_image (hYs Y hY), ← H.iso.image_image (hYs Y' hY')]; exact congrArg _ e]
      refine Finset.prod_congr rfl fun Y hY => ?_
      rw [H.V Y (hD Y hY) (hYc Y hY) l hl _ (a1 Y hY) _ (b1 _ (by rw [hp1]; exact Finset.mem_image_of_mem _ hY)) (hcut Y (hYc Y hY))]
    -- the marked factors
    have e5 : ∏ g' ∈ 𝔊₂, d'.X g' l (cut (S₀ S' n Sb' (d'.D g')) B') = ∏ g ∈ 𝔊₁, d.X g l (cut (S₀ S n Sb (d.D g)) B) := by
      rw [H.h𝔊, Finset.prod_image H.hν]
      refine Finset.prod_congr rfl fun g hg => ?_
      have h5 := b2 (ν g) (by rw [H.h𝔊]; exact Finset.mem_image_of_mem _ hg)
      rw [H.hD g hg] at h5 ⊢
      exact H.X g hg l hl _ (a2 g hg) _ h5 (hcut _ (hgc g hg))
    unfold FluctData.actTerm
    rw [e1, e4, e5]

end Corr

end WalkFamilies
end CoreLean
