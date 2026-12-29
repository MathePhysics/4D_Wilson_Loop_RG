module

public import CoreLean.CoverCount
public import CoreLean.CoverPair
public import CoreLean.StepGridCov

/-!
# The covering of a small domain as a grid map

A larger torus `𝕋'` covers a smaller one, `p : 𝕋' → 𝕋` (`Cover.IsCover`).  On a domain `X'` of `𝕋'`
which lies in the image of a cube of a side less than `ℓ_𝕋/2` the covering is a grid map in the
sense of Core `def:grid-maps`(i), with the vector `v = 0`.  Hence what upstream proves for grid maps
(`thm:small-field-step`(ii): corresponding old terms give corresponding new terms) applies to the
covering, and gives the agreement of the terms on small domains (`eq:small-domain-agreement`,
[WL] `lem:infinite-volume`(ii)).  This file proves the statements on `p` which the hypotheses of
that theorem ask.

## Main statements

* `GridMaps.exists_gridMap_of_smallIn`: a map of the fine sites which is the translation by a
  vector of `M a_{n+1} ℤ⁴` on the integer lifts is a grid map on every small union of cubes.
* `Cover.IsCover.exists_gridMap`: the covering is one.
* `Cover.fineSet_cover`: the fine sites of `p(X')` are the images of those of `X'`
  (upstream's `MapsOnto`).
* `Cover.IsCover.isLocDomain_image`: `p` maps the domains of `𝐃_j(𝕋')` to domains of `𝐃_j(𝕋)`.
* `Cover.pairCorr_pullPair`: a pair and its pull-back correspond under `p` (upstream's `PairCorr`).

## Implementation notes

* The lifts of the sites with a margin of half a cell are upstream's `exists_lift_margin`; the
  margin is needed as the box of a `GridMap` is an integer box with `2 · side < N₀`.
* `DomainGrid.GDom.image` is stated for every map which preserves displacements and the lattice of
  the centres.  It projects the chains of walls, so no smallness is needed.
* Core `def:regular-terms`(v) for one torus, the translations, is upstream's `StepGridCov`.

## References

* Core `def:localisation`, `def:grid-maps`(i), `lem:polarisation-covering`,
  `thm:small-field-step`(ii), `eq:small-domain-agreement`.
* [WL] `lem:infinite-volume`(ii).
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex RetainedSmallField RetainedVariational
  RetainedUnit GridMaps Cover DomainGrid MultiscaleAverages

variable {p p' s : ℝ} {S S' : SeqDom} {j n d : ℕ}

/-! ### Domains -/

/-- A closed cell of the torus is the projection of the cube about its centre
(Core `def:localisation`). -/
theorem Lattices.cell_eq_image_projR (hs : 0 ≤ s) (c : Tor p) :
    cell s c = (fun v ↦ c + projR p v) '' {v | ∀ μ, |v μ| ≤ s / 2} := by
  ext z
  constructor
  · intro hz
    choose v hv hn using fun μ ↦ exists_rep ((z - c) μ)
    refine ⟨v, fun μ ↦ ?_, ?_⟩
    · rw [hn]
      exact (norm_le_pi_norm (z - c) μ).trans (mem_cell.mp hz)
    · change c + projR p v = z
      rw [show projR p v = z - c from (funext hv).symm, add_sub_cancel]
  · rintro ⟨v, hv, rfl⟩
    rw [mem_cell, add_sub_cancel_left]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (norm_coe_le _).trans (hv μ)

/-- A map which preserves displacements and the lattice of the centres carries domains to domains
(Core `def:grid-maps`(i)). -/
theorem DomainGrid.GDom.image {X : Set (Tor p)} (hX : GDom p s X) (hs : 0 ≤ s)
    (f : Tor p → Tor p') (hlat : MapsTo f (Lat p s) (Lat p' s))
    (hf : ∀ c v, f (c + projR p v) = f c + projR p' v) : GDom p' s (f '' X) := by
  obtain ⟨C, hC, rfl, hchain⟩ := hX
  refine ⟨f '' C, image_subset_iff.mpr (fun _ hc ↦ hlat (hC hc)), ?_, ?_⟩
  · have hc (c : Tor p) : f '' cell s c = cell s (f c) := by
      rw [cell_eq_image_projR hs, cell_eq_image_projR hs, image_image]
      simp only [hf]
    simp only [image_iUnion, hc, biUnion_image]
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have step (a : Tor p) (μ : Fin 4) :
        f (a + Pi.single μ (s : AddCircle p)) = f a + Pi.single μ (s : AddCircle p') := by
      have e (q : ℝ) : projR q (Pi.single μ s) = Pi.single μ (s : AddCircle q) := by
        funext ν
        by_cases h : ν = μ <;> simp [projR, h]
      simpa only [e] using hf a (Pi.single μ s)
    refine Relation.ReflTransGen.lift f (fun a b hab ↦ ?_) _ _ (hchain x hx y hy)
    obtain ⟨ha, hb, μ, he⟩ := hab
    refine ⟨mem_image_of_mem f ha, mem_image_of_mem f hb, μ, ?_⟩
    exact he.imp (fun e ↦ (congrArg f e).trans (step a μ))
      (fun e ↦ (congrArg f e).trans (step b μ))

/-! ### Grid maps on small unions of cubes -/

/-- **A translation of the lifts is a grid map on a small union of cubes** (Core
`def:grid-maps`(i)): let `X` be a union of cubes of `π_j` in the image of a cube of a side less than
`ℓ/2`, where `ℓ` is at most the period of both tori, and let `f` map the site of `m ∈ ℤ⁴` to that of
`m + v`, with `v` in the lattice of the centres of `π_{n+1}`.  Then `f` on the fine sites of `X` is
a grid map. -/
theorem GridMaps.exists_gridMap_of_smallIn {ℓ : ℝ} (hℓ : ℓ ≤ ellT S.L S.mT)
    (hℓ' : ℓ ≤ ellT S'.L S'.mT) (hη : eta S'.L S'.k = eta S.L S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X)
    (hsm : SmallIn (ellT S.L S.mT) ℓ X)
    (f : Site (SequenceAverages.N0 S) → Site (SequenceAverages.N0 S')) (v : Fin 4 → ℤ)
    (hv : ∀ μ, ((S.L ^ (S.mM + n + 1) : ℕ) : ℤ) ∣ v μ)
    (hf : ∀ m : Fin 4 → ℤ, f (fun μ ↦ (m μ : ZMod (SequenceAverages.N0 S))) =
      fun μ ↦ ((m μ + v μ : ℤ) : ZMod (SequenceAverages.N0 S'))) :
    ∃ τ : GridMap S S' n (fineSet S X), τ.σ = 1 ∧ τ.map = f := by
  obtain ⟨c, s, hs, hsub⟩ := hsm
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hN' := ellT_eq_N (k := S'.k) (m := S'.mT) S'.Lpos (SequenceAverages.N0_eq S')
  rw [hη] at hN'
  have h : ∀ x ∈ fineSet S X, ∀ μ, ∃ m : ℤ, (m : ZMod (SequenceAverages.N0 S)) = x μ ∧
      c μ + eta S.L S.k / 2 ≤ m * eta S.L S.k ∧ m * eta S.L S.k + eta S.L S.k / 2 ≤ c μ + s :=
    fun x hx μ ↦ WalkFamilies.exists_lift_margin S hX (by linarith) hsub hx μ
  choose! m h1 h2 h3 using h
  -- the side of the box in units of the spacing
  obtain ⟨b, rfl⟩ : ∃ b, s = b * eta S.L S.k := ⟨s / eta S.L S.k, (div_mul_cancel₀ _ he.ne').symm⟩
  have hside {K : ℕ} [NeZero K] (hK : ℓ ≤ K * eta S.L S.k) : 2 * ⌊b⌋.toNat < K := by
    have hb : 2 * b < K := lt_of_mul_lt_mul_right (by linarith) he.le
    have hK0 : 0 < K := NeZero.pos K
    by_contra hlt
    have h' : (K : ℤ) ≤ 2 * ⌊b⌋ := by omega
    have h'' : (K : ℝ) ≤ 2 * (⌊b⌋ : ℝ) := by exact_mod_cast h'
    linarith [Int.floor_le b]
  refine ⟨{ map := f
            σ := 1
            isId := false
            id_spec := fun h ↦ Bool.noConfusion h
            lift := m
            v := v
            corner := fun μ ↦ ⌈c μ / eta S.L S.k + 1 / 2⌉
            side := ⌊b⌋.toNat
            lift_spec := fun _ ↦ h1
            lift_box := fun _ x hx μ ↦ ?_
            side_lt := fun _ ↦ ⟨hside (hℓ.trans_eq hN), hside (hℓ'.trans_eq hN')⟩
            v_dvd := fun _ ↦ hv
            map_spec := fun _ x hx μ ↦ ?_ }, rfl, rfl⟩
  · have hc : c μ = c μ / eta S.L S.k * eta S.L S.k := (div_mul_cancel₀ _ he.ne').symm
    have i2 := h2 x hx μ
    have i3 := h3 x hx μ
    rw [hc] at i2 i3
    have j2 : c μ / eta S.L S.k + 1 / 2 ≤ m x μ := le_of_mul_le_mul_right (by linarith) he
    have j3 : (m x μ : ℝ) + 1 / 2 ≤ c μ / eta S.L S.k + b :=
      le_of_mul_le_mul_right (by linarith) he
    refine ⟨Int.ceil_le.2 j2, ?_⟩
    have k1 : m x μ + 1 - ⌈c μ / eta S.L S.k + 1 / 2⌉ ≤ ⌊b⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      linarith [Int.le_ceil (c μ / eta S.L S.k + 1 / 2)]
    have k2 := Int.self_le_toNat ⌊b⌋
    omega
  · have hx' : x = fun μ ↦ (m x μ : ZMod (SequenceAverages.N0 S)) :=
      funext fun μ ↦ (h1 x hx μ).symm
    exact congrFun ((congrArg f hx').trans (hf (m x))) μ

/-! ### The covering -/

namespace Cover

/-- **A covering maps domains to domains** (Core `eq:small-domain-agreement`). -/
theorem IsCover.isLocDomain_image (hc : IsCover S S' d) {X : Set (Tor (ellT S'.L S'.mT))}
    (hX : IsLocDomain S' j X) : IsLocDomain S j (torCovT (coverMul hc) '' X) := by
  rw [isLocDomain_iff_gdom, gridSide_cover hc] at hX
  refine hX.image (gridSide_pos S _ _).le _ ?_ (fun c v ↦ funext fun μ ↦
    map_add (torCov (coverMul hc)) (c μ) (projR _ v μ))
  intro c h μ
  obtain ⟨r, hr⟩ := h μ
  exact ⟨r, congrArg (torCov (coverMul hc)) hr⟩

/-- **The fine sites of the projection of a set** are the reductions of its fine sites (Core
`eq:small-domain-agreement`): upstream's `MapsOnto` for the covering. -/
theorem fineSet_cover (hc : IsCover S S' d) (X : Set (Tor (ellT S'.L S'.mT))) :
    criticalRegularPeriodReduction (coverDvd hc 0) '' fineSet S' X =
      fineSet S (torCovT (coverMul hc) '' X) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact red_mem_fineSet hc hx
  rintro x ⟨z, hz, he⟩
  have hz₀ : z ∈ S'.TL 0 := by
    intro μ
    obtain ⟨r, hr, -⟩ := exists_rep (z μ)
    have hr' : (r : AddCircle (ellT S.L S.mT)) ∈ LatC _ (sp S.L S.k 0) := by
      have h := S.ef_mem_TL0 x
      rw [← he] at h
      simpa only [torCovT, hr, torCov_coe] using h μ
    rw [hr]
    exact (coe_mem_latC_iff (ellT_eq S'.Lpos (Nat.zero_le S'.k))).2
      (by rw [hc.hL, hc.hk]; exact (coe_mem_latC_iff (ellT_eq S.Lpos (Nat.zero_le S.k))).1 hr')
  obtain ⟨y, rfl⟩ := (show z ∈ range S'.ef from
    (range_emb S'.Lpos (N0_eq S')).symm ▸ hz₀)
  exact ⟨y, hz, ef_inj ((ef_cover hc y).symm.trans he)⟩

/-- **The covering is a grid map on every small union of cubes** (Core `def:grid-maps`(i),
`eq:small-domain-agreement`), with `v = 0`: `X` lies in the image of a cube of a side less than half
of the period of the smaller torus. -/
theorem IsCover.exists_gridMap (hc : IsCover S S' d) {X : Set (Tor (ellT S'.L S'.mT))}
    (hX : IsCubeUnion S' (gridSide S' (S'.L ^ S'.mM) j) X)
    (hsm : SmallIn (ellT S'.L S'.mT) (ellT S.L S.mT) X) :
    ∃ τ : GridMap S' S n (fineSet S' X),
      τ.σ = 1 ∧ τ.map = criticalRegularPeriodReduction (coverDvd hc 0) := by
  refine exists_gridMap_of_smallIn (ℓ := ellT S.L S.mT) ?_ le_rfl (by rw [hc.hL, hc.hk]) hX hsm _
    0 (fun _ ↦ dvd_zero _) fun m ↦ funext fun μ ↦ ?_
  · rw [ellT_cover hc]
    refine le_mul_of_one_le_left (by unfold ellT; positivity) ?_
    exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  · simp [criticalRegularPeriodReduction]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom}
  {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k mM : ℕ}

/-- **A pair and its pull-back correspond under the covering** (Core
`lem:polarisation-covering`, `thm:small-field-step`(ii)): upstream's `PairCorr`, for the settings of
the step on the two tori. -/
theorem pairCorr_pullPair {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
    (hc : IsCover 𝒢.S 𝒢'.S d) {X₀ : Set (Site (SequenceAverages.N0 𝒢'.S))}
    (τ : GridMap 𝒢'.S 𝒢.S n X₀) (hσ : τ.σ = 1)
    (hτ : τ.map = criticalRegularPeriodReduction (coverDvd hc 0))
    (X' : Set (Tor (ellT 𝒢'.S.L 𝒢'.S.mT))) {X : Set (Tor (ellT 𝒢.S.L 𝒢.S.mT))}
    (q : PairOn (N := N) 𝒢.S X) : PairCorr 𝒢' 𝒢 τ (pullPair hc X' q) q := by
  cases τ
  subst hσ hτ
  refine fun μ x _ h' ↦ ⟨Eq.symm ?_, Eq.symm ?_⟩
  · change supportedConfigValue 𝒢.S (fineSet 𝒢.S X) q.1 μ _ = _
    exact dite_eq_left h'
  · change formValue 𝒢.S X q.2 μ _ = _
    exact dite_eq_left h'

end Cover

end CoreLean

end
