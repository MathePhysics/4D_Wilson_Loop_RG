module

public import CoreLean.DomainSum
public import CoreLean.DetSetup
public import CoreLean.LAIIFC9

@[expose] public section

/-! # `prop:localised-action`(iii): the linear size for a coarser grid

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds": "a set which is
admissible for `d_j(X)` in `eq:contracted-size` lies in `X̂` and meets each of its cubes, so that
`d_n(X̂) ⩽ (a_j/a_n)d_j(X) ⩽ d_j(X)`".

`size_le_of_coarser`: two grids of the sides `s ⩽ s'` on one torus `Tor p` (`sN = p = s'N'`), sets `X`, `X'` of cubes
of the two grids, the union of the cubes of `X` contained in that of `X'`, and every cube of `X'` containing a cube of
`X`. Then a family admissible for `X` is admissible for `X'` (its segments lie in the cubes of `X`, so in those of `X'`;
it meets every cube of `X`, so every cube of `X'`; the union is the same set of the torus), and
`d'(X') ⩽ s'⁻¹·inf ⩽ s⁻¹·inf = d(X)`. The two tori `Torus s N`, `Torus s' N'` are identified with `Tor p` by the casts
along `sN = p` (`castP`), which carry the projections of `ℝ⁴` to each other (`castP_proj`).
* `castP`, `castP_proj`, `continuous_castP`, `castP_injective`, `size_le_of_coarser`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean

/-- The identification of `Torus s N` with `Tor p` along `sN = p`. -/
def castP {a b : ℝ} (h : a = b) : (Fin 4 → AddCircle a) → (Fin 4 → AddCircle b) :=
  cast (congrArg (fun q => Fin 4 → AddCircle q) h)

theorem castP_proj {a b : ℝ} (h : a = b) (x : Fin 4 → ℝ) :
    castP h (fun ν => (x ν : AddCircle a)) = fun ν => (x ν : AddCircle b) := by
  subst h; rfl

theorem continuous_castP {a b : ℝ} (h : a = b) : Continuous (castP h) := by
  subst h; exact continuous_id

theorem castP_injective {a b : ℝ} (h : a = b) : Function.Injective (castP h) := by
  subst h; exact fun _ _ e => e

/-- **The linear size for a coarser grid** (see the module documentation). -/
theorem size_le_of_coarser {s s' p : ℝ} {N N' : ℕ} [NeZero N] [NeZero N'] (hs : 0 < s) (hss : s ≤ s')
    (h : s * N = p) (h' : s' * N' = p) {X : Finset (Fin 4 → ZMod N)} {X' : Finset (Fin 4 → ZMod N')}
    (hne : ∃ S, Admissible s N X S)
    (hsub : castP h '' cubes s N X ⊆ castP h' '' cubes s' N' X')
    (hmeet : ∀ c' ∈ X', ∃ c ∈ X, castP h '' cube s N c ⊆ castP h' '' cube s' N' c') :
    size s' N' X' ≤ size s N X := by
  -- the segments in the two tori are the same sets of `Tor p`
  have hseg : ∀ σ : (Fin 4 → ℝ) × (Fin 4 → ℝ), castP h '' segSet s N σ = castP h' '' segSet s' N' σ := fun σ => by
    unfold segSet
    rw [Set.image_image, Set.image_image]
    refine Set.image_congr fun θ _ => ?_
    exact (castP_proj h _).trans (castP_proj h' _).symm
  -- an admissible family of the fine grid is admissible for the coarse one
  have hadm : ∀ S, Admissible s N X S → Admissible s' N' X' S := by
    rintro S ⟨h1, h2, h3⟩
    refine ⟨fun σ hσ y hy => ?_, fun c' hc' => ?_, ?_⟩
    · have hy' : castP h' y ∈ castP h' '' cubes s' N' X' := by
        have : castP h' y ∈ castP h '' segSet s N σ := by rw [hseg σ]; exact mem_image_of_mem _ hy
        obtain ⟨w, hw, hwy⟩ := this
        rw [← hwy]
        exact hsub (mem_image_of_mem _ (h1 σ hσ hw))
      obtain ⟨w, hw, hwy⟩ := hy'
      rw [castP_injective h' hwy] at hw
      exact hw
    · obtain ⟨c, hc, hcc⟩ := hmeet c' hc'
      obtain ⟨σ, hσ, z, hz1, hz2⟩ := h2 c hc
      obtain ⟨w, hw, hwz⟩ : castP h z ∈ castP h' '' segSet s' N' σ := by rw [← hseg σ]; exact mem_image_of_mem _ hz1
      obtain ⟨w', hw', hw'z⟩ := hcc (mem_image_of_mem _ hz2)
      have : w = w' := castP_injective h' (hwz.trans hw'z.symm)
      exact ⟨σ, hσ, w, hw, this ▸ hw'⟩
    · -- the union in `Tor p` is the image of both unions
      have hU : castP h '' (⋃ σ ∈ S, segSet s N σ) = castP h' '' (⋃ σ ∈ S, segSet s' N' σ) := by
        simp only [Set.image_iUnion₂]
        exact iUnion₂_congr fun σ _ => hseg σ
      have hP : IsPreconnected (castP h' '' (⋃ σ ∈ S, segSet s' N' σ)) := by
        rw [← hU]; exact h3.image _ (continuous_castP h).continuousOn
      have hid : ∀ y, castP h'.symm (castP h' y) = y := by subst h'; exact fun _ => rfl
      have hP' := hP.image (castP h'.symm) (continuous_castP h'.symm).continuousOn
      rw [Set.image_image] at hP'
      simp only [hid, Set.image_id'] at hP'
      exact hP'
  -- the infima
  have hcost0 : ∀ S : Finset ((Fin 4 → ℝ) × (Fin 4 → ℝ)), 0 ≤ ∑ σ ∈ S, eu σ.2 := fun S =>
    Finset.sum_nonneg fun σ _ => eu_nonneg _
  obtain ⟨S₀, hS₀⟩ := hne
  have hbdd : BddBelow ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s' N' X' S}) :=
    ⟨0, by rintro _ ⟨S, -, rfl⟩; exact hcost0 S⟩
  have hinf : sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s' N' X' S}) ≤
      sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) :=
    csInf_le_csInf hbdd ⟨_, S₀, hS₀, rfl⟩ (Set.image_mono fun S hS => hadm S hS)
  have hinf0 : 0 ≤ sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) :=
    Real.sInf_nonneg (by rintro _ ⟨S, -, rfl⟩; exact hcost0 S)
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  unfold size
  calc s'⁻¹ * sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s' N' X' S})
      ≤ s'⁻¹ * sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) :=
        mul_le_mul_of_nonneg_left hinf (inv_nonneg.2 hs'.le)
    _ ≤ s⁻¹ * sInf ((fun S => ∑ σ ∈ S, eu σ.2) '' {S | Admissible s N X S}) :=
        mul_le_mul_of_nonneg_right ((inv_le_inv₀ hs' hs).2 hss) hinf0

section Transport

open Lattices DomainGrid

variable {s p : ℝ} {N : ℕ} [NeZero N]

theorem castP_image_cube (h : s * N = p) (k : Fin 4 → ZMod N) :
    castP h '' cube s N k = cell s (castP h (centre s N k)) := by
  subst h; simp only [castP, cast_eq, Set.image_id']; rfl

theorem castP_centre_mem_lat (h : s * N = p) (k : Fin 4 → ZMod N) : castP h (centre s N k) ∈ Lat p s := by
  subst h; exact centre_mem_lat k

theorem exists_castP_centre (h : s * N = p) {c : Tor p} (hc : c ∈ Lat p s) : ∃ k, castP h (centre s N k) = c := by
  subst h; exact exists_centre_eq hc

theorem mem_cubesIn_castP (h : s * N = p) (X : Set (Tor p)) (k : Fin 4 → ZMod N) :
    k ∈ cubesIn h X ↔ castP h '' cube s N k ⊆ X := by
  subst h; rw [mem_cubesIn]; simp only [castP, cast_eq, Set.image_id']

theorem castP_centre_mem_of_cube_subset (hs : 0 < s) (h : s * N = p) {C : Set (Tor p)} (hC : C ⊆ Lat p s)
    {k : Fin 4 → ZMod N} (hk : castP h '' cube s N k ⊆ ⋃ c ∈ C, cell s c) : castP h (centre s N k) ∈ C := by
  subst h; simp only [castP, cast_eq, Set.image_id'] at hk ⊢; exact centre_mem_of_cube_subset hs hC hk

theorem union_sub_castP_cubes (h : s * N = p) {C : Set (Tor p)} (hC : C ⊆ Lat p s) :
    (⋃ c ∈ C, cell s c) ⊆ castP h '' cubes s N (cubesIn h (⋃ c ∈ C, cell s c)) := by
  intro z hz
  obtain ⟨c, hcC, hzc⟩ := mem_iUnion₂.1 hz
  obtain ⟨k, rfl⟩ := exists_castP_centre h (hC hcC)
  rw [← castP_image_cube h k] at hzc
  obtain ⟨w, hw, rfl⟩ := hzc
  refine mem_image_of_mem _ (mem_iUnion₂.2 ⟨k, (mem_cubesIn_castP h _ k).2 ?_, hw⟩)
  rw [castP_image_cube h k]
  exact fun y hy => mem_iUnion₂.2 ⟨_, hcC, hy⟩

theorem castP_cubes_cubesIn_sub (h : s * N = p) (X : Set (Tor p)) : castP h '' cubes s N (cubesIn h X) ⊆ X := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨k, hk, hwk⟩ := mem_iUnion₂.1 hw
  exact (mem_cubesIn_castP h X k).1 hk (mem_image_of_mem _ hwk)

theorem connected_cubesIn (hs : 0 < s) (h : s * N = p) {X : Set (Tor p)} (hX : GDom p s X) (hne : X.Nonempty) :
    ((wallGraph (ZMod N)).induce (cubesIn h X : Set (Fin 4 → ZMod N))).Connected := by
  subst h; exact gdom_connected hs hX hne

end Transport

/-- **The linear size of a union of coarse cubes covering a domain** (see the module documentation): for a domain `X`
of the grid of side `s` and a union `Y ⊃ X` of cubes of the grid of side `s' ⩾ s` each of which contains a cube of `X`,
`d'(Y) ⩽ d(X)`. -/
theorem size_le_of_cover {s s' p : ℝ} {N N' : ℕ} [NeZero N] [NeZero N'] (hs : 0 < s) (hss : s ≤ s')
    (h : s * N = p) (h' : s' * N' = p) {X : Set (Tor p)} (hX : DomainGrid.GDom p s X) (hne : X.Nonempty)
    {C' : Set (Tor p)} (hC' : C' ⊆ Lattices.Lat p s') (hXY : X ⊆ ⋃ c ∈ C', Lattices.cell s' c)
    (hcov : ∀ c ∈ C', ∃ c'' ∈ Lattices.Lat p s, Lattices.cell s c'' ⊆ X ∧ Lattices.cell s c'' ⊆ Lattices.cell s' c) :
    size s' N' (DomainGrid.cubesIn h' (⋃ c ∈ C', Lattices.cell s' c)) ≤ size s N (DomainGrid.cubesIn h X) := by
  have hs' : 0 < s' := lt_of_lt_of_le hs hss
  refine size_le_of_coarser hs hss h h' (exists_admissible hs (connected_cubesIn hs h hX hne))
    ((castP_cubes_cubesIn_sub h X).trans (hXY.trans (union_sub_castP_cubes h' hC'))) fun c' hc' => ?_
  have hc'C := castP_centre_mem_of_cube_subset hs' h' hC' ((mem_cubesIn_castP h' _ c').1 hc')
  obtain ⟨c'', hc''L, hc''X, hc''c⟩ := hcov _ hc'C
  obtain ⟨k, rfl⟩ := exists_castP_centre h hc''L
  refine ⟨k, (mem_cubesIn_castP h X k).2 ((castP_image_cube h k).symm ▸ hc''X), ?_⟩
  rw [castP_image_cube h k, castP_image_cube h' c']
  exact hc''c

namespace RetainedUnit

open Lattices SeqDom SequenceAverages WalkFamilies

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : WalkLocal.RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **Every cube of `X̂` contains a cube of `π_j` of `X`**: the cube of `π_j` of `X` containing a site of `X` in the
cube lies in a single cube of `π_n` (`cell_sub_cell_of_mem`, `cell_unique`). -/
theorem hatCells_cover (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X)
    {c : Tor (ellT S.L S.mT)} (hc : c ∈ hatCells S n mw hmw' hC hmn X) :
    ∃ c'' ∈ Lat (ellT S.L S.mT) (piSide (S := TT) S.mM j), cell (piSide (S := TT) S.mM j) c'' ⊆ X ∧
      cell (piSide (S := TT) S.mM j) c'' ⊆ cell (piSide (S := TT) S.mM n) c := by
  have hs : 0 < piSide (S := TT) S.mM j := piSide_pos S.mM j
  have hPn : piSide (S := TT) S.mM n = (((TT).L ^ (n - j) : ℕ) : ℝ) * piSide (S := TT) S.mM j := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    have e : S.mM + n = (n - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hmj : S.mM + j ≤ (TT).mT + (TT).k := by omega
  have hp : ellT (TT).L (TT).mT = ((2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) : ℕ) : ℝ) *
      piSide (S := TT) S.mM j := by
    rw [← GridMaps.gridSide_eq_piSide (S := TT)]
    exact RetainedSmallField.ellT_eq_gridSide (TT) hmj
  have hM : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + j)) := by have := (TT).Lpos; positivity
  have hodd : Odd ((TT).L ^ (n - j)) := (TT).L_odd.pow
  obtain ⟨Cs, hCs, hXC⟩ := hX
  obtain ⟨hcL, x, hxX, hxc⟩ := Finset.mem_filter.1 hc
  have hcL' := (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 hcL
  rw [hXC] at hxX
  obtain ⟨c'', hc''C, hxc''⟩ := mem_iUnion₂.1 hxX
  have hc''L : c'' ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) := hCs hc''C
  obtain ⟨c₁, hc₁L, hc''c₁⟩ := cells_cover (piSide_pos (S := TT) S.mM n) c''
  have hc₁Lj : c₁ ∈ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM j) := lat_subset hPn hc₁L
  have hsub : cell (piSide (S := TT) S.mM j) c'' ⊆ cell (piSide (S := TT) S.mM n) c₁ := by
    rw [hPn] at hc''c₁ ⊢
    exact GridMaps.cell_sub_cell_of_mem hs hM hp hodd hc''L hc₁Lj hc''c₁
  have hc₁c : c₁ = c := WalkFamilies.cell_unique (S := TT) hmn hc₁L hcL' (hsub hxc'') hxc
  refine ⟨c'', hc''L, fun y hy => ?_, hc₁c ▸ hsub⟩
  rw [hXC]
  exact mem_iUnion₂.2 ⟨c'', hc''C, hy⟩

/-- **`d_n(X̂) ⩽ d_j(X)`** (see the module documentation): for a domain `X ∈ 𝐃_j`, `j ⩽ n`, which is not empty, the
union `X̂` of the cubes of `π_n` which contain a site of `X` has `d_n(X̂) ⩽ d_j(X)`. Every cube of `X̂` contains a site of
`X`, so the cube of `π_j` of `X` containing the site, which lies in a single cube of `π_n` (`cell_sub_cell_of_mem`,
`cell_unique`). -/
theorem linearSize_hat_le (hmn : S.mM + n ≤ (TT).mT + (TT).k) {j : ℕ} (hjn : j ≤ n) (hnk : n ≤ S.k)
    {X : Set (Tor (ellT S.L S.mT))} (hX : RetainedSmallField.IsLocDomain S j X) (hne : X.Nonempty) :
    RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X)) ≤
      RetainedSmallField.linearSize S j X := by
  have hjk : j ≤ S.k := le_trans hjn hnk
  refine (RetainedSmallField.linearSize_eq_size S hnk _).trans_le
    (le_of_le_of_eq ?_ (RetainedSmallField.linearSize_eq_size S hjk X).symm)
  have hs : 0 < piSide (S := TT) S.mM j := piSide_pos S.mM j
  have hPn : piSide (S := TT) S.mM n = (((TT).L ^ (n - j) : ℕ) : ℝ) * piSide (S := TT) S.mM j := by
    rw [WalkFamilies.piSide_eq, WalkFamilies.piSide_eq]
    have e : S.mM + n = (n - j) + (S.mM + j) := by omega
    rw [e, pow_add]
    push_cast
    ring
  have hL1 : (1 : ℝ) ≤ (((TT).L ^ (n - j) : ℕ) : ℝ) := by
    have := Nat.one_le_pow (n - j) (TT).L (TT).Lpos; exact_mod_cast this
  have hss : piSide (S := TT) S.mM j ≤ piSide (S := TT) S.mM n := by
    rw [hPn]; exact le_mul_of_one_le_left hs.le hL1
  obtain ⟨Cs, hCs, hXC, hch⟩ := hX
  have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := ⟨Cs, hCs, hXC⟩
  have hYdef : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) =
      ⋃ c ∈ {c : Tor (ellT S.L S.mT) | c ∈ hatCells S n mw hmw' hC hmn X},
        cell (piSide (S := TT) S.mM n) c := by
    unfold centreYc; rfl
  rw [hYdef]
  refine size_le_of_cover hs hss (RetainedSmallField.scale_period S hjk) (RetainedSmallField.scale_period S hnk)
    ⟨Cs, hCs, hXC, hch⟩ hne (fun c hc => ?_) ?_ fun c hc => ?_
  · exact (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (Finset.mem_filter.1 hc).1
  · rw [← hYdef]
    exact cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc
  · exact hatCells_cover S n mw hmw' hC hmn hjn hXc hc

end RetainedUnit

end CoreLean
