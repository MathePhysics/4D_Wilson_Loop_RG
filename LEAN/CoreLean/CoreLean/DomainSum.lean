module

public import CoreLean.DomainGrid
public import CoreLean.PolarisationSum

@[expose] public section

/-! # `lem:cube-count` and `eq:domain-sum` for the domains of `𝐃_j`

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:cube-count`: for a domain `X ∈ 𝐃_j`, `|z − z'| ⩽ Ma_j(2d_j(X) + 4)` for
`z, z' ∈ X`, and `eq:domain-sum`: `Σ_{X ∋ □}e^{−κd_j(X)} ⩽ 2^{6·2^{10}} + 1` for `κ ⩾ 2^9(6 log 2 + 1)`.

The grid `π_j` of side `s = Ma_j` has `N = scaleCells` cubes in each direction (`scaleGrid`), and `d_j(X)` is the linear
size `size s N` of the set of the indices of the cubes of `X` (`linearSize_eq_size`, `d_empty_eq_size`). A domain is the
union of its cubes, which form a connected set of the graph of the walls (`DomainGrid`); so `dist_le_size` gives the
bound of the distances in the `ℓ^∞` distance of the torus (`dist_le_linearSize`, `|z − z'|_∞ ⩽ s(d_j(X) + 2)`), and
`domain_sum_torus` the sum over the domains which contain a point `y` (`domain_sum_point`): each such domain contains a
cube `k` with `y ∈ k`, one of the at most `2⁸` cubes near `y` (`card_near_le`), and the domains containing a cube `k` are
determined by their sets of cubes, which contain `k`.
* `isLocDomain_iff_gdom`, `scaleCubesIn_eq`, `linearSize_eq_size`, `gen_dist_le_size`, `finset_domain_sum`,
  `gen_domain_sum`, `dist_le_linearSize`, `domain_sum_point`. -/

open Set

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom DomainGrid

instance scaleCells_neZero (S : SeqDom) (j : ℕ) : NeZero (scaleCells S j) := (scaleGrid S j).hn

instance scaleGrid_N_neZero (S : SeqDom) (j : ℕ) : NeZero (scaleGrid S j).N := (scaleGrid S j).hn

/-- The period of the torus is `Ma_j` times the number of the cubes of `π_j` in each direction. -/
theorem scale_period (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) :
    gridSide S (S.L ^ S.mM) j * (scaleCells S j : ℝ) = ellT S.L S.mT :=
  scaleGrid_period S hj

/-- The domains of `𝐃_j` are the domains of the grid of side `Ma_j`. -/
theorem isLocDomain_iff_gdom (S : SeqDom) (j : ℕ) (X : Set (Tor (ellT S.L S.mT))) :
    IsLocDomain S j X ↔ GDom (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j) X := Iff.rfl

open Classical in
theorem scaleCubesIn_eq (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (X : Set (Tor (ellT S.L S.mT))) :
    scaleCubesIn S hj X = DomainGrid.cubesIn (scale_period S hj) X := by
  ext k
  simp only [scaleCubesIn, DomainGrid.cubesIn, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => h z hz⟩
  · intro h z hz; exact (Finset.mem_filter.1 h).2 z hz

/-- **`d_j(X)` is the linear size of the set of the cubes of `X`.** -/
theorem linearSize_eq_size (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (X : Set (Tor (ellT S.L S.mT))) :
    linearSize S j X = size (gridSide S (S.L ^ S.mM) j) (scaleCells S j)
      (DomainGrid.cubesIn (scale_period S hj) X) := by
  unfold linearSize
  simp only [hj, ↓reduceDIte]
  rw [← scaleCubesIn_eq S hj]
  exact Contracted.Grid.d_empty_eq_size _ _ (gridSide_pos S S.mM j) _

variable {s : ℝ} {N : ℕ} [NeZero N]

/-- The distance bound of `lem:cube-count` for a domain, through the identification `sN = p`. -/
theorem gen_dist_le_size (hs : 0 < s) {p : ℝ} (h : s * N = p) {X : Set (Tor p)} (hX : GDom p s X) {z z' : Tor p}
    (hz : z ∈ X) (hz' : z' ∈ X) : dist z z' ≤ s * (size s N (DomainGrid.cubesIn h X) + 2) := by
  subst h
  have hXc := gdom_eq_cubes hX
  have hconn := gdom_connected hs hX ⟨z, hz⟩
  rw [hXc] at hz hz'
  exact dist_le_size hs hconn hz hz'

/-- `eq:domain-sum` for a finite family of connected sets of cubes which contain a cube `k`. -/
theorem finset_domain_sum (hs : 0 < s) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ) (k : Fin 4 → ZMod N)
    (𝓕 : Finset (Finset (Fin 4 → ZMod N)))
    (h𝓕 : ∀ F ∈ 𝓕, k ∈ F ∧ ((wallGraph (ZMod N)).induce (F : Set (Fin 4 → ZMod N))).Connected) :
    ∑ F ∈ 𝓕, Real.exp (-κ * size s N F) ≤ 2 ^ (6 * 2 ^ 10) + 1 := by
  classical
  obtain ⟨hsum, hle⟩ := domain_sum_torus (N := N) hs hκ k
  let 𝓖 : Finset {X : Finset (Fin 4 → ZMod N) //
      k ∈ X ∧ ((wallGraph (ZMod N)).induce (X : Set (Fin 4 → ZMod N))).Connected} :=
    𝓕.attach.map ⟨fun F => ⟨F.1, h𝓕 F.1 F.2⟩, fun F F' e => by
      apply Subtype.ext; simpa using congrArg Subtype.val e⟩
  have e : ∑ F ∈ 𝓕, Real.exp (-κ * size s N F) = ∑ X ∈ 𝓖, Real.exp (-κ * size s N X.1) := by
    rw [Finset.sum_map, ← Finset.sum_attach 𝓕]
    rfl
  rw [e]
  exact (hsum.sum_le_tsum 𝓖 fun _ _ => (Real.exp_pos _).le).trans hle

/-- **`eq:domain-sum` over the domains which contain a point**, through the identification `sN = p`. -/
theorem gen_domain_sum (hs : 0 < s) {p : ℝ} (h : s * N = p) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ)
    (y : Tor p) (𝒳 : Finset (Set (Tor p))) (h𝒳 : ∀ X ∈ 𝒳, GDom p s X ∧ y ∈ X) :
    ∑ X ∈ 𝒳, Real.exp (-κ * size s N (DomainGrid.cubesIn h X)) ≤ 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) := by
  classical
  subst h
  set f : Set (Tor (s * N)) → ℝ := fun X => Real.exp (-κ * size s N (DomainGrid.cubesIn rfl X)) with hf
  have hf0 : ∀ X, 0 ≤ f X := fun X => (Real.exp_pos _).le
  -- every domain of the family contains a cube near `y`
  have hnear : ∀ X ∈ 𝒳, ∃ k ∈ near s N y, k ∈ DomainGrid.cubesIn rfl X := fun X hX => by
    have hy := (h𝒳 X hX).2
    rw [gdom_eq_cubes (h𝒳 X hX).1] at hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
    refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hk⟩
    rw [dist_comm]
    exact (Metric.mem_closedBall.1 hyk).trans (by linarith)
  have h1 : ∑ X ∈ 𝒳, f X ≤ ∑ X ∈ 𝒳, ∑ k ∈ near s N y, if k ∈ DomainGrid.cubesIn rfl X then f X else 0 := by
    refine Finset.sum_le_sum fun X hX => ?_
    obtain ⟨k, hk, hkX⟩ := hnear X hX
    calc f X = if k ∈ DomainGrid.cubesIn rfl X then f X else 0 := by simp only [hkX, ↓reduceIte]
      _ ≤ _ := Finset.single_le_sum (f := fun k => if k ∈ DomainGrid.cubesIn rfl X then f X else 0)
          (fun k _ => by split_ifs <;> simp [hf0]) hk
  rw [Finset.sum_comm] at h1
  -- the domains containing a cube `k` are determined by their cubes
  have hinj : ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, DomainGrid.cubesIn rfl X = DomainGrid.cubesIn rfl X' → X = X' :=
    fun X hX X' hX' e => by rw [gdom_eq_cubes (h𝒳 X hX).1, gdom_eq_cubes (h𝒳 X' hX').1, e]
  have h2 : ∀ k ∈ near s N y, (∑ X ∈ 𝒳, if k ∈ DomainGrid.cubesIn rfl X then f X else 0) ≤
      2 ^ (6 * 2 ^ 10) + 1 := fun k _ => by
    rw [← Finset.sum_filter]
    have e : ∑ X ∈ 𝒳.filter (fun X => k ∈ DomainGrid.cubesIn rfl X), f X =
        ∑ F ∈ (𝒳.filter (fun X => k ∈ DomainGrid.cubesIn rfl X)).image (DomainGrid.cubesIn rfl),
          Real.exp (-κ * size s N F) := by
      rw [Finset.sum_image fun X hX X' hX' e =>
        hinj X (Finset.mem_filter.1 hX).1 X' (Finset.mem_filter.1 hX').1 e]
    rw [e]
    refine finset_domain_sum hs hκ k _ fun F hF => ?_
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hF
    obtain ⟨hX𝒳, hkX⟩ := Finset.mem_filter.1 hX
    exact ⟨hkX, gdom_connected hs (h𝒳 X hX𝒳).1 ⟨y, (h𝒳 X hX𝒳).2⟩⟩
  calc ∑ X ∈ 𝒳, f X ≤ _ := h1
    _ ≤ ∑ _k ∈ near s N y, (2 ^ (6 * 2 ^ 10) + 1 : ℝ) := Finset.sum_le_sum h2
    _ = (near s N y).card * (2 ^ (6 * 2 ^ 10) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) := by
      gcongr
      exact_mod_cast card_near_le hs y

/-- **The distance bound of `lem:cube-count` for the domains of `𝐃_j`**: `|z − z'|_∞ ⩽ Ma_j(d_j(X) + 2)`. -/
theorem dist_le_linearSize (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsLocDomain S j X) {z z' : Tor (ellT S.L S.mT)} (hz : z ∈ X) (hz' : z' ∈ X) :
    dist z z' ≤ gridSide S (S.L ^ S.mM) j * (linearSize S j X + 2) := by
  rw [linearSize_eq_size S hj]
  exact gen_dist_le_size (gridSide_pos S S.mM j) (scale_period S hj) hX hz hz'

/-- **`eq:domain-sum` over the domains of `𝐃_j` which contain a point.** -/
theorem domain_sum_point (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) {κ : ℝ} (hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ)
    (y : Tor (ellT S.L S.mT)) :
    ∑ X ∈ polDomains S hj y, Real.exp (-κ * linearSize S j X) ≤ 2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) := by
  rw [Finset.sum_congr rfl fun X _ => by rw [linearSize_eq_size S hj X]]
  exact gen_domain_sum (gridSide_pos S S.mM j) (scale_period S hj) hκ y _
    fun X hX => (mem_polDomains S hj y X).1 hX

end RetainedSmallField
end CoreLean

end
