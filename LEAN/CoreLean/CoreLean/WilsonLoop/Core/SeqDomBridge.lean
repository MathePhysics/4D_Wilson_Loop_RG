import CoreLean.SeqDomFine
import CoreLean.WilsonLoop.Core.Sequence
import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Sequences of domains on the torus — `DomainSeq.toSeqDom`, closed unions of fine cells

`def:sequence` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) has two formalisations in
`CoreLean`: ours, `CoreLean.WilsonLoop.DomainSeq`, whose domains are `Finset`s of fine sites, and
upstream's `CoreLean.Lattices.SeqDom` (`SequencesTorus.lean`), whose domains are subsets of the
continuum torus `𝕋 = (ℝ / ℓ_𝕋 ℤ)⁴`.  Upstream's averages, layer bonds and variational problem
(`SequenceAverages.Qseq`, `SequenceIndex.LBond`, `RetainedGauge.layerData`,
`RetainedVariational.*`) are stated on `SeqDom`.  This file maps our sequences to upstream's.

A set `X` of fine sites describes the closed union `⋃_{x ∈ X} Δ₀(x)` of the cells of its sites
(the cell `Δ₀(x)` is the closed cube of side `a₀` centred at `x`, Core `def:lattices`(iii)).  The
sequence `D.toSeqDom` has these sets as its domains.

## Main definitions

* `CoreLean.WilsonLoop.Scales.emb`: the point `x a₀` of the torus of a fine site, upstream's
  `CoreLean.Lattices.emb`.
* `CoreLean.WilsonLoop.Scales.toTorus`: the closed union of the cells of a set of fine sites.
* `CoreLean.WilsonLoop.DomainSeq.toSeqDom`: a sequence of domains as upstream's `SeqDom`.
* `CoreLean.Blocks.DomSeq.cast`: upstream's sequences of domains of the fine lattice, transported
  along an equality of sizes.

## Main statements

* `CoreLean.WilsonLoop.Scales.emb_mem_toTorus`: a fine site lies in the closed union of the cells
  of `X` if and only if it lies in `X`; so `toTorus` is injective and order-reflecting.
* `CoreLean.WilsonLoop.Scales.toTorus_sites`: the cells of the sites of a cube of the grid of side
  `L^e` make up the closed cube of side `a_e` centred at its centre (Core, `def:grids`).
* `CoreLean.WilsonLoop.Scales.dinf_le_of_dist_le`: a fine site within `d a₀` of a point of the
  cell of `y` is within the `ℓ^∞`-distance `d` of `y`.
* `CoreLean.WilsonLoop.Scales.le_dist_of_distGE`: our separation `DistGE` of two sets of sites
  bounds the distance of the points of their closed unions of cells.
* `CoreLean.WilsonLoop.Scales.sp_eq_spacing`, `CoreLean.WilsonLoop.Scales.eta_eq_spacing_zero`:
  upstream's spacings `sp L k j` and `a₀ = eta L k` are `CoreLean.WilsonLoop.Scales.spacing`.
* `CoreLean.WilsonLoop.DomainSeq.ef_image_cast`,
  `CoreLean.WilsonLoop.DomainSeq.image_cast_inter_toDomSeq_Ω`: a set of fine sites transported to
  upstream's fine lattice has the same points of the torus, and meets the domains `Ω_j` in the
  transport of its intersection with `Ω_j`.
* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_toDomSeq`: upstream's passage
  `CoreLean.Lattices.SeqDom.toDomSeq` from the torus to the fine lattice, applied to
  `D.toSeqDom`, gives our `D.toDomSeq`, transported along `S.size = N₀`
  (`CoreLean.WilsonLoop.DomainSeq.size_eq_N0`): the two routes from a Core sequence to
  upstream's `CoreLean.Blocks.DomSeq` agree.

## Implementation notes

* **The fields.**  `D.toSeqDom` has `L`, `k`, `m_𝕋` of the scales, `m_M = e` (`M = L^e`), the
  separation `R`, and `Ω_j = toTorus (D.Ω j)`.  Upstream's `cubes` (for `1 ≤ j ≤ k`) comes from our
  `isUnion` (for `j ≤ k`): the centres are those of the cubes of `π^M_j` inside `Ω_j`.  Upstream's
  `sep` (`R M a_j < dist(Ω_j^c, Ω_{j+1})` when both are nonempty) comes from our `sep`
  (`DistGE (R M L^j + 1)`, vacuous when a set is empty): the distance of the closed unions of
  cells is `(|x - y|_∞ - 1) a₀` at the closest sites, which is the Core's `eq:separation`.
* **`R ≥ 1`.**  The Core assumes `R ≥ 1` (`def:sequence`), and upstream's `SeqDom` has the field
  `one_le_R`; our `DomainSeq` admits any `R`.  The map takes `[NeZero R]`.
* **Two tori.**  `Tor (ellT D.toSeqDom.L D.toSeqDom.mT)` and `Tor (ellT S.L S.mT)` are equal by
  unfolding `toSeqDom`, which is not reducible.  A plain `z ∈ D.toSeqDom.Ω j` takes the type of
  `z` as the type of the points of the membership, while the statements of upstream on `SeqDom`
  (`IsLayerBond`, `SeqDom.Γ`, …) take the type of the points of the `SeqDom`; `simp` does not
  identify the two.  So the membership lemmas come in both forms: `mem_toSeqDom_Ω` and
  `emb_mem_toSeqDom_Ω'` for plain `∈`, and `emb_mem_toSeqDom_Ω`, written with
  `Membership.mem (α := …)`, for the goals obtained by unfolding upstream's definitions.  For
  the same reason `toSeqDom_L`, `toSeqDom_mT` and `toSeqDom_Ω` are not `simp` lemmas.
* **Sizes.**  Upstream's fine lattice has `N₀ = nn (hS S) m_𝕋 k 0` sites per side, equal to
  `S.size = 2 L^{m_𝕋 + k}` only propositionally (`SequenceAverages.N0_eq`); the identification goes
  along `CoreLean.Site.cast`, which does not move the points of the torus
  (`CoreLean.Lattices.emb_cast`).

## References

* Core, `def:lattices`, `def:grids`, `def:sequence`, `eq:separation`.
-/

open Set

noncomputable section

namespace CoreLean

/-! ### Additions to upstream's torus -/

namespace Lattices

variable {p : ℝ}

/-- A lower bound of the distances of the points of two nonempty sets bounds their distance
`setDist`. -/
theorem le_setDist {A B : Set (Tor p)} (hA : A.Nonempty) (hB : B.Nonempty) {d : ℝ}
    (h : ∀ x ∈ A, ∀ y ∈ B, d ≤ dist x y) : d ≤ setDist A B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  refine le_csInf ⟨_, x, hx, y, hy, rfl⟩ ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact h x hx y hy

/-- The spacing `a_j = L^j a₀` as a natural multiple of `a₀`. -/
theorem sp_eq_natCast_mul_eta (L k j : ℕ) : sp L k j = ((L ^ j : ℕ) : ℝ) * eta L k := by
  rw [sp, Nat.cast_pow]

/-- `L^a a_j = a_{a + j}`: the additive form of upstream's `CoreLean.Lattices.sp_sub`. -/
theorem natCast_pow_mul_sp (L k a j : ℕ) : ((L ^ a : ℕ) : ℝ) * sp L k j = sp L k (a + j) := by
  rw [sp, sp, Nat.cast_pow, pow_add, mul_assoc]

/-- The point of the torus of a site does not change under the transport of the site along an
equality of sizes. -/
theorem emb_cast {N N' : ℕ} [NeZero N] [NeZero N'] (h : N = N') (L k m : ℕ) (x : Site N) :
    emb L k m (x.cast h) = emb L k m x := by
  subst h
  rfl

end Lattices

/-! ### Upstream's sequences of domains of the fine lattice along an equality of sizes -/

namespace Blocks.DomSeq

variable {N N' : ℕ}

/-- Two sequences of domains of the fine lattice with the same `L`, `k`, `m_𝕋`, domains and `RM`
are equal. -/
theorem ext {D D' : DomSeq N} (hL : D.L = D'.L) (hk : D.k = D'.k) (hmT : D.mT = D'.mT)
    (hΩ : D.Ω = D'.Ω) (hRM : D.RM = D'.RM) : D = D' := by
  obtain ⟨⟩ := D
  obtain ⟨⟩ := D'
  cases hL
  cases hk
  cases hmT
  cases hΩ
  cases hRM
  rfl

/-- A sequence of domains of the fine lattice with `N` sites per side as one of the lattice with
`N' = N` sites per side. -/
def cast (h : N = N') (D : DomSeq N) : DomSeq N' := h ▸ D

@[simp]
theorem cast_L (h : N = N') (D : DomSeq N) : (D.cast h).L = D.L := by
  subst h
  rfl

@[simp]
theorem cast_k (h : N = N') (D : DomSeq N) : (D.cast h).k = D.k := by
  subst h
  rfl

@[simp]
theorem cast_mT (h : N = N') (D : DomSeq N) : (D.cast h).mT = D.mT := by
  subst h
  rfl

@[simp]
theorem cast_RM (h : N = N') (D : DomSeq N) : (D.cast h).RM = D.RM := by
  subst h
  rfl

/-- A site lies in a domain of the transported sequence if and only if the site transported back
lies in the domain of the sequence. -/
theorem mem_cast_Ω (h : N = N') (D : DomSeq N) {j : ℕ} {x : Pt N'} :
    x ∈ (D.cast h).Ω j ↔ Site.cast h.symm x ∈ D.Ω j := by
  subst h
  rfl

end Blocks.DomSeq

namespace WilsonLoop

open Lattices

/-! ### The fine sites as points of the torus -/

namespace Scales

variable (S : Scales)

/-- The point `x a₀` of the torus `𝕋 = (ℝ / ℓ_𝕋 ℤ)⁴`, `ℓ_𝕋 = 2 L^{m_𝕋}`, of a fine site `x`
(Core, `def:lattices`): upstream's `CoreLean.Lattices.emb`. -/
abbrev emb (x : Site S.size) : Tor (ellT S.L S.mT) := Lattices.emb S.L S.k S.mT x

/-- The fine sites fill the lattice `T^{(0)}` of the torus. -/
theorem range_emb : range S.emb = T S.L S.k S.mT 0 :=
  Lattices.range_emb S.L_pos rfl

variable {S}

/-- `|x a₀ - y a₀|_∞ = |x - y|_∞ a₀`. -/
theorem norm_emb_sub (x y : Site S.size) :
    ‖S.emb x - S.emb y‖ = Blocks.dinf x y * eta S.L S.k :=
  Lattices.norm_emb_sub S.L_pos rfl x y

/-- A fine site within the distance `d a₀` of a point of the cell `Δ₀(y)` of a fine site `y` lies
within the `ℓ^∞`-distance `d` of `y`: the cell has the radius `a₀ / 2`, and `|x - y|_∞` is an
integer. -/
theorem dinf_le_of_dist_le {x y : Site S.size} {z : Tor (ellT S.L S.mT)}
    (hz : z ∈ Δ S.L S.k S.mT 0 (S.emb y)) {d : ℕ} (hd : dist (S.emb x) z ≤ d * eta S.L S.k) :
    Blocks.dinf x y ≤ d := by
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hz
  have tri : ‖S.emb x - S.emb y‖ ≤ ‖S.emb x - z‖ + ‖z - S.emb y‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [norm_emb_sub, ← dist_eq_norm] at tri
  have hlt : (Blocks.dinf x y : ℝ) * eta S.L S.k < ((d : ℝ) + 1) * eta S.L S.k := by nlinarith
  exact Nat.lt_succ_iff.1 (by exact_mod_cast lt_of_mul_lt_mul_right hlt he.le)

theorem emb_injective : Function.Injective S.emb :=
  Lattices.emb_injective S.L_pos rfl

/-- A fine site lies in the lattice `T^{(j)}` of the torus if and only if its coordinates are
multiples of `L^j`. -/
theorem emb_mem_T_iff {j : ℕ} {x : Site S.size} :
    S.emb x ∈ T S.L S.k S.mT j ↔ Blocks.InLat S.L j x :=
  (inLat_iff S.L_pos rfl x).symm

/-- A fine site lies in the closed cube of odd side `s a₀` centred at a fine site `y` if and only
if `|x - y|_∞ ≤ (s - 1) / 2`. -/
theorem emb_mem_cell_iff {s : ℕ} (hs : Odd s) {x y : Site S.size} :
    S.emb x ∈ cell (s * eta S.L S.k) (S.emb y) ↔ Blocks.dinf x y ≤ (s - 1) / 2 := by
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [mem_cell, norm_emb_sub, show (s : ℝ) * eta S.L S.k / 2 = (s / 2 : ℝ) * eta S.L S.k by ring,
    mul_le_mul_iff_left₀ he, le_div_iff₀ two_pos]
  obtain ⟨t, rfl⟩ := hs
  rw [show (2 * t + 1 - 1) / 2 = t by omega]
  constructor
  · intro h
    have : Blocks.dinf x y * 2 ≤ 2 * t + 1 := by exact_mod_cast h
    omega
  · intro h
    have : Blocks.dinf x y * 2 ≤ 2 * t + 1 := by omega
    exact_mod_cast this

/-- The cell `Δ₀(y)` of a fine site contains no other fine site. -/
theorem emb_mem_Δ_zero_iff {x y : Site S.size} :
    S.emb x ∈ Δ S.L S.k S.mT 0 (S.emb y) ↔ x = y := by
  rw [Δ, sp_eq_natCast_mul_eta, pow_zero, emb_mem_cell_iff odd_one, Nat.sub_self, Nat.zero_div,
    Nat.le_zero, Blocks.dinf_eq_zero]

/-! ### The closed union of the cells of a set of fine sites -/

variable (S)

/-- **The closed union of the fine cells** `⋃_{x ∈ X} Δ₀(x)`: the subset of the torus described by
a set `X` of fine sites, the cell `Δ₀(x)` being the closed cube of side `a₀` centred at `x` (Core,
`def:lattices`(iii)). -/
def toTorus (X : Finset (Site S.size)) : Set (Tor (ellT S.L S.mT)) :=
  ⋃ x ∈ X, Δ S.L S.k S.mT 0 (S.emb x)

variable {S} {X Y : Finset (Site S.size)}

theorem mem_toTorus {z : Tor (ellT S.L S.mT)} :
    z ∈ S.toTorus X ↔ ∃ x ∈ X, z ∈ Δ S.L S.k S.mT 0 (S.emb x) := by
  simp only [toTorus, mem_iUnion, exists_prop]

/-- A fine site lies in the closed union of the cells of `X` if and only if it lies in `X`. -/
@[simp]
theorem emb_mem_toTorus {x : Site S.size} : S.emb x ∈ S.toTorus X ↔ x ∈ X := by
  simp only [mem_toTorus, emb_mem_Δ_zero_iff]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun h ↦ ⟨x, h, rfl⟩⟩

theorem toTorus_mono : Monotone S.toTorus := fun _ _ h _ hz ↦ by
  obtain ⟨x, hx, hzx⟩ := mem_toTorus.1 hz
  exact mem_toTorus.2 ⟨x, h hx, hzx⟩

@[simp]
theorem toTorus_subset_toTorus_iff : S.toTorus X ⊆ S.toTorus Y ↔ X ⊆ Y :=
  ⟨fun h _ hx ↦ emb_mem_toTorus.1 (h (emb_mem_toTorus.2 hx)), fun h ↦ toTorus_mono h⟩

theorem toTorus_injective : Function.Injective S.toTorus := fun _ _ h ↦
  (toTorus_subset_toTorus_iff.1 h.le).antisymm (toTorus_subset_toTorus_iff.1 h.ge)

@[simp]
theorem toTorus_empty : S.toTorus ∅ = ∅ := by
  simp [toTorus]

/-- The cells of the fine sites cover the torus. -/
@[simp]
theorem toTorus_univ : S.toTorus Finset.univ = univ := by
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨y, hy, hz⟩ := Δ_cover (k := S.k) (m := S.mT) S.L_pos 0 z
  rw [← S.range_emb] at hy
  obtain ⟨x, rfl⟩ := hy
  exact mem_toTorus.2 ⟨x, Finset.mem_univ x, hz⟩

/-- The complement of the closed union of the cells of `X` lies in the closed union of the cells of
the complement of `X` (which is its closure). -/
theorem compl_toTorus_subset (X : Finset (Site S.size)) : (S.toTorus X)ᶜ ⊆ S.toTorus Xᶜ := by
  intro z hz
  obtain ⟨x, -, hx⟩ := mem_toTorus.1 (S.toTorus_univ.symm ▸ mem_univ z : z ∈ S.toTorus .univ)
  exact mem_toTorus.2 ⟨x, Finset.mem_compl.2 fun h ↦ hz (mem_toTorus.2 ⟨x, h, hx⟩), hx⟩

/-- **The distance of two closed unions of cells**: if the sites of `X` and `Y` satisfy
`|x - y|_∞ - 1 ≥ d` (`CoreLean.WilsonLoop.DistGE`), then every point of the cells of `X` lies at
the distance at least `d a₀` from every point of the cells of `Y`. -/
theorem le_dist_of_distGE {d : ℕ} (h : DistGE d X Y) {z w : Tor (ellT S.L S.mT)}
    (hz : z ∈ S.toTorus X) (hw : w ∈ S.toTorus Y) : d * eta S.L S.k ≤ dist z w := by
  obtain ⟨x, hx, hzx⟩ := mem_toTorus.1 hz
  obtain ⟨y, hy, hwy⟩ := mem_toTorus.1 hw
  have hd := h x hx y hy
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [Δ, mem_cell, sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul] at hzx hwy
  have tri : ‖S.emb x - S.emb y‖ ≤ ‖z - w‖ + ‖z - S.emb x‖ + ‖w - S.emb y‖ :=
    calc ‖S.emb x - S.emb y‖ = ‖(z - w) - (z - S.emb x) + (w - S.emb y)‖ := by congr 1; abel
      _ ≤ ‖z - w‖ + ‖z - S.emb x‖ + ‖w - S.emb y‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  rw [norm_emb_sub] at tri
  rw [dist_eq_norm]
  rcases Nat.eq_zero_or_pos (Blocks.dinf x y) with h0 | h0
  · rw [show d = 0 by omega, Nat.cast_zero, zero_mul]
    exact norm_nonneg _
  · have hd' : (d : ℝ) + 1 ≤ Blocks.dinf x y := by exact_mod_cast (by omega : d + 1 ≤ _)
    nlinarith

/-! ### The cubes of the grids -/

/-- A fine site lies in a cube of the grid of side `L^e` if and only if it lies in the closed cube
of side `a_e` of the torus centred at the centre of the cube. -/
theorem emb_mem_cell_centre_iff {e : ℕ} (he : e ≤ S.mT + S.k) {c : (S.grid e he).Idx}
    {x : Site S.size} :
    S.emb x ∈ cell (sp S.L S.k e) (S.emb ((S.grid e he).centre c)) ↔ x ∈ (S.grid e he).sites c := by
  rw [sp_eq_natCast_mul_eta, emb_mem_cell_iff S.odd_L.pow, CubeGrid.sites, mem_siteBox, grid_side]

/-- **The cubes of a grid are cubes of the torus**: the cells of the sites of a cube of the grid of
side `L^e` make up the closed cube of side `L^e a₀ = a_e` centred at its centre (Core,
`def:grids`). -/
theorem toTorus_sites {e : ℕ} (he : e ≤ S.mT + S.k) (c : (S.grid e he).Idx) :
    S.toTorus ((S.grid e he).sites c) = cell (sp S.L S.k e) (S.emb ((S.grid e he).centre c)) := by
  have h0 : 0 < sp S.L S.k 0 := sp_pos S.L_pos 0
  have hp : ellT S.L S.mT = (S.size : ℝ) * sp S.L S.k 0 := by
    rw [sp_eq_natCast_mul_eta, pow_zero, Nat.cast_one, one_mul]
    exact ellT_eq_N S.L_pos rfl
  have ha : sp S.L S.k e = ((2 * ((S.L ^ e - 1) / 2) + 1 : ℕ) : ℝ) * sp S.L S.k 0 := by
    have := S.odd_L.pow (n := e)
    rw [show 2 * ((S.L ^ e - 1) / 2) + 1 = S.L ^ e by obtain ⟨t, ht⟩ := this; omega,
      natCast_pow_mul_sp, add_zero]
  have hc : S.emb ((S.grid e he).centre c) ∈ Lat (ellT S.L S.mT) (sp S.L S.k e) :=
    emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl c)
  rw [cell_eq_biUnion h0 (NeZero.pos S.size) hp ha hc]
  ext z
  simp only [mem_toTorus, mem_iUnion, exists_prop, mem_inter_iff]
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨S.emb x, ⟨(S.range_emb.symm ▸ mem_range_self x : S.emb x ∈ T S.L S.k S.mT 0),
      (emb_mem_cell_centre_iff he).2 hx⟩, hz⟩
  · rintro ⟨y, ⟨hy, hyc⟩, hz⟩
    obtain ⟨x, rfl⟩ : y ∈ range S.emb := S.range_emb.symm ▸ hy
    exact ⟨x, (emb_mem_cell_centre_iff he).1 hyc, hz⟩

/-- **A union of cubes of a grid is a union of cubes of the torus**: if `X` is a union of cubes of
the grid of side `L^e`, the closed union of the cells of its sites is the union of the closed cubes
of side `a_e` centred at the centres of the cubes of `X`. -/
theorem toTorus_eq_biUnion_cell {e : ℕ} (he : e ≤ S.mT + S.k) (hX : (S.grid e he).IsUnion X) :
    S.toTorus X = ⋃ c ∈ (S.grid e he).inner X, cell (sp S.L S.k e)
      (S.emb ((S.grid e he).centre c)) := by
  simp_rw [← toTorus_sites he]
  ext z
  simp only [mem_iUnion, mem_toTorus, exists_prop]
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨_, CubeGrid.mem_inner.2 (hX x hx), x, CubeGrid.mem_sites_cubeOf x, hz⟩
  · rintro ⟨c, hc, x, hx, hz⟩
    exact ⟨x, CubeGrid.mem_inner.1 hc hx, hz⟩

end Scales

/-! ### The spacings -/

namespace Scales

variable (S : Scales)

/-- Upstream's spacing `a_j = L^j a₀` (`CoreLean.Lattices.sp`) is `a_j = L^{j - k}`
(`CoreLean.WilsonLoop.Scales.spacing`, Core `eq:spacings`). -/
theorem sp_eq_spacing (j : ℕ) : Lattices.sp S.L S.k j = S.spacing j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
  rw [Lattices.sp, Lattices.eta, spacing, zpow_sub₀ hL, zpow_natCast, zpow_natCast,
    div_eq_mul_inv]

/-- Upstream's fine spacing `a₀ = L^{-k}` is `a₀` of `CoreLean.WilsonLoop.Scales.spacing`. -/
theorem eta_eq_spacing_zero : Lattices.eta S.L S.k = S.spacing 0 := by
  rw [← sp_eq_spacing, Lattices.sp, pow_zero, one_mul]

end Scales

/-! ### A sequence of domains as upstream's `SeqDom` -/

namespace DomainSeq

open Scales

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- `Ω_j` is a union of cubes of the grid of the torus of side `M a_j` (upstream's
`CoreLean.Lattices.SeqDom.cubes`). -/
theorem exists_toTorus_eq_biUnion_cell {j : ℕ} (hj : j ≤ S.k) :
    ∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) ((S.L ^ e : ℕ) * sp S.L S.k j) ∧
      S.toTorus (D.Ω j) = ⋃ c ∈ C, cell ((S.L ^ e : ℕ) * sp S.L S.k j) c := by
  rw [natCast_pow_mul_sp]
  refine ⟨(fun c ↦ S.emb ((S.grid (e + j) (by omega)).centre c)) ''
    ((S.grid (e + j) (by omega)).inner (D.Ω j) : Set _), ?_, ?_⟩
  · rintro _ ⟨c, -, rfl⟩
    exact emb_mem_T_iff.2 (CubeGrid.inLat_centre rfl c)
  · rw [toTorus_eq_biUnion_cell _ (D.isUnion j hj), biUnion_image]
    rfl

/-- **`eq:separation` on the torus**: `R M a_j < dist(Ω_j^c, Ω_{j+1})` for the closed unions of
cells (upstream's `CoreLean.Lattices.SeqDom.sep`).  The distance is at least `(R M L^j + 1) a₀`. -/
theorem lt_setDist_toTorus {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < S.k)
    (h₁ : (S.toTorus (D.Ω j))ᶜ.Nonempty) (h₂ : (S.toTorus (D.Ω (j + 1))).Nonempty) :
    ((R * S.L ^ e : ℕ) : ℝ) * sp S.L S.k j <
      setDist (S.toTorus (D.Ω j))ᶜ (S.toTorus (D.Ω (j + 1))) := by
  refine lt_of_lt_of_le ?_ (le_setDist h₁ h₂ fun z hz w hw ↦
    le_dist_of_distGE (D.sep j hj1 hjk) (compl_toTorus_subset _ hz) hw)
  have he : 0 < eta S.L S.k := eta_pos S.L_pos
  rw [sp_eq_natCast_mul_eta, ← mul_assoc, ← Nat.cast_mul]
  push_cast
  linarith

variable [NeZero R]

/-- **A sequence of domains as upstream's sequence of domains on the torus**
(`CoreLean.Lattices.SeqDom`, Core `def:sequence`): the domains are the closed unions of the cells
of the sites of `Ω_j`, the block size is `M = L^e` (`m_M = e`), and the separation is `R`;
upstream's field `one_le_R` is `[NeZero R]` (the Core assumes `R ≥ 1`). -/
def toSeqDom : SeqDom where
  L := S.L
  L_odd := S.odd_L
  three_le_L := S.three_le_L
  k := S.k
  mT := S.mT
  one_le_mT := S.one_le_mT
  mM := e
  mM_le := he
  R := R
  one_le_R := NeZero.one_le
  Ω j := S.toTorus (D.Ω j)
  Ω_zero := by rw [D.Ω_zero, toTorus_univ]
  Ω_succ j := toTorus_mono (D.Ω_succ_subset j)
  Ω_top j hj := by rw [D.Ω_eq_empty j hj, toTorus_empty]
  cubes j _ hj := D.exists_toTorus_eq_biUnion_cell hj
  sep j hj1 hjk h₁ h₂ := D.lt_setDist_toTorus hj1 hjk h₁ h₂

-- Not `simp`: `L`, `m_𝕋` and `Ω_j` occur in the types of the points and sets of `D.toSeqDom`,
-- and rewriting them there leaves the instances behind (see the implementation notes);
-- `mem_toSeqDom_Ω` is the `simp` form.

theorem toSeqDom_L : D.toSeqDom.L = S.L := rfl
@[simp] theorem toSeqDom_k : D.toSeqDom.k = S.k := rfl
theorem toSeqDom_mT : D.toSeqDom.mT = S.mT := rfl
@[simp] theorem toSeqDom_mM : D.toSeqDom.mM = e := rfl
@[simp] theorem toSeqDom_R : D.toSeqDom.R = R := rfl
theorem toSeqDom_Ω (j : ℕ) : D.toSeqDom.Ω j = S.toTorus (D.Ω j) := rfl

/-- The lattices `T^{(j)}` of `D.toSeqDom` are those of the scales. -/
theorem toSeqDom_TL (j : ℕ) : D.toSeqDom.TL j = T S.L S.k S.mT j := rfl

/-- A point of the torus lies in the domain `Ω_j` of `D.toSeqDom` if and only if it lies in the
closed union of the cells of `Ω_j`. -/
@[simp]
theorem mem_toSeqDom_Ω {j : ℕ} {z : Tor (ellT S.L S.mT)} :
    z ∈ D.toSeqDom.Ω j ↔ z ∈ S.toTorus (D.Ω j) :=
  Iff.rfl

/-- A fine site lies in the domain `Ω_j` of `D.toSeqDom` if and only if it lies in `Ω_j`.  The
membership is read in the torus of `D.toSeqDom`, as in the statements of upstream on `SeqDom`
(see the implementation notes); `emb_mem_toSeqDom_Ω'` is the form of plain `∈`. -/
@[simp]
theorem emb_mem_toSeqDom_Ω {j : ℕ} {x : Site S.size} :
    Membership.mem (α := Tor (ellT D.toSeqDom.L D.toSeqDom.mT)) (D.toSeqDom.Ω j) (S.emb x) ↔
      x ∈ D.Ω j :=
  emb_mem_toTorus

/-- A fine site lies in the domain `Ω_j` of `D.toSeqDom` if and only if it lies in `Ω_j` (the
membership read in the torus of the scales). -/
theorem emb_mem_toSeqDom_Ω' {j : ℕ} {x : Site S.size} : S.emb x ∈ D.toSeqDom.Ω j ↔ x ∈ D.Ω j :=
  emb_mem_toTorus

/-- The fine lattice of `S` is upstream's fine lattice `T^{(0)}` of `D.toSeqDom`, with
`N₀ = nn (hS) m_𝕋 k 0` sites per side. -/
theorem size_eq_N0 : S.size = SequenceAverages.N0 D.toSeqDom :=
  (SequenceAverages.N0_eq D.toSeqDom).symm

/-- Upstream's point `x η` of a site of its fine lattice is the point of the site of the fine
lattice of `S`. -/
theorem ef_eq_emb (x : Site (SequenceAverages.N0 D.toSeqDom)) :
    D.toSeqDom.ef x = S.emb (x.cast D.size_eq_N0.symm) :=
  (emb_cast _ _ _ _ x).symm

/-- A site of upstream's fine lattice lies in the domain `Ω_j` of `D.toSeqDom` if and only if
the corresponding fine site lies in `Ω_j`. -/
@[simp]
theorem ef_mem_toSeqDom_Ω {j : ℕ} {x : Site (SequenceAverages.N0 D.toSeqDom)} :
    D.toSeqDom.ef x ∈ D.toSeqDom.Ω j ↔ x.cast D.size_eq_N0.symm ∈ D.Ω j := by
  rw [ef_eq_emb]
  exact emb_mem_toTorus

/-- A site of upstream's fine lattice lies in the domain `Ω_j` of `D.toSeqDom.toDomSeq` if and
only if the corresponding fine site lies in `Ω_j`. -/
theorem mem_toSeqDom_toDomSeq_Ω {j : ℕ} {x : Site (SequenceAverages.N0 D.toSeqDom)} :
    x ∈ D.toSeqDom.toDomSeq.Ω j ↔ x.cast D.size_eq_N0.symm ∈ D.Ω j := by
  rw [SeqDom.mem_toDomSeq_Ω, ef_mem_toSeqDom_Ω]

/-- **The two routes to upstream's fine-lattice sequences agree**: upstream's
`CoreLean.Lattices.SeqDom.toDomSeq` (`SeqDomFine.lean`) of `D.toSeqDom` is our
`CoreLean.WilsonLoop.DomainSeq.toDomSeq`, transported along `S.size = N₀`.  Both have the domains
of `D` on the fine lattice and `RM = R L^e`. -/
theorem toSeqDom_toDomSeq : D.toSeqDom.toDomSeq = D.toDomSeq.cast D.size_eq_N0 := by
  refine Blocks.DomSeq.ext ?_ ?_ ?_ (funext fun _ ↦ Set.ext fun _ ↦ ?_) ?_
  · rw [Blocks.DomSeq.cast_L]; rfl
  · rw [Blocks.DomSeq.cast_k]; rfl
  · rw [Blocks.DomSeq.cast_mT]; rfl
  · rw [Blocks.DomSeq.mem_cast_Ω, mem_toSeqDom_toDomSeq_Ω]
    rfl
  · rw [Blocks.DomSeq.cast_RM]; rfl

/-! ### The supports on upstream's fine lattice -/

variable {W : Finset (Site S.size)}

/-- The points of the torus of the transported support are those of `W`: upstream's
`SupportedDataFibre` reads the layer bonds of `S.ef '' W`. -/
theorem ef_image_cast :
    D.toSeqDom.ef '' (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) =
      S.emb '' (W : Set (Site S.size)) := by
  rw [image_image]
  refine image_congr fun x _ ↦ ?_
  rw [D.ef_eq_emb, Site.cast_symm_cast]

/-- Upstream's fine spacing `a₀` of `D.toSeqDom` is `a₀` of the scales. -/
theorem a0_toSeqDom : SequenceAverages.a0 D.toSeqDom = S.spacing 0 :=
  S.eta_eq_spacing_zero

/-- Upstream's spacings `a_j` of `D.toSeqDom` are those of the scales. -/
theorem sp_toSeqDom (j : ℕ) : Lattices.sp D.toSeqDom.L D.toSeqDom.k j = S.spacing j :=
  S.sp_eq_spacing j

/-- The transported support in the domain `Ω_j` of `D.toSeqDom.toDomSeq` is the transport of
`W ∩ Ω_j`. -/
theorem image_cast_inter_toDomSeq_Ω (j : ℕ) :
    Site.cast D.size_eq_N0 '' (W : Set (Site S.size)) ∩ D.toSeqDom.toDomSeq.Ω j =
      Site.cast D.size_eq_N0 '' ((W ∩ D.Ω j : Finset (Site S.size)) : Set (Site S.size)) := by
  ext y
  simp only [mem_inter_iff, Site.mem_image_cast, Finset.coe_inter, D.mem_toSeqDom_toDomSeq_Ω,
    Finset.mem_coe]

end DomainSeq

end WilsonLoop

end CoreLean
