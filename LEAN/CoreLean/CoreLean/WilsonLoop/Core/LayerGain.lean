module

public import CoreLean.LayerGain
public import CoreLean.WilsonLoop.Core.ComparisonMove
public import CoreLean.WilsonLoop.Core.PlaquetteComparison
public import CoreLean.WilsonLoop.Core.SequenceSiteDistanceLayers

/-!
# The gain across the layers — `lem:layer-gain`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:layer-gain`) turns the bound
`eq:comparison` of the move of two minimisers, which is in the unit `a_j` of the layer of the site,
into a bound in the unit `a_m` of a coarser layer, whenever the data differ in the layers `i ≥ m`
only: a path from the site to a bond on which the data differ crosses the layers between `j` and
`m`, so that the exponential factor of `eq:comparison` pays for the change of the unit and leaves
the gain `(a_j / a_m)⁵`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.PathsMeet`: every path of the torus between two sites meets `Ω_m`,
  that is, a layer with an index `i ≥ m`.
* `CoreLean.WilsonLoop.DomainSeq.RowPathsMeet`: every path from a site to a bond on which a function
  `B` does not vanish meets `Ω_m`, the hypothesis of the lemma.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.PathsMeet.of_mem`,
  `CoreLean.WilsonLoop.DomainSeq.PathsMeet.of_neighbours`: the two criteria, the end of the path
  lies in `Ω_m`, or the path leaves a set of sites whose neighbours outside it lie in `Ω_m`.
* `CoreLean.WilsonLoop.DomainSeq.PathsMeet.le_siteDist`: `RM (m - j - 1) ≤ d(x, y)` if every path
  from `x ∉ Ω_{j+1}` to `y` meets `Ω_m` (`lem:distance`(ii)).
* `CoreLean.WilsonLoop.comparisonFieldSize_mul_le`: the left side of `eq:comparison` in a coarser
  unit.
* `CoreLean.WilsonLoop.IsComparisonMove.size_le_of_rowPathsMeet`: **`lem:layer-gain`** for a move of
  two minimisers with any constant `C`.
* `CoreLean.WilsonLoop.IsRestrictionComparison.exists_isComparisonMove_layerGain`:
  `lem:layer-gain` with the constant `16 L⁸ B₆ c₁(½, δ₂)` of `eq:layer-gain`, in the setting of
  `prop:comparison`.

## Implementation notes

* **The numbers.**  The Core's rate `δ_⋆` is `¼ min{δ₀, δ₁, δ₂}`, and its block size `M_c` satisfies
  `eq:layer-condition`.  The lemma uses only `0 ≤ δ_⋆`, `4 δ_⋆ ≤ δ₂` and the second condition,
  which are the hypotheses here.  The Core states the condition at the least block size,
  `27 δ_⋆ M_c ≥ 8 log L`; here it is `8 log L ≤ δ_⋆ RM` for the sequence itself, which follows from
  that for `R ≥ 27` and `M ≥ M_c`.  The rate `δ₂` and the constant `B₆` are those of
  `prop:comparison`, which can be taken equal to `BackgroundFieldNumbers.δ₂` and
  `BackgroundFieldNumbers.B₆` of `thm:background-field`
  (`exists_isTorusBackgroundField_comparesAt`); they are chosen before the block size.
* **The index `m`.**  The Core has `j < m`.  For `j ≥ m` the bound is weaker than `eq:comparison`,
  so the statements here have no hypothesis on `m`, and a user need not distinguish the cases.
* **The distance to `S`.**  As in `DomainSeq.RowDistGE`, only the first ends `c'₋` of the bonds
  with `B(c') ≠ 0` enter, both in the hypothesis on the paths and in the distance.  This is weaker
  than the Core's hypothesis on both ends, and the least distance to the first ends is at least the
  Core's `d'(y, S)`.
* **The left side** has the term `a_m³‖Δ_U 𝓗'‖` of `eq:comparison` in addition to the three terms of
  `eq:layer-gain`.

## References

* Core, `lem:layer-gain`, `eq:layer-gain`, `eq:layer-condition`, `prop:comparison`,
  `eq:comparison`, `lem:distance`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

open Finset _root_.CoreLean.GaugeGroup

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices

/-! ### Paths which meet a domain of the sequence -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)

/-- **Every path from `x` to `y` meets a layer with an index `i ≥ m`** (Core, `lem:layer-gain`):
every path of the torus from the site `x` to the site `y` (`TPath`, the paths of the weighted
distance of `def:distance`) has a point in the closed set `Ω_m`, the union of these layers.  The
condition is not vacuous, since any two sites are joined by a path: the weighted distance is finite
(`wdist_ne_top`). -/
def PathsMeet (m : ℕ) (x y : Site S.size) : Prop :=
  ∀ P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y),
    ∃ t ∈ Set.Icc 0 P.T, projT (ellT S.L S.mT) (P.γ t) ∈ S.toTorus (D.Ω m)

/-- **Every path from `y` to the set `S` of the bonds with `B(c') ≠ 0` meets a layer with an index
`i ≥ m`** (Core, the hypothesis of `lem:layer-gain`), for the first ends `c'₋` of these bonds, as in
`DomainSeq.RowDistGE`. -/
def RowPathsMeet {X : Type*} [Zero X] (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → X) (m : ℕ)
    (y : Site S.size) : Prop :=
  ∀ j (hj : j ≤ S.k), ∀ b ∈ D.layerBonds j hj, B j b ≠ 0 →
    D.PathsMeet m y ((S.cells j hj).centre b.2)

variable {D} {m : ℕ} {x y : Site S.size}

/-- **The first criterion** (Core, `lem:layer-gain`, "as it does when these ends lie in such
layers"): a path to a site of `Ω_m` meets `Ω_m`, at its end. -/
theorem PathsMeet.of_mem (hy : y ∈ D.Ω m) : D.PathsMeet m x y := fun P ↦
  ⟨P.T, ⟨P.T_nonneg, le_rfl⟩, by rw [P.stop]; exact Scales.emb_mem_toTorus.2 hy⟩

/-- **The second criterion**: if the sites outside a set `A` which are next to it lie in `Ω_m`, a
path from a site of `A` to a site outside `A` meets `Ω_m`. -/
theorem PathsMeet.of_neighbours {A : Finset (Site S.size)}
    (hA : ∀ u ∈ A, ∀ v ∉ A, Blocks.dinf u v ≤ 1 → v ∈ D.Ω m) (hx : x ∈ A) (hy : y ∉ A) :
    D.PathsMeet m x y := fun P ↦ by
  obtain ⟨t, ht, u, hu, v, hv, huv, hvt⟩ := Scales.exists_mem_Δ_of_path hx hy P
  exact ⟨t, ht, Scales.mem_toTorus.2 ⟨v, hA u hu v hv huv, hvt⟩⟩

variable [NeZero R]

/-- **The weighted distance of a path which meets a coarser layer** (Core, `lem:distance`(ii), as
used in the proof of `lem:layer-gain`): if every path from a site `x` outside `Ω_{j+1}` to `y` meets
`Ω_m`, then `RM (m - j - 1) ≤ d(x, y)`. -/
theorem PathsMeet.le_siteDist (h : D.PathsMeet m x y) {j : ℕ} (hx : x ∉ D.Ω (j + 1)) :
    ((R * S.L ^ e : ℕ) : ℝ) * ((m : ℝ) - j - 1) ≤ D.siteDist x y := by
  obtain hjm | hjm := le_or_gt m j
  · have : (m : ℝ) ≤ j := by exact_mod_cast hjm
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans
      (D.siteDist_nonneg x y)
  set T := D.toSeqDom.toContSeq
  have hTΩ : ∀ i, T.D.Ω i = S.toTorus (D.Ω i) := fun i ↦ D.toSeqDom.D_Ω i
  have hpath : ∀ P : TPath (ellT S.L S.mT) (S.emb x) (S.emb y),
      ENNReal.ofReal (T.RM * 1 * ((m : ℝ) - j - 1)) ≤ wlen T.D P.γ 0 P.T := fun P ↦ by
    obtain ⟨t, ht, hmem⟩ := h P
    have hmk : m ≤ T.D.k := by
      by_contra hk
      rw [D.Ω_eq_empty m (not_le.1 hk), Scales.toTorus_empty] at hmem
      exact hmem
    refine (wlen_ge_layers T.D (R := T.RM) (M := 1) T.sep hjm hmk ?_ ?_
      (P.restr t ht.1)).trans (MeasureTheory.lintegral_mono_set (Set.Icc_subset_Icc_right ht.2))
    · rw [hTΩ]
      exact mt Scales.emb_mem_toTorus.1 hx
    · rwa [hTΩ]
  have hd : D.siteDist x y = (wdist T.D (S.emb x) (S.emb y)).toReal := by
    rw [siteDist, SeqDom.dF, ef_cast_eq_emb, ef_cast_eq_emb]
  rw [hd]
  refine (ENNReal.ofReal_le_iff_le_toReal (wdist_ne_top _ _ _)).1 ?_
  have := le_iInf hpath
  rwa [mul_one] at this

omit [NeZero R] in
/-- The centre of the block of a site of the layer `j` lies outside the domain of the index
`j + 1`. -/
theorem bc_notMem_Ω_sc_succ (x : Site S.size) :
    SmallFieldBlocks.bc D.toDomSeq x ∉ D.Ω (D.toDomSeq.sc x + 1) := fun h ↦ by
  have := (mem_sdiff.1 (D.mem_sdiff_sc (SmallFieldBlocks.bc D.toDomSeq x))).2
  rw [SmallFieldBlocks.sc_bc] at this
  exact this h

/-- **The distance to `S` across the layers** (Core, the proof of `lem:layer-gain`): if every path
from the centre `y` of the block of a site `x` of the scale `j` to `S` meets a layer with an index
`i ≥ m`, then `d'(y, S) ≥ RM (m - j - 1)`. -/
theorem RowPathsMeet.rowDistGE {X : Type*} [Zero X]
    {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → X}
    (h : D.RowPathsMeet B m (SmallFieldBlocks.bc D.toDomSeq x)) :
    D.RowDistGE B (((R * S.L ^ e : ℕ) : ℝ) * ((m : ℝ) - D.toDomSeq.sc x - 1))
      (SmallFieldBlocks.bc D.toDomSeq x) := fun j hj b hb hB ↦
  (h j hj b hb hB).le_siteDist (D.bc_notMem_Ω_sc_succ x)

end DomainSeq

/-! ### The change of the unit -/

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}

/-- **The left side of `eq:comparison` in a coarser unit** (Core, the proof of `lem:layer-gain`): in
the unit `t a`, `t ≥ 1`, it is at most `t³` times that in the unit `a`. -/
theorem comparisonFieldSize_mul_le (U : GField G S.size) (H : Form1 N S.size) {a t : ℝ}
    (ha : 0 ≤ a) (ht : 1 ≤ t) (x : Site S.size) :
    comparisonFieldSize U H (t * a) x ≤ t ^ 3 * comparisonFieldSize U H a x := by
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have h₁ : t ≤ t ^ 3 := le_self_pow₀ ht three_ne_zero
  have h₂ : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht (by norm_num)
  simp only [comparisonFieldSize, mul_pow, mul_add, ← mul_assoc]
  gcongr

/-! ### The gain -/

variable [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {V : GField G S.size} {B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG}

/-- **The gain across the layers** (Core, `lem:layer-gain`, `eq:layer-gain`), for a move of two
minimisers with the bound `eq:comparison` at the constant `C` and the rate `δ`
(`IsComparisonMove`).  Let `0 ≤ δ_⋆`, `4 δ_⋆ ≤ δ` and `8 log L ≤ δ_⋆ RM` (`eq:layer-condition`, the
second condition), let `x` be a site of the scale `j = j(x)` with the centre `y` of its block, and
let every path from `y` to `S`, the set of the bonds on which `B` does not vanish, meet a layer with
an index `i ≥ m`.  If `d'(y, S) ≥ d` and `‖B‖_∞ ≤ β`, then in the unit `a_m`
`a_m‖𝓗'(x)‖ + a_m²‖(∇_U𝓗')(x)‖ + a_m³‖(D^*_U D_U𝓗')(x)‖ + a_m³‖(Δ_U𝓗')(x)‖`
`≤ L⁸ C (a_j/a_m)⁵ e^{-δ_⋆ d} β`.
The arithmetic is upstream's `CoreLean.LayerGain.layer_gain`. -/
theorem IsComparisonMove.size_le_of_rowPathsMeet {a₀ δ C C' : ℝ} {H : Form1 N S.size}
    {hH : ∀ μ x, H μ x ∈ G.lie} {w : Site S.size → G.carrier}
    (h : IsComparisonMove hr hG D W V a₀ δ C C' B H hH w) {δs : ℝ} (hδs : 0 ≤ δs)
    (hδ : 4 * δs ≤ δ) (hlog : 8 * Real.log S.L ≤ δs * ((R * S.L ^ e : ℕ) : ℝ)) {m : ℕ}
    {x : Site S.size} (hm : D.RowPathsMeet B m (SmallFieldBlocks.bc D.toDomSeq x)) {d β : ℝ}
    (hd : D.RowDistGE B d (SmallFieldBlocks.bc D.toDomSeq x))
    (hβ : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) :
    comparisonFieldSize V H (S.spacing m) x ≤
      S.L ^ 8 * C * (S.spacing (D.toDomSeq.sc x) / S.spacing m) ^ 5 *
        Real.exp (-(δs * d)) * β := by
  set j := D.toDomSeq.sc x with hj
  set M : ℝ := ((R * S.L ^ e : ℕ) : ℝ)
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  -- the distance is at least `d₁`, the largest of `0`, `d` and `RM (m - j - 1)`
  set d₁ : ℝ := max (max d 0) (M * ((m : ℝ) - j - 1))
  have hd₁ : D.RowDistGE B d₁ (SmallFieldBlocks.bc D.toDomSeq x) := fun i hi b hb hB ↦
    max_le (hd.max_zero i hi b hb hB) (hm.rowDistGE i hi b hb hB)
  have hd₀ : 0 ≤ d₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hdd₁ : Real.exp (-δs * d₁) ≤ Real.exp (-(δs * d)) := by
    rw [neg_mul]
    gcongr
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hsize := h.size_le_of_rowDistGE hd₁ hβ
  -- `C β ≥ 0`, since the left side is nonnegative
  have hCβ : 0 ≤ C * β := by
    have h₀ := (comparisonFieldSize_nonneg V H (S.spacing_pos _).le x).trans hsize
    rw [mul_right_comm] at h₀
    exact nonneg_of_mul_nonneg_left h₀ (Real.exp_pos _)
  suffices hmain : ∃ q : ℝ, comparisonFieldSize V H (S.spacing m) x ≤
      q * comparisonFieldSize V H (S.spacing j) x ∧ 0 ≤ q ∧
      q * Real.exp (-(δ / 2) * d₁) ≤
        S.L ^ 8 * (S.spacing j / S.spacing m) ^ 5 * Real.exp (-δs * d₁) by
    obtain ⟨q, hq, hq₀, hexp⟩ := hmain
    calc comparisonFieldSize V H (S.spacing m) x
        ≤ q * (C * Real.exp (-(δ / 2 * d₁)) * β) := hq.trans (by gcongr)
      _ = q * Real.exp (-(δ / 2) * d₁) * (C * β) := by rw [neg_mul]; ring
      _ ≤ S.L ^ 8 * (S.spacing j / S.spacing m) ^ 5 * Real.exp (-(δs * d)) * (C * β) := by
        refine mul_le_mul_of_nonneg_right (hexp.trans ?_) hCβ
        have := S.spacing_pos j
        have := S.spacing_pos m
        gcongr
      _ = _ := by ring
  obtain hjm | hmj := lt_or_ge j m
  · -- `j < m`: the unit costs `L^{3(m-j)}`, which the layers pay
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hjm
    have hratio : S.spacing (j + k + 1) = (S.L : ℝ) ^ (k + 1) * S.spacing j := by
      rw [← div_eq_iff (S.spacing_pos j).ne', S.spacing_div_spacing, ← zpow_natCast]
      congr 1
      push_cast
      ring
    refine ⟨((S.L : ℝ) ^ (k + 1)) ^ 3, ?_, by positivity, ?_⟩
    · rw [hratio]
      exact comparisonFieldSize_mul_le V H (S.spacing_pos j).le (one_le_pow₀ hL) x
    · have hgain := LayerGain.layer_gain (L := S.L) (δ₂ := δ) (δs := δs) (Mc := M / 27) (d := d₁)
        (k := k + 1) hL (by omega) hδs (by linarith) hd₀
        (le_trans (le_of_eq (by push_cast; ring)) (le_max_right _ _)) (by linarith)
      have hinv : S.spacing j / S.spacing (j + k + 1) = ((S.L : ℝ) ^ (k + 1))⁻¹ := by
        rw [hratio, div_mul_cancel_right₀ (S.spacing_pos j).ne']
      rwa [hinv, ← pow_mul, mul_comm (k + 1) 3]
  · -- `j ≥ m`: the bound is weaker than `eq:comparison`
    refine ⟨1, ?_, zero_le_one, ?_⟩
    · rw [one_mul]
      exact comparisonFieldSize_mono V H (S.spacing_pos m).le (S.spacing_monotone hmj) x
    · have := S.spacing_pos j
      have := S.spacing_pos m
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (by positivity)
      · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL) (one_le_pow₀
          ((one_le_div (S.spacing_pos m)).2 (S.spacing_monotone hmj)))
      · gcongr
        linarith

/-- **`lem:layer-gain`** (Core) in the setting of `prop:comparison`, with the constant
`16 L⁸ B₆ c₁(½, δ₂)` of `eq:layer-gain`: under the conclusions of the proposition for the second
sequence `D` with the support `W` (`IsRestrictionComparison`), with `2L ≤ RM`, `RM ≥ r₁(½, δ₂)`
and `8 log L ≤ δ_⋆ RM` for a rate `δ_⋆ ≥ 0` with `4 δ_⋆ ≤ δ₂` (all from `eq:layer-condition`), the
form `𝓗'` of the move to the minimal configuration of the data `e^{iB}V'₀`, `‖B‖_∞ ≤ ρ`, satisfies
`eq:layer-gain` at every site `x` and for every `m` such that all paths from the centre of the block
of `x` to the bonds with `B(c') ≠ 0` meet a layer with an index `i ≥ m`. -/
theorem IsRestrictionComparison.exists_isComparisonMove_layerGain [NeZero N]
    {Q : ComparisonConstants} {ε : ℝ}
    (h : IsRestrictionComparison hG hr D W V Q ε) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W) (hc : Q.a₀ ≤ regAvgSmallConst G r S.L)
    (hr1 : D.toSeqDom.toContSeq.r1 (1 / 2) Q.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ)) {δs : ℝ} (hδs : 0 ≤ δs)
    (hδ : 4 * δs ≤ Q.δ₂) (hlog : 8 * Real.log S.L ≤ δs * ((R * S.L ^ e : ℕ) : ℝ))
    (hB : ∀ j b, ‖LieSpace.val (B j b)‖ ≤ Q.ρ) :
    ∃ H hH w, IsComparisonMove hr hG D W V Q.a₀ Q.δ₂
        (16 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂) Q.Ctm B H hH w ∧
      ∀ (m : ℕ) (x : Site S.size) (d β : ℝ),
        D.RowPathsMeet B m (SmallFieldBlocks.bc D.toDomSeq x) →
        D.RowDistGE B d (SmallFieldBlocks.bc D.toDomSeq x) →
        (∀ j b, ‖LieSpace.val (B j b)‖ ≤ β) →
        comparisonFieldSize V H (S.spacing m) x ≤
          16 * S.L ^ 8 * Q.B₆ * D.toSeqDom.toContSeq.c1 (1 / 2) Q.δ₂ *
            (S.spacing (D.toDomSeq.sc x) / S.spacing m) ^ 5 * Real.exp (-(δs * d)) * β := by
  obtain ⟨H, hH, w, hmove⟩ := h.exists_isComparisonMove hRM hW hc hr1 hB
  refine ⟨H, hH, w, hmove, fun m x d β hm hd hβ ↦ ?_⟩
  exact (hmove.size_le_of_rowPathsMeet hδs hδ hlog hm hd hβ).trans_eq (by ring)

end WilsonLoop

end CoreLean
