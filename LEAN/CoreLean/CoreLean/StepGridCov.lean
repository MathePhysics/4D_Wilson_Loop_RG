/-
The property (v) of the new regular terms (BALABAN_CORE.tex, `thm:small-field-step`(i), "the property (v)"): in a step on the
torus with uniform cut-offs, `𝐄^{(n+1)}(rX, r_*q, rz) = 𝐄^{(n+1)}(X, q, z)` for the translations `r` by the vectors of `Ma_{n+1}ℤ⁴`
and the domains `X` with a lift in a cube of a side of less than `½ℓ_𝕋`, and `r_*q` lies in the space of `rX`.

* `exists_lift_margin`: a lift of a site of a union of cubes, with the margin of half a cell in the box;
* `exists_transMap`: the restriction of the translation to `X` is a grid map;
* `fineSet_trans`, `cubeUnion_trans`, `cubeUnion_unique`: the image of a union of cubes;
* `old_rep_map`: the step on the pairs of `prop:activity-locality` at a scale `j ≤ n`, with the transports of the gauge fields.
The theorem is `new_grid_covariant` (StepSymCov).
-/
module

public import CoreLean.StepActGridPair

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N]

/-! ### The translation as a grid map -/

section Trans

variable (S : SeqDom)

/-- **A lift with a margin.** Let a union `X` of cubes of `π_j` be covered by the image of the box `∏[c_μ, c_μ + s]` with
`s < ½ℓ_𝕋`. A fine site of `X` has an integer lift whose cell lies in the box: the segment of the length `η` about the site in
the direction `μ` lies in the cube of the site, and the representatives in the box of its points differ by less than `ℓ_𝕋`. -/
theorem exists_lift_margin {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X)
    {c : Fin 4 → ℝ} {s : ℝ} (hs : s < ellT S.L S.mT / 2)
    (hsub : X ⊆ minimalOrbitCoverProjection S '' {x | ∀ μ, c μ ≤ x μ ∧ x μ ≤ c μ + s})
    {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ X) (μ : Fin 4) :
    ∃ m : ℤ, (m : ZMod (SequenceAverages.N0 S)) = x μ ∧ c μ + eta S.L S.k / 2 ≤ m * eta S.L S.k ∧
      m * eta S.L S.k + eta S.L S.k / 2 ≤ c μ + s := by
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hN0 : 0 < SequenceAverages.N0 S := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN1 : (1 : ℝ) ≤ SequenceAverages.N0 S := by exact_mod_cast hN0
  have hp : eta S.L S.k ≤ ellT S.L S.mT := by rw [hN]; exact le_mul_of_one_le_left he.le hN1
  have hp0 : 0 < ellT S.L S.mT := he.trans_le hp
  -- the segment lies in `X`
  have hseg : ∀ δ : ℝ, |δ| ≤ eta S.L S.k / 2 →
      (fun ν => S.ef x ν + (((if ν = μ then δ else 0 : ℝ)) : AddCircle (ellT S.L S.mT))) ∈ X := by
    intro δ hδ
    obtain ⟨C, hC, hXe⟩ := cubes_odd hX rfl
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hXe ▸ hx)
    obtain ⟨m, hm, hmx⟩ := (block_eq (a' := eta S.L S.k) (H := Blocks.half S.L (S.mM + j)) he hN0 hN rfl (hC hy)).subset
      ⟨ef_mem_lat0 x, hxy⟩
    rw [hXe]
    refine mem_iUnion₂.2 ⟨y, hy, mem_cell.2 ((pi_norm_le_iff_of_nonneg ?_).2 fun ν => ?_)⟩
    · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) zero_le_two
    have e1 : S.ef x ν = y ν + (((m ν : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := (congrFun hmx ν).symm
    have e2 : S.ef x ν + (((if ν = μ then δ else 0 : ℝ)) : AddCircle (ellT S.L S.mT)) - y ν =
        (((m ν : ℝ) * eta S.L S.k + (if ν = μ then δ else 0) : ℝ) : AddCircle (ellT S.L S.mT)) := by
      rw [e1, AddCircle.coe_add]; abel
    show ‖S.ef x ν + (((if ν = μ then δ else 0 : ℝ)) : AddCircle (ellT S.L S.mT)) - y ν‖ ≤ _
    rw [e2]
    refine (norm_coe_le _).trans ((abs_add_le _ _).trans ?_)
    have h1 : |(m ν : ℝ) * eta S.L S.k| ≤ (Blocks.half S.L (S.mM + j) : ℝ) * eta S.L S.k := by
      rw [abs_mul, abs_of_pos he]
      refine mul_le_mul_of_nonneg_right ?_ he.le
      rw [← Int.cast_abs]
      exact_mod_cast hm ν
    have h2 : |(if ν = μ then δ else 0 : ℝ)| ≤ eta S.L S.k / 2 := by
      split_ifs
      · exact hδ
      · rw [abs_zero]; exact (half_pos he).le
    have e3 : ((2 * Blocks.half S.L (S.mM + j) + 1 : ℕ) : ℝ) * eta S.L S.k / 2 =
        (Blocks.half S.L (S.mM + j) : ℝ) * eta S.L S.k + eta S.L S.k / 2 := by push_cast; ring
    exact (add_le_add h1 h2).trans_eq e3.symm
  -- the representatives in the box
  have hrep : ∀ δ : ℝ, |δ| ≤ eta S.L S.k / 2 → ∃ y : ℝ, c μ ≤ y ∧ y ≤ c μ + s ∧
      (y : AddCircle (ellT S.L S.mT)) = S.ef x μ + (δ : AddCircle (ellT S.L S.mT)) := by
    intro δ hδ
    obtain ⟨z, hz, hze⟩ := hsub (hseg δ hδ)
    refine ⟨z μ, (hz μ).1, (hz μ).2, (congrFun hze μ).trans ?_⟩
    show S.ef x μ + (((if μ = μ then δ else 0 : ℝ)) : AddCircle (ellT S.L S.mT)) = _
    rw [ite_eq_left rfl]
  obtain ⟨y0, a0, b0, h0⟩ := hrep 0 (by rw [abs_zero]; exact (half_pos he).le)
  rw [AddCircle.coe_zero, add_zero] at h0
  have hnear : ∀ δ : ℝ, |δ| ≤ eta S.L S.k / 2 → c μ ≤ y0 + δ ∧ y0 + δ ≤ c μ + s := by
    intro δ hδ
    obtain ⟨y, a1, b1, h1⟩ := hrep δ hδ
    have h2 := abs_le.1 hδ
    have e : y = y0 + δ := Cover.eq_of_coe_eq hp0 (by rw [h1, AddCircle.coe_add, h0])
      (abs_lt.2 ⟨by linarith only [a1, b0, hs, hp, h2.2], by linarith only [b1, a0, hs, hp, h2.1]⟩)
    exact e ▸ ⟨a1, b1⟩
  -- the integer
  have h3 : ((y0 - ((x μ).val : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) = 0 := by
    rw [AddCircle.coe_sub, h0]; exact sub_self _
  obtain ⟨r, hr⟩ := (AddCircle.coe_eq_zero_iff (ellT S.L S.mT)).1 h3
  rw [zsmul_eq_mul, hN] at hr
  have e : (((x μ).val + r * SequenceAverages.N0 S : ℤ) : ℝ) * eta S.L S.k = y0 := by
    push_cast
    linear_combination hr
  refine ⟨(x μ).val + r * SequenceAverages.N0 S, ?_, ?_, ?_⟩
  · push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ZMod.natCast_zmod_val]
  · rw [e]
    have h := (hnear (-(eta S.L S.k / 2)) (by rw [abs_neg, abs_of_pos (half_pos he)])).1
    linarith only [h]
  · rw [e]
    exact (hnear (eta S.L S.k / 2) (by rw [abs_of_pos (half_pos he)])).2

/-- **The restriction of a translation to `X` is a grid map** (`def:grid-maps`(i) with `𝕋' = 𝕋`). -/
theorem exists_transMap {n : ℕ} (hj : n < S.k) {X : Set (Tor (ellT S.L S.mT))}
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) (n + 1)) X) (hsm : SmallLift S X)
    {t : Site (SequenceAverages.N0 S)} (ht : Blocks.InLat S.L (S.mM + (n + 1)) t) :
    ∃ τ : GridMap S S n (RetainedSmallField.fineSet S X), τ.σ = 1 ∧ ∀ x, τ.map x = x + t := by
  obtain ⟨c, s, hs, hsub⟩ := hsm
  have he : 0 < eta S.L S.k := eta_pos S.Lpos
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hN0 : 0 < SequenceAverages.N0 S := Nat.pos_of_ne_zero (NeZero.ne _)
  have h : ∀ x ∈ RetainedSmallField.fineSet S X, ∀ μ, ∃ m : ℤ, (m : ZMod (SequenceAverages.N0 S)) = x μ ∧
      c μ + eta S.L S.k / 2 ≤ m * eta S.L S.k ∧ m * eta S.L S.k + eta S.L S.k / 2 ≤ c μ + s :=
    fun x hx μ => exists_lift_margin S hX hs hsub hx μ
  choose! m h1 h2 h3 using h
  obtain ⟨b, hb⟩ : ∃ b, b = s / eta S.L S.k := ⟨_, rfl⟩
  have hbs : s = b * eta S.L S.k := by rw [hb, div_mul_cancel₀ _ he.ne']
  obtain ⟨a, ha⟩ : ∃ a : Fin 4 → ℝ, a = fun μ => c μ / eta S.L S.k := ⟨_, rfl⟩
  have hac : ∀ μ, c μ = a μ * eta S.L S.k := fun μ => by rw [ha]; exact (div_mul_cancel₀ _ he.ne').symm
  have hbN : 2 * b < SequenceAverages.N0 S := by
    rw [hN, hbs] at hs
    refine lt_of_mul_lt_mul_right ?_ he.le
    linarith only [hs]
  have hside : 2 * ⌊b⌋.toNat < SequenceAverages.N0 S := by
    by_contra h
    have h' : (SequenceAverages.N0 S : ℤ) ≤ 2 * ⌊b⌋ := by omega
    have h'' : (SequenceAverages.N0 S : ℝ) ≤ 2 * (⌊b⌋ : ℝ) := by exact_mod_cast h'
    linarith only [h'', Int.floor_le b, hbN]
  refine ⟨{ map := fun x => x + t
            σ := 1
            isId := false
            id_spec := fun h => Bool.noConfusion h
            lift := m
            v := fun μ => ((t μ).val : ℤ)
            corner := fun μ => ⌈a μ + 1 / 2⌉
            side := ⌊b⌋.toNat
            lift_spec := fun _ x hx μ => h1 x hx μ
            lift_box := fun _ x hx μ => ?_
            side_lt := fun _ => ⟨hside, hside⟩
            v_dvd := fun _ μ => ?_
            map_spec := fun _ x hx μ => ?_ }, rfl, fun x => rfl⟩
  · have i2 := h2 x hx μ
    have i3 := h3 x hx μ
    rw [hac μ] at i2 i3
    rw [hbs] at i3
    have j2 : a μ + 1 / 2 ≤ m x μ := le_of_mul_le_mul_right (by linarith only [i2]) he
    have j3 : (m x μ : ℝ) + 1 / 2 ≤ a μ + b := le_of_mul_le_mul_right (by linarith only [i3]) he
    refine ⟨Int.ceil_le.2 j2, ?_⟩
    have k1 : m x μ + 1 - ⌈a μ + 1 / 2⌉ ≤ ⌊b⌋ := by
      refine Int.le_floor.2 ?_
      push_cast
      linarith only [j3, Int.le_ceil (a μ + 1 / 2)]
    have k2 := Int.self_le_toNat ⌊b⌋
    omega
  · obtain ⟨r, hr⟩ := ht μ
    have hd : (S.L ^ (S.mM + (n + 1)) : ℕ) ∣ SequenceAverages.N0 S := StepGrid.pow_dvd_N0 S hj (by omega)
    have h4 : (((t μ).val : ℤ) : ZMod (SequenceAverages.N0 S)) = ((((S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) * r : ℤ) : ZMod _) := by
      rw [← hr, Int.cast_natCast, ZMod.natCast_zmod_val]
    have h5 := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h4
    have h6 : ((S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) ∣ ((S.L ^ (S.mM + (n + 1)) : ℕ) : ℤ) * r - ((t μ).val : ℤ) :=
      (Int.natCast_dvd_natCast.2 hd).trans h5
    exact (dvd_sub_right (dvd_mul_right _ r)).1 h6
  · show x μ + t μ = ((m x μ + ((t μ).val : ℤ) : ℤ) : ZMod (SequenceAverages.N0 S))
    rw [← h1 x hx μ]
    push_cast
    rw [ZMod.natCast_zmod_val]

variable {S}

/-- The fine sites of the translated set. -/
lemma fineSet_trans (t : Site (SequenceAverages.N0 S)) (Y : Set (Tor (ellT S.L S.mT))) :
    RetainedSmallField.fineSet S ((fun z => z + S.ef t) '' Y) = (fun x => x + t) '' RetainedSmallField.fineSet S Y := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    have e : S.ef (x - t) + S.ef t = S.ef x := by rw [← SFBounds.ef_add, sub_add_cancel]
    have e' : S.ef (x - t) = z := add_right_cancel (e.trans hzx.symm)
    exact ⟨x - t, show S.ef (x - t) ∈ Y from e' ▸ hz, sub_add_cancel x t⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨S.ef y, hy, (SFBounds.ef_add S y t).symm⟩

/-- The translate of a union of cubes by a vector of the lattice of their centres. -/
lemma cubeUnion_trans {s : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S s X) {u : Tor (ellT S.L S.mT)}
    (hu : u ∈ Lat (ellT S.L S.mT) s) : IsCubeUnion S s ((fun z => z + u) '' X) := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨(fun z => z + u) '' C, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ ν
    obtain ⟨r, hr⟩ := hC hc ν
    obtain ⟨r', hr'⟩ := hu ν
    refine ⟨r + r', ?_⟩
    show c ν + u ν = _
    rw [hr, hr', ← AddCircle.coe_add]
    congr 1
    push_cast
    ring
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨c + u, ⟨c, hc, rfl⟩, mem_cell.2 ?_⟩
      show ‖z + u - (c + u)‖ ≤ _
      rw [add_sub_add_right_eq_sub]
      exact mem_cell.1 hzc
    · intro hy
      obtain ⟨_, ⟨c, hc, rfl⟩, hyc⟩ := mem_iUnion₂.1 hy
      refine ⟨y - u, mem_iUnion₂.2 ⟨c, hc, mem_cell.2 ?_⟩, sub_add_cancel y u⟩
      have h := mem_cell.1 hyc
      rwa [show y - (c + u) = y - u - c by abel] at h

/-- A union of cubes of `π_j` is determined by its fine sites, the centres of the cubes being fine sites. -/
lemma cubeUnion_sub {j : ℕ} (hmn : S.mM + j ≤ S.mT + S.k) {X X' : Set (Tor (ellT S.L S.mT))}
    (hX : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X) (hX' : IsCubeUnion S (gridSide S (S.L ^ S.mM) j) X')
    (h : RetainedSmallField.fineSet S X ⊆ RetainedSmallField.fineSet S X') : X ⊆ X' := by
  obtain ⟨C, hC, rfl⟩ := hX
  obtain ⟨C', hC', rfl⟩ := hX'
  intro y hy
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  have hs : 0 ≤ piSide (S := S) S.mM j / 2 := div_nonneg (piSide_pos (S := S) S.mM j).le zero_le_two
  have hcL : c ∈ Lat (ellT S.L S.mT) (piSide (S := S) S.mM j) := hC hc
  have hc0 : S.ef (crd S 0 c) = c := latPt_spec S (m := S.mM) (n := j) hcL
  have hcc : S.ef (crd S 0 c) ∈ cell (piSide (S := S) S.mM j) c := by rw [hc0]; exact Metric.mem_closedBall_self hs
  obtain ⟨c', hc', hcc'⟩ := mem_iUnion₂.1 (h (show S.ef (crd S 0 c) ∈ _ from mem_iUnion₂.2 ⟨c, hc, hcc⟩))
  have e : c = c' := cell_unique (S := S) (m := S.mM) (n := j) hmn hcL (hC' hc') hcc hcc'
  exact mem_iUnion₂.2 ⟨c', hc', e ▸ hyc⟩

/-- The values of the translated pair. -/
lemma translatePair_apply (t : Site (SequenceAverages.N0 S)) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X))
    (h' : (μ, x + t) ∈ supportBondSet S (RetainedSmallField.fineSet S ((fun z => z + S.ef t) '' X))) :
    (translatePair S t q).1 ⟨(μ, x + t), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧ (translatePair S t q).2 ⟨(μ, x + t), h'⟩ = q.2 ⟨(μ, x), h⟩ := by
  constructor
  · show supportedConfigValue S (RetainedSmallField.fineSet S X) q.1 μ (x + t - t) = _
    rw [add_sub_cancel_right]
    exact dite_eq_left h
  · show formValue S X q.2 μ (x + t - t) = _
    rw [add_sub_cancel_right]
    exact dite_eq_left h

end Trans

/-! ### The pairs with corresponding values -/

section Push

variable {G : WGrid} {X : Set (Tor (ellT G.T.L G.T.mT))} {X' : Set (Tor (ellT G.T'.L G.T'.mT))}
  (hXX : RetainedSmallField.fineSet G.T X ⊆ G.X)
  (hXX' : G.τ.map '' RetainedSmallField.fineSet G.T X = RetainedSmallField.fineSet G.T' X')

include hXX hXX' in
/-- Every bond of the image of a set is the image of a bond of the set. -/
lemma _root_.CoreLean.GridMaps.WGrid.exists_bond (b : XBonds G.T' X') :
    ∃ (μ : Fin 4) (x : Site (SequenceAverages.N0 G.T)) (_ : (μ, x) ∈ supportBondSet G.T (RetainedSmallField.fineSet G.T X))
      (h' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (RetainedSmallField.fineSet G.T' X')), b = ⟨(G.τ.σ μ, G.τ.map x), h'⟩ := by
  obtain ⟨⟨μ', y⟩, hb⟩ := b
  obtain ⟨μ, rfl⟩ := G.τ.σ.surjective μ'
  obtain ⟨x, hx, rfl⟩ := hXX'.ge hb.1
  refine ⟨μ, x, (GridMaps.WGrid.supportBond_map_iff hXX (hXX hx) μ).1 ?_, hb, rfl⟩
  rw [hXX']; exact hb

/-- **A pair whose values correspond to those of `q` is the transport of `q`.** -/
lemma _root_.CoreLean.GridMaps.WGrid.eq_pairPush (q : PairOn (N := N) G.T X) (q' : PairOn (N := N) G.T' X')
    (h : ∀ μ x (h : (μ, x) ∈ supportBondSet G.T (RetainedSmallField.fineSet G.T X))
      (h' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (RetainedSmallField.fineSet G.T' X')),
      q'.1 ⟨(G.τ.σ μ, G.τ.map x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧ q'.2 ⟨(G.τ.σ μ, G.τ.map x), h'⟩ = q.2 ⟨(μ, x), h⟩) :
    q' = GridMaps.WGrid.pairPush hXX hXX' q := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_) <;>
    obtain ⟨μ, x, hb, hb', rfl⟩ := GridMaps.WGrid.exists_bond hXX hXX' b
  · exact (h μ x hb hb').1.trans (GridMaps.WGrid.pairPush_corr hXX hXX' q μ x hb hb').1.symm
  · exact (h μ x hb hb').2.trans (GridMaps.WGrid.pairPush_corr hXX hXX' q μ x hb hb').2.symm

/-- **A gauge field whose values correspond to those of the first entry of `q`** is the first entry of the transport. -/
lemma _root_.CoreLean.GridMaps.WGrid.eq_pairPush_fst (q : PairOn (N := N) G.T X)
    (U' : SupportedConfig G.T' (RetainedSmallField.fineSet G.T' X') N)
    (h : ∀ μ x (h : (μ, x) ∈ supportBondSet G.T (RetainedSmallField.fineSet G.T X))
      (h' : (G.τ.σ μ, G.τ.map x) ∈ supportBondSet G.T' (RetainedSmallField.fineSet G.T' X')),
      U' ⟨(G.τ.σ μ, G.τ.map x), h'⟩ = q.1 ⟨(μ, x), h⟩) :
    U' = (GridMaps.WGrid.pairPush hXX hXX' q).1 := by
  refine funext fun b => ?_
  obtain ⟨μ, x, hb, hb', rfl⟩ := GridMaps.WGrid.exists_bond hXX hXX' b
  exact (h μ x hb hb').trans (GridMaps.WGrid.pairPush_corr hXX hXX' q μ x hb hb').1.symm

end Push

/-! ### The old terms -/

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The step on the pairs of `prop:activity-locality`, with `j ≤ n` in the place of `n + 1`**: a grid map of a polymer `W` carries
the representatives of `𝔘^c_j(X'; α₀, α₁)`, `X' ⊂ W` a domain at scale `j`, to representatives of the space of the image, with the transports of their
gauge fields. -/
theorem old_rep_map (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hPG : GridGood G hG hGc hconn (hS R₀) hh P₀) : ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
      {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
      {𝒞' : StepCouplings ρ 𝒢' α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) (X' : FluctStep 𝔫 𝒢' 𝒞'),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM → 𝒢'.Q.Br = 𝒢.Q.Br →
      ∀ {a₀ a₁ : ℝ}, X.SpaceRadii 𝒢.Q.Br a₀ a₁ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (D : ActGrid X.A X'.A W), ∀ j, 1 ≤ j → j ≤ n → ∀ Y ⊆ X.gs W, IsLocDomain 𝒢.S j Y →
      ∀ Y', IsLocDomain 𝒢'.S j Y' → MapsOnto 𝒢 𝒢' D.τ Y Y' → ∀ q U A', PairSpaceRep 𝒢.Q j Y a₀ a₁ a₀ q U A' →
      ∀ (q' : PairOn (N := N) 𝒢'.S Y') (U' : SupportedConfig 𝒢'.S (RetainedSmallField.fineSet 𝒢'.S Y') N), PairCorr 𝒢 𝒢' D.τ q q' →
        RealCorr 𝒢 𝒢' D.τ U U' → ∃ A'', PairSpaceRep 𝒢'.Q j Y' a₀ a₁ a₀ q' U' A'' := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  obtain ⟨r, hr⟩ := GaugeGroup.exists_isLogRadius G
  have hr0 : 0 < r := hr.pos
  have hc := (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.1
  refine ⟨min (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose (Real.log (1 + r) / 3), lt_min hc
    (div_pos (Real.log_pos (by linarith only [hr0])) (by norm_num)), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ _ _ E₀ 𝔫 𝒢 𝒢' 𝒞 𝒞' X X' hγ hϱ₀ hM₀ hBrE α₀ α₁ hR W D j hj1 hjn Y hYW hY Y' hY' hon q U A' hrep
    q' U' hqq hUU
  have hγc := hγ.trans (min_le_left _ _)
  have hγr := hγ.trans (min_le_right _ _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, e_ϱ, -⟩ := id 𝒢.numbers.P_eq
  have hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [𝒢.numbers.layer_eq, e_ϱ]; exact hϱ₀
  have hM : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by rw [𝒢.L_eq, 𝒢.mM_eq, 𝒢.numbers.mc_eq]; exact hM₀
  have hBr := 𝒢.Q.one_le_Br
  have hL1 : (1 : ℝ) ≤ 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have hmM2 := StepMap.two_le_mM hM
  have hs := (hR.le_gamma hBr).1
  have h0 := hR.pos₀
  have h1 := hR.pos₁
  have hB0 : 0 ≤ 𝒢.Q.Br * α₀ := mul_nonneg (zero_le_one.trans hBr) h0.le
  have hM0 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by positivity
  have hBa : α₀ ≤ 𝒢.Q.Br * α₀ := le_mul_of_one_le_left h0.le hBr
  have p0 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀) := mul_nonneg hM0 hB0
  have p1 : 0 ≤ (𝒢.S.L : ℝ) ^ 𝒢.S.mM * α₁ := mul_nonneg hM0 h1.le
  have hc0 : (𝒢.S.L : ℝ) ^ 2 * α₀ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose := by
    have h2 := mul_le_mul (pow_le_pow_right₀ hL1 hmM2) hBa h0.le hM0
    linarith only [h2, hs, hγc, p0, p1]
  have hc1 : (𝒢.S.L : ℝ) * α₁ ≤ (rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose := by
    have h2 := mul_le_mul_of_nonneg_right (le_self_pow₀ hL1 (by omega : 𝒢.S.mM ≠ 0)) h1.le
    linarith only [h2, hs, hγc, p0, p1]
  have hj : n < 𝒢.S.k := 𝒢.step.lt_k
  have hj' : n < 𝒢'.S.k := 𝒢'.step.lt_k
  have hL28 : 28 ≤ 𝒢.S.L := (by norm_num : 28 ≤ 49).trans X.L49
  have hmcM : 𝒢.Q.mc + 1 ≤ 𝒢.S.mM := by
    refine (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 (le_trans ?_ hM)
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hmT : 𝒢.S.mM ≤ 𝒢'.S.mT := (StepGrid.mM_same 𝒢 𝒢').symm.le.trans 𝒢'.S.mM_le
  have hmc' : 𝒢.Q.mc ≤ 𝒢'.S.mT := (Nat.le_succ _).trans (hmcM.trans hmT)
  have hQ' := StepGrid.Q_eq (𝒢 := 𝒢) (𝒢' := 𝒢') hBrE hmc'
  have hhS : hS 𝒢.S = hS R₀ := by
    have h1 := SequenceAverages.L_eq 𝒢.S
    have h2 := SequenceAverages.L_eq R₀
    have h3 := 𝒢.L_eq
    omega
  have hH' : Blocks.half 𝒢.S.L (𝒢.S.mM + j) = Blocks.half 𝒢'.S.L (𝒢'.S.mM + j) := by
    rw [StepGrid.L_same 𝒢 𝒢', StepGrid.mM_same 𝒢 𝒢']
  obtain ⟨C, hC, hYe⟩ := cubes_odd hY.isCubeUnion rfl
  obtain ⟨C₂, hC₂, hYe'⟩ := cubes_odd hY'.isCubeUnion hH'
  have hLj : 𝒢.S.L ^ j ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (by omega)
  have hNj : 4 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢.S :=
    (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hLj 2)).trans_lt (StepGrid.four_lt 𝒢 hj)
  have hNj' : 4 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢'.S := by
    refine (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hLj 2)).trans_lt ?_
    rw [← StepGrid.L_same 𝒢 𝒢']; exact StepGrid.four_lt 𝒢' hj'
  have hwide : ∀ 𝒦 : SeqDom, 10 * 𝒦.L ^ 𝒦.mM < 𝒦.L ^ 𝒦.mT → 𝒦.L = 𝒢.S.L → 𝒦.mM = 𝒢.S.mM →
      10 * 𝒢.S.L ^ 𝒢.Q.mc < 𝒢.S.L ^ 𝒦.mT := fun 𝒦 h e1 e2 => by
    rw [e1, e2] at h
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right 𝒢.S.Lpos ((Nat.le_succ _).trans hmcM))).trans_lt h
  have hMesh : 𝒢.S.L * 𝒢.Q.P.R₂ * 𝒢.S.L ^ 𝒢.Q.P.m₁ ≤ 𝒢.S.L ^ 𝒢.Q.mc := by
    have h := 𝒢.Q.isMc.1.L_mul_R₂_mul_M₁_le
    rw [𝒢.Q.layer_R₂, 𝒢.Q.layer_M₁] at h
    exact_mod_cast h
  have hϱ27 : 𝒢.Q.P.ϱ ≤ ((27 * 𝒢.S.L ^ 𝒢.Q.mc : ℕ) : ℝ) := by
    push_cast
    exact hϱ.trans 𝒢.Q.isMc.1.ϱb_le
  have hSz := GridMaps.WGrid.sizesA D.W 𝒢.wide 𝒢'.wide (StepGrid.mM_same 𝒢 𝒢') hL28 hmM2 hM 𝒢.Q.m₁_le
  have hv : D.W.τ.isId = false → ∀ μ, ((𝒢.S.L ^ (𝒢.S.mM + n) : ℕ) : ℤ) ∣ D.W.τ.v μ := fun h μ =>
    (Int.natCast_dvd_natCast.2 (pow_dvd_pow _ (Nat.le_succ _))).trans (D.τ.v_dvd h μ)
  have ebw : boxWidth 𝒢.S j = 𝒢.S.L ^ (𝒢.S.mM + j) := by unfold boxWidth; rw [← pow_add]
  have hdN' : 𝒢.S.L ^ (𝒢.S.mM + j) ∣ SequenceAverages.N0 𝒢'.S := by
    rw [← StepGrid.L_same 𝒢 𝒢', ← StepGrid.mM_same 𝒢 𝒢']; exact StepGrid.pow_dvd_N0 𝒢'.S hj' (by omega)
  have hlat : ∀ y ∈ D.W.X, (∀ μ, boxWidth 𝒢.S j ∣ (D.W.τ.map y μ).val) → ∀ μ, boxWidth 𝒢.S j ∣ (y μ).val := fun y hy h μ => by
    have h1 := h (D.τ.σ μ)
    rw [ebw] at h1 ⊢
    have hm := D.τ.val_modEq (pow_dvd_pow 𝒢.S.L (by omega : 𝒢.S.mM + j ≤ 𝒢.S.mM + n + 1))
      (StepGrid.pow_dvd_N0 𝒢.S hj (by omega)) hdN' hy μ
    exact Int.natCast_dvd_natCast.1 ((Int.ModEq.dvd_iff hm).1 (Int.natCast_dvd_natCast.2 h1))
  -- the representative and its forms
  obtain ⟨-, K, ψ, p, hdiv⟩ := hrep.second_size
  have hU : ∀ μ x, supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) U μ x ∈ G.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs with hb
    · exact hrep.real_mem _
    · exact G.carrier.one_mem
  have hK : Real.exp (20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀))) - 1 ≤ r := by
    have h2 : 20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀)) ≤ Real.log (1 + r) := by linarith only [hs, hγr, p0, p1]
    have h5 := (Real.exp_le_exp.2 h2).trans_eq (Real.exp_log (by linarith only [hr0]))
    linarith only [h5]
  have hbox : ∀ B : CoverGridBox, PairBox 𝒢.S Y j B → WalkFamilies.BoxGaugeG G 𝒢.S
      (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S Y) U) j B
        (boxSide 𝒢.S j B / sp 𝒢.S.L 𝒢.S.k j * 𝒢.Q.Br * α₀) := fun B hB => by
    refine StepGeometry.boxGaugeG_of_boxGauge hr hU ((sub_le_sub_right (Real.exp_le_exp.2 ?_) 1).trans hK) (hrep.real_boxes B hB)
    have hs := Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos j
    have ha := SequenceAverages.a0_pos 𝒢.S
    have hc : ((Finset.univ.sup B.cells : ℕ) : ℝ) ≤ 20 * 𝒢.S.L := by
      exact_mod_cast Finset.sup_le fun μ _ => hB.1 μ
    have e1 : boxSide 𝒢.S j B / sp 𝒢.S.L 𝒢.S.k j = ((Finset.univ.sup B.cells : ℕ) : ℝ) * (𝒢.S.L : ℝ) ^ 𝒢.S.mM := by
      unfold boxSide gridSide
      push_cast
      field_simp
    have h2 : (𝒢.S.L : ℝ) * a0 𝒢.S ≤ sp 𝒢.S.L 𝒢.S.k j := by
      have h3 : sp 𝒢.S.L 𝒢.S.k 1 ≤ sp 𝒢.S.L 𝒢.S.k j := SeqDom.sp_mono 𝒢.S hj1
      have h4 : sp 𝒢.S.L 𝒢.S.k 1 = (𝒢.S.L : ℝ) * a0 𝒢.S := by unfold sp a0; rw [pow_one]
      linarith only [h3, h4]
    show a0 𝒢.S * (boxSide 𝒢.S j B / sp 𝒢.S.L 𝒢.S.k j * 𝒢.Q.Br * α₀ / sp 𝒢.S.L 𝒢.S.k j) ≤ _
    rw [e1, ← mul_div_assoc, div_le_iff₀ hs]
    calc a0 𝒢.S * (((Finset.univ.sup B.cells : ℕ) : ℝ) * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * 𝒢.Q.Br * α₀)
        = a0 𝒢.S * ((Finset.univ.sup B.cells : ℕ) : ℝ) * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀)) := by ring
      _ ≤ a0 𝒢.S * (20 * 𝒢.S.L) * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc ha.le) p0
      _ = 20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀)) * (𝒢.S.L * a0 𝒢.S) := by ring
      _ ≤ 20 * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM * (𝒢.Q.Br * α₀)) * sp 𝒢.S.L 𝒢.S.k j :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) p0)
  have hskew : ∀ μ ν x, restrK 𝒢.S Y K ν μ x = -restrK 𝒢.S Y K μ ν x := fun μ ν x => by
    unfold restrK
    by_cases hp : μ ≠ ν ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Y) μ ν x
    · rw [ite_eq_left hp, ite_eq_left ⟨Ne.symm hp.1, RetainedSmallField.plaqIn_swap hp.2⟩]
      exact hdiv.K_skew μ ν x hp.1 hp.2
    · have hp' : ¬ (ν ≠ μ ∧ LatticePaths.PlaqIn (RetainedSmallField.fineSet 𝒢.S Y) ν μ x) := fun h' =>
        hp ⟨Ne.symm h'.1, RetainedSmallField.plaqIn_swap h'.2⟩
      rw [ite_eq_right hp, ite_eq_right hp', neg_zero]
  have hN2 : 2 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢.S := by omega
  have hYX : RetainedSmallField.fineSet D.W.T Y ⊆ D.W.X := Set.preimage_mono hYW
  have h := GridMaps.WGrid.rep_push (G := D.W) (Q := 𝒢.Q) (Q' := 𝒢'.Q) (X := Y) (X' := Y') hGc hconn hh hhS
    (StepGrid.mM_same 𝒢 𝒢') hmc' hQ' (good_of_same hP₀ 𝒢.L_eq 𝒢.numbers.P_eq) (hPG.dev.same 𝒢.numbers.P_eq 𝒢.L_eq) hmcM hv
    (hjn.trans (Nat.le_succ n)) (fun i _ hi => hSz.mono (hi.trans (hjn.trans (Nat.le_succ n)))) hMesh hϱ27 (hwide 𝒢.S 𝒢.wide rfl rfl)
    (hwide 𝒢'.S 𝒢'.wide (StepGrid.L_same 𝒢 𝒢') (StepGrid.mM_same 𝒢 𝒢')) hC hC₂ hYe hYe' hYX hon hNj hNj'
    (StepGrid.boxWidth_same _) (StepGrid.boxWidth_odd _) (ebw ▸ hdN') hlat (StepGrid.boxSide_same _) (r := (U, A')) hrep hbox
    (hdiv.congr_forms hN2 (restrK_agree K) (restrψ_agree ψ)) hskew
    ((rep_dev_lieC G hG hGc R₀ P₀ hP₀).choose_spec.2 𝒢.S 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq hϱ hM h0.le h1 hc0 hc1 hrep)
  -- the pair and the representative are the transports
  have e := WGrid.eq_pairPush (G := D.W) hYX hon q q' hqq
  have eU := WGrid.eq_pairPush_fst (G := D.W) hYX hon (U, A') U' hUU
  rw [e, eU]
  exact ⟨_, h.1⟩

end WalkFamilies
end CoreLean
