module

public import CoreLean.LatticesTorus
public import CoreLean.CubeGeometry
public import CoreLean.CubeGaugeDef
public import CoreLean.LATilde

@[expose] public section

/-! # The good cubes under a grid map: nesting of the cells

BALABAN_CORE.tex, `def:old-terms` and the proof of `prop:localised-action`(ii): a cube of the step at the scale `m` is good
if `□^{∼8} ⊂ Ω_{m+1}`. The domain `Ω_{m+1}` is a union of cubes of `π_{m+1}`, whose side is `L` times that of `π_m`, `L`
odd; a cube of `π_m` whose centre lies in a cube of `π_{m+1}` lies in it (`cell_sub_cell_of_mem`: the centres differ by
a multiple `rs` of the side `s` with `2|r| ≤ L − 1`, `latC_norm`), so a cube of `π_m` lies in `Ω_{m+1}` iff its centre
does (`cell_sub_Omega_iff`). By `tildeIter_cell`, `□^{∼8}` is the cube of half-side `9s` about the corner of `□`, a
union of the cells about the lattice points within `(9 − ½)s` of the corner (`cell_corner_sub_iff`); so a cube of the
step is good iff the cells `s(k + t)`, `t ∈ {−8, …, 9}⁴`, lie in `Ω_{m+1}` (`isGood_iff_box`). Under a grid map, the
domains `Ω_{m+1}`, `m ≤ n`, correspond at the sites of `X̂` (`omega_corr`), so a cube of the step whose `18⁴` cells have
their fine sites in `X̂` is good iff its image is (`isGood_map`).
* `cell_sub_cell_of_mem`, `cell_sub_Omega_iff`, `cell_corner_sub_iff`, `kPt`, `kPt_lat`, `isGood_iff_box`,
  `stepSide_eq`, `omega_corr`, `isGood_map`. -/

open Set
open scoped Classical

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies SequenceAverages RetainedSmallField SequenceIndex LatticePaths StepCubes RetainedUnit

/-- **A cube of a grid whose centre lies in a cube of the grid of an odd multiple `L` of the side lies in it.** -/
lemma cell_sub_cell_of_mem {p s : ℝ} [Fact (0 < p)] {M L : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : p = M * s)
    (hL : Odd L) {c c₁ : Tor p} (hc : c ∈ Lat p s) (hc₁ : c₁ ∈ Lat p s) (hmem : c ∈ cell ((L : ℝ) * s) c₁) :
    cell s c ⊆ cell ((L : ℝ) * s) c₁ := by
  intro x hx
  rw [mem_cell] at hx hmem ⊢
  refine (pi_norm_le_iff_of_nonneg (by have := hs.le; positivity)).2 fun ν => ?_
  have hxν : ‖x ν - c ν‖ ≤ s / 2 := (norm_le_pi_norm (x - c) ν).trans hx
  have hcν : ‖c ν - c₁ ν‖ ≤ (L : ℝ) * s / 2 := (norm_le_pi_norm (c - c₁) ν).trans hmem
  -- the coordinate difference of the centres is a multiple of `s`
  obtain ⟨r, hr⟩ := latC_sub (hc ν) (hc₁ ν)
  obtain ⟨t, ht, hnt, -⟩ := latC_norm hs hM hp r
  have hnorm : ‖c ν - c₁ ν‖ = |(t : ℝ)| * s := by rw [hr, hnt]
  have hcν' : |(t : ℝ)| * s ≤ (L : ℝ) * s / 2 := hnorm ▸ hcν
  have h1 : 2 * |t| ≤ (L : ℤ) := by
    have h2 : (2 * |(t : ℝ)|) * s ≤ (L : ℝ) * s := by linarith only [hcν']
    have h3 : 2 * |(t : ℝ)| ≤ (L : ℝ) := le_of_mul_le_mul_right h2 hs
    have h4 : ((2 * |t| : ℤ) : ℝ) ≤ ((L : ℤ) : ℝ) := by push_cast; exact h3
    exact_mod_cast h4
  have h5 : 2 * |t| ≤ (L : ℤ) - 1 := by
    obtain ⟨l, hl⟩ := hL
    have : (L : ℤ) = 2 * (l : ℤ) + 1 := by rw [hl]; push_cast; ring
    rw [this] at h1 ⊢
    omega
  have h6 : 2 * |(t : ℝ)| ≤ (L : ℝ) - 1 := by
    have : ((2 * |t| : ℤ) : ℝ) ≤ (((L : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast h5
    push_cast at this
    exact this
  have h7 := mul_le_mul_of_nonneg_right h6 hs.le
  calc ‖x ν - c₁ ν‖ = ‖(x ν - c ν) + (c ν - c₁ ν)‖ := by congr 1; abel
    _ ≤ ‖x ν - c ν‖ + ‖c ν - c₁ ν‖ := norm_add_le _ _
    _ ≤ s / 2 + |(t : ℝ)| * s := add_le_add hxν hnorm.le
    _ ≤ (L : ℝ) * s / 2 := by linarith only [h7]

/-- **A cube of `π_m` lies in `Ω_{m+1}` iff its centre does.** -/
lemma cell_sub_Omega_iff (S : SeqDom) {m : ℕ} (hm1 : 1 ≤ m + 1) (hmk : m + 1 ≤ S.k) {M : ℕ} (hM : 0 < M)
    (hp : ellT S.L S.mT = M * stepSide S m) {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (stepSide S m)) :
    cell (stepSide S m) c ⊆ S.Ω (m + 1) ↔ c ∈ S.Ω (m + 1) := by
  have hs : 0 < stepSide S m := stepSide_pos S m
  constructor
  · intro h
    exact h (Metric.mem_closedBall_self (by linarith only [hs]))
  · intro hcΩ
    obtain ⟨C, hCL, hΩ⟩ := S.cubes (m + 1) hm1 hmk
    have hside : ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k (m + 1) = (S.L : ℝ) * stepSide S m := by
      unfold stepSide sp; push_cast; ring
    rw [hΩ, hside] at hcΩ ⊢
    obtain ⟨c₁, hc₁⟩ := Set.mem_iUnion.1 hcΩ
    obtain ⟨hc₁C, hcc₁⟩ := Set.mem_iUnion.1 hc₁
    have hc₁L : c₁ ∈ Lat (ellT S.L S.mT) ((S.L : ℝ) * stepSide S m) := by
      have := hCL hc₁C; rw [hside] at this; exact this
    have hc₁L' : c₁ ∈ Lat (ellT S.L S.mT) (stepSide S m) := lat_subset (q := S.L) rfl hc₁L
    have hsub := cell_sub_cell_of_mem hs hM hp S.L_odd hc hc₁L' hcc₁
    exact hsub.trans (Set.subset_biUnion_of_mem (u := fun c' => cell ((S.L : ℝ) * stepSide S m) c') hc₁C)

/-- **A cube about a corner lies in a union of cells iff the centres of its cells do**: for a set `A` which contains the
cell of each of its lattice points, `cell(2Rs, y) ⊆ A` iff every lattice point within `(R − ½)s` of the corner `y` lies in
`A`. -/
lemma cell_corner_sub_iff {p s : ℝ} [Fact (0 < p)] (hs : 0 < s) {y : Tor p}
    (hy : ∀ ν, CubeGeometry.IsCornerC p s (y ν)) {R : ℕ} (hR : 1 ≤ R) {A : Set (Tor p)}
    (hA : ∀ c ∈ Lat p s, c ∈ A → cell s c ⊆ A) :
    cell (2 * ((R : ℝ) * s)) y ⊆ A ↔ ∀ c ∈ Lat p s, ‖c - y‖ ≤ ((R : ℝ) - 1 / 2) * s → c ∈ A := by
  constructor
  · intro h c _ hcy
    refine h (mem_cell.2 ?_)
    linarith only [hcy, hs]
  · intro h z hz
    rw [mem_cell] at hz
    have hR' : ((R - 1 : ℕ) : ℝ) + 1 = R := by rw [Nat.cast_sub hR]; push_cast; ring
    have hzc : ∀ ν, ‖z ν - y ν‖ ≤ (((R - 1 : ℕ) : ℝ) + 1) * s := fun ν => by
      rw [hR']; exact (norm_le_pi_norm (z - y) ν).trans (by linarith only [hz])
    have hcov := fun ν => CubeGeometry.coord_cover hs (hy ν) (R - 1) (hzc ν)
    choose c hcL hzc' hcy using hcov
    have hcL' : (fun ν => c ν) ∈ Lat p s := fun ν => hcL ν
    have hcy' : ‖(fun ν => c ν) - y‖ ≤ ((R : ℝ) - 1 / 2) * s := by
      refine (pi_norm_le_iff_of_nonneg (by
        have h1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
        exact mul_nonneg (by linarith only [h1]) hs.le)).2 fun ν => ?_
      have := hcy ν
      rw [show ((R - 1 : ℕ) : ℝ) = R - 1 by rw [Nat.cast_sub hR]; push_cast; ring] at this
      show ‖c ν - y ν‖ ≤ _
      linarith only [this]
    refine hA _ hcL' (h _ hcL' hcy') (mem_cell.2 ((pi_norm_le_iff_of_nonneg (by linarith only [hs])).2 fun ν => ?_))
    exact hzc' ν

/-- The lattice point `s k` of a cube of the step at the scale `m`. -/
def kPt (S : SeqDom) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Tor (ellT S.L S.mT) :=
  fun ν => ((stepSide S m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT))

lemma kPt_lat (S : SeqDom) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) :
    kPt S m k ∈ Lat (ellT S.L S.mT) (stepSide S m) := fun ν => ⟨((k ν : ℕ) : ℤ), by unfold kPt; push_cast; ring_nf⟩

/-- **A cube of the step is good iff the cells `s(k + t)`, `t ∈ {−8, …, 9}⁴`, lie in `Ω_{m+1}`.** -/
theorem isGood_iff_box (S : SeqDom) {m : ℕ} (hmk : m + 1 ≤ S.k) {M : ℕ} (hM : 0 < M) (hMe : Even M)
    (hp : ellT S.L S.mT = M * stepSide S m) (k : Fin 4 → Fin (stepQ S m)) :
    IsGood S m k ↔ ∀ t : Fin 4 → ℤ, (∀ ν, -8 ≤ t ν ∧ t ν ≤ 9) →
      kPt S m k + (latVec (stepSide S m) t : Tor (ellT S.L S.mT)) ∈ S.Ω (m + 1) := by
  have hs := stepSide_pos S m
  have hy := cornerPt_isCorner S m k
  have hcube : cube8 S m k = cell (2 * ((((1 + 8 : ℕ)) : ℝ) * stepSide S m)) (cornerPt S m k) := by
    unfold cube8 stepCube
    rw [gridSide_eq_stepSide, show 2 * stepSide S m = 2 * (((1 : ℕ) : ℝ) * stepSide S m) by push_cast; ring]
    exact CubeGeometry.tildeIter_cell S hs hp hMe hy le_rfl 8
  unfold IsGood
  rw [hcube, cell_corner_sub_iff hs hy (by norm_num : 1 ≤ 1 + 8)
    (fun c hc hcA => (cell_sub_Omega_iff S (by omega) hmk hM hp hc).2 hcA)]
  constructor
  · intro h t ht
    refine h _ (add_latVec_mem_lat (kPt_lat S m k) t) ?_
    refine (pi_norm_le_iff_of_nonneg (by push_cast; linarith only [hs])).2 fun ν => ?_
    have e : (kPt S m k + (latVec (stepSide S m) t : Tor (ellT S.L S.mT)) - cornerPt S m k) ν =
        ((((t ν : ℝ) - 1 / 2) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) := by
      show ((stepSide S m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) + (((t ν : ℝ) * stepSide S m : ℝ) :
        AddCircle (ellT S.L S.mT)) - ((stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) = _
      rw [← AddCircle.coe_add, ← AddCircle.coe_sub]
      congr 1; ring
    rw [e]
    refine (norm_coe_le _).trans ?_
    have h1 : (-8 : ℝ) ≤ t ν := by exact_mod_cast (ht ν).1
    have h2 : (t ν : ℝ) ≤ 9 := by exact_mod_cast (ht ν).2
    rw [abs_mul, abs_of_pos hs]
    have h3 : |(t ν : ℝ) - 1 / 2| ≤ 17 / 2 := abs_le.2 ⟨by linarith only [h1], by linarith only [h2]⟩
    push_cast
    have := mul_le_mul_of_nonneg_right h3 hs.le
    linarith only [this]
  · intro h c hc hcy
    -- the coordinates of `c − y` are half-odd multiples of `s`
    have hco := fun ν => CubeGeometry.latC_sub_corner hs hp (hc ν) (hy ν)
    choose a ha hna using hco
    have hbound : ∀ ν, |(a ν : ℝ) + 1 / 2| ≤ 17 / 2 := fun ν => by
      have h1 : ‖c ν - cornerPt S m k ν‖ ≤ ((((1 + 8 : ℕ)) : ℝ) - 1 / 2) * stepSide S m :=
        (norm_le_pi_norm (c - cornerPt S m k) ν).trans hcy
      rw [hna ν] at h1
      push_cast at h1
      have h2 : |(a ν : ℝ) + 1 / 2| * stepSide S m ≤ (17 / 2) * stepSide S m := by linarith only [h1]
      exact le_of_mul_le_mul_right h2 hs
    set t : Fin 4 → ℤ := fun ν => a ν + 1 with htdef
    have ht : ∀ ν, -8 ≤ t ν ∧ t ν ≤ 9 := fun ν => by
      have h := abs_le.1 (hbound ν)
      have h1 : (-9 : ℝ) ≤ a ν := by linarith only [h.1]
      have h2 : (a ν : ℝ) ≤ 8 := by linarith only [h.2]
      have h1' : (-9 : ℤ) ≤ a ν := by exact_mod_cast h1
      have h2' : a ν ≤ 8 := by exact_mod_cast h2
      simp only [htdef]; omega
    have hceq : c = kPt S m k + (latVec (stepSide S m) t : Tor (ellT S.L S.mT)) := by
      funext ν
      have e1 : c ν = cornerPt S m k ν + ((((a ν : ℝ) + 1 / 2) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) := by
        rw [← ha ν]; abel
      rw [e1]
      show ((stepSide S m * (((k ν : ℕ) : ℝ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) +
        ((((a ν : ℝ) + 1 / 2) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT)) =
        ((stepSide S m * ((k ν : ℕ) : ℝ) : ℝ) : AddCircle (ellT S.L S.mT)) +
          (((((a ν + 1 : ℤ)) : ℝ) * stepSide S m : ℝ) : AddCircle (ellT S.L S.mT))
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]
      congr 1; push_cast; ring
    rw [hceq]
    exact h t ht

namespace WGrid

variable {G : WGrid}

/-- **The domains `Ω_{m+1}`, `m ≤ n`, correspond at the sites of `X̂`.** -/
lemma omega_corr {m : ℕ} (hmn : m ≤ G.n) {x : Site (SequenceAverages.N0 G.T)} (hx : x ∈ G.X) :
    G.T'.ef (G.τ.map x) ∈ G.S'.Ω (m + 1) ↔ G.T.ef x ∈ G.S.Ω (m + 1) := by
  rcases Nat.lt_or_ge m G.n with h | h
  · have hc := G.hcorr x hx (m + 1)
    have e : G.T.Ω (m + 1) = G.S.Ω (m + 1) := by
      show (if m + 1 ≤ G.n then G.S.Ω (m + 1) else ∅) = _
      rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have e' : G.T'.Ω (m + 1) = G.S'.Ω (m + 1) := by
      show (if m + 1 ≤ G.n then G.S'.Ω (m + 1) else ∅) = _
      rw [ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    rw [e, e'] at hc
    exact hc
  · have hm : m = G.n := le_antisymm hmn h
    subst hm
    exact G.hOcorr x hx

/-- **A cube of the step at the scale `m ≤ n` is good iff its image is**, when the fine sites of the `18⁴` cells about its
corner lie in `X̂`. -/
theorem isGood_map {m : ℕ} (hmn : m ≤ G.n) (hmk : m + 1 ≤ G.S.k) (hmk' : m + 1 ≤ G.S'.k)
    (hmM : G.S'.mM = G.S.mM)
    {M M' : ℕ} (hM : 0 < M) (hMe : Even M) (hp : ellT G.S.L G.S.mT = M * stepSide G.S m)
    (hM' : 0 < M') (hMe' : Even M') (hp' : ellT G.S'.L G.S'.mT = M' * stepSide G.S' m)
    (k : Fin 4 → Fin (stepQ G.S m)) (k' : Fin 4 → Fin (stepQ G.S' m))
    (hkk : G.cellMap (kPt G.S m k) = kPt G.S' m k')
    (hsm : 2 * (9 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T : ℤ))
    (hsm' : 2 * (9 * (G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) < (SequenceAverages.N0 G.T' : ℤ))
    (hX : ∀ t : Fin 4 → ℤ, (∀ ν, -8 ≤ t ν ∧ t ν ≤ 9) →
      ofs (crd G.T 0 (kPt G.S m k)) (fun ν => ((G.S.L ^ (G.S.mM + m) : ℕ) : ℤ) * t ν) ∈ G.X) :
    IsGood G.S m k ↔ IsGood G.S' m k' := by
  set P : ℕ := G.S.L ^ (G.S.mM + m) with hPdef
  rw [isGood_iff_box G.S hmk hM hMe hp k, isGood_iff_box G.S' hmk' hM' hMe' hp' k']
  have hs : stepSide G.S m = (P : ℝ) * SequenceAverages.a0 G.T := CoreLean.RetainedSmallField.stepSide_eq G.S m
  have hs' : stepSide G.S' m = (P : ℝ) * SequenceAverages.a0 G.T' := by
    rw [CoreLean.RetainedSmallField.stepSide_eq G.S' m, hmM, show G.S'.L = G.S.L from G.hL]; rfl
  have hw : ∀ t : Fin 4 → ℤ, (∀ ν, -8 ≤ t ν ∧ t ν ≤ 9) → ∀ i,
      2 * |(P : ℤ) * t i| < (SequenceAverages.N0 G.T : ℤ) ∧ 2 * |(P : ℤ) * t i| < (SequenceAverages.N0 G.T' : ℤ) :=
    fun t ht i => by
      have hti : |t i| ≤ 9 := abs_le.2 ⟨by linarith only [(ht i).1], (ht i).2⟩
      have hP0 : (0 : ℤ) ≤ (P : ℤ) := Int.natCast_nonneg _
      have h1 : |(P : ℤ) * t i| ≤ 9 * (P : ℤ) := by
        rw [abs_mul, abs_of_nonneg hP0]; have := mul_le_mul_of_nonneg_left hti hP0; linarith only [this]
      constructor <;> linarith only [h1, hsm, hsm']
  have hkL : kPt G.S m k ∈ Lat (ellT G.T.L G.T.mT) ((P : ℝ) * SequenceAverages.a0 G.T) := by
    rw [← hs]; exact kPt_lat G.S m k
  have hy₀ : G.T.ef (crd G.T 0 (kPt G.S m k)) = kPt G.S m k := ef_crd_of_lat G.T hkL
  have h0 : (fun ν : Fin 4 => (P : ℤ) * (0 : Fin 4 → ℤ) ν) = 0 := by funext ν; simp
  have hyX : crd G.T 0 (kPt G.S m k) ∈ G.X := by
    have := hX 0 (fun ν => ⟨by simp only [Pi.zero_apply]; norm_num, by simp only [Pi.zero_apply]; norm_num⟩)
    rwa [h0, GridMaps.ofs_zero] at this
  have hb : ∀ t : Fin 4 → ℤ, (∀ ν, -8 ≤ t ν ∧ t ν ≤ 9) ↔
      ∀ ν, -8 ≤ (t ∘ G.τ.σ.symm) ν ∧ (t ∘ G.τ.σ.symm) ν ≤ 9 := fun t =>
    (G.τ.σ.symm.forall_congr_right (q := fun ν => -8 ≤ t ν ∧ t ν ≤ 9)).symm
  refine Iff.trans (forall_congr' fun t => ?_) ((Equiv.arrowCongr G.τ.σ (Equiv.refl ℤ)).forall_congr_right
    (q := fun t => (∀ ν, -8 ≤ t ν ∧ t ν ≤ 9) →
      kPt G.S' m k' + (latVec (stepSide G.S' m) t : Tor (ellT G.S'.L G.S'.mT)) ∈ G.S'.Ω (m + 1)))
  show _ ↔ ((∀ ν, -8 ≤ (t ∘ G.τ.σ.symm) ν ∧ (t ∘ G.τ.σ.symm) ν ≤ 9) →
      kPt G.S' m k' + (latVec (stepSide G.S' m) (t ∘ G.τ.σ.symm) : Tor (ellT G.S'.L G.S'.mT)) ∈ G.S'.Ω (m + 1))
  refine (imp_congr_right fun ht => ?_).trans (imp_congr_left (hb t))
  obtain hwt := hw t ht
  have e1 : kPt G.S m k + (latVec (stepSide G.S m) t : Tor (ellT G.S.L G.S.mT)) =
      G.T.ef (ofs (crd G.T 0 (kPt G.S m k)) (fun ν => (P : ℤ) * t ν)) := by
    rw [ef_add_latVec G.T _ P t (fun i => (hwt i).1), hy₀, hs]
    rfl
  have e2 : kPt G.S' m k' + (latVec (stepSide G.S' m) (t ∘ G.τ.σ.symm) : Tor (ellT G.S'.L G.S'.mT)) =
      G.T'.ef (G.τ.map (ofs (crd G.T 0 (kPt G.S m k)) (fun ν => (P : ℤ) * t ν))) := by
    refine Eq.trans ?_ (congrArg G.T'.ef (G.τ.map_ofs hyX (hX t ht) (fun i => (hwt i).1) (fun i => (hwt i).2)).symm)
    refine Eq.trans ?_ (ef_add_latVec G.T' _ P (t ∘ G.τ.σ.symm) fun i => (hwt _).2).symm
    rw [hs', ← hkk]
    rfl
  rw [e1, e2]
  exact (omega_corr hmn (hX t ht)).symm

end WGrid

end GridMaps
end CoreLean
