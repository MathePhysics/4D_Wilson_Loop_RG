module

public import CoreLean.WilsonLoop.Core.CoverChains
public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.SupportReach
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.FinerGeometry

/-!
# The supports of the boundary terms

`lem:boundary-geometry`(i), (ii), and (v) (Core, `BALABAN_CORE.tex`), for a label of the order `n` and the region
`Ω_{n+1}` of the step, which keeps a distance of at least `8 M R_{n+1} a_{n+1}` from `Z_n`.

* `CoreLean.dist_centre_apply`: the distance of the centres of two cubes in a coordinate.
* `CubeGrid.cd_le_linSize`: the indices of two cubes of a connected union `X` differ by at most `d(X) + 2`.
* `Label.exists_dinf_le_of_mem_support`: (ii), the first statement, the points of `X^♮` off `X^{∼w}` lie near `Z_j`.
* `Label.exists_link_support`: (i), the chains from the cubes of `Y^♮` to `X̂`.
* `Label.le_card_of_mem_support`: (i), a connected union from `Ω_{n+1}` to a cube off `X^{∼w}` is long.
* `Label.linSize_far`, `Label.linSize_separated`: (ii), the second statement, and (v).
-/

@[expose] public section

open Finset

noncomputable section

/-- **The distance of the centres of two cubes in a coordinate** is the side times the distance of
their indices on the circle. -/
theorem CoreLean.dist_centre_apply {s : ℝ} (hs : 0 < s) {N : ℕ} [NeZero N]
    (c c' : Fin 4 → ZMod N) (μ : Fin 4) :
    dist (centre s N c μ) (centre s N c' μ) = s * Blocks.cd (c μ - c' μ) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  -- the coordinate on the circle
  set t : ℤ := (c μ - c' μ).valMinAbs with ht
  obtain ⟨q, hq⟩ : ∃ q : ℤ, ((c μ).val : ℤ) - (c' μ).val = t + N * q := by
    have h3 : (((((c μ).val : ℤ) - (c' μ).val - t : ℤ)) : ZMod N) = 0 := by
      push_cast; rw [ht, ZMod.coe_valMinAbs]; simp
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h3
    exact ⟨q, by linarith only [hq]⟩
  have h5 : (((s * (c μ).val : ℝ) : AddCircle (s * N)) -
      ((s * (c' μ).val : ℝ) : AddCircle (s * N))) = ((s * t : ℝ) : AddCircle (s * N)) := by
    rw [← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨q, ?_⟩
    have h6 : ((c μ).val : ℝ) - (c' μ).val = t + N * q := by exact_mod_cast hq
    rw [zsmul_eq_mul]
    linear_combination (-s) * h6
  rw [dist_eq_norm]
  refine (congrArg norm h5).trans ?_
  have h7 : |(t : ℝ)| ≤ N / 2 := by
    have h8 := ZMod.natAbs_valMinAbs_le (c μ - c' μ)
    have h9 : (t.natAbs : ℝ) ≤ (N : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num)]
      exact_mod_cast (Nat.mul_le_mul_right 2 h8).trans (Nat.div_mul_le_self _ _)
    rwa [Nat.cast_natAbs, Int.cast_abs] at h9
  rw [(AddCircle.norm_coe_eq_abs_iff _ (by positivity)).2, abs_mul, abs_of_pos hs]
  · unfold Blocks.cd; rw [Nat.cast_natAbs, Int.cast_abs]
  · rw [abs_mul, abs_of_pos hs, abs_of_pos (mul_pos hs hN), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left h7 hs.le

namespace CoreLean.WilsonLoop

open Cubes Blocks

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The diameter of a connected union**: `|c - c'| ≤ d(X) + 2` for the indices of two of its cubes. -/
theorem cd_le_linSize {X : Finset g.Idx} (hX : IsConn X) {c c' : g.Idx} (hc : c ∈ X) (hc' : c' ∈ X) (μ : Fin 4) :
    (cd (c μ - c' μ) : ℝ) ≤ g.linSize X + 2 := by
  have hs : (0 : ℝ) < g.side := by exact_mod_cast g.side_pos
  have hmem : ∀ a ∈ X, CoreLean.centre g.side g.num a ∈ cubes g.side g.num X := fun a ha =>
    Set.mem_iUnion₂.2 ⟨a, ha, Metric.mem_closedBall_self (by positivity)⟩
  have h1 := dist_le_size hs hX (hmem c hc) (hmem c' hc')
  rw [← linSize_eq_size g hX] at h1
  have h2 := (dist_le_pi_dist (CoreLean.centre g.side g.num c) (CoreLean.centre g.side g.num c') μ).trans h1
  rw [dist_centre_apply hs] at h2
  exact le_of_mul_le_mul_left h2 hs

/-- Two points with a distance of at most `r` sides lie in cubes within `r` layers. -/
theorem near_of_dinf_le {r : ℕ} {x y : Site n} (h : dinf x y ≤ r * g.side) : Near r (g.cubeOf x) (g.cubeOf y) := by
  by_contra hne
  have h1 := g.distGE_unionSites (r := r) (X := {g.cubeOf x}) (Y := {g.cubeOf y}) (fun c hc c' hc' => by
    rw [mem_singleton.1 hc, mem_singleton.1 hc']; exact hne) x (mem_unionSites.2 (mem_singleton_self _)) y
    (mem_unionSites.2 (mem_singleton_self _))
  have h2 : dinf x y ≠ 0 := fun h0 => hne (by
    have : x = y := dinf_eq_zero.1 h0
    rw [this]; exact near_refl _ _)
  omega

/-- The distance of two points of cubes within `r` layers. -/
theorem dinf_le_of_near {r : ℕ} {x y : Site n} (h : Near r (g.cubeOf x) (g.cubeOf y)) : dinf x y ≤ (r + 1) * g.side := by
  obtain ⟨z, hz, hxz⟩ := g.exists_cubeOf_eq_dinf_le h
  have hcell : ∀ u : Site n, dinf u (g.centre (g.cubeOf u)) ≤ (g.side - 1) / 2 := fun u => by
    simpa using dinf_centre_le (g := g) (x := u) (c := g.cubeOf u) (r := 0) fun μ => by rw [sub_self]; simp [cd]
  have h1 := hcell z
  have h2 := hcell y
  rw [hz] at h1
  rw [dinf_comm] at h2
  have h3 := dinf_triangle z (g.centre (g.cubeOf y)) y
  have h4 := dinf_triangle x z y
  have h5 := g.side_pos
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The points of a connected union have a distance of at most `(d(X) + 3)` sides. -/
theorem dinf_le_linSize {X : Finset g.Idx} (hX : IsConn X) {x y : Site n} (hx : g.cubeOf x ∈ X) (hy : g.cubeOf y ∈ X) :
    (dinf x y : ℝ) ≤ (g.linSize X + 3) * g.side := by
  set r := dinf (g.cubeOf x) (g.cubeOf y) with hr
  have h1 : (r : ℝ) ≤ g.linSize X + 2 := by
    obtain ⟨μ, -, hμ⟩ := exists_mem_eq_sup univ univ_nonempty fun μ => cd (g.cubeOf x μ - g.cubeOf y μ)
    have e : r = cd (g.cubeOf x μ - g.cubeOf y μ) := hμ
    rw [e]; exact cd_le_linSize hX hx hy μ
  have h2 : (dinf x y : ℝ) ≤ ((r : ℝ) + 1) * g.side := by exact_mod_cast dinf_le_of_near (g := g) (r := r) le_rfl
  exact h2.trans (mul_le_mul_of_nonneg_right (by linarith only [h1]) (Nat.cast_nonneg _))

/-- A cube of the coarser grid which contains a cube of `A`, with `A` in `S`, meets `S`. -/
theorem cover_subset_meeting (h : g.side ∣ G.side) {A : Finset g.Idx} {S : Finset (Site n)} (hA : g.unionSites A ⊆ S) :
    cover g G A ⊆ G.meeting S := fun q hq => by
  obtain ⟨c, hc, rfl⟩ := mem_cover.1 hq
  exact mem_meeting_iff_exists_cubeOf_eq.2 ⟨g.centre c, hA (mem_unionSites.2 (by rwa [cubeOf_centre])),
    cubeOf_centre_eq_parent h c⟩

end CubeGrid

/-! ### The relic boxes -/

/-- An element of `ℤ/n`, `n = s m`, whose arc has the index `P (mod m)` has an integer representative in the arc `P`. -/
theorem exists_lift_arcIdx {m n s : ℕ} [NeZero m] [NeZero n] (h : s * m = n) (hs : Odd s) {a : ZMod n} {P : ℤ}
    (hP : blockIdx s m a = (P : ZMod m)) : ∃ z : ℤ, ((z : ℤ) : ZMod n) = a ∧ arcIdx s z = P := by
  have h1 : (((a.val : ℤ) : ℤ) : ZMod n) = a := by simp
  rw [← h1, blockIdx_intCast h hs] at hP
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hP
  refine ⟨a.val + n * q, by push_cast; simp, ?_⟩
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast hs.pos.ne'
  have e : (a.val : ℤ) + n * q + ((s : ℤ) - 1) / 2 = a.val + ((s : ℤ) - 1) / 2 + (m * q) * s := by
    have hn : (n : ℤ) = s * m := by exact_mod_cast h.symm
    linear_combination q * hn
  unfold arcIdx at hq ⊢
  rw [e, Int.add_mul_ediv_right _ _ hs0]
  linarith only [hq]

/-- **A chain in the enlargement of a box of cubes of a coarser grid** `G'`: two cubes `a`, `a'` of `g` in the two layers
about a box of at most `100` cubes of `G'` a side are joined by a chain of cubes of `g` in these layers, and the cubes of
`G` on it are at most `4 (104 s/Λ + 2)`, `s = G'.side/g.side`. -/
theorem exists_chain_box {n : ℕ} [NeZero n] {g G G' : CubeGrid n} (h : g.side ∣ G.side) (h' : g.side ∣ G'.side)
    {c : G'.Idx} {l : Fin 4 → ℕ} (hl : ∀ μ, 1 ≤ l μ ∧ l μ ≤ 100) {a a' : g.Idx}
    (ha : CubeGrid.parent g G' a ∈ enlargeIter 2 (box c l)) (ha' : CubeGrid.parent g G' a' ∈ enlargeIter 2 (box c l)) :
    ∃ W : Finset g.Idx, IsConn W ∧ a ∈ W ∧ a' ∈ W ∧ (∀ b ∈ W, CubeGrid.parent g G' b ∈ enlargeIter 2 (box c l)) ∧
      #(CubeGrid.cover g G W) ≤ 4 * (104 * (G'.side / g.side) / (G.side / g.side) + 2) := by
  set s := G'.side / g.side with hs
  have hodd : Odd s := CubeGrid.odd_div_side h'
  have hnum : s * G'.num = g.num := CubeGrid.div_side_mul_num h'
  have hs0 : 0 < s := hodd.pos
  -- integer coordinates of the cubes
  have hlift : ∀ b : g.Idx, CubeGrid.parent g G' b ∈ enlargeIter 2 (box c l) →
      ∃ z : Fin 4 → ℤ, (fun μ => ((z μ : ℤ) : ZMod g.num)) = b ∧
        ∀ μ, -2 ≤ arcIdx s (z μ) - (c μ).val ∧ arcIdx s (z μ) - (c μ).val ≤ l μ + 1 := fun b hb => by
    obtain ⟨d, hd, hdb⟩ := mem_enlargeIter.1 hb
    have key : ∀ μ, ∃ z : ℤ, ((z : ℤ) : ZMod g.num) = b μ ∧ -2 ≤ arcIdx s z - (c μ).val ∧
        arcIdx s z - (c μ).val ≤ l μ + 1 := fun μ => by
      obtain ⟨k, hk0, hkl, hk⟩ := mem_arc_iff_exists_int.1 (mem_box.1 hd μ)
      set ε : ℤ := (CubeGrid.parent g G' b μ - d μ).valMinAbs with hε
      have hε2 : ε.natAbs ≤ 2 := near_iff'.1 hdb μ
      obtain ⟨z, hz, hz'⟩ := exists_lift_arcIdx (a := b μ) (P := (c μ).val + k + ε) hnum hodd (by
        show CubeGrid.parent g G' b μ = _
        push_cast
        rw [hε, ZMod.coe_valMinAbs, hk]; simp)
      exact ⟨z, hz, by omega, by omega⟩
    choose z hz using key
    exact ⟨z, funext fun μ => (hz μ).1, fun μ => (hz μ).2⟩
  obtain ⟨z, hz, hzr⟩ := hlift a ha
  obtain ⟨z', hz', hzr'⟩ := hlift a' ha'
  have hbd : ∀ t : ℤ, (s : ℤ) * arcIdx s t ≤ t + ((s : ℤ) - 1) / 2 ∧ t + ((s : ℤ) - 1) / 2 < s * arcIdx s t + s := fun t => by
    have h1 := Int.emod_add_mul_ediv (t + ((s : ℤ) - 1) / 2) s
    have h2 := Int.emod_nonneg (t + ((s : ℤ) - 1) / 2) (by exact_mod_cast hs0.ne' : (s : ℤ) ≠ 0)
    have h3 := Int.emod_lt_of_pos (t + ((s : ℤ) - 1) / 2) (by exact_mod_cast hs0 : (0 : ℤ) < s)
    unfold arcIdx
    constructor <;> linarith only [h1, h2, h3]
  have hD : ∀ μ, (z' μ - z μ).natAbs ≤ 104 * s := fun μ => by
    have h1 := hbd (z μ)
    have h2 := hbd (z' μ)
    have h3 := hzr μ
    have h4 := hzr' μ
    have h5 := (hl μ).2
    have hsZ : (0 : ℤ) ≤ s := Int.natCast_nonneg _
    have h6 : (s : ℤ) * (arcIdx s (z' μ) - arcIdx s (z μ)) ≤ s * 103 := mul_le_mul_of_nonneg_left (by omega) hsZ
    have h7 : (s : ℤ) * (arcIdx s (z μ) - arcIdx s (z' μ)) ≤ s * 103 := mul_le_mul_of_nonneg_left (by omega) hsZ
    rw [mul_sub] at h6 h7
    have h8 : |z' μ - z μ| ≤ 104 * s := abs_le.2 ⟨by linarith only [h1.2, h2.1, h1.1, h2.2, h7],
      by linarith only [h1.2, h2.1, h1.1, h2.2, h6]⟩
    have h9 : ((z' μ - z μ).natAbs : ℤ) ≤ ((104 * s : ℕ) : ℤ) := by rw [Int.natCast_natAbs]; push_cast; exact h8
    exact_mod_cast h9
  obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_coordinate_chain h z z' hD
  rw [hz] at w2
  rw [hz'] at w3
  refine ⟨W, w1, w2, w3, fun b hb => ?_, w5⟩
  obtain ⟨u, hu, rfl⟩ := w4 b hb
  -- the arc of `u` lies in the two layers
  have hur : ∀ μ, -2 ≤ arcIdx s (u μ) - (c μ).val ∧ arcIdx s (u μ) - (c μ).val ≤ l μ + 1 := fun μ => by
    have h1 := arcIdx_mono (s := s) (hu μ).1
    have h2 := arcIdx_mono (s := s) (hu μ).2
    have h3 := hzr μ
    have h4 := hzr' μ
    rcases le_total (z μ) (z' μ) with h5 | h5
    · rw [min_eq_left h5] at h1; rw [max_eq_right h5] at h2; omega
    · rw [min_eq_right h5] at h1; rw [max_eq_left h5] at h2; omega
  set o : Fin 4 → ℤ := fun μ => arcIdx s (u μ) - (c μ).val with ho
  refine mem_enlargeIter.2 ⟨fun μ => c μ + ((max 0 (min (o μ) (l μ - 1)) : ℤ) : ZMod G'.num), mem_box.2 fun μ =>
    mem_arc_iff_exists_int.2 ⟨max 0 (min (o μ) (l μ - 1)), le_max_left _ _, ?_, rfl⟩, near_iff'.2 fun μ => ?_⟩
  · have := (hl μ).1; omega
  · have e : CubeGrid.parent g G' (fun μ => ((u μ : ℤ) : ZMod g.num)) μ -
        (c μ + ((max 0 (min (o μ) (l μ - 1)) : ℤ) : ZMod G'.num)) =
        ((o μ - max 0 (min (o μ) (l μ - 1)) : ℤ) : ZMod G'.num) := by
      show blockIdx s G'.num ((u μ : ℤ) : ZMod g.num) - _ = _
      rw [blockIdx_intCast hnum hodd]
      simp only [ho]
      push_cast
      simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
      ring
    rw [e]
    refine (cd_intCast_le _).trans ?_
    have h1 := hur μ
    have h2 := (hl μ).1
    simp only [ho] at h1 ⊢
    omega

/-! ### The supports of a label -/

namespace Label

variable {C : CubeSystem} {n : ℕ} (ℓ : Label C n) {j : ℕ} {hj : j ≤ C.k} {w k : ℕ} {X : Finset (C.pi j hj).Idx}

theorem mem_nearRelics {S : Finset (Site C.size)} {r : ℕ × Finset (Site C.size)} :
    r ∈ ℓ.nearRelics j S ↔ r ∈ ℓ.relics ∧ r.1 ≤ j ∧ ¬ DistGE 1 S (C.relicPlus r) := by
  classical
  simp [nearRelics]

/-- A point of the support is a point of `X^{∼w}`, of the layers of large fields, or of a set `(X̂^+_{r,j})^{∼(w+3)}`. -/
theorem mem_boundarySupport {x : Site C.size} : x ∈ ℓ.boundarySupport j hj w k X ↔
    x ∈ (C.pi j hj).unionSites (enlargeIter w X) ∨
      x ∈ (C.pi j hj).unionSites (ℓ.largeLayers j hj k (enlargeIter w X)) ∨
        ∃ r ∈ ℓ.nearRelics j ((C.pi j hj).unionSites (enlargeIter w X)),
          x ∈ (C.pi j hj).unionSites (enlargeIter (w + 3) (C.relicCubes j hj r)) := by
  unfold boundarySupport
  rw [mem_union, mem_union, mem_biUnion, or_assoc]

/-- **`lem:boundary-geometry`(ii), the first statement**, in two forms: a point of the support off `X^{∼w}` has a distance
of at most `(R_j + 8) M a_j`, or of at most `2 M R_m a_m + 7 M a_j`, `m ≤ j`, from `Z_j`, and so of at most
`3 M R_j a_j`. -/
theorem exists_dinf_le_of_mem_support (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {x : Site C.size}
    (hx : x ∈ ℓ.boundarySupport j hj w k X) (hxw : x ∉ (C.pi j hj).unionSites (enlargeIter w X)) :
    ∃ z ∈ ℓ.Z j, dinf x z ≤ (2 * C.R j + 8) * (C.M * C.L ^ j) := by
  rcases ℓ.mem_boundarySupport.1 hx with h | h | ⟨r, hr, h⟩
  · exact absurd h hxw
  · obtain ⟨-, z, hz, hxz⟩ := ℓ.exists_dinf_le_of_mem_largeLayers h
    exact ⟨z, hz, hxz.trans (Nat.mul_le_mul_right _ (by omega))⟩
  · obtain ⟨hr1, hr2, -⟩ := ℓ.mem_nearRelics.1 hr
    obtain ⟨-, ⟨z, hz, -, hxz⟩, h1, h2⟩ := ℓ.exists_dinf_le_of_mem_relicLayers hw hr1 hr2 h
    exact ⟨z, h2 (h1 hz), hxz.trans (Nat.mul_le_mul_right _ (by omega))⟩

/-- `R_j ≤ L^{n-j} L R_{n+1}`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.R_le_pow_mul {j n : ℕ} (hjn : j ≤ n) (hn : n + 1 ≤ C.k) :
    C.R j ≤ C.L * C.R (n + 1) * C.L ^ (n - j) := by
  have h1 := C.eR_add_le_of_le (i := n + 1) (hjn.trans (Nat.le_succ n)) hn
  have h2 : C.L * C.R (n + 1) * C.L ^ (n - j) = C.L ^ (1 + C.eR (n + 1) + (n - j)) := by
    unfold CubeSystem.R; rw [pow_add, pow_add, pow_one]
  rw [h2]
  exact Nat.pow_le_pow_right C.L_pos (by omega)

/-- The quotient of the sides of `π_n` and `π_j`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.pi_side_div {j n : ℕ} (hjn : j ≤ n) (hj : j ≤ C.k) (hn : n ≤ C.k) :
    (C.pi n hn).side / (C.pi j hj).side = C.L ^ (n - j) := by
  show C.L ^ (C.eM + n) / C.L ^ (C.eM + j) = _
  rw [Nat.pow_div (Nat.add_le_add_left hjn _) C.L_pos]
  congr 1; omega

variable {hnk : n ≤ C.k}

/-- **The cubes `Y^♮` of `π_n` which meet the support.** -/
def supportCubes (ℓ : Label C n) (hnk : n ≤ C.k) (j : ℕ) (hj : j ≤ C.k) (w k : ℕ) (X : Finset (C.pi j hj).Idx) :
    Finset (C.pi n hnk).Idx := (C.pi n hnk).meeting (ℓ.boundarySupport j hj w k X)

/-- The cubes of the first kind meet the support. -/
theorem firstCubes_subset (hjn : j ≤ n) :
    CubeGrid.cover (C.pi j hj) (C.pi n hnk) (enlargeIter w X) ⊆ ℓ.supportCubes hnk j hj w k X :=
  CubeGrid.cover_subset_meeting (C.pi_side_dvd_pi_of_le hjn hnk) (ℓ.enlargeIter_subset_boundarySupport j hj w k X)

/-- **The links of the cubes of the first kind** (`lem:boundary-geometry`(i)). -/
theorem exists_link_first (hjn : j ≤ n) (hw : w ≤ 3) {q : (C.pi n hnk).Idx}
    (hq : q ∈ CubeGrid.cover (C.pi j hj) (C.pi n hnk) (enlargeIter w X)) :
    ∃ W ⊆ ℓ.supportCubes hnk j hj w k X, IsConn W ∧ q ∈ W ∧
      (W ∩ CubeGrid.cover (C.pi j hj) (C.pi n hnk) X).Nonempty ∧ #W ≤ 13 := by
  have hd := C.pi_side_dvd_pi_of_le hjn hnk
  obtain ⟨c', hc', rfl⟩ := CubeGrid.mem_cover.1 hq
  obtain ⟨c, hc, hcc⟩ := mem_enlargeIter.1 hc'
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_chain_of_near hcc
  exact ⟨CubeGrid.cover _ _ W, (CubeGrid.cover_mono fun a ha => mem_enlargeIter.2 ⟨c, hc, h5 a ha⟩).trans
    (ℓ.firstCubes_subset hjn), CubeGrid.IsConn.cover hd h1, CubeGrid.mem_cover.2 ⟨c', h3, rfl⟩,
    ⟨_, mem_inter.2 ⟨CubeGrid.mem_cover.2 ⟨c, h2, rfl⟩, CubeGrid.mem_cover.2 ⟨c, hc, rfl⟩⟩⟩,
    card_image_le.trans (h4.trans (by omega))⟩

/-- **The links of all the cubes of `Y^♮`** (`lem:boundary-geometry`(i)): at most `416 L R_{n+1} + 74` cubes. -/
theorem exists_link_support (hjn : j ≤ n) (hn : n + 1 ≤ C.k) (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) {q : (C.pi n hnk).Idx}
    (hq : q ∈ ℓ.supportCubes hnk j hj w k X) :
    ∃ W ⊆ ℓ.supportCubes hnk j hj w k X, IsConn W ∧ q ∈ W ∧
      (W ∩ CubeGrid.cover (C.pi j hj) (C.pi n hnk) X).Nonempty ∧ #W ≤ 416 * (C.L * C.R (n + 1)) + 74 := by
  have hd := C.pi_side_dvd_pi_of_le hjn hnk
  have hLpos : 0 < C.L := C.L_pos
  -- it suffices to join `q` to a cube of the first kind
  suffices key : ∃ W ⊆ ℓ.supportCubes hnk j hj w k X, IsConn W ∧ q ∈ W ∧
      (W ∩ CubeGrid.cover (C.pi j hj) (C.pi n hnk) (enlargeIter w X)).Nonempty ∧ #W ≤ 416 * (C.L * C.R (n + 1)) + 61 by
    obtain ⟨W, w1, w2, w3, ⟨p, hp⟩, w5⟩ := key
    obtain ⟨hpW, hp'⟩ := mem_inter.1 hp
    obtain ⟨W', v1, v2, v3, ⟨p', hv⟩, v5⟩ := ℓ.exists_link_first (k := k) hjn hw hp'
    refine ⟨W ∪ W', union_subset w1 v1, IsConn.union w2 v2 ⟨p, mem_inter.2 ⟨hpW, v3⟩⟩, mem_union_left _ w3,
      ⟨p', mem_inter.2 ⟨mem_union_right _ (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩⟩, (card_union_le _ _).trans (by omega)⟩
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hq
  have hpar : CubeGrid.parent (C.pi j hj) (C.pi n hnk) ((C.pi j hj).cubeOf x) = (C.pi n hnk).cubeOf x :=
    CubeGrid.parent_cubeOf hd x
  have hΛ := C.pi_side_div hjn hj hnk
  rcases ℓ.mem_boundarySupport.1 hx with h | h | ⟨r, hr, h⟩
  · exact ⟨{(C.pi n hnk).cubeOf x}, singleton_subset_iff.2 hq, isConn_singleton _, mem_singleton_self _,
      ⟨_, mem_inter.2 ⟨mem_singleton_self _, CubeGrid.mem_cover.2 ⟨_, CubeGrid.mem_unionSites.1 h, hpar⟩⟩⟩, by simp⟩
  · -- the layers of large fields
    obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 h)
    obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_chain_cover_of_near hd hcx
    refine ⟨CubeGrid.cover _ _ W, CubeGrid.cover_subset_meeting hd fun y hy => ℓ.mem_boundarySupport.2 (Or.inr (Or.inl
      (CubeGrid.mem_unionSites.2 (mem_enlargeIter.2 ⟨c, hc, h4 _ (CubeGrid.mem_unionSites.1 hy)⟩)))),
      CubeGrid.IsConn.cover hd h1, CubeGrid.mem_cover.2 ⟨_, h3, hpar⟩, ⟨_, mem_inter.2 ⟨CubeGrid.mem_cover.2 ⟨c, h2, rfl⟩,
        CubeGrid.mem_cover.2 ⟨c, (mem_inter.1 hc).1, rfl⟩⟩⟩, h5.trans ?_⟩
    have h6 : k / ((C.pi n hnk).side / (C.pi j hj).side) ≤ C.L * C.R (n + 1) + 4 := by
      rw [hΛ]
      refine Nat.div_le_of_le_mul ?_
      have h7 := C.R_le_pow_mul hjn hn
      have h8 : 0 < C.L ^ (n - j) := pow_pos hLpos _
      calc k ≤ C.R j + 4 := by omega
        _ ≤ C.L * C.R (n + 1) * C.L ^ (n - j) + 4 * C.L ^ (n - j) := Nat.add_le_add h7 (Nat.le_mul_of_pos_right _ h8)
        _ = _ := by ring
    omega
  · -- the relic regions
    obtain ⟨hr1, hr2, hr3⟩ := ℓ.mem_nearRelics.1 hr
    have hrk : r.1 ≤ C.k := hr2.trans hj
    have hrn : r.1 ≤ n := hr2.trans hjn
    obtain ⟨_, cb, l, hl, hbox⟩ := ℓ.relic_box r hr1
    have hd' : (C.pi r.1 hrk).side ∣ (C.r r.1 hrk).side := C.pi_side_dvd_r hrk
    have hdj : (C.pi r.1 hrk).side ∣ (C.pi j hj).side := C.pi_side_dvd_pi_of_le hr2 hj
    have hdn : (C.pi r.1 hrk).side ∣ (C.pi n hnk).side := C.pi_side_dvd_pi_of_le hrn hnk
    have hplus : ∀ y : Site C.size, y ∈ C.relicPlus r ↔
        CubeGrid.parent (C.pi r.1 hrk) (C.r r.1 hrk) ((C.pi r.1 hrk).cubeOf y) ∈ enlargeIter 2 (box cb l) := fun y => by
      rw [CubeGrid.parent_cubeOf hd', CubeSystem.relicPlus, dite_eq_left hrk, CubeGrid.mem_unionSites]
      conv_lhs => rw [hbox, CubeGrid.inner_unionSites]
    have hrel : ∀ y ∈ C.relicPlus r, (C.pi j hj).cubeOf y ∈ C.relicCubes j hj r := fun y hy =>
      CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, hy, rfl⟩
    have hsupp : ∀ A : Finset (C.pi j hj).Idx, A ⊆ enlargeIter (w + 3) (C.relicCubes j hj r) →
        CubeGrid.cover (C.pi j hj) (C.pi n hnk) A ⊆ ℓ.supportCubes hnk j hj w k X := fun A hA =>
      CubeGrid.cover_subset_meeting hd fun y hy => ℓ.mem_boundarySupport.2 (Or.inr (Or.inr ⟨r, hr,
        CubeGrid.mem_unionSites.2 (hA (CubeGrid.mem_unionSites.1 hy))⟩))
    -- the first chain, from the cube of `x` to a cube of `X̂^+`
    obtain ⟨c0, hc0, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 h)
    obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hc0
    obtain ⟨W₁, a1, a2, a3, a4, a5⟩ := exists_chain_cover_of_near hd hcx
    -- the last chain, to a cube of `X^{∼w}`
    obtain ⟨u, hu, y', hy', huy⟩ : ∃ u ∈ (C.pi j hj).unionSites (enlargeIter w X), ∃ y' ∈ C.relicPlus r, dinf u y' ≤ 1 := by
      unfold DistGE at hr3; push Not at hr3
      obtain ⟨u, hu, y', hy', h9⟩ := hr3
      exact ⟨u, hu, y', hy', by omega⟩
    have hnear : Near 1 ((C.pi j hj).cubeOf y') ((C.pi j hj).cubeOf u) := by
      refine (CubeGrid.near_of_dinf_le (g := C.pi j hj) (r := 1) (huy.trans ?_)).symm
      have := (C.pi j hj).side_pos
      omega
    obtain ⟨W₃, b1, b2, b3, b4, b5⟩ := exists_chain_cover_of_near hd hnear
    -- the chain in the box
    obtain ⟨W₂, e1, e2, e3, e4, e5⟩ := exists_chain_box hdn hd' hl ((hplus y).1 hy) ((hplus y').1 hy')
    have hW₂ : CubeGrid.cover (C.pi r.1 hrk) (C.pi n hnk) W₂ ⊆ ℓ.supportCubes hnk j hj w k X := fun Q hQ => by
      obtain ⟨b, hb, rfl⟩ := CubeGrid.mem_cover.1 hQ
      have h9 : (C.pi r.1 hrk).centre b ∈ C.relicPlus r := (hplus _).2 (by rw [CubeGrid.cubeOf_centre]; exact e4 b hb)
      refine hsupp {(C.pi j hj).cubeOf ((C.pi r.1 hrk).centre b)} (singleton_subset_iff.2 (mem_enlargeIter.2
        ⟨_, hrel _ h9, near_refl _ _⟩)) (CubeGrid.mem_cover.2 ⟨_, mem_singleton_self _, ?_⟩)
      rw [CubeGrid.parent_cubeOf hd, CubeGrid.cubeOf_centre_eq_parent hdn]
    have hy1 : (C.pi n hnk).cubeOf y ∈ CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₁ ∩
        CubeGrid.cover (C.pi r.1 hrk) (C.pi n hnk) W₂ := mem_inter.2 ⟨CubeGrid.mem_cover.2 ⟨_, a2, CubeGrid.parent_cubeOf hd y⟩,
      CubeGrid.mem_cover.2 ⟨_, e2, CubeGrid.parent_cubeOf hdn y⟩⟩
    have hy2 : (C.pi n hnk).cubeOf y' ∈ (CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₁ ∪
        CubeGrid.cover (C.pi r.1 hrk) (C.pi n hnk) W₂) ∩ CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₃ :=
      mem_inter.2 ⟨mem_union_right _ (CubeGrid.mem_cover.2 ⟨_, e3, CubeGrid.parent_cubeOf hdn y'⟩),
        CubeGrid.mem_cover.2 ⟨_, b2, CubeGrid.parent_cubeOf hd y'⟩⟩
    refine ⟨(CubeGrid.cover _ _ W₁ ∪ CubeGrid.cover _ _ W₂) ∪ CubeGrid.cover _ _ W₃, union_subset (union_subset
      (hsupp W₁ fun a ha => mem_enlargeIter.2 ⟨_, hrel y hy, a4 a ha⟩) hW₂)
      (hsupp W₃ fun a ha => mem_enlargeIter.2 ⟨_, hrel y' hy', (b4 a ha).mono (by omega)⟩),
      IsConn.union (IsConn.union (CubeGrid.IsConn.cover hd a1) (CubeGrid.IsConn.cover hdn e1) ⟨_, hy1⟩)
        (CubeGrid.IsConn.cover hd b1) ⟨_, hy2⟩,
      mem_union_left _ (mem_union_left _ (CubeGrid.mem_cover.2 ⟨_, a3, hpar⟩)),
      ⟨(C.pi n hnk).cubeOf u, mem_inter.2 ⟨mem_union_right _ (CubeGrid.mem_cover.2 ⟨_, b3, CubeGrid.parent_cubeOf hd u⟩),
        CubeGrid.mem_cover.2 ⟨_, CubeGrid.mem_unionSites.1 hu, CubeGrid.parent_cubeOf hd u⟩⟩⟩, ?_⟩
    have h10 : 104 * ((C.r r.1 hrk).side / (C.pi r.1 hrk).side) / ((C.pi n hnk).side / (C.pi r.1 hrk).side) ≤
        104 * (C.L * C.R (n + 1)) := by
      rw [C.pi_side_div hrn hrk hnk]
      have h11 : (C.r r.1 hrk).side / (C.pi r.1 hrk).side = C.R r.1 := by
        rw [C.r_side, C.pi_side, show C.M * C.R r.1 * C.L ^ r.1 = C.M * C.L ^ r.1 * C.R r.1 by ring]
        exact Nat.mul_div_cancel_left _ (Nat.mul_pos (pow_pos hLpos _) (pow_pos hLpos _))
      rw [h11]
      refine Nat.div_le_of_le_mul ?_
      calc 104 * C.R r.1 ≤ 104 * (C.L * C.R (n + 1) * C.L ^ (n - r.1)) := Nat.mul_le_mul_left _ (C.R_le_pow_mul hrn hn)
        _ = _ := by ring
    have h12 : (w + 3) / ((C.pi n hnk).side / (C.pi j hj).side) ≤ 6 := (Nat.div_le_self _ _).trans (by omega)
    have h13 : 1 / ((C.pi n hnk).side / (C.pi j hj).side) ≤ 1 := Nat.div_le_self _ _
    have h14 := card_union_le (CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₁ ∪ CubeGrid.cover (C.pi r.1 hrk) (C.pi n hnk) W₂)
      (CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₃)
    have h15 := card_union_le (CubeGrid.cover (C.pi j hj) (C.pi n hnk) W₁) (CubeGrid.cover (C.pi r.1 hrk) (C.pi n hnk) W₂)
    omega

/-- `(2R_j + 8) M a_j ≤ (2 L R_{n+1} + 8) M a_n`. -/
theorem _root_.CoreLean.WilsonLoop.CubeSystem.reach_le (hjn : j ≤ n) (hn : n + 1 ≤ C.k) :
    (2 * C.R j + 8) * (C.M * C.L ^ j) ≤ (2 * (C.L * C.R (n + 1)) + 8) * (C.M * C.L ^ n) := by
  have h1 := CubeSystem.M_mul_R_mul_pow_le (C := C) (i := n + 1) (hjn.trans (Nat.le_succ n)) hn
  have h2 : C.L ^ j ≤ C.L ^ n := Nat.pow_le_pow_right C.L_pos hjn
  have h3 : C.M * C.L ^ j ≤ C.M * C.L ^ n := Nat.mul_le_mul_left _ h2
  calc _ = 2 * (C.M * C.R j * C.L ^ j) + 8 * (C.M * C.L ^ j) := by ring
    _ ≤ 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) + 8 * (C.M * C.L ^ n) := by omega
    _ = _ := by rw [pow_succ]; ring

/-- **The long connected unions** (`lem:boundary-geometry`(i)): a connected union of cubes of `π_n` which contains a cube
of `Y^♮` which is not of the first kind and a cube which touches a cube of `Ω_{n+1}` has at least `6 L R_{n+1} - 10`
cubes. -/
theorem le_card_of_mem_support (hjn : j ≤ n) (hn : n + 1 ≤ C.k) (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4)
    {Ω' : Finset (Site C.size)} (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) Ω' (ℓ.Z n))
    {W : Finset (C.pi n hnk).Idx} (hW : IsConn W) (hWA : (W ∩ enlarge ((C.pi n hnk).meeting Ω')).Nonempty)
    {q : (C.pi n hnk).Idx} (hqW : q ∈ W) (hq : q ∈ ℓ.supportCubes hnk j hj w k X)
    (hq' : q ∉ CubeGrid.cover (C.pi j hj) (C.pi n hnk) (enlargeIter w X)) : 6 * (C.L * C.R (n + 1)) - 10 ≤ #W := by
  obtain ⟨a, ha⟩ := hWA
  obtain ⟨haW, haA⟩ := mem_inter.1 ha
  obtain ⟨b, hb, hba⟩ := mem_enlarge.1 haA
  obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hb
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hq
  have hxw : x ∉ (C.pi j hj).unionSites (enlargeIter w X) := fun h => hq' (CubeGrid.mem_cover.2
    ⟨_, CubeGrid.mem_unionSites.1 h, CubeGrid.parent_cubeOf (C.pi_side_dvd_pi_of_le hjn hnk) x⟩)
  obtain ⟨z, hz, hxz⟩ := ℓ.exists_dinf_le_of_mem_support hw hk hx hxw
  have h1 := hΩ y hy z (ℓ.Z_mono hjn hz)
  have h2 : Near (#W + 1) a ((C.pi n hnk).cubeOf x) := near_iff.2 fun μ => by
    have h3 := CubeGrid.cd_le_linSize hW haW hqW μ
    have h4 := CubeGrid.linSize_le_card_sub_one hW
    have h5 : (cd (a μ - (C.pi n hnk).cubeOf x μ) : ℝ) ≤ ((#W + 1 : ℕ) : ℝ) := by push_cast; linarith only [h3, h4]
    exact_mod_cast h5
  have h3 := CubeGrid.dinf_le_of_near ((Near.trans hba h2))
  rw [C.pi_side] at h3
  have h4 := dinf_triangle y x z
  have h5 := hxz.trans (C.reach_le hjn hn)
  set S := C.M * C.L ^ n with hS
  have h6 : 8 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) = 8 * (C.L * C.R (n + 1)) * S := by rw [hS, pow_succ]; ring
  rw [h6] at h1
  have hS0 : 0 < S := Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hLR : 0 < C.L * C.R (n + 1) := Nat.mul_pos C.L_pos (pow_pos C.L_pos _)
  have h7 : 0 < 8 * (C.L * C.R (n + 1)) * S := Nat.mul_pos (Nat.mul_pos (by norm_num) hLR) hS0
  have h8 : 8 * (C.L * C.R (n + 1)) * S < (1 + (#W + 1) + 1 + (2 * (C.L * C.R (n + 1)) + 8)) * S := by
    rw [Nat.add_mul (1 + (#W + 1) + 1)]; omega
  have h9 := Nat.lt_of_mul_lt_mul_right h8
  omega

/-- **The size of a domain which reaches far**: if `X` has a point with a distance of at most `E` from `z` and `X^{∼w}` one
with a distance of at least `D`, then `D ≤ E + (d_j(X) + 6) M a_j`. -/
theorem dist_le_linSize (hX : IsConn X) (hw : w ≤ 3) {x y z : Site C.size}
    (hx : x ∈ (C.pi j hj).unionSites (enlargeIter w X)) (hy : y ∈ (C.pi j hj).unionSites X) :
    (dinf x z : ℝ) ≤ dinf y z + ((C.pi j hj).linSize X + 6) * (C.M * C.L ^ j : ℕ) := by
  obtain ⟨c, hc, hcx⟩ := mem_enlargeIter.1 (CubeGrid.mem_unionSites.1 hx)
  obtain ⟨p, hp, hxp⟩ := (C.pi j hj).exists_cubeOf_eq_dinf_le hcx.symm
  have h1 := CubeGrid.dinf_le_linSize hX (x := p) (y := y) (hp ▸ hc) (CubeGrid.mem_unionSites.1 hy)
  rw [C.pi_side] at hxp h1
  have h2 : (dinf x p : ℝ) ≤ 3 * (C.M * C.L ^ j : ℕ) := by exact_mod_cast hxp.trans (Nat.mul_le_mul_right _ hw)
  have h3 : (dinf x z : ℝ) ≤ dinf x p + (dinf p y + dinf y z) := by
    exact_mod_cast (dinf_triangle x p z).trans (Nat.add_le_add_left (dinf_triangle p y z) _)
  linarith only [h1, h2, h3]

/-- **The far domains** (`lem:boundary-geometry`(ii), the second statement): if `X` has a point near `Z_j` and the support
one with a distance of more than `3 M R_{n+1} a_{n+1}` from `Z_n`, then `d_j(X) ≥ 6 L^{n+1-j}`. -/
theorem linSize_far (hjn : j ≤ n) (hn : n + 1 ≤ C.k) (hX : IsConn X) (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4)
    (hRj : 11 ≤ C.R j) (hR : 11 ≤ C.R (n + 1)) {y z : Site C.size} (hy : y ∈ (C.pi j hj).unionSites X) (hz : z ∈ ℓ.Z j)
    (hyz : dinf y z ≤ 2 * (C.M * C.R j * C.L ^ j)) {x : Site C.size} (hx : x ∈ ℓ.boundarySupport j hj w k X)
    (hfar : ∀ z ∈ ℓ.Z n, 3 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) < dinf x z) :
    6 * (C.L : ℝ) ^ (n + 1 - j) ≤ (C.pi j hj).linSize X := by
  have hB := CubeSystem.M_mul_R_mul_pow_le (C := C) (i := n + 1) (hjn.trans (Nat.le_succ n)) hn
  have hxw : x ∈ (C.pi j hj).unionSites (enlargeIter w X) := by
    by_contra h
    obtain ⟨z', hz', hxz⟩ := ℓ.exists_dinf_le_of_mem_support hw hk hx h
    have h1 := hfar z' (ℓ.Z_mono hjn hz')
    have h2 : (2 * C.R j + 8) * (C.M * C.L ^ j) ≤ 3 * C.R j * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * C.R j * (C.M * C.L ^ j) = 3 * (C.M * C.R j * C.L ^ j) := by ring
    omega
  have h1 := dist_le_linSize hX hw (z := z) hxw hy
  have h2 : (3 : ℝ) * ((C.M * C.R (n + 1) * C.L ^ (n + 1) : ℕ) : ℝ) < dinf x z := by
    exact_mod_cast hfar z (ℓ.Z_mono hjn hz)
  have h3 : (dinf y z : ℝ) ≤ 2 * ((C.M * C.R (n + 1) * C.L ^ (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hyz.trans (Nat.mul_le_mul_left 2 hB)
  have hm : (0 : ℝ) < ((C.M * C.L ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hsplit : ((C.M * C.R (n + 1) * C.L ^ (n + 1) : ℕ) : ℝ) =
      (C.R (n + 1) * (C.L : ℝ) ^ (n + 1 - j)) * ((C.M * C.L ^ j : ℕ) : ℝ) := by
    have e : C.L ^ (n + 1) = C.L ^ (n + 1 - j) * C.L ^ j := by rw [← pow_add]; congr 1; omega
    rw [e]; push_cast; ring
  have h4 : (C.R (n + 1) * (C.L : ℝ) ^ (n + 1 - j)) * ((C.M * C.L ^ j : ℕ) : ℝ) <
      ((C.pi j hj).linSize X + 6) * ((C.M * C.L ^ j : ℕ) : ℝ) := by
    rw [hsplit] at h2 h3; linarith only [h1, h2, h3]
  have h5 := lt_of_mul_lt_mul_right h4 hm.le
  have h6 : (11 : ℝ) * (C.L : ℝ) ^ (n + 1 - j) ≤ C.R (n + 1) * (C.L : ℝ) ^ (n + 1 - j) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (pow_nonneg (Nat.cast_nonneg _) _)
  have h7 : (3 : ℝ) ≤ (C.L : ℝ) ^ (n + 1 - j) := by
    have h8 : C.L ^ 1 ≤ C.L ^ (n + 1 - j) := Nat.pow_le_pow_right C.L_pos (by omega)
    rw [pow_one] at h8
    exact_mod_cast C.three_le_L.trans h8
  linarith only [h5, h6, h7]

/-- **`lem:boundary-geometry`(v)**: if every point of `Ω_{i'+1}`, `1 ≤ i' < n`, has a distance of at least
`8 M R_{i'+1} a_{i'+1}` from `Z_{i'}`, a domain near `Z_j` whose support has a site in `Ω_i`, `i > j`, has
`d_j(X) ≥ 6 L^{i-j}`. -/
theorem linSize_separated {i : ℕ} (hj1 : 1 ≤ j) (hji : j < i) (hin : i ≤ n) (hX : IsConn X) (hw : w ≤ 3)
    (hk : k ≤ C.R j / 8 + 4) (hRj : 11 ≤ C.R j) (hR : 11 ≤ C.R i)
    (hsep : ∀ i', 1 ≤ i' → i' < n →
      DistGE (8 * (C.M * C.R (i' + 1) * C.L ^ (i' + 1))) (ℓ.Ω (i' + 1)) (ℓ.Z i'))
    {y z : Site C.size} (hy : y ∈ (C.pi j hj).unionSites X) (hz : z ∈ ℓ.Z j)
    (hyz : dinf y z ≤ 2 * (C.M * C.R j * C.L ^ j)) {x : Site C.size} (hx : x ∈ ℓ.boundarySupport j hj w k X)
    (hxi : x ∈ ℓ.Ω i) : 6 * (C.L : ℝ) ^ (i - j) ≤ (C.pi j hj).linSize X := by
  have hik : i ≤ C.k := hin.trans ℓ.ord_le
  have hB := CubeSystem.M_mul_R_mul_pow_le (C := C) (i := i) hji.le hik
  have hB1 := CubeSystem.M_mul_R_mul_pow_le (C := C) (i := j + 1) (Nat.le_succ j) (hji.trans_le hik)
  have hpos := CubeSystem.one_le_M_mul_R_mul_pow (C := C) j
  have hxw : x ∈ (C.pi j hj).unionSites (enlargeIter w X) := by
    by_contra h
    obtain ⟨z', hz', hxz⟩ := ℓ.exists_dinf_le_of_mem_support hw hk hx h
    have h1 := hsep j hj1 (hji.trans_le hin) x (antitone_nat_of_succ_le ℓ.Ω_succ_subset hji hxi) z' hz'
    have h2 : (2 * C.R j + 8) * (C.M * C.L ^ j) ≤ 3 * C.R j * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ (by omega)
    have h3 : 3 * C.R j * (C.M * C.L ^ j) = 3 * (C.M * C.R j * C.L ^ j) := by ring
    omega
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have h0 := hsep i' (by omega) (by omega) x hxi z (ℓ.Z_mono (by omega) hz)
  have h1 := dist_le_linSize hX hw (z := z) hxw hy
  have h2 : (8 : ℝ) * ((C.M * C.R (i' + 1) * C.L ^ (i' + 1) : ℕ) : ℝ) ≤ dinf x z := by
    exact_mod_cast h0.trans (Nat.sub_le _ _)
  have h3 : (dinf y z : ℝ) ≤ 2 * ((C.M * C.R (i' + 1) * C.L ^ (i' + 1) : ℕ) : ℝ) := by
    exact_mod_cast hyz.trans (Nat.mul_le_mul_left 2 hB)
  have hm : (0 : ℝ) < ((C.M * C.L ^ j : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)
  have hsplit : ((C.M * C.R (i' + 1) * C.L ^ (i' + 1) : ℕ) : ℝ) =
      (C.R (i' + 1) * (C.L : ℝ) ^ (i' + 1 - j)) * ((C.M * C.L ^ j : ℕ) : ℝ) := by
    have e : C.L ^ (i' + 1) = C.L ^ (i' + 1 - j) * C.L ^ j := by rw [← pow_add]; congr 1; omega
    rw [e]; push_cast; ring
  have h4 : 6 * (C.R (i' + 1) * (C.L : ℝ) ^ (i' + 1 - j)) * ((C.M * C.L ^ j : ℕ) : ℝ) ≤
      ((C.pi j hj).linSize X + 6) * ((C.M * C.L ^ j : ℕ) : ℝ) := by
    rw [hsplit] at h2 h3; linarith only [h1, h2, h3]
  have h5 := le_of_mul_le_mul_right h4 hm
  have h6 : (11 : ℝ) * (C.L : ℝ) ^ (i' + 1 - j) ≤ C.R (i' + 1) * (C.L : ℝ) ^ (i' + 1 - j) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hR) (pow_nonneg (Nat.cast_nonneg _) _)
  have h7 : (1 : ℝ) ≤ (C.L : ℝ) ^ (i' + 1 - j) := one_le_pow₀ (by exact_mod_cast C.L_pos)
  linarith only [h5, h6, h7]

end Label

end CoreLean.WilsonLoop

end
