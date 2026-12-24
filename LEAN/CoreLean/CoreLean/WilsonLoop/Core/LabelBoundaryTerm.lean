module

public import CoreLean.WilsonLoop.Core.BoundaryPotentials
public import CoreLean.WilsonLoop.Core.BoundarySupport
public import CoreLean.WilsonLoop.Core.ScalesDilation

@[expose] public section

/-!
# The boundary terms of a label as terms with links

`lem:boundary-geometry` (Core, `BALABAN_CORE.tex`) for the terms of `prop:boundary-potentials`: for a label `ℓ` of the
order `n` and a sequence of domains `D` with the block size `M` whose domain `Ω_{n+1}` has a distance of at least
`8MR_{n+1}a_{n+1}` from `Z_n`, a boundary term with the support `X^♮` is a `BoundaryTerm`, and with
`d₀ = 4MR_{n+1}L^{n+1}` the near and the far terms satisfy the hypotheses of `BoundarySetting`.

* `activeCubes_subset`: the active cubes are cubes which touch a cube of `Ω_{n+1}`.
* `Label.boundaryTerm`: the term.
* `Label.ball_subset`, `Label.IsNear.dist_le`, `Label.linSize_of_not_isNear`: the distances.
-/

open Finset
open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Cubes Blocks

variable {C : CubeSystem} {n : ℕ} {R₀ : ℕ} [NeZero R₀] (D : DomainSeq C.toScales C.eM C.eM_le_mT R₀)

/-- The cube of a site of upstream's lattice. -/
theorem cubeOf_stepGrid {i : ℕ} (hi : i ≤ C.k) (x : Site C.size) :
    (stepGrid D.toSeqDom hi).cubeOf (x.cast D.size_eq_N0) = (C.pi i hi).cubeOf x :=
  CubeGrid.cubeOf_cast (g := C.pi i hi) (g' := stepGrid D.toSeqDom hi) D.size_eq_N0 rfl rfl x

/-- The torus point of a transported site. -/
theorem ef_cast (x : Site C.size) : D.toSeqDom.ef (x.cast D.size_eq_N0) = C.toScales.emb x := by
  rw [DomainSeq.ef_eq_emb, Site.cast_cast, Site.cast_rfl]

/-- Every site of upstream's lattice is a transported one. -/
theorem exists_cast_eq (x : Site (SequenceAverages.N0 D.toSeqDom)) : ∃ y : Site C.size, y.cast D.size_eq_N0 = x :=
  ⟨x.cast D.size_eq_N0.symm, by rw [Site.cast_cast, Site.cast_rfl]⟩

/-- **The active cubes touch `Ω_{n+1}`** or lie in it. -/
theorem activeCubes_subset (hn : n < C.k) :
    activeCubes D.toSeqDom n ⊆ enlarge ((C.pi n hn.le).meeting (D.Ω (n + 1))) := fun c hc => by
  obtain ⟨b, hb, hbc⟩ := (Finset.mem_filter.1 hc).2
  -- the points of the bond as sites
  have hsite : ∀ z : Site (MultiscaleAverages.nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n), ∃ y : Site C.size,
      levelPoint D.toSeqDom n z = C.toScales.emb y := fun z => by
    have h1 := BlockFormDirichlet.LayerBump.ef_crd0 D.toSeqDom (SFBounds.T_zero_of_mem D.toSeqDom (levelPoint_mem_lattice D.toSeqDom hn.le z))
    obtain ⟨y, hy⟩ := exists_cast_eq D (crd D.toSeqDom 0 (levelPoint D.toSeqDom n z))
    exact ⟨y, by rw [← ef_cast D y, hy, h1]⟩
  obtain ⟨y, hy⟩ := hsite b.2
  have hyc : (C.pi n hn.le).cubeOf y = c := by
    rw [hy, ← ef_cast D y, ef_mem_gset_iff (S := D.toSeqDom) hn.le, cubeOf_stepGrid D hn.le] at hbc
    exact Finset.mem_singleton.1 hbc
  have hsp : sp C.L C.k n = (C.L : ℝ) ^ n * eta C.L C.k := rfl
  have he : 0 < eta C.L C.k := eta_pos C.L_pos
  obtain ⟨y', hy', hyy⟩ : ∃ y' ∈ D.Ω (n + 1), dinf y y' ≤ C.L ^ n := by
    rcases hb with hb | hb
    · rw [hy] at hb
      exact ⟨y, Scales.emb_mem_toTorus.1 hb, by rw [dinf_self]; exact Nat.zero_le _⟩
    · obtain ⟨y', hy'⟩ := hsite (b.2 + unit _ b.1)
      have h1 : dist (C.toScales.emb y) (C.toScales.emb y') ≤ sp C.L C.k n := by
        rw [← hy, ← hy']
        exact dist_levelPoint_succ D.toSeqDom hn.le b.2 b.1
      rw [dist_eq_norm, Scales.norm_emb_sub] at h1
      rw [hy'] at hb
      refine ⟨y', Scales.emb_mem_toTorus.1 hb, ?_⟩
      have h2 : (dinf y y' : ℝ) * eta C.L C.k ≤ (C.L : ℝ) ^ n * eta C.L C.k := h1
      exact_mod_cast le_of_mul_le_mul_right h2 he
  refine mem_enlarge.2 ⟨_, CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨y', hy', rfl⟩, ?_⟩
  rw [← hyc]
  refine CubeGrid.near_of_dinf_le (r := 1) ?_
  rw [dinf_comm, one_mul, C.pi_side]
  exact hyy.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos C.L_pos))

namespace Label

variable {D} (ℓ : Label C n)

/-- **A boundary term of a label** with the domain `X ∈ 𝐃_j`, the width `w`, and the range `k`, as a term with links:
`416 L R_{n+1} + 74` cubes join a cube of the support to the centre, `13` one of `X^{∼w}`. The sites of `dom` lie in the
cubes of `π_n` which meet the support. -/
def boundaryTerm {N : ℕ} [NeZero N] (hn : n + 1 ≤ C.k) (hL : 15 ≤ C.L) (hR : 11 ≤ C.R (n + 1))
    (hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) (D.Ω (n + 1)) (ℓ.Z n)) (a : Fin (n + 1))
    (X : Finset (C.pi a ((Nat.lt_succ_iff.1 a.2).trans (Nat.le_of_succ_le hn))).Idx) (hX : IsConn X) {w k : ℕ} (hw : w ≤ 3)
    (hk : k ≤ C.R a / 8 + 4) (dom inner : Finset (Site C.size)) (hinner : inner ⊆ dom)
    (hdom : ∀ x ∈ dom, ∃ y ∈ ℓ.boundarySupport a _ w k X,
      (C.pi n (Nat.le_of_succ_le hn)).cubeOf x = (C.pi n (Nat.le_of_succ_le hn)).cubeOf y)
    {lay : ℕ} (hlay : lay ≤ n) (Φ : Form1 N (SequenceAverages.N0 D.toSeqDom) → ℂ)
    (hΦ : FormReads (S := D.toSeqDom) (C.toScales.toTorus dom) Φ) :
    BoundaryTerm N D.toSeqDom n (Nat.le_of_succ_le hn) where
  idx := ⟨a, X⟩
  dom := C.toScales.toTorus dom
  inner := C.toScales.toTorus inner
  nat := ℓ.supportCubes (Nat.le_of_succ_le hn) a _ w k X
  lay := lay
  Φ := Φ
  P q := if q ∈ CubeGrid.cover (C.pi a ((Nat.lt_succ_iff.1 a.2).trans (Nat.le_of_succ_le hn)))
    (C.pi n (Nat.le_of_succ_le hn)) (enlargeIter w X) then 12 else 416 * (C.L * C.R (n + 1)) + 73
  Pc := 416 * (C.L * C.R (n + 1)) + 73
  Dc := 6 * (C.L * C.R (n + 1)) - 10
  isConn := hX
  dom_subset x hx := by
    obtain ⟨y, rfl⟩ := exists_cast_eq D x
    rw [ef_cast] at hx
    obtain ⟨z, hz, hyz⟩ := hdom y (Scales.emb_mem_toTorus.1 hx)
    refine (ef_mem_gset_iff (S := D.toSeqDom) (Nat.le_of_succ_le hn)).2 ?_
    rw [cubeOf_stepGrid D (Nat.le_of_succ_le hn), hyz]
    exact CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨z, hz, rfl⟩
  inner_subset := Scales.toTorus_mono hinner
  hat_subset := (CubeGrid.cover_mono (subset_enlargeIter w X)).trans (ℓ.firstCubes_subset (Nat.lt_succ_iff.1 a.2))
  lay_le := hlay
  Pc_le := by
    have h1 : 15 * 11 ≤ C.L * C.R (n + 1) := Nat.mul_le_mul hL hR
    have h2 : 15 * 15 ≤ C.L * C.R (n + 1) := by
      refine Nat.mul_le_mul hL (hL.trans ?_)
      unfold CubeSystem.R at hR ⊢
      refine Nat.le_self_pow (fun h0 => ?_) _
      rw [h0, pow_zero] at hR
      omega
    omega
  P_le q _ := by
    split_ifs
    · omega
    · exact le_rfl
  link q hq := by
    split_ifs with h
    · exact ℓ.exists_link_first (Nat.lt_succ_iff.1 a.2) hw h
    · exact ℓ.exists_link_support (Nat.lt_succ_iff.1 a.2) hn hw hk hq
  le_card W hW hWA q hq hP := by
    obtain ⟨hqW, hqn⟩ := Finset.mem_inter.1 hq
    refine ℓ.le_card_of_mem_support (Nat.lt_succ_iff.1 a.2) hn hw hk hΩ hW
      (hWA.mono (Finset.inter_subset_inter_left (activeCubes_subset D hn))) hqW hqn fun h => ?_
    split_ifs at hP with h'
    · omega
    · exact h' h
  reads := hΦ

/-- `B = M R_{n+1} L^{n+1}`, the number `M R_{n+1} a_{n+1}` in units of the lattice. -/
def reach (C : CubeSystem) (n : ℕ) : ℕ := C.M * C.R (n + 1) * C.L ^ (n + 1)

theorem pow_le_reach : 3 * C.L ^ n + 1 ≤ reach C n := by
  have h1 : 1 ≤ C.M * C.R (n + 1) := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  have h3 : 3 ≤ C.L := C.three_le_L
  have h4 : 1 ≤ C.L ^ n := Nat.pow_pos C.L_pos
  have hM : 3 ≤ C.M := by
    have h5 := C.eM₂_add_two_le
    exact h3.trans (Nat.le_self_pow (by omega) _)
  unfold reach
  calc 3 * C.L ^ n + 1 ≤ 3 * (3 * C.L ^ n) := by omega
    _ ≤ C.M * (C.L * C.L ^ n) := Nat.mul_le_mul hM (Nat.mul_le_mul_right _ h3)
    _ = C.M * 1 * C.L ^ (n + 1) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_pos C.L_pos))

/-- **The points near `Ω_{n+1}` lie in `Ω_n`** (the proof of `lem:boundary-geometry`(iii)): those within the distance
`5MR_{n+1}a_{n+1}` of it. -/
theorem ball_subset (hΩ : DistGE (8 * reach C n) (D.Ω (n + 1)) (ℓ.Z n)) (hΛ : ℓ.Λ n ⊆ D.Ω n) (x : Tor (ellT C.L C.mT)) :
    ∀ z ∈ D.toSeqDom.Ω (n + 1), dist x z < ((4 * reach C n + C.L ^ n : ℕ) : ℝ) * eta C.L C.k → x ∈ D.toSeqDom.Ω n := by
  intro (z : Tor (ellT C.L C.mT)) hz hxz
  have he : 0 < eta C.L C.k := eta_pos C.L_pos
  obtain ⟨z', hz', hzz⟩ := Scales.mem_toTorus.1 hz
  obtain ⟨x', -, hxx⟩ := Scales.mem_toTorus.1 (C.toScales.toTorus_univ.symm ▸ Set.mem_univ x : x ∈ C.toScales.toTorus univ)
  refine Scales.mem_toTorus.2 ⟨x', hΛ (by_contra fun h => ?_), hxx⟩
  have h1 := hΩ z' hz' x' (Finset.mem_compl.2 h)
  have hsp : sp C.L C.k 0 = eta C.L C.k := by show (C.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
  have h2 : dist x (C.toScales.emb x') ≤ eta C.L C.k := by
    have h : dist x (C.toScales.emb x') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hxx
    rw [hsp] at h
    linarith only [h, he]
  have h3 : dist z (C.toScales.emb z') ≤ eta C.L C.k := by
    have h : dist z (C.toScales.emb z') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hzz
    rw [hsp] at h
    linarith only [h, he]
  have h4 : dist (C.toScales.emb z') (C.toScales.emb x') = dinf z' x' * eta C.L C.k := by
    rw [dist_eq_norm, Scales.norm_emb_sub]
  have h5 : dist (C.toScales.emb z') (C.toScales.emb x') ≤ dist z (C.toScales.emb z') + dist x z + dist x (C.toScales.emb x') := by
    rw [dist_comm z, dist_comm x z]; exact dist_triangle4 _ _ _ _
  rw [h4] at h5
  have h6 : (dinf z' x' : ℝ) * eta C.L C.k < ((4 * reach C n + C.L ^ n + 2 : ℕ) : ℝ) * eta C.L C.k := by
    push_cast at hxz ⊢
    linarith only [h2, h3, h5, hxz]
  have h7 : dinf z' x' < 4 * reach C n + C.L ^ n + 2 := by exact_mod_cast lt_of_mul_lt_mul_right h6 he.le
  have := pow_le_reach (C := C) (n := n)
  omega

/-- **A near term**: every site of the support has a distance of at most `3MR_{n+1}a_{n+1}` from `Z_n`. -/
def IsNear (ℓ : Label C n) (A : Finset (Site C.size)) : Prop := ∀ x ∈ A, ∃ z ∈ ℓ.Z n, dinf x z ≤ 3 * reach C n

/-- **The distance of a near term from `Ω_{n+1}`** (`lem:boundary-geometry`(iii)), for the sites within the distance
`a_n` of its support. -/
theorem IsNear.dist_le {ℓ : Label C n} (hΩ : DistGE (8 * reach C n) (D.Ω (n + 1)) (ℓ.Z n)) {A dom : Finset (Site C.size)}
    (hA : ℓ.IsNear A) (hdom : ∀ x ∈ dom, ∃ y ∈ A, dinf x y ≤ C.L ^ n) :
    ∀ x ∈ fineSet D.toSeqDom (C.toScales.toTorus dom), ∀ z ∈ D.toSeqDom.Ω (n + 1),
      ((4 * reach C n + 2 * C.L ^ n : ℕ) : ℝ) * eta C.L C.k ≤ dist (D.toSeqDom.ef x) z := by
  intro x hx (z : Tor (ellT C.L C.mT)) hz
  obtain ⟨x', rfl⟩ := exists_cast_eq D x
  have hx' : x' ∈ dom := Scales.emb_mem_toTorus.1 (ef_cast D x' ▸ hx)
  rw [ef_cast]
  have he : 0 < eta C.L C.k := eta_pos C.L_pos
  obtain ⟨z', hz', hzz⟩ := Scales.mem_toTorus.1 hz
  obtain ⟨y, hy, hxy⟩ := hdom x' hx'
  obtain ⟨u, hu, hyu⟩ := hA y hy
  have h1 := hΩ z' hz' u hu
  have h2 : dinf z' u ≤ dinf z' x' + (dinf x' y + dinf y u) :=
    (dinf_triangle _ _ _).trans (Nat.add_le_add_left (dinf_triangle _ _ _) _)
  have hsp : sp C.L C.k 0 = eta C.L C.k := by show (C.L : ℝ) ^ 0 * _ = _; rw [pow_zero, one_mul]
  have h3 : dist z (C.toScales.emb z') ≤ eta C.L C.k := by
    have h : dist z (C.toScales.emb z') ≤ sp C.L C.k 0 / 2 := dist_le_of_mem_Δ (S := D.toSeqDom) hzz
    rw [hsp] at h
    linarith only [h, he]
  have h4 : dist (C.toScales.emb z') (C.toScales.emb x') = dinf z' x' * eta C.L C.k := by
    rw [dist_eq_norm, Scales.norm_emb_sub]
  have h5 : dist (C.toScales.emb z') (C.toScales.emb x') ≤ dist z (C.toScales.emb z') + dist (C.toScales.emb x') z := by
    exact (dist_triangle (C.toScales.emb z') z (C.toScales.emb x')).trans_eq
      (congrArg₂ (· + ·) (dist_comm (C.toScales.emb z') z) (dist_comm z (C.toScales.emb x')))
  rw [h4] at h5
  have h6 : 4 * reach C n + 2 * C.L ^ n + 1 ≤ dinf z' x' := by
    have := pow_le_reach (C := C) (n := n)
    omega
  have h7 : ((4 * reach C n + 2 * C.L ^ n + 1 : ℕ) : ℝ) * eta C.L C.k ≤ dinf z' x' * eta C.L C.k :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h6) he.le
  have h8 : ((4 * reach C n + 2 * C.L ^ n : ℕ) : ℝ) * eta C.L C.k ≤ dist (C.toScales.emb x') z := by
    push_cast at h7 ⊢
    linarith only [h3, h5, h7]
  exact h8

/-- **The far terms are long** (`lem:boundary-geometry`(ii)). -/
theorem linSize_of_not_isNear (hn : n + 1 ≤ C.k) {j : ℕ} (hjn : j ≤ n) {hj : j ≤ C.k} {X : Finset (C.pi j hj).Idx}
    (hX : IsConn X) {w k : ℕ} (hw : w ≤ 3) (hk : k ≤ C.R j / 8 + 4) (hRj : 11 ≤ C.R j) (hR : 11 ≤ C.R (n + 1))
    {y z : Site C.size} (hy : y ∈ (C.pi j hj).unionSites X) (hz : z ∈ ℓ.Z j)
    (hyz : dinf y z ≤ 2 * (C.M * C.R j * C.L ^ j)) (hfar : ¬ ℓ.IsNear (ℓ.boundarySupport j hj w k X)) :
    6 * (C.L : ℝ) ^ (n + 1 - j) ≤ (C.pi j hj).linSize X := by
  unfold IsNear at hfar
  push Not at hfar
  obtain ⟨x, hx, h1⟩ := hfar
  exact ℓ.linSize_far hjn hn hX hw hk hRj hR hy hz hyz hx h1

end Label

end CoreLean.WilsonLoop

end
