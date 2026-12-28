module

public import CoreLean.GridSupT

@[expose] public section

/-! # The adjacency of the cubes under grid maps

Two cubes are adjacent (`scalarDirichletAdjacent`) iff some point of the torus lies within `Ma_j` of both centres; this
holds iff the centres lie within `Ma_j + Ma_{j'}` of each other (`exists_near_both_iff`: a point on the segment between
them). The distance of the centres is that of the sites below them, `|vma(c_I - c'_I)|a₀` in each coordinate
(`dist_cubeC_cubeC`), which a grid map preserves (`GridMap.dist_cubeC_cubeC_map`). -/

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkLocal WalkFamilies WalkBridge

/-- **A point near two points of the torus**: some point lies within `a` of `c` and within `b` of `c'` iff
`dist c c' ≤ a + b`, `a, b ≥ 0`. -/
lemma exists_near_both_iff {p : ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (c c' : Tor p) :
    (∃ z : Tor p, dist z c ≤ a ∧ dist z c' ≤ b) ↔ dist c c' ≤ a + b := by
  constructor
  · rintro ⟨z, h1, h2⟩
    calc dist c c' ≤ dist c z + dist z c' := dist_triangle _ _ _
      _ ≤ a + b := by rw [dist_comm] at h1; linarith
  · intro h
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      refine ⟨c, by simp [ha0], ?_⟩
      rw [hb0]
      have := dist_nonneg (x := c) (y := c')
      linarith
    have habp : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    set t := a / (a + b) with ht
    have ht0 : 0 ≤ t := div_nonneg ha habp.le
    have ht1 : t ≤ 1 := (div_le_one habp).2 (by linarith)
    choose w hw hwn using fun μ => exists_rep_norm (c' μ - c μ)
    refine ⟨fun μ => c μ + ((t * w μ : ℝ) : AddCircle p), ?_, ?_⟩
    · rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg ha).2 fun μ => ?_
      simp only [Pi.sub_apply, add_sub_cancel_left]
      refine (norm_coe_le _).trans ?_
      have hμ : |w μ| ≤ a + b := by rw [← hwn]; exact (norm_le_pi_norm (c' - c) μ).trans (by
        rw [← dist_eq_norm, dist_comm]; exact h)
      rw [abs_mul, abs_of_nonneg ht0, ht]
      rw [div_mul_eq_mul_div, div_le_iff₀ habp]
      nlinarith [abs_nonneg (w μ)]
    · rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg hb).2 fun μ => ?_
      have e : c μ + ((t * w μ : ℝ) : AddCircle p) - c' μ = (((t - 1) * w μ : ℝ) : AddCircle p) := by
        have h1 : c' μ = c μ + ((w μ : ℝ) : AddCircle p) := by rw [hw]; abel
        rw [h1, sub_mul, one_mul, AddCircle.coe_sub]
        abel
      simp only [Pi.sub_apply]
      rw [e]
      refine (norm_coe_le _).trans ?_
      have hμ : |w μ| ≤ a + b := by rw [← hwn]; exact (norm_le_pi_norm (c' - c) μ).trans (by
        rw [← dist_eq_norm, dist_comm]; exact h)
      rw [abs_mul, abs_of_nonpos (by linarith), ht]
      have : -(a / (a + b) - 1) = b / (a + b) := by field_simp; ring
      rw [this, div_mul_eq_mul_div, div_le_iff₀ habp]
      nlinarith [abs_nonneg (w μ)]

/-- The norm of an integer multiple of `a₀` on the circle of the torus is that of its minimal representative. -/
lemma norm_int_eta_vma (T : SeqDom) (a : ℤ) :
    ‖(((a : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT))‖ =
      |(((a : ZMod (SequenceAverages.N0 T)).valMinAbs : ℤ) : ℝ)| * eta T.L T.k := by
  obtain ⟨d, hd⟩ : ∃ d : ℤ, d = (a : ZMod (SequenceAverages.N0 T)).valMinAbs := ⟨_, rfl⟩
  rw [← hd]
  have heta := eta_pos (k := T.k) T.Lpos
  have hN := ellT_eq_N (k := T.k) (m := T.mT) T.Lpos (SequenceAverages.N0_eq T)
  have hN0 : (0 : ℝ) < SequenceAverages.N0 T := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨k, hk⟩ : ∃ k : ℤ, a = d + k * SequenceAverages.N0 T := by
    have h1 : ((a : ℤ) : ZMod (SequenceAverages.N0 T)) = ((d : ℤ) : ZMod (SequenceAverages.N0 T)) := by
      rw [hd, ZMod.coe_valMinAbs]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
    exact ⟨-k, by linarith⟩
  have e : (((a : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) =
      (((d : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) := by
    have : (a : ℝ) * eta T.L T.k = (d : ℝ) * eta T.L T.k + (k : ℝ) * ellT T.L T.mT := by
      have hk' : (a : ℝ) = d + k * SequenceAverages.N0 T := by exact_mod_cast hk
      rw [hN, hk']; ring
    rw [this, AddCircle.coe_add, coe_int_mul_period, add_zero]
  rw [e, (AddCircle.norm_coe_eq_abs_iff _ (by rw [hN]; exact (mul_pos hN0 heta).ne')).2, abs_mul,
    abs_of_pos heta]
  have hdm := ZMod.valMinAbs_mem_Ioc (a : ZMod (SequenceAverages.N0 T))
  rw [← hd, Set.mem_Ioc] at hdm
  have h2 : (d : ℝ) * 2 ≤ SequenceAverages.N0 T := by exact_mod_cast hdm.2
  have h1 : -(SequenceAverages.N0 T : ℝ) < d * 2 := by exact_mod_cast hdm.1
  rw [abs_mul, abs_of_pos heta, hN, abs_of_pos (mul_pos hN0 heta)]
  have hab : |(d : ℝ)| ≤ (SequenceAverages.N0 T : ℝ) / 2 := by rw [abs_le]; constructor <;> linarith
  calc |(d : ℝ)| * eta T.L T.k ≤ (SequenceAverages.N0 T : ℝ) / 2 * eta T.L T.k :=
        mul_le_mul_of_nonneg_right hab heta.le
    _ = _ := by ring

variable {T T' : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {hM' : 12 ≤ T'.L ^ T'.mM}
  {hR' : 12 * T'.L ≤ T'.R} {n : ℕ} {X : Set (Site (SequenceAverages.N0 T))}

/-- The difference of the centres of two cubes, coordinatewise. -/
lemma cubeC_sub_cubeC (q q' : (WalkBridge.toScales T hM hR).Idx) (μ : Fin 4) :
    cubeC hM hR (q := q) μ - cubeC hM hR (q := q') μ =
      ((((cubeCI hM hR q μ - cubeCI hM hR q' μ : ℤ) : ℝ) * eta T.L T.k : ℝ) : AddCircle (ellT T.L T.mT)) := by
  rw [cubeC_eq, cubeC_eq, ← AddCircle.coe_sub]
  congr 1
  push_cast
  ring

/-- **A grid map preserves the distances of the centres of the cubes.** -/
theorem GridMap.dist_cubeC_cubeC_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L)
    (hmM : T'.mM = T.mM) {q q' : (WalkBridge.toScales T hM hR).Idx} (hq : (q.1 : ℕ) ≤ n + 1)
    (hq' : (q'.1 : ℕ) ≤ n + 1) (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X)
    (hci : ciSite q ∈ X) (href' : refSite (N := SequenceAverages.N0 T) T.L T.mM q'.1 q'.2 ∈ X)
    (hci' : ciSite q' ∈ X) :
    dist (cubeC hM' hR' (q := τ.cubeMap hk q)) (cubeC hM' hR' (q := τ.cubeMap hk q')) =
      dist (cubeC hM hR (q := q)) (cubeC hM hR (q := q')) := by
  have hc := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q hq href hci
  have hc' := τ.ciSite_cubeMap (hM' := hM') (hR' := hR') hk hL hmM q' hq' href' hci'
  rw [dist_eq_norm, dist_eq_norm]
  refine norm_eq_of_coord τ.σ fun μ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, cubeC_sub_cubeC, cubeC_sub_cubeC, norm_int_eta_vma, norm_int_eta_vma]
  have e1 : ((cubeCI hM' hR' (τ.cubeMap hk q) (τ.σ μ) - cubeCI hM' hR' (τ.cubeMap hk q') (τ.σ μ) : ℤ) :
      ZMod (SequenceAverages.N0 T')) = τ.map (ciSite q) (τ.σ μ) - τ.map (ciSite q') (τ.σ μ) := by
    rw [← hc, ← hc', ciSite_apply, ciSite_apply]; push_cast; rfl
  have e2 : ((cubeCI hM hR q μ - cubeCI hM hR q' μ : ℤ) : ZMod (SequenceAverages.N0 T)) =
      ciSite q μ - ciSite q' μ := by
    rw [ciSite_apply, ciSite_apply]; push_cast; rfl
  rw [e1, e2, τ.valMinAbs_sub hci hci' μ, hL, hk]

/-- **The adjacency of the cubes is carried by a grid map**, both ways, for cubes of levels at most `n + 1` with their
reference sites and sites below the centres in `X`, whose memberships in `𝒟` are carried. -/
theorem GridMap.adjacent_map (τ : GridMap T T' n X) (hk : T'.k = T.k) (hL : T'.L = T.L) (hmM : T'.mM = T.mM)
    {ΩD : Set (Tor (ellT T.L T.mT))} {ΩD' : Set (Tor (ellT T'.L T'.mT))} (hD : GridDirichlet T hM hR ΩD)
    (hD' : GridDirichlet T' hM' hR' ΩD') {q q' : (WalkBridge.toScales T hM hR).Idx} (hq : (q.1 : ℕ) ≤ n + 1)
    (hq' : (q'.1 : ℕ) ≤ n + 1) (href : refSite (N := SequenceAverages.N0 T) T.L T.mM q.1 q.2 ∈ X)
    (hci : ciSite q ∈ X) (href' : refSite (N := SequenceAverages.N0 T) T.L T.mM q'.1 q'.2 ∈ X)
    (hci' : ciSite q' ∈ X)
    (hI : (toDomainsDirichlet T' hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q) ↔
      (toDomainsDirichlet T hM hR hD).InD q)
    (hI' : (toDomainsDirichlet T' hM' hR' hD').InD (τ.cubeMap (hM' := hM') (hR' := hR') hk q') ↔
      (toDomainsDirichlet T hM hR hD).InD q') :
    scalarDirichletAdjacent hM' hR' hD' (τ.cubeMap hk q) (τ.cubeMap hk q') ↔
      scalarDirichletAdjacent hM hR hD q q' := by
  have hs : ∀ j : ℕ, sM T' j = sM T j := fun j => by unfold sM; rw [hL, hmM, hk]
  have hs0 : ∀ j : ℕ, 0 ≤ sM T j := fun j => (sM_pos (S := T) j).le
  unfold scalarDirichletAdjacent
  rw [hI, hI', exists_near_both_iff (hs0 _) (hs0 _), exists_near_both_iff (by rw [hs]; exact hs0 _)
    (by rw [hs]; exact hs0 _), τ.dist_cubeC_cubeC_map hk hL hmM hq hq' href hci href' hci',
    show ((τ.cubeMap (hM' := hM') (hR' := hR') hk q).1 : ℕ) = q.1 from rfl,
    show ((τ.cubeMap (hM' := hM') (hR' := hR') hk q').1 : ℕ) = q'.1 from rfl, hs, hs]

/-- **Boxes in the image come from boxes in `X`**: if `y ∈ X` and the sites `τ(y) + w`, `lo ≤ w_i ≤ hi`, lie in `τ(X)`,
then the sites `y + w` lie in `X`, the bounds less than half of both periods. -/
lemma GridMap.box_pre (τ : GridMap T T' n X) {y : Site (SequenceAverages.N0 T)} (hy : y ∈ X) (lo hi : ℤ)
    (hlo' : -(SequenceAverages.N0 T' : ℤ) < 2 * lo) (hhi' : 2 * hi < (SequenceAverages.N0 T' : ℤ))
    (himg : ∀ w : Fin 4 → ℤ, (∀ i, lo ≤ w i ∧ w i ≤ hi) → LatticePaths.ofs (τ.map y) w ∈ τ.map '' X)
    (w : Fin 4 → ℤ) (hw : ∀ i, lo ≤ w i ∧ w i ≤ hi) : LatticePaths.ofs y w ∈ X := by
  obtain ⟨x, hx, hxy⟩ := himg (w ∘ τ.σ.symm) fun i => hw _
  have hs' : ∀ i, 2 * |w i| < (SequenceAverages.N0 T' : ℤ) := fun i => by
    obtain ⟨h1, h2⟩ := hw i
    rcases abs_cases (w i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
  have hv : ∀ i, (x i - y i).valMinAbs = w i := fun i => by
    rw [← τ.valMinAbs_sub hx hy i, hxy]
    exact (vma_ofs_sub _ (w ∘ τ.σ.symm) (fun i => hs' _) (τ.σ i)).trans (congrArg w (τ.σ.symm_apply_apply i))
  have : x = LatticePaths.ofs y w := by
    rw [ofs_vma y x]
    congr 1
    funext i
    exact hv i
  rw [← this]
  exact hx

namespace WGrid

variable (G : WGrid)

/-- **A cube of `𝒟` whose `□̃⁹` lies in `X`, with the configurations related there, has `CubeOK`.** -/
theorem cubeOK_of_region {N : ℕ} (U : Config N (SequenceAverages.N0 G.T)) (U' : Config N (SequenceAverages.N0 G.T'))
    (c : Cube G.T G.hM G.hR) (hc : (toDomainsDirichlet _ G.hM G.hR G.hD).InD c) (hsub : enl c 9 ⊆ G.X)
    (hU : ∀ z ∈ enl c 9, ∀ μ, z + CoreLean.unit _ μ ∈ enl c 9 → U' (G.τ.σ μ) (G.τ.map z) = U μ z)
    (hg : G.τ.σ = 1 ∨ ∀ z ∈ enl c 9, SGoodCOn G.X U z (G.T.toDomSeq.sc z + 1)) :
    G.CubeOK U U' c := by
  have h0 : enl c 0 ⊆ G.X := fun x hx => hsub (enl_mono c (by norm_num) hx)
  have hlev : (c.1 : ℕ) ≤ G.n := index_le_of_InD G.S G.mw G.hmw G.hC G.hD c hc
  have hPn : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  have hsm := G.hsm
  have hsm' := G.hsm'
  have hc' := (G.τ.inD_cubeMap_iff G.hk G.hL rfl G.hD G.hD' G.hcorr G.hDcorr c (by omega) h0
    (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega) (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega)).2 hc
  refine ⟨hc, hc', hlev, hsub (refSite_mem_enl c 9), hsub (ciSite_mem_enl c 9), fun w hw => ?_⟩
  have hP : ((G.T.L ^ (G.T.mM + (c.1 : ℕ)) : ℕ) : ℤ) = ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) := rfl
  have h10 := G.hρB10 _ hlev
  have hNB := G.hNB _ hlev
  have hT : (SequenceAverages.N0 G.T : ℤ) = (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := rfl
  have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by have := hw i; omega
  have hmem : LatticePaths.ofs (ciSite c) w ∈ enl c 9 := by
    rw [mem_enl_iff_vma]
    intro ν
    rw [vma_ofs_sub _ w hs ν, hP]
    have := hw ν
    rw [abs_le] at this
    have e10 : ((9 + 1 : ℕ) : ℤ) = 10 := by norm_num
    rw [e10]
    constructor <;> omega
  refine ⟨hsub hmem, fun μ => hU _ hmem μ ?_, hg.imp id fun hg => (hg _ hmem).1⟩
  rw [add_unit_eq_ofs, ofs_ofs, mem_enl_iff_vma]
  intro ν
  have hs1 : ∀ i, 2 * |(w + (Pi.single μ (1 : ℤ) : Fin 4 → ℤ)) i| < (SequenceAverages.N0 G.T : ℤ) := fun i => by
    have h1 := hw i
    have h2 := abs_single_le_one μ i (c := 1) (by simp)
    rw [Pi.add_apply]
    have := abs_add_le (w i) ((Pi.single μ (1 : ℤ) : Fin 4 → ℤ) i)
    have h3 := G.hρB3 _ hlev
    have hL1 : (1 : ℤ) ≤ ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
    omega
  rw [vma_ofs_sub _ _ hs1 ν, hP, Pi.add_apply]
  have h1 := hw ν
  rw [abs_le] at h1
  have e10 : ((9 + 1 : ℕ) : ℤ) = 10 := by norm_num
  rw [e10]
  by_cases hνμ : ν = μ
  · subst hνμ
    simp only [Pi.single_eq_same]
    constructor <;> omega
  · simp only [Pi.single_eq_of_ne hνμ, add_zero]
    constructor <;> omega

end WGrid

/-- The offsets of the sites of `□̃ʳ` from the site below the centre are at most `(r + 1)L^{m_M + j}`. -/
lemma abs_vma_enl {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} (q : (WalkBridge.toScales T hM hR).Idx)
    {r : ℕ} {z : Site (SequenceAverages.N0 T)} (hz : z ∈ enl q r) (ν : Fin 4) :
    |(z ν - ciSite q ν).valMinAbs| ≤ ((r + 1 : ℕ) : ℤ) * ((T.L ^ (T.mM + (q.1 : ℕ)) : ℕ) : ℤ) := by
  rw [mem_enl_iff_vma] at hz
  obtain ⟨h1, h2⟩ := hz ν
  rw [abs_le]
  constructor <;> omega

namespace WGrid

variable (G : WGrid)

/-- **The cubes of the image walks are images**: a cube of `𝒟'` whose `□̃⁹` lies in `τ(X)` is the image of a cube of
`𝒟` whose `□̃⁹` lies in `X`. -/
theorem pre_cube (c' : Cube G.T' G.hM' G.hR') (hc' : (toDomainsDirichlet _ G.hM' G.hR' G.hD').InD c')
    (hsub' : enl c' 9 ⊆ G.τ.map '' G.X) :
    ∃ c : Cube G.T G.hM G.hR, G.cm c = c' ∧ (toDomainsDirichlet _ G.hM G.hR G.hD).InD c ∧ enl c 9 ⊆ G.X := by
  obtain ⟨y, hy, hτy⟩ := hsub' (ciSite_mem_enl c' 9)
  -- the level of `c'`
  have h0 : G.τ.map y ∈ enl c' 0 := by rw [hτy]; exact ciSite_mem_enl c' 0
  have hlev' : (c'.1 : ℕ) ≤ G.n := index_le_of_InD G.S' G.mw G.hmw' G.hC' G.hD' c' hc'
  have hPn : G.S.L ^ (G.mw + (c'.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := Nat.pow_le_pow_right G.S.Lpos (by omega)
  set P : ℤ := ((G.S.L ^ (G.mw + (c'.1 : ℕ)) : ℕ) : ℤ) with hP
  have hP1 : (1 : ℤ) ≤ P := by simp only [hP]; exact_mod_cast Nat.one_le_pow _ _ G.S.Lpos
  have hN : (20 * P) < (SequenceAverages.N0 G.T : ℤ) := by
    have := G.hsm40
    simp only [hP]
    have h : (40 * G.S.L ^ (G.mw + G.n) : ℤ) < (SequenceAverages.N0 G.T : ℤ) := by exact_mod_cast this
    have h' : ((G.S.L ^ (G.mw + (c'.1 : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast hPn
    push_cast at h h' ⊢
    omega
  have hN' : (20 * P) < (SequenceAverages.N0 G.T' : ℤ) := by
    have := G.hsm40'
    simp only [hP]
    have h : (40 * G.S.L ^ (G.mw + G.n) : ℤ) < (SequenceAverages.N0 G.T' : ℤ) := by exact_mod_cast this
    have h' : ((G.S.L ^ (G.mw + (c'.1 : ℕ)) : ℕ) : ℤ) ≤ ((G.S.L ^ (G.mw + G.n) : ℕ) : ℤ) := by exact_mod_cast hPn
    push_cast at h h' ⊢
    omega
  have hP' : ((G.T'.L ^ (G.T'.mM + (c'.1 : ℕ)) : ℕ) : ℤ) = P := by
    simp only [hP]
    show ((G.S'.L ^ (G.mw + (c'.1 : ℕ)) : ℕ) : ℤ) = _
    rw [G.hL]
  -- the box of the radius `10P - 1` around `y` lies in `X`
  have hNw : 20 * P < (SequenceAverages.N0 (walkSeq G.S G.n G.mw G.hmw G.hC) : ℤ) := hN
  have hNw' : 20 * P < (SequenceAverages.N0 (walkSeq G.S' G.n G.mw G.hmw' G.hC') : ℤ) := hN'
  have hbox : ∀ w : Fin 4 → ℤ, (∀ i, -(10 * P) + 1 ≤ w i ∧ w i ≤ 10 * P) → LatticePaths.ofs y w ∈ G.X := by
    refine G.τ.box_pre hy (-(10 * P) + 1) (10 * P) (by omega) (by omega) fun w hw => ?_
    rw [hτy]
    refine hsub' ?_
    rw [mem_enl_iff_vma]
    intro ν
    have hs : ∀ i, 2 * |w i| < (SequenceAverages.N0 G.T' : ℤ) := fun i => by
      obtain ⟨h1, h2⟩ := hw i
      rcases abs_cases (w i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega
    rw [vma_ofs_sub _ w hs ν, hP']
    obtain ⟨h1, h2⟩ := hw ν
    have e10 : ((9 + 1 : ℕ) : ℤ) = 10 := by norm_num
    rw [e10]
    constructor <;> omega
  have hboxz : ∀ z, (∀ ν, -(10 * P) + 1 ≤ (z ν - y ν).valMinAbs ∧ (z ν - y ν).valMinAbs ≤ 10 * P) → z ∈ G.X :=
    fun z hz => by
      rw [ofs_vma y z]
      exact hbox _ hz
  -- the preimage cube
  have hPT : ((G.T.L ^ (G.T.mM + (c'.1 : ℕ)) : ℕ) : ℤ) = P := by
    simp only [hP]
    rfl
  obtain ⟨c, hcc, hcy⟩ := G.τ.cubeMap_preimage G.hk G.hL rfl c' (by omega) hy hτy (fun z hz =>
    hboxz z fun ν => by
      have := hz ν
      rw [hPT, abs_le] at this
      constructor <;> omega)
  have hlevc : (c.1 : ℕ) = (c'.1 : ℕ) := congrArg (fun p : Cube G.T' G.hM' G.hR' => (p.1 : ℕ)) hcc
  have hPc : ((G.T.L ^ (G.T.mM + (c.1 : ℕ)) : ℕ) : ℤ) = P := by
    simp only [hP]
    show ((G.S.L ^ (G.mw + (c.1 : ℕ)) : ℕ) : ℤ) = _
    rw [hlevc]
  have hsub : enl c 9 ⊆ G.X := fun z hz => hboxz z fun ν => by
    rw [mem_enl_iff_vma (hM := G.hM) (hR := G.hR)] at hz
    obtain ⟨h1, h2⟩ := hz ν
    rw [hcy, hPc] at h1 h2
    have e10 : ((9 + 1 : ℕ) : ℤ) = 10 := by norm_num
    rw [e10] at h1 h2
    constructor <;> omega
  have hci : ciSite c ∈ G.X := by rw [hcy]; exact hy
  have href := hsub (refSite_mem_enl c 9)
  have hsm := G.hsm
  have hsm' := G.hsm'
  have h0c : enl c 0 ⊆ G.X := fun z hz => hsub (enl_mono c (by norm_num) hz)
  have hPc' : G.S.L ^ (G.mw + (c.1 : ℕ)) ≤ G.S.L ^ (G.mw + G.n) := by rw [hlevc]; exact hPn
  refine ⟨c, hcc, (G.τ.inD_cubeMap_iff G.hk G.hL rfl G.hD G.hD' G.hcorr G.hDcorr c (by omega) h0c
    (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega) (by show 2 * G.S.L ^ (G.mw + (c.1 : ℕ)) < _; omega)).1
    (by rw [show G.τ.cubeMap G.hk c = c' from hcc]; exact hc'), hsub⟩

end WGrid

end GridMaps
end CoreLean
