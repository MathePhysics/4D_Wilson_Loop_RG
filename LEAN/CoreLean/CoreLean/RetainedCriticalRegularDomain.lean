module

public import CoreLean.RetainedCriticalRegularKernel

@[expose] public section

/-! Selecting the terminal grid cells that project to the original domain. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages BlockFormDirichlet.LayerBump SFBounds WalkLocal RetainedGauge

noncomputable section

local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

private theorem critical_regular_period_cd_le {n n' : ℕ} [NeZero n] [NeZero n']
    (hd : n ∣ n') (a : ZMod n') :
    Blocks.cd (ZMod.castHom hd (ZMod n) a) ≤ Blocks.cd a := by
  calc
    _ = Blocks.cd (ZMod.castHom hd (ZMod n) (a.valMinAbs : ZMod n')) :=
      congrArg (fun z => Blocks.cd (ZMod.castHom hd (ZMod n) z)) (ZMod.coe_valMinAbs a).symm
    _ ≤ Blocks.cd a := by rw [map_intCast]; exact Blocks.cd_intCast_le a.valMinAbs

private theorem critical_regular_periodReduction_dinf_le {n n' : ℕ} [NeZero n] [NeZero n']
    (hd : n ∣ n') (x y : Site n') :
    Blocks.dinf (criticalRegularPeriodReduction hd x) (criticalRegularPeriodReduction hd y) ≤
      Blocks.dinf x y := by
  refine Finset.sup_le fun ν _ => ?_
  change Blocks.cd (ZMod.castHom hd (ZMod n) (x ν) - ZMod.castHom hd (ZMod n) (y ν)) ≤ _
  rw [← map_sub]
  exact (critical_regular_period_cd_le hd (x ν - y ν)).trans (Blocks.cd_le_dinf x y ν)

private theorem critical_regular_periodReduction_inLat {n n' L j : ℕ} [NeZero n] [NeZero n']
    (hd : n ∣ n') {x : Site n'} (hx : Blocks.InLat L j x) :
    Blocks.InLat L j (criticalRegularPeriodReduction hd x) := by
  intro ν
  obtain ⟨q, hq⟩ := hx ν
  refine ⟨q, ?_⟩
  change ZMod.castHom hd (ZMod n) (x ν) = _
  rw [hq, map_intCast]

private theorem critical_regular_grid_spacing (S : SeqDom) (t : ℕ) :
    sM S t = sp S.L S.k (S.mM + t) := by
  unfold sM sp
  rw [Nat.cast_pow, pow_add]
  ring

private theorem critical_regular_centre_zero (S : SeqDom) {j : ℕ} {y : Torus[S]}
    (hy : y ∈ S.TL j) : S.ef (crd S 0 y) = y :=
  ef_crd0 S (T_zero_of_mem S hy)

private theorem critical_regular_reduce_cell (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (hM : S.mM = T.mM)
    (t : ℕ) (x : Fine[T]) (b : Torus[T]) (hb : b ∈ Lat (ellT T.L T.mT) (sM T t))
    (hx : T.ef x ∈ cell (sM T t) b) :
    let red := criticalRegularSequenceReduction S T hL hk hm 0
    let c := S.ef (red (crd T 0 b))
    c ∈ Lat (ellT S.L S.mT) (sM S t) ∧ S.ef (red x) ∈ cell (sM S t) c := by
  intro red c
  let y := crd T 0 b
  have hTb : b ∈ T.TL (T.mM + t) := by
    simpa only [critical_regular_grid_spacing, SeqDom.TL, Lattices.T] using hb
  have hY : T.ef y = b := critical_regular_centre_zero T hTb
  have hYgrid : Blocks.InLat T.L (T.mM + t) y := by
    have h : T.ef y ∈ T.TL (T.mM + t) := by rw [hY]; exact hTb
    exact (inLat_iff T.Lpos (N0_eq T) y).2 h
  have hSgrid : Blocks.InLat S.L (S.mM + t) (red y) := by
    rw [hL, hM]
    exact critical_regular_periodReduction_inLat
      (critical_regular_sequence_period_dvd S T hL hk hm 0) hYgrid
  have hcb : c ∈ Lat (ellT S.L S.mT) (sM S t) := by
    rw [critical_regular_grid_spacing]
    exact S.ef_mem_TL_of hSgrid
  refine ⟨hcb, ?_⟩
  have hSpacing : sM S t = sM T t := by rw [sM, sM, hL, hk, hM]
  have ha : a0 S = a0 T := congrArg₂ eta hL hk
  have hDist : Blocks.dinf (red x) (red y) ≤ Blocks.dinf x y :=
    critical_regular_periodReduction_dinf_le (critical_regular_sequence_period_dvd S T hL hk hm 0) x y
  rw [mem_cell, norm_emb_sub S.Lpos (N0_eq S), hSpacing]
  rw [← hY, mem_cell, norm_emb_sub T.Lpos (N0_eq T)] at hx
  change (Blocks.dinf (red x) (red y) : ℝ) * a0 S ≤ sM T t / 2
  change (Blocks.dinf x y : ℝ) * a0 T ≤ sM T t / 2 at hx
  rw [ha]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hDist : (Blocks.dinf (red x) (red y) : ℝ) ≤
    Blocks.dinf x y) (a0_pos T).le).trans hx

/-- Two centres of the coarse grid that contain a fine point in their
closed cells coincide. The grid width is an odd number of fine spacings. -/
private theorem critical_regular_grid_unique (S : SeqDom) {t : ℕ} (ht : t ≤ S.k)
    (x : Fine[S]) {y z : Torus[S]} (hy : y ∈ Lat (ellT S.L S.mT) (sM S t))
    (hz : z ∈ Lat (ellT S.L S.mT) (sM S t))
    (hxy : S.ef x ∈ cell (sM S t) y) (hxz : S.ef x ∈ cell (sM S t) z) : y = z := by
  let r := S.mM + t
  let yr := crd S 0 y
  let zr := crd S 0 z
  have hyT : y ∈ S.TL r := by
    simpa only [r, critical_regular_grid_spacing, SeqDom.TL, Lattices.T] using hy
  have hzT : z ∈ S.TL r := by
    simpa only [r, critical_regular_grid_spacing, SeqDom.TL, Lattices.T] using hz
  have hY : S.ef yr = y := critical_regular_centre_zero S hyT
  have hZ : S.ef zr = z := critical_regular_centre_zero S hzT
  have hLatY : Blocks.InLat S.L r yr := by
    have h : S.ef yr ∈ S.TL r := by rw [hY]; exact hyT
    exact (inLat_iff S.Lpos (N0_eq S) yr).2 h
  have hLatZ : Blocks.InLat S.L r zr := by
    have h : S.ef zr ∈ S.TL r := by rw [hZ]; exact hzT
    exact (inLat_iff S.Lpos (N0_eq S) zr).2 h
  have hDiv : S.L ^ r ∣ SequenceAverages.N0 S := by
    rw [N0_eq]
    exact (pow_dvd_pow _ (Nat.add_le_add S.mM_le ht)).trans (dvd_mul_left _ _)
  have hOdd := Blocks.two_half_add_one S.L_odd r
  have hWidth : sM S t = (S.L ^ r : ℕ) * a0 S := by
    rw [critical_regular_grid_spacing]
    change (S.L : ℝ)^r * eta S.L S.k = _
    rw [Nat.cast_pow]
  have hAt (p : Fine[S]) (hp : S.ef x ∈ cell (sM S t) (S.ef p)) :
      Blocks.dinf x p ≤ Blocks.half S.L r := by
    rw [mem_cell, norm_emb_sub S.Lpos (N0_eq S), hWidth] at hp
    have hAux : (Blocks.dinf x p : ℝ) * a0 S ≤ ((S.L ^ r : ℕ) : ℝ) / 2 * a0 S := by
      convert hp using 1
      ring
    have hCanc := le_of_mul_le_mul_right hAux (a0_pos S)
    have hNat : Blocks.dinf x p * 2 ≤ S.L ^ r := by
      exact_mod_cast (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).1 hCanc
    omega
  have hDX := hAt yr (hY.symm ▸ hxy)
  have hDZ := hAt zr (hZ.symm ▸ hxz)
  have hh : yr = zr := by
    funext ν
    exact (Blocks.eq_cen1 S.L_odd hDiv (hLatY ν) ((Blocks.cd_le_dinf x yr ν).trans hDX)).trans
      (Blocks.eq_cen1 S.L_odd hDiv (hLatZ ν) ((Blocks.cd_le_dinf x zr ν).trans hDZ)).symm
  rw [← hY, ← hZ, hh]

/-- The selected terminal cells agree on fine sites with the
intersection of the box and the pulled-back original domain. -/
theorem critical_regular_clip_observation_domain (S T : SeqDom) (hL : S.L = T.L)
    (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (hM : S.mM = T.mM)
    (t : ℕ) (ht : 1 ≤ t) (htk : t ≤ T.k) (hEmpty : ∀ j, t < j → T.Ω j = ∅) :
    ∃ (C : Set Torus[T]) (hGrid : C ⊆ Lat (ellT T.L T.mT) (sM T t))
      (hSub : (⋃ c ∈ C, cell (sM T t) c) ⊆ T.Ω t),
      let T' := criticalRegularClipTerminal T t ht htk hEmpty C hGrid hSub
      ∀ x : Fine[T], T'.ef x ∈ T'.Ω t ↔
        T.ef x ∈ T.Ω t ∧ S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t := by
  obtain ⟨C₀, hGrid₀, hCube⟩ := T.cubes t ht htk
  have htkS : t ≤ S.k := htk.trans_eq hk.symm
  obtain ⟨C₁, hGrid₁, hCube₁⟩ := S.cubes t ht htkS
  let red := criticalRegularSequenceReduction S T hL hk hm 0
  let C := {c ∈ C₀ | S.ef (red (crd T 0 c)) ∈ S.Ω t}
  have hGrid : C ⊆ Lat (ellT T.L T.mT) (sM T t) := fun c hc => hGrid₀ hc.1
  have hSub : (⋃ c ∈ C, cell (sM T t) c) ⊆ T.Ω t := by
    rintro y hy
    obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hy
    rw [hCube]
    exact Set.mem_iUnion₂.mpr ⟨c, hc.1, hyc⟩
  refine ⟨C, hGrid, hSub, fun x => ?_⟩
  change T.ef x ∈ (if t = t then ⋃ c ∈ C, cell (sM T t) c else T.Ω t) ↔ _
  rw [ite_eq_left rfl]
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨hLat, hCell⟩ := critical_regular_reduce_cell S T hL hk hm hM t x c (hGrid hc) hxc
    obtain ⟨b, hb, hcb⟩ := Set.mem_iUnion₂.mp (hCube₁ ▸ hc.2)
    have hSame : S.ef (red (crd T 0 c)) = b := by
      by_contra hNe
      let a := sM S t
      have ha : 0 < a := sM_pos t
      have hPow : S.L ^ (S.mM + t) ∣ SequenceAverages.N0 S := by
        rw [N0_eq]
        exact (pow_dvd_pow _ (Nat.add_le_add S.mM_le htkS)).trans (dvd_mul_left _ _)
      obtain ⟨M, hM'⟩ := hPow
      have hMpos : 0 < M := by
        have hN := NeZero.pos (SequenceAverages.N0 S)
        rw [hM'] at hN
        exact Nat.pos_of_mul_pos_left hN
      have hPer : ellT S.L S.mT = (M : ℝ) * a := by
        rw [ellT_eq_N S.Lpos (N0_eq S), hM', Nat.cast_mul]
        change _ = (M : ℝ) * sM S t
        rw [critical_regular_grid_spacing]
        change _ = (M : ℝ) * ((S.L : ℝ)^(S.mM + t) * eta S.L S.k)
        rw [Nat.cast_pow]
        ring
      have hSelf : S.ef (red (crd T 0 c)) ∈ cell a (S.ef (red (crd T 0 c))) := by
        rw [mem_cell, sub_self, norm_zero]
        linarith only [ha]
      have hEq := (cells_inter ha hMpos hPer hLat (hGrid₁ hb) hNe hSelf hcb).1
      rw [sub_self, norm_zero] at hEq
      linarith only [ha, hEq]
    refine ⟨hSub hx, ?_⟩
    rw [hCube₁]
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hSame ▸ hCell⟩
  · rintro ⟨hx, hxS⟩
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hCube ▸ hx)
    obtain ⟨hLat, hCell⟩ := critical_regular_reduce_cell S T hL hk hm hM t x c (hGrid₀ hc) hxc
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (hCube₁ ▸ hxS)
    have hSame := critical_regular_grid_unique S htkS (red x) hLat (hGrid₁ hb) hCell hxb
    refine Set.mem_iUnion₂.mpr ⟨c, ⟨hc, ?_⟩, hxc⟩
    rw [hSame, hCube₁]
    have hPos := sM_pos (S := S) t
    have hSelf : b ∈ cell (sM S t) b := by rw [mem_cell, sub_self, norm_zero]; linarith
    exact Set.mem_iUnion₂.mpr ⟨b, hb, hSelf⟩

/-- Consecutive grid cells enclosing a neighbourhood of a given fine
point. The same number of cells is used in every coordinate. -/
def criticalRegularObservationBox (z : CoverSite) (width q : ℕ) : CoverGridBox where
  firstCell i := z i / (width : ℤ) - q
  cells _ := 2 * q + 1
  cells_pos _ := Nat.succ_pos _

private theorem critical_regular_grid_centre_bounds (z : ℤ) {w : ℤ} (hw : 0 < w) :
    w * (z / w) ≤ z ∧ z < w * (z / w) + w := by
  have hDiv := Int.mul_ediv_add_emod z w
  have hLo := Int.emod_nonneg z hw.ne'
  have hHi := Int.emod_lt_of_pos z hw
  constructor <;> linarith only [hDiv, hLo, hHi]

/-- The selected grid box contains the smaller ball, and its enlargement
fits inside the stated larger ball on the covering lattice. -/
theorem critical_regular_observation_box_bounds (z : CoverSite) {width q : ℕ}
    (hw : 0 < width) (margin : ℕ) :
    let B := criticalRegularObservationBox z width q
    (∀ x : CoverSite, (∀ i, |x i - z i| ≤ ((q : ℤ) - 1) * width) → x ∈ B.fineSites width 0) ∧
    (∀ x ∈ B.fineSites width margin, ∀ i, |x i - z i| ≤ ((q : ℤ) + 2) * width + margin) := by
  intro B
  have hw' : (0 : ℤ) < width := by exact_mod_cast hw
  have hHalf : (0 : ℤ) ≤ (width / 2 : ℕ) := Int.natCast_nonneg _
  have hHalf' : ((width / 2 : ℕ) : ℤ) ≤ width := by exact_mod_cast Nat.div_le_self width 2
  have hLo (i : Fin 4) (d : ℕ) :
      (width : ℤ) * B.firstCell i - (width / 2 : ℕ) - d =
        (width : ℤ) * (z i / (width : ℤ)) - (q : ℤ) * width - (width / 2 : ℕ) - d := by
    change (width : ℤ) * (z i / (width : ℤ) - q) - (width / 2 : ℕ) - d = _
    ring
  have hHi (i : Fin 4) (d : ℕ) :
      (width : ℤ) * (B.firstCell i + B.cells i - 1) + (width / 2 : ℕ) + d =
        (width : ℤ) * (z i / (width : ℤ)) + (q : ℤ) * width + (width / 2 : ℕ) + d := by
    change (width : ℤ) * (z i / (width : ℤ) - q + ((2 * q + 1 : ℕ) : ℤ) - 1) +
      (width / 2 : ℕ) + d = _
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · intro x hx i
    obtain ⟨h0, h1⟩ := critical_regular_grid_centre_bounds (z i) hw'
    obtain ⟨h2, h3⟩ := abs_le.mp (hx i)
    refine ⟨?_, ?_⟩
    · rw [hLo i 0]
      linarith only [h0, h2, hHalf, hw']
    · rw [hHi i 0]
      linarith only [h1, h3, hHalf]
  · intro x hx i
    obtain ⟨h0, h1⟩ := critical_regular_grid_centre_bounds (z i) hw'
    obtain ⟨h2, h3⟩ := hx i
    rw [hLo i margin] at h2
    rw [hHi i margin] at h3
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith only [h1, h2, hHalf']
    · linarith only [h0, h3, hHalf', hw']

/-- Each fine point has a lift whose displacement from a fixed
covering point realizes the cyclic coordinate distances. -/
theorem critical_regular_lift_near {n : ℕ} [NeZero n] (y : CoverSite) (x : Site n) :
    ∃ z : CoverSite, reduceCover n z = x ∧
      ∀ i, |z i - y i| ≤ (Blocks.dinf x (reduceCover n y) : ℤ) := by
  let z : CoverSite := fun i => y i + (x i - reduceCover n y i).valMinAbs
  refine ⟨z, ?_, ?_⟩
  · funext i
    change ((y i + (x i - reduceCover n y i).valMinAbs : ℤ) : ZMod n) = x i
    rw [Int.cast_add, ZMod.coe_valMinAbs]
    change reduceCover n y i + (x i - reduceCover n y i) = x i
    abel
  · intro i
    change |y i + (x i - reduceCover n y i).valMinAbs - y i| ≤ _
    rw [add_sub_cancel_left, Int.abs_eq_natAbs]
    exact_mod_cast Blocks.cd_le_dinf x (reduceCover n y) i

/-- The region used in the auxiliary construction projects into the
same adjacent original domains as the observation ball. -/
theorem critical_regular_observation_box_subset (S : SeqDom) (z : CoverSite)
    {width q : ℕ} (hw : 0 < width) (margin : ℕ) (t : ℕ) (D : ℝ) (Z : Set (Tor (ellT S.L S.mT)))
    (hSize : ((((q : ℕ) : ℝ) + 2) * width + margin) * a0 S ≤ (D + 2) * sp S.L S.k t)
    (hBall : Metric.closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆
      Z) :
    ∀ x ∈ (criticalRegularObservationBox z width q).fineSites width margin,
      S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ Z := by
  intro x hx
  have hDist := retained_base_cover_dist (S := S) x z
  have hCoord := (critical_regular_observation_box_bounds z hw margin).2 x hx
  let r : ℕ := (q + 2) * width + margin
  have hSup : Blocks.supZ x z ≤ r := by
    apply Finset.sup_le
    intro i _
    have h := hCoord i
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hCast : (Blocks.supZ x z : ℝ) ≤ (((q : ℕ) : ℝ) + 2) * width + margin := by
    exact_mod_cast hSup
  have hA : sp S.L S.k 0 = a0 S := by simp only [sp, a0, pow_zero, one_mul]
  apply hBall
  apply Metric.mem_closedBall.mpr
  change dist (S.ef (Blocks.proj x)) (S.ef (Blocks.proj z)) ≤ _
  rw [hA] at hDist
  exact hDist.trans ((mul_le_mul_of_nonneg_right hCast (a0_pos S).le).trans hSize)

theorem critical_regular_observation_box_inside (S : SeqDom) (z : CoverSite)
    {width q : ℕ} (hw : 0 < width) (margin : ℕ) (t : ℕ) (D : ℝ)
    (hSize : ((((q : ℕ) : ℝ) + 2) * width + margin) * a0 S ≤ (D + 2) * sp S.L S.k t)
    (hBall : Metric.closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆
      S.Ω (t - 1) \ S.Ω (t + 1)) :
    ∀ x ∈ (criticalRegularObservationBox z width q).fineSites width margin,
      S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ S.Ω (t - 1) \ S.Ω (t + 1) :=
  critical_regular_observation_box_subset S z hw margin t D _ hSize hBall

/-- The observation box, with the clipped terminal cells, supplies the
domain projections and collar required by the criticality transfer. -/
theorem critical_regular_observation_auxiliary_domain (S : SeqDom) (z : CoverSite)
    (t R q mMin : ℕ) (ht : 1 ≤ t) (htk : t ≤ S.k) (hR : 3 * S.L ≤ R) (hq : 1 ≤ q) (D : ℝ) :
    let width := S.L ^ (S.mM + t)
    let margin := 2 * (R + 3) * width
    let B := criticalRegularObservationBox z width q
    ((((q : ℕ) : ℝ) + 2) * width + margin) * a0 S ≤ (D + 2) * sp S.L S.k t →
    Metric.closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆
      S.Ω (t - 1) \ S.Ω (t + 1) →
    ∃ (T : SeqDom) (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT),
      mMin ≤ T.mT ∧ T.mM = S.mM ∧ T.R = R ∧ t ≤ T.k ∧ 10 * T.L ^ T.mM < T.L ^ T.mT ∧
      (∀ n, t < n → T.Ω n = ∅) ∧
      Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) ∧
      (∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 →
        (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
        ∃ v ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) v = y) ∧
      (∀ x : Fine[T], T.ef x ∈ T.Ω 1 →
        S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω (t - 1)) ∧
      (∀ x : Fine[T], T.ef x ∈ T.Ω t →
        S.ef (criticalRegularSequenceReduction S T hL hk hm 0 x) ∈ S.Ω t) ∧
      (Metric.closedBall (T.ef (reduceCover (SequenceAverages.N0 T) z)) (2 * sp T.L T.k t) ⊆
        T.Ω (t - 1)) ∧
      ∀ x ∈ B.fineSites width 0,
        T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω (t - 1) ∧
        (S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ S.Ω t →
          T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω t) := by
  intro width margin B hSize hBall
  have hW : 0 < width := pow_pos S.Lpos _
  have hR₀ : 1 ≤ R := by have := S.three_le_L; omega
  have hOriginal := critical_regular_observation_box_inside S z hW margin t D hSize hBall
  obtain ⟨T₀, hMin, hBase, hWide⟩ :=
    critical_regular_auxiliary_box S.L S.mM R (max S.mT mMin) S.three_le_L S.L_odd hR₀ B S.k t htk
  have hm : S.mT ≤ T₀.mT := (le_max_left _ _).trans hMin
  simp only [RetainedBoxAuxiliaryAt, Nat.sub_zero] at hBase
  obtain ⟨hL, hk, hM, hRT, hLarge, _, hInj, hInner, _, hEmpty, _⟩ := hBase
  have ht₀ : t ≤ T₀.k := hk.symm ▸ htk
  obtain ⟨C, hGrid, hSub, hClip⟩ :=
    critical_regular_clip_observation_domain S T₀ hL.symm hk.symm hm hM.symm t ht ht₀ hEmpty
  let T := criticalRegularClipTerminal T₀ t ht ht₀ hEmpty C hGrid hSub
  have hLT : S.L = T.L := hL.symm
  have hkT : S.k = T.k := hk.symm
  have hmT : S.mT ≤ T.mT := hm
  let red := criticalRegularSequenceReduction S T hLT hkT hmT 0
  have hRed (v : CoverSite) :
      red (reduceCover (SequenceAverages.N0 T) v) = reduceCover (SequenceAverages.N0 S) v :=
    critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hLT hkT hmT 0) v
  obtain ⟨hBelow, _, hAbove⟩ :=
    criticalRegularClipTerminal_domains T₀ t ht ht₀ hEmpty C hGrid hSub
  have hOne : T.Ω 1 ⊆ T₀.Ω 1 := by
    by_cases h : 1 = t
    · subst t
      change (if 1 = 1 then ⋃ c ∈ C, cell (sM T₀ 1) c else T₀.Ω 1) ⊆ T₀.Ω 1
      rw [ite_eq_left rfl]
      exact hSub
    · rw [hBelow 1 (by omega)]
      exact Set.Subset.rfl
  have hRoom (x y : Fine[T]) (hx : T.ef x ∈ T.Ω 1) (hy : (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2) :
      ∃ v ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) v = y :=
    hWide x y (hOne hx) hy
  refine ⟨T, hLT, hkT, hmT, (le_max_right _ _).trans hMin, hM, hRT, ht₀, hLarge, hAbove, hInj, hRoom,
    ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hDist : (Blocks.dinf x x : ℝ) ≤ (margin : ℝ) / 2 := by
      rw [dinf_self'' T, Nat.cast_zero]
      positivity
    obtain ⟨v, hv, rfl⟩ := hRoom x x hx hDist
    change S.ef (red (reduceCover (SequenceAverages.N0 T) v)) ∈ S.Ω (t - 1)
    rw [hRed]
    exact (hOriginal v hv).1
  · intro x hx
    exact (hClip x).mp hx |>.2
  · have hz : z ∈ B.fineSites width 0 := by
      apply (critical_regular_observation_box_bounds z hW margin).1
      intro i
      rw [sub_self, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq)) (Int.natCast_nonneg _)
    have hzT := hInner z hz
    have hSepNat : 3 * T₀.L ≤ T₀.R * T₀.L ^ T₀.mM := by
      rw [hL, hRT]
      exact hR.trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
    have hSep : (3 : ℝ) * T₀.L ≤ ((T₀.R * T₀.L ^ T₀.mM : ℕ) : ℝ) := by
      exact_mod_cast hSepNat
    intro y hy
    rw [hBelow (t - 1) (by omega)]
    have hNear := Metric.mem_closedBall.mp hy
    change dist y (T₀.ef (reduceCover (SequenceAverages.N0 T₀) z)) ≤ 2 * sp T₀.L T₀.k t at hNear
    have ha := Lattices.sp_pos (k := T₀.k) T₀.Lpos t
    exact T₀.layer_bonds_i hSep ht₀ hzT (lt_of_le_of_lt hNear (by linarith only [ha]))
  · intro v hv
    have hv₀ := hInner v hv
    refine ⟨?_, ?_⟩
    · rw [hBelow (t - 1) (by omega)]
      exact T₀.Ω_anti (Nat.sub_le t 1) hv₀
    · intro hInside
      refine (hClip _).mpr ⟨hv₀, ?_⟩
      change S.ef (red (reduceCover (SequenceAverages.N0 T) v)) ∈ S.Ω t
      rwa [hRed]

end

end CoreLean.RetainedVariational
