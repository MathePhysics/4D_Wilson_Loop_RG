module

public import CoreLean.RetainedCriticalRegularPeriodicGauge

@[expose] public section

/-! The two top blocks containing a finer bond of the observation box. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths RetainedGauge BoxGeometry AxialStraightLattice LevelsBridge
  MultiscaleAverages SeqDom SequenceAverages RetainedInteriorStraddling WalkLocal

noncomputable section

private theorem observation_same_or_next_cell (h j t : ℕ) (hjt : j ≤ t) (ht : 1 ≤ t)
    (u : CoverSite) (i : Fin 4) :
    let L := Lz h
    let q := L ^ j • u
    let c := par L (t - 1) q
    Blk L t c q ∧
      (Blk L t c (q + ev L j i) ∨ Blk L t (c + ev L t i) (q + ev L j i)) := by
  intro L q c
  have hp : 0 < L := Lz_pos h
  have hW : 0 < L ^ t := pow_pos hp _
  have hlo : 0 < L ^ j := pow_pos hp _
  have hstep : L ^ j ≤ L ^ t := pow_le_pow_right₀ (Lz_one h) hjt
  have hc : Blk L t c q := by
    unfold c
    nth_rw 1 [← Nat.sub_add_cancel ht]
    exact blk_par (Lz_odd h) (Lz_one h) (t - 1) q
  have hMove (d : Fin 4) : (q + ev L j i) d = q d + if d = i then L ^ j else 0 := by
    simp [ev, Pi.single_apply]
  have hCentre (d : Fin 4) : (c + ev L t i) d = c d + if d = i then L ^ t else 0 := by
    simp [ev, Pi.single_apply]
  refine ⟨hc, ?_⟩
  by_cases hRight : 2 * (q i + L ^ j - c i) ≤ L ^ t - 1
  · left
    intro d
    obtain ⟨h₁, h₂⟩ := hc d
    rw [hMove]
    by_cases hd : d = i
    · subst d
      simp only [ite_true]
      exact ⟨by linarith only [h₁, hlo], hRight⟩
    · simpa only [hd, ite_false, add_zero] using And.intro h₁ h₂
  · right
    intro d
    obtain ⟨h₁, h₂⟩ := hc d
    rw [hMove, hCentre]
    by_cases hd : d = i
    · subst d
      simp only [ite_true]
      obtain ⟨a, ha⟩ : Odd (L ^ t) := (Lz_odd h).pow
      omega
    · simpa only [hd, ite_false, add_zero] using And.intro h₁ h₂

/-- A fine or intermediate bond is in the two endpoint blocks of
one positive top bond. The integer centres are still available for
checking that the whole averaging region stays in the observation box. -/
theorem critical_regular_cover_link_region (h m k j t : ℕ) (ht : 1 ≤ t) (hjt : j ≤ t)
    (u : CoverSite) (i : Fin 4) :
    ∃ c : CoverSite,
      let L := Lz h
      let q := L ^ j • u
      let C := L ^ t • c
      let b := baseOf h m k c t j
      Blk L t C q ∧
      reduceCover (nn h m k j) u ∈ Reg h t i j b ∧
      reduceCover (nn h m k j) (u + coverUnit i) ∈ Reg h t i j b := by
  let L := Lz h
  let q := L ^ j • u
  let C := par L (t - 1) q
  have hC : Lat L t C := by
    unfold C
    nth_rw 1 [← Nat.sub_add_cancel ht]
    exact par_lat (Lz_odd h) (Lz_one h) (t - 1) q
  let c := qt h t C
  have hCentre : C = L ^ t • c := qt_spec hC
  obtain ⟨hBlk, hPlus⟩ := observation_same_or_next_cell h j t hjt ht u i
  have hCt : Lat L j C := fun d => (pow_dvd_pow L hjt).trans (hC d)
  have hLne : L ^ j ≠ 0 := pow_ne_zero _ (Lz_pos h).ne'
  have hMul : L ^ t = L ^ j * L ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt]
  have hImg (v : CoverSite) :
      img h (baseOf h m k c t j) j (L ^ j • v - C) = reduceCover (nn h m k j) v := by
    funext d
    have hC' : C d = (L ^ j) * ((L ^ (t - j)) * c d) := by
      have h := congrFun hCentre d
      change C d = L ^ t * c d at h
      rwa [hMul, mul_assoc] at h
    have hNum : ((L ^ j • v - C) d) / L ^ j = v d - L ^ (t - j) * c d := by
      change (L ^ j * v d - C d) / L ^ j = _
      rw [hC', ← mul_sub, Int.mul_ediv_cancel_left _ hLne]
    change ((L ^ (t - j) * c d : ℤ) : ZMod (nn h m k j)) +
      ((((L ^ j • v - C) d) / L ^ j : ℤ) : ZMod (nn h m k j)) = (v d : ZMod (nn h m k j))
    rw [hNum, Int.cast_sub]
    abel
  have hShift : L ^ j • (u + coverUnit i) = q + ev L j i := by
    funext d
    by_cases hd : d = i
    · subst d
      simp [q, ev, coverUnit, mul_add]
    · simp [q, ev, coverUnit, Pi.single_eq_of_ne hd]
  have hLat (v : CoverSite) : Lat L j (L ^ j • v - C) := by
    intro d
    exact dvd_sub (dvd_mul_right _ _) (hCt d)
  have hWithin (v : CoverSite) (hv : Blk L t C (L ^ j • v) ∨
      Blk L t (C + ev L t i) (L ^ j • v)) :
      InB L t i (L ^ j • v - C) := by
    rcases hv with h₀ | h₁
    · left
      intro d
      simpa only [Pi.sub_apply, Pi.zero_apply, sub_zero] using h₀ d
    · right
      intro d
      have h := h₁ d
      have hDiff : ((L ^ j • v - C) d - cp L t i d) =
          (L ^ j • v) d - (C + ev L t i) d := by
        dsimp only [cp, Pi.sub_apply, Pi.add_apply]
        abel
      rwa [hDiff]
  have hFirst := hWithin u (Or.inl hBlk)
  have hLast := hWithin (u + coverUnit i) (by rw [hShift]; exact hPlus)
  refine ⟨c, ?_, ⟨_, hLat u, hFirst, (hImg u).symm⟩,
    ⟨_, hLat (u + coverUnit i), hLast, (hImg (u + coverUnit i)).symm⟩⟩
  exact hCentre ▸ hBlk

/-- The projection of an averaging-region point on the observation
torus is given by the same integer coordinates on the original torus. -/
theorem critical_regular_cover_project_region_site (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (t j : ℕ) (hjt : j ≤ t) (ht : t ≤ T.k) (c v : CoverSite)
    (hv : Lat (Lz (hS T)) j v) :
    levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j
      (img (hS T) (baseOf (hS T) T.mT T.k c t j) j v)) =
      S.ef (reduceCover (SequenceAverages.N0 S) ((Lz (hS T)) ^ t • c + v)) := by
  let L := Lz (hS T)
  let q := qt (hS T) j v
  let p : CoverSite := L ^ (t - j) • c + q
  have hImg : img (hS T) (baseOf (hS T) T.mT T.k c t j) j v =
      reduceCover (nn (hS T) T.mT T.k j) p := by
    funext i
    change ((L ^ (t - j) * c i : ℤ) : ZMod (nn (hS T) T.mT T.k j)) +
      (q i : ZMod (nn (hS T) T.mT T.k j)) = ((L ^ (t - j) * c i + q i : ℤ) : _)
    exact (Int.cast_add _ _).symm
  have hP : L ^ j • p = L ^ t • c + v := by
    have hq := qt_spec hv
    rw [smul_add, smul_smul, ← pow_add, Nat.add_sub_cancel' hjt, ← hq]
  rw [hImg, show criticalRegularSequenceReduction S T hL hk hm j
      (reduceCover (nn (hS T) T.mT T.k j) p) = reduceCover (nn (hS S) S.mT S.k j) p from
        critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm j) p,
    ← hP]
  have hj := (hjt.trans ht).trans_eq hk.symm
  change levelPoint S j (fun i => (p i : ZMod (nn (hS S) S.mT S.k j))) =
    levelPoint S 0 (fun i => ((L ^ j • p) i : ZMod (nn (hS S) S.mT S.k 0)))
  rw [levelPoint_intCast S hj, levelPoint_intCast S (Nat.zero_le S.k)]
  have hL' : (L : ℝ) = S.L := by
    rw [show L = Lz (hS T) from rfl, Lz_real, ← L_eq T, ← hL]
  funext i
  congr 1
  change (p i : ℝ) * sp S.L S.k j = ((L ^ j * p i : ℤ) : ℝ) * sp S.L S.k 0
  rw [Int.cast_mul, Int.cast_pow, hL']
  simp only [sp, pow_zero, one_mul]
  ring

private theorem observation_region_offset_bound {L : ℤ} (hL : 1 ≤ L) {t : ℕ}
    {i : Fin 4} {v : CoverSite} (hv : InB L t i v) (d : Fin 4) : |v d| ≤ 2 * L ^ t := by
  have hp : (1 : ℤ) ≤ L ^ t := one_le_pow₀ hL
  rcases hv with h | h
  · obtain ⟨h₁, h₂⟩ := h d
    rw [Pi.zero_apply, sub_zero] at h₁ h₂
    exact abs_le.mpr ⟨by omega, by omega⟩
  · obtain ⟨h₁, h₂⟩ := h d
    change -(L ^ t - 1) ≤ 2 * (v d - (Pi.single i (L ^ t) : CoverSite) d) at h₁
    change 2 * (v d - (Pi.single i (L ^ t) : CoverSite) d) ≤ L ^ t - 1 at h₂
    by_cases hd : d = i
    · subst d
      simp only [Pi.single_eq_same] at h₁ h₂
      exact abs_le.mpr ⟨by omega, by omega⟩
    · simp only [Pi.single_eq_of_ne hd, sub_zero] at h₁ h₂
      exact abs_le.mpr ⟨by omega, by omega⟩

/-- Every point of a projected two-block region is close to its
original top-scale centre. -/
theorem critical_regular_cover_region_distance (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (t j : ℕ) (hjt : j ≤ t) (ht : t ≤ T.k) (i : Fin 4) (c v : CoverSite)
    (hv : Lat (Lz (hS T)) j v) (hBox : InB (Lz (hS T)) t i v) :
    dist (levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j
      (img (hS T) (baseOf (hS T) T.mT T.k c t j) j v)))
      (levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) c)) ≤ 2 * sp S.L S.k t := by
  let L := Lz (hS T)
  let C : CoverSite := L ^ t • c
  have hCentre : img (hS T) (baseOf (hS T) T.mT T.k c t t) t 0 =
      reduceCover (nn (hS T) T.mT T.k t) c := by
    simp only [img, show qt (hS T) t 0 = 0 by funext d; simp [qt], ofs_zero]
    funext d
    simp [baseOf, reduceCover]
  have hProj := critical_regular_cover_project_region_site S T hL hk hm t t le_rfl ht c 0
    (zero_lat (Lz_odd (hS T)) (Lz_one (hS T)) t)
  have hRed : criticalRegularSequenceReduction S T hL hk hm t
      (reduceCover (nn (hS T) T.mT T.k t) c) = reduceCover (nn (hS S) S.mT S.k t) c :=
    critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm t) c
  rw [hCentre, hRed] at hProj
  rw [critical_regular_cover_project_region_site S T hL hk hm t j hjt ht c v hv, hProj, add_zero]
  change dist (S.ef (reduceCover (SequenceAverages.N0 S) (C + v)))
    (S.ef (reduceCover (SequenceAverages.N0 S) C)) ≤ _
  have h := retained_base_cover_dist (S := S) (C + v) C
  have hSup : Blocks.supZ (C + v) C ≤ 2 * S.L ^ t := by
    apply Finset.sup_le
    intro d _
    change (((C + v) d - C d).natAbs) ≤ _
    rw [Pi.add_apply, add_sub_cancel_left]
    have hV : |v d| ≤ 2 * L ^ t := observation_region_offset_bound (Lz_one (hS T)) hBox d
    have hL' : L = (S.L : ℤ) := by rw [show L = Lz (hS T) from rfl, Lz_nat, ← L_eq T, ← hL]
    rw [hL', Int.abs_eq_natAbs] at hV
    exact_mod_cast hV
  have hCast : (Blocks.supZ (C + v) C : ℝ) ≤ 2 * (S.L : ℝ) ^ t := by exact_mod_cast hSup
  exact h.trans ((mul_le_mul_of_nonneg_right hCast (Lattices.sp_pos S.Lpos 0).le).trans_eq
    (by simp only [sp, pow_zero, one_mul, mul_assoc]))

/-- The top-scale gauge box consists of the top sites within the
given number of steps of its observation centre. -/
def criticalRegularTopBox (c : CoverSite) (r : ℕ) : CoverGridBox where
  firstCell i := c i - r
  cells _ := 2 * r + 1
  cells_pos _ := Nat.succ_pos _

theorem critical_regular_top_box_iff (c x : CoverSite) (r : ℕ) :
    x ∈ (criticalRegularTopBox c r).fineSites 1 0 ↔ ∀ i, |x i - c i| ≤ (r : ℤ) := by
  unfold CoverGridBox.fineSites
  refine forall_congr' fun i => ?_
  simp only [criticalRegularTopBox, show (1 / 2 : ℕ) = 0 by decide, Nat.cast_zero, Int.ofNat_one, one_mul, sub_zero,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, abs_le]
  omega

/-- A bond whose initial point is in the observation continuation
uses a top bond fully inside the larger gauge box. -/
theorem critical_regular_cover_link_with_parent_box (h m k j t : ℕ) (ht : 1 ≤ t) (hjt : j ≤ t)
    (c₀ u : CoverSite) (i : Fin 4) (r : ℕ)
    (hNear : ∀ d, |((Lz h) ^ j • u) d - ((Lz h) ^ t • c₀) d| ≤ (r : ℤ) * (Lz h)^t) :
    ∃ c : CoverSite, (∀ d, |c d - c₀ d| ≤ (r + 1 : ℕ)) ∧
      c ∈ (criticalRegularTopBox c₀ (r + 2)).fineSites 1 0 ∧
      c + coverUnit i ∈ (criticalRegularTopBox c₀ (r + 2)).fineSites 1 0 ∧
      Blk (Lz h) t ((Lz h)^t • c) ((Lz h)^j • u) ∧
      let b := baseOf h m k c t j
      reduceCover (nn h m k j) u ∈ Reg h t i j b ∧
      reduceCover (nn h m k j) (u + coverUnit i) ∈ Reg h t i j b := by
  obtain ⟨c, hBlk, h₀, h₁⟩ := critical_regular_cover_link_region h m k j t ht hjt u i
  let a := (Lz h)^t
  have ha : 0 < a := pow_pos (Lz_pos h) _
  have hC (d : Fin 4) : |c d - c₀ d| ≤ (r + 1 : ℕ) := by
    have hX := hNear d
    have hBox := hBlk d
    change |((Lz h)^j • u) d - a * c₀ d| ≤ (r : ℤ) * a at hX
    change -(a - 1) ≤ 2 * (((Lz h)^j • u) d - a * c d) ∧
      2 * (((Lz h)^j • u) d - a * c d) ≤ a - 1 at hBox
    have hLocal : |a * c d - ((Lz h)^j • u) d| ≤ a := abs_le.mpr
      ⟨by linarith only [hBox.2, ha], by linarith only [hBox.1, ha]⟩
    have hTri := (abs_sub_le (a * c d) (((Lz h)^j • u) d) (a * c₀ d)).trans (add_le_add hLocal hX)
    rw [← mul_sub, abs_mul, abs_of_pos ha] at hTri
    apply le_of_mul_le_mul_left _ ha
    exact hTri.trans_eq (by push_cast; ring)
  refine ⟨c, hC, ?_, ?_, hBlk, h₀, h₁⟩
  · exact (critical_regular_top_box_iff _ _ _).2 (fun d => (hC d).trans (by push_cast; omega))
  · apply (critical_regular_top_box_iff _ _ _).2
    intro d
    have hOne : |coverUnit i d| ≤ 1 := by
      by_cases hd : d = i
      · subst d
        simp [coverUnit]
      · simp [coverUnit, Pi.single_eq_of_ne hd]
    have hStep : (c + coverUnit i) d - c₀ d = (c d - c₀ d) + coverUnit i d := by
      change c d + coverUnit i d - c₀ d = _
      abel
    rw [hStep]
    exact (abs_add_le _ _).trans ((add_le_add (hC d) hOne).trans_eq (by push_cast; ring))

/-- A bond whose initial point is in the observation continuation
uses a top bond fully inside the larger gauge box. -/
theorem critical_regular_cover_link_in_top_box (h m k j t : ℕ) (ht : 1 ≤ t) (hjt : j ≤ t)
    (c₀ u : CoverSite) (i : Fin 4) (r : ℕ)
    (hNear : ∀ d, |((Lz h) ^ j • u) d - ((Lz h) ^ t • c₀) d| ≤ (r : ℤ) * (Lz h)^t) :
    ∃ c : CoverSite, (∀ d, |c d - c₀ d| ≤ (r + 1 : ℕ)) ∧
      c ∈ (criticalRegularTopBox c₀ (r + 2)).fineSites 1 0 ∧
      c + coverUnit i ∈ (criticalRegularTopBox c₀ (r + 2)).fineSites 1 0 ∧
      let b := baseOf h m k c t j
      reduceCover (nn h m k j) u ∈ Reg h t i j b ∧
      reduceCover (nn h m k j) (u + coverUnit i) ∈ Reg h t i j b := by
  obtain ⟨c, hc, hc₀, hc₁, _, h₀, h₁⟩ :=
    critical_regular_cover_link_with_parent_box h m k j t ht hjt c₀ u i r hNear
  exact ⟨c, hc, hc₀, hc₁, h₀, h₁⟩
theorem critical_regular_cover_top_point (S : SeqDom) {t : ℕ} (ht : t ≤ S.k) (c : CoverSite) :
    levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) c) =
      S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c)) := by
  change levelPoint S t (fun i => (c i : ZMod (nn (hS S) S.mT S.k t))) =
    levelPoint S 0 (fun i => (((S.L : ℤ)^t • c) i : ZMod (nn (hS S) S.mT S.k 0)))
  rw [levelPoint_intCast S ht, levelPoint_intCast S (Nat.zero_le _)]
  funext i
  congr 1
  change (c i : ℝ) * sp S.L S.k t = (((S.L : ℤ)^t * c i : ℤ) : ℝ) * sp S.L S.k 0
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast]
  simp only [sp, pow_zero, one_mul]
  ring

theorem critical_regular_cover_top_distance (S : SeqDom) {t : ℕ} (ht : t ≤ S.k)
    (c c₀ : CoverSite) (r : ℕ) (hNear : ∀ i, |c i - c₀ i| ≤ (r : ℤ)) :
    dist (levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) c))
      (S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))) ≤
      (r : ℝ) * sp S.L S.k t := by
  rw [critical_regular_cover_top_point S ht]
  let p : CoverSite := (S.L : ℤ)^t • c
  let q : CoverSite := (S.L : ℤ)^t • c₀
  have hBound : Blocks.supZ p q ≤ r * S.L^t := by
    apply Finset.sup_le
    intro i _
    change (p i - q i).natAbs ≤ _
    have hEq : p i - q i = (S.L : ℤ)^t * (c i - c₀ i) := by
      change (S.L : ℤ)^t * c i - (S.L : ℤ)^t * c₀ i = _
      rw [mul_sub]
    have hP : 0 ≤ (S.L : ℤ)^t := pow_nonneg (Int.natCast_nonneg _) _
    have h : |p i - q i| ≤ (r : ℤ) * (S.L : ℤ)^t := by
      rw [hEq, abs_mul, abs_of_nonneg hP, mul_comm]
      exact mul_le_mul_of_nonneg_right (hNear i) hP
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hCast : (Blocks.supZ p q : ℝ) ≤ (r : ℝ) * (S.L : ℝ)^t := by exact_mod_cast hBound
  exact (retained_base_cover_dist (S := S) p q).trans
    ((mul_le_mul_of_nonneg_right hCast (Lattices.sp_pos S.Lpos 0).le).trans_eq
      (by simp only [sp, pow_zero, one_mul, mul_assoc]))

end

end CoreLean.RetainedVariational
