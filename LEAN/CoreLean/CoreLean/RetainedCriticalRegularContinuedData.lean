module

public import CoreLean.RetainedCriticalRegularContinuedField
public import CoreLean.RetainedCriticalRegularChooseGauge

@[expose] public section

/-! The physical data of the continued field in the observation gauge. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages SequenceIndex RetainedGauge
  WalkLocal Blocks SmallFieldBlocks SFBounds BlockFormDirichlet.LayerBump
  MultiscaleAverages RetainedInteriorParentChain RetainedInteriorStraddling SFLocality RelativeAverage BlockPaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- A lift of a site of a retained level is an integer multiple of
that level's spacing in fine units. -/
theorem critical_regular_lift_level (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    (x : Level[S, j]) (z : CoverSite)
    (hz : S.ef (reduceCover (SequenceAverages.N0 S) z) = levelPoint S j x) :
    ∃ u : CoverSite, z = (S.L : ℤ)^j • u ∧
      reduceCover (nn (hS S) S.mT S.k j) u = x := by
  have hLat : Blocks.InLat S.L j (reduceCover (SequenceAverages.N0 S) z) := by
    apply (Lattices.inLat_iff S.Lpos (N0_eq S) (reduceCover (SequenceAverages.N0 S) z)).2
    change S.ef (reduceCover (SequenceAverages.N0 S) z) ∈ S.TL j
    rw [hz]
    exact levelPoint_mem_lattice S hj x
  have hPeriod : S.L ^ j ∣ SequenceAverages.N0 S := by
    rw [N0_eq S]
    exact (pow_dvd_pow S.L (by omega : j ≤ S.mT + S.k)).trans (dvd_mul_left _ _)
  have hDvd (i : Fin 4) : (S.L : ℤ)^j ∣ z i := by
    obtain ⟨u, hu⟩ := hLat i
    change (z i : ZMod (SequenceAverages.N0 S)) = (((S.L^j : ℕ) : ℤ) * u : ℤ) at hu
    have hDiff := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hu.symm
    have hM : (S.L : ℤ)^j ∣ (SequenceAverages.N0 S : ℤ) := by exact_mod_cast hPeriod
    have he : (S.L : ℤ)^j ∣ (z i - (S.L : ℤ)^j * u) := by
      exact hM.trans (by simpa only [Nat.cast_pow] using hDiff)
    have h := dvd_add he (dvd_mul_right ((S.L : ℤ)^j) u)
    simpa only [sub_add_cancel] using h
  choose u hu using hDvd
  have hZ : z = (S.L : ℤ)^j • u := funext hu
  refine ⟨u, hZ, ?_⟩
  have hy := critical_regular_cover_top_point S hj u
  rw [← hZ, hz] at hy
  exact (levelCoordinates S hj _).symm.trans
    ((congrArg (crd S j) hy).trans (levelCoordinates S hj x))

theorem critical_regular_observation_level_size (T : SeqDom) (hM : 1 ≤ T.mM)
    (hLarge : 10 * T.L ^ T.mM < T.L ^ T.mT) :
    ∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j := by
  have hL : T.L ≤ T.L ^ T.mM := by
    simpa only [pow_one] using Nat.pow_le_pow_right T.Lpos hM
  intro j
  have hN : 2 * T.L ^ T.mT ≤ nn (hS T) T.mT T.k j := by
    rw [nn, ← L_eq T]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.Lpos (Nat.le_add_right _ _))
  have hEq := L_eq T
  have hThree := T.three_le_L
  omega

theorem critical_regular_level_fine_projection (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    {j : ℕ} (hj : j ≤ T.k) (x : Level[T, j]) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let y := SFCov.ups (hS T) T.mT T.k j x
    T.ef y = levelPoint T j x ∧ S.ef (red 0 y) = levelPoint S j (red j x) := by
  intro red y
  have hjS := hj.trans_eq hk.symm
  constructor
  · change T.ef (SFCov.ups (hS T) T.mT T.k j x) = _
    rw [fineAtLevel T hj, ef_crd0 T (T_zero_of_mem T (levelPoint_mem_lattice T hj x))]
  · change S.ef (criticalRegularSequenceReduction S T hL hk hm 0
      (SFCov.ups (hS T) T.mT T.k j x)) = _
    rw [critical_regular_sequence_reduction_ups S T hL hk hm j hj, fineAtLevel S hjS,
      ef_crd0 S (T_zero_of_mem S (levelPoint_mem_lattice S hjS (red j x)))]

/-- A retained point close to the observation centre has a lift with
the same coordinate bound in the appropriate lattice units. -/
theorem critical_regular_retained_point_near (T : SeqDom) {t j : ℕ} (hj : j ≤ T.k)
    (z : CoverSite) (r : ℕ) (x : Level[T, j])
    (hDist : dist (levelPoint T j x) (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
      (r : ℝ) * sp T.L T.k t) :
    ∃ u : CoverSite, reduceCover (nn (hS T) T.mT T.k j) u = x ∧
      ∀ i, |((T.L : ℤ)^j • u) i - z i| ≤ (r * T.L ^ t : ℕ) := by
  let X := crd T 0 (levelPoint T j x)
  have hX : T.ef X = levelPoint T j x :=
    ef_crd0 T (T_zero_of_mem T (levelPoint_mem_lattice T hj x))
  rw [← hX, dist_eq_norm, norm_emb_sub T.Lpos (N0_eq T)] at hDist
  have ha := a0_pos T
  have hDist' : (Blocks.dinf X (reduceCover (SequenceAverages.N0 T) z) : ℝ) ≤
      (r * T.L ^ t : ℕ) := by
    apply le_of_mul_le_mul_right _ ha
    unfold a0
    convert hDist using 1
    push_cast
    change (r : ℝ) * (T.L : ℝ)^t * eta T.L T.k = (r : ℝ) * ((T.L : ℝ)^t * eta T.L T.k)
    ring
  have hDistNat : Blocks.dinf X (reduceCover (SequenceAverages.N0 T) z) ≤ r * T.L ^ t :=
    by exact_mod_cast hDist'
  obtain ⟨v, hv, hNear⟩ := critical_regular_lift_near z X
  obtain ⟨u, he, hu⟩ := critical_regular_lift_level T hj x v (hv.symm ▸ hX)
  refine ⟨u, hu, fun i => ?_⟩
  rw [← he]
  exact (hNear i).trans (by exact_mod_cast hDistNat)

private theorem observation_center_mem_block (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Fine[S])
    (hx : Blocks.InLat S.L j x) : x ∈ Blk S.toDomSeq j x := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  funext i
  refine (eq_cen1 S.L_odd (L := S.L) (v := x i) ?_ (hx i) ?_).symm
  · rw [N0_eq S]
    exact (pow_dvd_pow S.L (by omega : j ≤ S.mT + S.k)).trans (dvd_mul_left _ _)
  · simp [Blocks.cd]

private theorem observation_layer_box_inside (T : SeqDom)
    (t : ℕ) (hEmpty : ∀ j, t < j → T.Ω j = ∅)
    (P Q : Set (Fine[T]))
    (hInside : ∀ x : Fine[T], T.ef x ∈ T.Ω 1 → x ∈ P)
    (hNear : ∀ x ∈ P, ∀ y, Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q)
    (c : LBond T) (hc : 1 ≤ c.scale) :
    ∀ v ∈ Xc T c.scale (initialFine T c) c.val.2.2, v ∈ Q := by
  let j := c.scale
  let i := c.val.2.2
  let x := initialFine T c
  let y := ynext T j x i
  have hj : j ≤ T.k := c.property.1
  have h₀ : T.ef x = c.val.2.1 := ef_initialFine T c
  have h₁ : T.ef y = T.bend j c.val.2.1 i := by rw [ef_ynext, h₀]; rfl
  have hEndpoints : c.val.2.1 ∈ T.Ω j ∨ T.bend j c.val.2.1 i ∈ T.Ω j := by
    rw [SFBounds.bend_eq_step]
    exact c.property.2.2.1
  have hjt : j ≤ t := by
    by_contra! h
    rw [hEmpty j h] at hEndpoints
    exact hEndpoints.elim id id
  have hxLat : Blocks.InLat T.L j x := initialFine_inLat T c
  have hyLat : Blocks.InLat T.L j y := inLat_ynext T hxLat i
  have hxX : x ∈ Xc T j x i := Finset.mem_union_left _ (observation_center_mem_block T hj x hxLat)
  have hyX : y ∈ Xc T j x i := Finset.mem_union_right _ (observation_center_mem_block T hj y hyLat)
  obtain ⟨a, haX, haP⟩ : ∃ a ∈ Xc T j x i, a ∈ P := by
    rcases hEndpoints with h | h
    · exact ⟨x, hxX, hInside _ (T.Ω_anti hc (h₀ ▸ h))⟩
    · exact ⟨y, hyX, hInside _ (T.Ω_anti hc (h₁ ▸ h))⟩
  exact fun v hv => hNear a haP v ((dinf_Xc_pair T hv haX).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right T.Lpos hjt)))

/-- Inside the collar the continued field has the same physical
positive-level layer data as the chosen observation gauge. -/
theorem critical_regular_continued_layer_data (T : SeqDom) (W V : Cfg[T])
    (t : ℕ) (hEmpty : ∀ j, t < j → T.Ω j = ∅)
    (hSize : ∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j)
    (P Q : Set (Fine[T]))
    (hInside : ∀ x : Fine[T], T.ef x ∈ T.Ω 1 → x ∈ P)
    (hNear : ∀ x ∈ P, ∀ y, Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q)
    (hAgree : ∀ i x, x ∈ Q → x + unit _ i ∈ Q → W i x = V i x) :
    ∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T V c := by
  intro c hc
  let j := c.scale
  let i := c.val.2.2
  let x := initialFine T c
  have h₀ : T.ef x = c.val.2.1 := ef_initialFine T c
  have hX := observation_layer_box_inside T t hEmpty P Q hInside hNear c hc
  have hCone := coneB_Xc_active T (fun l _ => hSize l) (rowIndex_mem T c)
    (fun k z hz hz' => hAgree k z (hX _ hz) (hX _ hz'))
  change averaged T W j i (crd T j c.val.2.1) = averaged T V j i (crd T j c.val.2.1)
  rw [← h₀]
  exact Mpow_local (hSize) W V j i _ hCone

/-- The continued field keeps the axial transports of the observation
gauge on every actual determining chain. -/
theorem critical_regular_continued_axial (T : SeqDom) (W V : Cfg[T])
    (t : ℕ) (hEmpty : ∀ j, t < j → T.Ω j = ∅)
    (hSize : ∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j)
    (P Q : Set (Fine[T]))
    (hInside : ∀ x : Fine[T], T.ef x ∈ T.Ω 1 → x ∈ P)
    (hNear : ∀ x ∈ P, ∀ y, Blocks.dinf y x ≤ 2 * T.L ^ t → y ∈ Q)
    (hAgree : ∀ i x, x ∈ Q → x + unit _ i ∈ Q → W i x = V i x)
    (hAx : InAxialGauge T .mean oneC V) : InAxialGauge T .mean oneC W := by
  intro p j hj y hy a
  let q := p.val.1
  let x := crd T 0 p.val.2
  have hT0 := T_zero_of_mem T p.property.2.1.2
  have hx : T.ef x = p.val.2 := ef_crd0 T hT0
  have hq : q ≤ t := by
    by_contra! h
    have hp := p.property.2.1.1
    rw [hEmpty _ h] at hp
    exact hp
  have hxP : x ∈ P := hInside x (T.Ω_anti (by omega) (hx ▸ p.property.2.1.1))
  have hBlock (z : Fine[T]) (hz : T.ef z ∈ T.Δy p.val) : z ∈ Q := by
    have ha := a0_pos T
    have hd : dist (T.ef z) (T.ef x) ≤ sp T.L T.k q / 2 := by
      rw [hx]
      exact mem_Δ_dist T hz
    rw [dist_eq_norm, norm_emb_sub T.Lpos (N0_eq T)] at hd
    have hScale : sp T.L T.k q / 2 ≤ (2 * T.L ^ t : ℕ) * a0 T := by
      have hL₁ : (1 : ℝ) ≤ T.L := by exact_mod_cast Nat.one_le_of_lt T.Lpos
      have hPow : (T.L : ℝ)^q ≤ (T.L : ℝ)^t := pow_le_pow_right₀ hL₁ hq
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact (half_le_self (Lattices.sp_pos T.Lpos _).le).trans
        ((mul_le_mul_of_nonneg_right hPow ha.le).trans
          (show (T.L : ℝ)^t * a0 T ≤ 2 * (T.L : ℝ)^t * a0 T from by
            rw [mul_assoc]
            exact le_mul_of_one_le_left (by positivity) (by norm_num)))
    have hDist : Blocks.dinf z x ≤ 2 * T.L ^ t := by
      exact_mod_cast le_of_mul_le_mul_right (hd.trans hScale) ha
    exact hNear x hxP z hDist
  have hLocal : AgreesOnDeterminingBlock T p 0 W V := by
    intro i z hz hz'
    exact hAgree i z (hBlock _ hz) (hBlock _ hz')
  exact (averaged_transport_congr_on_determining_block T .mean p
    (fun j _ => (by omega : 4 * hS T + 2 ≤ 4 * hS T + 4).trans (hSize j))
    hLocal hj y hy a).trans (hAx p j hj y hy a)

/-- The fine links, the axial equations and the actual layer data of
the continuation inherit the common link bound on the observation
box. -/
theorem critical_regular_continued_observation_data {G : GaugeGroup N} (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (hU : LatticeKappa.IsGField G U)
    (t r : ℕ) (htk : t ≤ T.k) (c₀ : CoverSite) (β : ℝ) (hβ : 0 ≤ β)
    (hEmpty : ∀ j, t < j → T.Ω j = ∅)
    (hDim : ∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j)
    (B : CoverGridBox) (width margin : ℕ) (hClear : (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2)
    (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)))
    (hRoom : ∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 →
      (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ z ∈ B.fineSites width margin, reduceCover (SequenceAverages.N0 T) z = y)
    (w : Fine[T] → Matˣ) (hw : ∀ x, w x ∈ G.carrier) :
    let P := B.fineSites width margin
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
    (∀ x ∈ P, ∀ d, |x d - (((T.L : ℤ)^t) • c₀) d| ≤ (r * T.L ^ t : ℕ)) →
    (∀ j < t, ∀ y : Level[T, j + 1],
      dist (levelPoint S (j + 1) (red (j + 1) y)) z ≤ (r : ℝ) * sp S.L S.k t →
      ∀ a : Pts (hS T), trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) a = 1) →
    (∀ j < t, ∀ i (y : Level[T, j + 1]),
      dist (levelPoint S (j + 1) (red (j + 1) y)) z ≤ (r : ℝ) * sp S.L S.k t →
      averaged T (V.gauge w) (j + 1) i y ∈ G.carrier) →
    (∀ j ≤ t, ∀ (u : CoverSite) (i : Fin 4),
      (∀ d, |(((T.L : ℤ)^j) • u) d - (((T.L : ℤ)^t) • c₀) d| ≤ (r * T.L ^ t : ℕ)) →
      ‖(averaged T (V.gauge w) j i (reduceCover (nn (hS T) T.mT T.k j) u) : Mat) - 1‖ ≤ β) →
    (∀ i x, ‖(W i x : Mat) - 1‖ ≤ β) ∧ InAxialGauge T .mean oneC W ∧
      (∀ c : LBond T, layerData T W c ∈ G.carrier ∧ ‖(layerData T W c : Mat) - 1‖ ≤ β) ∧
      ∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c := by
  intro P red V W z hCoverCoords hTransport hValue hLink
  let F := fun i x => U i (reduceCover (SequenceAverages.N0 S) x)
  let a := ((T.L : ℤ)^t) • c₀
  let n := SequenceAverages.N0 T
  have hPInj : Set.InjOn (reduceCover n) P :=
    hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  have hRed (p : CoverSite) : red 0 (reduceCover n p) = reduceCover (SequenceAverages.N0 S) p :=
    critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm 0) p
  have hEq (i : Fin 4) (p : CoverSite) (hp : p ∈ P) (hp' : p + coverUnit i ∈ P) :
      W i (reduceCover n p) = (V.gauge w) i (reduceCover n p) := by
    have h := gaugedCoverExtension_inside P F w hPInj i hp hp'
    change W i (reduceCover n p) = _ at h
    rw [h, Config.gauge, ← reduceCover_step]
    change _ = w (reduceCover n p) * U i (red 0 (reduceCover n p)) *
      (w (reduceCover n (p + coverUnit i)))⁻¹
    rw [hRed]
  have hFine (i : Fin 4) (x : Fine[T]) : ‖(W i x : Mat) - 1‖ ≤ β := by
    classical
    by_cases hx : ∃ p ∈ P, p + coverUnit i ∈ P ∧ reduceCover n p = x
    · obtain ⟨p, hp, hp', rfl⟩ := hx
      rw [hEq i p hp hp']
      exact hLink 0 (Nat.zero_le _) p i (by simpa only [pow_zero, one_smul] using hCoverCoords p hp)
    · change ‖(gaugedCoverExtension P F w i x : Mat) - 1‖ ≤ β
      rwa [gaugedCoverExtension, ite_eq_right hx, Units.val_one, sub_self, norm_zero]
  obtain ⟨P₀, Q, -, -, hSupport, hCollar, hBond, -⟩ :=
    critical_regular_auxiliary_support T t B width margin hClear hInj hRoom
  let A := reduceCover n '' (↑P₀ : Set CoverSite)
  have hIn (x : Fine[T]) (hx : T.ef x ∈ T.Ω 1) : x ∈ A :=
    hSupport 0 x (Or.inl (T.mem_toDomSeq_Ω.mpr hx))
  have hAgree (i : Fin 4) (x : Fine[T]) (hx : x ∈ Q) (_ : x + unit _ i ∈ Q) :
      W i x = (V.gauge w) i x := by
    obtain ⟨p, hp, rfl, hp'⟩ := hBond i x hx
    exact hEq i p hp hp'
  have hCenterDist (p : CoverSite) (hp : p ∈ P) :
      dist (S.ef (reduceCover (SequenceAverages.N0 S) p)) z ≤ (r : ℝ) * sp S.L S.k t := by
    have hCoord (d : Fin 4) : |p d - a d| ≤ (r * S.L ^ t : ℕ) := by
      simpa only [a, hL] using hCoverCoords p hp d
    have hSup : Blocks.supZ p a ≤ r * S.L ^ t := by
      apply Finset.sup_le
      intro i _
      have h := hCoord i
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    have h := retained_base_cover_dist (S := S) p a
    have h' : (Blocks.supZ p a : ℝ) ≤ (r : ℝ) * (S.L : ℝ)^t := by exact_mod_cast hSup
    have hScale := (mul_le_mul_of_nonneg_right h' (Lattices.sp_pos S.Lpos 0).le).trans_eq
      (show ((r : ℝ) * (S.L : ℝ)^t) * sp S.L S.k 0 = (r : ℝ) * sp S.L S.k t by
        simp only [sp, pow_zero, one_mul, mul_assoc])
    have hs : dist (S.ef (reduceCover (SequenceAverages.N0 S) p))
        (S.ef (reduceCover (SequenceAverages.N0 S) a)) ≤ (r : ℝ) * sp S.L S.k t := h.trans hScale
    simpa only [z, a, ← hL] using hs
  have hAt (j : ℕ) (hj : j ≤ T.k) (y : Level[T, j]) (p : CoverSite) (hp : p ∈ P)
      (hProj : T.ef (reduceCover n p) = levelPoint T j y) :
      dist (levelPoint S j (red j y)) z ≤ (r : ℝ) * sp S.L S.k t := by
    obtain ⟨h₀, h₁⟩ := critical_regular_level_fine_projection S T hL hk hm hj y
    have he : reduceCover n p = SFCov.ups (hS T) T.mT T.k j y := by
      have h := congrArg (crd T 0) (hProj.trans h₀.symm)
      rwa [crd_zero_emb, crd_zero_emb] at h
    rw [← h₁, ← he]
    change dist (S.ef (red 0 (reduceCover n p))) z ≤ _
    rw [hRed]
    exact hCenterDist p hp
  have hAx : InAxialGauge T .mean oneC (V.gauge w) := by
    intro p j hj y hy u
    have hj' : j + 1 ≤ T.k := hj.trans_le p.property.1
    have hP : p.val.1 ≤ t := by
      by_contra! h
      have hx := p.property.2.1.1
      rw [hEmpty _ h] at hx
      exact hx
    have hyΩ : levelPoint T (j + 1) y ∈ T.Ω 1 := by
      apply T.Ω_anti (by omega : 1 ≤ p.val.1)
      exact T.Δ_subset_Ω p.property.1 p.property.2.1.2 p.property.2.1.1 (T.mem_Δy.mp hy).1
    let x := SFCov.ups (hS T) T.mT T.k (j + 1) y
    have hx : T.ef x = levelPoint T (j + 1) y :=
      (critical_regular_level_fine_projection S T hL hk hm hj' y).1
    obtain ⟨a, ha, hLift⟩ := hRoom x x (hx.symm ▸ hyΩ) (by
      change (Blocks.dinf x x : ℝ) ≤ (margin : ℝ) / 2
      rw [dinf_self'' T, Nat.cast_zero]
      positivity)
    have h := hTransport j (hj.trans_le hP) y (hAt _ hj' y a ha (hLift ▸ hx)) u
    simpa only [blockTransport, averaged_oneC, trans_oneC] using h
  have hDataEq := critical_regular_continued_layer_data T W (V.gauge w) t hEmpty hDim A Q hIn hCollar hAgree
  have hGroupAt (j : ℕ) (hj₀ : 1 ≤ j) (hj : j ≤ t) (i : Fin 4) (x : Level[T, j])
      (hx : dist (levelPoint S j (red j x)) z ≤ (r : ℝ) * sp S.L S.k t) :
      averaged T (V.gauge w) j i x ∈ G.carrier := by
    cases j with
    | zero => omega
    | succ j => exact hValue j (by omega) i x hx
  have hCell : ∀ c : LBond T, layerData T W c ∈ G.carrier ∧ ‖(layerData T W c : Mat) - 1‖ ≤ β := by
    intro c
    have hc : c.scale ≤ T.k := c.property.1
    by_cases h₀ : c.scale = 0
    · rw [layerData_scale_zero W c h₀]
      exact ⟨gaugedCoverExtension_mem P F G (fun i x _ _ => hU i _) w hw _ _, hFine _ _⟩
    have hcPos : 1 ≤ c.scale := by omega
    have h₁ : c.scale ≤ t := by
      by_contra! hh
      have h : c.val.2.1 ∈ T.Ω c.scale ∨ c.val.2.1 + step T c.scale c.val.2.2 ∈ T.Ω c.scale :=
        c.property.2.2.1
      rw [hEmpty _ hh] at h
      exact h.elim id id
    let j := c.scale
    let x := crd T j c.val.2.1
    have hx : levelPoint T j x = c.val.2.1 := levelPoint_crd T hc c.property.2.1
    have hInitial := observation_center_mem_block T hc (initialFine T c) (initialFine_inLat T c)
    have hQ : initialFine T c ∈ Q := observation_layer_box_inside T t hEmpty A Q hIn hCollar c hcPos _
      (Finset.mem_union_left _ hInitial)
    obtain ⟨p, hp, hpEq, -⟩ := hBond 0 (initialFine T c) hQ
    have hProj : T.ef (reduceCover n p) = levelPoint T j x := by rw [hpEq, ef_initialFine, hx]
    obtain ⟨u, hu, hLevel⟩ := critical_regular_lift_level T hc x p hProj
    have hVal : layerData T (V.gauge w) c ∈ G.carrier :=
      hGroupAt j hcPos h₁ c.val.2.2 x (hAt j hc x p hp hProj)
    refine ⟨hDataEq c hcPos ▸ hVal, ?_⟩
    rw [hDataEq c hcPos]
    change ‖(averaged T (V.gauge w) j c.val.2.2 x : Mat) - 1‖ ≤ β
    have hu' : reduceCover (nn (hS T) T.mT T.k j) u = x := hLevel
    rw [← hu']
    exact hLink j h₁ u c.val.2.2 (hu ▸ hCoverCoords p hp)
  exact ⟨hFine, critical_regular_continued_axial T W (V.gauge w) t hEmpty hDim A Q hIn hCollar hAgree hAx,
    hCell, hDataEq⟩

end

end CoreLean.RetainedVariational
