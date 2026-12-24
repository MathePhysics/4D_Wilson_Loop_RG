module

public import CoreLean.RetainedCriticalRegularExteriorLink
public import CoreLean.RetainedCriticalRegularContinuedData
public import CoreLean.RetainedCriticalRegularConstraint

@[expose] public section

/-! The actual prescribed layer data read by a nearby constraint row. -/
namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages SequenceIndex RetainedGauge
  RelativeAverage MultiscaleAverages RetainedInteriorStraddling AxialStraightLattice Metric BlockPaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- An inner retained site lifts into the observation box by using the
corresponding units on the fine covering lattice. -/
private theorem inner_data_lift (T : SeqDom) {t j q r : ℕ} (hj : j ≤ T.k)
    (hq : r + 1 ≤ q) (z : CoverSite) (x : Level[T, j])
    (hDist : dist (levelPoint T j x) (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
      (r : ℝ) * sp T.L T.k t) :
    let width := T.L ^ (T.mM + t)
    let B := criticalRegularObservationBox z width q
    ∃ u : CoverSite, reduceCover (nn (hS T) T.mT T.k j) u = x ∧
      (∀ i, |((T.L : ℤ)^j • u) i - z i| ≤ (r * T.L ^ t : ℕ)) ∧
      (T.L : ℤ)^j • u ∈ B.fineSites width 0 := by
  intro width B
  obtain ⟨u, hu, hNear⟩ := critical_regular_retained_point_near T hj z r x hDist
  refine ⟨u, hu, hNear, (critical_regular_observation_box_bounds z (pow_pos T.Lpos _) 0).1 _ ?_⟩
  have hq' : (r : ℤ) ≤ (q : ℤ) - 1 := by exact_mod_cast (by omega : (r : ℤ) ≤ (q : ℤ) - 1)
  have hPow : T.L ^ t ≤ width := Nat.pow_le_pow_right T.Lpos (Nat.le_add_left _ _)
  intro i
  refine (hNear i).trans ?_
  push_cast
  calc
    (r : ℤ) * (T.L : ℤ)^t ≤ ((q : ℤ) - 1) * (T.L : ℤ)^t :=
      mul_le_mul_of_nonneg_right hq' (by positivity)
    _ ≤ ((q : ℤ) - 1) * (width : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hPow) (by omega)

private theorem inner_data_project_lift (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    {j : ℕ} (hj : j ≤ T.k) (u : CoverSite) :
    let x := reduceCover (nn (hS T) T.mT T.k j) u
    let e := ((T.L : ℤ)^j) • u
    T.ef (reduceCover (SequenceAverages.N0 T) e) = levelPoint T j x ∧
      S.ef (reduceCover (SequenceAverages.N0 S) e) =
        levelPoint S j (criticalRegularSequenceReduction S T hL hk hm j x) := by
  intro x e
  refine ⟨(critical_regular_cover_top_point T hj u).symm, ?_⟩
  have hRed : criticalRegularSequenceReduction S T hL hk hm j x =
      reduceCover (nn (hS S) S.mT S.k j) u :=
    critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm j) u
  rw [hRed, critical_regular_cover_top_point S (hj.trans_eq hk.symm) u]
  simp only [e, hL]

private theorem inner_data_extend_step (B : CoverGridBox) (width margin : ℕ) (hMargin : 1 ≤ margin)
    (i : Fin 4) (u : CoverSite) (hu : u ∈ B.fineSites width 0) :
    u + coverUnit i ∈ B.fineSites width margin := by
  intro d
  have ht : (u + coverUnit i) d = u d + if d = i then 1 else 0 := by
    simp [coverUnit, Pi.single_apply]
  have hLo := (hu d).1
  have hHi := (hu d).2
  change (width : ℤ) * B.firstCell d - (width / 2 : ℕ) - margin ≤ (u + coverUnit i) d ∧
    (u + coverUnit i) d ≤ (width : ℤ) * (B.firstCell d + B.cells d - 1) + (width / 2 : ℕ) + margin
  change (width : ℤ) * B.firstCell d - (width / 2 : ℕ) - (0 : ℕ) ≤ u d at hLo
  change u d ≤ (width : ℤ) * (B.firstCell d + B.cells d - 1) + (width / 2 : ℕ) + (0 : ℕ) at hHi
  rw [ht]
  split_ifs <;> constructor <;> omega

omit [NeZero N] in
private theorem inner_data_layer_read (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT)
    (U : Cfg[S]) (w : Fine[T] → Matˣ) (B : CoverGridBox) (width margin : ℕ)
    (hMargin : 1 ≤ margin) (hInj : Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width margin)) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    let W := gaugedCoverExtension (B.fineSites width margin)
      (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    (∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c) →
    ∀ (b : LBond T) (j : ℕ) (_hj : b.scale = j) (u : CoverSite),
      reduceCover (nn (hS T) T.mT T.k j) u = crd T j b.val.2.1 →
      (T.L : ℤ)^j • u ∈ B.fineSites width 0 →
      layerData T W b = averaged T (V.gauge w) j b.val.2.2
        (reduceCover (nn (hS T) T.mT T.k j) u) := by
  intro red V W hAgree b j hj u hu hBox
  cases j with
  | zero =>
    have hp : u ∈ B.fineSites width 0 := by simpa only [pow_zero, one_smul] using hBox
    have hp' := inner_data_extend_step B width margin hMargin b.val.2.2 u hp
    have hKeep := gaugedCoverExtension_inside (B.fineSites width margin)
      (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w hInj b.val.2.2
      (B.fineSites_mono_margin width (Nat.zero_le _) hp) hp'
    rw [layerData_scale_zero W b hj, ← hu]
    change W b.val.2.2 (reduceCover (SequenceAverages.N0 T) u) =
      (V.gauge w) b.val.2.2 (reduceCover (SequenceAverages.N0 T) u)
    have hRed : red 0 (reduceCover (SequenceAverages.N0 T) u) =
        reduceCover (SequenceAverages.N0 S) u :=
      critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm 0) u
    change W b.val.2.2 (reduceCover (SequenceAverages.N0 T) u) = _ at hKeep
    rw [hKeep, Config.gauge, ← reduceCover_step]
    change _ = w (reduceCover (SequenceAverages.N0 T) u) *
      U b.val.2.2 (red 0 (reduceCover (SequenceAverages.N0 T) u)) *
      (w (reduceCover (SequenceAverages.N0 T) (u + coverUnit b.val.2.2)))⁻¹
    rw [hRed]
  | succ j =>
    rw [hAgree b (by omega), hu]
    unfold layerData
    rw [hj]

/-- Every layer bond with both endpoints in the inner buffer reads
prescribed data with the sharper observation-gauge bound. -/
theorem critical_regular_inner_data_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (hM : S.mM = T.mM)
      (U : Cfg[S]) (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      ∀ (Z : Set (Tor (ellT S.L S.mT))), RegularDataOn S Z (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ (n R q r : ℕ) (c₀ : CoverSite), n < T.k → r + 3 ≤ q →
      let t := n + 1
      let width := S.L ^ (S.mM + t)
      let margin := 2 * (R + 3) * width
      let z := ((S.L : ℤ)^t) • c₀
      let B := criticalRegularObservationBox z width q
      let rBig := ((q + 2) + 2 * (R + 3)) * S.L ^ S.mM
      let Btop := criticalRegularTopBox c₀ (rBig + 2)
      let D : ℝ := (rBig : ℝ) + 3
      let red := criticalRegularSequenceReduction S T hL hk hm
      let V : Cfg[T] := fun i x => U i (red 0 x)
      let W := gaugedCoverExtension (B.fineSites width margin)
        (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
      (∀ j, t < j → T.Ω j = ∅) →
      Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) →
      (∀ x ∈ B.fineSites width 0,
        T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω n ∧
        (S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ S.Ω t →
          T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω t)) →
      closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆ S.Ω n →
      closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆ Z →
      (∀ y : Level[T, t],
        levelPoint S t (red t y) ∈ closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z))
          (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) n) (up (hS T) T.mT T.k n y) (hS T) p = 1) →
      (∀ i c, c ∈ Btop.fineSites 1 0 → c + coverUnit i ∈ Btop.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
      (∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c) →
      ∀ b : LBond T,
        dist b.val.2.1 (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
          ((r : ℝ) + 2) * sp T.L T.k t →
        dist (T.bend b.scale b.val.2.1 b.val.2.2) (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
          ((r : ℝ) + 2) * sp T.L T.k t →
        ‖(layerData T W b : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  obtain ⟨cax, hcax, hExterior⟩ := critical_regular_observation_exterior_link_on G hGc L hL₀
  refine ⟨cax, hcax, ?_⟩
  intro S T hSL hL hk hm hM U w hw ε δ hε hδ hCut Z hData hGroup n R q r c₀ hn hRQ
    t width margin z B rBig Btop D red V W hEmpty hInj hInner hBall hBallZ hAx hTop hAgree b hDist hDist'
  have htT : t ≤ T.k := hn
  have hMpos : 0 < S.L ^ S.mM := pow_pos S.Lpos _
  have hBig : q ≤ rBig := by
    exact (show q ≤ (q + 2) + 2 * (R + 3) by omega).trans (Nat.le_mul_of_pos_right _ hMpos)
  have hBig' : r + 2 ≤ rBig := (by omega : r + 2 ≤ q).trans hBig
  have hMargin : 1 ≤ margin := by
    exact Nat.succ_le_of_lt (mul_pos (by omega) (pow_pos S.Lpos _))
  have hInj' := hInj.mono (B.fineSites_mono_margin width (Nat.le_succ _))
  let a := sp T.L T.k t
  let zT := T.ef (reduceCover (SequenceAverages.N0 T) z)
  have hLz : Lz (hS T) = (T.L : ℤ) := by rw [Lz_nat, ← L_eq T]
  have hRead (j : ℕ) (hj : b.scale = j) :
      ∃ u : CoverSite, (∀ d, |((T.L : ℤ)^j • u) d - z d| ≤ ((r + 2) * T.L ^ t : ℕ)) ∧
        reduceCover (nn (hS T) T.mT T.k j) u = crd T j b.val.2.1 ∧
        let x := reduceCover (nn (hS T) T.mT T.k j) u
        layerData T W b = averaged T (V.gauge w) j b.val.2.2 x ∧
        levelPoint T j x ∈ T.Ω n ∧
        (levelPoint S j (red j x) ∈ S.Ω t → levelPoint T j x ∈ T.Ω t) ∧
        (levelPoint S j (red j (x + unit _ b.val.2.2)) ∈ S.Ω t →
          levelPoint T j (x + unit _ b.val.2.2) ∈ T.Ω t) := by
    have hjT : j ≤ T.k := hj ▸ b.property.1
    let x := crd T j b.val.2.1
    let y := x + unit _ b.val.2.2
    have hx : levelPoint T j x = b.val.2.1 := levelPoint_crd T hjT (hj ▸ b.property.2.1)
    have hy : levelPoint T j y = T.bend b.scale b.val.2.1 b.val.2.2 := by
      change levelPoint T j (x + unit _ b.val.2.2) = _
      rw [levelPoint_step T hjT, hx, hj, SFBounds.bend_eq_step]
    have hxDist : dist (levelPoint T j x) zT ≤ ((r + 2 : ℕ) : ℝ) * a := by
      simpa only [hx, Nat.cast_add, Nat.cast_ofNat] using hDist
    have hyDist : dist (levelPoint T j y) zT ≤ ((r + 2 : ℕ) : ℝ) * a := by
      simpa only [hy, Nat.cast_add, Nat.cast_ofNat] using hDist'
    have hqR : r + 2 + 1 ≤ q := by omega
    obtain ⟨u, hu, hNear, hBoxU⟩ := inner_data_lift T hjT hqR z x hxDist
    obtain ⟨v, hv, _, hBoxV⟩ := inner_data_lift T hjT hqR z y hyDist
    have hBoxU' : (T.L : ℤ)^j • u ∈ B.fineSites width 0 := by
      simpa only [B, width, ← hM, ← hL] using hBoxU
    have hBoxV' : (T.L : ℤ)^j • v ∈ B.fineSites width 0 := by
      simpa only [B, width, ← hM, ← hL] using hBoxV
    obtain ⟨hTu, hSu⟩ := inner_data_project_lift S T hL hk hm hjT u
    obtain ⟨hTv, hSv⟩ := inner_data_project_lift S T hL hk hm hjT v
    obtain ⟨huN, huT⟩ := hInner _ hBoxU'
    obtain ⟨_, hvT⟩ := hInner _ hBoxV'
    have hInput := inner_data_layer_read S T hL hk hm U w B width margin hMargin hInj' hAgree b j hj u hu hBoxU'
    have he : reduceCover (nn (hS T) T.mT T.k j) u + unit _ b.val.2.2 =
        reduceCover (nn (hS T) T.mT T.k j) v := by rw [hu, hv]
    refine ⟨u, hNear, hu, hInput, hTu ▸ huN, fun h => ?_, fun h => ?_⟩
    · exact hTu ▸ huT (hSu ▸ h)
    · rw [he] at h ⊢
      exact hTv ▸ hvT (hSv ▸ h)
  have hN : n ≤ b.scale := by
    obtain ⟨u, _, hu, _, hIn, _, _⟩ := hRead b.scale rfl
    have hx : levelPoint T b.scale (reduceCover (nn (hS T) T.mT T.k b.scale) u) = b.val.2.1 := by
      rw [hu]; exact levelPoint_crd T b.property.1 b.property.2.1
    by_contra! h
    exact b.property.2.2.2.1 (T.Ω_anti (by omega : b.scale + 1 ≤ n) (hx ▸ hIn))
  have hT : b.scale ≤ t := by
    by_contra! h
    have hb := b.property.2.2.1
    change b.val.2.1 ∈ T.Ω b.scale ∨ b.val.2.1 + step T b.scale b.val.2.2 ∈ T.Ω b.scale at hb
    rw [hEmpty _ h] at hb
    exact hb.elim id id
  have hCase : b.scale = t ∨ b.scale = n := by dsimp only [t] at hT ⊢; omega
  rcases hCase with hj | hj
  · obtain ⟨u, huNear, _, hVal, _, _, _⟩ := hRead t hj
    have hTopCoord (d : Fin 4) : |u d - c₀ d| ≤ (r + 2 : ℕ) := by
      have h := huNear d
      have hp : 0 < (T.L : ℤ)^t := pow_pos (Int.natCast_pos.mpr T.Lpos) _
      change |(T.L : ℤ)^t * u d - (S.L : ℤ)^t * c₀ d| ≤ _ at h
      rw [hL, ← mul_sub, abs_mul, abs_of_pos hp, Nat.cast_mul, Nat.cast_pow, mul_comm] at h
      exact le_of_mul_le_mul_right h hp
    have hu : u ∈ Btop.fineSites 1 0 := by
      apply (critical_regular_top_box_iff _ _ _).2
      intro d
      exact (hTopCoord d).trans (by exact_mod_cast (show r + 2 ≤ rBig + 2 by omega))
    have hu' : u + coverUnit b.val.2.2 ∈ Btop.fineSites 1 0 := by
      apply (critical_regular_top_box_iff _ _ _).2
      intro d
      have hOne : |coverUnit b.val.2.2 d| ≤ 1 := by
        by_cases hd : d = b.val.2.2
        · simp [coverUnit, hd]
        · simp [coverUnit, Pi.single_eq_of_ne hd]
      have hEq : (u + coverUnit b.val.2.2) d - c₀ d = (u d - c₀ d) + coverUnit b.val.2.2 d := by
        simp only [Pi.add_apply]
        abel
      rw [hEq]
      have h := (abs_add_le _ _).trans (add_le_add (hTopCoord d) hOne)
      exact h.trans (by push_cast; omega)
    rw [hVal]
    exact (hTop b.val.2.2 u hu hu').trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨u, huNear, hu, hVal, _, huOut, huOut'⟩ := hRead n hj
    let x := reduceCover (nn (hS T) T.mT T.k n) u
    have hx : levelPoint T n x = b.val.2.1 := by
      change levelPoint T n (reduceCover (nn (hS T) T.mT T.k n) u) = b.val.2.1
      rw [hu]
      exact levelPoint_crd T hn.le (hj ▸ b.property.2.1)
    have hy : levelPoint T n (x + unit _ b.val.2.2) = T.bend b.scale b.val.2.1 b.val.2.2 := by
      rw [levelPoint_step T hn.le, hx, hj, SFBounds.bend_eq_step]
    have hOut : levelPoint S n (red n x) ∉ S.Ω t := by
      intro h
      have hIn : b.val.2.1 ∈ T.Ω t := hx ▸ huOut h
      exact b.property.2.2.2.1 ((congrArg (fun j => T.Ω (j + 1)) hj).symm ▸ hIn)
    have hOut' : levelPoint S n (red n (x + unit _ b.val.2.2)) ∉ S.Ω t := by
      intro h
      have hIn : T.bend b.scale b.val.2.1 b.val.2.2 ∈ T.Ω t := hy ▸ huOut' h
      have hExteriorEnd : T.bend b.scale b.val.2.1 b.val.2.2 ∉ T.Ω (b.scale + 1) := by
        rw [SFBounds.bend_eq_step]
        exact b.property.2.2.2.2
      exact hExteriorEnd ((congrArg (fun j => T.Ω (j + 1)) hj).symm ▸ hIn)
    have hNear' (d : Fin 4) :
        |((Lz (hS T))^n • u) d - ((Lz (hS T))^t • c₀) d| ≤
          (rBig : ℤ) * (Lz (hS T))^t := by
      rw [hLz]
      have h := huNear d
      rw [show z = ((T.L : ℤ)^t) • c₀ from by dsimp only [z]; rw [hL]] at h
      push_cast at h
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hBig') (by positivity))
    rw [hVal]
    exact hExterior S T hSL hL hk hm U w hw ε δ hε hδ hCut Z hData hGroup n hn rBig c₀
      hBall hBallZ hAx hTop u b.val.2.2 hNear' hOut hOut'
theorem critical_regular_inner_data (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cax : ℝ, 0 < cax ∧
    ∀ (S T : SeqDom), S.L = L →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (hM : S.mM = T.mM)
      (U : Cfg[S]) (w : Fine[T] → Matˣ), (∀ x, w x ∈ G.carrier) →
    ∀ ε δ : ℝ, 0 ≤ ε → 0 ≤ δ → (L : ℝ)^2 * ε + δ ≤ cax →
      RegularData S (layerData S U) ε → (∀ c, layerData S U c ∈ G.carrier) →
    ∀ (n R q r : ℕ) (c₀ : CoverSite), n < T.k → r + 3 ≤ q →
      let t := n + 1
      let width := S.L ^ (S.mM + t)
      let margin := 2 * (R + 3) * width
      let z := ((S.L : ℤ)^t) • c₀
      let B := criticalRegularObservationBox z width q
      let rBig := ((q + 2) + 2 * (R + 3)) * S.L ^ S.mM
      let Btop := criticalRegularTopBox c₀ (rBig + 2)
      let D : ℝ := (rBig : ℝ) + 3
      let red := criticalRegularSequenceReduction S T hL hk hm
      let V : Cfg[T] := fun i x => U i (red 0 x)
      let W := gaugedCoverExtension (B.fineSites width margin)
        (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
      (∀ j, t < j → T.Ω j = ∅) →
      Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) →
      (∀ x ∈ B.fineSites width 0,
        T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω n ∧
        (S.ef (reduceCover (SequenceAverages.N0 S) x) ∈ S.Ω t →
          T.ef (reduceCover (SequenceAverages.N0 T) x) ∈ T.Ω t)) →
      closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z)) ((D + 2) * sp S.L S.k t) ⊆ S.Ω n →
      (∀ y : Level[T, t],
        levelPoint S t (red t y) ∈ closedBall (S.ef (reduceCover (SequenceAverages.N0 S) z))
          (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) n) (up (hS T) T.mT T.k n y) (hS T) p = 1) →
      (∀ i c, c ∈ Btop.fineSites 1 0 → c + coverUnit i ∈ Btop.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) →
      (∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c) →
      ∀ b : LBond T,
        dist b.val.2.1 (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
          ((r : ℝ) + 2) * sp T.L T.k t →
        dist (T.bend b.scale b.val.2.1 b.val.2.2) (T.ef (reduceCover (SequenceAverages.N0 T) z)) ≤
          ((r : ℝ) + 2) * sp T.L T.k t →
        ‖(layerData T W b : Mat) - 1‖ ≤ 59 * Real.sqrt N * ((L : ℝ)^2 * ε) + δ := by
  obtain ⟨cax, hcax, h⟩ := critical_regular_inner_data_on G hGc L hL₀
  refine ⟨cax, hcax, ?_⟩
  intro S T hSL hL hk hm hM U w hw ε δ hε hδ hCut hData hGroup n R q r c₀ hn hRQ
    t width margin z B rBig Btop D red V W hEmpty hInj hInner hBall
  exact h S T hSL hL hk hm hM U w hw ε δ hε hδ hCut Set.univ ((regularDataOn_univ_iff S _ ε).2 hData)
    hGroup n R q r c₀ hn hRQ hEmpty hInj hInner hBall (Set.subset_univ _)

omit [NeZero N] in
/-- Apply the inner bond estimate to every datum actually read by the
nearby constraint, including the two endpoint-factor blocks. -/
theorem critical_regular_inner_constraint_reads (T : SeqDom) {t : ℕ}
    (hEmpty : ∀ j, t < j → T.Ω j = ∅) (W : Cfg[T]) (z : Fine[T]) (r K : ℝ)
    (hBound : ∀ b : LBond T,
      dist b.val.2.1 (T.ef z) ≤ (r + 2) * sp T.L T.k t →
      dist (T.bend b.scale b.val.2.1 b.val.2.2) (T.ef z) ≤ (r + 2) * sp T.L T.k t →
      ‖(layerData T W b : Mat) - 1‖ ≤ K) :
    ∀ c : LBond T, dist c.val.2.1 (T.ef z) ≤ r * sp T.L T.k t →
      ∀ b, criticalRegularConstraintUses T c b → ‖(layerData T W b : Mat) - 1‖ ≤ K := by
  intro c hc b hb
  obtain ⟨h₀, h₁⟩ := (critical_regular_constraint_row_distance T hEmpty z r c).2 hc b hb
  exact hBound b h₀ h₁

end

end CoreLean.RetainedVariational