module

public import CoreLean.RetainedCriticalRegularAxialLink

@[expose] public section

/-! Choose the observation gauge and bound all its lifted links. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths RetainedGauge AxialStraightLattice MultiscaleAverages
  SeqDom SequenceAverages SequenceIndex RelativeAverage LevelsBridge BlockPaths Metric
open WalkLocal LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The gauges and link estimates of the observation construction,
uniform over all levels whose covering bonds are in the continuation
box. The top-scale coefficient also remains available separately. -/
theorem critical_regular_choose_observation_gauge_on (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cOld cData : ℝ, 0 < cOld ∧ 0 < cData ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT),
    2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (n r : ℕ) (c₀ : CoverSite), n + 1 ≤ T.k →
    ∀ (U : Cfg[S]) (Vdata : LBond S → Matˣ) (α ε : ℝ),
      (∀ c, Vdata c ∈ G.carrier) → layerData S U = Vdata →
      0 ≤ α → α ≤ cOld → 0 ≤ ε → ε ≤ cData →
      IsGField G U → ∀ (Z : Set (Tor (ellT S.L S.mT))),
      RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α → RegularDataOn S Z Vdata ε →
    let t := n + 1
    let B := criticalRegularTopBox c₀ (r + 2)
    let D : ℝ := (r : ℝ) + 3
    let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
    let δ := 3 * Real.sqrt N * (2 * r + 5) * (2 * (L : ℝ)^2 * ε)
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω n \ S.Ω (n + 2) →
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ Z →
    2 * r + 5 < nn (hS T) T.mT T.k t →
    ∃ w : Site (SequenceAverages.N0 T) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ j < t, ∀ y : Level[T, j + 1],
        levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) p = 1) ∧
      (∀ i c, c ∈ B.fineSites 1 0 → c + coverUnit i ∈ B.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) ∧
      (∀ j < t, ∀ i (x : Level[T, j + 1]),
        levelPoint S (j + 1) (red (j + 1) x) ∈ closedBall z (D * sp S.L S.k t) →
        averaged T (V.gauge w) (j + 1) i x ∈ G.carrier) ∧
      ∀ j < t, ∀ (u : CoverSite) (i : Fin 4),
        (∀ d, |((Lz (hS T)) ^ j • u) d - ((Lz (hS T)) ^ t • c₀) d| ≤
          (r : ℤ) * (Lz (hS T))^t) →
        ‖(averaged T (V.gauge w) j i (reduceCover (nn (hS T) T.mT T.k j) u) : Mat) - 1‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ := by
  let h := (L - 1) / 2
  let La : ℝ := (L : ℝ)^2
  let Q : ℝ := 2 ^ 27 * (N : ℝ) * La
  have hLa : 0 < La := by dsimp [La]; positivity
  have hNp : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hQ : 0 < Q := mul_pos (mul_pos (by norm_num) hNp) hLa
  obtain ⟨c₀, cReg, hc₀, hcReg, hData⟩ := critical_regular_observation_data_on_ball_on G hGc hG L hL₀
  obtain ⟨cMean, hcMean, hMean⟩ := critical_regular_periodic_axial_gauge G hGc h
  obtain ⟨cs, hcs, hLinks⟩ := critical_regular_observation_region_link_bound_on G hG hGc L hL₀
  let cOld := min (min cReg cs / La) (cMean / 2)
  let cData := min (c₀ / La) (1 / Q)
  refine ⟨cOld, cData, lt_min (div_pos (lt_min hcReg hcs) hLa) (by positivity),
    lt_min (div_pos hc₀ hLa) (by positivity), ?_⟩
  intro S T hSL hL hk hm hRM n r c Udepth U Vdata α ε hVg hV hα hOld hε hNew hU Z hReg hRegData
  intro t B D z δ red V hBall hBallZ hPeriod
  have hSWidth : hS S = h := by rw [hS, hSL]
  have hST : t ≤ S.k := Udepth.trans_eq hk.symm
  have hαReg : La * α ≤ min cReg cs := by
    rw [mul_comm]
    exact (le_div_iff₀ hLa).mp (hOld.trans (min_le_left _ _))
  have hεCut : ε * La ≤ c₀ := (le_div_iff₀ hLa).mp (hNew.trans (min_le_left _ _))
  have hεQuad : Q * ε ≤ 1 :=
    mul_comm ε Q ▸ (le_div_iff₀ hQ).mp (hNew.trans (min_le_right _ _))
  have hαMean : 2 * α ≤ cMean := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : 0 < (2 : ℝ))).mp (hOld.trans (min_le_right _ _))
  have hD : 2 ≤ D := by dsimp only [D]; linarith only [Nat.cast_nonneg (α := ℝ) r]
  let P := {x : Level[S, t] | levelPoint S t x ∈ closedBall z (D * sp S.L S.k t)}
  let inside (j : ℕ) (x : Level[S, j + 1]) := levelPoint S (j + 1) x ∈ closedBall z (D * sp S.L S.k t)
  obtain ⟨hGroup, hTop, hBlocks⟩ := hData S hSL hRM n (by omega) U Vdata α ε hVg hV hα hε
    (hαReg.trans (min_le_left _ _)) hεCut hεQuad hU Z hReg hRegData z D (zero_le_two.trans hD) hBall hBallZ
  have hCover (x : CoverSite) (hx : x ∈ B.fineSites 1 0) :
      reduceCover (nn (hS S) S.mT S.k t) x ∈ P := by
    apply Metric.mem_closedBall.mpr
    have hDist := critical_regular_cover_top_distance S hST x c (r + 2)
      ((critical_regular_top_box_iff c x (r + 2)).mp hx)
    exact hDist.trans (mul_le_mul_of_nonneg_right (by push_cast; dsimp [D]; linarith)
      (Lattices.sp_pos S.Lpos _).le)
  obtain ⟨u, hu, hTopGauge⟩ :=
    critical_regular_periodic_top_gauge G S T hL hk hm U t Udepth B (2 * r + 5)
      (by intro i; simp [B, criticalRegularTopBox, CoverGridBox.fineLengths]; omega)
      (by intro i; simpa [B, criticalRegularTopBox, CoverGridBox.fineLengths, Nat.mul_add,
        Nat.add_assoc] using hPeriod)
      P (2 * La * ε) (by positivity) (hGroup n le_rfl) hTop hCover
  let v (j : ℕ) (x : Level[T, j]) : Matˣ :=
    if hj : j = t then u (hj ▸ x) else 1
  have hv (j : ℕ) (x : Level[T, j]) : v j x ∈ G.carrier := by
    unfold v
    split
    · exact hu _
    · exact G.carrier.one_mem
  obtain ⟨w, hw, hGauge, hAxial⟩ :=
    hMean S T hSWidth hL hk hm U t Udepth v hv inside (2 * α) (by positivity) hαMean
      (fun j hj y hy => hBlocks j (by omega) y hy)
  have hvTop : v t = u := funext fun x => by simp [v]
  have hTopBound (i : Fin 4) (x : CoverSite) (hx : x ∈ B.fineSites 1 0)
      (hx' : x + coverUnit i ∈ B.fineSites 1 0) :
      ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) x) : Mat) - 1‖ ≤ δ := by
    rw [hGauge, hvTop]
    simpa only [δ, La, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hTopGauge i x hx hx'
  have hValues (j : ℕ) (hj : j < t) (i : Fin 4) (x : Level[T, j + 1])
      (hx : levelPoint S (j + 1) (red (j + 1) x) ∈ closedBall z (D * sp S.L S.k t)) :
      averaged T (V.gauge w) (j + 1) i x ∈ G.carrier := by
    have hj' : j + 1 ≤ T.k := hj.trans_le Udepth
    have hGauge' : averaged T (V.gauge w) (j + 1) =
        (averaged T V (j + 1)).gauge (w ∘ SFCov.ups (hS T) T.mT T.k (j + 1)) :=
      SFCov.Mpow_gauge _ _ _ V w (j + 1) hj'
    have hAvg : averaged T V (j + 1) i x = averaged S U (j + 1) i (red (j + 1) x) :=
      critical_regular_sequence_averages_pullback S T hL hk hm U (j + 1) hj' i x
    rw [hGauge', Config.gauge, hAvg]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hw _) (hGroup j (by omega) i _ hx)) (G.carrier.inv_mem (hw _))
  refine ⟨w, hw, hAxial, hTopBound, hValues, ?_⟩
  intro j hj u₀ i hu₀
  obtain ⟨b, hbNear, hb, hb', hStart, hEnd⟩ :=
    critical_regular_cover_link_in_top_box (hS T) T.mT T.k j t (by omega) hj.le c u₀ i r hu₀
  have hCenter := critical_regular_cover_top_distance S hST b c (r + 1) hbNear
  have hCenter' : dist (levelPoint S t (reduceCover (nn (hS S) S.mT S.k t) b)) z ≤
      (D - 2) * sp S.L S.k t := by
    have hRadius : ((r + 1 : ℕ) : ℝ) = D - 2 := by push_cast; dsimp only [D]; ring
    rwa [hRadius] at hCenter
  exact hLinks S T hSL hL hk hm U t (by omega) Udepth w hw α δ hα
    (hαReg.trans (min_le_right _ _)) (by dsimp [δ]; positivity) hU Z hReg z D hD
    (fun q hq => (hBall hq).1) hBallZ hAxial i b hCenter' (hTopBound i b hb hb') j hj i _ hStart
    (by rwa [← reduceCover_step])

theorem critical_regular_choose_observation_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cOld cData : ℝ, 0 < cOld ∧ 0 < cData ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT),
    2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (n r : ℕ) (c₀ : CoverSite), n + 1 ≤ T.k →
    ∀ (U : Cfg[S]) (Vdata : LBond S → Matˣ) (α ε : ℝ),
      (∀ c, Vdata c ∈ G.carrier) → layerData S U = Vdata →
      0 ≤ α → α ≤ cOld → 0 ≤ ε → ε ≤ cData →
      RegularField S hG U α → RegularData S Vdata ε →
    let t := n + 1
    let B := criticalRegularTopBox c₀ (r + 2)
    let D : ℝ := (r : ℝ) + 3
    let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
    let δ := 3 * Real.sqrt N * (2 * r + 5) * (2 * (L : ℝ)^2 * ε)
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω n \ S.Ω (n + 2) →
    2 * r + 5 < nn (hS T) T.mT T.k t →
    ∃ w : Site (SequenceAverages.N0 T) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      (∀ j < t, ∀ y : Level[T, j + 1],
        levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) p = 1) ∧
      (∀ i c, c ∈ B.fineSites 1 0 → c + coverUnit i ∈ B.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) ∧
      (∀ j < t, ∀ i (x : Level[T, j + 1]),
        levelPoint S (j + 1) (red (j + 1) x) ∈ closedBall z (D * sp S.L S.k t) →
        averaged T (V.gauge w) (j + 1) i x ∈ G.carrier) ∧
      ∀ j < t, ∀ (u : CoverSite) (i : Fin 4),
        (∀ d, |((Lz (hS T)) ^ j • u) d - ((Lz (hS T)) ^ t • c₀) d| ≤
          (r : ℤ) * (Lz (hS T))^t) →
        ‖(averaged T (V.gauge w) j i (reduceCover (nn (hS T) T.mT T.k j) u) : Mat) - 1‖ ≤
          max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ := by
  obtain ⟨cOld, cData, hOld, hData, h⟩ := critical_regular_choose_observation_gauge_on G hGc hG L hL₀
  refine ⟨cOld, cData, hOld, hData, ?_⟩
  intro S T hSL hL hk hm hRM n r c₀ ht U Vdata α ε hGdata hV hα hαCut hε hεCut hReg hDataReg
    t B D z δ red V hBall
  have hReg' := retained_base_bounds_of_regular hG S U hα hReg
  exact h S T hSL hL hk hm hRM n r c₀ ht U Vdata α ε hGdata hV hα hαCut hε hεCut hReg.1 Set.univ
    (by simpa only [Set.preimage_univ] using hReg') ((regularDataOn_univ_iff S _ ε).2 hDataReg)
    hBall (Set.subset_univ _)

end

end CoreLean.RetainedVariational
