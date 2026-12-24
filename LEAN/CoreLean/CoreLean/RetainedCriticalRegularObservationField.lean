module

public import CoreLean.RetainedCriticalRegularContinuedData
public import CoreLean.RetainedCriticalRegularExteriorLink
public import CoreLean.RetainedCriticalRegularObservationEstimate

@[expose] public section

/-! The continued critical field of a physical observation box. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths LatticeKappa SeqDom SequenceAverages RetainedGauge RelativeAverage
  SequenceIndex MultiscaleAverages BlockPaths AxialStraightLattice Metric
open WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- A single coordinate bound for the enlarged observation rectangle
in top-scale units. -/
def criticalRegularTopRadius (M R q : ℕ) : ℕ :=
  (q + 2 + 2 * (R + 3)) * M

theorem critical_regular_observation_box_top_bound (S : SeqDom) (z : CoverSite)
    (t R q : ℕ) :
    let width := S.L ^ (S.mM + t)
    let margin := 2 * (R + 3) * width
    let B := criticalRegularObservationBox z width q
    let r := criticalRegularTopRadius (S.L ^ S.mM) R q
    (((q : ℝ) + 2) * width + margin) * a0 S = (r : ℝ) * sp S.L S.k t ∧
    ∀ x ∈ B.fineSites width margin, ∀ i, |x i - z i| ≤ (r * S.L ^ t : ℕ) := by
  intro width margin B r
  have hw : 0 < width := pow_pos S.Lpos _
  have hs : sp S.L S.k t = (S.L : ℝ)^t * a0 S := rfl
  constructor
  · simp only [width, margin, r, criticalRegularTopRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add, hs]
    ring
  · intro x hx i
    have h := (critical_regular_observation_box_bounds z (q := q) hw margin).2 x hx i
    refine h.trans_eq ?_
    simp only [width, margin, r, criticalRegularTopRadius, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, pow_add]
    ring

private theorem critical_regular_top_link_in_box (c u : CoverSite) (i : Fin 4) (r : ℕ)
    (hu : ∀ d, |u d - c d| ≤ (r : ℤ)) :
    u ∈ (criticalRegularTopBox c (r + 2)).fineSites 1 0 ∧
      u + coverUnit i ∈ (criticalRegularTopBox c (r + 2)).fineSites 1 0 := by
  rw [critical_regular_top_box_iff, critical_regular_top_box_iff]
  refine ⟨fun d => (hu d).trans (by omega), fun d => ?_⟩
  have hi : |coverUnit i d| ≤ 1 := by
    by_cases h : d = i
    · subst d
      simp [coverUnit]
    · simp [coverUnit, Pi.single_eq_of_ne h]
  have hEq : (u + coverUnit i) d - c d = (u d - c d) + coverUnit i d := by
    change u d + coverUnit i d - c d = _
    abel
  rw [hEq]
  exact (abs_add_le _ _).trans ((add_le_add (hu d) hi).trans (by push_cast; omega))

/-- On the actual auxiliary torus, the chosen observation gauge
gives the near-identity continuation, its layer data, the axial
equations, and criticality. -/
theorem critical_regular_observation_field_on (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cOld cData cField : ℝ, 0 < cOld ∧ 0 < cData ∧ 0 < cField ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT),
    2 * S.L ≤ S.R * S.L ^ S.mM → 2 * T.L ≤ T.R * T.L ^ T.mM →
    (∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j) →
    ∀ (n r : ℕ) (c₀ : CoverSite), n + 1 ≤ T.k →
    ∀ (U : Cfg[S]) (α ε α' : ℝ),
      (∀ c : LBond S, layerData S U c ∈ G.carrier) →
      0 ≤ α → α ≤ cOld → 0 ≤ ε → ε ≤ cData →
      IsGField G U → ∀ (Z : Set Torus[S]), RetainedBaseFieldBounds hG (S.ef ⁻¹' Z) U α →
      RegularDataOn S Z (layerData S U) ε → CriticalField S hG U →
    ∀ (B : CoverGridBox) (width margin : ℕ),
    let P := B.fineSites width margin
    let t := n + 1
    let D : ℝ := (r : ℝ) + 3
    let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
    let Btop := criticalRegularTopBox c₀ (r + 2)
    let δ := 3 * Real.sqrt N * (2 * r + 5) * (2 * (L : ℝ)^2 * ε)
    let β := max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω n \ S.Ω (n + 2) →
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ Z →
    2 * r + 5 < nn (hS T) T.mT T.k t →
    (∀ x ∈ P, ∀ d, |x d - (((T.L : ℤ)^t) • c₀) d| ≤ (r * T.L ^ t : ℕ)) →
    (∀ x ∈ P, reduceCover (SequenceAverages.N0 S) x ∈ S.ef ⁻¹' Z) →
    (∀ l, t < l → T.Ω l = ∅) →
    (∀ x : Fine[T], T.ef x ∈ T.Ω 1 → S.ef (red 0 x) ∈ S.Ω n) →
    (∀ x : Fine[T], T.ef x ∈ T.Ω t → S.ef (red 0 x) ∈ S.Ω t) →
    (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2 →
    Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) →
    (∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 → (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ p ∈ P, reduceCover (SequenceAverages.N0 T) p = y) →
    α ≤ α' → 4 * β ≤ α' → 24 * N * β ≤ α' → (L : ℝ)^2 * α' ≤ cField →
    ∃ w : Fine[T] → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
      (∀ j < t, ∀ y : Level[T, j + 1],
        levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) p = 1) ∧
      (∀ i c, c ∈ Btop.fineSites 1 0 → c + coverUnit i ∈ Btop.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) ∧
      RegularField T hG W α' ∧ CriticalField T hG W ∧ InAxialGauge T .mean oneC W ∧
      (∀ c, layerData T W c ∈ G.carrier ∧ ‖(layerData T W c : Mat) - 1‖ ≤ β) ∧
      (∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c) ∧
      (∀ c : LBond T, SFCov.QGood1 (hS T) T.mT T.k W c.scale c.val.2.2
        (crd T c.scale c.val.2.1)) := by
  obtain ⟨cOld, cData, hOld, hData, hGauge⟩ := critical_regular_choose_observation_gauge_on G hGc hG L hL₀
  obtain ⟨cCrit, hcCrit, hCrit⟩ := critical_regular_continued_cube_critical G hGc hG hconn L hL₀
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  obtain ⟨cRows, hcRows, hRow⟩ := variationalRowCharts_of_plaquettes G hGc h hh
  refine ⟨cOld, cData, min cCrit cRows, hOld, hData, lt_min hcCrit hcRows, ?_⟩
  intro S T hSL hL hk hm hRMS hRMT hDim n r c₀ ht U α ε α' hVg hα hαCut hε hεCut hU Z hReg hData hUcrit
    B width margin P t D z Btop δ β red V hBall hBallZ hPeriod hCoords hCoverZ hEmpty hFirst hTerminal hClear hInj hRoom
    hReg' hPlaqBudget hCurrentBudget hCut
  have hTL : T.L = L := hL.symm.trans hSL
  have hwidth : hS T = h := by rw [hS, hTL]
  have hLT : Lz (hS T) = (T.L : ℤ) := by rw [Lz_nat, ← L_eq T]
  have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hα' : 0 ≤ α' := hα.trans hReg'
  obtain ⟨w, hw, hAx, hTop, hValues, hLower⟩ := hGauge S T hSL hL hk hm hRMS n r c₀ ht U
    (layerData S U) α ε hVg rfl hα hαCut hε hεCut hU Z hReg hData hBall hBallZ hPeriod
  have hLinks (j : ℕ) (hj : j ≤ t) (u : CoverSite) (i : Fin 4)
      (hu : ∀ d, |(((T.L : ℤ)^j) • u) d - (((T.L : ℤ)^t) • c₀) d| ≤ (r * T.L ^ t : ℕ)) :
      ‖(averaged T (V.gauge w) j i (reduceCover (nn (hS T) T.mT T.k j) u) : Mat) - 1‖ ≤ β := by
    by_cases hj' : j < t
    · apply hLower j hj' u i
      intro d
      rw [hLT]
      exact_mod_cast hu d
    have hj'' : j = t := by omega
    subst j
    have hPos : 0 < ((T.L : ℤ)^t) := pow_pos (by exact_mod_cast T.Lpos) _
    have hDist (d : Fin 4) : |u d - c₀ d| ≤ (r : ℤ) := by
      have h := hu d
      change |(T.L : ℤ)^t * u d - (T.L : ℤ)^t * c₀ d| ≤ (r * T.L ^ t : ℕ) at h
      rw [← mul_sub, abs_mul, abs_of_pos hPos] at h
      apply le_of_mul_le_mul_left _ hPos
      have hh : (T.L : ℤ)^t * |u d - c₀ d| ≤ (r : ℤ) * (T.L : ℤ)^t := by exact_mod_cast h
      exact hh.trans_eq (mul_comm _ _)
    obtain ⟨hu₀, hu₁⟩ := critical_regular_top_link_in_box c₀ u i r hDist
    exact (hTop i u hu₀ hu₁).trans (le_add_of_nonneg_left (by positivity))
  have hDist (y : Torus[S]) (hy : dist y z ≤ (r : ℝ) * sp S.L S.k t) :
      y ∈ closedBall z (D * sp S.L S.k t) :=
    Metric.mem_closedBall.mpr (hy.trans (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith)
      (Lattices.sp_pos S.Lpos _).le))
  obtain ⟨hFine, hAxW, hLayer, hEq⟩ :=
    critical_regular_continued_observation_data S T hL hk hm U hU t r ht c₀ β hβ
      hEmpty hDim B width margin hClear hInj hRoom w hw hCoords
      (fun j hj y hy => hAx j hj y (hDist _ hy))
      (fun j hj i y hy => hValues j hj i y (hDist _ hy)) hLinks
  have hRegW := critical_regular_continued_field_regular_on hG
    (AverageHolo.carrier_le_complexified G hGc hconn) S T hL hk hm t ht hEmpty
    hFirst hTerminal U (S.ef ⁻¹' Z) hU hReg hReg' hβ hPlaqBudget hCurrentBudget
    B width margin hClear hInj hRoom hCoverZ w hw hFine
  have hCritW := hCrit S T hTL hL hk hm U hUcrit hRMT t (by omega) ht hEmpty hFirst hTerminal
    B width margin hClear hInj hRoom w hw α' hα'
    (by rw [hTL]; exact hCut.trans (min_le_left _ _)) hRegW
  have hRows := hRow T hwidth hRMT _ α' hα'
    (by rw [hTL]; exact hCut.trans (min_le_right _ _)) hRegW.1 (fun j hj => (hRegW.2 j hj).1)
  exact ⟨w, hw, hAx, hTop, hRegW, hCritW, hAxW, hLayer, hEq, hRows⟩

theorem critical_regular_observation_field (G : GaugeGroup N) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ cOld cData cField : ℝ, 0 < cOld ∧ 0 < cData ∧ 0 < cField ∧
    ∀ (S T : SeqDom), S.L = L → ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT),
    2 * S.L ≤ S.R * S.L ^ S.mM → 2 * T.L ≤ T.R * T.L ^ T.mM →
    (∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j) →
    ∀ (n r : ℕ) (c₀ : CoverSite), n + 1 ≤ T.k →
    ∀ (U : Cfg[S]) (α ε α' : ℝ),
      (∀ c : LBond S, layerData S U c ∈ G.carrier) →
      0 ≤ α → α ≤ cOld → 0 ≤ ε → ε ≤ cData →
      RegularField S hG U α → RegularData S (layerData S U) ε → CriticalField S hG U →
    ∀ (B : CoverGridBox) (width margin : ℕ),
    let P := B.fineSites width margin
    let t := n + 1
    let D : ℝ := (r : ℝ) + 3
    let z := S.ef (reduceCover (SequenceAverages.N0 S) ((S.L : ℤ)^t • c₀))
    let Btop := criticalRegularTopBox c₀ (r + 2)
    let δ := 3 * Real.sqrt N * (2 * r + 5) * (2 * (L : ℝ)^2 * ε)
    let β := max 1 (4 * (59 * Real.sqrt N)) * ((L : ℝ)^2 * α) + δ
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω n \ S.Ω (n + 2) →
    2 * r + 5 < nn (hS T) T.mT T.k t →
    (∀ x ∈ P, ∀ d, |x d - (((T.L : ℤ)^t) • c₀) d| ≤ (r * T.L ^ t : ℕ)) →
    (∀ l, t < l → T.Ω l = ∅) →
    (∀ x : Fine[T], T.ef x ∈ T.Ω 1 → S.ef (red 0 x) ∈ S.Ω n) →
    (∀ x : Fine[T], T.ef x ∈ T.Ω t → S.ef (red 0 x) ∈ S.Ω t) →
    (2 * (T.L : ℝ)^t + 2) ≤ (margin : ℝ) / 2 →
    Set.InjOn (reduceCover (SequenceAverages.N0 T)) (B.fineSites width (margin + 1)) →
    (∀ (x y : Fine[T]), T.ef x ∈ T.Ω 1 → (Blocks.dinf y x : ℝ) ≤ (margin : ℝ) / 2 →
      ∃ p ∈ P, reduceCover (SequenceAverages.N0 T) p = y) →
    α ≤ α' → 4 * β ≤ α' → 24 * N * β ≤ α' → (L : ℝ)^2 * α' ≤ cField →
    ∃ w : Fine[T] → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
      (∀ j < t, ∀ y : Level[T, j + 1],
        levelPoint S (j + 1) (red (j + 1) y) ∈ closedBall z (D * sp S.L S.k t) →
        ∀ p : Pts (hS T), trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) p = 1) ∧
      (∀ i c, c ∈ Btop.fineSites 1 0 → c + coverUnit i ∈ Btop.fineSites 1 0 →
        ‖(averaged T (V.gauge w) t i (reduceCover (nn (hS T) T.mT T.k t) c) : Mat) - 1‖ ≤ δ) ∧
      RegularField T hG W α' ∧ CriticalField T hG W ∧ InAxialGauge T .mean oneC W ∧
      (∀ c, layerData T W c ∈ G.carrier ∧ ‖(layerData T W c : Mat) - 1‖ ≤ β) ∧
      (∀ c : LBond T, 1 ≤ c.scale → layerData T W c = layerData T (V.gauge w) c) ∧
      (∀ c : LBond T, SFCov.QGood1 (hS T) T.mT T.k W c.scale c.val.2.2
        (crd T c.scale c.val.2.1)) := by
  obtain ⟨cOld, cData, cField, hOld, hData, hField, h⟩ :=
    critical_regular_observation_field_on G hG hGc hconn L hL₀
  refine ⟨cOld, cData, cField, hOld, hData, hField, ?_⟩
  intro S T hSL hL hk hm hRMS hRMT hDim n r c₀ ht U α ε α' hVg hα hαCut hε hεCut hReg hDataReg hUcrit
    B width margin P t D z Btop δ β red V hBall hPeriod hCoords
  have hReg' := retained_base_bounds_of_regular hG S U hα hReg
  exact h S T hSL hL hk hm hRMS hRMT hDim n r c₀ ht U α ε α' hVg hα hαCut hε hεCut hReg.1 Set.univ
    (by simpa only [Set.preimage_univ] using hReg') ((regularDataOn_univ_iff S _ ε).2 hDataReg) hUcrit
    B width margin hBall (Set.subset_univ _) hPeriod hCoords (fun _ _ => Set.mem_univ _)

end

end CoreLean.RetainedVariational
