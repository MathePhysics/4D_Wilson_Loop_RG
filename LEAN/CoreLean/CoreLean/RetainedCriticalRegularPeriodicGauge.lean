module

public import CoreLean.RetainedCriticalRegularLinkBounds
public import CoreLean.RetainedCriticalRegularData

@[expose] public section

/-! The top and axial gauges on the same periodic observation field. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages RetainedGauge RelativeAverage
  MultiscaleAverages RetainedInteriorParentChain BlockPaths AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The tree gauge on the larger torus uses exactly the plaquettes
and group links of the original top-scale data. -/
theorem critical_regular_periodic_top_gauge (G : GaugeGroup N) (S T : SeqDom)
    (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S])
    (t : ℕ) (ht : t ≤ T.k) (B : CoverGridBox) (l : ℕ)
    (hLen : ∀ i, B.fineLengths 1 0 i ≤ l)
    (hPeriod : ∀ i, B.fineLengths 1 0 i < nn (hS T) T.mT T.k t)
    (P : Set (Level[S, t])) (ε : ℝ) (hε : 0 ≤ ε)
    (hGroup : ∀ i y, y ∈ P → averaged S U t i y ∈ G.carrier)
    (hP : BlockHolonomies.PlaqBoundHS (averaged S U t) P ε)
    (hProj : ∀ x ∈ B.fineSites 1 0, reduceCover (nn (hS S) S.mT S.k t) x ∈ P) :
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    ∃ u : Level[T, t] → Matˣ, (∀ x, u x ∈ G.carrier) ∧
      ∀ i x, x ∈ B.fineSites 1 0 → x + coverUnit i ∈ B.fineSites 1 0 →
        ‖((averaged T V t).gauge u i (reduceCover (nn (hS T) T.mT T.k t) x) : Mat) - 1‖ ≤
          3 * Real.sqrt N * l * ε := by
  intro red V
  let n := nn (hS T) T.mT T.k t
  have hData (i : Fin 4) (y : Level[T, t]) :
      averaged T V t i y = averaged S U t i (red t y) :=
    critical_regular_sequence_averages_pullback S T hL hk hm U t ht i y
  have hR (x : CoverSite) : red t (reduceCover n x) = reduceCover (nn (hS S) S.mT S.k t) x :=
    critical_regular_periodReduction_cover (critical_regular_sequence_period_dvd S T hL hk hm t) x
  have hRP (y : Level[T, t]) (hy : y ∈ reduceCover n '' B.fineSites 1 0) : red t y ∈ P := by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hR]
    exact hProj x hx
  refine critical_regular_top_gauge G (averaged T V t) B l hLen hPeriod ε hε ?_ ?_
  · intro i x hx hx'
    rw [hData, hR]
    exact hGroup _ _ (hProj x hx)
  · intro i k y hy
    have hStep (z : Level[T, t]) (ν : Fin 4) : red t (z + unit _ ν) = red t z + unit _ ν :=
      critical_regular_sequence_reduction_unit S T hL hk hm t z ν
    have hPlaq : plaq (averaged T V t) i k y = plaq (averaged S U t) i k (red t y) := by
      rw [plaq_eq, plaq_eq, hData, hData, hData, hData, hStep, hStep]
    rw [hPlaq]
    refine hP i k _ ⟨hRP _ hy.1, ?_, ?_, ?_⟩
    · rw [← hStep]; exact hRP _ hy.2.1
    · rw [← hStep]; exact hRP _ hy.2.2.1
    · rw [← hStep, ← hStep]; exact hRP _ hy.2.2.2

/-- The lower axial gauge is constructed on the periodic observation
field using the actual local mean transports on the original torus. -/
theorem critical_regular_periodic_axial_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S T : SeqDom), hS S = h →
    ∀ (hL : S.L = T.L) (hk : S.k = T.k) (hm : S.mT ≤ T.mT) (U : Cfg[S])
      (t : ℕ) (ht : t ≤ T.k) (v : ∀ j, Level[T, j] → Matˣ),
      (∀ j y, v j y ∈ G.carrier) →
    ∀ (inside : ∀ j, Level[S, j + 1] → Prop) (α : ℝ), 0 ≤ α → α ≤ c →
    (∀ j < t, ∀ y : Level[S, j + 1], inside j y →
      let z := up (hS S) S.mT S.k j y
      (∀ i x, Bm z (hS S) x → Bm z (hS S) (x + unit _ i) → averaged S U j i x ∈ G.carrier) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U j) (BlockHolonomies.RegB z (hS S)) α) →
    let red := criticalRegularSequenceReduction S T hL hk hm
    let V : Cfg[T] := fun i x => U i (red 0 x)
    ∃ w : Site (SequenceAverages.N0 T) → Matˣ, (∀ x, w x ∈ G.carrier) ∧
      averaged T (V.gauge w) t = (averaged T V t).gauge (v t) ∧
      ∀ j < t, ∀ y : Level[T, j + 1], inside j (red (j + 1) y) → ∀ p : Pts (hS T),
        trans (averaged T (V.gauge w) j) (up (hS T) T.mT T.k j y) (hS T) p = 1 := by
  obtain ⟨c, hc, hMean⟩ := critical_regular_local_mean_transports G hGc h
  refine ⟨c, hc, ?_⟩
  intro S T hWidth hL hk hm U t ht v hv inside α hα hSmall hData red V
  have hWidth' : hS T = hS S := by rw [hS, hS, hL]
  subst h
  let On (j : ℕ) (x : Level[T, j]) := inside j (red (j + 1) (parent T j x))
  have hTransport (j : ℕ) (hj : j < t) (y : Level[T, j + 1]) (hy : inside j (red (j + 1) y))
      (p : Pts (hS T)) :
      let z := up (hS T) T.mT T.k j y
      trans (averaged T V j) z (hS T) p ∈ G.carrier ∧
        ∀ i, ‖expsG (averaged T V j) z (hS T) p i‖ ≤ 1 / 512 := by
    intro z
    have hjT := hj.trans_le ht
    have hjS := hjT.trans_eq hk.symm
    let y' := red (j + 1) y
    have hRed : red j z = up (hS S) S.mT S.k j y' :=
      critical_regular_sequence_reduction_up S T hL hk hm j hjT y
    have hAvg : averaged T V j = fun i x => averaged S U j i (red j x) :=
      funext fun i => funext fun x => critical_regular_sequence_averages_pullback S T hL hk hm U j hjT.le i x
    have hLocal := hData j hj y' hy
    have hSize := RetainedInteriorAveragesStep.level_size S hjS
    have hPeriod := critical_regular_sequence_period_dvd S T hL hk hm j
    have hPull (h' : ℕ) (hh : h' = hS S) (p' : Pts h') :
        trans (averaged T V j) z h' p' ∈ G.carrier ∧
          ∀ i, ‖expsG (averaged T V j) z h' p' i‖ ≤ 1 / 512 := by
      subst h'
      rw [hAvg]
      have h := critical_regular_periodic_transports hPeriod (averaged S U j) z (hS S) p'
      dsimp only at h
      have hRed' : criticalRegularPeriodReduction hPeriod z = _ := hRed
      rw [h.1, h.2, hRed']
      exact hMean (by omega : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j) (averaged S U j)
        _ α hα hSmall hLocal.1 hLocal.2 p'
    exact hPull (hS T) hWidth' p
  obtain ⟨w, hw, hTop, hLower⟩ := critical_regular_observation_axial_gauge T V t ht v hv On
    (fun j hj x hx => (hTransport j hj (parent T j x) hx (parentCoordinate T j x)).1)
    (fun j hj y p hx => (hTransport j hj y (by
      change inside j (red (j + 1)
        (parent T j (ofs (up (hS T) T.mT T.k j y) (offP (hS T) p)))) at hx
      rw [parent_of_child T (hj.trans_le ht) y _ (offP_inM _ _)] at hx
      exact hx) p).2)
  refine ⟨w, hw, hTop, fun j hj y hy p => hLower j hj y p ?_⟩
  change inside j (red (j + 1) (parent T j (ofs (up (hS T) T.mT T.k j y) (offP (hS T) p))))
  rwa [parent_of_child T (hj.trans_le ht) y _ (offP_inM _ _)]

end

end CoreLean.RetainedVariational
