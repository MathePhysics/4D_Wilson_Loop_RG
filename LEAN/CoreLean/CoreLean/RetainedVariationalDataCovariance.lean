module

public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedLandauConstraintIdentity
public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.RetainedAdmissibleTransformation

@[expose] public section

/-! Covariance of the exterior averages that enter regularity of the data. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

private theorem levelPoint_dataCorner (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    (μ ν : Fin 4) (x : Level[S,j]) (a b : Bool) :
    levelPoint S j (dataCorner S j μ ν x a b) =
      levelPoint S j x + (if a then SequenceIndex.step S j μ else 0) +
        (if b then SequenceIndex.step S j ν else 0) := by
  cases a <;> cases b <;> simp [dataCorner, levelPoint_step S hj]

/-- All corners of a retained plaquette are within one level spacing. -/
theorem dist_dataCorners_le (S : SeqDom) {j : ℕ} (hj : j ≤ S.k)
    {μ ν : Fin 4} (hμν : μ ≠ ν) (x : Level[S,j]) (a b a' b' : Bool) :
    dist (levelPoint S j (dataCorner S j μ ν x a b))
      (levelPoint S j (dataCorner S j μ ν x a' b')) ≤ sp S.L S.k j := by
  let v : Fin 4 → AddCircle (ellT S.L S.mT) := SequenceIndex.step S j μ
  let w : Fin 4 → AddCircle (ellT S.L S.mT) := SequenceIndex.step S j ν
  let s := sp S.L S.k j
  have hs : 0 ≤ s := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hD (p q : Bool) (Y : AddCircle (ellT S.L S.mT)) (hY : ‖Y‖ ≤ s) :
      ‖(if p then Y else 0) - (if q then Y else 0)‖ ≤ s := by
    cases p <;> cases q <;> simp [norm_neg, hY, hs]
  have hStep (d i : Fin 4) : ‖SequenceIndex.step S j d i‖ ≤ s := by
    by_cases hi : i = d
    · simpa only [SequenceIndex.step, hi, ite_true] using
        (Lattices.norm_coe_le (p := ellT S.L S.mT) s).trans_eq (abs_of_nonneg hs)
    · simp [SequenceIndex.step, hi, hs]
  rw [levelPoint_dataCorner S hj μ ν x a b, levelPoint_dataCorner S hj μ ν x a' b',
    dist_eq_norm]
  change ‖(levelPoint S j x + (if a then v else 0) + (if b then w else 0)) -
    (levelPoint S j x + (if a' then v else 0) + (if b' then w else 0))‖ ≤ s
  rw [show (levelPoint S j x + (if a then v else 0) + (if b then w else 0)) -
    (levelPoint S j x + (if a' then v else 0) + (if b' then w else 0)) =
      ((if a then v else 0) - (if a' then v else 0)) +
        ((if b then w else 0) - (if b' then w else 0)) by abel]
  apply (pi_norm_le_iff_of_nonneg hs).2
  intro i
  have hApply (v' : Fin 4 → AddCircle (ellT S.L S.mT)) (p : Bool) :
      (if p then v' else 0) i = (if p then v' i else 0) := by cases p <;> rfl
  simp only [Pi.add_apply, Pi.sub_apply, hApply]
  by_cases hi : i = μ
  · have hw : w i = 0 := by simp [w, SequenceIndex.step, hi, hμν]
    rw [hw]
    simpa using hD a a' (v i) (hStep μ i)
  · have hv : v i = 0 := by simp [v, SequenceIndex.step, hi]
    rw [hv]
    simpa using hD b b' (w i) (hStep ν i)

/-- Lifting a level site to the fine lattice preserves its physical coordinates. -/
theorem fineAtLevel (S : SeqDom) {j : ℕ} (hj : j ≤ S.k) (x : Level[S,j]) :
    SFCov.ups (hS S) S.mT S.k j x = crd S 0 (levelPoint S j x) := by
  have H := ups_crd S hj (levelPoint_mem_lattice S hj x)
  rwa [levelCoordinates S hj] at H

/-- The layer configuration transforms by the lifted endpoint gauges on its actual data bonds. -/
theorem layerConfig_gauge_at_bond (S : SeqDom) (V : LBond S → GLN)
    (u : Fine[S] → GLN) {j : ℕ} (μ : Fin 4) (x : Level[S,j])
    (hc : IsLayerBond S (j, levelPoint S j x, μ)) :
    layerConfig S (gaugeLayerData S V u) j μ x =
      ((layerConfig S V j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j)) μ x := by
  have hj := hc.1
  have he : S.bend j (levelPoint S j x) μ = levelPoint S j (x + unit _ μ) := by
    rw [levelPoint_step S hj, SFBounds.bend_eq_step]
  simp only [layerConfig, hc, dite_true, gaugeLayerData, Config.gauge, Function.comp_apply,
    fineAtLevel S hj, LBond.scale, he]

private theorem dataAtLevel_gauge_edge (S : SeqDom) (V : LBond S → GLN)
    (u : Fine[S] → GLN) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) (μ : Fin 4) (x : Level[S,j])
    (hOut : levelPoint S j x ∉ S.Ω (j + 1))
    (hOut' : levelPoint S j (x + unit _ μ) ∉ S.Ω (j + 1))
    {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.Ω j)
    (hNear : dist (levelPoint S j x) y ≤ sp S.L S.k j)
    (hNear' : dist (levelPoint S j (x + unit _ μ)) y ≤ sp S.L S.k j) :
    dataAtLevel S (gaugeLayerData S V u) j μ x =
      ((dataAtLevel S V j).gauge (u ∘ SFCov.ups (hS S) S.mT S.k j)) μ x := by
  classical
  have hc (hIn : levelPoint S j x ∈ S.Ω j ∨ levelPoint S j (x + unit _ μ) ∈ S.Ω j) :
      SequenceIndex.IsLayerBond S (j, levelPoint S j x, μ) := by
    unfold SequenceIndex.IsLayerBond
    rw [← levelPoint_step S hj]
    exact ⟨hj, levelPoint_mem_lattice S hj x, hIn, hOut, hOut'⟩
  cases j with
  | zero =>
    have hIn : levelPoint S 0 x ∈ S.Ω 0 := by rw [S.Ω_zero]; exact Set.mem_univ _
    exact layerConfig_gauge_at_bond S V u μ x (hc (Or.inl hIn))
  | succ n =>
    by_cases hIn : levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨
        levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1)
    · have hb := hc hIn
      simpa only [dataAtLevel, layerConfig, hb, dite_true, Config.gauge] using
        layerConfig_gauge_at_bond S V u μ x hb
    · have hj' : n < S.k := hj
      have hNo : ¬ SequenceIndex.IsLayerBond S (n + 1, levelPoint S (n + 1) x, μ) := by
        intro h
        apply hIn
        rw [levelPoint_step S hj]
        exact h.2.2.1
      let z := up (hS S) S.mT S.k n x
      let g := u ∘ SFCov.ups (hS S) S.mT S.k n
      have hSize := RetainedInteriorAveragesStep.level_size S hj'
      have hn₂ : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by omega
      have hChild (x' : Level[S,n + 1])
          (hExt : levelPoint S (n + 1) x' ∉ S.Ω (n + 1))
          (hDist : dist (levelPoint S (n + 1) x') y ≤ sp S.L S.k (n + 1))
          (t : Level[S,n]) (ht : Bm (up (hS S) S.mT S.k n x') (hS S) t) :
          levelPoint S n t ∈ S.Γ n := by
        have H := constraintExterior_child_layer S hRM hj'
          (levelPoint_mem_lattice S hj x') hExt hy hDist
        have hEq := H t
        rw [levelCoordinates S hj] at hEq
        exact hEq ht
      have hBoth (t : Level[S,n]) (ht : Bm z (hS S) t ∨ Bp z (hS S) μ t) :
          levelPoint S n t ∈ S.Γ n := by
        rcases ht with hLeft | hRight
        · exact hChild x (not_or.mp hIn).1 hNear t hLeft
        · exact hChild (x + unit _ μ) (not_or.mp hIn).2 hNear' t
            (bp_is_next_bm S hj' hn₂ x μ t hRight)
      have hLocal (ν : Fin 4) (t : Level[S,n])
          (ht : Bm z (hS S) t ∨ Bp z (hS S) μ t)
          (ht' : Bm z (hS S) (t + unit _ ν) ∨ Bp z (hS S) μ (t + unit _ ν)) :
          layerConfig S (gaugeLayerData S V u) n ν t =
            ((layerConfig S V n).gauge g) ν t := by
        have ha := hBoth t ht
        have hb := hBoth _ ht'
        have hc' : SequenceIndex.IsLayerBond S (n, levelPoint S n t, ν) := by
          unfold SequenceIndex.IsLayerBond
          rw [← levelPoint_step S hj'.le]
          exact ⟨hj'.le, ha.1.2, Or.inl ha.1.1, ha.2, hb.2⟩
        exact layerConfig_gauge_at_bond S V u ν t hc'
      have hAvg : Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n
          (layerConfig S (gaugeLayerData S V u) n) μ x =
            Mcfg (hS S) S.mT S.k (fun _ => True) logUnit n
              ((layerConfig S V n).gauge g) μ x := by
        rw [Mcfg_LogM, Mcfg_LogM]
        exact avgM_local hn₂ hLocal
      rw [SFCov.Mcfg_gauge _ _ _ _ hj'] at hAvg
      simpa only [dataAtLevel, hNo, dite_false, Config.gauge, Function.comp_apply, g,
        SFCov.ups] using hAvg

/-- Every plaquette of the prescribed data is conjugated by the
gauge at its initial site, including when an edge is an exterior average. -/
theorem dataPlaquette_gauge (S : SeqDom) (V : LBond S → GLN) (u : Fine[S] → GLN)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (j : ℕ) (μ ν : Fin 4) (x : Level[S,j])
    (hp : IsDataPlaquette S j μ ν x) :
    plaq (dataAtLevel S (gaugeLayerData S V u) j) μ ν x =
      u (crd S 0 (levelPoint S j x)) * plaq (dataAtLevel S V j) μ ν x *
        (u (crd S 0 (levelPoint S j x)))⁻¹ := by
  obtain ⟨hj, hμν, ⟨a, b, hIn⟩, hOut⟩ := hp
  let y := levelPoint S j (dataCorner S j μ ν x a b)
  have hNear a' b' : dist (levelPoint S j (dataCorner S j μ ν x a' b')) y ≤ sp S.L S.k j :=
    dist_dataCorners_le S hj hμν x a' b' a b
  let g := u ∘ SFCov.ups (hS S) S.mT S.k j
  have h1 := dataAtLevel_gauge_edge S V u hRM hj μ x
    (by simpa [dataCorner] using hOut false false) (by simpa [dataCorner] using hOut true false)
    hIn (by simpa [dataCorner, y] using hNear false false)
    (by simpa [dataCorner, y] using hNear true false)
  have h2 := dataAtLevel_gauge_edge S V u hRM hj ν (x + unit _ μ)
    (by simpa [dataCorner] using hOut true false) (by simpa [dataCorner] using hOut true true)
    hIn (by simpa [dataCorner, y] using hNear true false)
    (by simpa [dataCorner, y] using hNear true true)
  have h3 := dataAtLevel_gauge_edge S V u hRM hj μ (x + unit _ ν)
    (by simpa [dataCorner] using hOut false true)
    (by simpa [dataCorner, add_right_comm] using hOut true true)
    hIn (by simpa [dataCorner, y] using hNear false true)
    (by simpa [dataCorner, y, add_right_comm] using hNear true true)
  have h4 := dataAtLevel_gauge_edge S V u hRM hj ν x
    (by simpa [dataCorner] using hOut false false) (by simpa [dataCorner] using hOut false true)
    hIn (by simpa [dataCorner, y] using hNear false false)
    (by simpa [dataCorner, y] using hNear false true)
  have hP : plaq (dataAtLevel S (gaugeLayerData S V u) j) μ ν x =
      plaq ((dataAtLevel S V j).gauge g) μ ν x := by
    rw [plaq_eq, plaq_eq, h1, h2, h3, h4]
  rw [hP, plaq_gauge]
  simp only [g, Function.comp_apply, fineAtLevel S hj]

/-- Regularity of the data survives a unitary gauge transformation,
including the plaquettes with exterior edges read at the lower scale. -/
theorem RegularData.gauge {S : SeqDom} {G : GaugeGroup N} {V : LBond S → GLN} {ε : ℝ}
    (hV : RegularData S V ε) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (u : Fine[S] → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    RegularData S (gaugeLayerData S V u) ε := by
  intro j μ ν x hp
  rw [dataPlaquette_gauge S V u hRM j μ ν x hp]
  change hs (Ad (u (crd S 0 (levelPoint S j x))) (plaq (dataAtLevel S V j) μ ν x : Mat) - 1) ≤ ε
  rw [Ad_sub_one, GaugeGroup.hs_Ad (hu _)]
  exact hV j μ ν x hp

end

end CoreLean.RetainedVariational
