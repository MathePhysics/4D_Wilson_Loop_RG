module

public import CoreLean.RetainedCriticalRegularSolution
public import CoreLean.RetainedCriticalRegularStencil

@[expose] public section

/-! The weighted estimate on the physical observation data. -/

namespace CoreLean.RetainedVariational

open Lattices LatticePaths SeqDom SequenceAverages SequenceIndex RetainedGauge RelativeAverage
  WalkLocal PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump SFCov SmallFieldBlocks Filter Topology
  MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))

/-- The smaller bound on the inner data and the common bound on all
rows suffice for the improvement at the original plaquette. -/
theorem critical_regular_observation_estimate (G : GaugeGroup N)
    (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cRep : ℝ, 0 < cRep ∧
    ∀ (S T : SeqDom), hS T = h → T.L = S.L → T.k = S.k →
    (∀ j, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k j) → 2 * T.L ≤ T.R * T.L ^ T.mM →
    ∀ (U : Cfg[S]) (P : Set CoverSite) (w : Fine[T] → Matˣ),
      (∀ x, w x ∈ G.carrier) → Set.InjOn (reduceCover (SequenceAverages.N0 T)) P →
    ∀ (a₄ B_H C₆ a₅ B₅ C₅ α' B₂ θb θ : ℝ),
    ∀ (d : RetainedCriticalSolutionData hG (oneC : Cfg[T]) 0 a₄ B_H C₆),
      RetainedCriticalConfigurationsConclusion d a₅ B₅ → RetainedCriticalSolutionEstimates d 0 →
      RetainedPairMinimiserBound Ω[T] (oneC : Cfg[T]) (dirichletH0 hG Ω[T] oneC) θb B_H →
      (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * T.L / d.c₄) = C₅ →
      0 ≤ B_H → 0 ≤ C₆ → 0 ≤ C₅ → 0 ≤ θ → θ ≤ θb / 2 →
    ∀ (z : Fine[T]) (t r : ℕ) (i k : Fin 4) (p : CoverSite), CoverPlaqIn P i k p →
    ∀ (m : ℕ) (Cs Cax K₁ CJ α ε : ℝ),
      1 ≤ Cs → 0 ≤ Cax → 0 ≤ K₁ → 0 ≤ CJ → 0 ≤ α → 0 ≤ ε →
    let L := (T.L : ℝ)
    let K := 480 * L
    let β := Cs * L^2 * α + K₁ * ε
    let κ := (Cax * L^2 + K₁) * ε
    let X := B_H * (K * β)
    let e := Real.exp (-θ * ((r : ℝ) - 2))
    let KH := max 1 (B_H * K / Real.exp (-θ * (12 * L)))
    let B' := 10 * KH * (Cax * L^2 + 2 * K₁) + K₁ + 1
    let εp := max (2 * B' * ε) (α / (2 * (1 + CJ)))
    let W := gaugedCoverExtension P (fun i x => U i (reduceCover (SequenceAverages.N0 S) x)) w
    (∀ j, t < j → T.Ω j = ∅) →
    (∀ c, layerData T W c ∈ G.carrier ∧ ‖(layerData T W c : Mat) - 1‖ ≤ β) →
    (∀ c, dist c.val.2.1 (T.ef z) ≤ (r : ℝ) * sp T.L T.k t →
      ∀ b, criticalRegularConstraintUses T c b → ‖(layerData T W b : Mat) - 1‖ ≤ κ) →
    β ≤ cRep → κ ≤ cRep →
    RetainedLandauGaugeAt T hG Ω[T] oneC W (α' + β) B₂ →
    B₂ * (α' + β) ≤ a₅ → CriticalField T hG W → G.carrier ≤ G.complexified →
    (∀ c : LBond T, QGood1 (hS T) T.mT T.k W c.scale c.val.2.2 (crd T c.scale c.val.2.1)) →
    X ≤ a₄ → C₆ * X ≤ 1 →
    10 * KH * e * Cs * L^2 ≤ 1 / (8 * (1 + CJ)) →
    80 * (1 + CJ) * (C₆ + 4 * C₅) * Cs * L^2 * (B_H * K) * X ≤ 1 → εp ≤ 10 / 512 →
    (∀ x ∈ ({reduceCover (SequenceAverages.N0 T) p, reduceCover (SequenceAverages.N0 T) p + unit _ i,
      reduceCover (SequenceAverages.N0 T) p + unit _ k} : Set (Fine[T])),
      sp S.L S.k m ≤ vectorBlockSpacing T x ∧ T.dF (bc T.toDomSeq x) z ≤ 12 * T.L) →
    hs ((plaq U i k (reduceCover (SequenceAverages.N0 S) p) : Mat) - 1) ≤
      εp * (a0 S / sp S.L S.k m)^2 := by
  obtain ⟨cRep, hcRep, hConstraint⟩ := critical_regular_trivial_constraint_bound G hGc h hh
  refine ⟨cRep, hcRep, ?_⟩
  intro S T hT hL hk hDim hRM U P w hw hInj a₄ B_H C₆ a₅ B₅ C₅ α' B₂ θb θ d hSol hEst hLift hC₅eq
    hB hC₆ hC₅ hθ hθb z t r i k p hp m Cs Cax K₁ CJ α ε hCs hCax hK₁ hCJ hα hε
    L K β κ X e KH B' εp W hEmpty hData hInner hβCut hκCut hLandau hSmall hCrit hComplex hRows
    hXa hXC₆ hr hXc hεp hStencil
  let inside (c : retainedLayerBonds T Ω[T]) := dist c.val.val.2.1 (T.ef z) ≤ (r : ℝ) * sp T.L T.k t
  let b (c : retainedLayerBonds T Ω[T]) := constraintField T .mean (layerData T W) (layerData T oneC) c.val
  have hL₀ : 1 ≤ L := by change (1 : ℝ) ≤ (T.L : ℝ); exact_mod_cast Nat.one_le_of_lt T.Lpos
  have hK : 0 ≤ K := by dsimp [K, L]; positivity
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have hAll (c : retainedLayerBonds T Ω[T]) : c.val.ac * ‖b c‖ ≤ K * β :=
    hConstraint T hT hDim hRM (layerData T W) (fun c => (hData c).1) c.val β hβ hβCut
      (fun c _ => (hData c).2)
  have hNear (c : retainedLayerBonds T Ω[T]) (hc : inside c) : c.val.ac * ‖b c‖ ≤ K * κ :=
    hConstraint T hT hDim hRM (layerData T W) (fun c => (hData c).1) c.val κ hκ hκCut
      (hInner c.val hc)
  have hFar (c : retainedLayerBonds T Ω[T]) (hc : ¬ inside c) :
      (r : ℝ) - 2 ≤ T.dF (layerInitialCenter c.val).val z :=
    (critical_regular_constraint_row_distance T hEmpty z r c.val).1 hc
  let ρ := B_H * (K * max κ (e * β)) / Real.exp (-θ * (12 * L)) + (C₆ + 4 * C₅) * X ^ 2
  have hρ : 10 * ρ ≤ εp := critical_regular_response_coefficient hL₀ hB hK
    (Real.exp_pos _).le hCax hK₁ hCs hα hε hC₆ hC₅ hCJ hr hXc
  have hρCut : ρ ≤ 1 / 512 := by linarith only [hρ.trans hεp]
  have hρEq : (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * T.L / d.c₄) = C₅ := hC₅eq
  have hBound := critical_regular_plaquette_of_observation_solution S T hG hL hk hComplex U P w hw hInj d
    hSol hEst z r θ θb B_H K κ β hθ hθb hB hK hκ hβ hC₆ hLift i k p hp m inside
    hLandau hSmall hCrit hRows hAll hNear hFar hXa hXC₆ (hC₅eq ▸ hC₅)
    (by rw [hρEq]; exact hρCut) hStencil
  rw [hρEq] at hBound
  exact hBound.trans (mul_le_mul_of_nonneg_right hρ (sq_nonneg _))

private theorem observation_small_of_continuous_zero (f : ℝ × ℝ → ℝ)
    (hf : Continuous f) (hf₀ : f (0, 0) = 0) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x in 𝓝 ((0, 0) : ℝ × ℝ), f x ≤ a := by
  have h : ∀ᶠ x in 𝓝 ((0, 0) : ℝ × ℝ), f x < a :=
    hf.continuousAt (x := ((0, 0) : ℝ × ℝ)) (Iio_mem_nhds (show f (0, 0) < a by rwa [hf₀]))
  exact h.mono fun x hx => hx.le

private theorem observation_cutoff_of_eventually (P : ℝ × ℝ → Prop) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (h : ∀ᶠ x in 𝓝 ((0, 0) : ℝ × ℝ), P x) :
    ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ c → 0 ≤ b → b ≤ c → P (a, b) := by
  obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.mp h
  let c := min c₀ (r / 2)
  refine ⟨c, lt_min hc₀ (by positivity), min_le_left _ _, ?_⟩
  intro a b ha hA hb hB
  change (a, b) ∈ {x | P x}
  apply hSub
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb]
  exact (max_le hA hB).trans_lt ((min_le_right c₀ (r / 2)).trans_lt (by linarith only [hr]))

/-- A common positive cutoff satisfies all the smallness hypotheses
of the observation construction. -/
theorem critical_regular_observation_cutoff {L M N B C₆ C₅ B₂ a₄ a₅ c₅ cOld cData cAx cField cRep cb
    Cs Cax K₁ KH CJ : ℝ}
    (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) (hc₅ : 0 < c₅) (hOld : 0 < cOld) (hData : 0 < cData)
    (hAx : 0 < cAx) (hField : 0 < cField) (hRep : 0 < cRep) (hcb : 0 < cb) :
    ∃ c : ℝ, 0 < c ∧ c ≤ cb ∧
    ∀ α ε : ℝ, 0 ≤ α → α ≤ c → 0 ≤ ε → ε ≤ c →
      let δ := K₁ * ε
      let β := Cs * L^2 * α + δ
      let κ := (Cax * L^2 + K₁) * ε
      let α' := α + (4 + 24 * N) * β
      let X := B * (480 * L * β)
      let B' := 10 * KH * (Cax * L^2 + 2 * K₁) + K₁ + 1
      let εp := max (2 * B' * ε) (α / (2 * (1 + CJ)))
      α ≤ cOld ∧ ε ≤ cData ∧ L^2 * ε + δ ≤ cAx ∧ L^2 * α' ≤ cField ∧
      β ≤ cRep ∧ κ ≤ cRep ∧ (M + 1) * α' + β ≤ c₅ ∧ B₂ * (α' + β) ≤ a₅ ∧
      X ≤ a₄ ∧ C₆ * X ≤ 1 ∧
      80 * (1 + CJ) * (C₆ + 4 * C₅) * Cs * L^2 * (B * (480 * L)) * X ≤ 1 ∧ εp ≤ 10 / 512 := by
  let δ (x : ℝ × ℝ) := K₁ * x.2
  let β (x : ℝ × ℝ) := Cs * L^2 * x.1 + δ x
  let κ (x : ℝ × ℝ) := (Cax * L^2 + K₁) * x.2
  let α' (x : ℝ × ℝ) := x.1 + (4 + 24 * N) * β x
  let X (x : ℝ × ℝ) := B * (480 * L * β x)
  let B' := 10 * KH * (Cax * L^2 + 2 * K₁) + K₁ + 1
  let εp (x : ℝ × ℝ) := max (2 * B' * x.2) (x.1 / (2 * (1 + CJ)))
  have hβ : Continuous β := by dsimp [β, δ]; fun_prop
  have hα' : Continuous α' := by dsimp only [α']; fun_prop
  have hX : Continuous X := by dsimp only [X]; fun_prop
  have hβ₀ : β (0, 0) = 0 := by simp [β, δ]
  have hα₀ : α' (0, 0) = 0 := by simp [α', hβ₀]
  have hX₀ : X (0, 0) = 0 := by simp [X, hβ₀]
  let Ready (x : ℝ × ℝ) :=
    x.1 ≤ cOld ∧ x.2 ≤ cData ∧ L^2 * x.2 + δ x ≤ cAx ∧ L^2 * α' x ≤ cField ∧
      β x ≤ cRep ∧ κ x ≤ cRep ∧ (M + 1) * α' x + β x ≤ c₅ ∧ B₂ * (α' x + β x) ≤ a₅ ∧
      X x ≤ a₄ ∧ C₆ * X x ≤ 1 ∧
      80 * (1 + CJ) * (C₆ + 4 * C₅) * Cs * L^2 * (B * (480 * L)) * X x ≤ 1 ∧ εp x ≤ 10 / 512
  refine observation_cutoff_of_eventually Ready hcb ?_
  have hNear : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℝ), Ready p := by
    filter_upwards [
      observation_small_of_continuous_zero Prod.fst continuous_fst rfl hOld,
      observation_small_of_continuous_zero Prod.snd continuous_snd rfl hData,
      observation_small_of_continuous_zero (fun x => L^2 * x.2 + δ x)
        (by dsimp only [δ]; fun_prop) (by simp [δ]) hAx,
      observation_small_of_continuous_zero (fun x => L^2 * α' x) (by fun_prop) (by simp [hα₀]) hField,
      observation_small_of_continuous_zero β hβ hβ₀ hRep,
      observation_small_of_continuous_zero κ (by dsimp only [κ]; fun_prop) (by simp [κ]) hRep,
      observation_small_of_continuous_zero (fun x => (M + 1) * α' x + β x) (by fun_prop)
        (by simp [hα₀, hβ₀]) hc₅,
      observation_small_of_continuous_zero (fun x => B₂ * (α' x + β x)) (by fun_prop)
        (by simp [hα₀, hβ₀]) ha₅,
      observation_small_of_continuous_zero X hX hX₀ ha₄,
      observation_small_of_continuous_zero (fun x => C₆ * X x) (by fun_prop) (by simp [hX₀])
        (by norm_num : (0 : ℝ) < 1),
      observation_small_of_continuous_zero
        (fun x => 80 * (1 + CJ) * (C₆ + 4 * C₅) * Cs * L^2 * (B * (480 * L)) * X x)
        (by fun_prop) (by simp [hX₀]) (by norm_num : (0 : ℝ) < 1),
      observation_small_of_continuous_zero εp (by dsimp only [εp]; fun_prop) (by simp [εp])
        (by norm_num : (0 : ℝ) < 10 / 512)] with p h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂⟩
  exact hNear

end

end CoreLean.RetainedVariational
