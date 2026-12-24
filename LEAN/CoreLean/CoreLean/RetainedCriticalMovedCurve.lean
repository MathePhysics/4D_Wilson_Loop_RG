module

public import CoreLean.RetainedCriticalNearbyChart

@[expose] public section

/-! Stationarity and local minimality at the small physical move and
its admissible representative. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet BlockHolonomies Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

theorem retained_critical_moved_curve (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (A : Forms[S]) (α ρ : ℝ), 0 ≤ α → 0 ≤ ρ → RegularField S hG U α →
      (∀ i x, A i x ∈ G.lie) → landauFieldNorm U (fun _ => 1) A ≤ ρ →
      Real.sqrt N * α ≤ 1 / 512 → ρ ≤ 1 / 512 →
      (S.L : ℝ)^2 * (α + 10 * ρ) ≤ c →
    ∀ u : Fine[S] → Matˣ, (∀ x, u x ∈ G.carrier) →
      let W := AverageHolo.moveC U (aC S • A)
      let V := W.gauge u
      (CriticalField S hG W → StationaryInDataFibre S G V) ∧
      (IsLocalMinOn (fun W' : Cfg[S] => (action W').re) (DataFibre S G (layerData S V)) V →
        CriticalField S hG W) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨c₁, hc₁, hStat⟩ := retained_critical_torus_iff_stationary hG hGc hconn L hL
  obtain ⟨c₂, hc₂, hDerivative⟩ := retained_fibre_curve_action_derivative hG hGc hconn h hh
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro S hSL hRM U A α ρ hα hρ hReg hA hSize hαs hρs hSmall u hu W V
  let β := α + 10 * ρ
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hβc₁ : β ≤ c₁ :=
    (le_mul_of_one_le_left hβ (one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt S.Lpos))).trans
      (hSmall.trans (min_le_left _ _))
  have hβc₂ : (S.L : ℝ)^2 * β ≤ c₂ := hSmall.trans (min_le_right _ _)
  have hW : LatticeKappa.IsGField G W := fun i x =>
    G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA i x) (a0 S))) (hReg.1 i x)
  have hV : LatticeKappa.IsGField G V := fun i x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hW i x)) (G.carrier.inv_mem (hu _))
  have hWP := nearbyCritical_moved_plaquettes hG S U A hα hReg hρ hSize hαs hρs
  have hVP (j : ℕ) (hj : j ≤ S.k) : PlaqBoundHS V (S.toDomSeq.Ω j)
      (β * (a0 S / sp S.L S.k j)^2) := by
    intro i k x hx
    change hs ((plaq (W.gauge u) i k x : Mat) - 1) ≤ _
    rw [plaq_gauge]
    change hs (Ad (u x) (plaq W i k x : Mat) - 1) ≤ _
    rw [Ad_sub_one, GaugeGroup.hs_Ad (hu x)]
    exact hWP j hj i k x hx
  have hstat := hStat S hSL hRM W hW β hβ hβc₁ hWP
  refine ⟨fun hC => retained_critical_stationary_gauge W u hu (hstat.mp hC), ?_⟩
  intro hMin
  have hSV := retained_critical_stationary_of_local_minimum V hMin (fun Γ hΓ₀ hΓ hF => by
    obtain ⟨X, _, _, hAct⟩ := hDerivative S hS' hRM₂ V hV β hβ hβc₂ hVP Γ hΓ₀ hΓ hF
    exact ⟨_, hAct⟩)
  have hSW := retained_critical_stationary_gauge V (fun x => (u x)⁻¹)
    (fun x => G.carrier.inv_mem (hu x)) hSV
  rw [show V = W.gauge u by rfl, RelativeAverage.gauge_gauge_inv] at hSW
  exact hstat.mpr hSW

end

end CoreLean.WalkLocal