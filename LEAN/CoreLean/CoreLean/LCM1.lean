module

public import CoreLean.P3B8

@[expose] public section

/-! # `lem:critical-membership`, LCM1: the data of a field with uniformly small plaquettes are regular with `2α₀`

Proof of `lem:critical-membership`: "On a layer of the order `i ≤ m` of `𝐁_m(Z)` the plaquettes of `U` in the blocks
concerned are at most `α₀(a₀/a_j)² ≤ α₀(a₀/a_i)²`, by the condition (i), so that the plaquettes of the averages `M^i(U)`
are at most `2α₀` by Proposition `prop:regular-averages`(ii)." For a support `W` with the collar, a sequence whose
domains are empty above `j`, and a gauge field whose plaquettes in `W` are at most `α₀(a₀/a_j)²`: a data plaquette of the
layer `J ≥ 1` (so `J ≤ j`) is the plaquette of `M^J(U)` (`data_plaq_eq_averaged`), its region lies in `W` (the
argument of `supported_regular_data_of_plaq`), and the fine plaquettes there are at most
`α₀(a₀/a_j)² ≤ (α₀/L²)(a₀/a_{J-1})²`, so that `averaged_plaq_of_local` with `d = J − 1` gives `2L²(α₀/L²) = 2α₀`; for
`J = 0` the data plaquette is a plaquette of `U`, at most `α₀`.
* `supported_regular_data_of_uniform_plaq`. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)

/-- **The data of a field with uniformly small plaquettes on a support are regular with `2α₀`.** -/
theorem supported_regular_data_of_uniform_plaq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → ∀ (W : Set Fine[T]), SupportCollar T W →
      2 * T.L ≤ T.R * T.L ^ T.mM → ∀ (U : Cfg[T]), LatticeKappa.IsGField G U → ∀ α₀ : ℝ, 0 ≤ α₀ → α₀ ≤ c →
      ∀ j : ℕ, (∀ i, j < i → T.Ω i = ∅) →
      (∀ μ ν x, μ ≠ ν → PlaqIn W μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k j) ^ 2) →
      SupportedRegularData T W (layerData T U) (2 * α₀) := by
  obtain ⟨c, hc, hReg⟩ := retained_regional_plaq_averages G hGc h hh
  refine ⟨c, hc, ?_⟩
  intro T hTh W hW hRM U hU α₀ hα₀ hαc j hΩj hPl J μ ν y hp hw
  have hRegional : RegionalPlaqAveragesAt G (hS T) c := by rw [hTh]; exact hReg
  have hInj : Function.Injective T.ef := fun x y h =>
    (crd_zero_emb T x).symm.trans ((congrArg (crd T 0) h).trans (crd_zero_emb T y))
  have hLpos : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hL2 : (0 : ℝ) < (T.L : ℝ) ^ 2 := by positivity
  have ha0 := a0_pos T
  rw [data_plaq_eq_averaged T U hRM J μ ν y hp]
  obtain ⟨hJ, hμν, ⟨a, b, hIn⟩, -⟩ := hp
  -- the data scales are at most `j`
  have hJj : J ≤ j := by
    by_contra hc'
    have e := hΩj J (by omega)
    rw [e] at hIn
    exact hIn
  have hspj : sp T.L T.k J ≤ sp T.L T.k j := by
    unfold sp; gcongr
    · exact_mod_cast T.Lpos
  rcases Nat.eq_zero_or_pos J with rfl | hJpos
  · change hs ((plaq U μ ν y : Mat) - 1) ≤ _
    have hcorner (a b : Bool) : dataCorner T 0 μ ν y a b ∈ W := by
      obtain ⟨w, hwW, he⟩ := hw a b
      have hw' : w = dataCorner T 0 μ ν y a b := hInj he
      exact hw' ▸ hwW
    have hPI : PlaqIn W μ ν y := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dataCorner] using hcorner false false
      · simpa [dataCorner] using hcorner true false
      · simpa [dataCorner] using hcorner false true
      · simpa [dataCorner] using hcorner true true
    have hb := hPl μ ν y hμν hPI
    have hsp0 : a0 T ≤ sp T.L T.k j := by
      have : sp T.L T.k 0 = a0 T := by simp [sp, a0]
      rw [← this]
      unfold sp; gcongr
      · exact_mod_cast T.Lpos
    have hq : (a0 T / sp T.L T.k j) ^ 2 ≤ 1 := by
      have h1 : a0 T / sp T.L T.k j ≤ 1 := (div_le_one (Lattices.sp_pos T.Lpos j)).2 hsp0
      have h0 : 0 ≤ a0 T / sp T.L T.k j := div_nonneg ha0.le (Lattices.sp_pos T.Lpos j).le
      nlinarith
    calc hs ((plaq U μ ν y : Mat) - 1) ≤ α₀ * (a0 T / sp T.L T.k j) ^ 2 := hb
      _ ≤ α₀ * 1 := mul_le_mul_of_nonneg_left hq hα₀
      _ ≤ 2 * α₀ := by linarith
  · obtain ⟨d, rfl⟩ : ∃ d, J = d + 1 := ⟨J - 1, by omega⟩
    have hq : levelPoint T (d + 1) (dataCorner T (d + 1) μ ν y a b) ∈ T.Ω (d + 1) := hIn
    have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by
      simp only [Lattices.sp, pow_succ]; ring
    have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
    have hRMr : 2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
    -- the fine bound at the level `d`
    have hfine : ∀ ν' κ x, ν' ≠ κ → PlaqIn W ν' κ x →
        hs ((plaq U ν' κ x : Mat) - 1) ≤ (α₀ / (T.L : ℝ) ^ 2) * (a0 T / sp T.L T.k d) ^ 2 := by
      intro ν' κ x hne hx
      refine (hPl ν' κ x hne hx).trans ?_
      have e : (α₀ / (T.L : ℝ) ^ 2) * (a0 T / sp T.L T.k d) ^ 2 = α₀ * (a0 T / sp T.L T.k (d + 1)) ^ 2 := by
        rw [hsp]; field_simp
      rw [e]
      apply mul_le_mul_of_nonneg_left _ hα₀
      have h1 : a0 T / sp T.L T.k j ≤ a0 T / sp T.L T.k (d + 1) :=
        div_le_div_of_nonneg_left ha0.le (Lattices.sp_pos T.Lpos _) hspj
      have h0 : 0 ≤ a0 T / sp T.L T.k j := div_nonneg ha0.le (Lattices.sp_pos T.Lpos j).le
      nlinarith
    have hα' : 0 ≤ α₀ / (T.L : ℝ) ^ 2 := by positivity
    have hαc' : (T.L : ℝ) ^ 2 * (α₀ / (T.L : ℝ) ^ 2) ≤ c := by
      rw [mul_div_cancel₀ _ hL2.ne']; exact hαc
    have hres := averaged_plaq_of_local T U hRegional hU hα' hαc' hJ y hμν (d := d) le_rfl W ?_ hfine
    · rw [mul_div_cancel₀ _ hL2.ne'] at hres
      exact hres
    intro x hx
    have hdist := plaq_region_corner_distance T hJ hμν y x hx a b
    set s := img (hS T) (baseOf (hS T) T.mT T.k (fun σ => (y σ).val) (d + 1) 0) 0 x
    have hsΩ : T.ef s ∈ T.Ω d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [T.Ω_zero]; trivial
      · by_contra hns
        have hk : d < T.k := by omega
        have hsep := T.sep d hd hk ⟨_, hns⟩ ⟨_, hq⟩
        have h2 := setDist_le (show T.ef s ∈ (T.Ω d)ᶜ from hns) hq
        have h3 : 3 / 2 * sp T.L T.k (d + 1) < ((T.R * T.L ^ T.mM : ℕ) : ℝ) * sp T.L T.k d := by
          rw [hsp]; nlinarith
        linarith
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · refine hW s _ hq (hdist.trans ?_)
      have := Lattices.sp_pos (k := T.k) T.Lpos 1
      linarith
    · refine hW s (T.ef s) (T.Ω_anti (by omega) hsΩ) ?_
      rw [dist_self]
      exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le

end

end CoreLean.RetainedVariational
