/-
`prop:relative-average`(vi) for real data: the relative average of a gauge field near the flat field, moved by a small
form with values in `𝔤`, has `(1/i) log 𝓜_𝐔(A)(c) ∈ 𝔤` for `A` with values in `𝔤` (`relative_average_lie`, the proof
of `relative_average_lieC` with `psi_mem_lie` and `relLog_mem_lie_UX`).
-/
module

public import CoreLean.RelativeAverageG
public import CoreLean.GroupMeanII

@[expose] public section

open Matrix NormedSpace Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference GroupMean
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

variable {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`prop:relative-average`(vi) for real data, `(1/i) log 𝓜_𝐔(A)(c) ∈ 𝔤`**: for `U` with values in `G`, `A'` and
`A` with values in `𝔤`, `|U(∂p) - id| ≤ α₀ ≤ c`, `‖aA'‖ ≤ α₁ ≤ c` and `‖aA‖_{∞,box} < c`. -/
theorem relative_average_lie (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), IsGField G U → 4 * h + 4 ≤ n → ∀ (y : Site n)
        [DecidablePred (InBoxB y h μ)] (α₀ α₁ : ℝ), 0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : GLN) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, A' ρ z ∈ G.lie) → (∀ ρ z, BoxBond y h μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, B ρ z ∈ G.lie) → ‖restrictF B (InBoxB y h μ)‖ < c →
          relLog (moveC U A') B y μ h ∈ G.lie := by
  have hLI := GaugeGroup.lieInput_of_isClosed hG
  obtain ⟨ci, hci, hpol⟩ := uniform_polydisc (N := N) h μ
  obtain ⟨cL, hcL, hmemL⟩ := relLog_mem_lie_UX (N := N) G hG h μ
  obtain ⟨rl, hrl, -, hlog⟩ := log_mem_lie G hG
  obtain ⟨cp, hcp, hpsi⟩ := psi_mem_lie (N := N) G hG
  set K := redK N h
  have hK4 : 4 ≤ K := four_le_redK N h
  have hKpos : 0 < K := by linarith
  set c := min (min (min (ci / (2 * K)) (cL / (2 * K))) (min (1 / (40 * K)) (rl / K))) (cp / K) with hc_def
  have hc1 : c ≤ ci / (2 * K) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : c ≤ cL / (2 * K) := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : c ≤ 1 / (40 * K) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc4 : c ≤ rl / K := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc5 : c ≤ cp / K := min_le_right _ _
  have hc0 : 0 < c := lt_min (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
    (by positivity)
  refine ⟨c, hc0, ?_⟩
  intro n _ U hU hn y _ α₀ α₁ hα₀ hα₁ hα₀c hα₁c hplq A' hA'l hA' B hBl hB
  have hn2 : 4 * h + 2 ≤ n := by omega
  have hUg := hU.gauge
  have hc8 : c ≤ 1 / (8 * K) := hc3.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  obtain ⟨X, hXc, -, hag, hl, hz⟩ := reduce_box_supp hUg hn y μ hα₀ hα₁ hα₀c hα₁c hc8 hplq A' hA'
  have hKc : ∀ t : ℝ, c ≤ t / (2 * K) → K * c ≤ t / 2 := fun t ht => by
    calc K * c ≤ K * (t / (2 * K)) := mul_le_mul_of_nonneg_left ht hKpos.le
      _ = t / 2 := by field_simp
  set u := uG U y h
  have huG : ∀ z, u z ∈ G.carrier := fun z => hU.hol_mem _
  have hu : ∀ z, ((u z : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ := fun z => hol_unitary' U hUg _
  -- the bound of `U^u` on the box
  set β := Real.sqrt N * α₀ with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hP : PlaqBound U (boxR y (loD h) (hiD h μ μ)) β := fun μ' ν' z _ hz =>
    (opNorm_le_sqrt_mul_hs _).trans (mul_le_mul_of_nonneg_left (hplq μ' ν' z hz) (Real.sqrt_nonneg _))
  have hδ : ((8 * h + 2 : ℕ) : ℝ) * β ≤ K / 2 * c := by
    have e2 : ((8 * h + 2 : ℕ) : ℝ) * β ≤ K / 2 * α₀ := by
      rw [hβ]; simp only [K, redK]
      nlinarith [Real.sqrt_nonneg (N : ℝ), (Nat.cast_nonneg _ : (0 : ℝ) ≤ ((8 * h + 2 : ℕ) : ℝ))]
    exact e2.trans (mul_le_mul_of_nonneg_left hα₀c (by linarith))
  have hGb : ∀ ρ z, BoxBond y h μ ρ z → ‖(((U.gauge u) ρ z : GLN) : Mat) - 1‖ ≤ K / 2 * c := by
    intro ρ z hb
    obtain ⟨hm, hm'⟩ := box_bond hn hb
    have := gauge_bound U hUg hn y μ μ hβ0 hP (rep y h z) ρ hm hm'
    rw [StraightExtension.ofs_rep] at this
    exact this.trans hδ
  have hUgG : ∀ ρ z, (U.gauge u) ρ z ∈ G.carrier := fun ρ z => by
    simp only [Config.gauge]
    exact G.carrier.mul_mem (G.carrier.mul_mem (huG z) (hU ρ z)) (G.carrier.inv_mem (huG _))
  -- `X` has values in `𝔤^c`
  have hXl : ∀ ρ z, X ρ z ∈ G.lie := by
    intro ρ z
    by_cases hb : BoxBond y h μ ρ z
    · rw [hl ρ z hb, gauged_val]
      have hKr : K / 2 * c ≤ rl := by
        have := mul_le_mul_of_nonneg_left hc4 (by linarith : (0 : ℝ) ≤ K / 2)
        have e : K / 2 * (rl / K) = rl / 2 := by field_simp
        linarith
      obtain ⟨hB0, hBn, hBe⟩ := hlog _ (hUgG ρ z) (K / 2 * c) (hGb ρ z hb) hKr
      set B0 := (1 / Complex.I) • LogM ((((U.gauge u) ρ z : GLN) : Mat))
      have hGe : (((U.gauge u) ρ z : GLN) : Mat) = exp (Complex.I • B0) := by
        have hsm : ‖Complex.I • B0‖ < Real.log 2 := by
          rw [CoreLean.norm_I_smul]
          have hpi := Real.pi_lt_d2
          have hl2 := Real.log_two_gt_d9
          have : K / 2 * c ≤ 1 / 80 := by
            have := mul_le_mul_of_nonneg_left hc3 (by linarith : (0 : ℝ) ≤ K / 2)
            have e : K / 2 * (1 / (40 * K)) = 1 / 80 := by field_simp; ring
            linarith
          have h1 : Real.pi / 2 * (K / 2 * c) ≤ Real.pi / 2 * (1 / 80) :=
            mul_le_mul_of_nonneg_left this (by positivity)
          linarith
        have := exp_LogM (W := (((U.gauge u) ρ z : GLN) : Mat)) (by
          have := hGb ρ z hb
          have : K / 2 * c ≤ 1 / 80 := by
            have := mul_le_mul_of_nonneg_left hc3 (by linarith : (0 : ℝ) ≤ K / 2)
            have e : K / 2 * (1 / (40 * K)) = 1 / 80 := by field_simp; ring
            linarith
          linarith)
        rw [← this, hBe]
      rw [hGe, one_div, ← psi_eq_Log]
      have hKc5 : K * c ≤ cp := by
        have := mul_le_mul_of_nonneg_left hc5 hKpos.le
        rwa [show K * (cp / K) = cp by field_simp] at this
      have hn1 : ‖Ad (u z) (A' ρ z)‖ ≤ cp := by
        rw [SupportCont.opNorm_Ad_unitary (hu z)]
        have hA1 := (hA' ρ z hb).trans hα₁c
        nlinarith
      have hn2 : ‖-((1 / Complex.I) • LogM ((((U.gauge u) ρ z : GLN) : Mat)))‖ ≤ cp := by
        rw [norm_neg]
        have hpi := Real.pi_lt_d2
        have h0 : 0 ≤ K / 2 * c := by positivity
        have : Real.pi / 2 * (K / 2 * c) ≤ cp := by nlinarith
        exact hBn.trans this
      have hp := hpsi (Ad (u z) (A' ρ z)) (-((1 / Complex.I) • LogM ((((U.gauge u) ρ z : GLN) : Mat))))
        (G.Ad_mem_lie (huG z) (hA'l ρ z)) (G.neg_mem_lie hB0) hn1 hn2
      rwa [neg_neg] at hp
    · rw [hz ρ z hb]; exact G.zero_mem_lie
  -- the restricted form transported by `u`
  set B' := AdF u (restrictF B (InBoxB y h μ))
  have hB'l : ∀ ρ z, B' ρ z ∈ G.lie := fun ρ z => by
    simp only [B', AdF, restrictF]
    split_ifs
    · exact G.Ad_mem_lie (huG z) (hBl ρ z)
    · simp only [Ad, mul_zero, zero_mul]; exact G.zero_mem_lie
  have hB'n : ‖B'‖ = ‖restrictF B (InBoxB y h μ)‖ := norm_AdF_unitary hu _
  have hXci : ‖X‖ < ci := lt_of_le_of_lt hXc (by have := hKc ci hc1; linarith)
  have hXcL : ‖X‖ < cL := lt_of_le_of_lt hXc (by have := hKc cL hc2; linarith)
  have hBci : ‖B'‖ < ci := by
    rw [hB'n]; exact lt_of_lt_of_le hB (hc1.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith))
  have hBcL : ‖B'‖ < cL := by
    rw [hB'n]; exact lt_of_lt_of_le hB (hc2.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith))
  rw [relLog_box hn2 (moveC U A') y μ B, relLog_reduce hUg hn hag _ (hpol y X B' hXci hBci)]
  exact hmemL y X B' hXl hB'l hXcL hBcL

end RelativeAverage
end CoreLean

end
