module

public import CoreLean.RetainedBackgroundConstraintTransport
public import CoreLean.RetainedAdmissiblePairChartBounds
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! Uniform one-step estimates for the real moved layer data. -/
namespace CoreLean.RetainedVariational

open Lattices LatticeKappa RelativeAverage AverageHolo BlockPaths RegularAverages
  Filter Topology Metric RetainedGauge WalkLocal RetainedAdmissiblePair AxialReference
  StraightExtension BoxGeometry LatticePaths
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" n "]" => Config N n
local notation "Forms[" n "]" => Form1 N n

/-- A local derivative bound on the finite reference torus gives a
uniform linear bound for a one-step average near the trivial field. -/
private theorem background_average_near_one (h : ℕ) (μ : Fin 4) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], ∀ (y : Site n) (A : Forms[n]),
      ‖A‖ < r → ‖(avgM (UX A) y μ h : Mat) - 1‖ ≤ C * ‖A‖ := by
  let n := 4 * h + 2
  let _ : NeZero n := ⟨by unfold n; omega⟩
  let F (A : Forms[n]) := (avgM (UX A) (0 : Site n) μ h : Mat)
  obtain ⟨δ, hδ, hCond⟩ := uniform_condG (N := N) (show (0 : ℝ) < 1 / 4 by norm_num) h μ
  have hA : AnalyticAt ℂ F 0 :=
    avgM_analyticAt (fun A => UX A) (fun i x => moveC_analyticAt (oneC (N := N)) 0 i x)
      0 μ h (fun x Γ Γ' => ((hCond (0 : Site n) (0 : Forms[n]) 0 (by simpa using hδ)
        (by simpa using hδ)).l0 x Γ Γ').trans_lt (by norm_num))
  have hF0 : F 0 = 1 := by simp only [F, UX, moveC_zero, avgM_oneC, Units.val_one]
  obtain ⟨C, E, hE, hLip⟩ := hA.contDiffAt (n := 1) |>.exists_lipschitzOnWith
  obtain ⟨r, hr, hrE⟩ := Metric.mem_nhds_iff.1 hE
  refine ⟨r, C, hr, NNReal.zero_le_coe, ?_⟩
  intro m _ y A hA'
  let Y := refForm h A y
  have hY : ‖Y‖ ≤ ‖A‖ := norm_refForm_le h y A
  have hMem : Y ∈ E := hrE (mem_ball_zero_iff.2 (hY.trans_lt hA'))
  have h0 : (0 : Forms[n]) ∈ E := hrE (mem_ball_self hr)
  have hClose := hLip.dist_le_mul Y hMem 0 h0
  rw [dist_eq_norm, hF0, dist_zero_right] at hClose
  have hAgree := agree_ref h (UX A) (0 : Forms[m]) y
  rw [refConfig_UX] at hAgree
  have he : avgM (UX A) y μ h = avgM (UX Y) (0 : Site n) μ h := (avgM_agree μ hAgree).1
  rw [he]
  exact hClose.trans (mul_le_mul_of_nonneg_left hY NNReal.zero_le_coe)

/-- An exterior one-step average changes by a uniform multiple of the
reference plaquette size and the physical move. The two values lie in the
gauge group. -/
theorem retained_background_one_step_data_bound {G : GaugeGroup N} (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ {n : ℕ} [NeZero n], ∀ (U W : Cfg[n]),
      IsGField G U → IsGField G W → 4 * h + 4 ≤ n → ∀ (y : Site n) (i : Fin 4) (B : Forms[n]),
      ∀ α b : ℝ, 0 ≤ α → α ≤ r → 0 ≤ b → b ≤ r →
      (∀ j k z, PlaqIn (boxR y (loD h) (hiD h i i)) j k z →
        hs ((plaq U j k z : Mat) - 1) ≤ α) →
      (∀ j z, BoxBond y h i j z → ‖B j z‖ ≤ b) →
      (∀ j z, BoxBond y h i j z → W j z = moveC U B j z) →
      avgM U y i h ∈ G.carrier ∧ avgM W y i h ∈ G.carrier ∧
      ‖(avgM W y i h : Mat) - (avgM U y i h : Mat)‖ ≤ C * (2 * α + b) := by
  classical
  obtain ⟨ρ, hρ, _, hLog⟩ := log_mem_lie G hGc
  obtain ⟨rLog, hrLog, hDomains⟩ := smallMove_log_domains (N := N) h hρ
  choose r₀ C₀ hr₀ hC₀ hBound using fun i : Fin 4 => background_average_near_one (N := N) h i
  let r₁ := Finset.univ.inf' Finset.univ_nonempty r₀
  let C₁ := Finset.univ.sup' Finset.univ_nonempty C₀
  let K := redK N h
  have hK : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (four_le_redK N h)
  have hr₁ : 0 < r₁ := (Finset.lt_inf'_iff _).2 fun i _ => hr₀ i
  have hC (i : Fin 4) : C₀ i ≤ C₁ := Finset.le_sup' C₀ (Finset.mem_univ i)
  let r := min rLog (min (r₁ / (2 * K)) (1 / (8 * K)))
  have hMax : 0 ≤ C₁ := (hC₀ 0).trans (hC 0)
  refine ⟨r, C₁ * K, lt_min hrLog (lt_min (by positivity) (by positivity)),
    mul_nonneg hMax hK.le, ?_⟩
  intro n _ U W hU hW hSize y i B α b hα hαr hb hbr hP hB hMove
  have hrκ : r ≤ 1 / (8 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : K * r < r₀ i := by
    have he : r * (2 * K) ≤ r₁ := (le_div_iff₀ (by positivity)).1
      ((min_le_right _ _).trans (min_le_left _ _) : r ≤ r₁ / (2 * K))
    have hc : r₁ ≤ r₀ i := Finset.inf'_le _ (Finset.mem_univ i)
    nlinarith only [he, hc, hr₁]
  have hrₙ : 0 ≤ r := hα.trans hαr
  let u := uG U y h
  have hu (z : Site n) : u z ∈ G.carrier := hU.hol_mem _
  obtain ⟨X₀, hX₀r, hX₀, hUbox, _, _⟩ := reduce_box_supp hU.gauge hSize y i hα le_rfl hαr hrₙ
    hrκ hP (0 : Forms[n]) (fun _ _ _ => by simp)
  obtain ⟨X₁, hX₁r, hX₁, hWbox, _, _⟩ := reduce_box_supp hU.gauge hSize y i hα hb hαr hbr
    hrκ hP B hB
  have ha₀ : avgM (U.gauge u) y i h = avgM (UX X₀) y i h := by
    apply avgM_local (by omega : 4 * h + 2 ≤ n)
    intro j z hz hz'
    simpa only [moveC_zero, u] using hUbox j z ⟨hz,hz'⟩
  have ha₁ : avgM (W.gauge u) y i h = avgM (UX X₁) y i h := by
    apply avgM_local (by omega : 4 * h + 2 ≤ n)
    intro j z hz hz'
    simpa only [Config.gauge, u, ← hMove j z ⟨hz,hz'⟩] using hWbox j z ⟨hz,hz'⟩
  have hOld := (hDomains U U hU.gauge hSize y i α 0 hα (hαr.trans (min_le_left _ _))
    le_rfl (le_of_lt hrLog) hP (0 : Forms[n]) (fun _ _ _ => by simp)
      (fun _ _ _ => by rw [moveC_zero])).1
  have hNew := (hDomains U W hU.gauge hSize y i α b hα (hαr.trans (min_le_left _ _))
    hb (hbr.trans (min_le_left _ _)) hP B hB hMove).1
  refine ⟨avgM_mem_of_log_radius G hGc (fun K hK hr => (hLog K hK ρ hr le_rfl).1) U hU y i h hOld,
    avgM_mem_of_log_radius G hGc (fun K hK hr => (hLog K hK ρ hr le_rfl).1) W hW y i h hNew, ?_⟩
  have hEq : (avgM (W.gauge u) y i h : Mat) - (avgM (U.gauge u) y i h : Mat) =
      (u y : Mat) * ((avgM W y i h : Mat) - (avgM U y i h : Mat)) *
        ((u (cPlus y i h))⁻¹ : Matˣ).val := by
    simp only [avgM_gauge, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul]
  have hNorm : ‖(avgM W y i h : Mat) - (avgM U y i h : Mat)‖ =
      ‖(avgM (W.gauge u) y i h : Mat) - (avgM (U.gauge u) y i h : Mat)‖ := by
    rw [hEq, opNorm_unitary_mul _ _ _ (G.unitary _ (hu y)) (G.unitary _ (G.carrier.inv_mem (hu _)))]
  rw [hNorm, ha₀, ha₁]
  have hb₀ := (hBound i y X₀ (hX₀r.trans_lt hsmall)).trans
    (mul_le_mul_of_nonneg_left hX₀ (hC₀ i))
  have hb₁ := (hBound i y X₁ (hX₁r.trans_lt hsmall)).trans
    (mul_le_mul_of_nonneg_left hX₁ (hC₀ i))
  rw [show (avgM (UX X₁) y i h : Mat) - (avgM (UX X₀) y i h : Mat) =
    ((avgM (UX X₁) y i h : Mat) - 1) - ((avgM (UX X₀) y i h : Mat) - 1) by abel]
  refine ((norm_sub_le _ _).trans (add_le_add hb₁ hb₀)).trans ?_
  rw [add_zero]
  calc
    _ = (C₀ i * K) * (2 * α + b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC i) hK.le) (by positivity)

end

end CoreLean.RetainedVariational
