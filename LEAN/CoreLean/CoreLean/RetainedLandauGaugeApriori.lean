import CoreLean.RetainedLandauGaugeStatement
import CoreLean.CurrentRemainder
import CoreLean.SFComponentsFine

/-! The weighted current estimate for the a priori part of the Landau induction. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
open Blocks SFBounds WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem fine_step_dist (x : Fine) (ν : Fin 4) :
    dist (S.ef (x + unit _ ν)) (S.ef x) ≤ a0 S := by
  rw [SFBounds.ef_add_unit, dist_comm]
  simpa only [sp, pow_zero, one_mul] using S.dist_bend 0 (S.ef x) ν

private theorem fine_back_step_dist (x : Fine) (ν : Fin 4) :
    dist (S.ef (x - unit _ ν)) (S.ef x) ≤ a0 S := by
  have h := fine_step_dist (S := S) (x - unit _ ν) ν
  rwa [sub_add_cancel, dist_comm] at h

/-- Each plaquette contributing to the current at a bond with initial
site in \(\Omega_j\) lies in the previous domain. -/
theorem current_stencil_in_previous_domain (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {x : Fine} (hx : S.ef x ∈ S.Ω j)
    (μ ν : Fin 4) {y : Fine} (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) :
    PlaqIn (S.ef ⁻¹' S.Ω (j - 1)) ν μ y := by
  have ha : a0 S ≤ sp S.L S.k j := by
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le j)
  have ha₀ := (a0_pos S).le
  have hself : dist (S.ef x) (S.ef x) ≤ 2 * a0 S := by
    rw [dist_self]
    positivity
  have near (z : Fine) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) :
      S.ef z ∈ S.Ω (j - 1) :=
    S.layer_bonds_i_four hRM hj hx (hz.trans (by linarith))
  have next {z : Fine} (hz : dist (S.ef z) (S.ef x) ≤ a0 S) (κ : Fin 4) :
      dist (S.ef (z + unit _ κ)) (S.ef x) ≤ 2 * a0 S :=
    (dist_triangle _ (S.ef z) _).trans (by linarith [fine_step_dist z κ])
  rcases Finset.mem_insert.mp hy with hy' | hy'
  · rw [hy']
    exact ⟨near x hself, near _ ((fine_step_dist x ν).trans (by linarith)),
      near _ ((fine_step_dist x μ).trans (by linarith)), near _ (next (fine_step_dist x ν) μ)⟩
  · rw [Finset.mem_singleton.mp hy', PlaqIn, sub_add_cancel]
    have hstart := fine_back_step_dist (S := S) x ν
    exact ⟨near _ (hstart.trans (by linarith)), near x hself,
      near _ (next hstart μ), near _ ((fine_step_dist x μ).trans (by linarith))⟩

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

set_option maxHeartbeats 1200000 in
-- Keep the physical-scale calculation local to one current stencil.
/-- The second-difference estimate from the two currents and the first
differences, in units of the domain containing the stencil. -/
theorem current_second_difference_at {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U₀ : Cfg) (A : Forms)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₂ d : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ 1 / (48 * Real.sqrt N))
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    {j : ℕ} (hj : j ≤ S.k) {x : Fine} (hx : S.ef x ∈ S.Ω j) (μ : Fin 4)
    (hVal : ∀ κ y, S.ef y ∈ S.Ω (j - 1) → ‖A κ y‖ ≤ α₂ / sp S.L S.k (j - 1))
    (hDiff : ∀ κ ρ y, S.ef y ∈ S.Ω (j - 1) →
      ‖Dfw (aC S) U₀ κ (A ρ) y‖ ≤ d / (sp S.L S.k (j - 1)) ^ 2) :
    ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤
      (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3)) /
        (sp S.L S.k (j - 1)) ^ 3 := by
  let s := sp S.L S.k (j - 1)
  let m₀ := α₂ / s
  let m₁ := min (d / s ^ 2) (2 * m₀ / a0 S)
  let p := α₀ * (a0 S / s) ^ 2
  have hsPos : 0 < s := Lattices.sp_pos S.Lpos _
  have ha := a0_pos S
  have haS : a0 S ≤ s := by
    change a0 S ≤ sp S.L S.k (j - 1)
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le (j - 1))
  have hn : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hrat := (div_le_one hsPos).2 haS
  have hrat₀ : 0 ≤ a0 S / s := by positivity
  have hm₀ : 0 ≤ m₀ := by dsimp [m₀]; positivity
  have hm₁ : 0 ≤ m₁ := by dsimp [m₁]; positivity
  have hp : p ≤ 1 / (48 * Real.sqrt N) := by
    exact (mul_le_of_le_one_right hα₀ (by nlinarith only [hrat, hrat₀])).trans hSmall₀
  have hηm : ‖aC S‖ * m₀ ≤ 1 / (48 * Real.sqrt N) := by
    rw [hn, show a0 S * m₀ = α₂ * (a0 S / s) by unfold m₀; ring]
    exact (mul_le_of_le_one_right hα₂ hrat).trans hSmall₂
  have hlocal (ν : Fin 4) {y : Fine} (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) :=
    current_stencil_in_previous_domain hRM hj hx μ ν hy
  have prev : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hj
  have hGradient (κ ρ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1))
      (hy' : S.ef (y + unit _ κ) ∈ S.Ω (j - 1)) :
      ‖Dfw (aC S) U₀ κ (A ρ) y‖ ≤ m₁ := by
    refine le_min (hDiff κ ρ y hy) ?_
    rw [Dfw, norm_smul, norm_inv, hn]
    calc
      _ ≤ (a0 S)⁻¹ * (m₀ + m₀) := by
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by positivity)
        rw [GaugeGroup.opNorm_Ad (hU₀.1 κ y)]
        exact add_le_add (hVal ρ _ hy') (hVal ρ _ hy)
      _ = 2 * m₀ / a0 S := by ring
  have hCurv₀ : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset Fine),
      hs ((plaq U₀ ν μ y : Mat) - 1) ≤ p :=
    fun ν hν y hy => (hU₀.2 _ prev).1 ν μ y hν (hlocal ν hy)
  have hField₀ : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset Fine),
      ‖A ν y‖ ≤ m₀ ∧ ‖A μ y‖ ≤ m₀ ∧
        ‖A μ (y + unit _ ν)‖ ≤ m₀ ∧ ‖A ν (y + unit _ μ)‖ ≤ m₀ := by
    intro ν _ y hy
    obtain ⟨hy₀, hyν, hyμ, _⟩ := hlocal ν hy
    exact ⟨hVal ν y hy₀, hVal μ y hy₀, hVal μ _ hyν, hVal ν _ hyμ⟩
  have hGrad₀ : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset Fine),
      ‖Dfw (aC S) U₀ ν (A μ) y‖ ≤ m₁ ∧ ‖Dfw (aC S) U₀ μ (A ν) y‖ ≤ m₁ := by
    intro ν _ y hy
    obtain ⟨hy₀, hyν, hyμ, _⟩ := hlocal ν hy
    exact ⟨hGradient ν μ y hy₀ hyν, hGradient μ ν y hy₀ hyμ⟩
  have hGradBack : ∀ ν, ν ≠ μ →
      ‖Dfw (aC S) U₀ ν (A ν) (x - unit _ ν)‖ ≤ m₁ := by
    intro ν _
    obtain ⟨hy₀, hyν, _, _⟩ := hlocal ν (by simp : x - unit _ ν ∈ ({x, x - unit _ ν} : Finset Fine))
    exact hGradient ν ν _ hy₀ hyν
  have hComplex : ∀ μ x, U₀ μ x ∈ G.complexified :=
    fun μ x => AverageHolo.carrier_le_complexified G hGc hconn (hU₀.1 μ x)
  have hTwice (Z : Mat) : ‖Z‖ ≤ 2 * ‖Z‖ := by linarith [norm_nonneg Z]
  have hRem := current_remainder (aC S) hG (aC_ne S) U₀ hComplex A hA μ x
    hm₀ hm₁ hp hηm hCurv₀ hField₀
    (fun ν _ y _ Z => ⟨by simpa only [GaugeGroup.opNorm_Ad (hU₀.1 ν y)] using hTwice Z,
      by simpa only [GaugeGroup.opNorm_Ad (hU₀.1 μ y)] using hTwice Z⟩)
    (fun ν _ Z => by
      simpa only [GaugeGroup.opNorm_Ad (LatticeKappa.IsGField.val_mem hU₀.1 _)] using hTwice Z)
    hGrad₀ hGradBack
  have hMove : expMul (aC S) A U₀ = AverageHolo.moveC U₀ (aC S • A) := by
    funext κ y
    simp only [expMul, AverageHolo.moveC, Pi.smul_apply, smul_smul]
  rw [hMove] at hRem
  have hm₁s : ‖aC S‖ * m₁ ≤ 2 * m₀ := by
    rw [hn]
    calc
      _ ≤ a0 S * (2 * m₀ / a0 S) := mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
      _ = _ := by field_simp
  have hpScaled : ‖aC S‖⁻¹ ^ 2 * p = α₀ / s ^ 2 := by
    rw [hn]
    unfold p
    field_simp
  have hscaled := calc
    (m₀ + ‖aC S‖ * m₁) * (m₁ + ‖aC S‖⁻¹ ^ 2 * p) + m₀ ^ 3
      ≤ (3 * m₀) * (d / s ^ 2 + α₀ / s ^ 2) + m₀ ^ 3 := by
        rw [hpScaled]
        gcongr
        · linarith only [hm₁s]
        · exact min_le_left _ _
    _ = (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) / s ^ 3 := by
      unfold m₀
      field_simp
  have hrem := hRem.trans (mul_le_mul_of_nonneg_left hscaled (by positivity))
  obtain ⟨hx₀, hxμ, _, _⟩ := hlocal μ (by simp : x ∈ ({x, x - unit _ μ} : Finset Fine))
  have hJ₀ := (hU₀.2 _ prev).2 μ x hx₀ hxμ
  have hJ := (hMoved.2 _ prev).2 μ x hx₀ hxμ
  let Jdiff := current (aC S) hG (AverageHolo.moveC U₀ (aC S • A)) μ x -
      current (aC S) hG U₀ μ x
  let D₂ := Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x
  change ‖D₂‖ ≤ _
  have eq : D₂ = Jdiff - (Jdiff - D₂) := by abel
  calc
    ‖D₂‖ = ‖Jdiff - (Jdiff - D₂)‖ := congrArg norm eq
    _ ≤ ‖Jdiff‖ + ‖Jdiff - D₂‖ := norm_sub_le _ _
    _ ≤ α₀ / s ^ 3 + α₀ / s ^ 3 +
        512 * N * ((3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) / s ^ 3) :=
      add_le_add ((norm_sub_le _ _).trans (add_le_add hJ hJ₀)) hrem
    _ = _ := by change _ = _ / s ^ 3; ring

private theorem containing_plaquette_in_previous_domain
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    {j : ℕ} (hj : j ≤ S.k) {x : Fine} (hx : S.ef x ∈ S.Ω j)
    {i μ ν : Fin 4} {y : Fine} (hy : Contains μ ν y i x) :
    PlaqIn (S.ef ⁻¹' S.Ω (j - 1)) μ ν y := by
  rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hm : y ∈ ({x, x - unit _ ν} : Finset Fine) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact h.imp_right (fun he => eq_sub_iff_add_eq.mpr he)
    obtain ⟨h₀, h₁, h₂, h₃⟩ := current_stencil_in_previous_domain hRM hj hx μ ν hm
    exact ⟨h₀, h₂, h₁, by simpa only [add_right_comm] using h₃⟩
  · have hm : y ∈ ({x, x - unit _ μ} : Finset Fine) := by
      rw [Finset.mem_insert, Finset.mem_singleton]
      exact h.symm.imp_right (fun he => eq_sub_iff_add_eq.mpr he)
    exact current_stencil_in_previous_domain hRM hj hx ν μ hm

set_option maxHeartbeats 1200000 in
-- Both curvature terms use the previous-domain plaquette and field bounds.
/-- The lower-order Hessian and covariant commutator estimates at one bond. -/
theorem gauge_curvature_terms_at {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) (U₀ : Cfg) (A : Forms)
    {α₀ α₂ : ℝ} (hα₀ : 0 ≤ α₀) (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hU₀ : RegularField S hG U₀ α₀)
    {j : ℕ} (hj : j ≤ S.k) {x : Fine} (hx : S.ef x ∈ S.Ω j) (μ : Fin 4)
    (hVal : ∀ κ y, S.ef y ∈ S.Ω (j - 1) → ‖A κ y‖ ≤ α₂ / sp S.L S.k (j - 1)) :
    let s := sp S.L S.k (j - 1)
    ‖hessOp' (aC S) hG U₀ A μ x‖ ≤ 252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ / s ^ 3 ∧
      ‖Kop (aC S) U₀ A μ x‖ ≤ 60 * Real.sqrt N * α₀ * α₂ / s ^ 3 := by
  dsimp only
  let s := sp S.L S.k (j - 1)
  let m₀ := α₂ / s
  let p := α₀ * (a0 S / s) ^ 2
  have ha := a0_pos S
  have hsPos : 0 < s := Lattices.sp_pos S.Lpos _
  have haS : a0 S ≤ s := by
    change a0 S ≤ sp S.L S.k (j - 1)
    simpa only [sp, pow_zero, one_mul] using S.sp_mono (Nat.zero_le (j - 1))
  have hn : ‖aC S‖ = a0 S := by
    rw [aC, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  have hp : p ≤ α₀ := by
    refine mul_le_of_le_one_right hα₀ (pow_le_one₀ (by positivity) ?_)
    exact (div_le_one hsPos).2 haS
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  have hOpSmall : Real.sqrt N * p ≤ 1 / 48 := by
    refine (mul_le_mul_of_nonneg_left (hp.trans hSmall₀) hsN.le).trans_eq ?_
    field_simp
  have hTwice (Z : Mat) : ‖Z‖ ≤ 2 * ‖Z‖ := by linarith [norm_nonneg Z]
  have hAd (ν : Fin 4) (y : Fine) (Z : Mat) : ‖Ad (U₀ ν y) Z‖ ≤ 2 * ‖Z‖ := by
    rw [GaugeGroup.opNorm_Ad (hU₀.1 ν y)]
    exact hTwice Z
  have hP (κ ν : Fin 4) (z : Fine) (hκν : κ ≠ ν)
      (h : PlaqIn (S.ef ⁻¹' S.Ω (j - 1)) κ ν z) :
      hs ((plaq U₀ κ ν z : Mat) - 1) ≤ p :=
    (hU₀.2 _ ((Nat.sub_le j 1).trans hj)).1 κ ν z hκν h
  have hPl (κ ν : Fin 4) (z : Fine) (hκν : κ < ν) (h : Contains κ ν z μ x) :
      ‖(plaq U₀ κ ν z : Mat) - 1‖ ≤ 1 / 2 ∧ hs ((plaq U₀ κ ν z : Mat) - 1) ≤ p := by
    have hHS := hP κ ν z hκν.ne (containing_plaquette_in_previous_domain hRM hj hx h)
    exact ⟨(opNorm_le_sqrt_mul_hs _).trans
      (((mul_le_mul_of_nonneg_left hHS hsN.le).trans hOpSmall).trans (by norm_num)), hHS⟩
  have hH := norm_hessOp'_le (aC S) hG (aC_ne S) (SFBounds.one_lt_NF S) U₀ A μ x
    (m₀ := m₀) (ω := p) hPl
    (fun κ ν z _ _ Z => ⟨hAd κ z Z, hAd ν z Z⟩)
    (fun κ ν z _ h => by
      obtain ⟨h₀, h₁, h₂, _⟩ := containing_plaquette_in_previous_domain hRM hj hx h
      exact ⟨hVal κ z h₀, hVal ν _ h₁, hVal κ _ h₂, hVal ν z h₀⟩)
  have hBack (ν : Fin 4) :=
    current_stencil_in_previous_domain hRM hj hx μ ν
      (by simp : x - unit _ ν ∈ ({x, x - unit _ ν} : Finset Fine))
  have hK := norm_Kop_le (aC S) U₀ A μ x (ω := Real.sqrt N * p) (m₀ := m₀)
    (fun ν hν => (opNorm_le_sqrt_mul_hs _).trans
      (mul_le_mul_of_nonneg_left (hP ν μ _ hν (hBack ν)) hsN.le)) hOpSmall
    (fun ν _ Z => by
      rw [GaugeGroup.opNorm_Ad (LatticeKappa.IsGField.val_mem hU₀.1 _)]
      exact hTwice Z)
    (fun ν _ => hAd μ (x - unit _ ν))
    (fun ν _ => by
      rw [show x + unit _ μ - unit _ ν = (x - unit _ ν) + unit _ μ by abel]
      exact hVal ν _ (hBack ν).2.2.1)
  rw [hn] at hH hK
  constructor
  · refine hH.trans_eq ?_
    change _ = _ / s ^ 3
    dsimp only [p, m₀]
    field_simp
  · refine hK.trans_eq ?_
    change _ = _ / s ^ 3
    dsimp only [p, m₀]
    field_simp

end

end CoreLean.RetainedGauge
