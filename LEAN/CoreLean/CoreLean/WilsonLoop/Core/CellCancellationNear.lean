module

public import CoreLean.WilsonLoop.Core.CellCancellationSetting
public import CoreLean.WilsonLoop.Core.ProductLipschitz
public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.CauchyBanach
public import CoreLean.NC7d

/-!
# A gauge centred at a vertex of a near cell

## Main definitions

* `cellGauge` is the gauge fixed by the background at a vertex.
* `IsCellGaugeIncrement` identifies the variation transported by this gauge.

## Main statements

* `cellGauge_fderiv_eq` transports the whole variation by the fixed gauge at the vertex.
* `norm_fderiv_sub_taylor_three_le` gives the Taylor remainder in terms of the fourth derivative.
* `cellData_affine_add_remainder` and `cellIncrement_affine_add_remainder` control the
  errors of the affine forms determined by the values and first differences at the vertex.

## Implementation notes

The general gauge, Taylor and staircase lemmas extend the results in
`NC2b`–`NC2c`, `NC3` and `NC4a`, respectively.

Keep the gauge fixed on the complex disc `B + t • δB`, of radius `α / α'` in `t`.
The affine interpolation error is linear in the transformed field. Cauchy's estimate
therefore gives the error for its derivative from the same calculation as for the field.

## References

* Supplement, `lem:cell-cancellation`, Steps 3 and 4, `eq:cell-cancellation-expansion`.
* Core, `lem:near-cancellation`, Steps 2 and 4.
-/

public section

open Metric Filter Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments NearCancellationR

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}
  {Γ : NCGraph q R Ed} {M : ℕ} {h δ r CΦ Φ0 ϑ α α' β : ℝ} {B δB : V hG Ed}
  {y : Z4}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The gauge bound of Supplement `lem:cell-cancellation`, Step 3, with both radii
explicit. Near cells have `s = 2R`, and the vertices have `t = 8R` or `4R`. -/
theorem norm_lamB_le_of_mem_cube {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hB : DataBounds Γ h α β B) (ha : 0 ≤ h * α) (hy : lpt y ∈ cube q s)
    {w : P} (hw : w ∈ cube q t) :
    ‖(lamB Γ B y w : Mat)‖ ≤ 4 * (t + s) * (h * α) := by
  rw [lamB_coe]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 4, (t + s) * (h * α) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h₁ := hy i
      rw [lpt_apply] at h₁
      refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · exact (abs_sub_le _ (q i) _).trans (add_le_add (hw i) (by rwa [abs_sub_comm]))
      · exact Bz_norm Γ hB ha y i
    _ = _ := by simp [mul_assoc]

/-- The data bounds hold with size `2α` on the closed disc of radius `α / α'`
along the variation (Supplement `lem:cell-cancellation`, Step 4). -/
theorem CellData.dataBounds_add_smul (hd : CellData Γ h α α' β B δB) {t : ℂ}
    (ht : ‖t‖ * α' ≤ α) (hh : 0 < h) :
    DataBounds Γ h (2 * α) β (B + t • δB) := by
  have line (x ν) : Bz Γ (B + t • δB) x ν = Bz Γ B x ν + t • Bz Γ δB x ν := by
    unfold Bz
    split <;> simp
  have bound {X Y : Mat} {a : ℝ} (ha : 0 ≤ a) (hx : ‖X‖ ≤ a * α) (hy : ‖Y‖ ≤ a * α') :
      ‖X + t • Y‖ ≤ a * (2 * α) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    linarith only [hx, mul_le_mul_of_nonneg_left hy (norm_nonneg t),
      mul_le_mul_of_nonneg_left ht ha]
  constructor
  · intro c hc
    simp [hd.data.out c hc, hd.dataVariation.out c hc]
  · intro x ν hx
    rw [line]
    exact bound hh.le (hd.data.first _ _ hx) (hd.dataVariation.first _ _ hx)
  · intro x ν i hx hi
    rw [line, line, add_sub_add_comm, ← smul_sub]
    exact bound (sq_nonneg _) (hd.data.diff1 _ _ _ hx hi) (hd.dataVariation.diff1 _ _ _ hx hi)
  · intro x ν i j hx hi hj hij
    simp only [line]
    rw [add_sub_add_comm, add_sub_add_comm, add_add_add_comm, ← smul_sub, ← smul_sub,
      ← smul_add]
    exact bound (by positivity) (hd.data.diff2 _ _ _ _ hx hi hj hij)
      (hd.dataVariation.diff2 _ _ _ _ hx hi hj hij)

/-- The fixed gauge at `y` determined by the background `B` (Supplement
`lem:cell-cancellation`, Step 3). It acts on the whole line `B + t • δB`. -/
@[expose] def cellGauge (Γ : NCGraph q R Ed) (B : V hG Ed) (y : Z4) : V hG Ed → V hG Ed :=
  gaugeMap Γ (lamB Γ B y)

@[simp] theorem cellGauge_apply (Γ : NCGraph q R Ed) (B : V hG Ed) (y : Z4) (A : V hG Ed) :
    cellGauge Γ B y A = gaugeMap Γ (lamB Γ B y) A := rfl

/-- The variation `E = δB̂` transported by the fixed gauge. Its support and norm are
consequences of this derivative identity (Supplement `lem:cell-cancellation`, Step 3). -/
structure IsCellGaugeIncrement (Γ : NCGraph q R Ed) (B δB : V hG Ed) (y : Z4)
    (E : V hG Ed) : Prop where
  hasDerivAt : HasDerivAt (fun t : ℂ ↦ cellGauge Γ B y (B + t • δB)) E 0

/-- A small fixed gauge is 2-Lipschitz in the field variable on the matrix ball
of radius `1/64` (Supplement `lem:cell-cancellation`, Step 3). -/
theorem gauge_lipschitz {L Y Y' T : Mat} (hl : ‖L‖ ≤ 3 / 512)
    (ht : ‖T‖ ≤ 3 / 512) (hy : ‖Y‖ ≤ 1 / 64) (hy' : ‖Y'‖ ≤ 1 / 64) :
    ‖psi (psi L Y') (-T) - psi (psi L Y) (-T)‖ ≤ 2 * ‖Y' - Y‖ := by
  have b {X : Mat} (hx : ‖X‖ ≤ 1 / 64) : ‖psi L X‖ ≤ 1 / 8 :=
    (norm_psi_le_mul (by linarith)).trans (by linarith)
  have h₁ := WilsonLoop.norm_psi_sub_psi_sub_sub_le (X := L) (X' := L)
    (Y := Y) (Y' := Y') (by linarith) (by linarith) (by linarith) (by linarith)
  have h₂ := WilsonLoop.norm_psi_sub_psi_sub_sub_le (Y := -T) (Y' := -T)
    (b hy) (by rw [norm_neg]; linarith) (b hy') (by rw [norm_neg]; linarith)
  simp only [sub_self, norm_zero, mul_zero, zero_add, add_zero, sub_zero, norm_neg] at h₁ h₂
  have ha := norm_le_insert' (psi L Y' - psi L Y) (Y' - Y)
  have hb := norm_le_insert' (psi (psi L Y') (-T) - psi (psi L Y) (-T)) (psi L Y' - psi L Y)
  linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (Y' - Y)),
    mul_le_mul_of_nonneg_right ht (norm_nonneg (psi L Y' - psi L Y)), norm_nonneg (Y' - Y)]

variable {E : V hG Ed}

/-- The transported variation vanishes wherever the original variation does
(Supplement `lem:cell-cancellation`, Step 3). -/
theorem IsCellGaugeIncrement.eq_zero (he : IsCellGaugeIncrement Γ B δB y E)
    {c : Ed} (hc : δB c = 0) : E c = 0 := by
  exact (hasDerivAt_pi.1 he.hasDerivAt c).unique ((hasDerivAt_const (0 : ℂ)
    (cellGauge Γ B y B c)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
      gaugeMap_congr Γ (lamB Γ B y) (by simp [hc])))

/-- On a bond of the cube the transported component is at most twice the original
component in norm (Supplement `lem:cell-cancellation`, Step 3). -/
theorem IsCellGaugeIncrement.norm_bond_le (he : IsCellGaugeIncrement Γ B δB y E)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) (hB : DataBounds Γ h α β B)
    (hs : 2 ^ 12 * R * h * α ≤ r) (hy : lpt y ∈ cube q (2 * R)) (b : BondQ q R) :
    ‖E (Γ.bond b)‖ ≤ 2 * ‖δB (Γ.bond b)‖ := by
  have hR := hn.four_le_R
  have ha := mul_pos hn.h_pos hn.α_pos
  have hs' := hs.trans hn.r_le
  let l := lamB Γ B y
  let c := Γ.bond b
  have hq (w) (hw : w ∈ cube q (4 * R)) : ‖(l w : Mat)‖ ≤ 3 / 512 :=
    (norm_lamB_le_of_mem_cube (by positivity) (by positivity) hB ha.le hy hw).trans
      (by linarith)
  have h₁ : ‖(l (Γ.src c) : Mat)‖ ≤ 3 / 512 := by
    unfold c
    rw [Γ.src_bond]
    exact hq _ b.2.1
  have h₂ : ‖(l (Γ.tgt c) : Mat)‖ ≤ 3 / 512 := by
    unfold c
    rw [Γ.tgt_bond]
    exact hq _ b.2.2
  have hb : ‖(B c : Mat)‖ < 1 / 64 := (data_norm_le Γ hB ha.le c).trans_lt
    (by linarith [mul_le_mul_of_nonneg_right hR ha.le])
  have sm (A : V hG Ed) (hA : ‖(A c : Mat)‖ ≤ 1 / 64) :
      GaugeSmall (l (Γ.src c) : Mat) (A c) (l (Γ.tgt c)) :=
    ⟨by linarith, hA, by linarith⟩
  let f := fun t : ℂ ↦ B + t • δB
  have h0 : f 0 = B := by simp [f]
  have cont : ContinuousAt (fun t ↦ (f t c : Mat)) 0 := by unfold f; fun_prop
  rw [← (hasDerivAt_pi.1 he.hasDerivAt (Γ.bond b)).deriv]
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [cont.norm.eventually_lt continuousAt_const (by rwa [h0])] with t ht
  change ‖(gaugeMap Γ l (f t) c : Mat) - (gaugeMap Γ l (f 0) c : Mat)‖ ≤ _
  rw [h0, gaugeMap_coe Γ _ _ _ (sm _ ht.le), gaugeMap_coe Γ _ _ _ (sm _ hb.le)]
  refine (gauge_lipschitz h₁ h₂ hb.le ht.le).trans ?_
  simp only [f, Pi.add_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_smul,
    add_sub_cancel_left, norm_smul, sub_zero]
  change 2 * (‖t‖ * ‖δB c‖) ≤ 2 * ‖δB c‖ * ‖t‖
  exact le_of_eq (by ring)

section Transport

variable [Fintype Ed]

/-- A fixed small gauge is differentiable in the field on the ball of radius `1/64`
(Supplement `lem:cell-cancellation`, Step 3, for all edges at once). -/
theorem differentiableAt_gaugeMap {l : P → gc hG}
    (hl : ∀ w ∈ cube q (8 * R), ‖(l w : Mat)‖ ≤ 1 / 64) (hA : ‖B‖ < 1 / 64) :
    DifferentiableAt ℂ (gaugeMap Γ l) B := by
  obtain ⟨p, hp⟩ := (gc hG).subtype.exists_leftInverse_of_injective (gc hG).ker_subtype
  refine differentiableAt_pi.2 fun c ↦ ?_
  have hs := hl _ (Γ.inside c).1
  have ht := hl _ (Γ.inside c).2
  have hb : ‖(B c : Mat)‖ ≤ 1 / 64 := (norm_le_pi_norm B c).trans hA.le
  have hv := ((gc hG).subtypeL.comp
    (ContinuousLinearMap.proj c : V hG Ed →L[ℂ] gc hG)).analyticAt B
  have hi := WilsonLoop.analyticAt_psi_comp (analyticAt_const (v := (l (Γ.src c) : Mat)))
    hv ((add_le_add hs hb).trans (by norm_num))
  have hlt : ‖psi (l (Γ.src c) : Mat) (B c : Mat)‖ + ‖-(l (Γ.tgt c) : Mat)‖ ≤ 1 / 8 := by
    rw [norm_neg]
    have h := norm_psi_le_mul (X := (l (Γ.src c) : Mat)) (Y := B c) (by linarith)
    linarith
  have ho := (WilsonLoop.analyticAt_psi_comp hi
    (analyticAt_const (v := -(l (Γ.tgt c) : Mat))) hlt).differentiableAt
  refine (p.toContinuousLinearMap.differentiableAt.comp B ho).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hA] with A ha
  have sm : GaugeSmall (l (Γ.src c) : Mat) (A c) (l (Γ.tgt c)) :=
    ⟨hs, (norm_le_pi_norm A c).trans ha.le, ht⟩
  change gaugeMap Γ l A c = p (psi (psi (l (Γ.src c) : Mat) (A c)) (-(l (Γ.tgt c) : Mat)))
  rw [← gaugeMap_coe Γ l A c sm]
  exact (DFunLike.congr_fun hp (gaugeMap Γ l A c)).symm

/-- The full-variation form of `deriv_gauge` (Core `lem:near-cancellation`, Step 2).
For any fixed small gauge, the derivative of an invariant function along the original
line equals its derivative along the transported curve. -/
theorem IsGaugeInvariantAt.fderiv_eq_fderiv_gaugeMap {W : V hG Ed → ℂ}
    (hi : IsGaugeInvariantAt Γ r W) (hw : AnalyticOnNhd ℂ W (ball 0 (2 * r)))
    {l : P → gc hG} (hr : r ≤ 1) (hl : ∀ w ∈ cube q (8 * R), ‖(l w : Mat)‖ ≤ r / 64)
    (hb : ‖B‖ < r / 64) (hg : ‖gaugeMap Γ l B‖ < 2 * r)
    (he : HasDerivAt (fun t : ℂ ↦ gaugeMap Γ l (B + t • δB)) E 0) :
    fderiv ℂ W B δB = fderiv ℂ W (gaugeMap Γ l B) E := by
  let f := fun t : ℂ ↦ B + t • δB
  have h0 : f 0 = B := by simp [f]
  have hf : HasDerivAt f δB 0 := by
    simpa [f] using ((hasDerivAt_id (0 : ℂ)).smul_const δB).const_add B
  have d (A : V hG Ed) (ha : ‖A‖ < 2 * r) :=
    (hw A (mem_ball_zero_iff.2 ha)).differentiableAt.hasFDerivAt
  have d₁ := (d (f 0) (by rw [h0]; linarith [norm_nonneg B])).comp_hasDerivAt 0 hf
  have d₂ := (d ((gaugeMap Γ l ∘ f) 0) (by rwa [Function.comp_apply, h0])).comp_hasDerivAt 0 he
  have eq : W ∘ gaugeMap Γ l ∘ f =ᶠ[𝓝 0] W ∘ f := by
    have near : ∀ᶠ t in 𝓝 (0 : ℂ), ‖f t‖ < r / 64 :=
      hf.continuousAt.norm.eventually_lt continuousAt_const (by rwa [h0])
    filter_upwards [near] with t ht
    have h (c : Ed) := And.intro (hl _ (Γ.inside c).1) (hl _ (Γ.inside c).2)
    refine hi.inv l _ (fun c ↦ ?_) (by linarith [norm_nonneg (f t)] : ‖f t‖ ≤ r / 32)
      _ (fun c ↦ gaugeMap_eq_Tv Γ _ _ c ?_)
    · exact ⟨(h c).1.trans (by linarith [norm_nonneg B]),
        (h c).2.trans (by linarith [norm_nonneg B])⟩
    · exact ⟨(h c).1.trans (by linarith), (norm_le_pi_norm (f t) c).trans (by linarith),
        (h c).2.trans (by linarith)⟩
  simpa only [h0, Function.comp_apply] using d₁.unique (d₂.congr_of_eventuallyEq eq.symm)

private theorem cellGauge_small (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hB : DataBounds Γ h α β B) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) :
    ‖B‖ < r / 64 ∧ ∀ w ∈ cube q (8 * R), ‖(lamB Γ B y w : Mat)‖ ≤ 64 * R * h * α := by
  have hR := hn.four_le_R
  have ha := mul_pos hn.h_pos hn.α_pos
  constructor
  · exact (hB.norm_le ha.le).trans_lt (by linarith [mul_le_mul_of_nonneg_right hR ha.le])
  · intro w hw
    exact (norm_lamB_le_of_mem_cube (by positivity) (by positivity) hB ha.le hy hw).trans
      (by linarith [mul_le_mul_of_nonneg_right hR ha.le])

/-- The uniform bound on the gauged field `B̂` at a vertex of a near cell
(Supplement `lem:cell-cancellation`, Step 3). -/
theorem norm_gaugeMap_lamB_le (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hB : DataBounds Γ h α β B) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) :
    ‖cellGauge Γ B y B‖ ≤ 2 ^ 10 * R * h * α := by
  have hR := hn.four_le_R
  have ha := mul_pos hn.h_pos hn.α_pos
  obtain ⟨hb, hl⟩ := cellGauge_small hn hB hs hy
  refine (pi_norm_le_iff_of_nonneg (by linarith [mul_le_mul_of_nonneg_right hR ha.le])).2
    fun c ↦ (gaugeMap_norm Γ (lamB Γ B y) B c ?_).trans ?_
  · have h₁ : 64 * R * h * α ≤ 1 / 64 := by linarith [hn.r_le]
    exact ⟨(hl _ (Γ.inside c).1).trans h₁, (norm_le_pi_norm B c).trans (by linarith [hn.r_le]),
      (hl _ (Γ.inside c).2).trans h₁⟩
  · linarith only [hl _ (Γ.inside c).1, hl _ (Γ.inside c).2, data_norm_le Γ hB ha.le c,
      mul_le_mul_of_nonneg_right hR ha.le, ha]

/-- The transported variation satisfies the uniform bound of Supplement
`lem:cell-cancellation`, Step 3. -/
theorem IsCellGaugeIncrement.norm_le (he : IsCellGaugeIncrement Γ B δB y E)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) (hd : CellData Γ h α α' β B δB)
    (hs : 2 ^ 12 * R * h * α ≤ r) (hy : lpt y ∈ cube q (2 * R)) :
    ‖E‖ ≤ 2 * h * α' := by
  have hh := hn.h_pos
  have ha := hn.α'_pos
  rw [mul_assoc]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
  by_cases hc : ∃ b, Γ.bond b = c
  · obtain ⟨b, rfl⟩ := hc
    exact (he.norm_bond_le hn hd.data hs hy b).trans
      (mul_le_mul_of_nonneg_left (data_norm_le Γ hd.dataVariation (by positivity) _) (by norm_num))
  · rw [he.eq_zero (hd.dataVariation.out c (not_exists.mp hc)), norm_zero]
    positivity

/-- Supplement `lem:cell-cancellation`, Step 3. The fixed gauge transports `δB` to
a variation `E` at `B̂` with the same directional derivative of the cell function. -/
theorem cellGauge_fderiv_eq (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hd : CellData Γ h α α' β B δB) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) {W : V hG Ed → ℂ}
    (hi : IsGaugeInvariantAt Γ r W) (hw : AnalyticOnNhd ℂ W (ball 0 (2 * r))) :
    ∃ E : V hG Ed, IsCellGaugeIncrement Γ B δB y E ∧
      fderiv ℂ W B δB = fderiv ℂ W (cellGauge Γ B y B) E := by
  obtain ⟨hb, hlam⟩ := cellGauge_small hn hd.data hs hy
  have hl (w) (hw : w ∈ cube q (8 * R)) : ‖(lamB Γ B y w : Mat)‖ ≤ r / 64 :=
    (hlam w hw).trans (by linarith)
  have h₁ : r / 64 ≤ 1 / 64 := by linarith [hn.r_le]
  have hg := differentiableAt_gaugeMap (Γ := Γ) (fun w hw ↦ (hl w hw).trans h₁) (hb.trans_le h₁)
  have hf : HasDerivAt (fun t : ℂ ↦ B + t • δB) δB 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const δB).const_add B
  have he := (show DifferentiableAt ℂ (cellGauge Γ B y) (B + (0 : ℂ) • δB) by
    simpa only [cellGauge, zero_smul, add_zero] using hg).hasFDerivAt.comp_hasDerivAt 0 hf
  refine ⟨_, ⟨he⟩, hi.fderiv_eq_fderiv_gaugeMap hw hn.r_le hl hb ?_ he⟩
  exact (norm_gaugeMap_lamB_le hn hd.data hs hy).trans_lt (by linarith [hn.r_pos])

end Transport

/-- The Taylor remainder for the derivative of an analytic function with zero derivative
at the origin (Supplement `eq:cell-cancellation-expansion`). The special case for
`Wsum` is `expansion` in `NC3`. -/
theorem norm_fderiv_sub_taylor_three_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {W : X → ℂ} (h₀ : fderiv ℂ W 0 = 0)
    (hw : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hr : 0 < r) {A E : X}
    (hA : ‖A‖ ≤ r) {K : ℝ} (hK : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℂ 4 W ((s : ℂ) • A) ![E, A, A, A]‖ ≤ K) :
    ‖fderiv ℂ W A E - iteratedFDeriv ℂ 2 W 0 ![E, A] -
      iteratedFDeriv ℂ 3 W 0 ![E, A, A] / 2‖ ≤ K := by
  have hin (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (0 : X) + (s : ℂ) • A ∈ ball 0 (2 * r) := by
    rw [zero_add, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt (by linarith)
  have rot {n : ℕ} (v : Fin n → X) {x : X} (hx : x ∈ ball 0 (2 * r)) :=
    iteratedFDeriv_perm isOpen_ball hw hx v (finRotate n)
  have d₀ := fun s hs ↦ hasDerivAt_line_real hw 0 A 1 ![E] (hin s hs)
  have d₁ := fun s hs ↦ hasDerivAt_line_real hw 0 A 2 (Fin.cons A ![E]) (hin s hs)
  have d₂ := fun s hs ↦ hasDerivAt_line_real hw 0 A 3 (Fin.cons A (Fin.cons A ![E])) (hin s hs)
  have p₂ : Fin.cons A ![E] = ![E, A] ∘ finRotate 2 := by funext i; fin_cases i <;> rfl
  have p₃ : Fin.cons A (Fin.cons A ![E]) = ![E, A, A] ∘ finRotate 3 := by
    funext i; fin_cases i <;> rfl
  have p₄ : Fin.cons A (Fin.cons A (Fin.cons A ![E])) = ![E, A, A, A] ∘ finRotate 4 := by
    funext i; fin_cases i <;> rfl
  have ht := taylor_three_real d₀ d₁ d₂ (fun s hs ↦ by
    rw [p₄, rot _ (hin s hs), zero_add]
    exact hK s hs)
  have hz : (0 : X) ∈ ball 0 (2 * r) := mem_ball_self (by positivity)
  simp only [Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, zero_add,
    iteratedFDeriv_one_apply, h₀, zero_apply, sub_zero] at ht
  rw [p₃, p₂, rot _ hz, rot _ hz] at ht
  exact ht

/-! ### The staircase and the nonlinear correction -/

/-- All bonds over the extended rectangle lie in the cube. Its extension can cost one
unit and the forward end of a bond one further unit. The case `s = R` gives `ext_inCube`
of `NC4a` (Core `lem:near-cancellation`, Step 4). -/
theorem cell_ext_inCube {s : ℝ} (hs : s + 2 ≤ 4 * R) (hy : lpt y ∈ cube q s)
    {n z : Z4} {ν : Fin 4} (hc : InCube q (4 * R) (y + n, ν)) (hz : Ext y n z) :
    InCube q (4 * R) (z, ν) := by
  have key (i : Fin 4) (d : ℝ) (hd : d ∈ Icc (0 : ℝ) 1)
      (hc' : |(y i : ℝ) + n i + d - q i| ≤ 4 * R) :
      |(z i : ℝ) + d - q i| ≤ 4 * R := by
    have h₁ := abs_le.mp (hy i)
    rw [lpt_apply] at h₁
    have hz' : min (y i : ℝ) ((y i : ℝ) + n i) ≤ z i ∧
        (z i : ℝ) ≤ max ((y i : ℝ) + 1) ((y i : ℝ) + n i) := by
      exact_mod_cast hz i
    rw [abs_le] at hc' ⊢
    constructor
    · rcases min_le_iff.mp hz'.1 with h | h <;> linarith [hd.1]
    · rcases le_max_iff.mp hz'.2 with h | h <;> linarith [hd.2]
  constructor
  · intro i
    simpa using key i 0 (by simp) (by simpa using hc.1 i)
  · intro i
    simpa using key i (ev ν i) (by rw [ev_apply]; split <;> norm_num)
      (by simpa using hc.2 i)

/-- The staircase bounds the change and the affine remainder for any base point
with two units of margin. At `s = R` the second bound gives `delta_ell_bound` in `NC4a`
(Core `lem:near-cancellation`, Step 4). -/
theorem cell_staircase {s : ℝ} (hs : s + 2 ≤ 4 * R) (hy : lpt y ∈ cube q s)
    {n : Z4} {ν : Fin 4} (hc : InCube q (4 * R) (y + n, ν))
    (ha : DataBounds Γ h α β B) (hp : 0 ≤ h ^ (2 + β) * α) :
    ‖Bz Γ B (y + n) ν - Bz Γ B y ν‖ ≤ n1 n * (h ^ 2 * α) ∧
    ‖Bz Γ B (y + n) ν - Bz Γ B y ν - ellSum Γ B ν y n‖ ≤ n1 n ^ 2 * (h ^ (2 + β) * α) := by
  have inside := fun {z} (hz : Ext y n z) ↦ cell_ext_inCube hs hy hc hz
  constructor
  · simpa only [nn_cast] using staircase (fun z ↦ Bz Γ B z ν) (nn n) y n rfl
      (fun z j hz hj ↦ ha.diff1 z ν j (inside (rect_ext hz)) (inside (rect_ext hj)))
  have step (w i) (hw : Rect 0 n w) (hi : Rect 0 n (w + ev i)) :
      ‖Dk Γ B ν i (y + w) - Dk Γ B ν i y‖ ≤ n1 n * (h ^ (2 + β) * α) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rect_n1_le hw) hp)
    rw [← nn_cast]
    refine staircase (Dk Γ B ν i) _ y w rfl fun z j hz hj ↦ ?_
    have e := ha.diff2 z ν i j (inside (rect_ext (rect_mono hw hz)))
      (inside (ext_shift hw hi hz)) (inside (rect_ext (rect_mono hw hj)))
      (by rw [add_right_comm]; exact inside (ext_shift2 hw hi hz hj))
    refine le_trans (le_of_eq (congrArg norm ?_)) e
    unfold Dk
    rw [add_right_comm z (ev j)]
    abel
  have hs := staircase (fun w ↦ Bz Γ B (y + w) ν - ellSum Γ B ν y w)
    (a := n1 n * (h ^ (2 + β) * α)) (nn n) 0 n rfl fun w i hw hi ↦ by
      refine le_trans (le_of_eq (congrArg norm ?_)) (step w i hw hi)
      rw [ellSum_step, ← add_assoc]
      unfold Dk
      abel
  rw [sub_right_comm, sq, mul_assoc]
  simpa [nn_cast, show ellSum Γ B ν y 0 = 0 by simp [ellSum]] using hs

private theorem cell_phi_linear {Y w : Mat} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 4096)
    (hy : ‖Y‖ ≤ a) (hw : ‖w‖ ≤ 3 * a) :
    ∃ d : Mat →L[ℂ] Mat, ∀ L : Mat, ‖L‖ ≤ 1 / 128 →
      ‖d L‖ ≤ 8192 * a * ‖L‖ ∧
      ‖Phi Y L w - Phi Y 0 w - d L‖ ≤ 2 ^ 20 * a * ‖L‖ ^ 2 := by
  let F := fun L ↦ Phi Y L w
  have hY : ‖Y‖ ≤ 1 / 1024 := by linarith
  have hF : AnalyticOnNhd ℂ F (ball 0 (1 / 32)) := fun L hL ↦
    (Phi_analyticAt hY (mem_ball_zero_iff.mp hL) (by linarith : ‖w‖ < 1 / 32)).comp
      (f := fun z : Mat ↦ (z, w)) (analyticAt_id.prod analyticAt_const)
  have hb (L : Mat) (hL : ‖L‖ ≤ 1 / 64) : ‖F L‖ ≤ 128 * a := by
    have e := Phi_lip hY hL (w := 0) (by simp) (by linarith : ‖w‖ ≤ 1 / 1024)
    rw [sub_zero] at e
    refine (norm_le_insert' _ (Phi Y L 0)).trans ((add_le_add (Phi_zero_bound hY hL) e).trans ?_)
    have b := mul_le_mul (add_le_add hL hY) hw (norm_nonneg _) (by norm_num)
    linarith only [b, mul_le_mul hL hy (norm_nonneg _) (by norm_num), ha]
  refine ⟨fderiv ℂ F 0, fun L hL ↦ ?_⟩
  have u := cauchy_coeff (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num) hF hb 1 L
  have v := taylor_remainder (by norm_num : (0 : ℝ) < 1 / 64) (by norm_num) hF hb 2
    (x := L) (hL.trans (by norm_num))
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, ← sub_sub] at u v
  exact ⟨u.trans_eq (by ring), v.trans_eq (by ring)⟩

private theorem cell_gauge_value (hR : 4 ≤ R) (hy : lpt y ∈ cube q (2 * R))
    (hB : DataBounds Γ h α β B) (hs : 2 ^ 12 * R * h * α ≤ 1) (ha : 0 ≤ h * α)
    {A : V hG Ed} (hA : DataBounds Γ h (2 * α) β A)
    {n : Z4} {ν : Fin 4} (hc : InCube q (4 * R) (y + n, ν)) :
    Bz Γ (gaugeMap Γ (lamB Γ B y) A) (y + n) ν =
      Bz Γ A (y + n) ν - Bz Γ B y ν +
        Phi (Bz Γ B y ν) (Lsum (Bz Γ B y) n) (Bz Γ A (y + n) ν - Bz Γ B y ν) := by
  let c : BondQ q R := ⟨(y + n, ν), hc⟩
  have hl (w) (hw : w ∈ cube q (4 * R)) : ‖(lamB Γ B y w : Mat)‖ ≤ 1 / 64 :=
    (norm_lamB_le_of_mem_cube (by positivity) (by positivity) hB ha hy hw).trans (by linarith)
  have sm : GaugeSmall (lamB Γ B y (Γ.src (Γ.bond c)) : Mat) (A (Γ.bond c))
      (lamB Γ B y (Γ.tgt (Γ.bond c))) := by
    rw [Γ.src_bond, Γ.tgt_bond]
    exact ⟨hl _ hc.1, (data_norm_le Γ hA (by linarith) _).trans
      (by linarith [mul_le_mul_of_nonneg_right hR ha]), hl _ hc.2⟩
  have e : (lamB Γ B y (Γ.tgt (Γ.bond c)) : Mat) =
      (lamB Γ B y (Γ.src (Γ.bond c)) : Mat) + Bz Γ B y ν :=
    sub_eq_iff_eq_add'.mp (dl_bond Γ B y c)
  rw [Bz_of_inCube Γ _ hc, Bz_of_inCube Γ A hc, gaugeMap_coe Γ _ A (Γ.bond c) sm,
    e, Γ.src_bond]
  change psi (psi (lamB Γ B y (lpt (y + n)) : Mat) _) (-((lamB Γ B y (lpt (y + n)) : Mat) +
    Bz Γ B y ν)) = _
  rw [lamB_shift, Phi, rfun, add_sub_cancel]
  abel

private theorem cell_phi_error {Y L w w' : Mat} {m : ℝ}
    (hh : 0 < h) (ha : 0 < α) (ha₁ : α ≤ 1) (hm : 0 ≤ m)
    (hY : ‖Y‖ ≤ h * α) (hs : h * α ≤ 1 / 4096) (hw : ‖w‖ ≤ 3 * (h * α))
    (hw' : ‖w'‖ ≤ 3 * (h * α)) (hl : ‖L‖ ≤ m * (h * α)) (hl' : ‖L‖ ≤ 1 / 128)
    (hd : ‖w' - w‖ ≤ m * (h ^ 2 * (2 * α))) {u : Mat}
    (hu : ‖Phi Y L w - Phi Y 0 w - u‖ ≤ 2 ^ 20 * (h * α) * ‖L‖ ^ 2) :
    ‖Phi Y L w' - Phi Y 0 w - u‖ ≤ 2 ^ 21 * (1 + m) ^ 2 * h ^ 3 * α := by
  have e := Phi_lip (hY.trans (by linarith)) (hl'.trans (by norm_num))
    (hw.trans (by linarith)) (hw'.trans (by linarith))
  have b₁ : 1536 * (‖L‖ + ‖Y‖) * ‖w' - w‖ ≤
      1536 * ((1 + m) * h) * ((1 + m) * (h ^ 2 * (2 * α))) := by
    have := mul_le_of_le_one_right hh.le ha₁
    have b : ‖L‖ + ‖Y‖ ≤ (1 + m) * h := by
      linarith [mul_le_mul_of_nonneg_left this hm]
    gcongr
    exact hd.trans (by gcongr; linarith)
  have b₂ : 2 ^ 20 * (h * α) * ‖L‖ ^ 2 ≤ 2 ^ 20 * (h * α) * ((1 + m) * h) ^ 2 := by
    have : ‖L‖ ≤ (1 + m) * h :=
      hl.trans (mul_le_mul (by linarith) (mul_le_of_le_one_right hh.le ha₁)
        (by positivity) (by positivity))
    gcongr
  rw [show Phi Y L w' - Phi Y 0 w - u =
    (Phi Y L w' - Phi Y L w) + (Phi Y L w - Phi Y 0 w - u) by abel]
  refine (norm_add_le _ _).trans ((add_le_add (e.trans b₁) (hu.trans b₂)).trans ?_)
  linarith only [show 0 ≤ (1 + m) ^ 2 * h ^ 3 * α by positivity]

/-- The constant term of the transformed field at the chosen vertex is zero
(Supplement `lem:cell-cancellation`, Step 4). -/
theorem cellGauge_base_eq_zero (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hd : CellData Γ h α α' β B δB) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) (ν : Fin 4) :
    Bz Γ (gaugeMap Γ (lamB Γ B y) B) y ν = 0 := by
  have ha : DataBounds Γ h (2 * α) β B := by
    simpa using hd.dataBounds_add_smul (t := 0) (by simpa using hn.α_pos.le) hn.h_pos
  by_cases hc : InCube q (4 * R) (y, ν)
  · have e := cell_gauge_value hn.four_le_R hy hd.data (hs.trans hn.r_le)
      (mul_pos hn.h_pos hn.α_pos).le ha (n := 0) (ν := ν) (by simpa using hc)
    have hY := Bz_norm Γ hd.data (mul_pos hn.h_pos hn.α_pos).le y ν
    have h₀ : ‖Bz Γ B y ν‖ ≤ 1 / 1024 := by
      linarith [hs.trans hn.r_le, mul_le_mul_of_nonneg_right hn.four_le_R
        (mul_pos hn.h_pos hn.α_pos).le, mul_pos hn.h_pos hn.α_pos]
    have b := Phi_zero_bound h₀ (L := 0) (by simp)
    simpa [Lsum, norm_le_zero_iff.mp (b.trans (by simp))] using e
  · exact Bz_of_not Γ _ hc

/-- The change in the first difference under the gauge is linear in the gauge
variable up to a quadratic spatial error (Supplement `lem:cell-cancellation`, Step 4). -/
private theorem cellGauge_sub_sub_le (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hB : DataBounds Γ h α β B) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) {A : V hG Ed} (ha : DataBounds Γ h (2 * α) β A)
    (ν : Fin 4) :
    ∃ d : Mat →L[ℂ] Mat, ∀ k : Z4, InCube q (4 * R) (y + k, ν) →
      ‖Bz Γ (cellGauge Γ B y A) (y + k) ν - Bz Γ (cellGauge Γ B y A) y ν -
        (Bz Γ A (y + k) ν - Bz Γ A y ν) - d (Lsum (Bz Γ B y) k)‖ ≤
        2 ^ 21 * (1 + n1 k) ^ 2 * h ^ 3 * α ∧
      ‖d (Lsum (Bz Γ B y) k)‖ ≤ 8192 * (h * α) * (n1 k * h) := by
  have hR := hn.four_le_R
  have hh := hn.h_pos
  have hα := hn.α_pos
  have hs' := hs.trans hn.r_le
  have hsmall : h * α ≤ 1 / 4096 := by
    linarith [mul_le_mul_of_nonneg_right hR (mul_pos hh hα).le, mul_pos hh hα]
  have hY := Bz_norm Γ hB (by positivity) y
  let w := fun z ↦ Bz Γ A z ν - Bz Γ B y ν
  have bw (z) : ‖w z‖ ≤ 3 * (h * α) :=
    (norm_sub_le _ _).trans (by linarith [Bz_norm Γ ha (by positivity) z ν, hY ν])
  obtain ⟨d, hd⟩ := cell_phi_linear (by positivity) hsmall (hY ν) (bw y)
  refine ⟨d, fun k hk ↦ ?_⟩
  have hr : 2 * R + 2 ≤ 4 * R := by linarith
  have hbase := cell_ext_inCube hr hy hk (z := y) (by intro i; constructor <;> omega)
  have val := fun {n} (hc : InCube q (4 * R) (y + n, ν)) ↦
    cell_gauge_value hR hy hB hs' (by positivity) ha hc
  have v₀ := val (n := 0) (by simpa using hbase)
  simp only [add_zero, show Lsum (Bz Γ B y) 0 = 0 by simp [Lsum]] at v₀
  have hl := Lsum_norm hY k
  have hl' : ‖Lsum (Bz Γ B y) k‖ ≤ 1 / 128 := by
    rw [← lamB_shift]
    exact (norm_lamB_le_of_mem_cube (by positivity) (by positivity) hB
      (by positivity) hy hk.1).trans (by linarith)
  have hΔ : ‖w (y + k) - w y‖ ≤ n1 k * (h ^ 2 * (2 * α)) := by
    simp only [w, sub_sub_sub_cancel_right]
    exact (cell_staircase hr hy hk ha (by positivity)).1
  have e := cell_phi_error hh hα hn.α_le (n1_nonneg k) (hY ν) hsmall
    (bw y) (bw (y + k)) hl hl' hΔ (hd _ hl').2
  refine ⟨?_, (hd _ hl').1.trans (by
    gcongr
    exact hl.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hh.le hn.α_le)
      (n1_nonneg k)))⟩
  refine le_trans (le_of_eq (congrArg norm ?_)) e
  unfold w
  rw [cellGauge_apply, val hk, v₀]
  abel

/-- Affine interpolation in the fixed gauge on the entire data disc
(Supplement `lem:cell-cancellation`, Step 4). -/
theorem cellData_affine_add_remainder (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hB : DataBounds Γ h α β B) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) {A : V hG Ed} (ha : DataBounds Γ h (2 * α) β A)
    {n : Z4} {ν : Fin 4} (hc : InCube q (4 * R) (y + n, ν)) :
    ‖Bz Γ (gaugeMap Γ (lamB Γ B y) A) (y + n) ν -
      Bz Γ (gaugeMap Γ (lamB Γ B y) A) y ν -
      ellSum Γ (gaugeMap Γ (lamB Γ B y) A) ν y n‖ ≤
        2 ^ 24 * (1 + n1 n) ^ 2 * h ^ (2 + β) * α ∧
    ‖Bz Γ (gaugeMap Γ (lamB Γ B y) A) (y + n) ν -
      Bz Γ (gaugeMap Γ (lamB Γ B y) A) y ν‖ ≤ 2 ^ 24 * (1 + n1 n) ^ 2 * h ^ 2 * α := by
  have hh := hn.h_pos
  have hα := hn.α_pos
  have h₁ : h ≤ 1 := hn.h_le.trans (by norm_num)
  have hr : 2 * R + 2 ≤ 4 * R := by linarith [hn.four_le_R]
  let Z := cellGauge Γ B y A
  obtain ⟨d, step⟩ := cellGauge_sub_sub_le hn hB hs hy ha ν
  -- Replace that derivative by values at the four unit steps, keeping the same order.
  have hu (i) : ‖Dk Γ Z ν i y - Dk Γ A ν i y - d (Bz Γ B y i)‖ ≤
      2 ^ 23 * h ^ 3 * α := by
    have hi := cell_ext_inCube hr hy hc (z := y + ev i) (by
      intro j
      simp only [Pi.add_apply, ev_apply]
      split <;> constructor <;> omega)
    have e := (step _ hi).1
    rw [← lamB_shift, lamB_xe, show n1 (ev i) = 1 by simp [n1, ev_apply, apply_ite abs]] at e
    exact e.trans_eq (by ring)
  have hsum := Lsum_norm hu n
  simp only [Lsum, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum] at hsum
  change ‖ellSum Γ Z ν y n - ellSum Γ A ν y n - d (Lsum (Bz Γ B y) n)‖ ≤ _ at hsum
  obtain ⟨u, v⟩ := step n hc
  obtain ⟨a, b⟩ := cell_staircase hr hy hc ha (by positivity)
  have hm := n1_nonneg n
  have H : 0 ≤ h ^ (2 + β) * α := by positivity
  have H₃ := mul_le_mul_of_nonneg_right (h_cube_le hh h₁ hn.β_le) hα.le
  constructor
  · let X := Bz Γ Z (y + n) ν - Bz Γ Z y ν
    let Y := Bz Γ A (y + n) ν - Bz Γ A y ν
    let L := d (Lsum (Bz Γ B y) n)
    change ‖X - ellSum Γ Z ν y n‖ ≤ _
    rw [show X - ellSum Γ Z ν y n = (X - Y - L) -
      (ellSum Γ Z ν y n - ellSum Γ A ν y n - L) + (Y - ellSum Γ A ν y n) by abel]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add u hsum)) b).trans ?_)
    linarith only [mul_le_mul_of_nonneg_left H₃ (sq_nonneg (1 + n1 n)),
      H, mul_nonneg hm H, mul_nonneg (sq_nonneg (n1 n)) H,
      mul_le_mul_of_nonneg_left H₃ hm]
  · refine (norm_le_insert' _ _).trans ((add_le_add a ((norm_le_insert' _ _).trans
      (add_le_add v u))).trans ?_)
    have hz : 0 ≤ h ^ 2 * α := by positivity
    linarith only [hz, mul_nonneg hm hz, mul_nonneg (sq_nonneg (n1 n)) hz,
      mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (1 + n1 n) ^ 2 * h ^ 2 * α)]

/-- The variation of the affine interpolation error (Supplement
`lem:cell-cancellation`, Step 4). -/
theorem cellIncrement_affine_add_remainder [Finite Ed]
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β)
    (hd : CellData Γ h α α' β B δB) (hs : 2 ^ 12 * R * h * α ≤ r)
    (hy : lpt y ∈ cube q (2 * R)) {E : V hG Ed}
    (he : HasDerivAt (fun t : ℂ ↦ gaugeMap Γ (lamB Γ B y) (B + t • δB)) E 0)
    {n : Z4} {ν : Fin 4} (hc : InCube q (4 * R) (y + n, ν)) :
    ‖Bz Γ E (y + n) ν - Bz Γ E y ν - ellSum Γ E ν y n‖ ≤
      2 ^ 24 * (1 + n1 n) ^ 2 * h ^ (2 + β) * α' ∧
    ‖Bz Γ E (y + n) ν - Bz Γ E y ν‖ ≤ 2 ^ 24 * (1 + n1 n) ^ 2 * h ^ 2 * α' := by
  let := Fintype.ofFinite Ed
  have hR := hn.four_le_R
  have hh := hn.h_pos
  have ha := hn.α_pos
  have ha' := hn.α'_pos
  have hs' := hs.trans hn.r_le
  let f := fun t : ℂ ↦ gaugeMap Γ (lamB Γ B y) (B + t • δB)
  have disc (t : ℂ) (ht : t ∈ ball 0 (α / α')) :=
    hd.dataBounds_add_smul ((le_div_iff₀ ha').mp (mem_ball_zero_iff.mp ht).le) hh
  have hf (t : ℂ) (ht : t ∈ ball 0 (α / α')) : DifferentiableAt ℂ f t := by
    have hl (w) (hw : w ∈ cube q (8 * R)) : ‖(lamB Γ B y w : Mat)‖ ≤ 1 / 64 :=
      (norm_lamB_le_of_mem_cube (by positivity) (by positivity) hd.data
        (by positivity) hy hw).trans (by linarith)
    have hb : ‖B + t • δB‖ < 1 / 64 :=
      ((disc t ht).norm_le (by positivity)).trans_lt
        (by linarith [mul_le_mul_of_nonneg_right hR (mul_pos hh ha).le, mul_pos hh ha])
    exact (differentiableAt_gaugeMap (Γ := Γ) hl hb).comp t
      (f := fun t : ℂ ↦ B + t • δB) (by fun_prop)
  have cauchy (F : V hG Ed → Mat) (K : ℝ)
      (hF : ∀ {t X}, HasDerivAt f X t → HasDerivAt (fun z ↦ F (f z)) (F X) t)
      (hb : ∀ t ∈ ball (0 : ℂ) (α / α'), ‖F (f t)‖ ≤ K * α) : ‖F E‖ ≤ K * α' := by
    rw [← (hF he).deriv]
    refine (CauchyBanach.norm_deriv_le_of_ball (by positivity)
      (fun t ht ↦ (hF (hf t ht).hasDerivAt).differentiableAt.differentiableWithinAt)
      hb).trans_eq ?_
    field_simp
  have bz {t X} (hx : HasDerivAt f X t) (z : Z4) :
      HasDerivAt (fun u ↦ Bz Γ (f u) z ν) (Bz Γ X z ν) t := by
    unfold Bz
    split
    · exact (gc hG).subtypeL.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mp hx _)
    · exact hasDerivAt_const _ _
  have b := fun t ht ↦ cellData_affine_add_remainder hn hd.data hs hy (disc t ht) hc
  refine ⟨cauchy (fun A ↦ Bz Γ A (y + n) ν - Bz Γ A y ν - ellSum Γ A ν y n) _
    (fun hx ↦ ?_) (fun t ht ↦ (b t ht).1), cauchy (fun A ↦ Bz Γ A (y + n) ν - Bz Γ A y ν)
      _ (fun hx ↦ (bz hx _).sub (bz hx _)) (fun t ht ↦ (b t ht).2)⟩
  refine ((bz hx _).sub (bz hx _)).sub ?_
  exact HasDerivAt.fun_sum fun i _ ↦
    ((bz hx (y + ev i)).sub (bz hx y)).const_smul (n i : ℂ)

end CoreLean.RetainedNear

end
