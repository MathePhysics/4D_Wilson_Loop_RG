module

public import CoreLean.WilsonLoop.Core.BoxRemainderExtension
public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.UntreatedRegular
public import CoreLean.WilsonLoop.Core.WilsonComplexSmall
public import CoreLean.WilsonLoop.Core.WilsonPartRealSmall
public import CoreLean.WilsonLoop.Proof.WilsonTailComplexRuns

/-!
# The stages, box and Wilson part at two pairs

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (1), with `prop:component-integral-complex`(i).
The measure of the old fields carries the Jacobians and the weights, as in
`CoreTerm.lumpedValue`. Only the gauge action of (K6) varies in the exponent.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo Blocks Cubes CubeGrid Label

namespace LumpedOscillation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}

/-- The change of (K6) at fixed stage coordinates, by `cor:label-data-orders`(iii).
The normalising factors cancel before the sum over stages. -/
theorem norm_stageGaugeLog_sub_le {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L}
    {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → ComplexData N C.toScales}
    {R ρ : ℝ} {b : ℕ → ℝ} {s : StepNumbers} {D : ThresholdData} {N₀ : ℕ}
    (hs : s.IsAdmissible D C) (hγ : D.stageLogThreshold ≤ logInv D.γ)
    (hk : s.IsDepth D C n N₀ P.depth) (hg : ∀ j, P.oldOrder n ≤ j → j < n → 𝔫.g j = s.g j)
    (hR : 0 < R) (hb : ∀ m < P.depth, b m ≤ blockTransportRadius C.L / 16)
    (hA : ∀ m hm, ‖B.toForms m hm‖ ≤ s.δ' D (P.oldOrder n + m))
    (hδ : ∀ j, P.oldOrder n ≤ j → j < n → s.δ' D j ≤ blockTransportRadius C.L / 256)
    (hstage : ∀ m : Fin P.depth, hX.IsBoundedAnalyticStageFamily hL 𝔫 Z B W R (b m) m)
    {u : E} (hu : ‖u‖ ≤ ρ) (hρ : ρ ≤ R / 4) (ε : ℕ → ℝ) :
    ‖hX.stageGaugeLog hL 𝔫 Z B ε (W u) - hX.stageGaugeLog hL 𝔫 Z B ε (W 0)‖ ≤
      24 * (8 / blockTransportRadius C.L) ^ 2 * (C.L : ℝ) ^ 4 *
        (100 * (C.L * C.M * C.R n : ℝ)) ^ 4 * P.depth *
        ((s.g n ^ 2)⁻¹ * s.δ' D n ^ 2) * ρ / R := by
  let V := (100 * (C.L * C.M * C.R n : ℝ)) ^ 4
  let t := (s.g n ^ 2)⁻¹ * s.δ' D n ^ 2
  let K := 24 * (8 / blockTransportRadius C.L) ^ 2 * (C.L : ℝ) ^ 4
  have hρ₀ := (norm_nonneg _).trans hu
  rw [IsSmallOld.stageGaugeLog, IsSmallOld.stageGaugeLog, neg_sub_neg, norm_sub_rev, ← sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ ↦ K * V * t * ρ / R) ?_).trans ?_
  · intro m _
    rw [add_sub_add_right_eq_sub]
    have hm := hX.isActive.oldOrder_add_lt m.2
    have hlo : P.oldOrder n ≤ P.oldOrder n + m := Nat.le_add_right ..
    obtain ⟨hr, hscale⟩ := hs.stage_bounds (by omega) hγ ℓ.ord_le hk hlo hm
    rw [← hg _ hlo hm] at hscale
    have hp : (#(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) : ℝ) ≤ V := by
      have hc : (100 * (C.M * C.R (P.oldOrder n + m))) ^ 4 ≤
          (100 * (C.L * C.M * C.R n)) ^ 4 := by
        rw [mul_comm C.L C.M, mul_assoc C.M]
        gcongr
      unfold V
      exact_mod_cast (hX.card_stageGaugePoints_le hlo hm).trans hc
    refine ((hstage m).norm_pairStageGaugeAction_sub_le hR (hb m m.2) (hA m hm)
      (hδ _ hlo hm) hu hρ).trans ?_
    rw [mul_assoc _ ((𝔫.g _ ^ 2)⁻¹) (_ ^ 2)]
    calc
      _ ≤ 4 * (8 / blockTransportRadius C.L) ^ 2 * V * (C.L : ℝ) ^ 4 *
          (6 * t) * ρ / R := by unfold t; gcongr
      _ = _ := by unfold K; ring
  · rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
    unfold K V t
    exact le_of_eq (by ring)

omit [NeZero N] in
/-- The extension in `prop:box-denominator` controls the change of (K7),
including when the second pair is given by its real field. -/
theorem norm_boxRemainder_sub_le {r c s : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {R : SignedPerm (Fin 4)} {D : Set (PairOn N ((C.pi n ℓ.ord_le).unionSites X))}
    {I : (bondsIn ((C.pi n ℓ.ord_le).unionSites X) → (Matrix (Fin N) (Fin N) ℂ)ˣ) → ℂ}
    (hI : ℓ.IsBoxRemainderExtension P X 𝔫 R s hr hG D c I)
    {q q₀ : PairOn N ((C.pi n ℓ.ord_le).unionSites X)} (hq : q ∈ D) (hq₀ : q₀ ∈ D)
    {U : GField G C.size} (hU : ∀ b, q₀.U b = U b.1.1 b.1.2) :
    ‖I q.U - (ℓ.boxRemainder P X 𝔫 R s hG (fieldAverage C.toScales hr n ℓ.ord_le U) : ℂ)‖ ≤
      2 * c := by
  rw [← hI.eq_boxRemainder _ hq₀ U hU, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hI.norm_le _ hq) (hI.norm_le _ hq₀))

/-- The change of the full Wilson part in (K4). The local estimate is that of
`prop:wilson-local-complex` at the two configurations of the label and the box.
The pairs in the tail estimate share the gauge field of their base. -/
theorem norm_wilsonPart_sub_le {S : ParameterSystem} {l : Label S.toCubeSystem n}
    {𝒳 : Finset (Finset (S.pi n l.ord_le).Idx)} {h𝒳 : l.AreSmallOld P.toOperationParams 𝒳}
    {hL : 28 ≤ S.L} {a : StageNumbers S.toCubeSystem G}
    {R : Finset (S.pi n l.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {X : Finset (S.pi n l.ord_le).Idx} {hX : X ∈ 𝒳}
    {Z : l.BodyCentre P.toOperationParams G a.cubeTest.hG}
    {f : Finset (S.pi n l.ord_le).Idx → ComponentFields S.toCubeSystem n P.toOperationParams G}
    {Y : Finset (Site S.size)} {U : SupportField G Y} {C₀ δ C₂₄ Kc β rd η ε : ℝ}
    (ht : h𝒳.HasWilsonTailAtComplexPairs hL a R s hX Z f U C₀ δ C₂₄ Kc β rd η)
    {φ : ℕ → Site S.size → ℝ} (hφ : l.AreCutoffs φ)
    {q₀ q : PairOn N Y} {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size}
    (h₀ : h𝒳.IsWilsonPairOver hL a R s X Z f U S.α₀ S.α₁ q₀ H₁ H₂ H₃)
    (h : h𝒳.IsWilsonPairOver hL a R s X Z f U S.α₀ S.α₁ q H₁' H₂' H₃')
    (hloc : ‖l.localWilsonPartInner X a.g φ (h𝒳.labelConfig hL a R s hX Z q.toConfig f)
        (Z.boxConfig a R s X q.toConfig) -
      l.localWilsonPartInner X a.g φ (h𝒳.labelConfig hL a R s hX Z q₀.toConfig f)
        (Z.boxConfig a R s X q₀.toConfig)‖ ≤ ε) :
    ‖h𝒳.wilsonPart hL a R s X φ Z q.toConfig f H₁' H₂' H₃' -
      h𝒳.wilsonPart hL a R s X φ Z q₀.toConfig f H₁ H₂ H₃‖ ≤ ε + η := by
  have ht' := (ht.2 hφ h₀ h).trans ht.1
  rw [AreSmallOld.wilsonTail, AreSmallOld.wilsonTail, sub_sub_sub_comm] at ht'
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ht' hloc).trans_eq (add_comm _ _))

/-- The gauge action estimate tends to zero for the ratio of radii in
`prop:component-integral-complex`(i). The constants `K` and `H` are independent
of the lattice, order, depth and reference coupling. -/
theorem forSmall_stage_change (D : ThresholdData) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {K H η : ℝ} (hK : 0 ≤ K) (hH : 0 ≤ H) (hη : 0 < η) :
    ForSmall D fun s C => C.L = L → C.M = M → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ ρ R : ℝ, 0 < R → ρ / R ≤ H * Real.sqrt (s.ĝ n) * logInv (s.ĝ n) ^ D.q₁ →
      K * (100 * (C.L * C.M * C.R n : ℝ)) ^ 4 * d *
        ((s.g n ^ 2)⁻¹ * s.δ' D n ^ 2) * ρ / R ≤ η := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let V := (100 * (L * M * L : ℝ)) ^ 4
  have hv : 0 ≤ V := by unfold V; positivity
  have h₁ := AdmissibleConstants.eventually_rpow_mul_sqrt_le
    (D.r * 4 + 1 + D.p₁ * 2 + D.q₁) (A := K * V * D.A₁ ^ 2 * H) (by positivity) hη
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_forall_ref h₁, a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ hsmall hdepth hone S ĝ hs hg hSL hM n hn N₀ d hd ρ R hR hratio
  have hx := hone hs hg n hn
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ : 0 < x := one_pos.trans_le hx
  have he : d = S.depth a ĝ n := by
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 hx₀
    obtain ⟨h₀, j, hj, rfl⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    rw [heq, h₀.unique h₁, hj.unique hk]
  have hd' := hdepth hs hg hSL n hn
  rw [← he, one_mul, Real.rpow_one] at hd'
  have hr := hs.R_le_mul_log_rpow hn (Real.one_le_rpow hx (zero_le_two.trans a.two_le_r))
  rw [hSL] at hr
  have hsq : ((S.stepNumbers ĝ).g n ^ 2)⁻¹ * (S.stepNumbers ĝ).δ' D n ^ 2 ≤
      D.A₁ ^ 2 * (x ^ D.p₁) ^ 2 := by
    have hpos := hs.ref_pos hn
    have hpos' := hs.coupling_pos hn
    have hle := hs.ref_le_coupling n hn
    have ha := D.A₁_pos
    rw [StepNumbers.δ', ParameterSystem.stepNumbers_ĝ, ParameterSystem.stepNumbers_g,
      logInv_eq_log_zpow, inv_mul_le_iff₀ (by positivity)]
    calc
      _ ≤ (D.A₁ * S.coupling n * x ^ D.p₁) ^ 2 := by gcongr
      _ = _ := by ring
  have hvol : (100 * (S.L * S.M * S.R n : ℝ)) ^ 4 ≤ V * (x ^ D.r) ^ 4 := by
    rw [hSL,hM]
    calc
      _ ≤ (100 * (L * M * (L * x ^ D.r) : ℝ)) ^ 4 := by gcongr; exact hr
      _ = _ := by unfold V; ring
  rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow] at hratio
  rw [mul_div_assoc]
  refine le_trans (b := K * (V * (x ^ D.r) ^ 4) * x *
    (D.A₁ ^ 2 * (x ^ D.p₁) ^ 2) * (H * Real.sqrt (ĝ n) * x ^ D.q₁)) ?_ ?_
  · refine (mul_le_mul_of_nonneg_left hratio (by positivity)).trans ?_
    gcongr
  · refine le_trans (le_of_eq ?_) (hsmall hs hg n hn)
    rw [Real.rpow_add hx₀ _ D.q₁, Real.rpow_add hx₀ _ (D.p₁ * 2),
      Real.rpow_add_one hx₀.ne', Real.rpow_mul hx₀.le D.r, Real.rpow_mul hx₀.le D.p₁,
      Real.rpow_ofNat, Real.rpow_two]
    unfold x
    ring

end LumpedOscillation

end CoreLean.WilsonLoop

end
