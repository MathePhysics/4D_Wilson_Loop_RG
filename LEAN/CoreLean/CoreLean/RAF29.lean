module

public import CoreLean.UnitFormTerms
public import CoreLean.UnitFormLocal
public import CoreLean.RAF24
public import CoreLean.RAF25
public import CoreLean.RAF28
public import CoreLean.SupportActionDifference
public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedSupportAxialLocality

@[expose] public section

/-! # `prop:action-fluctuation`, RAF29: the critical configuration at one moved field, on a support

Proof of `prop:action-fluctuation`, *the minimiser* and *the last statement*, at one field `B'` with values in `𝔤`. The
configuration `U` is regular on a support `W` which contains the Dirichlet domain. The constraint field of the moved
data is `𝔟 = ΛB'` (RAF28), and `X = (e^{ia₀𝓗(𝔟)}U)^{u_*}` of `lem:nearby-critical` has the moved data, is critical, and is
regular on `W`. If the averages of the order `n + 1` do not change, `X` lies in the fibre of the new sequence (RAF24) and
in its regular set (RAF25), so that the minimality of `U` on `W` gives `Re A(U) ≤ Re A(X) = Re A(e^{ia₀𝓗(𝔟)}U)`
(`lem:action`(ii)).
* `movedData_off_retained`, `constraintRowL_norm_le`, `exists_moved_configuration`, `action_le_of_moved`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational RetainedAxialRepresentative
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A bond of the scale `n` with an end in `Ω_{n+1}` is retained** in a wide domain. -/
theorem bond_mem_retained (S : SeqDom) {n : ℕ} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {Ω : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide Ω) (c : LBond (oldSeq S n)) (hcn : c.scale = n)
    (h : levelPoint S n (crd S n c.val.2.1) ∈ S.Ω (n + 1) ∨
      levelPoint S n (crd S n c.val.2.1 + unit _ c.val.2.2) ∈ S.Ω (n + 1)) :
    c ∈ retainedLayerBonds (oldSeq S n) Ω := by
  by_cases h0 : 0 < c.scale
  · exact retained_of_scale_pos (oldSeq S n) Ω hRM (retained_nested_wide_margin (S := oldSeq S n) Ω
      (WalkFamilies.isWide_oldSeq n hWide)) c h0
  have hn0 : n = 0 := by omega
  have hk : n ≤ S.k := by omega
  -- the statement at the first end `y` of the bond
  have key : ∀ (y : Tor (ellT S.L S.mT)) (μ : Fin 4), y ∈ S.TL n → (levelPoint S n (crd S n y) ∈ S.Ω (n + 1) ∨
      levelPoint S n (crd S n y + unit _ μ) ∈ S.Ω (n + 1)) → y ∈ Ω ∧ S.bend n y μ ∈ Ω := by
    intro y μ hyT h
    rw [RetainedInteriorStraddling.levelPoint_step S hk, levelPoint_crd S hk hyT, ← SFBounds.bend_eq_step] at h
    have hd : dist y (S.bend n y μ) ≤ 2 * sp S.L S.k 1 := by
      have h1 := S.dist_bend n y μ
      have h2 : sp S.L S.k n ≤ sp S.L S.k 1 := by rw [hn0]; exact S.sp_mono_one
      have h3 := Lattices.sp_pos (k := S.k) S.Lpos 1
      linarith only [h1, h2, h3]
    have hs : ∀ y : Tor (ellT S.L S.mT), dist y y ≤ 2 * sp S.L S.k 1 := fun y => by
      rw [dist_self]; exact mul_nonneg zero_le_two (Lattices.sp_pos S.Lpos 1).le
    have hw := retained_nested_wide_margin Ω hWide
    have hsub : S.Ω (n + 1) ⊆ S.Ω 1 := S.Ω_anti (Nat.le_add_left 1 n)
    rcases h with h | h
    · exact ⟨hw _ (hsub h) _ (hs _), hw _ (hsub h) _ (by rw [dist_comm]; exact hd)⟩
    · exact ⟨hw _ (hsub h) _ hd, hw _ (hsub h) _ (hs _)⟩
  have hcT := c.property.2.1
  rw [show c.val.1 = n from hcn] at hcT
  change c.val.2.1 ∈ Ω ∧ S.bend c.scale c.val.2.1 c.val.2.2 ∈ Ω
  rw [hcn]
  exact key c.val.2.1 c.val.2.2 hcT h

/-- **The moved data are the averages of `U` at the layer bonds which are not in the Dirichlet domain**: a bond of `𝖻(𝒪)`
has an end in `Ω_{n+1}`, and the domain is wide. -/
theorem movedData_off_retained (S : SeqDom) {n : ℕ} (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {Ω : Set (Tor (ellT S.L S.mT))} (hWide : S.IsWide Ω) (U : Config N (SequenceAverages.N0 S))
    (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0)
    (c : LBond (oldSeq S n)) (hc : c ∉ retainedLayerBonds (oldSeq S n) Ω) :
    movedData S n U B' c = layerData (oldSeq S n) U c := by
  rw [movedData, layerData_oldSeq]
  by_cases hlt : c.scale < n
  · rw [oldData_scale_lt S n _ _ c hlt, oldData_scale_lt S n _ _ c hlt]
  have hcn : c.scale = n := le_antisymm (scale_oldSeq_le S c) (not_lt.1 hlt)
  rw [oldData_scale_n S n _ _ c hlt, oldData_scale_n S n _ _ c hlt]
  exact moveC_zero_at _ _ (hB0 _ _ fun h => hc (bond_mem_retained S hRM hWide c hcn h))

/-- **`‖ΛB'‖_{∞,(-1)} ≤ b`** for `|B'| ≤ b`. -/
theorem constraintRowL_norm_le (S : SeqDom) {n : ℕ} {Ω : Set (Tor (ellT S.L S.mT))}
    (B' : Form1 N (nn (hS S) S.mT S.k n)) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ μ x, ‖B' μ x‖ ≤ b) :
    retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1) (constraintRowL S n B') ≤ b := by
  classical
  unfold retainedLinearisingLayerNorm
  refine Real.sSup_le (fun t ⟨c, hc⟩ => ?_) hb0
  rw [← hc]
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  rw [show constraintRowL S n B' c = _ from constraintRowL_apply S n B' c]
  have hac := LBond.ac_pos c.val
  split_ifs
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hac.le, ← mul_assoc,
      mul_inv_cancel₀ hac.ne', one_mul]
    exact hb _ _
  · rw [norm_zero, mul_zero]; exact hb0

/-- **The critical configuration for the moved data** (`lem:nearby-critical` at the old sequence, on a support): there are
constants `c, C` with the following property. The configuration `U` is regular with `α` on `W`, the chart `d` at `U` has
the constants `α₀, a₅, B₅`, and `|B'| ≤ b` with values in `𝔤`; if `α + B₅(α₀ + b) ≤ c`, then `e^{ia₀𝓗(ΛB')}U` is critical and
regular on `W` with `C(α + B₅(α₀ + b))`, and a gauge transform of it has the moved data and is critical on `W`. -/
theorem exists_moved_configuration [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cs Cs : ℝ, 0 < cs ∧ 1 ≤ Cs ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM → n ≤ S.k →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT S.L S.mT))), SupportCollar S W → S.IsWide Ω →
      S.ef ⁻¹' Ω ⊆ W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → LatticeKappa.IsGField G U →
      RetainedBaseFieldBounds (S := oldSeq S n) hG W U α →
    ∀ {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}, 0 ≤ α₀ → 0 ≤ B₅ →
    ∀ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U α₀ a₄ B_H C₆ Ω,
      RetainedPlaquetteCriticalSupportedConclusion (S := oldSeq S n) hG Ω U d.D d.F₀ d.F₁ α₀ a₅ B₅ →
    ∀ (B' : Form1 N (nn (hS S) S.mT S.k n)) (b : ℝ), 0 ≤ b → (∀ μ x, ‖B' μ x‖ ≤ b) → (∀ μ x, B' μ x ∈ G.lie) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      b ≤ a₅ → b ≤ cs → α + B₅ * (α₀ + b) ≤ cs →
    let F := AverageHolo.moveC U (aC (oldSeq S n) • retainedCriticalSolution d (constraintRowL S n B'))
    (∀ i x, retainedCriticalSolution d (constraintRowL S n B') i x ∈ G.lie) ∧
    RetainedBaseFieldBounds (S := oldSeq S n) hG W F (Cs * (α + B₅ * (α₀ + b))) ∧ CriticalField (oldSeq S n) hG F ∧
    ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
      layerData (oldSeq S n) (F.gauge u) = movedData S n U B' ∧
      SupportedCriticalField (oldSeq S n) hG W
        (gaugeSupportedConfig (oldSeq S n) W u (restrictSupport (oldSeq S n) W F)) ∧
      u = principalAdmissibleTransformation (oldSeq S n) .mean U F ∧
      ∀ X : Config N (SequenceAverages.N0 S), InAxialGauge (oldSeq S n) .mean U X →
        (∃ v : Site (SequenceAverages.N0 S) → GLN, (∀ x, v x ∈ G.carrier) ∧ FixesDetermining (oldSeq S n) v ∧
          gaugeSupportedConfig (oldSeq S n) W v (restrictSupport (oldSeq S n) W (F.gauge u)) =
            restrictSupport (oldSeq S n) W X) →
        restrictSupport (oldSeq S n) W X = restrictSupport (oldSeq S n) W (F.gauge u) := by
  have hh : 1 ≤ (L - 1) / 2 := by omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cAx, hcAx, hAxial⟩ := retained_support_axial_chart G hG hGc _ hh
  obtain ⟨cChart, cCov, cMove, CMove, hcChart, hcCov, hcMove, hCMove, h⟩ :=
    retained_supported_nearby_configuration_at hG hGc hconn L hL
  set K : ℝ := Real.sqrt N + 10 * (L : ℝ) ^ 2 with hK
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hK1 : 1 ≤ K := by rw [hK]; linarith only [hsq, hL2]
  have hK0 : 0 < K := zero_lt_one.trans_le hK1
  have hCM0 : 0 < CMove := zero_lt_one.trans_le hCMove
  refine ⟨min (1 / 2) (min (cChart / (4 * (L : ℝ) ^ 2)) (min (1 / (512 * K)) (min (cMove / K) (min (cCov / (CMove * K)) (cAx / ((L : ℝ) ^ 2 * (CMove * K))))))),
    CMove * K, by positivity, one_le_mul_of_one_le_of_one_le hCMove hK1, ?_⟩
  intro S n hSL hRM hn W Ω hW hWide hΩW U α hα hU hReg α₀ a₄ B_H C₆ a₅ B₅ hα₀ hB₅ d hSol B' b hb0 hb hBl hB0 hb5 hbs ht F
  set t := α + B₅ * (α₀ + b) with ht'
  have hLR : (S.L : ℝ) = L := by exact_mod_cast hSL
  have hρ0 : 0 ≤ B₅ * (α₀ + b) := mul_nonneg hB₅ (add_nonneg hα₀ hb0)
  have ht0 : 0 ≤ t := add_nonneg hα hρ0
  have hαt : α ≤ t := le_add_of_nonneg_right hρ0
  have hρt : B₅ * (α₀ + b) ≤ t := le_add_of_nonneg_left hα
  have h1 : t * (4 * (L : ℝ) ^ 2) ≤ cChart :=
    (le_div_iff₀ (by positivity)).1 (ht.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 : t * (512 * K) ≤ 1 :=
    (le_div_iff₀ (by positivity)).1 (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have h3 : t * K ≤ cMove := (le_div_iff₀ hK0).1 (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))))
  have h4 : t * (CMove * K) ≤ cCov := (le_div_iff₀ (by positivity)).1 (ht.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have h5 : t * ((L : ℝ) ^ 2 * (CMove * K)) ≤ cAx := (le_div_iff₀ (by positivity)).1 (ht.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hL2t : t ≤ (L : ℝ) ^ 2 * t := le_mul_of_one_le_left ht0 hL2
  have hKt : Real.sqrt N * t + 10 * ((L : ℝ) ^ 2 * t) = t * K := by rw [hK]; ring
  have hst : 0 ≤ Real.sqrt N * t := mul_nonneg hsq ht0
  have hαs : (L : ℝ) ^ 2 * α ≤ (L : ℝ) ^ 2 * t := mul_le_mul_of_nonneg_left hαt (by positivity)
  have hρs : (L : ℝ) ^ 2 * (B₅ * (α₀ + b)) ≤ (L : ℝ) ^ 2 * t := mul_le_mul_of_nonneg_left hρt (by positivity)
  have hαN : Real.sqrt N * α ≤ Real.sqrt N * t := mul_le_mul_of_nonneg_left hαt hsq
  have hβ : Real.sqrt N * α + 10 * ((L : ℝ) ^ 2 * (B₅ * (α₀ + b))) ≤ t * K := by
    linarith only [hαN, hρs, hKt]
  have hlog : b < Real.log 2 := by
    have h5 := hbs.trans (min_le_left _ _)
    have h6 := Real.log_two_gt_d9
    linarith only [h5, h6]
  have hBlog : ∀ μ x, ‖B' μ x‖ < Real.log 2 := fun μ x => (hb μ x).trans_lt hlog
  have hC := fun c => constraint_moved_chart (G := G) S hn U B' hBlog hBl c
  have hN : nearbyCriticalLayerNorm (oldSeq S n)
      (constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U)) ≤ b := by
    have e : constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) =
        principalConstraintField (oldSeq S n) (movedData S n U B') (layerData (oldSeq S n) U) :=
      funext fun c => ((hC c).1).symm
    rw [e]
    exact layerNorm_moved S hn U B' hBlog hb0 hb
  have hrow : (fun c : retainedLayerBonds (oldSeq S n) Ω =>
      constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) c.val) =
      constraintRowL S n B' :=
    (funext fun c : retainedLayerBonds (oldSeq S n) Ω => ((hC c.val).1).symm).trans (row_moved S hn U B' hBlog)
  have hWT : SupportCollar (oldSeq S n) W := fun x y hy hd => by
    by_cases h1n : 1 ≤ n
    · rw [oldSeq_Ω_le S h1n] at hy; exact hW x y hy hd
    · rw [oldSeq_Ω_gt S (by omega)] at hy; exact hy.elim
  have hA : retainedDivergenceFixedSolution (S := oldSeq S n) hG Ω U (current (aC (oldSeq S n)) hG U) d.D d.F₀
      (dirichletH0 (S := oldSeq S n) hG Ω U ∘ₗ retainedLayerExtendL (S := oldSeq S n) Ω)
      (fun c : retainedLayerBonds (oldSeq S n) Ω =>
        constraintField (oldSeq S n) .mean (movedData S n U B') (layerData (oldSeq S n) U) c.val) =
      retainedCriticalSolution d (constraintRowL S n B') := congrArg (retainedCriticalSolution d) hrow
  have hX := h (oldSeq S n) hSL hRM W Ω hWT (WalkFamilies.isWide_oldSeq n hWide) hΩW
    α α₀ b (B₅ * (α₀ + b)) cCov a₅ B₅ hα
    (show (S.L : ℝ) ^ 2 * α ≤ cChart by rw [hLR]; linarith only [hαs, h1, hL2t, ht0]) hb0 hρ0 hB₅ hb5 hlog le_rfl
    (by linarith only [hρt, hL2t, h1])
    (by linarith only [hαN, hKt, h2, hL2t, ht0])
    (show (S.L : ℝ) ^ 2 * (B₅ * (α₀ + b)) ≤ 1 / 512 by rw [hLR]; linarith only [hρs, hKt, h2, hst, hL2t, ht0])
    (show Real.sqrt N * α + 10 * ((S.L : ℝ) ^ 2 * (B₅ * (α₀ + b))) ≤ cMove by rw [hLR]; exact hβ.trans h3)
    (show CMove * (Real.sqrt N * α + 10 * ((S.L : ℝ) ^ 2 * (B₅ * (α₀ + b)))) ≤ cCov by
      rw [hLR]
      calc CMove * (Real.sqrt N * α + 10 * ((L : ℝ) ^ 2 * (B₅ * (α₀ + b)))) ≤ CMove * (t * K) :=
            mul_le_mul_of_nonneg_left hβ hCM0.le
        _ = t * (CMove * K) := by ring
        _ ≤ cCov := h4)
    le_rfl U hU hReg d.D d.F₀ d.F₁ hSol (movedData S n U B') (movedData_off_retained S (by omega) hWide U B' hB0) hN
    (fun c => (hC c).2.1) (fun c => (hC c).2.2)
  dsimp only at hX
  rw [hA] at hX
  obtain ⟨hu, hAl, hData, hBase, hCrit, -, -, hXC, hAxF⟩ := hX
  have hBase' : RetainedBaseFieldBounds (S := oldSeq S n) hG W F (CMove * K * t) := by
    refine plaquette_base_bounds_mono (S := oldSeq S n) hG W _ ?_ hBase
    change CMove * (Real.sqrt N * α + 10 * ((S.L : ℝ) ^ 2 * (B₅ * (α₀ + b)))) ≤ CMove * K * t
    rw [hLR, mul_assoc, mul_comm K t]
    exact mul_le_mul_of_nonneg_left hβ hCM0.le
  refine ⟨hAl, hBase', hCrit, _, hu, hData, hXC, rfl, fun X hX ⟨v, hv, hvD, hvX⟩ => ?_⟩
  -- both configurations are axial relative to `U` on the support, hence equal there
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hhS : hS (oldSeq S n) = (L - 1) / 2 := by change (S.L - 1) / 2 = (L - 1) / 2; rw [hSL]
  have hCK : 1 ≤ CMove * K := one_le_mul_of_one_le_of_one_le hCMove hK1
  have hα' : (S.L : ℝ) ^ 2 * α ≤ cAx := by
    rw [hLR]
    refine hαs.trans (le_trans ?_ h5)
    rw [mul_comm t, mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ht0 hCK) (by positivity)
  have ht' : (S.L : ℝ) ^ 2 * (CMove * K * t) ≤ cAx := by
    rw [hLR, ← mul_assoc, mul_comm _ t]
    exact h5
  have hFG : LatticeKappa.IsGField G F := fun i x => G.carrier.mul_mem
    (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAl i x) (a0 S))) (hU i x)
  have hFuG : LatticeKappa.IsGField G (F.gauge (principalAdmissibleTransformation (oldSeq S n) .mean U F)) := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hFG μ x)) (G.carrier.inv_mem (hu _))
  have c0 := hAxial (oldSeq S n) hhS hRM2 W hWT (restrictSupport (oldSeq S n) W U) α hα hα'
    (retained_supported_regular_of_base_bounds hG (oldSeq S n) W U hU hReg)
  have c1 := hAxial (oldSeq S n) hhS hRM2 W hWT
    (restrictSupport (oldSeq S n) W (F.gauge (principalAdmissibleTransformation (oldSeq S n) .mean U F))) (CMove * K * t)
    (mul_nonneg (zero_le_one.trans hCK) ht0) ht'
    (retained_supported_regular_of_base_bounds hG (oldSeq S n) W _ hFuG
      (retained_plaquette_gauge_neighbourhood (S := oldSeq S n) hG hComplex W F _ hu hBase'))
  exact retained_support_axial_unique (S := oldSeq S n) W hWT hRM2 _ _ _ v hv hvD hvX c0 c1
    (retained_support_axial_congr (S := oldSeq S n) W hWT hRM2 U _ _ _ (support_config_restrict _ W _).symm
      (support_config_restrict _ W _).symm hAxF)
    (retained_support_axial_congr (S := oldSeq S n) W hWT hRM2 U _ X _ (support_config_restrict _ W _).symm
      (support_config_restrict _ W _).symm hX)

/-- **The minimum at one moved field**: a configuration `F` which differs from the minimal configuration `U` in the
Dirichlet domain only, and has a gauge transform with the moved data, has at least the action of `U`, if the averages of
the order `n + 1` of the moved field are those of `U`. -/
theorem action_le_of_moved [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified)
    {S : SeqDom} {n : ℕ} (hn : n < S.k) (hΩ2 : S.Ω (n + 2) = ∅) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    {W D : Set (Site (SequenceAverages.N0 S))} (hW : SupportCollar S W)
    (hD : ∀ x, ∀ y ∈ D, dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k 0 → x ∈ W)
    {U F : Config N (SequenceAverages.N0 S)} (hU : LatticeKappa.IsGField G U) (hF : LatticeKappa.IsGField G F)
    {aV0 : ℝ} {V : LBond S → GLN} (hmin : SupportedMinimalField S hG W aV0 V (restrictSupport S W U))
    (hoff : ∀ μ x, x ∉ SequenceOperators.bondsOf D μ → F μ x = U μ x)
    {β : ℝ} (hβ : 0 ≤ β) (hreg : (S.L : ℝ) ^ 3 * β ≤ aV0) (hFr : RetainedBaseFieldBounds (S := oldSeq S n) hG W F β)
    (B' : Form1 N (nn (hS S) S.mT S.k n))
    (hB0 : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0)
    (hAvg : ∀ (x : Site (nn (hS S) S.mT S.k (n + 1))) (μ : Fin 4),
      (levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1)) →
      avgM (AverageHolo.moveC (averaged S U n) B') (up (hS S) S.mT S.k n x) μ (hS S) =
        avgM (averaged S U n) (up (hS S) S.mT S.k n x) μ (hS S))
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (hData : layerData (oldSeq S n) (F.gauge u) = movedData S n U B') :
    (action U).re ≤ (action F).re := by
  have hX : layerData S (F.gauge u) = layerData S U := layerData_new_of_moved S hn hΩ2 hRM U (F.gauge u) B' hData hB0 hAvg
  have hXG : LatticeKappa.IsGField G (F.gauge u) := fun μ x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hF μ x)) (G.carrier.inv_mem (hu _))
  have hXr : SupportedRegularField S hG W (restrictSupport S W (F.gauge u)) aV0 :=
    retained_supported_regular_of_base_bounds hG S W _ hXG
      (retained_plaquette_gauge_neighbourhood hG hComplex W F u hu (baseFieldBounds_new_of_old hG S hΩ2 hβ hreg hFr))
  have hle := hmin.2.2 _ (fun c hc => (supportSetting_restricted_data S W hW hRM (F.gauge u) c hc).trans
    ((congrFun hX c).trans ((supportSetting_restricted_data S W hW hRM U c hc).symm.trans (hmin.1 c hc)))) hXr
  have h1 : (actionOn S W U).re ≤ (actionOn S W F).re := by
    rw [← actionOn_gauge S W F u]
    exact hle
  have h2 := congrArg Complex.re (action_sub_eq_actionOn_sub S hU hF hD hoff)
  rw [Complex.sub_re, Complex.sub_re] at h2
  linarith only [h1, h2]

end

end RetainedUnit
end CoreLean
