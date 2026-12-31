module

public import CoreLean.WilsonLoop.Core.LinkProductBounds
public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.ComparisonModulus
public import CoreLean.WilsonLoop.Core.LayerGain
public import CoreLean.WilsonLoop.Core.ReferenceFieldLemmas
public import CoreLean.WilsonLoop.Core.SmoothMoveExcess
public import CoreLean.WilsonLoop.Core.ExcessAtSite

/-!
# Hölder continuity of the comparison of two minimisers

Core, `lem:two-moves-comparison`, `prop:third-configuration` and `eq:link-product`.
Change the background on either side of the gauge equation. The gradients
and the path transport then transform together.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales}
  {e R f P : ℕ} {he : e ≤ S.mT} {hf : f ≤ S.mT}
  {D : DomainSeq S e he R} {E : DomainSeq S f hf P}
  {T : Finset (Site S.size)} {x : Site S.size} {U V₂ : Config N S.size}
  {A H : Form1 N S.size} {u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {β m : ℝ}

/-- The two fields and the first transformation of `lem:two-moves-comparison`,
with the interior gauge of the real centre. -/
def DomainSeq.HasRelativeComparison (D : DomainSeq S e he R) (G : GaugeGroup N)
    (T : Finset (Site S.size)) (V₂ : Config N S.size) (H : Form1 N S.size) (m : ℝ) : Prop :=
  ∃ (V : GField G S.size) (H₁ H₂ : Form1 N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    H = DomainSeq.relativeForm S T H₁ H₂ w ∧
    EqOnBondsIn T V₂ ((expMul (S.spacing 0 : ℂ) H₁ V.toConfig).gauge w) ∧
    (∀ y ∈ T, ‖(w y : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 4) ∧
    (∀ y, comparisonFieldSize V H₁ (D.spacingAt y) y ≤ m) ∧
    (∀ y, comparisonFieldSize V H₂ (D.spacingAt y) y ≤ m) ∧
    ∀ x, 16 * S.L ^ D.toDomSeq.sc x ≤ S.size ∧
      (2 ≤ D.toDomSeq.sc x →
        HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))

/-- The constant in the interior estimate in the common layer (`eq:link-product`). -/
def relativeCost (S : Scales) (β m : ℝ) : ℝ :=
  (InteriorSchauder.CI β + 2 * S.L) * ((S.L : ℝ) ^ 3 * m)

theorem relativeCost_nonneg (hβ : 0 < β) (hβ₁ : β < 1) (hm : 0 ≤ m) :
    0 ≤ relativeCost S β m := by
  have := InteriorSchauder.CI_nonneg hβ hβ₁
  unfold relativeCost
  positivity

/-- Estimate a single comparison field on the common layer, then reduce the unit. -/
private theorem relativeLayer [NeZero N] [NeZero R] {V : GField G S.size}
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hm : 0 ≤ m) (hβ : 0 < β) (hβ₁ : β < 1)
    (hH : ∀ y, comparisonFieldSize V H (D.spacingAt y) y ≤ m)
    (hroom : 16 * S.L ^ D.toDomSeq.sc x ≤ S.size)
    (hg : 2 ≤ D.toDomSeq.sc x →
      HasSmallGauge G (S.spacing 0) V.toConfig x (S.L ^ D.toDomSeq.sc x))
    {j : ℕ} (hj : j ≤ D.toDomSeq.sc x) :
    IsLinkBound V.toConfig (S.spacing j) j β x H (relativeCost S β m) := by
  let s := (S.L : ℝ) ^ 3 * m
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  have hL₀ := one_pos.trans_le hL
  have hs : 0 ≤ s := by unfold s; positivity
  have hI := InteriorSchauder.CI_nonneg hβ hβ₁
  have hc : s ≤ relativeCost S β m :=
    le_mul_of_one_le_left hs (by linarith)
  have hloc (y) (hy : dinf y x ≤ 4 * S.L ^ D.toDomSeq.sc x) :
      comparisonFieldSize V H (D.spacingAt x) y ≤ s := by
    have hsc : D.toDomSeq.sc x ≤ D.toDomSeq.sc y + 1 := by
      by_cases hz : D.toDomSeq.sc x = 0
      · omega
      apply D.toDomSeq.sc_le_succ_of_dinf_le_mul_pow_pred
      have hp : S.L ^ D.toDomSeq.sc x = S.L * S.L ^ (D.toDomSeq.sc x - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hp, ← mul_assoc] at hy
      rw [D.toDomSeq_RM]
      exact_mod_cast hy.trans (Nat.mul_le_mul_right _ hRM)
    have h := comparisonFieldSize_mono V H (S.spacing_pos _).le (S.spacing_monotone hsc) y
    rw [Scales.spacing_succ] at h
    exact h.trans ((comparisonFieldSize_mul_le V H (S.spacing_pos _).le hL y).trans
      (mul_le_mul_of_nonneg_left (hH y) (by positivity)))
  have hb (z) (hz : d1 x z ≤ S.L ^ j) := hloc z (by
    rw [dinf_comm]
    have := (dinf_le_d1 x z).trans (hz.trans (Nat.pow_le_pow_right S.L_pos hj))
    omega)
  have ha := S.spacing_monotone hj
  have hp := S.spacing_pos j
  refine ⟨fun z hz ↦ (unitNorm_mono_unit hp.le ha).trans
    ((unitNorm_le_comparisonFieldSize _ _ (S.spacing_pos _).le _).trans
      ((hb z hz).trans hc)), fun z hz γ hγ ↦ ?_⟩
  rw [← sq]
  by_cases hhigh : 2 ≤ D.toDomSeq.sc x
  · have h := (hg hhigh).sq_mul_gradIncrement_le D hroom hβ hβ₁ hloc
      (hz.trans (Nat.pow_le_pow_right S.L_pos hj)) hγ
    refine ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ha 2)
      gradIncrement_nonneg).trans h).trans ?_
    change _ ≤ (InteriorSchauder.CI β + 2 * S.L) * s * _
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  by_cases hzero : d1 x z = 0
  · rw [gradIncrement_of_d1_eq_zero hγ hzero, mul_zero]
    exact mul_nonneg (hs.trans hc) (by positivity)
  have hω : 1 / (S.L : ℝ) ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β := by
    refine le_trans ?_ (Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hz)) hβ₁.le)
    exact div_le_div₀ (by positivity) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hzero)
      (by positivity) ((pow_le_pow_right₀ hL (by omega : j ≤ 1)).trans_eq (pow_one _))
  have bound (y) (hy : d1 x y ≤ S.L ^ j) (i : Fin 4 × Fin 4) :
      S.spacing j ^ 2 * ‖gradU (S.spacing 0 : ℂ) V.toConfig H i y‖ ≤ s :=
    (sq_mul_norm_Dfw_le_comparisonFieldSize V H hp.le y i.1 i.2).trans
      ((comparisonFieldSize_mono V H hp.le ha y).trans (hb y hy))
  refine le_trans (b := 2 * s) ?_ ?_
  · rw [gradIncrement, ← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (le_div_iff₀' (by positivity)).2 ?_
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (sq_nonneg _)).trans ?_
    rw [mul_add, G.opNorm_Ad (V.isGField_toConfig.hol_mem γ), two_mul]
    exact add_le_add (bound z hz i) (bound x (by simp [d1_self]) i)
  · calc
      _ = 2 * S.L * s * (1 / (S.L : ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hI) hs)
        hω (by positivity) (by positivity)

/-- The cost of changing the background in the second inequality of
`eq:link-product`, in either direction. -/
private theorem relativeBackground [NeZero N] {j : ℕ} {z : Site S.size}
    {γ : List (Bond S.size)} (hU : IsGField G U) (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (hH : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U H (S.spacing j) y ≤ m)
    (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ) :
    S.spacing j * S.spacing j *
      |gradIncrement (expMul (S.spacing 0 : ℂ) A U) H x z γ - gradIncrement U H x z γ| ≤
      47 / 32 * m * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have h₀ := S.spacing_pos 0
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hd : (d1 x z : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hz
  have he : S.spacing 0 * d1 x z ≤ S.spacing j := by
    rw [Scales.spacing_eq_pow_mul j, mul_comm]
    gcongr
  rw [← sq]
  refine (sq_mul_abs_gradIncrement_expMul_sub_le hU (S.spacing_monotone (Nat.zero_le _))
    le_rfl hγ he (fun y hy ↦ hA y (hy.trans hz)) (fun y hy ↦ hH y (hy.trans hz))).trans ?_
  rw [show (47 : ℝ) * (1 / 32) = 47 / 32 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Scales.spacing_eq_pow_mul j, mul_comm (S.spacing 0), mul_div_mul_right _ _ h₀.ne']
  exact Real.self_le_rpow_of_le_one (by positivity) ((div_le_one (by positivity)).2 hd) hβ

/-- On a unit cube only the adjoint action at the initial site enters
the transformation of the transported gradient. -/
private theorem relativeTransport {V : Config N S.size} {B : Form1 N S.size}
    (h : IsLinkBound V (E.spacingAt x) (E.toDomSeq.sc x) β x H m)
    (he : EqOnBondsIn (E.unitCube x) U (V.gauge u))
    (hb : ∀ μ y, y ∈ E.unitCube x → B μ y = Ad (u y) (H μ y))
    (hu : ∀ y ∈ E.unitCube x, ∀ Z, ‖Ad (u y) Z‖ ≤ 8 * ‖Z‖) :
    IsLinkBound U (E.spacingAt x) (E.toDomSeq.sc x) β x B (8 * m) := by
  have hx := DomainSeq.self_mem_unitCube (D := E) x
  have star (z) (hz : d1 x z ≤ S.L ^ E.toDomSeq.sc x) :
      z ∈ E.unitCube x ∧ ∀ μ, z + unit _ μ ∈ E.unitCube x := by
    have hd := (dinf_comm z x).trans_le ((dinf_le_d1 x z).trans hz)
    exact ⟨DomainSeq.mem_unitCube_of_dinf_le_succ (hd.trans (Nat.le_succ _)),
      fun μ ↦ DomainSeq.mem_unitCube_of_dinf_le_succ ((dinf_triangle _ z x).trans
        (by have := dinf_add_unit z μ; omega))⟩
  have grad (z) (hz : d1 x z ≤ S.L ^ E.toDomSeq.sc x) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) (V.gauge u) B i z =
        Ad (u z) (gradU (S.spacing 0 : ℂ) V H i z) := by
    rw [← gradU_gauge]
    simp only [gradU, Dfw, hb _ _ (star z hz).1, hb _ _ ((star z hz).2 _), AdF1]
  have bound {ι : Type} [Fintype ι] (y) (hy : y ∈ E.unitCube x)
      (F : ι → Matrix (Fin N) (Fin N) ℂ) : ‖fun i ↦ Ad (u y) (F i)‖ ≤ 8 * ‖F‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
      (hu y hy _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm F i) (by norm_num))
  constructor
  · intro z hz
    obtain ⟨hz₁, hz₂⟩ := star z hz
    rw [unitNorm_congr he hz₁ hz₂, unitNorm]
    simp only [hb _ _ hz₁, grad z hz]
    have ha := E.spacingAt_pos x
    refine (add_le_add (mul_le_mul_of_nonneg_left (bound z hz₁ (fun μ ↦ H μ z)) ha.le)
      (mul_le_mul_of_nonneg_left (bound z hz₁ (fun i ↦ gradU (S.spacing 0 : ℂ) V H i z))
        (sq_nonneg _))).trans ?_
    have hv := h.1 z hz
    unfold unitNorm at hv
    linarith only [hv]
  · intro z hz γ hγ
    rw [gradIncrement_congr he subset_rfl hγ hz, gradIncrement]
    simp only [grad z hz, grad x (by simp [d1_self]), Ad_hol_gauge_sub hγ.isPathFromTo]
    refine (mul_le_mul_of_nonneg_left (bound x hx (fun i ↦
      Ad (V.hol γ) (gradU (S.spacing 0 : ℂ) V H i z) - gradU (S.spacing 0 : ℂ) V H i x))
      (mul_nonneg (E.spacingAt_pos x).le (S.spacing_pos _).le)).trans ?_
    rw [mul_left_comm, mul_assoc (8 : ℝ)]
    exact mul_le_mul_of_nonneg_left (h.2 z hz γ hγ) (by norm_num)

private theorem relativeTransfer [NeZero N] {j : ℕ} (hU : IsGField G U)
    (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (h : IsLinkBound U (S.spacing j) j β x H m) :
    IsLinkBound (expMul (S.spacing 0 : ℂ) A U) (S.spacing j) j β x H (3 * m) := by
  have ha := S.spacing_pos j
  constructor
  · intro y hy
    refine (unitNorm_expMul_le hU (S.spacing_monotone (Nat.zero_le j))
      (le_refl (1 / 32)) (fun μ ↦ (mul_norm_le_unitNorm ha.le μ).trans (hA y hy))).trans ?_
    linarith only [h.1 y hy, hm]
  · intro z hz γ hγ
    have hd := relativeBackground hU hβ hm hA h.1 hz hγ
    have hd' := (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg ha.le ha.le)).trans hd
    rw [mul_sub] at hd'
    linarith only [hd', h.2 z hz γ hγ, show 0 ≤ m * ((d1 x z : ℝ) / S.L ^ j) ^ β by positivity]

private theorem relativeTransferBack [NeZero N] {j : ℕ} (hU : IsGField G U)
    (hβ : β ≤ 1) (hm : 0 ≤ m)
    (hA : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U A (S.spacing j) y ≤ 1 / 32)
    (h : IsLinkBound (expMul (S.spacing 0 : ℂ) A U) (S.spacing j) j β x H (96 * m)) :
    IsLinkBound U (S.spacing j) j β x H (320 * m) := by
  have ha := S.spacing_pos j
  have hb (y) (hy : d1 x y ≤ S.L ^ j) : unitNorm U H (S.spacing j) y ≤ 144 * m := by
    refine (unitNorm_le_expMul hU (S.spacing_monotone (Nat.zero_le j))
      (le_refl (1 / 32)) (fun μ ↦ (mul_norm_le_unitNorm ha.le μ).trans (hA y hy))).trans ?_
    linarith only [h.1 y hy]
  refine ⟨fun y hy ↦ (hb y hy).trans (by linarith only [hm]), fun z hz γ hγ ↦ ?_⟩
  have hd := relativeBackground hU hβ (by positivity) hA hb hz hγ
  have hd' := (mul_le_mul_of_nonneg_left (neg_le_abs _) (mul_nonneg ha.le ha.le)).trans hd
  rw [neg_sub, mul_sub] at hd'
  linarith only [hd', h.2 z hz γ hγ, show 0 ≤ m * ((d1 x z : ℝ) / S.L ^ j) ^ β by positivity]

/-- Both estimates of `eq:link-product` for the relative form after removing
the transformation of the second configuration (`prop:third-configuration`). -/
theorem DomainSeq.HasRelativeComparison.isLinkBound_relative [NeZero N] [NeZero R]
    (h : D.HasRelativeComparison G T V₂ H m)
    (hRM : 4 * S.L ≤ R * S.L ^ e) (hm : 0 ≤ m)
    (hβ : 0 < β) (hβ₁ : β < 1) (hs : 2 * relativeCost S β m ≤ 1 / 4194304)
    (hU : IsGField G U) (hX : E.unitCube x ⊆ T)
    (hj : E.toDomSeq.sc x ≤ D.toDomSeq.sc x)
    (heq : EqOnBondsIn (E.unitCube x) V₂ ((expMul (S.spacing 0 : ℂ) A U).gauge u))
    (hu : ∀ y ∈ E.unitCube x, ∀ Z, ‖Ad (u y)⁻¹ Z‖ ≤ 4 * ‖Z‖)
    (hA : ∀ y, d1 x y ≤ S.L ^ E.toDomSeq.sc x → unitNorm U A (E.spacingAt x) y ≤ 1 / 32) :
    IsLinkBound U (E.spacingAt x) (E.toDomSeq.sc x) β x
      (AdF1 (fun y ↦ (u y)⁻¹) H) (320 * relativeCost S β m) := by
  obtain ⟨V, H₁, H₂, w, rfl, hV, hw, h₁, h₂, hg⟩ := h
  have hp := relativeCost_nonneg (S := S) hβ hβ₁ hm
  have a := relativeLayer hRM hm hβ hβ₁ h₁ (hg x).1 (hg x).2 hj
  have b := relativeLayer hRM hm hβ hβ₁ h₂ (hg x).1 (hg x).2 hj
  have an : IsLinkBound V.toConfig (E.spacingAt x) (E.toDomSeq.sc x) β x
      (-H₁) (relativeCost S β m) := by
    simpa only [IsLinkBound, unitNorm_neg, gradIncrement_neg, DomainSeq.spacingAt] using a
  have hprod := b.movedForm an V.isGField_toConfig le_rfl hβ₁.le (by rwa [← two_mul])
  have hbg := relativeTransfer V.isGField_toConfig hβ₁.le (by positivity)
    (fun y hy ↦ (a.1 y hy).trans (by linarith only [hs])) hprod
  refine relativeTransferBack hU hβ₁.le hp hA ?_
  have e : EqOnBondsIn (E.unitCube x) (expMul (S.spacing 0 : ℂ) A U)
      ((expMul (S.spacing 0 : ℂ) H₁ V.toConfig).gauge (fun y ↦ (u y)⁻¹ * w y)) := by
    intro c hc
    have h := (heq c hc).symm.trans (hV c (bondsIn_mono hX hc))
    simp only [Config.gauge] at h ⊢
    have H := congrArg (fun t ↦ (u c.2)⁻¹ * t * u (c.2 + unit _ c.1)) h
    simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using H
  refine (relativeTransport hbg e ?_ ?_).mono (by linarith only [hp])
  · intro μ y hy
    rw [AdF1, relativeForm, ite_eq_left (hX hy), Ad_mul]
  · intro y hy Z
    rw [Ad_mul]
    exact (hu y hy _).trans (by linarith only [(norm_Ad_le_two_of_near (hw y (hX hy)) Z).1])

end CoreLean.WilsonLoop

end
