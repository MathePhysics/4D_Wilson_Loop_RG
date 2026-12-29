module

public import CoreLean.WilsonLoop.Core.BoxShellActionGradient
public import CoreLean.WilsonLoop.Core.LumpedActionFirstOrder
public import CoreLean.WilsonLoop.Core.PairMinimiserSupportAction

/-!
# The first order in `B'` and the number of the bonds of `𝐁_0` — `prop:wilson-local-complex`

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii): on the polydisc of the averages the derivative of the lumped action at vanishing fields,
in the direction of a field `B'` on `𝐁_0`, is at most `C T⁴N‖B'‖`, `T = LMR_{h+1}`, for every
bounded weight on the plaquettes of `X`.  The response of a plaquette to a bond decreases
exponentially with their weighted distance, so that the sum over the plaquettes, among them those of
the outer collar and of the old region, is at most a multiple of the number of the ends of the bonds
of `𝐁_0`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_card`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `lem:summation`, `prop:wilson-terms`
  (step (5b)).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers}

/-- **The first order in `B'` on the polydisc** (Core, `prop:wilson-local-complex`, Step B,
(B1)(ii)): there are `C₀ ≥ 0` and `ϱ`, depending on the numbers `K` and `Kd` only, and for
`M_c ≥ ϱ` and numbers of `prop:box-pair` there are `K_⋄ ≥ 1`, `c₀ > 0`, and for every `a > 0` with
`2a ≤ c₀` a number `c_⋄ > 0`, chosen before the lattice, the label and the fields, with the
following property.  Let `Z` be the real centre of the pair at vanishing fields with the radius `ε`,
`C₂₄M⁷ε ≤ c_⋄`, let `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ r_⋄`.  For
every field `B'` on `𝐁_0` and every weight `|ζ| ≤ w₀` on the plaquettes of `X` the derivative at `0`
of the lumped action with the weight `ζ`, at the averages `e^{i𝔠}V`, in the direction `(B', 0)` is
at most `C₀ w₀ T⁴N ‖B'‖_∞`, `T = LMR_{h+1}`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_box_le_card
    [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₀ ϱ : ℝ, 0 ≤ C₀ ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ}, 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c →
      Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd →
      ∀ {B' : hX.BoxCoordinates hL hG} {ζ : Site C.size × Fin 4 × Fin 4 → ℝ} {w₀ : ℝ}, 0 ≤ w₀ →
      (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), |ζ p| ≤ w₀) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F ζ
          (𝔠, x)) 0 (B', 0)‖ ≤
        C₀ * w₀ * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth) * ‖B'‖ := by
  obtain ⟨C₁, ϱ₁, hC₁, H₁⟩ := hS.exists_norm_fderiv_lumpedAction_box_le_of_forall hK
  obtain ⟨δ, C₂, ϱ₂, c₂, hδ, hC₂, hc₂, H₂⟩ := hS.exists_norm_action_pairMinimiser_sub_le_sum hK
  have hS₁ := summationC1_nonneg L (1 / 2) (2 * δ)
  refine ⟨C₁ * (C₂ * (48 * (2 * 100 ^ 4 * summationC1 L (1 / 2) (2 * δ)))),
    max ϱ₁ (max ϱ₂ (summationR1 L (1 / 2) (2 * δ))), by positivity, ?_⟩
  intro eMc hMc hϱ c₉ B₈ c₁₀ c₁₄ C₂₄ hc₁₄ hC₂₄ hbox
  simp only [max_le_iff] at hϱ
  obtain ⟨hϱ₁, hϱ₂, hϱ₃⟩ := hϱ
  obtain ⟨Kc, c₁, hKc, hc₁, H₁⟩ := H₁ hMc hϱ₁ hc₁₄ hC₂₄ hbox
  have hCd₀ : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le, Kd.one_le_Cd]
  refine ⟨Kc, min c₁ (min c₂ (K.a₁v / Kd.Cd')), hKc,
    lt_min hc₁ (lt_min hc₂ (div_pos K.a₁v_pos hCd₀)), fun a ha hac ↦ ?_⟩
  obtain ⟨hac₁, hac₂⟩ := le_min_iff.1 hac
  obtain ⟨hac₂, haK⟩ := le_min_iff.1 hac₂
  replace haK := (le_div_iff₀' hCd₀).1 haK
  obtain ⟨c, hc, H₁⟩ := H₁ a ha hac₁
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hM₇ hsm 𝔠 h𝔠 B' ζ w₀ hw₀ hζ
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = C.L * C.M * C.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  have hcard := Label.IsSmallOld.card_boxBondEnds_le (hX := hX) (hL := hL) 𝔫
  rw [← hT] at hcard ⊢
  refine (H₁ h𝔫 h𝔱 hZ hrd hrdε hM₇ hsm h𝔠 (B' := B') (ζ := ζ) (κ₀ := 1 / 16) (E := C₂ * w₀ *
    (48 * (2 * P.depth * (100 * T) ^ 4 * summationC1 L (1 / 2) (2 * δ)))) (by positivity)
    (by norm_num) (fun {W₁ W₂ s κ} hs hsa hs₁ hκ h hdiff ↦ ?_)).trans_eq (by ring)
  -- the rows differ only at the bonds of `𝐁_0`
  have hκ₀ := h.nonneg
  have hE := Label.IsSmallOld.boxBondEnds_subset_detB (hX := hX) (hL := hL) 𝔫
  obtain ⟨g, hg⟩ : ∃ g : Site C.size → ℝ, g = fun z ↦ ∑ y ∈ hX.boxBondEnds hL,
    Real.exp (-(1 / 2 * (2 * δ) * (hX.stageLocalSeq hL 𝔫 P.depth).siteDist y z)) := ⟨_, rfl⟩
  have hg₀ z : 0 ≤ g z := by
    rw [hg]
    exact sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  have hrow x : (hX.stageLocalSeq hL 𝔫 P.depth).RowGrowthLE
      (hX.stageRows hL 𝔫 Z P.depth W₂ - hX.stageRows hL 𝔫 Z P.depth W₁) δ
      (48 * κ * g (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x))
      (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x) := fun b ↦ by
    by_cases hb : (hX.stageRows hL 𝔫 Z P.depth W₂ - hX.stageRows hL 𝔫 Z P.depth W₁) b = 0
    · rw [hb, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (hg₀ _)) (Real.exp_pos _).le
    have hmem : (C.cells b.scale b.2.1).centre
        ((hX.stageLocalSeq hL 𝔫 P.depth).lbondSite b) ∈ hX.boxBondEnds hL :=
      Label.IsSmallOld.mem_boxBondEnds.2 ⟨_, b.2.1, _, (hdiff _ b.2.1
        (b.1.2.2, (hX.stageLocalSeq hL 𝔫 P.depth).lbondSite b) fun e ↦
          hb (Label.IsSmallOld.stageRows_sub_eq_zero e)).1, _, mem_bondEnds.2 (.inl rfl), rfl⟩
    refine (h.norm_stageRows_sub_le hs₁ hκ b).trans ?_
    rw [mul_assoc]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [hg]
    dsimp only
    rw [sum_mul]
    refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ ↦ by positivity) hmem)
    rw [← Real.exp_add, (hX.stageLocalSeq hL 𝔫 P.depth).siteDist_comm]
    exact ((Real.exp_eq_one_iff _).2 (by ring)).symm
  -- the data agree on the layer zero, so that the plaquettes off the support cancel
  have hsupp := plaquettesIn_mono (ℓ.componentSupport_subset X)
  rw [hS.plaquetteActionOn_pairMinimiser_sub_eq_componentSupport hMc h𝔫 (by positivity) haK
    hZ.isRegularCentre (Nat.sub_add_cancel hX.isActive.depth_lt.le).le
    ((by linarith : s ≤ 2 * a).trans (le_mul_of_one_le_left (by positivity) Kd.one_le_Cd))
    (by linarith [Real.log_two_gt_d9]) (DomainSeq.exists_rows_of_isMoveOn hs hs₁ h.isMoveOn_left)
    (DomainSeq.exists_rows_of_isMoveOn hs hs₁ h.isMoveOn_right) subset_rfl
    (fun b _ _ hb ↦ by_contra fun hne ↦ by
      have h₀ := hX.oldOrder_le_of_mem_boxBonds hL (hdiff 0 (Nat.zero_le _) _ hne).1
      have h₁ := hX.isActive.one_le_oldOrder
      omega) fun p hp _ ↦ hp]
  refine (H₂ hMc hϱ₂ h𝔫 h𝔱 (by positivity) hac₂ hZ.isRegularCentre le_rfl hs hsa h hw₀
    (fun p hp ↦ hζ p (hsupp hp)) (Q := (C.pi n ℓ.ord_le).unionSites X)
    (fun p hp _ ↦ (mem_plaquettesIn.1 (hsupp hp)).2 (mem_plaqCorners_self ..))
    (fun x _ ↦ mul_nonneg (by positivity) (hg₀ _)) fun x _ ↦ hrow x).trans ?_
  -- the sum over the sites
  have hsum : ∑ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      g (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x) * (C.spacing 0 /
        C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x)) ^ 4 ≤
      2 * P.depth * (100 * T) ^ 4 * summationC1 L (1 / 2) (2 * δ) := by
    have hpos i : 0 ≤ C.spacing 0 / C.spacing i :=
      div_nonneg (C.spacing_pos _).le (C.spacing_pos _).le
    refine (sum_le_univ_sum_of_nonneg fun x ↦
      mul_nonneg (hg₀ _) (pow_nonneg (hpos _) 4)).trans ?_
    rw [(hX.stageLocalSeq hL 𝔫 P.depth).sum_comp_bc_mul, hg, sum_comm]
    refine (sum_le_sum fun y hy ↦ (hX.stageLocalSeq hL 𝔫 P.depth).sum_exp_siteDist_le
      one_half_pos (by positivity : 0 < 2 * δ) ?_ (hE hy)).trans ?_
    · rw [h𝔫.L_eq, h𝔫.eMc_eq]
      exact hϱ₃.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    · rw [sum_const, nsmul_eq_mul, h𝔫.L_eq]
      gcongr
  calc _ = C₂ * w₀ * (48 * κ * ∑ x ∈ (C.pi n ℓ.ord_le).unionSites X,
      g (SmallFieldBlocks.bc (hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq x) * (C.spacing 0 /
        C.spacing ((hX.stageLocalSeq hL 𝔫 P.depth).toDomSeq.sc x)) ^ 4) := by
        rw [mul_sum (a := 48 * κ)]
        exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
    _ ≤ C₂ * w₀ * (48 * κ * (2 * P.depth * (100 * T) ^ 4 * summationC1 L (1 / 2) (2 * δ))) := by
        gcongr
    _ = _ := by ring

end CoreLean.WilsonLoop
