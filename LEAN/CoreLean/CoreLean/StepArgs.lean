module

public import CoreLean.StepActSpaceLog
public import CoreLean.StepActGridPair
public import CoreLean.PairArgsHat
public import CoreLean.InteriorLocal
public import CoreLean.WilsonLoop.Core.DerivedFamily
public import CoreLean.WilsonLoop.Core.FinerPotentials

@[expose] public section

/-! # The polymer logarithm at the arguments of a class of old terms

BALABAN_CORE.tex, `thm:collected-step`(i), "without the covariance". For old terms on a class of pairs the function `𝖤(W; ·)` is considered at the pairs `q`
with a gauge field `U` which are representatives of the space and arguments of the classes.
* `exists_coords_family`: a holomorphic family of pairs is, near a representative, a holomorphic family of the forms `(A', 𝐉)` over the same gauge field
  (`lem:logarithm`).
* `Ep_along`: `𝖤(W; ·)` is holomorphic along the families of arguments over one gauge field.
* `Ep_gauge_real`: it takes the same value at a real argument and at its transform.
* `Ep_interior`: it does not depend on the second entry at the bonds which are not interior. The function on the line through the two pairs is entire and
  bounded. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- **A holomorphic family of pairs in the coordinates** `(A', 𝐉)` over the gauge field `U` of its value at `v₀`. -/
theorem exists_coords_family (hGc : IsClosed G.mats) {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}
    {U : SupportedConfig S (RetainedSmallField.fineSet S Z) N} (hU : ∀ b, U b ∈ G.carrier) {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {f : V → PairOn (N := N) S Z} {O : Set V} (hO : IsOpen O) (hf : DifferentiableOn ℂ (fun v => pairCoords S (f v)) O)
    (hm : ∀ v ∈ O, f v ∈ PairManifold S G Z) {v₀ : V} (hv₀ : v₀ ∈ O) {z₀ : PairTerms.PCX hG S Z}
    (hz₀ : ∀ b, ‖PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 / 1024) (h0 : PairTerms.mkPair hG S U z₀ = f v₀) :
    ∃ e : V → PairTerms.PCX hG S Z, AnalyticAt ℂ e v₀ ∧ e v₀ = z₀ ∧ ∀ᶠ v in 𝓝 v₀, PairTerms.mkPair hG S U (e v) = f v := by
  haveI := RetainedUnit.compactSpace_carrier G hGc
  have ha0 : Complex.I * PairConcrete.aC S ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have hln : (1 / 1024 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  obtain ⟨W, hW⟩ : ∃ W : XBonds S Z → V → Matrix (Fin N) (Fin N) ℂ,
      W = fun b v => ((f v).1 b : Matrix (Fin N) (Fin N) ℂ) * (((U b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := ⟨_, rfl⟩
  have hWv : ∀ b v, W b v = (((f v).1 b * (U b)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) := fun b v => by rw [hW]; rfl
  -- the value at `v₀`
  have hW₀ : ∀ b, W b v₀ = NormedSpace.exp (Complex.I • (PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ))) := fun b => by
    rw [hWv, ← h0]
    show ((expU ((Complex.I * PairConcrete.aC S) • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ)) * U b * (U b)⁻¹ :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [mul_inv_cancel_right, expU_val, mul_smul]
  have hs : ∀ b, ‖Complex.I • (PairConcrete.aC S • ((z₀.1 b : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ))‖ < Real.log 2 := fun b => by
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (hz₀ b).trans_lt hln
  have h1 : ∀ b, ‖W b v₀ - 1‖ < 1 := fun b => by rw [hW₀]; exact norm_exp_sub_one_lt_one (hs b)
  -- the family is analytic
  have hc := HoloOsgood.analyticOnNhd_of_differentiableOn hO hf v₀ hv₀
  let P₁ : XBonds S Z → (PairCoords (N := N) S Z →L[ℂ] Matrix (Fin N) (Fin N) ℂ) := fun b =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S Z => Matrix (Fin N) (Fin N) ℂ) b).comp (ContinuousLinearMap.fst ℂ _ _)
  let P₂ : XBonds S Z → (PairCoords (N := N) S Z →L[ℂ] Matrix (Fin N) (Fin N) ℂ) := fun b =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : XBonds S Z => Matrix (Fin N) (Fin N) ℂ) b).comp (ContinuousLinearMap.snd ℂ _ _)
  have hc1 : ∀ b, AnalyticAt ℂ (fun v => ((f v).1 b : Matrix (Fin N) (Fin N) ℂ)) v₀ := fun b => ((P₁ b).analyticAt (pairCoords S (f v₀))).comp (f := fun v => pairCoords S (f v)) hc
  have hc2 : ∀ b, AnalyticAt ℂ (fun v => (f v).2 b) v₀ := fun b => ((P₂ b).analyticAt (pairCoords S (f v₀))).comp (f := fun v => pairCoords S (f v)) hc
  have hWa : ∀ b, AnalyticAt ℂ (W b) v₀ := fun b => by rw [hW]; exact (hc1 b).mul analyticAt_const
  refine ⟨fun v => (fun b => projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b v)), fun b => projC hG ((f v).2 b)), ?_, ?_, ?_⟩
  · refine AnalyticAt.prod (AnalyticAt.pi fun b => ?_) (AnalyticAt.pi fun b => ?_)
    · exact ((projC hG).analyticAt _).comp (analyticAt_const.fun_smul ((analyticOnNhd_LogM _ (h1 b)).comp (hWa b)))
    · exact ((projC hG).analyticAt _).comp (hc2 b)
  · refine Prod.ext (funext fun b => Subtype.ext ?_) (funext fun b => Subtype.ext ?_)
    · show ((projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b v₀)) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [hW₀, LogM_exp (hs b), smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ ha0, one_smul]
      exact projC_of_mem hG (z₀.1 b).2
    · show ((projC hG ((f v₀).2 b) : G.lieCSubmodule hG) : Matrix (Fin N) (Fin N) ℂ) = _
      rw [← h0]
      exact projC_of_mem hG (z₀.2 b).2
  · have h2 : ∀ᶠ v in 𝓝 v₀, ∀ b, ‖W b v - 1‖ < 1 ∧
        ∀ g ∈ G.complexified ⊔ G.carrier, (g : Matrix (Fin N) (Fin N) ℂ) = W b v → LogM (W b v) ∈ G.lieC := by
      refine eventually_all.2 fun b => ?_
      have hcb := (hWa b).continuousAt
      refine (hcb.eventually ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).mem_nhds (h1 b))).and
        (hcb.eventually (p := fun M => ∀ g ∈ G.complexified ⊔ G.carrier, (g : Matrix (Fin N) (Fin N) ℂ) = M → LogM M ∈ G.lieC) ?_)
      rw [hW₀]
      exact GaugeGroup.eventually_logM_mem_lieC_nhds_exp G ((G.lieCSubmodule hG).smul_mem _ (z₀.1 b).2) (hz₀ b)
    filter_upwards [h2, hO.mem_nhds hv₀] with v hv hvO
    refine Prod.ext (funext fun b => Units.ext ?_) (funext fun b => projC_of_mem hG (hm v hvO b).2)
    have h3 : LogM (W b v) ∈ G.lieC := (hv b).2 _ (Subgroup.mul_mem _ (Subgroup.mem_sup_left (hm v hvO b).1)
      (Subgroup.mem_sup_right (G.carrier.inv_mem (hU b)))) (hWv b v).symm
    show ((expU ((Complex.I * PairConcrete.aC S) • ((projC hG ((Complex.I * PairConcrete.aC S)⁻¹ • LogM (W b v)) : G.lieCSubmodule hG) :
      Matrix (Fin N) (Fin N) ℂ)) * U b : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = _
    rw [projC_of_mem hG ((G.lieCSubmodule hG).smul_mem _ h3), smul_smul, mul_inv_cancel₀ ha0, one_smul, Units.val_mul, expU_val, exp_LogM (hv b).1, hWv,
      ← Units.val_mul, inv_mul_cancel_right]

variable {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **`𝖤(W; ·)` takes the same value at a real pair and at its transform** with values in `G`, if both are representatives and arguments of the classes. -/
theorem FluctStep.Ep_gauge_real {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀}
    (X : FluctStep 𝔫 𝒢 𝒞) (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)
    {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br) {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) {r : ℝ}
    (hr : G.IsLogRadius r) (hγ : 𝔫.γ ≤ Real.log (1 + r) / 3) {q : PairOn (N := N) 𝒢.S (X.gs W)}
    {U U₂ : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N} {A' A₂ : XBonds 𝒢.S (X.gs W) → Matrix (Fin N) (Fin N) ℂ}
    {w : Site (SequenceAverages.N0 𝒢.S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : ∀ x, w x ∈ G.carrier)
    (h : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ q U A') (ha : PairArgs 𝒢.OD 𝒞.T (X.gs W) q U)
    (h₂ : PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (gaugePair 𝒢.S w q) U₂ A₂)
    (ha₂ : PairArgs 𝒢.OD 𝒞.T (X.gs W) (gaugePair 𝒢.S w q) U₂) (hq : 𝒢.PairReal q) : X.Ep 𝒱 hW (gaugePair 𝒢.S w q) = X.Ep 𝒱 hW q := by
  refine polyE_congr fun Z hZc hZ => ?_
  have hs := gset_mono (S := 𝒢.S) (n := n + 1) hZ
  obtain ⟨K, ψ, p, h3⟩ := hR.exists_stepRep hBr hr hγ (h.restrict hs 𝒢.step.lt_k)
  obtain ⟨K', ψ', p', h4⟩ := hR.exists_stepRep hBr hr hγ (h₂.restrict hs 𝒢.step.lt_k)
  unfold FluctStep.HW
  rw [dite_eq_left ⟨hZc, hZ⟩, dite_eq_left ⟨hZc, hZ⟩]
  exact X.Hp_gauge_real 𝒱 (hZ.trans hW) hZc (RepFam.one X hBr hQ (hR.radii_of hBr) h3 ((ha.anti hs).restrict hs))
    (RepFam.one X hBr hQ (hR.radii_of hBr) h4 ((ha₂.anti hs).restrict hs)) (mem_univ 0) (mem_univ 0) (pairReal_restrict hq) hw (restrictPairTo_gaugePair hs q w)

/-- **`𝖤(W; ·)` at the arguments of the classes** (see the module documentation), for a small number `γ` of the walks. -/
theorem Ep_along (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) : ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.γ ≤ γ₀ → P₀.ϱ ≤ ν.layer.ϱb → 2 * (27 + R₀.L) * R₀.L ^ ν.mc ≤ R₀.L ^ mM →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hW : W ⊆ X.ΛF) {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br →
      ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ →
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : V → PairOn (N := N) 𝒢.S (X.gs W)} {O : Set V}, IsOpen O →
        DifferentiableOn ℂ (fun v => pairCoords 𝒢.S (f v)) O → ∀ U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N,
        (∀ v ∈ O, (∃ A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (f v) U A') ∧ PairArgs 𝒢.OD 𝒞.T (X.gs W) (f v) U) →
          DifferentiableOn ℂ (fun v => X.Ep 𝒱 hW (f v)) O) ∧
      ∀ q U A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ q U A' →
        (∀ q' : PairOn (N := N) 𝒢.S (X.gs W), q'.1 = q.1 →
          (∀ b : XBonds 𝒢.S (X.gs W), IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) b.val.1 b.val.2 → q'.2 b = q.2 b) →
          (∀ b, q'.2 b ∈ G.lieC) → PairArgs 𝒢.OD 𝒞.T (X.gs W) q' U) →
        ∀ q' : PairOn (N := N) 𝒢.S (X.gs W), q'.1 = q.1 →
          (∀ b : XBonds 𝒢.S (X.gs W), IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) b.val.1 b.val.2 → q'.2 b = q.2 b) →
          (∀ b, q'.2 b ∈ G.lieC) → X.Ep 𝒱 hW q' = X.Ep 𝒱 hW q := by
  obtain ⟨γ₀, hγ₀, H⟩ := Hp_coords hG hGc hconn R₀ P₀ hP₀
  refine ⟨min γ₀ (1 / 128), lt_min hγ₀ (by norm_num), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hγ hϱ hM W hW Br hBr hQ a₀ a₁ hR
  have hj : n + 1 ≤ 𝒢.S.k := 𝒢.step.lt_k
  have hγ0 := hγ.trans (min_le_left _ _)
  have main : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : V → PairOn (N := N) 𝒢.S (X.gs W)} {O : Set V}, IsOpen O →
      DifferentiableOn ℂ (fun v => pairCoords 𝒢.S (f v)) O → ∀ U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) N,
      (∀ v ∈ O, (∃ A', PairSpaceRep (𝒢.Q.withBr Br hBr) (n + 1) (X.gs W) a₀ a₁ a₀ (f v) U A') ∧ PairArgs 𝒢.OD 𝒞.T (X.gs W) (f v) U) →
        DifferentiableOn ℂ (fun v => X.Ep 𝒱 hW (f v)) O := by
    intro V _ _ _ f O hO hf U hOm v₀ hv₀
    obtain ⟨⟨A', h⟩, -⟩ := hOm v₀ hv₀
    have hman : ∀ v ∈ O, f v ∈ PairManifold 𝒢.S G (X.gs W) := fun v hv => space_sub_manifold X.lieC ⟨U, (hOm v hv).1⟩
    obtain ⟨e, he, he0, hev⟩ := exists_coords_family hGc h.real_mem hO hf hman hv₀ (z₀ := h.coord)
      (hR.form_small hBr (hγ.trans (min_le_right _ _)) h) h.mkPair_coord
    have hA := X.Ep_analyticAt 𝒱 hW (e := e) (v₀ := v₀) (U := U) fun Z hZc hZ =>
      (H X 𝒱 hγ0 hϱ hM (hZ.trans hW) hZc hBr hQ hR (h.restrict (gset_mono hZ) hj)).2 (e := fun v => restrC hG (gset_mono hZ) (e v))
        (((restrC hG (gset_mono hZ)).analyticAt _).comp he) ((congrArg _ he0).trans (coord_restrict h (gset_mono hZ) hj).symm)
        (by
          filter_upwards [hev, hO.mem_nhds hv₀] with v hv hvO
          rw [← mkPair_restr (gset_mono hZ), hv]
          exact ((hOm v hvO).2.anti (gset_mono hZ)).restrict (gset_mono hZ))
    exact (hA.differentiableAt.congr_of_eventuallyEq (hev.mono fun v hv => (congrArg (X.Ep 𝒱 hW) hv).symm)).differentiableWithinAt
  refine ⟨main, fun q U A' h harg q' h1 h2 h3 => ?_⟩
  -- the line through the two pairs
  have hmem : ∀ b, q.2 b ∈ G.lieC := h.second_mem
  have hl3 : ∀ ζ : ℂ, ∀ b, (secondLine q q' ζ).2 b ∈ G.lieC := fun ζ b =>
    (G.lieCSubmodule hG).add_mem (hmem b) ((G.lieCSubmodule hG).smul_mem ζ ((G.lieCSubmodule hG).sub_mem (h3 b) (hmem b)))
  have hl2 : ∀ ζ : ℂ, ∀ b : XBonds 𝒢.S (X.gs W), IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs W)) b.val.1 b.val.2 →
      (secondLine q q' ζ).2 b = q.2 b := fun ζ b hb => by
    show q.2 b + ζ • (q'.2 b - q.2 b) = q.2 b
    rw [h2 b hb, sub_self, smul_zero, add_zero]
  have hc : Differentiable ℂ fun ζ => pairCoords 𝒢.S (secondLine q q' ζ) :=
    (differentiable_const (fun b : XBonds 𝒢.S (X.gs W) => (q.1 b : Matrix (Fin N) (Fin N) ℂ))).prodMk
      (differentiable_pi.2 fun b => (differentiable_const _).add (differentiable_id.smul_const _))
  have hd := main isOpen_univ hc.differentiableOn U fun ζ _ =>
    ⟨⟨A', RetainedSmallField.PairSpaceRep.congr_interior h rfl (hl2 ζ) (hl3 ζ)⟩, harg _ rfl (hl2 ζ) (hl3 ζ)⟩
  have hb : Bornology.IsBounded (range fun ζ => X.Ep 𝒱 hW (secondLine q q' ζ)) :=
    isBounded_iff_forall_norm_le.2 ⟨_, forall_mem_range.2 fun ζ => X.Ep_le 𝒱 hW _⟩
  have he := (differentiableOn_univ.1 hd).apply_eq_apply_of_bounded hb 1 0
  have e0 : secondLine q q' 0 = q := Prod.ext rfl (funext fun b => by
    show q.2 b + (0 : ℂ) • (q'.2 b - q.2 b) = q.2 b
    rw [zero_smul, add_zero])
  have e1 : secondLine q q' 1 = q' := Prod.ext h1.symm (funext fun b => by
    show q.2 b + (1 : ℂ) • (q'.2 b - q.2 b) = q'.2 b
    rw [one_smul, add_sub_cancel])
  rwa [e0, e1] at he

end WalkFamilies
end CoreLean

end
