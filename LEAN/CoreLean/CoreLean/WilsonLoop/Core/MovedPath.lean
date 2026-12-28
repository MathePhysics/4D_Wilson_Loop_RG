module

public import CoreLean.WilsonLoop.Core.LocalisedMovedGauge

/-!
# The configurations of the walks at real forms which are not small

Core, `lem:component-weight`(iv), proof, "The configurations of the walks at the pair". The configuration `(e^{ia₀𝒜(Z)}X)^{w(Z)}` of a walk (`IsMovedMinimiser`) is the minimal
configuration for the averages of `e^{iZ}F` when `Z` is a small form with values in `𝔤`. Here this is proved for all forms `Z` with values in `𝔤` in the domain of `𝒜`, if
the fields `e^{itZ}F`, `0 ≤ t ≤ 1`, have after a gauge transformation configurations of the walks of their own: both sides are real analytic in `t`, and they agree
near `0` (`IsMovedMinimiser.movedField_eq_transportedMinimiser`).
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks DomainSeq SeqDom SequenceAverages SequenceIndex MultiscaleAverages SequenceOperators PairConcrete RetainedGauge RetainedVariational WalkLocal BlockFormDirichlet

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {P : BoundaryNumbers G S e R} {Y : Finset (Site S.size)} {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The configurations of the walks are holomorphic in the form. -/
theorem IsMovedMinimiser.movedField_analyticAt {F : GField G S.size} {c C : ℝ} (hc0 : 0 < c)
    {𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} (h : IsMovedMinimiser D P Y n hn F c C 𝒜 w)
    {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat} (hZ : ∀ μ x, Z μ x ∈ G.lieC) (hZn : ‖Z‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 D.toSeqDom)) : AnalyticAt ℂ (fun Z => ((D.movedField P Y n hn F 𝒜 w Z μ x : GLN) : Mat)) Z := by
  obtain ⟨h1, h2, -⟩ := h.moved Z hZ c hc0 le_rfl hZn
  have h3 := (RelativeAverage.moveC_analyticAt (((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F)
    (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F)).extend 1).toConfig.cast D.size_eq_N0) (aC D.toSeqDom • 𝒜 Z) μ x).comp_of_eq (h1.fun_const_smul (c := aC D.toSeqDom)) rfl
  exact ((h2 x).fun_mul h3).fun_mul (RetainedUnit.units_inv_analyticAt (fun Z => w Z (x + unit _ μ)) (h2 _))

/-- The clause `real` of `IsMovedMinimiser` at one bond. -/
theorem IsMovedMinimiser.exists_real {F : GField G S.size} {c C : ℝ}
    {𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} (h : IsMovedMinimiser D P Y n hn F c C 𝒜 w) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, Z ρ z ∈ G.lie) → ‖Z‖ < δ →
      ∀ F' : GField G S.size, (F'.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z →
        IsRegularData P.hr (D.boundarySeq P Y n hn) Y (transportedData S P.hr P.𝔱 (D.Ω (n + 1)) n hn (fieldAverage S P.hr (n + 1) hn F')
          (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F')) P.a₁v ∧
        ∀ {μ : Fin 4} {x : Site S.size} (hx : (μ, x) ∈ bondsIn Y), D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) =
          (D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F') (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F') ⟨(μ, x), hx⟩ : GLN) := by
  obtain ⟨δ, hδ, hr⟩ := h.real
  refine ⟨δ, hδ, fun Z hZ hZn F' hF' => ?_⟩
  obtain ⟨g1, g2⟩ := hr Z hZ hZn F' hF'
  refine ⟨g1, fun {μ x} hx => ?_⟩
  have k1 := congrFun g2 (bondsInEquiv (D.boundarySeq P Y n hn).toSeqDom (D.boundarySeq P Y n hn).size_eq_N0 Y ⟨(μ, x), hx⟩)
  rw [SupportField.toSupported_bondsInEquiv] at k1
  exact k1

/-- **The configuration of a walk is the minimal configuration for the averages of `e^{iZ}F`** (see the module documentation). -/
theorem IsMovedMinimiser.movedField_eq_transportedMinimiser (hRM : 2 * S.L ≤ 27 * S.L ^ P.eMc) (hWL : (D.boundarySeq P Y n hn).ContainsLayerBlocks Y)
    (hW : (D.boundarySeq P Y n hn).ContainsΩOneBonds Y) {B₃ : ℝ} (hM : MinimalOrbit P.hr (D.boundarySeq P Y n hn) Y P.hG P.a₀v P.a₁v B₃) (ha₁ : 0 ≤ P.a₁v)
    (ha₀ : 0 ≤ P.a₀v) (hc : P.a₀v ≤ regAvgSmallConst G P.r S.L) (hY : (S.cells (n + 1) hn).IsUnion Y) (hΩ1 : (D.boundarySeq P Y n hn).Ω 1 ⊆ Y)
    (hΩ2 : (D.boundarySeq P Y n hn).Ω (n + 2) = ∅) {F : GField G S.size} {c C : ℝ} (hc0 : 0 < c)
    {𝒜 : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    {w : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN} (h : IsMovedMinimiser D P Y n hn F c C 𝒜 w)
    {Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat} (hZ : ∀ μ x, Z μ x ∈ G.lie) (hZn : ‖Z‖ < c * ((S.L : ℝ) ^ (n + 1))⁻¹)
    (hex : ∀ t ∈ Icc (0 : ℝ) 1, ∀ F₁ : GField G S.size, (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (t • Z) →
      ∃ (g : Site S.size → G.carrier) (c' C' : ℝ) (𝒜' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom))
        (w' : (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN), 0 < c' ∧ IsMovedMinimiser D P Y n hn (F₁.gauge g) c' C' 𝒜' w')
    {F₁ : GField G S.size} (hF₁ : (F₁.cast S.size_eq_nn).toConfig = AverageHolo.moveC (F.cast S.size_eq_nn).toConfig Z) {μ : Fin 4} {x : Site S.size}
    (hx : (μ, x) ∈ bondsIn Y) : D.movedField P Y n hn F 𝒜 w Z μ (x.cast D.size_eq_N0) =
      (D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn F₁) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) F₁) ⟨(μ, x), hx⟩ : GLN) := by
  have hG := P.hG
  have hρ : 0 < c * ((S.L : ℝ) ^ (n + 1))⁻¹ := mul_pos hc0 (inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _))
  have htZ : ∀ t : ℝ, ∀ μ x, (t • Z) μ x ∈ G.lie := fun t μ x => (GaugeGroup.lieSubmodule hG).smul_mem t (hZ μ x)
  -- the fields of the path
  choose Ft hFt hFtv using fun t : ℝ => exists_field_moveC F (htZ t)
  have hcast : ∀ {E E' : GField G S.size}, (E.cast S.size_eq_nn).toConfig = (E'.cast S.size_eq_nn).toConfig → E = E' := fun {E E'} h => by
    funext μ x
    have h1 := congrFun (congrFun h μ) (x.cast S.size_eq_nn)
    rw [GField.toConfig_cast, GField.toConfig_cast, Config.cast_apply_cast, Config.cast_apply_cast] at h1
    exact Subtype.ext h1
  have hF1 : Ft 1 = F₁ := hcast ((hFt 1).trans (by rw [one_smul, hF₁]))
  refine Units.ext (Matrix.ext fun i j => ?_)
  have hent : AnalyticOnNhd ℝ (fun M : Mat => M i j) univ := fun M _ =>
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt M).restrictScalars
  let f : ℝ → ℂ := fun t => ((D.movedField P Y n hn F 𝒜 w (t • Z) μ (x.cast D.size_eq_N0) : GLN) : Mat) i j
  let g : ℝ → ℂ := fun t => ((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn (Ft t)) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) (Ft t)) ⟨(μ, x), hx⟩ : GLN) : Mat) i j
  have hline : ∀ (Z : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) (t₀ t : ℝ), AnalyticAt ℝ (fun t : ℝ => (t - t₀) • Z) t := fun Z t₀ t =>
    (analyticAt_id.sub analyticAt_const).smul analyticAt_const
  have hf : AnalyticOnNhd ℝ f (Icc 0 1) := fun t ht => by
    have h1 := (h.movedField_analyticAt hc0 (Z := t • Z) (fun μ x => G.lie_subset_lieC (htZ t μ x)) (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hZn) μ (x.cast D.size_eq_N0)).restrictScalars (𝕜 := ℝ)
    have h2 : AnalyticAt ℝ (fun t : ℝ => t • Z) t := analyticAt_id.smul analyticAt_const
    exact (hent _ (mem_univ _)).comp (h1.comp_of_eq (f := fun t : ℝ => t • Z) h2 rfl)
  have hg : AnalyticOnNhd ℝ g (Icc 0 1) := fun t₀ ht₀ => by
    obtain ⟨g₀, c', C', 𝒜', w', hc', h'⟩ := hex t₀ ht₀ (Ft t₀) (hFt t₀)
    obtain ⟨δ, hδ, hr⟩ := h'.exists_real
    let Z₀ := cutAd Y g₀ Z
    have hZ₀ : ∀ t : ℝ, ∀ μ x, (t • Z₀) μ x ∈ G.lie := fun t μ x => (GaugeGroup.lieSubmodule hG).smul_mem t (cutAd_mem_lie Y g₀ hZ μ x)
    have hloc : ∀ᶠ t in 𝓝 t₀, g t = (((g₀ (D.stepCentre n hn x) : GLN)⁻¹ * D.movedField P Y n hn ((Ft t₀).gauge g₀) 𝒜' w' ((t - t₀) • Z₀) μ (x.cast D.size_eq_N0) *
        (g₀ (D.stepCentre n hn (x + unit _ μ)) : GLN) : GLN) : Mat) i j := by
      have hsm : ∀ᶠ t in 𝓝 t₀, ‖(t - t₀) • Z₀‖ < δ :=
        (hline Z₀ t₀ t₀).continuousAt.norm.eventually_lt continuousAt_const (by rw [sub_self, zero_smul, norm_zero]; exact hδ)
      filter_upwards [hsm] with t ht
      obtain ⟨E, hE, hEv⟩ := exists_field_moveC ((Ft t₀).gauge g₀) (hZ₀ (t - t₀))
      obtain ⟨g1, g2⟩ := hr _ (hZ₀ (t - t₀)) ht E hE
      have hFE : EqOnBondsIn Y (Ft t) (E.gauge fun y => (g₀ y)⁻¹) := fun b hb => by
        obtain ⟨hb1, hb2⟩ := mem_bondsIn.1 hb
        refine Subtype.ext ((hFtv t b.1 b.2).trans ?_)
        change _ = ((g₀ b.2)⁻¹ : GLN) * (E b.1 b.2 : GLN) * ((g₀ (b.2 + unit _ b.1) : GLN)⁻¹)⁻¹
        rw [hEv]
        have e1 : ((t - t₀) • Z₀) b.1 (b.2.cast S.size_eq_nn) = Ad (g₀ b.2 : GLN) ((t - t₀) • Z b.1 (b.2.cast S.size_eq_nn)) := by
          change (t - t₀) • cutAd Y g₀ Z b.1 (b.2.cast S.size_eq_nn) = _
          rw [cutAd_apply hb1 hb2]
          unfold Ad
          rw [Matrix.mul_smul, Matrix.smul_mul]
        rw [e1, ← Ad_smul, RelativeAverage.expU_Ad]
        change _ = _ * (_ * ((g₀ b.2 : GLN) * (Ft t₀ b.1 b.2 : GLN) * (g₀ (b.2 + unit _ b.1) : GLN)⁻¹)) * _
        rw [hFtv]
        have e2 : expU (Complex.I • t • Z b.1 (b.2.cast S.size_eq_nn)) = expU (Complex.I • (t - t₀) • Z b.1 (b.2.cast S.size_eq_nn)) *
            expU (Complex.I • t₀ • Z b.1 (b.2.cast S.size_eq_nn)) := by
          rw [← expU_add_of_commute]
          · rw [← smul_add, ← add_smul, sub_add_cancel]
          · exact (((Commute.refl (Z b.1 (b.2.cast S.size_eq_nn))).smul_left _).smul_right _ |>.smul_left _).smul_right _
        change expU (Complex.I • t • Z b.1 (b.2.cast S.size_eq_nn)) * _ = _ * (_ * ((g₀ b.2 : GLN) * (expU (Complex.I • t₀ • Z b.1 (b.2.cast S.size_eq_nn)) * _) * _)) * _
        rw [e2]
        group
      have hTM := transportedMinimiser_gauge_of_eqOnBondsIn hRM hWL hW hM ha₁ ha₀ hc hY hΩ1 hΩ2 (fun y => (g₀ y)⁻¹) hFE g1
      change ((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn (Ft t)) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) (Ft t)) ⟨(μ, x), hx⟩ : GLN) : Mat) i j = _
      rw [hTM, g2 hx]
      change (((g₀ (D.stepCentre n hn x) : GLN)⁻¹ * _ * ((g₀ (D.stepCentre n hn (x + unit _ μ)) : GLN)⁻¹)⁻¹ : GLN) : Mat) i j = _
      rw [inv_inv]
    refine AnalyticAt.congr ?_ (hloc.mono fun _ h => h.symm)
    have h1 := (h'.movedField_analyticAt hc' (Z := 0) (fun _ _ => (GaugeGroup.lieCSubmodule hG).zero_mem) (by
      rw [norm_zero]; exact mul_pos hc' (inv_pos.2 (pow_pos (by exact_mod_cast S.L_pos) _))) μ (x.cast D.size_eq_N0)).restrictScalars (𝕜 := ℝ)
    have h2 := h1.comp_of_eq (f := fun t : ℝ => (t - t₀) • Z₀) (hline Z₀ t₀ t₀) (by rw [sub_self, zero_smul])
    exact (hent _ (mem_univ _)).comp ((analyticAt_const.fun_mul h2).fun_mul analyticAt_const)
  have h0 : f =ᶠ[𝓝 0] g := by
    obtain ⟨δ, hδ, hr⟩ := h.exists_real
    have hsm : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • Z‖ < δ :=
      (continuous_id.smul continuous_const).norm.continuousAt.eventually_lt continuousAt_const (by change ‖(0 : ℝ) • Z‖ < δ; rw [zero_smul, norm_zero]; exact hδ)
    filter_upwards [hsm] with t ht
    exact congrArg (fun q : GLN => (q : Mat) i j) ((hr _ (htZ t) ht (Ft t) (hFt t)).2 hx)
  have h1 := hf.eqOn_of_preconnected_of_eventuallyEq hg (convex_Icc _ _).isPreconnected (left_mem_Icc.2 zero_le_one) h0 (right_mem_Icc.2 zero_le_one)
  change ((D.movedField P Y n hn F 𝒜 w ((1 : ℝ) • Z) μ (x.cast D.size_eq_N0) : GLN) : Mat) i j = _ at h1
  rw [one_smul] at h1
  rw [h1]
  change ((D.transportedMinimiser P Y n hn (fieldAverage S P.hr (n + 1) hn (Ft 1)) (fieldAverage S P.hr n (Nat.le_of_succ_le hn) (Ft 1)) ⟨(μ, x), hx⟩ : GLN) : Mat) i j = _
  rw [hF1]

end WilsonLoop

end CoreLean

end
