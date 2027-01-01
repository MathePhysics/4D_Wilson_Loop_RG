module

public import CoreLean.WilsonLoop.Core.BaseCurrentSeen
public import CoreLean.WilsonLoop.Core.FlowStepCurve
public import CoreLean.WilsonLoop.Core.FlowStepDatumLift
public import CoreLean.WilsonLoop.Core.FlowStepLift

/-!
# The form of a step with a rotated form in the place of the move

The datum of a step of the flow is `Q(W)𝒜 + 𝔏(E + R)`, where the remainder `R` contains the difference of
`Ad_θ Ad_{e^{isE}}m_Γ(𝒜)` and `m_W(𝒜)`.  Its size is that of `θ - 1`, which is not small with a power of `b/a`.  For
a form `K = 𝒜 + ρ` in the place of `𝒜` in the second term the remainder is smaller, and since
`𝔏(m_W(ρ) - ∂Λ_Wρ) = Q(W)ρ` the form of the step is, on the bonds of `Y'`,
`δ = 𝓡𝒜 + 𝓡ρ + H₁𝔏(E + R_K - ∂Λ_Wρ)` (Core, `lem:collar-flow`, "(ii), the closeness").

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_dataDeriv_gaugedAverageDeriv`: `𝔏(m_W(K) - ∂Λ_WK) = Q(W)K` at the
  base of a step.
* `CoreLean.WilsonLoop.LocalisedSetting.flowForm_apply_eq_rotated`: the form of the step.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:response-identity`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal RetainedVariational
  RetainedGauge Blocks BlockFormDirichlet

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The identity `𝔏(m_W(K) - ∂Λ_WK) = Q(W)K`** (Core, `lem:collar-flow`) at the base `W = e^{ia₀A}U` of a step, for
data `V` which are the averages of `W` on the bonds of the layers in `Y'`, and for every form `K`. -/
theorem exists_dataDeriv_gaugedAverageDeriv (G : GaugeGroup N) [CompactSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 3 ≤ L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
      [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 2 ≤ S.mT →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e'),
      (𝔖.D'.reblock e₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y) →
      ∀ {t : ℝ}, 0 ≤ t → t ≤ c₀ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
      ∀ {A : Form1 N S.size}, (∀ b ∈ bondsIn 𝔖.Y, A b.1 b.2 ∈ G.lieC) →
      (∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A μ x‖ ≤ c₀) →
      ∀ {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ}, AnalyticAt ℂ (constraintPair V) (0, 0) →
      (∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        V c = layerData (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) c) →
      ∀ (K : Form1 N (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)),
      ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        dataDeriv V (gaugedAverageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) K) 0 c =
          Qseq (𝔖.D'.reblock e₁ he₁).toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
            ((𝔖.cutConfig (U.extend 1).toConfig A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) K c := by
  obtain ⟨c₁, hc₁, hmove⟩ := exists_constraintField_gaugedMove (N := N) G hG G.isClosed_mats
    ((L - 1) / 2) (by omega)
  obtain ⟨ρ, C, hρ, -, hcharts⟩ := exists_hasMoveCharts (N := N) G ((L - 1) / 2) (by omega)
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = min c₁ ρ := ⟨_, rfl⟩
  have hc₂p : 0 < c₂ := by rw [hc₂]; positivity
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨c₂ / (L : ℝ) ^ 2, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hmT hRM hcol e₁ he₁ hwide t ht htc U hU A hlie hsize V hpair hV K c hc
  subst hSL
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = c₂ / (S.L : ℝ) ^ 2 := ⟨_, rfl⟩
  have hs₀p : 0 < s₀ := by rw [hs₀]; positivity
  have hs₀L : (S.L : ℝ) ^ 2 * s₀ = c₂ := by rw [hs₀]; field_simp
  rw [← hs₀] at htc hsize
  have hts : (S.L : ℝ) ^ 2 * t ≤ c₂ := (mul_le_mul_of_nonneg_left htc (by positivity)).trans_eq hs₀L
  have hss : (S.L : ℝ) * s₀ ≤ c₂ :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ hL₁ two_ne_zero) hs₀p.le).trans_eq hs₀L
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - e₁)) * S.L ^ e₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hcol₁ : (𝔖.D'.reblock e₁ he₁).HasCollar 𝔖.Y := hcol
  have hh : hS (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.L - 1) / 2 := by
    have h₁ : S.L = 2 * hS (𝔖.D'.reblock e₁ he₁).toSeqDom + 1 :=
      SequenceAverages.L_eq (𝔖.D'.reblock e₁ he₁).toSeqDom
    omega
  rw [hc₂, le_min_iff] at hts hss
  -- the truncated form
  obtain ⟨T, hT⟩ : ∃ T : Form1 N (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom),
    T = Form1.cast hn (fun (μ : Fin 4) (z : Site S.size) ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then A μ z else 0) := ⟨_, rfl⟩
  have hcut : (𝔖.cutConfig (U.extend 1).toConfig A).cast hn =
      AverageHolo.moveC ((U.extend 1).toConfig.cast hn) (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T) := by
    rw [hT]; exact 𝔖.cutConfig_cast_eq (he₁ := he₁) rfl hn (U.extend 1).toConfig A
  have hTval (μ : Fin 4) (x : Site S.size) :
      T μ (x.cast hn) = if x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y then A μ x else 0 := by
    rw [hT]; exact Form1.cast_apply_cast hn _ μ x
  have hTl (μ : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) : T μ x ∈ G.lieC := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = x := ⟨x.cast hn.symm, Site.cast_cast_symm hn x⟩
    rw [hTval]
    split_ifs with h
    · exact hlie (μ, y) (mem_bondsIn.2 h)
    · exact (G.lieCSubmodule hG).zero_mem
  have hTs (μ : Fin 4) (x : Site (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom)) :
      vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom x * ‖T μ x‖ ≤ s₀ := by
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = x := ⟨x.cast hn.symm, Site.cast_cast_symm hn x⟩
    rw [hTval, ← DomainSeq.spacingAt_eq_vectorBlockSpacing (D := 𝔖.D'.reblock e₁ he₁) y]
    split_ifs with h
    · exact hsize y h.1 μ
    · rw [norm_zero, mul_zero]; exact hs₀p.le
  have hretained (b : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom) (hb : criticalRegularConstraintUses _ c b) :
      b ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y) :=
    retained_support_constraint_reads_inside (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) (S.toTorus 𝔖.Y)
      hwide hRM₁ c b hc hb
  have hΩ : SupportCollar (𝔖.D'.reblock e₁ he₁).toSeqDom (Site.cast hn '' (𝔖.Y : Set (Site S.size))) :=
    (𝔖.D'.reblock e₁ he₁).supportCollar_iff.2 hcol₁
  have hΩZ : Site.cast hn '' (𝔖.Y : Set (Site S.size)) ⊆ Site.cast hn '' (𝔖.X : Set (Site S.size)) :=
    Set.image_mono (Finset.coe_subset.2 𝔖.Y_subset_X)
  have hUc : LatticeKappa.IsGField G ((U.extend 1).toConfig.cast hn) :=
    (LatticeKappa.isGField_cast hn).2 (U.extend 1).isGField_toConfig
  have hB := hU.retainedBaseFieldBounds ht he₁
  have hgood := hmove (𝔖.D'.reblock e₁ he₁).toSeqDom hh hmT hRM₁ _ _ hΩ hΩZ ((U.extend 1).toConfig.cast hn) hUc
    t s₀ ht hs₀p hts.1 hss.1 hB T hTl hTs
  have hchart : HasMoveCharts G (𝔖.D'.reblock e₁ he₁).toSeqDom ((U.extend 1).toConfig.cast hn) T C :=
    hcharts (𝔖.D'.reblock e₁ he₁).toSeqDom hh ((U.extend 1).toConfig.cast hn) t ht hts.2 hUc
      (fun p hp ↦ determiningBlockPlaquetteChart_of_baseFieldBounds (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) hΩ hRM₁
        hΩZ ht hB hp) T
      fun μ x ↦ (hTs μ x).trans ((le_mul_of_one_le_left hs₀p.le hL₁).trans hss.2)
  rw [hcut]
  refine dataDeriv_averageDeriv_eq_of_uses hpair (fun b hb ↦ ?_) hchart.chart_move (fun b ↦ (hgood b).1)
    (hgood c).2.1 (hgood c).2.2 K
  rw [hV b (hretained b hb), hcut]

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}
  [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {e₁ : ℕ} {he₁ : e₁ ≤ e'}

/-- **The form of a step on the bonds of `Y'` with the form `K` in the place of `H` in the remainder** (Core,
`lem:collar-flow`, "(ii), the closeness"): `δ = 𝓡H + 𝓡(K - H) + H₁𝔏(E + R_K - ∂Λ_W(K - H))`. -/
theorem flowForm_apply_eq_rotated
    (hRM : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R * S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM)
    (hwide : SFBounds.WideDom (𝔖.D'.reblock e₁ he₁).toSeqDom
      ((𝔖.D'.reblock e₁ he₁).toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y))
    {U W : Config N S.size} {A A₂ H K : Form1 N S.size}
    {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ} {θ : Site S.size → (Mat)ˣ}
    {E : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat} {s : ℂ}
    (hQ : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      dataDeriv V (gaugedAverageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)) 0 c =
        Qseq (𝔖.D'.reblock e₁ he₁).toSeqDom (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
          ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) c)
    {μ : Fin 4} {x : Site S.size} (hx : (μ, x) ∈ bondsIn 𝔖.Y) :
    𝔖.flowForm hG he₁ U A A₂ W H V θ E s μ x =
      𝔖.response hG he₁ U A W H μ x + 𝔖.response hG he₁ U A W (K - H) μ x +
        𝔖.lift hG he₁ U A W (fun c ↦ dataDeriv V (fun b ↦
          E b + flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
            ((𝔖.cutConfig U A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            (fun z ↦ θ (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
            (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) E s b -
          (moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
              ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
              ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (bondStart b) -
            Ad (layerData (𝔖.D'.reblock e₁ he₁).toSeqDom
                ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) b)
              (moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
                ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
                ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (bondEnd b)))) 0 c) μ x := by
  obtain ⟨f, hf⟩ : ∃ f : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat, f = fun b ↦
      E b + flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (fun z ↦ θ (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
        (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) E s b -
      (moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (bondStart b) -
        Ad (layerData (𝔖.D'.reblock e₁ he₁).toSeqDom
            ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) b)
          (moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
            ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
            ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (bondEnd b))) := ⟨_, rfl⟩
  have hf₁ : (fun b ↦ E b + flowRemainder (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A₂).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (fun z ↦ θ (z.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0.symm))
        (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) E s b) =
      f + gaugedAverageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) := by
    funext b
    have h₁ : (K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 =
        K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 - H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0 := by
      funext μ z
      rw [Pi.sub_apply, Pi.sub_apply, Form1.cast_apply_eq, Form1.cast_apply_eq, Form1.cast_apply_eq, Pi.sub_apply,
        Pi.sub_apply]
    have h₂ : averageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) b.scale b.val.2.2
        (crd (𝔖.D'.reblock e₁ he₁).toSeqDom b.scale b.val.2.1)
        (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • (K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) =
        averageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) b.scale b.val.2.2
          (crd (𝔖.D'.reblock e₁ he₁).toSeqDom b.scale b.val.2.1)
          (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • K.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) -
        averageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
          ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) b.scale b.val.2.2
          (crd (𝔖.D'.reblock e₁ he₁).toSeqDom b.scale b.val.2.1)
          (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • H.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) := by
      rw [h₁, smul_sub, map_sub]
    rw [Pi.add_apply, hf, gaugedAverageDeriv, h₂]
    simp only [flowRemainder, bondStart, bondEnd]
    abel
  have hlin (d d' : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat) :
      dataDeriv V (d + d') 0 = dataDeriv V d 0 + dataDeriv V d' 0 := by
    unfold dataDeriv
    rw [← map_add, Prod.mk_add_mk, add_zero]
  rw [flowForm, hf₁, hlin, ← hf, Pi.add_apply, Pi.add_apply]
  -- the lift of the additional datum is the response to `K - H`
  have hz : (0 : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat) = fun _ ↦ 0 := rfl
  have h₁ : 𝔖.lift hG he₁ U A W (fun c ↦ (dataDeriv V f 0 + dataDeriv V
      (gaugedAverageDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig U A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)) 0) c) μ x =
      𝔖.response hG he₁ U A W (K - H) μ x + 𝔖.lift hG he₁ U A W (fun c ↦ dataDeriv V f 0 c) μ x := by
    rw [𝔖.lift_congr he₁ (d' := fun c ↦ Qseq (𝔖.D'.reblock e₁ he₁).toSeqDom (fun _ ↦ True)
        (fun W ↦ LogM (W : Mat)) (AverageHolo.moveC (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
          ((𝔖.cutForm A).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))
        ((K - H).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) c + dataDeriv V f 0 c) fun c hc ↦ ?_]
    · rw [lift, lift, response, Form1.cast_apply_eq, Form1.cast_apply_eq, Form1.cast_apply_eq]
      exact (continuedResponseOperator_add_dirichletH1_apply hRM hwide _ _
        (cast_mem_bondsOf_toTorus_iff.2 hx)).symm
    · rw [Pi.add_apply, hQ c hc, 𝔖.moveC_cast_cutForm, add_comm]
  exact (congrArg (fun Z ↦ 𝔖.response hG he₁ U A W H μ x + Z) h₁).trans (add_assoc _ _ _).symm

end CoreLean.WilsonLoop.LocalisedSetting

end

end
