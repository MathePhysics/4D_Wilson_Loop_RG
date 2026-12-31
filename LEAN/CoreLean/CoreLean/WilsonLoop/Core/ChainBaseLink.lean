module

public import CoreLean.WilsonLoop.Core.ChainBaseAssembly
public import CoreLean.WilsonLoop.Core.ComparisonAverages
public import CoreLean.WilsonLoop.Core.LinkProductBounds

/-!
# The configuration of the chain at the data of its link

Core, `lem:frame-base`, `lem:link-product`, `def:evaluation-pairs`(ii).
On the original support the equation of the flow can be used directly.
The data of the link are the averages of the moved argument followed by
the exponent of the source.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField RetainedVariational SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
  {𝔖₁ : LocalisedSetting he R he' R'} {ν : FlowNumbers}
  {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t : ℝ}

open LocalisedSetting

omit [NeZero N] [CompactSpace G.carrier] in
/-- The two factors in the argument of the average defining the data of the link. -/
private theorem chainBaseInput {I : FlowArgument N S} {τ₀ s : ℝ}
    (hB : IsBaseRep 𝔖₁ hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config)
    (hs : 𝔖₁.IsFlowSource ν.rate s U I.move I.exponent) (hsmall : s + τ₀ ≤ 1 / 4194304) :
    ∃ P : Form1 N S.size,
      EqOnBondsIn 𝔖₁.Y (expMul (S.spacing 0 : ℂ) I.move I.config)
        (expMul (S.spacing 0 : ℂ) P (U.extend 1).toConfig) ∧
      (∀ d ∈ bondsIn 𝔖₁.Y, P d.1 d.2 ∈ G.lieC) ∧
      ∀ x ∈ 𝔖₁.Y, ∀ μ, 𝔖₁.D'.spacingAt x * ‖P μ x‖ ≤ 2 * (s + τ₀) := by
  let r : List (Form1 N S.size × ℝ) := [(I.move, s), (I.form, τ₀)]
  have hsum : (r.map Prod.snd).sum = s + τ₀ := by simp [r]
  have hr := hsum.trans_le hsmall
  have hu := (U.extend 1).isGField_toConfig
  have ha (x) : S.spacing 0 ≤ 𝔖₁.D.spacingAt x := S.spacing_monotone (Nat.zero_le _)
  have h (x) (hx : x ∈ 𝔖₁.Y) :
      ∀ i ∈ r, unitNorm (U.extend 1).toConfig i.1 (𝔖₁.D.spacingAt x) x ≤ i.2 := by
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · have h₀ := (le_add_of_nonneg_right dataNorm_nonneg).trans (hs.norm_le x hx)
      have h₁ := (le_weightedUnitNorm (𝔖₁.Y_subset_plusSites hx)).trans h₀
      simpa only [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] using h₁
    · rw [List.mem_singleton.1 hi]; exact hB.unitNorm_le x hx
  refine ⟨linkForm (S.spacing 0) Prod.fst r, ?_, ?_, ?_⟩
  · intro d hd
    have H := expU_linkForm (c := Prod.fst) hu (ha d.2) (h d.2 (mem_bondsIn.1 hd).1) hr d.1
    simp only [r, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at H
    rw [expMul, hB.eq d (bondsIn_mono 𝔖₁.Y_subset_X hd), expMul, expMul, ← mul_assoc]
    exact congrArg (· * (U.extend 1).toConfig d.1 d.2) H.symm
  · intro d hd
    have hb := bondsIn_mono 𝔖₁.Y_subset_X hd
    refine linkForm_mem_lieC (c := Prod.fst) hG hu (ha d.2) (h d.2 (mem_bondsIn.1 hd).1)
      hr d.1 ?_
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hs.move_mem d hb
    · rw [List.mem_singleton.1 hi]; exact hB.form_mem d hb
  · intro x hx μ
    have H := unitNorm_linkForm_le (c := Prod.fst) hu (ha x) (h x hx) hr
    rw [hsum] at H
    exact (mul_le_mul_of_nonneg_right (𝔖₁.spacingAt_le x) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖₁.D.spacingAt_pos x).le μ).trans H)

/-- The configuration of the link is a formed base. Here `γ₀` bounds the initial
gauge as in `lem:frame-base`. The equation at the link data suffices, even before
normalising the transformation on the determining set. -/
theorem HasSupportMovedMinimiser.exists_isFormedBase_of_isCollarFlow
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {S : Scales}, 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
      (𝔖₁ : LocalisedSetting he R he' R') {ν : FlowNumbers} {nb : BaseNumbers} {Mc : ℕ},
      K.Fits 𝔖₁.D' → 27 ≤ R' → L * K.R₂ * K.M₁ ≤ Mc → Mc ≤ S.L ^ e' →
      nb.ϱ ≤ 27 * (Mc : ℝ) → nb.Kd = Kd → nb.βd = ν.βd → 0 ≤ (1 + ν.βd) / 2 →
    ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖₁.IsSupport K.eM₁ heM₁ K.R₂ →
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
    ∀ {U : SupportField G 𝔖₁.X} {Z : MinimiserCentre G S} {t : ℝ},
      IsReferenceField 𝔖₁ hG t U → 𝔖₁.IsReferenceCentre hr hG ν U Z →
      restrict 𝔖₁.Y (U.extend 1) = axialMinimiser hr 𝔖₁.D' 𝔖₁.Y hG
        (TransportRule.mean S hr hG) K.a₀v K.a₁v (Data.averages hr (U.extend 1)) →
      0 ≤ t → (S.L : ℝ) ^ 2 * t ≤ regAvgSmallConst G r S.L →
      2 * ((S.L : ℝ) ^ 2 * t) ≤ nb.ε → Kd.Cd' * nb.ε ≤ K.a₁v → K.B₃ * nb.ε ≤ c →
      t ≤ c →
    ∀ {Cfl cg τ₀ s : ℝ} {Cβ : ℝ → ℝ} {I : FlowArgument N S}
      {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔖₁.IsCollarFlow hG ν Cfl cg Cβ U Z t τ₀ I y g →
      IsBaseRep 𝔖₁ hG ν.βd τ₀ (U.extend 1).toConfig I.form I.config →
      𝔖₁.IsFlowSource ν.rate s U I.move I.exponent →
      max ((1 + Cfl * s) * τ₀ + Cfl * s) (Cfl * (t + τ₀ + s)) ≤ nb.τ →
    ∀ {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)},
      (∀ l ≤ j, Λ l ⊆ 𝔖₁.D'.Ω l) → X ⊆ 𝔖₁.Y →
    ∀ {γ₀ : ℝ}, 0 ≤ cg → 0 ≤ s → 0 ≤ τ₀ → γ₀ ≤ 1 → cg * s ≤ 1 →
      (∀ x ∈ X, ‖(I.gauge x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ γ₀) →
      s + τ₀ ≤ 1 / 4194304 → 2 * (s + τ₀) ≤ c →
      let d := s + A * (2 * (s + τ₀))
      let γ := 2 * (cg * s) + γ₀
      d ≤ 1 / 16 → 3 / 2 * d ≤ Kd.Cd * nb.ε → 3 / 2 * d ≤ c →
      Kd.B₆ * (3 / 2 * d) ≤ c → 3 / 2 * d ≤ nb.η → γ ≤ c → 2 * γ ≤ nb.η →
      K.IsFormedBase hr hG nb S j Λ X (U.extend 1).toConfig
        (expMul (S.spacing 0 : ℂ) y I.config) := by
  obtain ⟨a, ha, H⟩ := hS.exists_isFormedBase_of_chainMove hK
  obtain ⟨b, A, hb, hA, F⟩ := exists_chainBaseAverages hr hG L
  refine ⟨min a b, A, lt_min ha hb, hA, ?_⟩
  intro S hmT e e' R R' he he' _ 𝔖₁ ν nb Mc hD hR hM hMc hϱ hd hβ hβ₀ heM₁ hT ha₀ ha₁
    U Z t hU hZ hmin ht htc hε hCd hBε ht' Cfl cg τ₀ s Cβ I y g hfl hbase hs hτ
    j Λ X hΛ hX γ₀ hcg hs₀ hτ₀ hγ₀ hcgs hg₀ hsmall hq d γ hd₁ hδε hδc hBδ hδη hγ hγη
  obtain ⟨P, heq, hmem, hsize⟩ := chainBaseInput hbase hs hsmall
  have hmove := F hD.L_eq hmT 𝔖₁ hD.two_mul_L_le (hT.toSupport.hasCollar hD.two_le_R₂_mul)
    hU hZ ht (ht'.trans (min_le_right _ _)) (by positivity) (hq.trans (min_le_right _ _))
    heq hmem hsize
  have hd₀ : 0 ≤ d := by unfold d; positivity
  refine H hmT 𝔖₁ hD hR hM hMc hϱ hd hβ hβ₀ hT ha₀ ha₁ hU hZ hmin ht htc hε hCd
    (hBε.trans (min_le_left _ _)) hfl hbase hs hτ hΛ hX hfl.isDefined
    (hfl.eq_expMul.symm.mono hX) (by positivity) hδε (hδc.trans (min_le_left _ _))
    (hBδ.trans (min_le_left _ _)) hδη ?_ (hγ.trans (min_le_left _ _)) hγη ?_
  · intro i hi u hu
    obtain ⟨hu₁, hu₂⟩ := mem_inter.1 hu
    obtain ⟨Y, hY, hn, he⟩ := hmove i hi u hu
    have hE := hs.exponent_mem i hi u hu₁ hu₂
    have hu' := (Scales.mem_bondsWithin.1 hu₂).1
    have hnorm : ‖I.exponent i u.1 u.2‖ ≤ s := by
      have h₀ := (le_add_of_nonneg_left weightedUnitNorm_nonneg).trans (hs.norm_le _ hu')
      simpa only [DomainSeq.siteDist_self, mul_zero, Real.exp_zero, one_mul] using
        (dataNorm_le_iff hs₀).1 h₀ i hi u hu₁ hu₂
    have hsum : ‖I.exponent i u.1 u.2‖ + ‖Y‖ ≤ d := add_le_add hnorm hn
    have hlim := hsum.trans hd₁
    have h₁ : ‖I.exponent i u.1 u.2‖ < 1 / 4 := by linarith only [hlim, norm_nonneg Y]
    have h₂ : ‖Y‖ < 1 / 4 := by linarith only [hlim, norm_nonneg (I.exponent i u.1 u.2)]
    refine ⟨_, psi_mem_lieC hG hE hY h₁ h₂,
      (norm_psi_le_mul (by linarith only [hlim])).trans
        (mul_le_mul_of_nonneg_left hsum (by norm_num)), ?_⟩
    rw [FlowArgument.data, he, ← mul_assoc]
    congr 1
    simpa using (expU_inv_smul_psi (X := I.exponent i u.1 u.2) (Y := Y) one_pos
      (by simpa using h₁) (by simpa using h₂)).symm
  · intro x hx
    refine ⟨hfl.gauge_mem x (hX hx), ?_⟩
    have h₁ := hfl.norm_gauge_sub_one_le x (hX hx) s (fun z hz _ ↦ hs.norm_le z hz)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hcg ((div_le_one (𝔖₁.D.spacingAt_pos _)).2
        (𝔖₁.spacingAt_le _))) hs₀)
    have H' := norm_mul_mul_sub_one_le_of_near
      (a := (1 : Matrix (Fin N) (Fin N) ℂ)) (x := 0) (by simp)
      h₂ (hg₀ x hx) hcgs hγ₀ (by simp)
    simpa only [one_mul, ← Units.val_mul, inv_mul_cancel_right, mul_zero, zero_add] using H'

end CoreLean.WilsonLoop

end
