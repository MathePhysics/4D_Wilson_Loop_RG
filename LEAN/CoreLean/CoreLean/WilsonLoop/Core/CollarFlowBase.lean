module

public import CoreLean.WilsonLoop.Core.FlowStateBase
public import CoreLean.WilsonLoop.Core.ReferenceCentreAverages
public import CoreLean.WilsonLoop.Core.ReferenceCentreDefined

/-!
# The conclusions of `lem:collar-flow`(i) at the end of the flow

Core, `lem:collar-flow`(i).  At `s = 1` the data of the path are `𝖣₁`.  If the bounds of the flow hold at `s = 1`,
all conclusions of (i) follow: the minimiser at `𝖣₁` is defined, its transform is `e^{ia₀𝔶}W₀`, `𝔶` and `g` have
the bounds `eq:flow`, on the bonds with no end in `Ω'₁` the factor `e^{ia₀𝔶}` is `e^{iE}e^{ia₀𝒜}`, and `e^{ia₀𝔶}W₀` is a
base with the constants of the Core, also in the form at each site.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_isCollarFlow_of_isFlowState`.

## References

* Core `lem:collar-flow`, `eq:flow`, `eq:flow-closeness`, `eq:base`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SmallFieldBlocks SequenceAverages SequenceIndex RetainedVariational WalkLocal LatticeKappa

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT}
  {he' : e' ≤ S.mT} {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The average of order zero is the value at the bond. -/
theorem complexAverages_zero_cast (Q : Config N S.size) (μ : Fin 4) (x : Site S.size) :
    S.complexAverages Q 0 μ (x.cast S.cellNum_zero.symm) = Q μ x := by
  rw [Scales.complexAverages_of_le _ (Nat.zero_le _)]
  change (Q.cast S.size_eq_nn) μ ((x.cast S.cellNum_zero.symm).cast
    (Scales.cellNum_eq_nn (Nat.zero_le _))) = Q μ x
  rw [Site.cast_cast, Config.cast_apply_cast]

namespace LocalisedSetting

/-- **The field `𝒜` at the bonds which start next to the support**: `a₀‖𝒜‖ ≤ e^{4Lδ}s`, if the norm of the source is
at most `s` on `Y'`. -/
theorem mul_norm_move_le_of_mem_plusSites [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {δ m : ℝ}
    (hδ : 0 ≤ δ) (hRM : 2 * S.L ≤ R' * S.L ^ e') {U : Config N S.size} {A : Form1 N S.size}
    (hm : ∀ x ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U A x ≤ m) {p : Site S.size} (hp : p ∈ 𝔖.plusSites) (μ : Fin 4) :
    S.spacing 0 * ‖A μ p‖ ≤ Real.exp (4 * S.L * δ) * m := by
  obtain ⟨-, hp₁⟩ := mem_plusSites.1 hp
  have hne : 𝔖.Y.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, infDinf_empty] at hp₁
    exact absurd hp₁ (by simp)
  obtain ⟨x, hx, hxp⟩ := exists_infDinf_eq p hne
  have h₁ : dinf x p ≤ 1 := by
    rw [hxp] at hp₁
    rw [dinf_comm]
    exact_mod_cast hp₁
  have h₂ : 𝔖.D'.siteDist x p ≤ 4 * S.L := by
    have h := 𝔖.D'.siteDist_le_of_dinf_le (c := 1) (x := x) (y := p) (by omega)
      (h₁.trans (by rw [one_mul]; exact Nat.one_le_pow _ _ S.L_pos))
    rwa [Nat.cast_one, mul_one] at h
  have h₃ := (le_weightedUnitNorm (𝔖 := 𝔖) (δ := δ) (U := U) (c := A) (x := x) hp).trans (hm x hx)
  have h₄ : S.spacing 0 * ‖A μ p‖ ≤ unitNorm U A (𝔖.D.spacingAt p) p :=
    (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos p).le μ)
  have h₅ : Real.exp (-(4 * S.L * δ)) * (S.spacing 0 * ‖A μ p‖) ≤ m := by
    refine le_trans (mul_le_mul (Real.exp_le_exp.2 ?_) h₄
      (mul_nonneg (S.spacing_pos 0).le (norm_nonneg _)) (Real.exp_pos _).le) h₃
    have h₆ := mul_le_mul_of_nonneg_left h₂ hδ
    linarith only [h₆]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (Real.exp_pos (4 * S.L * δ)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h₆

variable [NeZero N]

/-- **The conclusions of `lem:collar-flow` at the end of the flow** (Core, `lem:collar-flow`(i)): let the bounds of
the flow hold at `s = 1` for a transformation `g` which is `1` off `Ω'₁`.  Then the field `𝔶` of
`e^{ia₀𝔶}W₀ = U_{Y'}(𝖣₁)^g`, continued by `𝒜`, and `g` have all properties of (i).  The two bounds `eq:flow-closeness`
of (ii) enter as hypotheses on `𝔶`. -/
theorem exists_isCollarFlow_of_isFlowState [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {ν : FlowNumbers} (hν₀ : ν.a₀v = K.a₀v)
    (hν₁ : ν.a₁v = K.a₁v) (hνr : 0 < ν.radius) (hνb : 0 ≤ ν.bound) (hδ : 0 ≤ ν.rate)
    (hβ₁ : ν.βd < 1) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) :
    ∃ ϑ Cfl ϱ : ℝ, 0 < ϑ ∧ 0 ≤ Cfl ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L → 27 ≤ R' →
        L * K.R₂ * K.M₁ ≤ S.L ^ e' → ϱ ≤ (S.L : ℝ) ^ e' → S.L ≤ R * S.L ^ e →
        (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
        ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
        ∀ {t : ℝ}, 0 ≤ t → t ≤ ϑ → ∀ {U : SupportField G 𝔖.X}, IsReferenceField 𝔖 hG t U →
        ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν U Z →
        ∀ {τ₀ ϑ' : ℝ} {I : FlowArgument N S}, 0 ≤ ϑ' → ϑ' ≤ ϑ → 𝔖.IsFlowArgument hG ν ϑ' U Z τ₀ I →
        ∀ {g : Site S.size → (Mat)ˣ},
        𝔖.IsFlowState hG ν.rate ν.βd C c (U.extend 1).toConfig Z I 1 g →
        (∀ x ∈ 𝔖.Y, x ∉ 𝔖.D'.Ω 1 → g x = 1) → ∀ {y : Form1 N S.size},
        y = logForm I.config (𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ) g) → ∀ {Cβ : ℝ → ℝ},
        (∀ β : ℝ, 0 < β → β ≤ ν.βd → ∀ x ∈ 𝔖.Y,
          unitNorm (U.extend 1).toConfig (y - I.move) (𝔖.D.spacingAt x) x ≤
            Cβ β * (𝔖.D'.spacingAt x / 𝔖.D.spacingAt x) ^ β *
              (𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x +
                𝔖.dataNorm (ν.rate / 2) I.exponent x)) →
        (∀ β : ℝ, 0 < β → β ≤ ν.βd → ∀ x ∈ 𝔖.Y, ∀ m : ℝ,
          (∀ x' ∈ 𝔖.Y, d1 x' x ≤ S.L ^ 𝔖.D.toDomSeq.sc x →
            𝔖.holderUnitNorm ν.rate β (U.extend 1).toConfig I.move x' +
              𝔖.dataNorm (ν.rate / 2) I.exponent x' ≤ m) →
          𝔖.unitHolder β (U.extend 1).toConfig y x ≤ Cβ β * m) →
        𝔖.IsCollarFlow hG ν Cfl c Cβ U Z t τ₀ I y g := by
  obtain ⟨cM, KM, hcM, hKM, hdat⟩ := exists_isMoveOn_dataAt (N := N) hr hG L
  obtain ⟨ϑJ, CJ, ϱ₁, hϑJ, hCJ, hJ⟩ := hS.exists_current_expMul_le hL hK hν₀ hν₁ hνr hνb
  obtain ⟨ϑB, Cτ, ϱ₂, hϑB, hCτ, hbase⟩ := exists_isBaseRep_of_isFlowState (N := N) hr hG hL hK hS
    hν₀ hν₁ hνr hνb hδ hβ₁ hC hc
  obtain ⟨ϑ₄, hϑ₄, hav⟩ :=
    exists_complexAverages_minimiserAt_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  obtain ⟨ϑ₅, hϑ₅, hdef⟩ :=
    exists_isMinimiserAtDefined_of_reference (N := N) hr hG hL hK hν₀ hν₁ hνr hνb
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = nearFactor L ν.rate := ⟨_, rfl⟩
  have hF₁ : 1 ≤ F := by rw [hF]; exact one_le_nearFactor (by omega) hδ
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (4 * L * ν.rate) := ⟨_, rfl⟩
  have hE₀ : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hKM₀ : 0 < KM := zero_lt_one.trans_le hKM
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = min (min (1 / 256) (min cM ϑJ)) (min ϑ₄ ϑ₅) := ⟨_, rfl⟩
  have hq₀p : 0 < q₀ := by rw [hq₀]; positivity
  have hql := hq₀.le
  simp only [le_min_iff] at hql
  obtain ⟨⟨hq₁, hq₂, hq₃⟩, hq₄, hq₅⟩ := hql
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (C + 1) * F + 3 * (L : ℝ) ^ 2 + 2 * KM + E + 1 := ⟨_, rfl⟩
  have hCF : 0 ≤ (C + 1) * F := by positivity
  have hQ₁ : 1 ≤ Q := by rw [hQ]; linarith only [hCF, hKM₀, hE₀, sq_nonneg (L : ℝ)]
  have hcoef₀ : 0 ≤ 11000 * (F * (C + 1)) := by positivity
  have hcoef₁ : 0 ≤ CJ * (1 + KM + C + E) :=
    mul_nonneg hCJ (by linarith only [hKM₀, hC, hE₀])
  refine ⟨min ϑB (q₀ / Q), 11000 * (F * (C + 1)) + CJ * (1 + KM + C + E) + C + 1, max ϱ₁ ϱ₂,
    by positivity, by linarith only [hcoef₀, hcoef₁, hC], ?_⟩
  intro S e e' he he' R R' _ _ 𝔖 hSL hR' hsize hϱ hRM₁ hX heM₁ hsupp t ht htϑ U hU Z hZ τ₀ ϑ' I hϑ'
    hϑ'ϑ hI g hst hg₁ y hy Cβ hii₁ hii₂
  obtain rfl := hSL
  simp only [le_min_iff] at htϑ hϑ'ϑ
  -- the numbers
  have hQϑ {z : ℝ} (hz : z ≤ q₀ / Q) : Q * z ≤ q₀ := by
    rwa [← le_div_iff₀' (zero_lt_one.trans_le hQ₁)]
  have hQt := hQϑ htϑ.2
  have hQϑ' := hQϑ hϑ'ϑ.2
  have hle {a z : ℝ} (ha : a ≤ Q) (hz : 0 ≤ z) (hz' : Q * z ≤ q₀) : a * z ≤ q₀ :=
    (mul_le_mul_of_nonneg_right ha hz).trans hz'
  have hL₂ : (0 : ℝ) ≤ (S.L : ℝ) ^ 2 := sq_nonneg _
  have hC₁ : C + 1 ≤ (C + 1) * F := le_mul_of_one_le_right (by linarith only [hC]) hF₁
  have hϑq : ϑ' ≤ q₀ := by have := hle hQ₁ hϑ' hQϑ'; linarith only [this]
  have htq : t ≤ q₀ := by have := hle hQ₁ ht hQt; linarith only [this]
  have hτ₀ : τ₀ ≤ ϑ' := hI.le
  -- the sizes
  have hMc : K.R₂ * K.M₁ ≤ S.L ^ e' :=
    (Nat.mul_le_mul_right K.M₁ (Nat.le_mul_of_pos_left K.R₂ S.L_pos)).trans hsize
  have hfit : K.Fits 𝔖.D' :=
    { L_eq := rfl
      eM₁_le := K.eM₁_le_of_mul_le hMc
      R₂_mul_le := hMc.trans (Nat.le_mul_of_pos_left _ (by omega))
      ten_mul_lt := K.ten_mul_lt_of_mul_le hMc he' }
  have hmT : 2 ≤ S.mT := K.two_le_eM₁.trans (hfit.eM₁_le.trans he')
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hcol : 𝔖.D'.HasCollar 𝔖.Y := H.hasCollar
  have hRM := H.two_mul_L_le
  have hϱ' : ϱ₁ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) := by
    refine ((le_max_left _ _).trans hϱ).trans ?_
    have h₁ : S.L ^ e' ≤ R' * S.L ^ e' := Nat.le_mul_of_pos_left _ (by omega)
    exact_mod_cast h₁
  have hsc : ∀ x ∈ 𝔖.Y, ∀ p, d1 x p ≤ S.L ^ 𝔖.D'.toDomSeq.sc x → p ∉ 𝔖.Y →
      𝔖.D'.toDomSeq.sc x = 0 := fun x _ p hp hpY ↦ sc_eq_zero_of_notMem hcol hRM hp hpY
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have hUt := hU.mem_regularFields
  have h₀ := S.spacing_pos 0
  have hYX : bondsIn 𝔖.Y ⊆ bondsIn 𝔖.X := bondsIn_mono 𝔖.Y_subset_X
  have hsn : ‖((1 : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg zero_le_one]
  have hsrc := hI.isFlowSource
  have hrep := hI.isFlowBase.isBaseRep
  have hn (x : Site S.size) (hx : x ∈ 𝔖.Y) := hsrc.norm_le x hx
  have hn₀ (x : Site S.size) :
      0 ≤ 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x := add_nonneg weightedUnitNorm_nonneg dataNorm_nonneg
  have hform₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.form b.1 b.2‖ ≤ ϑ' :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) h₀.le).trans (hI.norm_le b hb)
  have hmove₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖I.move b.1 b.2‖ ≤ ϑ' :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) h₀.le).trans (hI.norm_le b hb)
  -- the configuration at the end
  obtain ⟨hWrep, -, hAd, -⟩ := hbase 𝔖 rfl hR' hsize ((le_max_right _ _).trans hϱ) hRM₁ hX hsupp ht
    htϑ.1 hU hZ hϑ' hϑ'ϑ.1 hI zero_le_one le_rfl hst
  obtain ⟨W, hW⟩ : ∃ W : Config N S.size, W = 𝔖.flowConfig hG Z I ((1 : ℝ) : ℂ) g := ⟨_, rfl⟩
  have hyb (x : Site S.size) (hx : x ∈ 𝔖.Y) : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig y x x
      (C * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
        𝔖.dataNorm ν.rate I.exponent x)) := by
    have h := hst.isFormBoundAt x hx
    rwa [mul_one, ← hy] at h
  have hyA (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) (hbY : b ∉ bondsIn 𝔖.Y) :
      y b.1 b.2 = I.move b.1 b.2 := by
    rw [hy, form_eq_smul_move hG hsn g hbY ((hmove₀ b hb).trans (by linarith only [hϑq, hq₁])),
      Complex.ofReal_one, one_smul]
  have hy₀ (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      S.spacing 0 * ‖y b.1 b.2‖ ≤ (C + 1) * ϑ' := by
    rw [hy]
    exact hst.mul_norm_form_le hG hC hϑ' (hϑq.trans (hq₁.trans (by norm_num))) zero_le_one le_rfl hn
      hmove₀ b hb
  have hyq : (C + 1) * ϑ' ≤ q₀ :=
    hle (by rw [hQ]; linarith only [hC₁, hL₂, hKM₀, hE₀]) hϑ' hQϑ'
  have hyl (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) : y b.1 b.2 ∈ G.lieC := by
    rw [hy]; exact hst.form_mem b hb
  have hWb (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      W b.1 b.2 = expMul (S.spacing 0 : ℂ) y I.config b.1 b.2 := by
    rw [hy, hW]; exact hst.eq_expMul b hb
  have hWY (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) : W b.1 b.2 =
      ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt ((1 : ℝ) : ℂ))).gauge g) b.1 b.2 := by
    rw [hW]; exact ite_eq_left hb
  -- the data at `s = 1`
  have hone : I.dataAt ((1 : ℝ) : ℂ) = I.data := by rw [Complex.ofReal_one]; exact I.dataAt_one
  have hdatI := hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htq.trans hq₂) hZ (q := ϑ') hϑ'
    (hϑq.trans hq₂) hrep hτ₀ hsrc (s := ((1 : ℝ) : ℂ)) (mul_le_of_le_one_left hϑ' hsn)
  have hKMq : KM * ϑ' ≤ q₀ := hle (by rw [hQ]; linarith only [hCF, hL₂, hKM₀, hE₀]) hϑ' hQϑ'
  have hmove : ∀ c : ℝ, q₀ ≤ c → ∀ i (hi : i ≤ S.k), G.IsMoveOn
      (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y) (Z.data.toComplex i) c
        (I.dataAt ((1 : ℝ) : ℂ) i) :=
    fun c hc i hi ↦ (hdatI.2 i hi).mono subset_rfl (hKMq.trans hc)
  have hdefM := hdef 𝔖 hfit hsupp (regularFields_mono (htq.trans hq₅) hUt) hZ (hmove ϑ₅ hq₅)
  have havM := hav 𝔖 hmT hfit hsupp (regularFields_mono (htq.trans hq₄) hUt) hZ (hmove ϑ₄ hq₄)
  -- the bonds with no end in `Ω'₁`
  have hlayer (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.Y) (h₁ : b.2 ∉ 𝔖.D'.Ω 1)
      (h₂ : b.2 + unit _ b.1 ∉ 𝔖.D'.Ω 1) :
      expU ((Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2) =
        expU (Complex.I • I.exponent 0 b.1 (b.2.cast S.cellNum_zero.symm)) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • I.move b.1 b.2) := by
    have hl : (b.1, b.2.cast S.cellNum_zero.symm) ∈ 𝔖.D'.layerBonds 0 (Nat.zero_le _) :=
      DomainSeq.mem_layerBonds_zero_cast_iff.2 ⟨h₁, h₂⟩
    have hbY : (b.1, b.2.cast S.cellNum_zero.symm) ∈ S.bondsWithin 0 (Nat.zero_le _) 𝔖.Y :=
      Scales.mem_bondsWithin.2 ⟨(S.centre_cells_zero_cast b.2).symm ▸ (mem_bondsIn.1 hb).1,
        (S.centre_cells_zero_cast_add_unit b.2 b.1).symm ▸ (mem_bondsIn.1 hb).2⟩
    have h₃ := havM 0 (Nat.zero_le _) _ hl hbY
    rw [complexAverages_zero_cast, hone, FlowArgument.data, complexAverages_zero_cast] at h₃
    have h₄ := hWY b hb
    rw [Config.gauge, hg₁ _ (mem_bondsIn.1 hb).1 h₁, hg₁ _ (mem_bondsIn.1 hb).2 h₂, inv_one, one_mul,
      mul_one, hone, h₃, hWb b (hYX hb)] at h₄
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2) * I.config b.1 b.2 =
      expU (Complex.I • I.exponent 0 b.1 (b.2.cast S.cellNum_zero.symm)) *
        (expU ((Complex.I * (S.spacing 0 : ℂ)) • I.move b.1 b.2) * I.config b.1 b.2) at h₄
    rw [← mul_assoc] at h₄
    exact mul_right_cancel h₄
  -- the form over the reference field
  have hB (b : Fin 4 × Site S.size) (hb : b ∈ bondsIn 𝔖.X) :
      logForm (U.extend 1).toConfig W b.1 b.2 = movedForm (S.spacing 0) y I.form b.1 b.2 := by
    have h₁ := (hy₀ b hb).trans (hyq.trans hq₁)
    have h₂ := (hform₀ b hb).trans (hϑq.trans hq₁)
    refine logForm_eq_of_eq_expU_mul ?_ ?_
    · rw [expU_movedForm (h₁.trans_lt (by norm_num)) (h₂.trans_lt (by norm_num)), hWb b hb, mul_assoc]
      exact congrArg (expU ((Complex.I * (S.spacing 0 : ℂ)) • y b.1 b.2) * ·) (hrep.eq b hb)
    · have h₄ := mul_norm_movedForm_le (S := S) (x := b.2) (μ := b.1) le_rfl h₁ h₂ le_rfl le_rfl
      linarith only [h₄, Real.log_two_gt_d9]
  have hformq (x : Site S.size) (hx : x ∈ 𝔖.Y) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig I.form x x τ₀ :=
    ⟨hrep.unitNorm_le x hx, hrep.gradIncrement_le x hx⟩
  have hsite (x : Site S.size) (hx : x ∈ 𝔖.Y) {τ : ℝ}
      (hτ : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig I.form x x τ) :
      𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig (logForm (U.extend 1).toConfig W) x x
        (11000 * (F * (C + 1)) * (𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move x +
          𝔖.dataNorm ν.rate I.exponent x) + τ) := by
    have h₂ := isFormBoundAt_movedForm_flow (𝔖 := 𝔖) (δ := ν.rate) (βd := ν.βd) hδ hβ₁ hRM₁
      (by omega) hX hsc hUg (y := y) (Y := I.form) (A := I.move) (E := I.exponent) (s := (1 : ℂ))
      (C := C + 1) (by rw [norm_one]; linarith only [hC])
      (fun b hb hbY ↦ (hyA b hb hbY).trans (one_smul ℂ _).symm)
      (fun z hz ↦ (hyb z hz).mono (mul_le_mul_of_nonneg_right (by linarith only) (hn₀ z))) hx
      (by
        rw [← hF, ← mul_assoc]
        refine (mul_le_mul_of_nonneg_left (hn x hx) (by positivity)).trans ?_
        refine (hle ?_ hϑ' hQϑ').trans (hq₁.trans (by norm_num))
        rw [hQ]; linarith only [hL₂, hKM₀, hE₀])
      ((hformq x hx).mono (hτ₀.trans (hϑq.trans (hq₁.trans (by norm_num)))))
      (fun p hp ↦ (unitNorm_near_le_of_values (𝔖 := 𝔖) hRM₁ hX hsc hUg hϑ'
        (fun z hz ↦ (hformq z hz).1.trans hτ₀) hform₀ hx hp).trans
          ((hle (by rw [hQ]; linarith only [hCF, hKM₀, hE₀]) hϑ' hQϑ').trans (hq₁.trans (by norm_num))))
    rw [← hF] at h₂
    have h₃ := h₂.add hτ
    rw [sub_add_cancel] at h₃
    exact (isFormBoundAt_congr_form hX hsc (fun b hb ↦ (hB b hb).symm) hx h₃).mono
      (by linarith only [])
  have hτpos (x : Site S.size) {c : Form1 N S.size} {x' : Site S.size} {τ : ℝ}
      (h : 𝔖.IsFormBoundAt ν.βd (U.extend 1).toConfig c x x' τ) : 0 ≤ τ :=
    (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans h.1
  rw [← hW] at hWrep
  refine
    { isDefined := by rw [← hone]; exact hdefM
      form_mem := hyl
      gauge_mem := hst.gauge_mem
      eq_expMul := fun b hb ↦ by
        rw [← hWb b (hYX hb), hWY b hb, hone]
      isFormBoundAt := fun x hx ↦ (hyb x hx).mono
        (mul_le_mul_of_nonneg_right (by linarith only [hcoef₀, hcoef₁]) (hn₀ x))
      norm_gauge_sub_one_le := fun x hx m hm ↦ by
        have h := hst.norm_gauge_sub_one_le x hx m hm
        rwa [mul_one] at h
      norm_Ad_le := fun x hx X ↦ ⟨(hAd x hx X).1.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)), (hAd x hx X).2.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))⟩
      gauge_eq_one := hg₁
      expU_form_eq := hlayer
      form_eq := fun b hb hbE ↦ ?_
      exists_form := ⟨logForm (U.extend 1).toConfig W, hWrep.form_mem,
        fun b hb ↦ (hWb b hb).symm.trans (hWrep.eq b hb), fun s hs x hx ↦ ?_,
        fun x hx τ _ hτ ↦ ?_⟩
      current_le := fun s hs x hx ↦ ?_
      unitNorm_sub_le := hii₁
      unitHolder_le := hii₂ }
  · by_cases hbY : b ∈ bondsIn 𝔖.Y
    · obtain ⟨h₁, h₂, h₃⟩ := hbE hbY
      have h₄ := hlayer b hbY h₁ h₂
      rw [h₃, smul_zero, expU_zero, one_mul] at h₄
      rw [hy, ← hW]
      refine logForm_eq_of_eq_expU_mul ?_ ?_
      · rw [hWb b hb, ← h₄]
        rfl
      · linarith only [hmove₀ b hb, hϑq, hq₁, Real.log_two_gt_d9]
    · exact hyA b hb hbY
  · have h₁ := hsite x hx (hformq x hx)
    have h₂ := hτpos x (hformq x hx)
    have h₃ : 0 ≤ s := (hn₀ x).trans (hs x hx)
    refine h₁.mono ?_
    have h₄ := mul_le_mul_of_nonneg_left (hs x hx) hcoef₀
    have h₅ := mul_nonneg (mul_nonneg hcoef₀ h₃) h₂
    have h₆ := mul_nonneg (mul_nonneg hcoef₁ h₃) h₂
    have h₇ := mul_nonneg (mul_nonneg hC h₃) h₂
    linarith only [h₄, h₅, h₆, h₇, mul_nonneg hcoef₁ h₃, mul_nonneg hC h₃, h₃, mul_nonneg h₃ h₂]
  · have hxx := hτ x hx ((Transports.d1_self x).trans_le (Nat.zero_le _))
    have h₁ := hsite x hx hxx
    have h₂ := hτpos x hxx
    have h₃ := hn₀ x
    refine h₁.mono ?_
    have h₅ := mul_nonneg (mul_nonneg hcoef₀ h₃) h₂
    have h₆ := mul_nonneg (mul_nonneg hcoef₁ h₃) h₂
    have h₇ := mul_nonneg (mul_nonneg hC h₃) h₂
    linarith only [h₅, h₆, h₇, mul_nonneg hcoef₁ h₃, mul_nonneg hC h₃, h₃, mul_nonneg h₃ h₂]
  · -- the current
    obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min s ϑ' := ⟨_, rfl⟩
    have hms : m ≤ s := hm ▸ min_le_left _ _
    have hmϑ : m ≤ ϑ' := hm ▸ min_le_right _ _
    have hnm (z : Site S.size) (hz : z ∈ 𝔖.Y) : 𝔖.weightedUnitNorm ν.rate (U.extend 1).toConfig I.move z +
        𝔖.dataNorm ν.rate I.exponent z ≤ m := hm ▸ le_min (hs z hz) (hn z hz)
    have hm₀ : 0 ≤ m := (hn₀ x).trans (hnm x hx)
    have hτ₀₀ : 0 ≤ τ₀ := hτpos x (hformq x hx)
    have hsrcm : 𝔖.IsFlowSource ν.rate m U I.move I.exponent :=
      ⟨hsrc.move_mem, hsrc.exponent_mem, hsrc.exponent_eq_zero, hnm⟩
    have hτm : τ₀ + m ≤ 2 * ϑ' := by linarith only [hτ₀, hmϑ]
    have h2KM : KM * (τ₀ + m) ≤ q₀ := by
      refine (mul_le_mul_of_nonneg_left hτm hKM₀.le).trans (le_trans (le_of_eq (by ring))
        (hle (a := 2 * KM) (by rw [hQ]; linarith only [hCF, hL₂, hE₀]) hϑ' hQϑ'))
    have hdatm := (hdat (S := S) rfl hmT 𝔖 (ν := ν) hRM hcol hU ht (htq.trans hq₂) hZ (q := τ₀ + m)
      (by positivity) ((le_mul_of_one_le_left (by positivity) hKM).trans (h2KM.trans hq₂)) hrep
      (by linarith only [hm₀]) hsrcm (s := ((1 : ℝ) : ℂ))
      ((mul_le_of_le_one_left hm₀ hsn).trans (by linarith only [hτ₀₀]))).2
    have hσq : (C + E) * m ≤ q₀ := (mul_le_mul_of_nonneg_left hmϑ (by positivity)).trans
      (hle (by rw [hQ]; linarith only [hC₁, hL₂, hKM₀]) hϑ' hQϑ')
    have h₁ := hJ 𝔖 hmT hfit (by have := S.L_pos; omega) hϱ' hsize hR' hsupp ht (htq.trans hq₃)
      hUt hZ hrep (fun b hb ↦ (hform₀ b hb).trans (hϑq.trans hq₃))
      (σ := (C + E) * m) (by positivity) (hσq.trans hq₃) (y := y) hyl (fun b hb hbp ↦ ?_)
      (η := KM * (τ₀ + m)) (by positivity) (h2KM.trans hq₃) (V := I.dataAt ((1 : ℝ) : ℂ))
      hdatm (g := g) hst.gauge_mem (fun x hx X ↦ (hAd x hx X).1.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)))
      (fun b hb ↦ (hWb b (hYX hb)).symm.trans (hWY b hb)) x hx
    · refine h₁.trans ?_
      have k₁ := mul_nonneg hCJ hKM₀.le
      have k₂ := mul_le_mul_of_nonneg_left hms k₁
      have k₃ := mul_le_mul_of_nonneg_left hms (mul_nonneg hCJ hC)
      have k₄ := mul_le_mul_of_nonneg_left hms (mul_nonneg hCJ hE₀.le)
      have k₅ : 0 ≤ s := hm₀.trans hms
      have k₆ := mul_nonneg hcoef₀ (by positivity : 0 ≤ t + τ₀ + s)
      have k₇ := mul_nonneg hC (by positivity : 0 ≤ t + τ₀ + s)
      have k₈ := mul_nonneg hCJ (by positivity : 0 ≤ τ₀ + s)
      have k₉ := mul_nonneg k₁ ht
      have k₁₀ := mul_nonneg (mul_nonneg hCJ hC) (by positivity : 0 ≤ t + τ₀)
      have k₁₁ := mul_nonneg (mul_nonneg hCJ hE₀.le) (by positivity : 0 ≤ t + τ₀)
      linarith only [k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, ht]
    · by_cases hbY : b ∈ bondsIn 𝔖.Y
      · have hz := (mem_bondsIn.1 hbY).1
        have k₁ : S.spacing 0 * ‖y b.1 b.2‖ ≤ 𝔖.D.spacingAt b.2 * ‖y b.1 b.2‖ :=
          mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)
        have k₂ := mul_norm_le_unitNorm (U := (U.extend 1).toConfig) (c := y) (x := b.2)
          (𝔖.D.spacingAt_pos b.2).le b.1
        have k₃ := mul_le_mul_of_nonneg_left (hnm b.2 hz) hC
        linarith only [k₁, k₂, k₃, (hyb b.2 hz).1, mul_nonneg hE₀.le hm₀]
      · rw [hyA b hb hbY]
        have k₁ := mul_norm_move_le_of_mem_plusSites (𝔖 := 𝔖) hδ hRM (U := (U.extend 1).toConfig)
          (A := I.move) (m := m) (fun z hz ↦ (le_add_of_nonneg_right dataNorm_nonneg).trans (hnm z hz))
          hbp b.1
        rw [← hE] at k₁
        linarith only [k₁, mul_nonneg hC hm₀]

end LocalisedSetting

end CoreLean.WilsonLoop
