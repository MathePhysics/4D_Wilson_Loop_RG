module

public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair
public import CoreLean.WilsonLoop.Core.LinkGeometry
public import CoreLean.WilsonLoop.Core.RelativeMoveAverage
public import CoreLean.WilsonLoop.Core.RotatedForm

/-!
# The function `E` of a link

In `lem:chain-link` the data `𝖥` of a link are written as `𝖥 = (𝖣^*)^υ` with `𝖣^*(c) = e^{iE(c)}M^i(e^{ia₀𝒜}W₀)(c)`.  This file defines the
function `E` by the logarithm and bounds it at one bond: `‖E(c)‖ ≤ 2‖E°(c)‖ + Cm`, if `N(𝐇; ·) ≤ m` on the sites of `S_∂` in the blocks of the ends
of `c`.

At a bond which is not a boundary bond, `e^{iE(c)}` is the product of `υ(c_-)⁻¹`, of `e^{iE°(c)}`, of `υ(c_+)` transported by the average, and of the
quotient of the two averages, which differ by the move by `χ𝐇`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.linkExponent`: the function `E`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_linkExponent_bound`: its bound at a bond of a layer of both sequences.

## References

* Core `lem:chain-link`, the proof, "The form of the data".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SmallFieldBlocks SequenceIndex LatticeKappa Transports

variable {N : ℕ} {G : GaugeGroup N}

/-- **The product of the four factors of `e^{iE}`** is `e^{iF}` with `‖F‖ ≤ ‖E°‖ + 12m`. -/
theorem exists_expU_eq_of_link (hG : G.LieInput) {Q : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hQ : Q ∈ G.complexified ⊔ G.carrier)
    (hQ₂ : ∀ X, ‖Ad Q X‖ ≤ 2 * ‖X‖) {l₁ l₂ Y E₀ : Matrix (Fin N) (Fin N) ℂ} (h₁ : l₁ ∈ G.lieC) (h₂ : l₂ ∈ G.lieC)
    (hY : Y ∈ G.lieC) (hE : E₀ ∈ G.lieC) {m : ℝ} (hm : m ≤ 1 / 1024) (n₁ : ‖l₁‖ ≤ m) (n₂ : ‖l₂‖ ≤ m) (nY : ‖Y‖ ≤ m)
    (nE : ‖E₀‖ ≤ 1 / 256) :
    ∃ F ∈ G.lieC, ‖F‖ ≤ ‖E₀‖ + 12 * m ∧
      (expU (Complex.I • l₁))⁻¹ * (expU (Complex.I • E₀) * Q) * expU (Complex.I • l₂) =
        expU (Complex.I • F) * (expU (Complex.I • Y) * Q) := by
  have hm₀ : 0 ≤ m := (norm_nonneg l₁).trans n₁
  have a₀ := norm_nonneg E₀
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hn₁ : ‖-l₁‖ ≤ m := by rw [norm_neg]; exact n₁
  have hnY : ‖-Y‖ ≤ m := by rw [norm_neg]; exact nY
  have hA : ‖Ad Q l₂‖ ≤ 2 * m := (hQ₂ l₂).trans (by linarith only [n₂])
  have p₁ : ‖-l₁‖ * ‖E₀‖ ≤ m * (1 / 256) := mul_le_mul hn₁ nE a₀ hm₀
  have p₂ : ‖Ad Q l₂‖ * ‖-Y‖ ≤ (2 * m) * (1 / 1024) := mul_le_mul hA (hnY.trans hm) (norm_nonneg _) (by linarith only [hm₀])
  have q₁ : ‖psi (-l₁) E₀‖ ≤ ‖E₀‖ + 2 * m :=
    (norm_psi_le' (hn₁.trans (by linarith only [hm])) (nE.trans (by norm_num))).trans (by linarith only [hn₁, p₁])
  have q₂ : ‖psi (Ad Q l₂) (-Y)‖ ≤ 4 * m :=
    (norm_psi_le' (hA.trans (by linarith only [hm])) (hnY.trans (by linarith only [hm]))).trans
      (by linarith only [hA, hnY, p₂, hm₀])
  have p₃ : ‖psi (-l₁) E₀‖ * ‖psi (Ad Q l₂) (-Y)‖ ≤ (3 / 512) * (4 * m) :=
    mul_le_mul (q₁.trans (by linarith only [nE, hm])) q₂ (norm_nonneg _) (by norm_num)
  refine ⟨psi (psi (-l₁) E₀) (psi (Ad Q l₂) (-Y)), ?_, ?_, ?_⟩
  · exact psi_mem_lieC hG (psi_mem_lieC hG ((G.lieCSubmodule hG).neg_mem h₁) hE (hn₁.trans_lt (by linarith only [hm]))
      (nE.trans_lt (by norm_num))) (psi_mem_lieC hG (GaugeGroup.Ad_mem_lieC_of_mem_sup hG hQ h₂)
        ((G.lieCSubmodule hG).neg_mem hY) (hA.trans_lt (by linarith only [hm])) (hnY.trans_lt (by linarith only [hm])))
      (q₁.trans_lt (by linarith only [nE, hm])) (q₂.trans_lt (by linarith only [hm]))
  · exact (norm_psi_le' (q₁.trans (by linarith only [nE, hm])) (q₂.trans (by linarith only [hm]))).trans
      (by linarith only [q₁, q₂, p₃, hm₀])
  · rw [← expU_mul_expU (A := psi (-l₁) E₀) (B := psi (Ad Q l₂) (-Y)) (by linarith only [q₁, q₂, nE, hm, hlog]),
      ← expU_mul_expU (A := -l₁) (B := E₀) (by linarith only [hn₁, nE, hm, hlog]),
      ← expU_mul_expU (A := Ad Q l₂) (B := -Y) (by linarith only [hA, hnY, hm, hlog]),
      ← Ad_smul, ← expU_conj, smul_neg, smul_neg, ← CoreLean.expU_inv, ← CoreLean.expU_inv]
    group

/-- The conditions of a move in a unit which is at most `κ` times as large. -/
theorem IsComplexMoveOn.rescale {S : Scales} {ρ t a a' κ : ℝ} (ha : 0 < a) (haa' : a ≤ a') (hκ : a' ≤ κ * a) (hρ : 0 ≤ ρ)
    {T : Finset (Site S.size)} {U : GField G S.size} {A H : Form1 N S.size}
    {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {W : Config N S.size} (h : IsComplexMoveOn G ρ t a T U A H k W) :
    IsComplexMoveOn G (κ ^ 2 * ρ) (κ * t) a' T U A H k W := by
  have ha' : 0 < a' := ha.trans_le haa'
  have hκ₁ : 1 ≤ κ := by
    by_contra! hlt
    linarith only [mul_lt_mul_of_pos_right hlt ha, haa', hκ]
  have hκ₀ : 0 ≤ κ := zero_le_one.trans hκ₁
  have hscale {x v : ℝ} (hx : 0 ≤ x) (hv : a * x ≤ v) : a' * x ≤ κ * v := by
    have h₁ := mul_le_mul_of_nonneg_right hκ hx
    have h₂ := mul_le_mul_of_nonneg_left hv hκ₀
    rw [mul_assoc] at h₁
    exact h₁.trans h₂
  refine ⟨fun q hq ↦ (h.plaq_le q hq).trans ?_, h.eqOn, fun b hb ↦ ⟨(h.base_le b hb).1, ?_⟩,
    fun b hb ↦ ⟨(h.form_le b hb).1, hscale (norm_nonneg _) (h.form_le b hb).2⟩, h.gauge_mem, h.gauge_le⟩
  · have h₁ : S.spacing 0 / a ≤ κ * (S.spacing 0 / a') := by
      rw [← mul_div_assoc, div_le_div_iff₀ ha ha']
      have h₂ := mul_le_mul_of_nonneg_left hκ (S.spacing_pos 0).le
      linarith only [h₂]
    have h₂ := pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le ha.le) h₁ 2
    have h₃ := mul_le_mul_of_nonneg_left h₂ hρ
    rw [mul_pow] at h₃
    linarith only [h₃]
  · refine (hscale (norm_nonneg _) (h.base_le b hb).2).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hκ₀ hκ₁) hρ

/-- **The averages of a configuration and of its move at a bond** (Core, `prop:relative-average-order`(vi)): under the conditions of a move with
the transformation `1`, if the average of `U` lies in `G`, then `M^i(e^{ia₀H}W)(b) = e^{iY}M^i(W)(b)` with `‖Y‖ ≤ Ct`, and `M^i(W)(b)` lies in the group
generated by `G^c` and `G`, with an at most doubling adjoint action. -/
theorem exists_complexAverage_move_eq_expU_mul [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {U : GField G S.size} {A H : Form1 N S.size}
      {W : Config N S.size} {t : ℝ}, 0 ≤ t → t ≤ ρ → ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)},
      IsComplexMoveOn G ρ t (S.spacing i) (S.bondCells hi b) U A H 1 W → S.complexAverage i hi U.toConfig b.1 b.2 ∈ G.carrier →
      (∃ Y ∈ G.lieC, ‖Y‖ ≤ C * t ∧ S.complexAverage i hi (moveC W (((S.spacing 0 : ℝ) : ℂ) • H)) b.1 b.2 =
        expU (Complex.I • Y) * S.complexAverage i hi W b.1 b.2) ∧
      S.complexAverage i hi W b.1 b.2 ∈ G.complexified ⊔ G.carrier ∧
        ∀ X, ‖Ad (S.complexAverage i hi W b.1 b.2) X‖ ≤ 2 * ‖X‖ := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨c, K, hc, hK, havg⟩ := exists_complexAverage_moveC_moveC_eq hG G.isClosed_mats hL
  have hK₁ : 0 < K + 1 := by linarith only [hK]
  refine ⟨min c (1 / (64 * (K + 1))), K + 1, by positivity, hK₁, ?_⟩
  intro S hS hmT U A H W t ht htρ i hi b h hU
  obtain ⟨hρc, hρK⟩ : min c (1 / (64 * (K + 1))) ≤ c ∧ min c (1 / (64 * (K + 1))) ≤ 1 / (64 * (K + 1)) :=
    ⟨min_le_left _ _, min_le_right _ _⟩
  have hρ₀ : 0 ≤ min c (1 / (64 * (K + 1))) := ht.trans htρ
  have hKρ : K * min c (1 / (64 * (K + 1))) ≤ 1 / 64 := by
    have h₁ := mul_le_mul_of_nonneg_left hρK hK₁.le
    have h₂ : (K + 1) * (1 / (64 * (K + 1))) = 1 / 64 := by field_simp
    linarith only [h₁, h₂, hρ₀]
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min c (1 / (64 * (K + 1))) := ⟨_, rfl⟩
  rw [← hρ] at h htρ hρc hρ₀ hKρ
  have hP : S.PlaqLeOnBlocks hi b U ρ :=
    (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hρ₀).2 fun q hq ↦ h.plaq_le q hq
  have hA : S.NormLeOnBlocks hi b (((S.spacing 0 : ℝ) : ℂ) • A) ρ :=
    Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦ (h.base_le (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2
  have hH : S.NormLeOnBlocks hi b (((S.spacing 0 : ℝ) : ℂ) • H) t :=
    Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦ (h.form_le (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2
  have hA₀ : S.NormLeOnBlocks hi b (((S.spacing 0 : ℝ) : ℂ) • A) c :=
    Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
      (h.base_le (ν, x) (mem_bondsIn.2 ⟨hx, hx'⟩)).2.trans hρc
  have h0 : S.NormLeOnBlocks hi b (((S.spacing 0 : ℝ) : ℂ) • (0 : Form1 N S.size)) c :=
    Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x _ _ ↦ by
      change S.spacing i * ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ c
      rw [norm_zero, mul_zero]; exact hc.le
  have hW : EqOnBondsIn (S.bondCells hi b) W (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) := fun d hd ↦ by
    have h₁ := h.eqOn d hd
    change W d.1 d.2 = 1 * moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A) d.1 d.2 * 1⁻¹ at h₁
    rw [h₁, one_mul, inv_one, mul_one]
  have hWH : EqOnBondsIn (S.bondCells hi b) (moveC W (((S.spacing 0 : ℝ) : ℂ) • H))
      (moveC (moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A)) (((S.spacing 0 : ℝ) : ℂ) • H)) := fun d hd ↦ by
    change _ * W d.1 d.2 = _ * moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • A) d.1 d.2
    rw [hW d hd]
  have hrad : S.blockRadius = (L - 1) / 2 := by unfold Scales.blockRadius; rw [hS]
  obtain ⟨Y, hY, hYn, e₁⟩ := havg hrad hmT (hn := hi) (U := U) (A := ((S.spacing 0 : ℝ) : ℂ) • A)
    (H := ((S.spacing 0 : ℝ) : ℂ) • H) (b := b) (α := ρ) (t := t) hρ₀ hρc (htρ.trans hρc) hP
    (fun d hd ↦ ⟨GaugeGroup.ofReal_smul_mem_lieC (h.base_le d hd).1 _, GaugeGroup.ofReal_smul_mem_lieC (h.form_le d hd).1 _⟩) hA₀ hH
  obtain ⟨Z, hZ, hZn, e₂⟩ := havg hrad hmT (hn := hi) (U := U) (A := ((S.spacing 0 : ℝ) : ℂ) • (0 : Form1 N S.size))
    (H := ((S.spacing 0 : ℝ) : ℂ) • A) (b := b) (α := ρ) (t := ρ) hρ₀ hρc hρc hP
    (fun d hd ↦ ⟨GaugeGroup.ofReal_smul_mem_lieC (G.lieCSubmodule hG).zero_mem _,
      GaugeGroup.ofReal_smul_mem_lieC (h.base_le d hd).1 _⟩) h0 hA
  have hU₀ : moveC U.toConfig (((S.spacing 0 : ℝ) : ℂ) • (0 : Form1 N S.size)) = U.toConfig := by
    funext μ x
    change expU (Complex.I • (((S.spacing 0 : ℝ) : ℂ) • (0 : Matrix (Fin N) (Fin N) ℂ))) * U.toConfig μ x = _
    rw [smul_zero, smul_zero, expU_zero, one_mul]
  rw [hU₀] at e₂
  have hM : S.complexAverage i hi W b.1 b.2 = expU (Complex.I • Z) * S.complexAverage i hi U.toConfig b.1 b.2 :=
    (Scales.complexAverage_congr hW).trans e₂
  refine ⟨⟨Y, hY, hYn.trans (by linarith only [ht]), ?_⟩, ?_, fun X ↦ ?_⟩
  · rw [Scales.complexAverage_congr hWH, e₁, Scales.complexAverage_congr hW]
  · rw [hM]
    exact mul_mem ((le_sup_left : G.complexified ≤ G.complexified ⊔ G.carrier) (expU_mem_complexified hG hZ))
      ((le_sup_right : G.carrier ≤ G.complexified ⊔ G.carrier) hU)
  · have hZ' : ‖Z‖ ≤ 1 / 64 := hZn.trans hKρ
    have h₁ := norm_Ad_expU_sub_self_le (Ad (S.complexAverage i hi U.toConfig b.1 b.2) X) (hZ'.trans (by norm_num))
    rw [G.opNorm_Ad hU] at h₁
    have h₂ := norm_sub_norm_le (Ad (expU (Complex.I • Z)) (Ad (S.complexAverage i hi U.toConfig b.1 b.2) X))
      (Ad (S.complexAverage i hi U.toConfig b.1 b.2) X)
    have h₃ := mul_le_mul_of_nonneg_left hZ' (norm_nonneg X)
    rw [G.opNorm_Ad hU] at h₂
    rw [hM, Ad_mul]
    linarith only [h₁, h₂, h₃, norm_nonneg X]

namespace LocalisedSetting

variable {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The hypotheses of `lem:chain-link` in the form in which its estimates use them**, with one bound `s` for the norms `N` of `𝔄` and `𝒜°` in the support and for the
sizes of the fields on every bond. -/
structure IsLinkInput (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y₀ : Finset (Site S.size)) (hG : G.LieInput) (βd t τ₀ s : ℝ) (U : SupportField G 𝔖.X)
    (J : LinkArgument N S) : Prop where
  isReferenceField : IsReferenceField 𝔖 hG t U
  isBaseRep : IsBaseRep 𝔖 hG βd τ₀ (U.extend 1).toConfig J.form J.config
  fluctuation_mem : ∀ b ∈ bondsIn 𝔖.X, J.fluctuation b.1 b.2 ∈ G.lieC
  inner_mem : ∀ b ∈ bondsIn 𝔖.X, J.inner b.1 b.2 ∈ G.lieC
  outer_mem : ∀ b ∈ bondsIn 𝔖.X, J.outer b.1 b.2 ∈ G.lieC
  inner_eq_zero : ∀ b ∈ bondsIn 𝔖.X, (b.2 ∈ 𝔖.boundarySites n Y₀ ∨ b.2 + unit _ b.1 ∈ 𝔖.boundarySites n Y₀) →
    J.inner b.1 b.2 = 0
  fluctuation_le : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig J.fluctuation (𝔖.D.spacingAt z) z ≤ s
  inner_le : ∀ z ∈ 𝔖.Y, unitNorm (U.extend 1).toConfig J.inner (𝔖.D.spacingAt z) z ≤ s
  norm_le : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * (‖J.outer b.1 b.2‖ + ‖J.inner b.1 b.2‖ + ‖J.fluctuation b.1 b.2‖) ≤ s

section Exponent

variable [NeZero R]

/-- **The function `E` of a link** (Core, `lem:chain-link`): `e^{iE(c)} = (υ(c_-)⁻¹𝖥(c)υ(c_+))M^i(e^{ia₀𝒜}W₀)(c)⁻¹`, with the logarithm near `1`. -/
def linkExponent (𝔖 : LocalisedSetting he R he' R') (n : ℕ) (Y₀ : Finset (Site S.size)) (χ : Site S.size → ℝ)
    (J : LinkArgument N S) : LayerValues (Matrix (Fin N) (Fin N) ℂ) S := fun i μ y ↦
  (-Complex.I) • LogM (((𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i μ y *
    (S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)

variable {𝔖 : LocalisedSetting he R he' R'} {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}
  {J : LinkArgument N S}

/-- The function `E` is determined by its exponential. -/
theorem linkExponent_eq {i : ℕ} {μ : Fin 4} {y : Site (S.cellNum i)} {F : Matrix (Fin N) (Fin N) ℂ}
    (hF : ‖F‖ < Real.log 2)
    (h : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i μ y =
      expU (Complex.I • F) * S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i μ y) :
    𝔖.linkExponent n Y₀ χ J i μ y = F := by
  rw [linkExponent, h, mul_inv_cancel_right, expU_val, LogM_exp (by rw [CoreLean.norm_I_smul]; exact hF), smul_smul,
    neg_mul, Complex.I_mul_I, neg_neg, one_smul]

/-- The data transformed by `υ⁻¹` at a bond. -/
theorem linkData_transform_apply {i : ℕ} (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)) :
    (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
      (𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre b.2))⁻¹ * 𝔖.linkData n Y₀ J i b.1 b.2 *
        𝔖.linkDataFactor n Y₀ J ((S.cells i hi).centre (b.2 + unit _ b.1)) := by
  rw [ComplexData.transform, dite_eq_left hi, inv_inv]

/-- **On a boundary bond `E = 0`**: there `υ(c_-)⁻¹𝖥(c)υ(c_+) = M^i(e^{ia₀𝒜}W₀)(c)`. -/
theorem IsLinkGeometry.transform_eq_of_mem_boundaryBonds (hgeo : 𝔖.IsLinkGeometry M₁ n Y₀)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ) {hG : G.LieInput} {βd t τ₀ s : ℝ} {U : SupportField G 𝔖.X}
    (hJ : 𝔖.IsLinkInput n Y₀ hG βd t τ₀ s U J) (hs : s ≤ 1 / 1024) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.boundaryBonds n Y₀ i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y) :
    (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
        S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 ∧
      𝔖.linkExponent n Y₀ χ J i b.1 b.2 = 0 := by
  have h₁ : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
      S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 := by
    rw [linkData_transform_apply hi, hgeo.linkData_eq_of_mem_boundaryBonds hχ hJ.inner_eq_zero
      (fun d hd ↦ (hJ.norm_le d hd).trans hs) hb hbY]
    group
  exact ⟨h₁, linkExponent_eq (by rw [norm_zero]; exact Real.log_pos one_lt_two)
    (by rw [h₁, smul_zero, expU_zero, one_mul])⟩

/-- **`υ = 1` at the sites of the support which are not in `S_∂`.** -/
theorem IsLinkGeometry.linkDataFactor_eq_one_of_notMem (hgeo : 𝔖.IsLinkGeometry M₁ n Y₀) {z : Site S.size}
    (hz : z ∈ 𝔖.Y) (hz' : z ∉ 𝔖.boundarySites n Y₀) : 𝔖.linkDataFactor n Y₀ J z = 1 :=
  linkDataFactor_eq_one fun i hi b hb ↦ by
    have h (h₁ : (S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z) : False :=
      hz' (Finset.mem_inter.2 ⟨𝔖.Y_subset_plusSites hz, (hgeo.block_subset i hi b hb z hz h₁ z rfl).2⟩)
    exact ⟨fun h₁ ↦ h (Or.inl h₁), fun h₁ ↦ h (Or.inr h₁)⟩

/-- **`E = E°` on a bond with no end in `S_∂`** (Core, `lem:chain-link`): there `υ = 1` at the two ends, and the cut-off vanishes on the blocks. -/
theorem IsLinkGeometry.transform_eq_of_notMem_bondsMeeting (hgeo : 𝔖.IsLinkGeometry M₁ n Y₀)
    (hχ : 𝔖.IsBoundaryCutoff M₁ n Y₀ χ) {hG : G.LieInput} {βd t τ₀ s : ℝ} {U : SupportField G 𝔖.X}
    (hJ : 𝔖.IsLinkInput n Y₀ hG βd t τ₀ s U J) (hs : s ≤ 1 / 1024) {i : ℕ} {hi : i ≤ S.k}
    {b : Fin 4 × Site (S.cellNum i)} (hb : b ∈ 𝔖.D'.layerBonds i hi) (hbY : b ∈ S.bondsWithin i hi 𝔖.Y)
    (hbS : b ∉ S.bondsMeeting i hi (𝔖.boundarySites n Y₀)) (hE : ‖J.exponent i b.1 b.2‖ < Real.log 2) :
    (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
        expU (Complex.I • J.exponent i b.1 b.2) *
          S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 ∧
      𝔖.linkExponent n Y₀ χ J i b.1 b.2 = J.exponent i b.1 b.2 := by
  have hends := Scales.mem_bondsWithin.1 hbY
  have hS := not_or.1 fun h ↦ hbS (Scales.mem_bondsMeeting.2 h)
  have hbB : b ∉ 𝔖.boundaryBonds n Y₀ i hi := fun h ↦ hbS (Finset.mem_inter.1 h).2
  have hfar (y : Site (S.cellNum i)) (hy : (S.cells i hi).centre y ∈ 𝔖.Y)
      (hy' : (S.cells i hi).centre y ∉ 𝔖.boundarySites n Y₀) (x : Site S.size) (hx : (S.cells i hi).cubeOf x = y) :
      x ∉ siteNbhd Y₀ᶜ (6 * S.L ^ e' * S.L ^ n) := fun h ↦ by
    refine hy' (Finset.mem_inter.2 ⟨𝔖.Y_subset_plusSites hy, ?_⟩)
    exact hgeo.isUnion i hi b hb hbY x h (CubeGrid.mem_sites.2 ((CubeGrid.cubeOf_centre (g := S.cells i hi) y).trans hx.symm))
  have hconf : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config)
      (expMul (S.spacing 0 : ℂ) J.inner J.before) := fun d hd ↦ by
    have hdc := (mem_bondsIn.1 hd).1
    have hdX : d ∈ bondsIn 𝔖.X := bondsIn_mono ((hgeo.cells_subset i hi b hb hbY).trans 𝔖.Y_subset_X) hd
    have h₁ : χ d.2 = 0 := hχ.eq_zero d.2 (mem_bondsIn.1 hdX).1 fun h ↦
      (S.mem_bondCells.1 hdc).elim (fun hc ↦ hfar b.2 hends.1 hS.1 d.2 hc (siteNbhd_mono subset_rfl (Nat.sub_le _ 1) h))
        fun hc ↦ hfar _ hends.2 hS.2 d.2 hc (siteNbhd_mono subset_rfl (Nat.sub_le _ 1) h)
    have h₂ := (hJ.norm_le d hdX).trans hs
    have h₃ := expU_linkMove (χ := χ) (J := J) (μ := d.1) (x := d.2) (by
      rw [h₁, Complex.ofReal_zero, zero_smul, norm_zero, zero_add]
      refine (mul_le_mul_of_nonneg_left ?_ (S.spacing_pos 0).le).trans h₂
      linarith only [norm_nonneg (J.outer d.1 d.2)])
    rw [h₁, Complex.ofReal_zero, zero_smul, smul_zero, expU_zero, one_mul] at h₃
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • linkMove χ J d.1 d.2) * J.config d.1 d.2 =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner d.1 d.2) *
        (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation d.1 d.2) * J.config d.1 d.2)
    rw [h₃, mul_assoc]
  have h₁ : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
      expU (Complex.I • J.exponent i b.1 b.2) *
        S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 := by
    rw [linkData_transform_apply hi, hgeo.linkDataFactor_eq_one_of_notMem hends.1 hS.1,
      hgeo.linkDataFactor_eq_one_of_notMem hends.2 hS.2, inv_one, one_mul, mul_one, linkData,
      ComplexData.piecewise_apply_of_notMem hi hbB, Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi,
      Scales.complexAverage_congr hconf]
  exact ⟨h₁, linkExponent_eq hE h₁⟩

/-- **The factors `υ` at the sites of the support** (Core, `eq:link-move`): `υ(z) = e^{iλ}` with `‖λ‖ ≤ Cm`, if `N(𝐇; ·) ≤ m` on the sites of `S_∂` in the block of
the given sequence which contains `z`. -/
theorem exists_linkDataFactor_eq_expU [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 256 ∧ 0 < C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)}, 𝔖.IsLinkGeometry M₁ n Y₀ →
      ∀ {βd t τ₀ s m : ℝ} {U : SupportField G 𝔖.X} {J : LinkArgument N S}, 𝔖.IsLinkInput n Y₀ hG βd t τ₀ s U J →
        0 ≤ t → t ≤ ρ → s ≤ ρ → τ₀ ≤ ρ → 0 ≤ m → m ≤ ρ → ∀ {z : Site S.size}, z ∈ 𝔖.Y →
        (∀ w ∈ 𝔖.boundarySites n Y₀, bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq z →
          unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ m) →
        ∃ l ∈ G.lieC, ‖l‖ ≤ C * m ∧ 𝔖.linkDataFactor n Y₀ J z = expU (Complex.I • l) := by
  obtain ⟨ρ, C, hρ, hρ', hC, h⟩ := exists_moveGauge_before_eq_expU (N := N) (G := G) hG L
  refine ⟨ρ, C, hρ, hρ', hC, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL h11 hmT hRM M₁ n Y₀ hgeo βd t τ₀ s m U J hJ ht htρ hs hτ hm hmρ z hz hHm
  by_cases hend : ∃ (i : ℕ) (hi : i ≤ S.k), ∃ b ∈ 𝔖.boundaryBonds n Y₀ i hi,
      (S.cells i hi).centre b.2 = z ∨ (S.cells i hi).centre (b.2 + unit _ b.1) = z
  · obtain ⟨i, hi, b, hb, hbz⟩ := hend
    have hblock := hgeo.block_subset i hi b hb z hz hbz
    obtain ⟨l, hl, hln, hlE⟩ := h (𝔖 := 𝔖) hSL h11 hmT hRM hJ.isReferenceField ht htρ hJ.isBaseRep hJ.fluctuation_mem hJ.outer_mem
      hJ.fluctuation_le hs hτ (w := z) (fun w hw ↦ (hblock w hw).1) hm hmρ fun w hw ↦ hHm w (Finset.mem_inter.2
        ⟨𝔖.Y_subset_plusSites (hblock w hw).1, (hblock w hw).2⟩) hw
    exact ⟨l, hl, hln, (ite_eq_left ⟨i, hi, b, hb, hbz⟩).trans hlE⟩
  · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rw [norm_zero]; exact mul_nonneg hC.le hm, ?_⟩
    rw [smul_zero, expU_zero]
    exact ite_eq_right hend

/-- **The bound of `E` at a bond of a layer of both sequences** (Core, the proof of `lem:chain-link`, "The form of the data"): there are `ρ > 0` and `C > 0`, depending on
`G` and `L` only, such that `υ(c_-)⁻¹𝖥(c)υ(c_+) = e^{iE(c)}M^i(e^{ia₀𝒜}W₀)(c)` with `E(c)` in `𝔤^c` and `‖E(c)‖ ≤ ‖E°(c)‖ + Cm`, if `N(𝐇; ·) ≤ m ≤ ρ` on the sites of `S_∂` in the blocks of
the bond and in the blocks of the given sequence at its two ends. -/
theorem exists_linkExponent_bound [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ ρ ≤ 1 / 4096 ∧ 0 < C ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R]
        {𝔖 : LocalisedSetting he R he' R'}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → 2 * S.L ≤ R * S.L ^ e →
      ∀ {M₁ n : ℕ} {Y₀ : Finset (Site S.size)} {χ : Site S.size → ℝ}, 𝔖.IsLinkGeometry M₁ n Y₀ →
        𝔖.IsBoundaryCutoff M₁ n Y₀ χ → 𝔖.D.Ω (n + 1) = ∅ → (∀ x ∈ 𝔖.Y, ∀ z, dinf z x ≤ 3 → z ∈ 𝔖.X) →
      ∀ {βd t τ₀ s m : ℝ} {U : SupportField G 𝔖.X} {J : LinkArgument N S}, 𝔖.IsLinkInput n Y₀ hG βd t τ₀ s U J →
        0 ≤ t → t ≤ ρ → s ≤ ρ → τ₀ ≤ ρ → 0 ≤ m → m ≤ ρ →
      ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, b ∈ 𝔖.D'.layerBonds i hi → b ∈ 𝔖.D.layerBonds i hi →
        b ∈ S.bondsWithin i hi 𝔖.Y → J.exponent i b.1 b.2 ∈ G.lieC → ‖J.exponent i b.1 b.2‖ ≤ ρ →
        (∀ w ∈ 𝔖.boundarySites n Y₀, (w ∈ S.bondCells hi b ∨
            bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre b.2) ∨
              bc 𝔖.D.toDomSeq w = bc 𝔖.D.toDomSeq ((S.cells i hi).centre (b.2 + unit _ b.1))) →
          unitNorm (U.extend 1).toConfig J.outer (𝔖.D.spacingAt w) w ≤ m) →
        𝔖.linkExponent n Y₀ χ J i b.1 b.2 ∈ G.lieC ∧
        ‖𝔖.linkExponent n Y₀ χ J i b.1 b.2‖ ≤ ‖J.exponent i b.1 b.2‖ + C * m ∧
        (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
          expU (Complex.I • 𝔖.linkExponent n Y₀ χ J i b.1 b.2) *
            S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1 / 4096, 1, by norm_num, le_rfl, one_pos, fun {S} {_ _ _ _ _ _} _ {_} hS ↦ absurd S.L_pos (by omega)⟩
  have hL₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL₀ : (0 : ℝ) < L := zero_lt_one.trans_le hL₁
  obtain ⟨ρ₁, C₁, hρ₁, -, hC₁, hυ⟩ := exists_linkDataFactor_eq_expU (N := N) (G := G) hG L
  obtain ⟨ρ₂, C₂, hρ₂, hC₂, havg⟩ := exists_complexAverage_move_eq_expU_mul (N := N) (G := G) hG L
  obtain ⟨c₀, hc₀, hfield⟩ := exists_fieldAverage_extend_eq_complexAverage (N := N) (G := G) hr L
  have hCl : 0 < C₁ + C₂ * (L * 2) := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min (min ρ₁ c₀) (min (min (1 / 4096) (ρ₂ / (10 * (L : ℝ) ^ 2)))
    (1 / (1024 * (C₁ + C₂ * (L * 2))))) := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by rw [hρ]; positivity
  have r₁ : ρ ≤ ρ₁ := hρ.le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have r₂ : ρ ≤ c₀ := hρ.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have r₃ : ρ ≤ 1 / 4096 := hρ.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have r₄ : 10 * ρ ≤ ρ₂ / (L : ℝ) ^ 2 := by
    have h₁ : ρ ≤ ρ₂ / (10 * (L : ℝ) ^ 2) :=
      hρ.le.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h₁ ⊢
    linarith only [h₁]
  have r₅ : (C₁ + C₂ * (L * 2)) * ρ ≤ 1 / 1024 := by
    have h₁ : ρ ≤ 1 / (1024 * (C₁ + C₂ * (L * 2))) := hρ.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁]
  clear hρ
  refine ⟨ρ, 12 * (C₁ + C₂ * (L * 2)), hρ₀, r₃, by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL h11 hmT hRM M₁ n Y₀ χ hgeo hχ hΩ hX βd t τ₀ s m U J hJ ht htρ hs hτ hm hmρ i hi b hb hbD hbY
    hE hEn hHm
  have hends := Scales.mem_bondsWithin.1 hbY
  have hcY : S.bondCells hi b ⊆ 𝔖.Y := hgeo.cells_subset i hi b hb hbY
  have hcX : S.bondCells hi b ⊆ 𝔖.X := hcY.trans 𝔖.Y_subset_X
  have hmeet : b ∈ S.bondsMeeting i hi (𝔖.D.Ω i) := by
    rw [DomainSeq.layerBonds_eq_sdiff] at hbD
    exact (Finset.mem_sdiff.1 hbD).1
  have hcΩ : S.bondCells hi b ⊆ 𝔖.D.Ω (i - 1) := 𝔖.D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hmeet
  have hUg : IsGField G (U.extend 1).toConfig := (U.extend 1).isGField_toConfig
  have ha₀ : 0 < S.spacing 0 := S.spacing_pos 0
  -- the factors at the two ends
  obtain ⟨l₁, hl₁, hln₁, hlE₁⟩ := hυ (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hJ ht (htρ.trans r₁) (hs.trans r₁) (hτ.trans r₁) hm (hmρ.trans r₁)
    hends.1 fun w hw hwz ↦ hHm w hw (Or.inr (Or.inl hwz))
  obtain ⟨l₂, hl₂, hln₂, hlE₂⟩ := hυ (𝔖 := 𝔖) hSL h11 hmT hRM hgeo hJ ht (htρ.trans r₁) (hs.trans r₁) (hτ.trans r₁) hm (hmρ.trans r₁)
    hends.2 fun w hw hwz ↦ hHm w hw (Or.inr (Or.inr hwz))
  -- the configuration `e^{ia₀𝒜°}𝐔` and its move by `χ𝐇`
  obtain ⟨J', hJ'⟩ : ∃ J' : LinkArgument N S, J' = { J with
    fluctuation := movedForm (S.spacing 0) J.inner J.fluctuation
    outer := fun μ x ↦ (χ x : ℂ) • J.outer μ x } := ⟨_, rfl⟩
  have hf' : J'.fluctuation = movedForm (S.spacing 0) J.inner J.fluctuation := by rw [hJ']
  have ho' : J'.outer = fun μ x ↦ (χ x : ℂ) • J.outer μ x := by rw [hJ']
  have hform' : J'.form = J.form := by rw [hJ']
  have hconf' : J'.config = J.config := by rw [hJ']
  have hsm (d : Fin 4 × Site S.size) (hd : d ∈ bondsIn 𝔖.X) : S.spacing 0 * ‖J.inner d.1 d.2‖ ≤ 1 / 4096 ∧
      S.spacing 0 * ‖J.fluctuation d.1 d.2‖ ≤ 1 / 4096 := by
    have h₁ := ((hJ.norm_le d hd).trans hs).trans r₃
    have h₂ := mul_nonneg ha₀.le (norm_nonneg (J.outer d.1 d.2))
    have h₃ := mul_nonneg ha₀.le (norm_nonneg (J.inner d.1 d.2))
    have h₄ := mul_nonneg ha₀.le (norm_nonneg (J.fluctuation d.1 d.2))
    constructor <;> linarith only [h₁, h₂, h₃, h₄]
  have hmove := isComplexMoveOn_before (𝔖 := 𝔖) (hG := hG) (ρ := ρ₂ / (L : ℝ) ^ 2) (s := 4 * s) (m := 2 * m) hJ.isReferenceField ht
    (by linarith only [htρ, r₄, hρ₀]) (J := J') (by rw [hform', hconf']; exact hJ.isBaseRep)
    (fun d hd ↦ by
      rw [hf']
      exact movedForm_mem_lieC hG (hJ.inner_mem d hd) (hJ.fluctuation_mem d hd) ((hsm d hd).1.trans (by norm_num))
        ((hsm d hd).2.trans (by norm_num)))
    (fun d hd ↦ by rw [ho']; exact (G.lieCSubmodule hG).smul_mem _ (hJ.outer_mem d hd))
    (fun z hz ↦ by
      have h₁ := hJ.inner_le z hz
      have h₂ := hJ.fluctuation_le z hz
      rw [hf']
      refine (unitNorm_movedForm_le (a := 𝔖.D.spacingAt z) hUg (S.spacing_monotone (Nat.zero_le _)) (h₁.trans (by linarith only [hs, r₃]))
        (h₂.trans (by linarith only [hs, r₃]))).trans (by linarith only [h₁, h₂]))
    (by linarith only [hs, r₃]) (by linarith only [hτ, r₃]) (by linarith only [hs, hτ, r₄]) hcY ((Nat.sub_le i 1).trans hi) hcΩ
    (fun z hz ↦ by
      rw [ho']
      rcases hχ.unitNorm_le hΩ hX (U.extend 1).toConfig J.outer (𝔖.Y_subset_plusSites (hcY hz)) with ⟨h₁, h₂⟩ | h₁
      · exact h₂.trans (mul_le_mul_of_nonneg_left (hHm z h₁ (Or.inl hz)) zero_le_two)
      · rw [h₁]; exact mul_nonneg zero_le_two hm)
  have hai : S.spacing i ≤ L * S.spacing (i - 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · exact le_mul_of_one_le_left ha₀.le hL₁
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi₀.ne'
      rw [Nat.succ_eq_add_one, Nat.add_sub_cancel, S.spacing_succ, hSL]
  have hmove' := hmove.rescale (S.spacing_pos (i - 1)) (S.spacing_monotone (Nat.sub_le i 1)) hai (by positivity)
  rw [mul_div_cancel₀ ρ₂ (pow_ne_zero 2 hL₀.ne')] at hmove'
  -- the average of the reference field
  have hUm : S.complexAverage i hi (U.extend 1).toConfig b.1 b.2 ∈ G.carrier := by
    rw [← hfield hSL 𝔖.D hRM hG ht (htρ.trans r₂) hJ.isReferenceField.mem_regularFields (U.restrict_extend 1) 1 hi b hmeet hcX]
    exact Subtype.prop _
  have hm₂ : (L : ℝ) * (2 * m) ≤ ρ₂ := by
    have h₁ : (10 * ρ) * (L : ℝ) ^ 2 ≤ ρ₂ := (le_div_iff₀ (by positivity)).1 r₄
    have h₂ : (L : ℝ) * (2 * m) ≤ (L : ℝ) ^ 2 * (2 * ρ) := by
      rw [sq]
      exact mul_le_mul (le_mul_of_one_le_left hL₀.le hL₁) (by linarith only [hmρ]) (by linarith only [hm]) (by positivity)
    have h₃ : 0 ≤ (L : ℝ) ^ 2 * ρ := by positivity
    linarith only [h₁, h₂, h₃]
  obtain ⟨⟨Y, hY, hYn, e₁⟩, hQ, hQ₂⟩ := havg hSL hmT (by positivity) hm₂ (hi := hi) (b := b) hmove' hUm
  -- the two configurations of the function `E`
  have hP : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) J.inner J.before) J'.before := fun d hd ↦ by
    have hdX := bondsIn_mono hcX hd
    have h₁ := expU_movedForm (A := J.inner) (A' := J.fluctuation) (μ := d.1) (x := d.2)
      ((hsm d hdX).1.trans_lt (by norm_num)) ((hsm d hdX).2.trans_lt (by norm_num))
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner d.1 d.2) *
        (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation d.1 d.2) * J.config d.1 d.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • J'.fluctuation d.1 d.2) * J'.config d.1 d.2
    rw [hf', hconf', h₁, mul_assoc]
  have hPH : EqOnBondsIn (S.bondCells hi b) (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config)
      (moveC J'.before (((S.spacing 0 : ℝ) : ℂ) • J'.outer)) := fun d hd ↦ by
    have hdX := bondsIn_mono hcX hd
    have hχI := hχ.mem_Icc d.2 (mem_bondsIn.1 hdX).1
    have h₁ := expU_linkMove (χ := χ) (J := J) (μ := d.1) (x := d.2) (by
      refine (mul_le_mul_of_nonneg_left ?_ ha₀.le).trans (((hJ.norm_le d hdX).trans hs).trans (r₃.trans (by norm_num)))
      have h₂ := norm_cutoff_smul_le hχI (J.outer d.1 d.2)
      linarith only [h₂])
    have h₂ := hP d hd
    change expU ((Complex.I * (S.spacing 0 : ℂ)) • linkMove χ J d.1 d.2) * J.config d.1 d.2 =
      expU (Complex.I • ((S.spacing 0 : ℂ) • J'.outer d.1 d.2)) * J'.before d.1 d.2
    have h₃ : Complex.I • ((S.spacing 0 : ℂ) • J'.outer d.1 d.2) =
        (Complex.I * (S.spacing 0 : ℂ)) • (χ d.2 : ℂ) • J.outer d.1 d.2 := by rw [ho', smul_smul]
    rw [← h₂, h₁, h₃]
    change _ = _ * (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner d.1 d.2) *
      (expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation d.1 d.2) * J.config d.1 d.2))
    rw [mul_assoc, mul_assoc]
  have hbB : b ∉ 𝔖.boundaryBonds n Y₀ i hi := fun h ↦ (Finset.mem_sdiff.1 (Finset.mem_inter.1 h).1).2 hbD
  have hCm : C₁ * m ≤ (C₁ + C₂ * (L * 2)) * m ∧ C₂ * (L * (2 * m)) ≤ (C₁ + C₂ * (L * 2)) * m := by
    have h₁ : 0 ≤ C₁ * m := by positivity
    have h₂ : 0 ≤ C₂ * (L * (2 * m)) := by positivity
    constructor <;> linarith only [h₁, h₂]
  obtain ⟨F, hF, hFn, hFE⟩ := exists_expU_eq_of_link hG hQ hQ₂ hl₁ hl₂ hY hE (m := (C₁ + C₂ * (L * 2)) * m)
    ((mul_le_mul_of_nonneg_left hmρ hCl.le).trans r₅) (hln₁.trans hCm.1) (hln₂.trans hCm.1) (hYn.trans hCm.2)
    (hEn.trans (r₃.trans (by norm_num)))
  have hdata : (𝔖.linkData n Y₀ J).transform (fun z ↦ (𝔖.linkDataFactor n Y₀ J z)⁻¹) i b.1 b.2 =
      expU (Complex.I • F) * S.complexAverages (expMul (S.spacing 0 : ℂ) (linkMove χ J) J.config) i b.1 b.2 := by
    rw [linkData_transform_apply hi, hlE₁, hlE₂, linkData, ComplexData.piecewise_apply_of_notMem hi hbB,
      Scales.complexAverages_of_le _ hi, Scales.complexAverages_of_le _ hi, Scales.complexAverage_congr hP,
      Scales.complexAverage_congr hPH, e₁]
    exact hFE
  have hEF : 𝔖.linkExponent n Y₀ χ J i b.1 b.2 = F := linkExponent_eq (by
    have h₁ := mul_le_mul_of_nonneg_left hmρ hCl.le
    have h₂ := Real.log_two_gt_d9
    linarith only [hFn, hEn, r₃, r₅, h₁, h₂]) hdata
  rw [hEF]
  exact ⟨hF, hFn.trans (by linarith only), hdata⟩

end Exponent

end LocalisedSetting

end CoreLean.WilsonLoop

end

end
