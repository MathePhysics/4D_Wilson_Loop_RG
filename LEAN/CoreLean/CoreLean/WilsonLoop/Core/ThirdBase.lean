module

public import CoreLean.WilsonLoop.Core.RelativeHolder
public import CoreLean.WilsonLoop.Core.ChainBaseFlow
public import CoreLean.WilsonLoop.Core.MinimiserBase
public import CoreLean.WilsonLoop.Core.TwoMovesCurl

/-!
# The third configuration as a base

Core, `prop:third-configuration`, `lem:frame-base` and `def:chain-base`(iii).
Use the comparison on the common sequence for the third link.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticePaths Transports LatticeKappa AverageHolo RetainedVariational SequenceIndex

open RetainedSmallField

/-- The comparison data retained outside the second zone (`prop:third-configuration`).
Here `v` includes the transformation of the second link. -/
def DomainSeq.IsThirdComparison {N : ℕ} {G : GaugeGroup N} {S : Scales}
    {e R : ℕ} {he : e ≤ S.mT} (D : DomainSeq S e he R) (hG : G.LieInput)
    (X : Finset (Site S.size)) (W₂ c₁ : Config N S.size)
    (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (m d : ℝ) : Prop :=
  ∃ (V₂ : Config N S.size) (H : Form1 N S.size)
    (k v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ),
    (∃ T, X ⊆ T ∧ D.HasRelativeComparison G T V₂ H m) ∧
    D.IsCurrentMove hG X V₂ (fun _ ↦ d) H k c₁ ∧
    EqOnBondsIn X V₂ (W₂.gauge v) ∧ (∀ x ∈ X, w x = k x * v x) ∧
    (∀ x ∈ X, v x ∈ G.lieCStabilizer) ∧ (∀ x ∈ X, ∀ Z, ‖Ad (v x)⁻¹ Z‖ ≤ 4 * ‖Z‖)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : Scales}
  {a b f P Q M : ℕ} {ha : a ≤ S.mT} {hb : b ≤ S.mT} {hf : f ≤ S.mT}
  {𝔖₂ : LocalisedSetting ha P hb Q} {E : DomainSeq S f hf M}
  {X T : Finset (Site S.size)} {U V₂ W₂ c₁ W : Config N S.size}
  {v w k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {H B : Form1 N S.size}
  {m d τ βd : ℝ}

omit [NeZero N] in
/-- Retain the comparison at one parameter of `prop:chain-excess`. -/
theorem DomainSeq.HasRelativeComparison.isThirdComparison
    (h : E.HasRelativeComparison G T V₂ H m) {t : Site S.size → ℝ}
    (hc : E.IsCurrentMove hG T V₂ t H k c₁) (hX : X ⊆ T) (hd : ∀ x ∈ X, t x ≤ d)
    (he : EqOnBondsIn T V₂ (W₂.gauge v)) (hv : ∀ x ∈ T, v x ∈ G.lieCStabilizer)
    (hn : ∀ x ∈ X, ∀ Z, ‖Ad (v x)⁻¹ Z‖ ≤ 4 * ‖Z‖) :
    E.IsThirdComparison hG X W₂ c₁ (fun x ↦ k x * v x) m d :=
  ⟨V₂, H, k, v, ⟨T, hX, h⟩, hc.mono hX hd, he.mono hX, fun _ _ ↦ rfl,
    fun x hx ↦ hv x (hX hx), hn⟩

/-- The bound of the current in `lem:frame-base`(iii) from the current of the
second link and the comparison on the common sequence. -/
theorem DomainSeq.IsThirdComparison.relativeCurrent
    (h : E.IsThirdComparison hG X W₂ c₁ w m d) (he : EqOnBondsIn X c₁ (W.gauge w))
    (hd : d ≤ 1 / 4) {x : Site S.size} (hx : ∀ μ, (μ, x) ∈ innerBondsIn X)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ E.spacingAt x)
    (h₂ : p ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W₂ μ x‖ ≤ τ) :
    p ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ 8 * d + τ := by
  obtain ⟨V₂, H, k, v, -, hc, hv, hw, hg, hn⟩ := h
  have hx' := (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X (hx 0))).1
  have hstab (y) (hy : y ∈ X) : k y * v y ∈ G.lieCStabilizer :=
    mul_mem (G.complexified_le_lieCStabilizer hG (hc.gauge_mem_complexified y)) (hg y hy)
  obtain ⟨u, hu, heu⟩ := exists_forall_mem_lieCStabilizer_eqOn hstab
  have he' : EqOnBondsIn X c₁ (W.gauge u) :=
    he.trans (EqOnBondsIn.gauge (fun _ _ ↦ rfl) fun y hy ↦ (hw y hy).trans (heu y hy).symm)
  have hd₀ : 0 ≤ d := hc.bound_nonneg hx'
  have hτ := (by positivity : 0 ≤ p ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W₂ μ x‖).trans h₂
  rw [← le_div_iff₀' (by positivity)]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' (by positivity)).2 ?_
  have hJ := hc.norm_current_sub_le hv hg (by norm_num : (0 : ℝ) ≤ 4) (hn x hx')
    (hx μ) le_rfl (fun _ _ ↦ le_rfl) hd
  rw [current_congr_of_eqOnBondsIn (b := (μ, x)) _ hG he' (hx μ),
    current_gauge_of_mem_lieCStabilizer _ hG _ hu, AdF1, heu x hx', ← Ad_mul,
    inv_mul_cancel, Ad_one] at hJ
  refine (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ (current (S.spacing 0 : ℂ) hG W₂ μ x))
    (pow_pos hp 3).le).trans ?_
  rw [mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hp' 3)
    (norm_nonneg _)).trans (hJ.trans_eq (by ring)))
    ((mul_le_mul_of_nonneg_left (norm_le_pi_norm _ μ) (pow_pos hp 3).le).trans h₂)

omit [NeZero N] in
/-- A shorter spacing in `eq:link-product`. -/
theorem IsLinkBound.smallerSpacing {x : Site S.size} {r β : ℝ} {j j' : ℕ}
    (h : IsLinkBound U r j β x H m) (hr : 0 ≤ r) (hβ : 0 ≤ β) (hj : j' ≤ j) :
    IsLinkBound U r j' β x H m := by
  have hl := Nat.pow_le_pow_right S.L_pos hj
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  have hm := (unitNorm_nonneg hr).trans (h.1 x (by simp [d1_self]))
  refine ⟨fun y hy ↦ h.1 y (hy.trans hl), fun z hz γ hγ ↦ ?_⟩
  refine ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (S.spacing_monotone hj) hr)
    gradIncrement_nonneg).trans (h.2 z (hz.trans hl) γ hγ)).trans ?_
  gcongr

omit [NeZero N] in
/-- The logarithm of the two factors on the bonds, including those
outside the support of a finer setting (`lem:link-product`). -/
private theorem thirdProduct (hc : E.IsCurrentMove hG X V₂ (fun _ ↦ d) H k c₁)
    (he : EqOnBondsIn X c₁ (W.gauge w)) (hv : EqOnBondsIn X V₂ (W₂.gauge v))
    (hw : ∀ x ∈ X, w x = k x * v x) (hg : ∀ x ∈ X, v x ∈ G.lieCStabilizer)
    (hn : ∀ x ∈ X, ∀ Z, ‖Ad (v x)⁻¹ Z‖ ≤ 4 * ‖Z‖)
    (hB : IsBaseRep 𝔖₂ hG βd τ U B W₂) (hX : X ⊆ 𝔖₂.Y)
    (hd : d ≤ 1 / 32) (ht : τ < 1 / 4) :
    let A := movedForm (S.spacing 0) (AdF1 (fun y ↦ (v y)⁻¹) H) B
    EqOnBondsIn X W (expMul (S.spacing 0 : ℂ) A U) ∧
      ∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC := by
  let D := AdF1 (fun y ↦ (v y)⁻¹) H
  have hx' := hX.trans 𝔖₂.Y_subset_X
  have h₀ := S.spacing_pos 0
  have hD (x) (hx : x ∈ X) (μ) : S.spacing 0 * ‖D μ x‖ < 1 / 4 := by
    have ha := E.spacingAt_pos x
    have h₁ := (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H μ x) μ) ha.le).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans (hc.size_le x hx))
    refine (mul_le_mul (S.spacing_monotone (Nat.zero_le (E.toDomSeq.sc x))) (hn x hx _)
      (norm_nonneg _) ha.le).trans_lt ?_
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (h₁.trans hd) (by norm_num : (0 : ℝ) ≤ 4)).trans_lt
      (by norm_num)
  have hB' (x) (hx : x ∈ X) (μ) : S.spacing 0 * ‖B μ x‖ < 1 / 4 :=
    ((mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖₂.D.spacingAt_pos x).le μ).trans
        (hB.unitNorm_le x (hX hx)))).trans_lt ht
  constructor
  · intro b hb
    obtain ⟨hx, hy⟩ := mem_bondsIn.1 hb
    have e := (he b hb).symm.trans (hc.eq_gauge_moveC b hb)
    simp only [Config.gauge, moveC, Pi.smul_apply, mul_smul, hv b hb, hB.eq b (bondsIn_mono hx' hb),
      expMul, hw _ hx, hw _ hy] at e
    rw [expMul, expU_movedForm (hD _ hx _) (hB' _ hx _)]
    simp only [D, AdF1, ← Ad_smul, ← expU_conj, inv_inv]
    apply mul_left_cancel (a := w b.2)
    apply mul_right_cancel (b := (w (b.2 + unit _ b.1))⁻¹)
    rw [hw _ hx, hw _ hy, e]
    simp only [mul_smul]
    group
  · intro b hb
    have hx := (mem_bondsIn.1 hb).1
    let F := G.lieCSubmodule hG
    have hmem : D b.1 b.2 ∈ F :=
      G.Ad_mem_lieC_of_mem_lieCStabilizer (inv_mem (hg _ hx)) (hc.mem_lieC _ _)
    refine F.smul_mem _ (psi_mem_lieC hG (F.smul_mem _ hmem)
      (F.smul_mem _ (hB.form_mem _ (bondsIn_mono hx' hb))) ?_ ?_)
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      exact hD _ hx _
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      exact hB' _ hx _

/-- One form for every localised setting in the region of comparison,
as required by `def:chain-base`(iii). -/
theorem DomainSeq.IsThirdComparison.exists_thirdBaseRep [NeZero M]
    (h : E.IsThirdComparison hG X W₂ c₁ w m d) (he : EqOnBondsIn X c₁ (W.gauge w))
    (hU : IsGField G U) (hB : IsBaseRep 𝔖₂ hG βd τ U B W₂)
    (hX : X ⊆ 𝔖₂.Y) (hP : S.L ≤ P * S.L ^ a) (hM : 4 * S.L ≤ M * S.L ^ f)
    (hτ : 0 ≤ τ) (hm : 0 ≤ m) (hd : d ≤ 1 / 32)
    {q : ℝ} (hβ : 0 < (1 + βd) / 2) (hβ₁ : (1 + βd) / 2 < 1)
    (hs : 320 * relativeCost S ((1 + βd) / 2) m + (S.L : ℝ) ^ 2 * τ ≤ 1 / 4194304)
    (hq : 2 * (320 * relativeCost S ((1 + βd) / 2) m + (S.L : ℝ) ^ 2 * τ) ≤ q)
    (hj : 8 * d + τ ≤ q) :
    ∃ A : Form1 N S.size, ∀ {i i' R R' : ℕ} {hi : i ≤ S.mT} {hi' : i' ≤ S.mT}
      (𝔖 : LocalisedSetting hi R hi' R'), 𝔖.X ⊆ X →
      (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ E.toDomSeq.sc x) →
      (∀ x ∈ 𝔖.Y, 𝔖.D'.toDomSeq.sc x ≤ 𝔖₂.D'.toDomSeq.sc x) →
      (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ 𝔖₂.D.toDomSeq.sc x) →
      IsBaseRep 𝔖 hG βd q U A W := by
  have hcost := relativeCost_nonneg (S := S) hβ hβ₁ hm
  have ht : τ ≤ (S.L : ℝ) ^ 2 * τ :=
    le_mul_of_one_le_left hτ (one_le_pow₀ (Nat.one_le_cast.2 S.L_pos))
  have ht' : (S.L : ℝ) ^ 2 * τ ≤ 1 / 32 := by linarith only [hs, hcost]
  have hs' : 2 * relativeCost S ((1 + βd) / 2) m ≤ 1 / 4194304 := by
    linarith only [hs, hcost, ht, hτ]
  have hJ := h
  obtain ⟨V₂, H, k, v, ⟨T, hT, hr⟩, hc, hv, hw, hg, hn⟩ := h
  obtain ⟨heq, hmem⟩ := thirdProduct hc he hv hw hg hn hB hX hd
    ((ht.trans ht').trans_lt (by norm_num))
  let D := AdF1 (fun y ↦ (v y)⁻¹) H
  refine ⟨movedForm (S.spacing 0) D B, ?_⟩
  intro i i' R R' hi hi' 𝔖 hsub ha₁ hb₂ ha₂
  have hY := hsub.trans hX
  have hbase := hB.finer (𝔖 := 𝔖) hβ.le (𝔖.Y_subset_X.trans hY)
    (hY.trans 𝔖₂.Y_subset_X) (fun x hx ↦ S.spacing_monotone (ha₂ x hx))
    (fun x hx ↦ S.spacing_monotone (hb₂ x hx))
  have link (x) (hx : x ∈ 𝔖.Y) : IsLinkBound U (𝔖.D.spacingAt x) (𝔖.D'.toDomSeq.sc x)
      ((1 + βd) / 2) x (movedForm (S.spacing 0) D B) q := by
    have hunit (y) (hy : d1 x y ≤ S.L ^ 𝔖.D.toDomSeq.sc x) :
        unitNorm U B (𝔖.D.spacingAt x) y ≤ (S.L : ℝ) ^ 2 * τ := by
      have hl := ha₂ x hx
      have hp := hy.trans (Nat.pow_le_pow_right S.L_pos hl)
      have ha := (S.spacing_monotone hl).trans (𝔖₂.D.spacingAt_le_mul_spacingAt hP
        ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans hp)))
      exact (unitNorm_le_sq_mul (𝔖.D.spacingAt_pos x).le (𝔖₂.D.spacingAt_pos y).le
        (Nat.one_le_cast.2 S.L_pos) ha).trans (mul_le_mul_of_nonneg_left
          (hB.unitNorm_le y (hY (𝔖.mem_X_of_d1_le hx hy))) (sq_nonneg _))
    have hcube := (𝔖.unitCube_subset x hx).trans hsub
    have hb : IsLinkBound U (𝔖.D.spacingAt x) (𝔖.D'.toDomSeq.sc x)
        ((1 + βd) / 2) x B ((S.L : ℝ) ^ 2 * τ) := by
      have hl := Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)
      exact ⟨fun y hy ↦ hunit y (hy.trans hl), fun z hz γ hγ ↦
        (hbase.gradIncrement_le x hx z (𝔖.mem_X_of_d1_le hx (hz.trans hl)) γ hγ hz).trans
          (mul_le_mul_of_nonneg_right ht (by positivity))⟩
    have hr' := hr.isLinkBound_relative hM hm hβ hβ₁ hs' hU (hcube.trans hT)
      (ha₁ x hx) ((hv.trans (hB.eq.gauge (u := v) (v := v) (fun _ _ ↦ rfl) |>.mono
        (hX.trans 𝔖₂.Y_subset_X))).mono hcube)
      (fun y hy ↦ hn y (hcube hy)) (fun y hy ↦ (hunit y hy).trans ht')
    exact ((hr'.smallerSpacing (𝔖.D.spacingAt_pos x).le hβ.le (𝔖.sc_le x)).movedForm
      hb hU (𝔖.spacingAt_le x) hβ₁.le hs).mono hq
  refine ⟨heq.mono hsub, fun b hb ↦ hmem b (bondsIn_mono hsub hb),
    fun x hx ↦ (link x hx).1 x (by simp [d1_self]), fun x hx ↦ ?_,
    fun x hx z _ γ hγ hz ↦ (link x hx).2 z hz γ hγ⟩
  have hcube := (𝔖.unitCube_subset x hx).trans hsub
  exact (hJ.relativeCurrent he (hd.trans (by norm_num))
    (fun μ ↦ innerBondsIn_mono hcube (DomainSeq.mem_innerBondsIn_unitCube μ))
    (𝔖.D'.spacingAt_pos x) ((𝔖.spacingAt_le x).trans (S.spacing_monotone (ha₁ x hx)))
    (hbase.current_le x hx)).trans hj

end CoreLean.WilsonLoop

end
