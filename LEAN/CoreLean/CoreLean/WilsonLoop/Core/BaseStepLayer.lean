module

public import CoreLean.WilsonLoop.Core.BaseStepProduct
public import CoreLean.WilsonLoop.Core.ExplicitExcess
public import CoreLean.WilsonLoop.Core.SeqDomBridge
public import CoreLean.WilsonLoop.Core.LinkSource
public import CoreLean.ShortestExists

/-!
# The Hölder condition of a base in a lower layer

Core, `prop:membership-chain`, `eq:excess-hypothesis` and `eq:flow`.
Use the smaller spacing for both factors of the gradient and for
the distance. The constant radius of the Hölder condition obeys
the same growth inequality as the radii of the explicit conditions.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B E P : Form1 N S.size} {β k l h : ℝ} {j : ℕ} {x z : Site S.size}
  {γ : List (Bond S.size)}

/-- The step of the layer factors in `prop:membership-chain`. The number
`b` is the parameter of the layer factors, `β` the Hölder exponent. -/
theorem holderProductLayer {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
    {i m n : ℕ} {θ b τ : ℝ} (hL : 28 ≤ S.L) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1 / 4) (hτ : 0 ≤ τ)
    (hij : i ≤ j) (hjn : j ≤ n) (him : i ≤ m)
    (hU : IsGField G U) (hβ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hA : IsLinkBound U (S.spacing i) i β x A k)
    (hE : IsLinkBound U (S.spacing i) i β x E l)
    (hs : k + l ≤ 1 / 65536)
    (hB : ∀ y, d1 x y ≤ S.L ^ i → unitNorm U B (S.spacing i) y ≤ 1 / 2048)
    (hz : d1 x z ≤ S.L ^ i) (hγ : IsShortest x z γ)
    (hi : S.spacing m ^ 2 * gradIncrement U B x z γ ≤
      θ * layerFactor b n m * τ * ((d1 x z : ℝ) / S.L ^ m) ^ β)
    (ht : i = m → 32768 * (1 + τ) * (k + l) ≤
      min (b * θ / 2) ((1 - θ) * (1 - b)) * 2⁻¹ ^ (n - m) * τ)
    (ht' : i < m → 32768 * (1 + τ) * (k + l) ≤
      min (b * θ / 2) ((1 - θ) * (1 - b)) * τ) :
    S.spacing i ^ 2 * gradIncrement U
      (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)) x z γ ≤
      (if j < n then θ * layerFactor b j i else layerFactorPlus θ b n i) * τ *
        ((d1 x z : ℝ) / S.L ^ i) ^ β := by
  have hgr : RadiusGrowth (fun _ ↦ τ) := by
    intro p q hpq
    have ht₂ : (2 : ℝ) ^ 1 ≤ 2 ^ (q - p) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact le_mul_of_one_le_left hτ (by linarith)
  have room := layerFactor_mul_add_le (S := D.toSeqDom) hL hθ hθ₁ hb hb₁ hij hjn him
    (fun _ ↦ hτ) hgr ht ht'
  rw [D.sp_toSeqDom, D.sp_toSeqDom] at room
  have hq : 0 ≤ S.spacing i / S.spacing m :=
    (div_pos (S.spacing_pos i) (S.spacing_pos m)).le
  have hq₁ := (div_le_one (S.spacing_pos m)).2 (S.spacing_monotone him)
  have hc := layerFactor_nonneg (hb₁.trans (by norm_num)) n m
  have hc₁ := (mul_le_of_le_one_left hc hθ₁).trans (layerFactor_le_one hb n m)
  let r := S.spacing i / S.spacing m * (θ * layerFactor b n m * τ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hr₁ : r ≤ τ := (mul_le_of_le_one_left (by positivity) hq₁).trans
    (mul_le_of_le_one_left hτ hc₁)
  have hu : S.spacing i ^ 2 * gradIncrement U B x z γ ≤ r * ((d1 x z : ℝ) / S.L ^ i) ^ β := by
    have H := sp_pow_mul_le_of_le (S := D.toSeqDom) (k := 2) him (by norm_num)
      (T := gradIncrement U B x z γ) gradIncrement_nonneg (c := θ * layerFactor b n m * τ * ((d1 x z : ℝ) / S.L ^ m) ^ β)
        (by rw [D.sp_toSeqDom]; exact hi)
    rw [D.sp_toSeqDom, D.sp_toSeqDom, ← mul_assoc] at H
    have hL₁ : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
    refine H.trans (mul_le_mul_of_nonneg_left ?_ hr)
    gcongr
  have hx : d1 x x ≤ S.L ^ i := by simp [d1_self]
  have hk := (unitNorm_nonneg (S.spacing_pos i).le).trans (hA.1 x hx)
  have hl := (unitNorm_nonneg (S.spacing_pos i).le).trans (hE.1 x hx)
  refine (holderProduct hU hβ₁ hA hE hs hr hB hz hγ hu).trans
    (mul_le_mul_of_nonneg_right (le_trans (add_le_add le_rfl ?_) room) (by positivity))
  gcongr
/-- The comparison bound in a smaller unit (`lem:frame-base`).
Retain one power of the ratio for the room in a lower layer. -/
theorem IsLinkBound.smallerUnit {i : ℕ} (hA : IsLinkBound U (S.spacing j) j β x A k)
    (hβ : 0 ≤ β) (hi : i ≤ j) :
    IsLinkBound U (S.spacing i) i β x A (S.spacing i / S.spacing j * k) := by
  have ha := S.spacing_pos i
  have hb := S.spacing_pos j
  have hab := S.spacing_monotone hi
  have hl := Nat.pow_le_pow_right S.L_pos hi
  have hk := (unitNorm_nonneg hb.le).trans (hA.1 x (by simp [d1_self]))
  have hL : 1 ≤ (S.L : ℝ) := Nat.one_le_cast.2 S.L_pos
  constructor
  · intro y hy
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hA.1 y (hy.trans hl))
      (div_nonneg ha.le hb.le))
    unfold unitNorm
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_right hab
      (show 0 ≤ S.spacing i * S.spacing j *
        ‖fun q ↦ gradU (S.spacing 0 : ℂ) U A q y‖ by positivity)]
  · intro y hy γ hγ
    have H := hA.2 y (hy.trans hl) γ hγ
    rw [mul_assoc (S.spacing i / S.spacing j)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (H.trans ?_) (div_nonneg ha.le hb.le))
    · rw [div_mul_eq_mul_div, le_div_iff₀ hb]
      linarith only [mul_le_mul_of_nonneg_right hab
        (mul_nonneg (mul_nonneg ha.le hb.le)
          (gradIncrement_nonneg (U := U) (c := A) (x := x) (z := y) (γ := γ)))]
    · gcongr

/-- The source at the initial site suffices in the spacing of the
localised sequence (`eq:flow`). -/
theorem LocalisedSetting.IsCollarFlow.isLinkBound_linkSource [NeZero N]
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']
    {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput} {ν : FlowNumbers}
    {Cfl cg : ℝ} {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X}
    {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
    {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hf : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I E g)
    (hδ : 0 ≤ ν.rate) (hC : 0 ≤ Cfl) (hβ : 0 ≤ (1 + ν.βd) / 2)
    (hx : x ∈ 𝔖.Y) :
    IsLinkBound (V.extend 1).toConfig (𝔖.D'.spacingAt x) (𝔖.D'.toDomSeq.sc x)
      ((1 + ν.βd) / 2) x E
      (5 * (Cfl * 𝔖.linkSource ν.rate ((1 + ν.βd) / 2) (V.extend 1).toConfig I.move I.exponent x)) := by
  let V' := (V.extend 1).toConfig
  let i := 𝔖.D'.toDomSeq.sc x
  let m := Cfl * 𝔖.linkSource ν.rate ((1 + ν.βd) / 2) V' I.move I.exponent x
  have hU : IsGField G V' := (V.extend 1).isGField_toConfig
  have h := (hf.isFormBoundAt x hx).mono
    (mul_le_mul_of_nonneg_left (weightedUnitNorm_add_dataNorm_le_linkSource
      (β := (1 + ν.βd) / 2) hδ) hC)
  have ha := S.spacing_pos i
  have h₀ := S.spacing_pos 0
  have hL : (0 : ℝ) < S.L := Nat.cast_pos.2 S.L_pos
  have hu : unitNorm V' E (S.spacing i) x ≤ m :=
    (unitNorm_mono_unit ha.le (𝔖.spacingAt_le x)).trans h.1
  have hm := (unitNorm_nonneg ha.le).trans hu
  have inc (y) (hy : d1 x y ≤ S.L ^ i) (p) (hp : IsShortest x y p) :
      S.spacing i * S.spacing i * gradIncrement V' E x y p ≤
        m * ((d1 x y : ℝ) / S.L ^ i) ^ ((1 + ν.βd) / 2) :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le x) ha.le)
      gradIncrement_nonneg).trans (h.2 y (𝔖.mem_X_of_d1_le hx
        (hy.trans (Nat.pow_le_pow_right S.L_pos (𝔖.sc_le x)))) p hp hy)
  refine ⟨fun y hy ↦ ?_, fun y hy p hp ↦ (inc y hy p hp).trans
    (mul_le_mul_of_nonneg_right (by change m ≤ 5 * m; linarith only [hm]) (by positivity))⟩
  have gr (w) (hw : d1 x w ≤ S.L ^ i) (q : Fin 4 × Fin 4) :
      S.spacing i ^ 2 * ‖gradU (S.spacing 0 : ℂ) V' E q w‖ ≤ 2 * m := by
    obtain ⟨p, hp⟩ := exists_shortest x w
    have hinc := (inc w hw p hp).trans (mul_le_of_le_one_right hm (Real.rpow_le_one
      (by positivity) ((div_le_one (by positivity)).2 (by exact_mod_cast hw)) hβ))
    rw [← sq] at hinc
    have hn := norm_le_norm_sub_add (Ad (V'.hol p) (gradU (S.spacing 0 : ℂ) V' E q w))
      (gradU (S.spacing 0 : ℂ) V' E q x)
    rw [G.opNorm_Ad (hU.hol_mem p)] at hn
    refine (mul_le_mul_of_nonneg_left hn (sq_nonneg _)).trans ?_
    rw [mul_add, two_mul]
    exact add_le_add ((mul_le_mul_of_nonneg_left (norm_le_pi_norm
      (fun r ↦ Ad (V'.hol p) (gradU (S.spacing 0 : ℂ) V' E r w) -
        gradU (S.spacing 0 : ℂ) V' E r x) q) (sq_nonneg _)).trans hinc)
      ((sq_mul_norm_gradU_le_unitNorm ha.le q).trans hu)
  change unitNorm V' E (S.spacing i) y ≤ 5 * m
  refine (unitNorm_le_add ha.le (by positivity : 0 ≤ 3 * m) (by positivity)
    (fun μ ↦ ?_) (gr y hy)).trans (by linarith only)
  obtain ⟨p, hp⟩ := exists_shortest x y
  have hv := norm_transport_sub_le hU hp (f := E μ)
    (δ := S.spacing 0 * (2 * m / S.spacing i ^ 2)) fun w hw ν ↦ by
      rw [norm_Ad_sub_eq]
      exact mul_le_mul_of_nonneg_left
        ((le_div_iff₀' (sq_pos_of_pos ha)).2 (gr w (hw.trans hy) (ν, μ))) h₀.le
  have hd : S.spacing 0 * d1 x y ≤ S.spacing i := by
    rw [S.spacing_eq_pow_mul i, mul_comm]
    gcongr
    exact_mod_cast hy
  have hc : S.spacing i * ‖Ad (V'.hol p) (E μ y) - E μ x‖ ≤ 2 * m := by
    refine (mul_le_mul_of_nonneg_left hv ha.le).trans ?_
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hd hm]
  have ht := norm_le_norm_sub_add (Ad (V'.hol p) (E μ y)) (E μ x)
  rw [G.opNorm_Ad (hU.hol_mem p)] at ht
  linarith only [hc, (mul_norm_le_unitNorm ha.le μ).trans hu, mul_le_mul_of_nonneg_left ht ha.le]

end CoreLean.WilsonLoop

end
