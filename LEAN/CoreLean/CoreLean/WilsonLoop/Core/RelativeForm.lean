module

public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The form between two smooth moves of one configuration

Core, `lem:two-moves-comparison`, `lem:product`: let `U₁ = (e^{ia₀H₁}V)^{w₁}` and `U₂ = (e^{ia₀H₂}V)^{w₂}` for a gauge field `V`. Then `U₂ = (e^{ia₀A}U₁)^{w₂w₁⁻¹}` with
`A = Ad_{w₁}(a₀⁻¹Ψ(a₀H₂, -a₀H₁))`, and `A` and its covariant differences at `U₁` are bounded by those of `H₂ - H₁` at `V`, because `Ψ(X, -X) = 0`.

* `norm_psi_neg_sub_le`: the change of `Ψ(X₂, -X₁)` is of the order of the difference `X₂ - X₁` and its change.
* `DomainSeq.relativeForm`: the form `A`, zero off the set of sites on which the moves are given.
* `DomainSeq.IsSmoothLayerMove.relative`: **the relative move of two smooth moves**, of the size of their difference.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The change of the exponent of a quotient** (Core, `lem:product`): `Ψ(X₂, -X₁)` vanishes for `X₁ = X₂`, so that its change is bounded by the difference of the two arguments and by the change of
this difference. -/
theorem norm_psi_neg_sub_le {X₁ X₂ X₁' X₂' : Mat} (h₁ : ‖X₁‖ ≤ 1 / 48) (h₂ : ‖X₂‖ ≤ 1 / 48) (h₁' : ‖X₁'‖ ≤ 1 / 48) (h₂' : ‖X₂'‖ ≤ 1 / 48) {p q s : ℝ} (hp : ‖X₂ - X₁‖ ≤ p) (hp' : ‖X₂' - X₁'‖ ≤ p)
    (hq₁ : ‖X₁' - X₁‖ ≤ q) (hq₂ : ‖X₂' - X₂‖ ≤ q) (hs : ‖(X₂' - X₁') - (X₂ - X₁)‖ ≤ s) : ‖psi X₂' (-X₁') - psi X₂ (-X₁)‖ ≤ 288 * p * q + 6 * s := by
  have hself (X : Mat) : psi X (-X) = 0 := by rw [psi_eq_Log, smul_neg, BakerCampbellHausdorff.exp_mul_exp_neg ℂ, LogM_one, smul_zero]
  have hn {X Y : Mat} (hX : ‖X‖ ≤ 1 / 48) (hY : ‖Y‖ ≤ 1 / 48) : ‖((X, -Y) : Mat × Mat)‖ ≤ 1 / 48 := max_le hX ((norm_neg Y).trans_le hY)
  have h := NearDataPsi.psi_second_diff_of_le (w₁ := (X₁, -X₁)) (w₂ := (X₂, -X₁)) (w₃ := (X₁', -X₁')) (w₄ := (X₂', -X₁')) (hn h₁ h₁) (hn h₂ h₁) (hn h₁' h₁') (hn h₂' h₁')
  have e₁ : ‖((X₂, -X₁) : Mat × Mat) - (X₁, -X₁)‖ ≤ p := by
    rw [Prod.mk_sub_mk, sub_self]; exact max_le hp (norm_zero.trans_le ((norm_nonneg _).trans hp))
  have e₂ : ‖((X₂', -X₁') : Mat × Mat) - (X₁', -X₁')‖ ≤ p := by
    rw [Prod.mk_sub_mk, sub_self]; exact max_le hp' (norm_zero.trans_le ((norm_nonneg _).trans hp))
  have e₃ : ‖((X₂', -X₁') : Mat × Mat) - (X₂, -X₁)‖ ≤ q := by
    rw [Prod.mk_sub_mk]; exact max_le hq₂ (by rw [neg_sub_neg, norm_sub_rev]; exact hq₁)
  have e₄ : ‖((X₂', -X₁') : Mat × Mat) - (X₂, -X₁) - (X₁', -X₁') + (X₁, -X₁)‖ ≤ s := by
    rw [Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_add_mk]
    refine max_le (le_of_eq_of_le (congrArg norm ?_) hs) (le_of_eq_of_le ?_ ((norm_nonneg _).trans hs))
    · change X₂' - X₂ - X₁' + X₁ = _; abel
    · change ‖-X₁' - -X₁ - -X₁' + -X₁‖ = 0
      rw [show -X₁' - -X₁ - -X₁' + -X₁ = 0 by abel, norm_zero]
  have hp₀ := (norm_nonneg _).trans hp
  refine (le_of_eq (congrArg norm (by simp [NearDataPsi.psiP, hself]))).trans (h.trans (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (max_le e₁ e₂) (by norm_num)) e₃ (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left e₄ (by norm_num))))

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **The form of the relative move** (Core, `lem:two-moves-comparison`): `Ad_{w₁}(a₀⁻¹Ψ(a₀H₂, -a₀H₁))` at the sites of `W`, and zero elsewhere. -/
def relativeForm (S : Scales) (W : Finset (Site S.size)) (H₁ H₂ : Form1 N S.size) (w₁ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) : Form1 N S.size := fun μ x ↦
  if x ∈ W then Ad (w₁ x) (movedForm (S.spacing 0) H₂ (-H₁) μ x) else 0

variable {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V U₁ U₂ : Config N S.size} {t₁ t₂ κ : Site S.size → ℝ} {H₁ H₂ : Form1 N S.size}
  {w₁ w₂ : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The relative move of two smooth moves** (Core, `lem:two-moves-comparison`, with the first differences): if the two moves of a gauge field `V` are at most `1/256` in the units of the layers, and the
difference of their forms, its first differences, and `w₂w₁⁻¹ - 1` are at most `κ`, then `U₂` is a smooth move of `U₁` of the size `20κ`. -/
theorem IsSmoothLayerMove.relative [NeZero N] (hG : G.LieInput) (hV : LatticeKappa.IsGField G V) (h₁ : D.IsSmoothLayerMove G W V t₁ H₁ w₁ U₁) (h₂ : D.IsSmoothLayerMove G W V t₂ H₂ w₂ U₂)
    (ht₁ : ∀ x ∈ W, t₁ x ≤ 1 / 256) (ht₂ : ∀ x ∈ W, t₂ x ≤ 1 / 256) (hd : ∀ x ∈ W, ∀ μ, S.spacing (D.toDomSeq.sc x) * ‖H₂ μ x - H₁ μ x‖ ≤ κ x)
    (hd' : ∀ ν μ x, (ν, x) ∈ bondsIn W → S.spacing (D.toDomSeq.sc x) ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V ν (H₂ μ - H₁ μ) x‖ ≤ κ x)
    (hw : ∀ x ∈ W, ‖((w₂ x * (w₁ x)⁻¹ : GLN) : Mat) - 1‖ ≤ κ x) :
    D.IsSmoothLayerMove G W U₁ (fun x ↦ 20 * κ x) (relativeForm S W H₁ H₂ w₁) (fun x ↦ w₂ x * (w₁ x)⁻¹) U₂ := by
  have h₀ := S.spacing_pos 0
  have h₀' : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast h₀.ne'
  have ha (x : Site S.size) : S.spacing 0 ≤ S.spacing (D.toDomSeq.sc x) := S.spacing_monotone (Nat.zero_le _)
  have hap (x : Site S.size) : 0 < S.spacing (D.toDomSeq.sc x) := S.spacing_pos _
  have nsm (M : Mat) : ‖(S.spacing 0 : ℂ) • M‖ = S.spacing 0 * ‖M‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
  have hκ {x : Site S.size} (hx : x ∈ W) : 0 ≤ κ x := (norm_nonneg _).trans (hw x hx)
  -- the forms at a site
  have hs₁ {x : Site S.size} (hx : x ∈ W) (μ : Fin 4) : S.spacing (D.toDomSeq.sc x) * ‖H₁ μ x‖ ≤ t₁ x :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H₁ μ x) μ) (hap x).le).trans (h₁.mul_norm_form_le hx)
  have hs₂ {x : Site S.size} (hx : x ∈ W) (μ : Fin 4) : S.spacing (D.toDomSeq.sc x) * ‖H₂ μ x‖ ≤ t₂ x :=
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun μ ↦ H₂ μ x) μ) (hap x).le).trans (h₂.mul_norm_form_le hx)
  have hsm {x : Site S.size} {M : Mat} {t : ℝ} (hM : S.spacing (D.toDomSeq.sc x) * ‖M‖ ≤ t) : S.spacing 0 * ‖M‖ ≤ t :=
    (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans hM
  -- the transformation `w₁`
  have hw₁ {x : Site S.size} (hx : x ∈ W) (M : Mat) : ‖Ad (w₁ x) M‖ ≤ 33 / 16 * ‖M‖ := by
    have hr₁ : ‖(w₁ x : Mat) - 1‖ ≤ 1 / 32 := (h₁.norm_gauge_sub_one_le hx).trans ((ht₁ x hx).trans (by norm_num))
    have h2 := (CubeGaugeArith.norm_inv_sub_one_le (w₁ x : Mat) (by linarith)).2.1
    rw [Ring.inverse_unit] at h2
    have h3 : ‖(w₁ x : Mat)‖ ≤ 33 / 32 := by linarith [norm_le_norm_add_norm_sub' (w₁ x : Mat) 1, norm_one (α := Mat)]
    calc _ ≤ ‖(w₁ x : Mat)‖ * ‖M‖ * ‖(((w₁ x)⁻¹ : GLN) : Mat)‖ := GroupMean.norm_Ad_le _ _
      _ ≤ 33 / 32 * ‖M‖ * 2 := by gcongr
      _ = _ := by ring
  -- the form before the transformation, at most twice the difference
  have hF {x : Site S.size} {μ : Fin 4} (h1 : S.spacing 0 * ‖H₁ μ x‖ ≤ 1 / 256) (h2 : S.spacing 0 * ‖H₂ μ x‖ ≤ 1 / 256) :
      ‖movedForm (S.spacing 0) H₂ (-H₁) μ x‖ ≤ 2 * ‖H₂ μ x - H₁ μ x‖ := by
    have h := RetainedAdmissiblePair.norm_psi_of_difference ((S.spacing 0 : ℂ) • H₁ μ x) ((S.spacing 0 : ℂ) • H₂ μ x) ((nsm _).trans_le h1) ((nsm _).trans_le h2)
    rw [← smul_sub, nsm] at h
    rw [movedForm_apply, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le, inv_mul_le_iff₀ h₀, Pi.neg_apply, Pi.neg_apply, smul_neg]
    exact h.trans_eq (by ring)
  have hB {x : Site S.size} (hx : x ∈ W) (μ : Fin 4) : S.spacing (D.toDomSeq.sc x) * ‖movedForm (S.spacing 0) H₂ (-H₁) μ x‖ ≤ 2 * κ x := by
    have := mul_le_mul_of_nonneg_left (hF ((hsm (hs₁ hx μ)).trans (ht₁ x hx)) ((hsm (hs₂ hx μ)).trans (ht₂ x hx))) (hap x).le
    linarith [hd x hx μ]
  refine ⟨⟨⟨fun c hc ↦ ?_, fun μ x ↦ ?_, fun x ↦ G.complexified.mul_mem (h₂.gauge_mem_complexified x) (G.complexified.inv_mem (h₁.gauge_mem_complexified x))⟩, fun x hx ↦ ?_⟩, fun ν μ x hc ↦ ?_⟩
  · have hx := (mem_bondsIn.1 hc).1
    have he := expU_inv_smul_psi (X := H₂ c.1 c.2) (Y := -H₁ c.1 c.2) h₀ (((hsm (hs₂ hx c.1)).trans (ht₂ _ hx)).trans_lt (by norm_num))
      (by rw [norm_neg]; exact ((hsm (hs₁ hx c.1)).trans (ht₁ _ hx)).trans_lt (by norm_num))
    rw [smul_neg, smul_neg, RetainedSmallField.expU_neg, mul_smul, mul_smul, mul_smul] at he
    rw [h₂.eq_gauge_moveC c hc]
    simp only [Config.gauge, moveC, Pi.smul_apply, relativeForm, ite_eq_left hx]
    rw [h₁.eq_gauge_moveC c hc, ← Ad_smul, ← Ad_smul, ← expU_conj, movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, he]
    simp only [Config.gauge, moveC, Pi.smul_apply]
    group
  · unfold relativeForm
    split_ifs with hx
    swap
    · exact (G.lieCSubmodule hG).zero_mem
    refine Ad_mem_lieC hG (h₁.gauge_mem_complexified x) ?_
    rw [movedForm_apply, Pi.neg_apply, Pi.neg_apply]
    refine (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ (h₂.mem_lieC μ x)) ((G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).neg_mem (h₁.mem_lieC μ x))) ?_ ?_)
    · exact ((nsm _).trans_le ((hsm (hs₂ hx μ)).trans (ht₂ x hx))).trans_lt (by norm_num)
    · rw [nsm, norm_neg]
      exact ((hsm (hs₁ hx μ)).trans (ht₁ x hx)).trans_lt (by norm_num)
  · have hA : ‖fun μ ↦ relativeForm S W H₁ H₂ w₁ μ x‖ ≤ 33 / 16 * (2 * κ x / S.spacing (D.toDomSeq.sc x)) := by
      refine (pi_norm_le_iff_of_nonneg (by have := hκ hx; have := hap x; positivity)).2 fun μ ↦ ?_
      simp only [relativeForm, ite_eq_left hx]
      exact (hw₁ hx _).trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' (hap x)).2 (hB hx μ)) (by norm_num))
    have h1 := mul_le_mul_of_nonneg_left hA (hap x).le
    have h2 : S.spacing (D.toDomSeq.sc x) * (33 / 16 * (2 * κ x / S.spacing (D.toDomSeq.sc x))) = 33 / 8 * κ x := by field_simp [(hap x).ne']; ring
    linarith [hw x hx, hκ hx]
  · obtain ⟨hx, hx'⟩ := mem_bondsIn.1 hc
    set a := S.spacing (D.toDomSeq.sc x) with ha_def
    have haa : S.spacing 0 ≤ a := ha x
    have hapx : 0 < a := hap x
    have hκx := hκ hx
    -- the two ends of the bond, transported to `x`
    obtain ⟨X, hX⟩ : ∃ X : Form1 N S.size → Mat, X = fun H ↦ (S.spacing 0 : ℂ) • H μ x := ⟨_, rfl⟩
    obtain ⟨X', hX'⟩ : ∃ X' : Form1 N S.size → Mat, X' = fun H ↦ Ad (V ν x) ((S.spacing 0 : ℂ) • H μ (x + unit _ ν)) := ⟨_, rfl⟩
    have hdiff (H : Form1 N S.size) : X' H - X H = (S.spacing 0 : ℂ) • (S.spacing 0 : ℂ) • Dfw (S.spacing 0 : ℂ) V ν (H μ) x := by
      rw [hX, hX', Dfw, smul_inv_smul₀ h₀', smul_sub, ← Ad_smul]
    have hdn (H : Form1 N S.size) {m : ℝ} (hm : a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V ν (H μ) x‖ ≤ m) : ‖X' H - X H‖ ≤ S.spacing 0 ^ 2 * (m / a ^ 2) := by
      rw [hdiff, nsm, nsm, ← mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).2 hm) (sq_nonneg _)
    have hXsub : X (H₂ - H₁) = X H₂ - X H₁ := by rw [hX]; exact smul_sub _ _ _
    have hX'sub : X' (H₂ - H₁) = X' H₂ - X' H₁ := by rw [hX', ← Ad_sub, ← smul_sub]; rfl
    have hsd : ‖(X' H₂ - X' H₁) - (X H₂ - X H₁)‖ ≤ S.spacing 0 ^ 2 * (κ x / a ^ 2) := by
      rw [← hXsub, ← hX'sub]; exact hdn _ (hd' ν μ x hc)
    have hp : ‖X H₂ - X H₁‖ ≤ S.spacing 0 * (κ x / a) := by
      rw [← hXsub, hX]; exact (nsm _).trans_le (mul_le_mul_of_nonneg_left ((le_div_iff₀' hapx).2 (hd x hx μ)) h₀.le)
    have hle : S.spacing 0 ^ 2 * (κ x / a ^ 2) ≤ S.spacing 0 * (κ x / a) := by
      have : S.spacing 0 / a ≤ 1 := (div_le_one hapx).2 haa
      calc _ = S.spacing 0 * (κ x / a) * (S.spacing 0 / a) := by field_simp
        _ ≤ _ := mul_le_of_le_one_right (by positivity) this
    have hp' : ‖X' H₂ - X' H₁‖ ≤ 2 * (S.spacing 0 * (κ x / a)) := by
      have := norm_le_norm_add_norm_sub' (X' H₂ - X' H₁) (X H₂ - X H₁)
      linarith
    have hsx (y : Site S.size) (hy : y ∈ W) : ‖(S.spacing 0 : ℂ) • H₁ μ y‖ ≤ 1 / 256 ∧ ‖(S.spacing 0 : ℂ) • H₂ μ y‖ ≤ 1 / 256 :=
      ⟨(nsm _).trans_le ((hsm (hs₁ hy μ)).trans (ht₁ y hy)), (nsm _).trans_le ((hsm (hs₂ hy μ)).trans (ht₂ y hy))⟩
    have hn₁ : ‖X H₁‖ ≤ 1 / 48 := by rw [hX]; exact (hsx x hx).1.trans (by norm_num)
    have hn₂ : ‖X H₂‖ ≤ 1 / 48 := by rw [hX]; exact (hsx x hx).2.trans (by norm_num)
    have hn₁' : ‖X' H₁‖ ≤ 1 / 48 := by rw [hX']; exact (G.opNorm_Ad (hV ν x) _).trans_le ((hsx _ hx').1.trans (by norm_num))
    have hn₂' : ‖X' H₂‖ ≤ 1 / 48 := by rw [hX']; exact (G.opNorm_Ad (hV ν x) _).trans_le ((hsx _ hx').2.trans (by norm_num))
    have hg₁ : ‖X' H₁ - X H₁‖ ≤ S.spacing 0 ^ 2 * (1 / 256 / a ^ 2) := hdn _ ((h₁.gradient_le ν μ x hc).trans (ht₁ x hx))
    have hg₂ : ‖X' H₂ - X H₂‖ ≤ S.spacing 0 ^ 2 * (1 / 256 / a ^ 2) := hdn _ ((h₂.gradient_le ν μ x hc).trans (ht₂ x hx))
    have key := norm_psi_neg_sub_le hn₁ hn₂ hn₁' hn₂' (hp.trans (by linarith [(by positivity : 0 ≤ S.spacing 0 * (κ x / a))])) hp' hg₁ hg₂ hsd
    -- the form before the transformation at the two ends
    obtain ⟨c, hcdef⟩ : ∃ c : Form0 N S.size, c = movedForm (S.spacing 0) H₂ (-H₁) μ := ⟨_, rfl⟩
    have hcx : c x = (S.spacing 0 : ℂ)⁻¹ • psi (X H₂) (-X H₁) := by rw [hcdef, movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, hX]
    have hcx' : Ad (V ν x) (c (x + unit _ ν)) = (S.spacing 0 : ℂ)⁻¹ • psi (X' H₂) (-X' H₁) := by
      rw [hcdef, movedForm_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, Ad_smul, Ad_psi, Ad_neg, hX']
    have hDc : a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V ν c x‖ ≤ 9 * κ x := by
      rw [Dfw, hcx, hcx', ← smul_sub, norm_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      have e : 288 * (2 * (S.spacing 0 * (κ x / a))) * (S.spacing 0 ^ 2 * (1 / 256 / a ^ 2)) + 6 * (S.spacing 0 ^ 2 * (κ x / a ^ 2)) =
          S.spacing 0 ^ 2 * (κ x / a ^ 2) * (9 / 4 * (S.spacing 0 / a) + 6) := by field_simp; ring
      have h9 : S.spacing 0 ^ 2 * (κ x / a ^ 2) * (9 / 4 * (S.spacing 0 / a) + 6) ≤ S.spacing 0 ^ 2 * (κ x / a ^ 2) * 9 :=
        mul_le_mul_of_nonneg_left (by linarith [(div_le_one hapx).2 haa]) (by positivity)
      calc _ ≤ a ^ 2 * ((S.spacing 0)⁻¹ * ((S.spacing 0)⁻¹ * (S.spacing 0 ^ 2 * (κ x / a ^ 2) * 9))) := by
            gcongr; exact key.trans (e.trans_le h9)
        _ = _ := by field_simp
    have hc' : ‖Ad (V ν x) (c (x + unit _ ν))‖ ≤ 4 * (κ x / a) := by
      rw [G.opNorm_Ad (hV ν x), hcdef]
      have h1 := hF (x := x + unit _ ν) (μ := μ) ((nsm _).symm.trans_le (hsx _ hx').1) ((nsm _).symm.trans_le (hsx _ hx').2)
      have h2 : S.spacing 0 * ‖H₂ μ (x + unit _ ν) - H₁ μ (x + unit _ ν)‖ ≤ 2 * (S.spacing 0 * (κ x / a)) := by
        refine le_trans (le_of_eq ?_) hp'
        rw [← hX'sub, hX', G.opNorm_Ad (hV ν x), nsm]; rfl
      have h3 : ‖H₂ μ (x + unit _ ν) - H₁ μ (x + unit _ ν)‖ ≤ 2 * (κ x / a) := le_of_mul_le_mul_left (h2.trans_eq (by ring)) h₀
      linarith
    -- the difference at the moved configuration
    have hD : Dfw (S.spacing 0 : ℂ) U₁ ν (relativeForm S W H₁ H₂ w₁ μ) x = Ad (w₁ x) (Dfw (S.spacing 0 : ℂ) V ν c x + SpaceStability.efun (S.spacing 0) (H₁ ν x) (Ad (V ν x) (c (x + unit _ ν)))) := by
      rw [Dfw, Dfw, ← RetainedSmallField.Dfw_moved _ h₀]
      simp only [relativeForm, ite_eq_left hx, ite_eq_left hx', ← hcdef]
      rw [h₁.eq_gauge_moveC (ν, x) hc]
      simp only [Config.gauge, moveC, Pi.smul_apply, Ad_gauge, Ad_smul, Ad_sub, mul_smul]
    have hE := SpaceStability.efun_bound h₀ (Z := H₁ ν x) ((hsm (hs₁ hx ν)).trans ((ht₁ x hx).trans (by norm_num))) (Ad (V ν x) (c (x + unit _ ν)))
    have hH₁ : ‖H₁ ν x‖ ≤ 1 / 256 / a := (le_div_iff₀' hapx).2 ((hs₁ hx ν).trans (ht₁ x hx))
    have hE' : a ^ 2 * ‖SpaceStability.efun (S.spacing 0) (H₁ ν x) (Ad (V ν x) (c (x + unit _ ν)))‖ ≤ κ x / 8 := by
      calc _ ≤ a ^ 2 * (8 * (1 / 256 / a) * (4 * (κ x / a))) := by
            gcongr; exact hE.trans (by gcongr)
        _ = _ := by field_simp; ring
    rw [hD]
    have h1 := (hw₁ hx (Dfw (S.spacing 0 : ℂ) V ν c x + SpaceStability.efun (S.spacing 0) (H₁ ν x) (Ad (V ν x) (c (x + unit _ ν))))).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    linarith

end DomainSeq

end CoreLean.WilsonLoop

end
