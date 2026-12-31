module

public import CoreLean.ProductExp
public import CoreLean.RelativeAverageReduce
public import CoreLean.WilsonLoop.Core.ArgumentGaugeBlock
public import CoreLean.WilsonLoop.Core.VanishingTerms
public import CoreLean.WilsonLoop.GaugeGroup.AdUnitary

/-!
# Matrices close to the group

Core, `lem:argument-gauge`, `lem:component-rotation`: the transformation of the third configuration is an element of `G` up to a small complex factor.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {a g k p r v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε δ : ℝ}

/-- **The matrix `a` is close to the group**: it is `e v` with `v ∈ G` and `‖e^{±1} - 1‖ ≤ ε`. -/
def _root_.CoreLean.GaugeGroup.NearGroup (G : GaugeGroup N) (a : (Matrix (Fin N) (Fin N) ℂ)ˣ) (ε : ℝ) : Prop :=
  ∃ v ∈ G.carrier, AnchorBound (a * v⁻¹) ε

end CoreLean.WilsonLoop

namespace CoreLean.GaugeGroup.NearGroup

open WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {a g k p r v : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε δ : ℝ}

theorem mono (h : G.NearGroup a ε) (hε : ε ≤ δ) : G.NearGroup a δ := h.imp fun _ h ↦ ⟨h.1, h.2.mono hε⟩

/-- The adjoint action is nearly isometric. -/
theorem adBound (h : G.NearGroup a ε) (hε : 2 * ε + ε ^ 2 ≤ δ) (hδ : 0 ≤ δ) : AdBound a (1 + δ) := by
  obtain ⟨v, hv, h⟩ := h
  have h₁ := (h.adBound hε).mul (by linarith only [hδ]) zero_le_one (adBound_of_mem (G := G) hv le_rfl)
  rwa [inv_mul_cancel_right, mul_one] at h₁

/-- The product with a small factor in the middle: if `k⁻¹r` is close to the group, then so is `g(pk)⁻¹r`. -/
theorem of_factor (hg : g ∈ G.carrier) (hp : AnchorBound p ε) (hk : AdBound k⁻¹ 4) (h : G.NearGroup (k⁻¹ * r) ε) (hε : ε ≤ 1 / 16) : G.NearGroup (g * (p * k)⁻¹ * r) (8 * ε) := by
  obtain ⟨v, hv, h⟩ := h
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hp.1
  have h₁ : AnchorBound (k⁻¹ * p⁻¹ * k⁻¹⁻¹) (4 * ε) := hp.inv.conjugate hk (by norm_num)
  have h₂ := (h₁.mul h).conjugate (adBound_of_mem (G := G) hg le_rfl) zero_le_one
  refine ⟨g * v, G.carrier.mul_mem hg hv, ?_⟩
  rw [show g * (p * k)⁻¹ * r * (g * v)⁻¹ = g * (k⁻¹ * p⁻¹ * k⁻¹⁻¹ * (k⁻¹ * r * v⁻¹)) * g⁻¹ by group]
  refine h₂.mono ?_
  have h₃ : ε * ε ≤ ε * (1 / 16) := mul_le_mul_of_nonneg_left hε hε₀
  linarith only [h₃, hε₀]

end CoreLean.GaugeGroup.NearGroup

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {g k p : (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}

omit [NeZero N] in
/-- The same at an anchor, where the product is close to `1`. -/
theorem AnchorBound.of_factor (hg : g ∈ G.carrier) (hp : AnchorBound p ε) (hk : AdBound k⁻¹ 4) (h : AnchorBound (g * k⁻¹) ε) (hε : ε ≤ 1 / 16) : AnchorBound (g * (p * k)⁻¹) (8 * ε) := by
  have hε₀ : 0 ≤ ε := (norm_nonneg _).trans hp.1
  have h₁ : AnchorBound (k⁻¹ * p⁻¹ * k⁻¹⁻¹) (4 * ε) := hp.inv.conjugate hk (by norm_num)
  have h₂ := (h₁.conjugate (adBound_of_mem (G := G) hg le_rfl) zero_le_one).mul h
  rw [show g * (p * k)⁻¹ = g * (k⁻¹ * p⁻¹ * k⁻¹⁻¹) * g⁻¹ * (g * k⁻¹) by group]
  refine h₂.mono ?_
  have h₃ : ε * ε ≤ ε * (1 / 16) := mul_le_mul_of_nonneg_left hε hε₀
  linarith only [h₃, hε₀]

/-- The difference of the exponentials of two logarithms with a cutoff, for logarithms of matrices near `1`. -/
theorem norm_expU_smul_logM_sub_le {V W : (Matrix (Fin N) (Fin N) ℂ)ˣ} {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hV : ‖(V : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 11 / 192) (hW : ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 11 / 192) (c : ℂ) (hc : ‖c‖ ≤ 1) :
    ‖((expU (c • ((s : ℂ) • LogM (V : Matrix (Fin N) (Fin N) ℂ))) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - expU (c • ((s : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ)))‖ ≤ 24 * ‖(V : Matrix (Fin N) (Fin N) ℂ) - W‖ := by
  have hone : ‖(1 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := norm_one.le
  have lip {A B : Matrix (Fin N) (Fin N) ℂ} (hA : ‖A - 1‖ ≤ 11 / 192) (hB : ‖B - 1‖ ≤ 11 / 192) : ‖LogM A - LogM B‖ ≤ 12 * ‖A - B‖ :=
    RelativeAverage.LogM_lip (hA.trans (by norm_num)) (hB.trans (by norm_num))
  have cut (X : Matrix (Fin N) (Fin N) ℂ) : ‖c • ((s : ℂ) • X)‖ ≤ ‖X‖ := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (mul_nonneg hs.1 (norm_nonneg X)) hc).trans (mul_le_of_le_one_left (norm_nonneg X) hs.2)
  have size {A : Matrix (Fin N) (Fin N) ℂ} (hA : ‖A - 1‖ ≤ 11 / 192) : ‖c • ((s : ℂ) • LogM A)‖ ≤ 11 / 16 := by
    have h := lip (A := A) (B := 1) hA (by rw [sub_self, norm_zero]; norm_num)
    rw [LogM_one, sub_zero] at h
    exact (cut (LogM A)).trans (by linarith only [h, hA])
  have hexp : Real.exp (11 / 16) ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).1 (by linarith only [Real.log_two_gt_d9])
  rw [expU_val, expU_val]
  refine (norm_exp_sub_exp_le hone (size hV) (size hW)).trans ?_
  rw [← smul_sub, ← smul_sub]
  have h₁ := (cut (LogM (V : Matrix (Fin N) (Fin N) ℂ) - LogM (W : Matrix (Fin N) (Fin N) ℂ))).trans (lip hV hW)
  exact (mul_le_mul hexp h₁ (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- **The joining factor at an anchor**: if `a` and `b` are close to `1`, then so is `e^{s log(ab⁻¹)} b`. -/
theorem AnchorBound.interpolate {a b : (Matrix (Fin N) (Fin N) ℂ)ˣ} {s τ : ℝ} (ha : AnchorBound a τ) (hb : AnchorBound b τ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hab : ‖((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 96) (hτ : τ ≤ 1 / 64) :
    AnchorBound (expU (Complex.I • ((s : ℂ) • ((1 / Complex.I : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) * b) (128 * τ) := by
  have hτ₀ : 0 ≤ τ := (norm_nonneg _).trans ha.1
  have hsq : τ * τ ≤ τ * (1 / 64) := mul_le_mul_of_nonneg_left hτ hτ₀
  have h₁ := (ha.mul hb.inv).1
  have e : Complex.I • ((s : ℂ) • ((1 / Complex.I : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) = (1 : ℂ) • ((s : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [smul_comm (s : ℂ), smul_smul, mul_one_div_cancel Complex.I_ne_zero]
  have h0 : ‖((1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 11 / 192 := by rw [Units.val_one, sub_self, norm_zero]; norm_num
  have h₂ (c : ℂ) (hc : ‖c‖ ≤ 1) : ‖((expU (c • ((s : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 50 * τ := by
    have h := norm_expU_smul_logM_sub_le (V := a * b⁻¹) (W := 1) hs (hab.trans (by norm_num)) h0 c hc
    rw [Units.val_one, LogM_one, smul_zero, smul_zero, expU_zero, Units.val_one] at h
    linarith only [h, h₁, hsq, hτ₀]
  have h₃ : AnchorBound (expU ((1 : ℂ) • ((s : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) (50 * τ) :=
    ⟨h₂ 1 norm_one.le, by rw [expU_inv, ← neg_smul]; exact h₂ (-1) (by rw [norm_neg, norm_one])⟩
  rw [e]
  exact (h₃.mul hb).mono (by linarith only [hsq, hτ₀])

/-- **The joining factor and the group**: if `a` and `b` are close to the group `G` up to the same factor `r`, then so is `e^{s log(ab⁻¹)} b`. -/
theorem _root_.CoreLean.GaugeGroup.NearGroup.interpolate {ϱ : ℝ} (hϱ : G.IsLogRadius ϱ) {a b r : (Matrix (Fin N) (Fin N) ℂ)ˣ} {s τ : ℝ} (ha : G.NearGroup (a * r) τ) (hb : G.NearGroup (b * r) τ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hab : ‖((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 96) (hab' : 2 * ‖((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϱ) (hτ : τ ≤ 1 / 64) (hτ' : 8 * τ ≤ ϱ) :
    G.NearGroup (expU (Complex.I • ((s : ℂ) • ((1 / Complex.I : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) * b * r) (128 * τ) := by
  obtain ⟨v₁, hv₁, h₁⟩ := ha
  obtain ⟨v₂, hv₂, h₂⟩ := hb
  have hτ₀ : 0 ≤ τ := (norm_nonneg _).trans h₁.1
  have hsq : τ * τ ≤ τ * (1 / 64) := mul_le_mul_of_nonneg_left hτ hτ₀
  obtain ⟨v, hv⟩ : ∃ v : (Matrix (Fin N) (Fin N) ℂ)ˣ, v = v₁ * v₂⁻¹ := ⟨_, rfl⟩
  have hvG : v ∈ G.carrier := hv ▸ G.carrier.mul_mem hv₁ (G.carrier.inv_mem hv₂)
  -- the quotient is close to the element `v` of the group
  have h₃ : AnchorBound (a * b⁻¹ * v⁻¹) (3 * τ) := by
    have h := h₁.mul (h₂.inv.conjugate (adBound_of_mem (G := G) hvG le_rfl) zero_le_one)
    rw [show a * r * v₁⁻¹ * (v * (b * r * v₂⁻¹)⁻¹ * v⁻¹) = a * b⁻¹ * v⁻¹ by rw [hv]; group] at h
    exact h.mono (by linarith only [hsq, hτ₀])
  have hvn : ‖(v : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := LatticePaths.IsU.norm_le_one (G.unitary _ hvG)
  have h₄ : ‖((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - v‖ ≤ 3 * τ := by
    have e : ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - v = (((a * b⁻¹ * v⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) * v := by
      rw [sub_mul, one_mul, ← Units.val_mul, inv_mul_cancel_right]
    rw [e]
    exact (norm_mul_le _ _).trans ((mul_le_mul h₃.1 hvn (norm_nonneg _) (by linarith only [hτ₀])).trans_eq (mul_one _))
  have h₅ : ‖(v : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ‖((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ + 3 * τ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (v : Matrix (Fin N) (Fin N) ℂ) ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) 1
    have h' := norm_sub_rev (v : Matrix (Fin N) (Fin N) ℂ) ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)
    linarith only [h, h', h₄]
  have hY := hϱ.smul_logM_mem_lie hvG (h₅.trans (by linarith only [hab', hτ', hτ₀]))
  obtain ⟨Y, hYe⟩ : ∃ Y : Matrix (Fin N) (Fin N) ℂ, Y = (s : ℂ) • ((1 / Complex.I : ℂ) • LogM (v : Matrix (Fin N) (Fin N) ℂ)) := ⟨_, rfl⟩
  have hYm : Y ∈ G.lie := hYe ▸ G.smul_mem_lie hY s
  have hwG : expU (Complex.I • Y) ∈ G.carrier := GaugeGroup.expU_I_smul_mem hYm
  have e (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Complex.I • ((s : ℂ) • ((1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ))) = (1 : ℂ) • ((s : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ)) := by
    rw [smul_comm (s : ℂ), smul_smul, mul_one_div_cancel Complex.I_ne_zero]
  have hd (c : ℂ) (hc : ‖c‖ ≤ 1) := norm_expU_smul_logM_sub_le (V := a * b⁻¹) (W := v) hs (hab.trans (by norm_num)) (h₅.trans (by linarith only [hab, hτ])) c hc
  have hwn : ‖(expU (Complex.I • Y) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 1 := LatticePaths.IsU.norm_le_one (G.unitary _ hwG)
  have hwn' : ‖((expU (Complex.I • Y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val‖ ≤ 1 := LatticePaths.IsU.norm_le_one (G.unitary _ (G.carrier.inv_mem hwG))
  obtain ⟨E, hE⟩ : ∃ E : (Matrix (Fin N) (Fin N) ℂ)ˣ, E = expU (Complex.I • ((s : ℂ) • ((1 / Complex.I : ℂ) • LogM ((a * b⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)))) := ⟨_, rfl⟩
  have d₁ : ‖(E : Matrix (Fin N) (Fin N) ℂ) - expU (Complex.I • Y)‖ ≤ 75 * τ := by
    rw [hE, hYe, e, e]
    linarith only [hd 1 norm_one.le, h₄, hτ₀]
  have d₂ : ‖(E⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val - ((expU (Complex.I • Y))⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val‖ ≤ 75 * τ := by
    rw [hE, hYe, e, e, expU_inv, expU_inv, ← neg_smul, ← neg_smul]
    linarith only [hd (-1) (by rw [norm_neg, norm_one]), h₄, hτ₀]
  -- the factor relative to the element of the group
  obtain ⟨w, hw⟩ : ∃ w : (Matrix (Fin N) (Fin N) ℂ)ˣ, w = expU (Complex.I • Y) := ⟨_, rfl⟩
  rw [← hw] at hwG hwn hwn' d₁ d₂
  have h₆ : AnchorBound (E * w⁻¹) (75 * τ) := by
    constructor
    · have e₁ : ((E * w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = ((E : Matrix (Fin N) (Fin N) ℂ) - w) * (w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val := by
        rw [sub_mul, Units.mul_inv, Units.val_mul]
      rw [e₁]
      exact (norm_mul_le _ _).trans ((mul_le_mul d₁ hwn' (norm_nonneg _) (by linarith only [hτ₀])).trans_eq (mul_one _))
    · have e₁ : (((E * w⁻¹)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1 = (w : Matrix (Fin N) (Fin N) ℂ) * ((E⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val - (w⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ).val) := by
        rw [mul_sub, Units.mul_inv, mul_inv_rev, inv_inv, Units.val_mul]
      rw [e₁]
      exact (norm_mul_le _ _).trans ((mul_le_mul hwn d₂ (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h₇ := h₆.mul (h₂.conjugate (adBound_of_mem (G := G) hwG le_rfl) zero_le_one)
  refine ⟨w * v₂, G.carrier.mul_mem hwG hv₂, ?_⟩
  rw [← hE, show E * b * r * (w * v₂)⁻¹ = E * w⁻¹ * (w * (b * r * v₂⁻¹) * w⁻¹) by group]
  exact h₇.mono (by linarith only [hsq, hτ₀])

end CoreLean.WilsonLoop

end
