module

public import CoreLean.WilsonLoop.Core.BaseFormBounds
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# The form of the base of a pair in the setting of a chain

Core, `eq:base`, `prop:membership-through` (the step on the first and the third condition): the form of the base of a pair has bounds in the units of the layers of the label of the pair.  In a localised setting whose units are at most those of the label it satisfies the first and the third
condition of `eq:base`.  The second condition is one on the current, which the minimiser property gives.

## Main statements

* `IsBaseForm.isBaseRep`: **the form of the base of a pair is one of a base in the setting of a chain**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The bounds of the first differences of the form of a base, along a transport of the lattice. -/
theorem IsBaseForm.differences_of_cast {S : SeqDom} {β : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {t : ℕ → ℝ} {n : ℕ} [NeZero n] (e : n = SequenceAverages.N0 S) {W U : Config N n} {B : Form1 N n}
    (h : IsBaseForm G β Ω j X t (W.cast e) (U.cast e) (Form1.cast e B)) :
    (∀ (i : ℕ) (x : Site n), InLayer S Ω j i (x.cast e) → ∀ μ ν, PlaqIn (fineSet S X) μ ν (x.cast e) → sp S.L S.k i ^ 2 * ‖gradU (aC S) U B (μ, ν) x‖ ≤ t i) ∧
      ∀ (i : ℕ) (x : Site n), InLayer S Ω j i (x.cast e) → ∀ (μ ν : Fin 4) (x' : Site n) γ, (∀ y : Site n, d1 x y ≤ d1 x x' → ∀ κ l, PlaqIn (fineSet S X) κ l (y.cast e)) → x ≠ x' → d1 x x' ≤ S.L ^ i → IsShortest x x' γ →
        sp S.L S.k i ^ 2 * (((d1 x x' : ℝ) / (S.L : ℝ) ^ i) ^ (-β) * ‖Ad (U.hol γ) (gradU (aC S) U B (μ, ν) x') - gradU (aC S) U B (μ, ν) x‖) ≤ t i := by
  subst e
  exact ⟨h.form_grad, h.form_holder⟩

/-- **The form of the base of a pair is one of a base in the setting of a chain** (Core, `eq:base`, `prop:membership-through`): let the base `W` over the gauge field `U` with values in `G` have on `X₀` the form `B` with the bounds `t_i ≤ t̄` in the layers of a label, and let the units of the given
sequence of the setting `𝔖` be at most those of the label at the sites of `Y`.  Outside `X₀` let `W` be `U`, and let every site of `Y` whose unit cube does not lie in `X₀` be one of the layer zero.  If the current of `W` satisfies the second condition of `eq:base` with `τ ≥ 4t̄`, then `W` is a base
with the constant `τ`, and its form is `B` on the bonds of `X₀` and zero elsewhere. -/
theorem IsBaseForm.isBaseRep {S : Scales} {e₀ : ℕ} {he₀ : e₀ ≤ S.mT} {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq S e₀ he₀ R₀) {hG : G.LieInput} {βd tb τ : ℝ} (hβ : 0 ≤ (1 + βd) / 2) {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {j : ℕ} {X₀ : Finset (Site S.size)} {t : ℕ → ℝ}
    {W U : Config N S.size} {B : Form1 N S.size} (h : IsBaseForm G ((1 + βd) / 2) Ω j (S.toTorus X₀) t (W.cast D₀.size_eq_N0) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 B)) (h0 : Ω 0 = Set.univ) (htb : 0 ≤ tb) (ht : ∀ i ≤ j, t i ≤ tb) (hU : IsGField G U)
    {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (𝔖 : LocalisedSetting he R he' R') (hX : ∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x = 0 ∨ 𝔖.D.unitCube x ⊆ X₀) (hoff : ∀ b ∈ bondsIn 𝔖.X, b ∉ bondsIn X₀ → W b.1 b.2 = U b.1 b.2) (hlay : ∀ x ∈ 𝔖.Y, ∀ i, InLayer D₀.toSeqDom Ω j i (x.cast D₀.size_eq_N0) → 𝔖.D.toDomSeq.sc x ≤ i) (hτ : 4 * tb ≤ τ)
    (hJ : ∀ x ∈ 𝔖.Y, 𝔖.D'.spacingAt x ^ 3 * ‖fun μ ↦ current (S.spacing 0 : ℂ) hG W μ x‖ ≤ τ) :
    IsBaseRep 𝔖 hG βd τ U (fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B μ x else 0) W := by
  classical
  have hXt := D₀.ef_preimage_toTorus X₀
  obtain ⟨hgrad, hhol⟩ := h.differences_of_cast D₀.size_eq_N0
  have haC : aC D₀.toSeqDom = (S.spacing 0 : ℂ) := congrArg _ D₀.a0_toSeqDom
  rw [haC] at hgrad hhol
  simp only [D₀.sp_toSeqDom] at hgrad hhol
  have hlayer (x : Site S.size) : ∃ i, InLayer D₀.toSeqDom Ω j i (x.cast D₀.size_eq_N0) := (exists_inLayer h0 j _).imp fun _ h ↦ h.1
  have hs (i : ℕ) := S.spacing_pos i
  have hAd {V : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hV : (V : Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Ad V Z‖ = ‖Z‖ := RelativeAverage.norm_AdL_apply hV Z
  -- the values of the form at the bonds of `X₀`
  have hval {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ bondsIn X₀) {i : ℕ} (hi : InLayer D₀.toSeqDom Ω j i (x.cast D₀.size_eq_N0)) : S.spacing i * ‖B μ x‖ ≤ tb := by
    have h₁ := h.form_sup i _ hi μ ((cast_mem_bondsOf_fineSet_iff hXt).2 hb)
    rw [Form1.cast_apply_cast, D₀.sp_toSeqDom] at h₁
    exact h₁.trans (ht i hi.le)
  -- the form, continued by zero
  obtain ⟨A, hA⟩ : ∃ A : Form1 N S.size, A = fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B μ x else 0 := ⟨_, rfl⟩
  rw [← hA]
  have hAB {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∈ bondsIn X₀) : A μ x = B μ x := by rw [hA]; exact ite_eq_left hb
  have hA0 {μ : Fin 4} {x : Site S.size} (hb : (μ, x) ∉ bondsIn X₀) : A μ x = 0 := by rw [hA]; exact ite_eq_right hb
  have hgAB {μ ν : Fin 4} {x : Site S.size} (hc : plaqCorners x μ ν ⊆ X₀) : gradU (S.spacing 0 : ℂ) U A (μ, ν) x = gradU (S.spacing 0 : ℂ) U B (μ, ν) x := by
    have h₁ : (ν, x) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨hc (by simp [plaqCorners]), hc (by simp [plaqCorners])⟩
    have h₂ : (ν, x + unit S.size μ) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨hc (by simp [plaqCorners]), hc (by simp [plaqCorners])⟩
    simp only [gradU, Dfw, hAB h₁, hAB h₂]
  -- the first differences in the unit `a₀`, at every site
  have hA₀ (μ : Fin 4) (x : Site S.size) : S.spacing 0 * ‖A μ x‖ ≤ tb := by
    by_cases hb : (μ, x) ∈ bondsIn X₀
    · obtain ⟨i, hi⟩ := hlayer x
      rw [hAB hb]
      exact (mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le i)) (norm_nonneg _)).trans (hval hb hi)
    · rw [hA0 hb, norm_zero, mul_zero]
      exact htb
  have hg₀ (q : Fin 4 × Fin 4) (x : Site S.size) : S.spacing 0 ^ 2 * ‖gradU (S.spacing 0 : ℂ) U A q x‖ ≤ 2 * tb := by
    have h₁ : ‖gradU (S.spacing 0 : ℂ) U A q x‖ ≤ (S.spacing 0)⁻¹ * (‖A q.2 (x + unit _ q.1)‖ + ‖A q.2 x‖) := by
      rw [gradU, Dfw, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hs 0).le]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (by rw [hAd (G.unitary _ (hU _ _))])) (inv_nonneg.2 (hs 0).le)
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)).trans ?_
    have h₂ : S.spacing 0 ^ 2 * ((S.spacing 0)⁻¹ * (‖A q.2 (x + unit _ q.1)‖ + ‖A q.2 x‖)) = S.spacing 0 * ‖A q.2 (x + unit _ q.1)‖ + S.spacing 0 * ‖A q.2 x‖ := by
      field_simp [(hs 0).ne']
    linarith only [h₂, hA₀ q.2 (x + unit _ q.1), hA₀ q.2 x]
  -- the corners of the plaquettes at the sites of the unit cube
  have hcor {x : Site S.size} (hx : 𝔖.D.unitCube x ⊆ X₀) {z : Site S.size} {l : ℕ} (hz : dinf z x ≤ l) (hl : l + 2 ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x) (μ ν : Fin 4) : plaqCorners z μ ν ⊆ X₀ := fun y hy ↦ by
    refine hx ((DomainSeq.mem_unitCube 𝔖.D).2 ?_)
    have h₁ (w : Site S.size) (κ : Fin 4) : dinf (w + unit _ κ) x ≤ 1 + dinf w x := (dinf_triangle _ w _).trans (Nat.add_le_add_right (dinf_add_unit w κ) _)
    have h₂ := h₁ z μ
    have h₃ := h₁ z ν
    have h₄ := h₁ (z + unit _ μ) ν
    simp only [plaqCorners, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> omega
  have hself {x : Site S.size} (hx : 𝔖.D.unitCube x ⊆ X₀) (μ ν : Fin 4) : plaqCorners x μ ν ⊆ X₀ := hcor hx (l := 0) (by rw [dinf_self]) (by have := Nat.one_le_pow (𝔖.D.toDomSeq.sc x) S.L S.L_pos; omega) μ ν
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_, fun x hx ↦ ?_, hJ, fun x hx z hz γ hγ hd ↦ ?_⟩
  · by_cases hb₀ : b ∈ bondsIn X₀
    swap
    · rw [hoff b hb hb₀, expMul, hA0 hb₀, smul_zero, expU_zero, one_mul]
    have h₁ := h.rep b.1 _ ((cast_mem_bondsOf_fineSet_iff hXt).2 hb₀)
    rw [Config.cast_apply_cast, haC, expMul, Form1.cast_apply_cast, Config.cast_apply_cast] at h₁
    rw [h₁, expMul, hAB hb₀]
  · by_cases hb₀ : b ∈ bondsIn X₀
    swap
    · rw [hA0 hb₀]
      exact G.lie_subset_lieC G.zero_mem_lie
    have h₁ := h.form_mem b.1 _ ((cast_mem_bondsOf_fineSet_iff hXt).2 hb₀)
    rw [Form1.cast_apply_cast] at h₁
    rwa [hAB hb₀]
  · -- the values and the first differences
    obtain ⟨i, hi⟩ := hlayer x
    have hai : 𝔖.D.spacingAt x ≤ S.spacing i := S.spacing_monotone (hlay x hx i hi)
    have ha := 𝔖.D.spacingAt_pos x
    rcases hX x hx with h₀ | hc
    · have e₀ : 𝔖.D.spacingAt x = S.spacing 0 := by rw [DomainSeq.spacingAt, h₀]
      have h₁ : S.spacing 0 * ‖fun μ ↦ A μ x‖ ≤ tb := by
        rw [← le_div_iff₀' (hs 0)]
        exact (pi_norm_le_iff_of_nonneg (div_nonneg htb (hs 0).le)).2 fun μ ↦ (le_div_iff₀' (hs 0)).2 (hA₀ μ x)
      have h₂ : S.spacing 0 ^ 2 * ‖fun q ↦ gradU (S.spacing 0 : ℂ) U A q x‖ ≤ 2 * tb := by
        have h₃ : (0 : ℝ) < S.spacing 0 ^ 2 := pow_pos (hs 0) 2
        rw [← le_div_iff₀' h₃]
        exact (pi_norm_le_iff_of_nonneg (div_nonneg (by linarith only [htb]) h₃.le)).2 fun q ↦ (le_div_iff₀' h₃).2 (hg₀ q x)
      rw [unitNorm, e₀]
      linarith only [h₁, h₂, hτ, htb]
    have h₁ : 𝔖.D.spacingAt x * ‖fun μ ↦ A μ x‖ ≤ tb := by
      rw [← le_div_iff₀' ha]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun μ ↦ (le_div_iff₀' ha).2 ?_
      have hb : (μ, x) ∈ bondsIn X₀ := mem_bondsIn.2 ⟨hself hc μ μ (by simp [plaqCorners]), hself hc μ μ (by simp [plaqCorners])⟩
      rw [hAB hb]
      exact (mul_le_mul_of_nonneg_right hai (norm_nonneg _)).trans (hval hb hi)
    have h₂ : 𝔖.D.spacingAt x ^ 2 * ‖fun q ↦ gradU (S.spacing 0 : ℂ) U A q x‖ ≤ tb := by
      rw [← le_div_iff₀' (by positivity)]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q ↦ (le_div_iff₀' (by positivity)).2 ?_
      rw [show q = (q.1, q.2) from rfl, hgAB (hself hc q.1 q.2)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hai 2) (norm_nonneg _)).trans ((hgrad i x hi q.1 q.2 ((plaqIn_fineSet_cast_iff hXt).2 (hself hc q.1 q.2))).trans (ht i hi.le))
    rw [unitNorm]
    linarith only [h₁, h₂, hτ, htb]
  · -- the increments of the first differences
    obtain ⟨i, hi⟩ := hlayer x
    have hai : 𝔖.D.spacingAt x ≤ S.spacing i := S.spacing_monotone (hlay x hx i hi)
    have ha := 𝔖.D.spacingAt_pos x
    have ha' := 𝔖.D'.spacingAt_pos x
    have hsc : 𝔖.D'.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x := (𝔖.D.toDomSeq.mem_iff x _).1 (𝔖.Ω_subset _ (𝔖.D'.toDomSeq.mem_sc x))
    have haa : 𝔖.D'.spacingAt x ≤ S.spacing i := S.spacing_monotone (hsc.trans (hlay x hx i hi))
    have hτ₀ : 0 ≤ τ := by linarith only [hτ, htb]
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
    have hr : 0 ≤ τ * ((d1 x z : ℝ) / S.L ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) := by positivity
    have hp : 0 < 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x := mul_pos ha ha'
    by_cases hxz : x = z
    · subst hxz
      rw [gradIncrement_of_d1_eq_zero hγ (d1_self x), mul_zero]
      exact hr
    have hd₀ : (0 : ℝ) < d1 x z := by exact_mod_cast d1_pos hxz
    have hU₁ := hol_unitary U (fun μ x ↦ G.unitary _ (hU μ x)) γ
    rw [← le_div_iff₀' hp, gradIncrement]
    refine (pi_norm_le_iff_of_nonneg (div_nonneg hr hp.le)).2 fun q ↦ (le_div_iff₀' hp).2 ?_
    rcases Nat.eq_zero_or_pos (𝔖.D.toDomSeq.sc x) with h₀ | h₀
    · -- in the layer zero the distance is one
      have h₁ : 𝔖.D'.toDomSeq.sc x = 0 := by omega
      have h₂ : d1 x z = 1 := by
        rw [h₁, pow_zero] at hd
        have h₃ : 0 < d1 x z := d1_pos hxz
        omega
      rw [h₁, h₂, pow_zero, Nat.cast_one, div_one, Real.one_rpow, mul_one]
      have h₃ : 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x = S.spacing 0 ^ 2 := by
        rw [DomainSeq.spacingAt, DomainSeq.spacingAt, h₀, h₁, sq]
      rw [h₃]
      have h₄ := mul_le_mul_of_nonneg_left (norm_sub_le (Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U A q z)) (gradU (S.spacing 0 : ℂ) U A q x)) (sq_nonneg (S.spacing 0))
      rw [hAd hU₁, mul_add] at h₄
      exact h₄.trans (by linarith only [hg₀ q z, hg₀ q x, hτ])
    · have hc : 𝔖.D.unitCube x ⊆ X₀ := (hX x hx).resolve_left h₀.ne'
      have hL₁ : 𝔖.D.toDomSeq.sc x ≠ 0 := h₀.ne'
      have h₁ : 2 ≤ S.L ^ 𝔖.D.toDomSeq.sc x := (Nat.succ_le_of_lt S.one_lt_L).trans (Nat.le_self_pow hL₁ _)
      have h₂ : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x := hd.trans (Nat.pow_le_pow_right S.L_pos hsc)
      have hball (y : Site S.size) (hy : d1 x y ≤ d1 x z) (κ l : Fin 4) : plaqCorners y κ l ⊆ X₀ := hcor hc (l := S.L ^ 𝔖.D.toDomSeq.sc x) ((dinf_comm y x).trans_le ((dinf_le_d1 x y).trans (hy.trans h₂))) (by omega) κ l
      have h₃ : plaqCorners z q.1 q.2 ⊆ X₀ := hball z le_rfl q.1 q.2
      have h₄ := hhol i x hi q.1 q.2 z γ (fun y hy κ l ↦ (plaqIn_fineSet_cast_iff hXt).2 (hball y hy κ l)) hxz (h₂.trans (Nat.pow_le_pow_right S.L_pos (hlay x hx i hi))) hγ
      rw [show q = (q.1, q.2) from rfl, hgAB h₃, hgAB (hself hc q.1 q.2)]
      obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ‖Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U B (q.1, q.2) z) - gradU (S.spacing 0 : ℂ) U B (q.1, q.2) x‖ := ⟨_, rfl⟩
      have hM₀ : 0 ≤ M := hM ▸ norm_nonneg _
      rw [← hM] at h₄ ⊢
      have hLi (l : ℕ) : (0 : ℝ) < (S.L : ℝ) ^ l := pow_pos (by linarith only [hL]) l
      have h₅ : 0 < (d1 x z : ℝ) / (S.L : ℝ) ^ i := div_pos hd₀ (hLi i)
      change S.spacing i ^ 2 * (((d1 x z : ℝ) / (S.L : ℝ) ^ i) ^ (-((1 + βd) / 2)) * M) ≤ t i at h₄
      have h₆ : S.spacing i ^ 2 * M ≤ tb * ((d1 x z : ℝ) / (S.L : ℝ) ^ i) ^ ((1 + βd) / 2) := by
        have h₇ := mul_le_mul_of_nonneg_right (h₄.trans (ht i hi.le)) (Real.rpow_nonneg h₅.le ((1 + βd) / 2))
        refine Eq.trans_le ?_ h₇
        rw [Real.rpow_neg h₅.le]
        field_simp [(Real.rpow_pos_of_pos h₅ ((1 + βd) / 2)).ne']
      have h₇ : ((d1 x z : ℝ) / (S.L : ℝ) ^ i) ^ ((1 + βd) / 2) ≤ ((d1 x z : ℝ) / (S.L : ℝ) ^ 𝔖.D'.toDomSeq.sc x) ^ ((1 + βd) / 2) :=
        Real.rpow_le_rpow h₅.le (div_le_div_of_nonneg_left hd₀.le (hLi _) (pow_le_pow_right₀ hL (hsc.trans (hlay x hx i hi)))) hβ
      have h₈ : 𝔖.D.spacingAt x * 𝔖.D'.spacingAt x ≤ S.spacing i ^ 2 := by
        rw [sq]
        exact mul_le_mul hai haa ha'.le (hs i).le
      refine (mul_le_mul_of_nonneg_right h₈ hM₀).trans (h₆.trans ?_)
      exact mul_le_mul (by linarith only [hτ, htb]) h₇ (Real.rpow_nonneg h₅.le _) hτ₀

end CoreLean.WilsonLoop

end
