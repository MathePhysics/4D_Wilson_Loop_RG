module

public import CoreLean.WilsonLoop.Core.FactorFieldProduct
public import CoreLean.WilsonLoop.Core.Formations
public import CoreLean.WilsonLoop.Core.MovedAverageBond

/-!
# A formed pair is a small move of its base

Core, `def:evaluation-pairs`, `lem:factor-field`(ii): the configuration of a pair of the sets `𝔈_j(X; ρ)` is `e^{ia₀𝔄}W` with the base `W` of its root and the field `𝔄` of the move, the logarithm of the product of the exponentials of all formations. The scales of the formations increase towards the
root, and the radii grow less than the spacings, so that the last formation determines the size of `𝔄`.

## Main statements

* `movedForm_bounds`: the form of a product of two exponentials on a set of the torus, in one unit.
* `Formed.exists_moveForm`: **the field of the move of a formed pair**, at most `4ρ_{2,j}` in the unit of the scale `j` of the pair.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedVariational PairConcrete LatticePaths RetainedSmallField

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

/-- **The form of a product of two exponentials**, `e^{ia₀C} = e^{ia₀A}e^{ia₀B}` (Core, `lem:product`, one step of `lem:factor-field`(ii)): if `A` and `B` have their values in `𝔤^c` on the bonds of `X`, with `s‖A‖, s²‖∇_UA‖ ≤ p` and `s‖B‖, s²‖∇_UB‖ ≤ q` in a unit `s ≥ a₀`, then so has `C`, with the
bound `9(p + q)/8`. -/
theorem movedForm_bounds (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} (hU : ∀ μ x, U μ x ∈ G.carrier) {A B : Form1 N (SequenceAverages.N0 S)} {s p q : ℝ} (hs : a0 S ≤ s) (hp : p ≤ 1 / 1024) (hq : q ≤ 1 / 1024)
    (hp₀ : 0 ≤ p) (hq₀ : 0 ≤ q) (hA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A μ x ∈ G.lieC ∧ s * ‖A μ x‖ ≤ p) (hA' : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → s ^ 2 * ‖Transports.gradU (aC S) U A (μ, ν) x‖ ≤ p)
    (hB : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → B μ x ∈ G.lieC ∧ s * ‖B μ x‖ ≤ q) (hB' : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → s ^ 2 * ‖Transports.gradU (aC S) U B (μ, ν) x‖ ≤ q) :
    (∀ μ x, x ∈ bondsOf (fineSet S X) μ → movedForm (a0 S) A B μ x ∈ G.lieC ∧ s * ‖movedForm (a0 S) A B μ x‖ ≤ 9 / 8 * (p + q) ∧
      expU (Complex.I • (aC S • movedForm (a0 S) A B μ x)) = expU (Complex.I • (aC S • A μ x)) * expU (Complex.I • (aC S • B μ x))) ∧
    ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → s ^ 2 * ‖Transports.gradU (aC S) U (movedForm (a0 S) A B) (μ, ν) x‖ ≤ 9 / 8 * (p + q) := by
  have ha : 0 < a0 S := a0_pos S
  have hs₀ : 0 < s := ha.trans_le hs
  have ha' : (aC S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have nsm (M : Matrix (Fin N) (Fin N) ℂ) : ‖aC S • M‖ = a0 S * ‖M‖ := by
    rw [norm_smul]
    exact congrArg (· * ‖M‖) ((Complex.norm_real _).trans (Real.norm_of_nonneg ha.le))
  have hlow {M : Matrix (Fin N) (Fin N) ℂ} {t : ℝ} (h : s * ‖M‖ ≤ t) : a0 S * ‖M‖ ≤ t := (mul_le_mul_of_nonneg_right hs (norm_nonneg M)).trans h
  -- the difference of the forms of two products
  have key {Y Z Y' Z' : Matrix (Fin N) (Fin N) ℂ} {d : ℝ} (hd : 0 ≤ d) (hY : a0 S * ‖Y‖ ≤ p) (hZ : a0 S * ‖Z‖ ≤ q) (hY' : a0 S * ‖Y'‖ ≤ p) (hZ' : a0 S * ‖Z'‖ ≤ q) (hy : d * ‖Y' - Y‖ ≤ p) (hz : d * ‖Z' - Z‖ ≤ q) :
      d * ‖(aC S)⁻¹ • psi (aC S • Y') (aC S • Z') - (aC S)⁻¹ • psi (aC S • Y) (aC S • Z)‖ ≤ 9 / 8 * (p + q) := by
    have h : ‖(aC S)⁻¹ • psi (aC S • Y') (aC S • Z') - (aC S)⁻¹ • psi (aC S • Y) (aC S • Z) - (Y' - Y) - (Z' - Z)‖ ≤ 64 * a0 S * (‖Z'‖ * ‖Y' - Y‖ + ‖Y‖ * ‖Z' - Z‖) :=
      norm_inv_smul_psi_sub_sub_sub_le ha (by linarith only [hY, hp]) (by linarith only [hZ, hq]) (by linarith only [hY', hp]) (by linarith only [hZ', hq])
    have h₁ := (norm_le_insert' (_ - _ - (Y' - Y)) (Z' - Z)).trans (add_le_add_right h _)
    have h₂ := (norm_le_insert' (_ - _) (Y' - Y)).trans (add_le_add_right h₁ _)
    refine (mul_le_mul_of_nonneg_left h₂ hd).trans ?_
    have h₃ : a0 S * ‖Z'‖ * (d * ‖Y' - Y‖) ≤ q * p := mul_le_mul hZ' hy (mul_nonneg hd (norm_nonneg _)) hq₀
    have h₄ : a0 S * ‖Y‖ * (d * ‖Z' - Z‖) ≤ p * q := mul_le_mul hY hz (mul_nonneg hd (norm_nonneg _)) hp₀
    have h₅ : p * q ≤ 1 / 1024 * q := mul_le_mul_of_nonneg_right hp hq₀
    linarith only [hy, hz, h₃, h₄, h₅, hp₀, hq₀]
  refine ⟨fun μ x hx ↦ ?_, fun μ ν x hx ↦ ?_⟩
  · obtain ⟨hA₁, hA₂⟩ := hA μ x hx
    obtain ⟨hB₁, hB₂⟩ := hB μ x hx
    have hA₃ := hlow hA₂
    have hB₃ := hlow hB₂
    refine ⟨?_, ?_, ?_⟩
    · exact (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ hA₁) ((G.lieCSubmodule hG).smul_mem _ hB₁) ((nsm _).trans_lt (by linarith only [hA₃, hp])) ((nsm _).trans_lt (by linarith only [hB₃, hq])))
    · have h := key (Y := 0) (Z := 0) hs₀.le (by rwa [norm_zero, mul_zero]) (by rwa [norm_zero, mul_zero]) hA₃ hB₃ (by rwa [sub_zero]) (by rwa [sub_zero])
      rw [smul_zero, psi_zero_right (by rw [norm_zero]; norm_num), smul_zero, sub_zero] at h
      exact h
    · have e : aC S • movedForm (a0 S) A B μ x = psi (aC S • A μ x) (aC S • B μ x) := smul_inv_smul₀ ha' _
      rw [e]
      refine Units.ext ?_
      rw [Units.val_mul, expU_val, expU_val, expU_val]
      exact exp_I_psi (by rw [nsm, nsm]; linarith only [hA₃, hB₃, hp, hq, Real.log_two_gt_d9])
  · obtain ⟨hx₀, hxμ, hxν, hxμν⟩ := hx
    have hu : U μ x ∈ G.carrier := hU μ x
    have hd (F : Form1 N (SequenceAverages.N0 S)) : s ^ 2 / a0 S * ‖Ad (U μ x) (F ν (x + unit _ μ)) - F ν x‖ = s ^ 2 * ‖Transports.gradU (aC S) U F (μ, ν) x‖ := by
      have h₁ : ‖Transports.gradU (aC S) U F (μ, ν) x‖ = (a0 S)⁻¹ * ‖Ad (U μ x) (F ν (x + unit _ μ)) - F ν x‖ := by
        rw [Transports.gradU, Dfw, norm_smul, norm_inv]
        exact congrArg (fun t : ℝ ↦ t⁻¹ * _) ((Complex.norm_real _).trans (Real.norm_of_nonneg ha.le))
      rw [h₁, div_eq_mul_inv, mul_assoc]
    have hb : x ∈ bondsOf (fineSet S X) ν := ⟨hx₀, hxν⟩
    have hb' : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hxμ, hxμν⟩
    have e : Ad (U μ x) (movedForm (a0 S) A B ν (x + unit _ μ)) = (aC S)⁻¹ • psi (aC S • Ad (U μ x) (A ν (x + unit _ μ))) (aC S • Ad (U μ x) (B ν (x + unit _ μ))) := by
      rw [movedForm_apply, Ad_smul, Ad_psi, Ad_smul, Ad_smul]
    rw [← hd, e]
    exact key (by positivity) (hlow (hA ν x hb).2) (hlow (hB ν x hb).2) (by rw [G.opNorm_Ad hu]; exact hlow (hA ν _ hb').2) (by rw [G.opNorm_Ad hu]; exact hlow (hB ν _ hb').2)
      ((hd A).trans_le (hA' μ ν x ⟨hx₀, hxμ, hxν, hxμν⟩)) ((hd B).trans_le (hB' μ ν x ⟨hx₀, hxμ, hxν, hxμν⟩))

/-- **The field of the move of a formed pair** (Core, `def:evaluation-pairs`, `lem:factor-field`(ii)): let the configuration of the root be its base `W`. Then on the bonds of the domain of a pair formed from it the configuration of the pair is `e^{ia₀𝔄}W` with a `1`-form `𝔄` with values in
`𝔤^c`, and `a_j‖𝔄‖, a_j²‖∇_U𝔄‖ ≤ 4ρ_{2,j}` for the scale `j` of the pair. -/
theorem Formed.exists_moveForm {hG : G.LieInput} {Q : PairSetting hG S} {ρ : StepRadii} {𝓡 : Set (Root S N)} {r : Root S N} {tw : Bool} {P R : PairData S N} (hL : 28 ≤ S.L) (hρ : ρ.IsValid N S.L) (hU : ∀ μ x, r.P.U μ x ∈ G.carrier)
    (hW : ∀ μ x, x ∈ bondsOf (fineSet S r.P.X) μ → r.P.Ub μ x = r.W μ x) (h : Formed Q ρ 𝓡 r tw P R) :
    ∃ 𝔄 : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S P.X) μ → (𝔄 μ x ∈ G.lieC ∧ sp S.L S.k P.j * ‖𝔄 μ x‖ ≤ 4 * ρ.ρ₂ P.j) ∧ P.Ub μ x = expU (Complex.I • (aC S • 𝔄 μ x)) * r.W μ x) ∧
      ∀ μ ν x, PlaqIn (fineSet S P.X) μ ν x → sp S.L S.k P.j ^ 2 * ‖Transports.gradU (aC S) P.U 𝔄 (μ, ν) x‖ ≤ 4 * ρ.ρ₂ P.j := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hc₀ := hρ.c_nonneg
  have hL₁ : (28 : ℝ) ≤ S.L := by exact_mod_cast hL
  have hsp (i : ℕ) : 0 < sp S.L S.k i := Lattices.sp_pos S.Lpos i
  have ha (i : ℕ) : a0 S ≤ sp S.L S.k i := S.sp_mono (Nat.zero_le i) |>.trans_eq' (by simp [sp, a0])
  -- the radii are small
  have hr₀ (i : ℕ) : ρ.ρ₀ i ≤ 1 / 512 ∧ ρ.ρ₁ i ≤ 1 / 512 := by
    have h₁ := hρ.small i
    have h₂ : (1 : ℝ) / (512 * √N) ≤ 1 / 512 := one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.one_le_sqrt.2 hN])
    have h₃ : 1 * (ρ.ρ₀ i + ρ.ρ₁ i) ≤ (S.L : ℝ) ^ 2 * (ρ.ρ₀ i + ρ.ρ₁ i) := mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith only [hL₁])) (add_nonneg (hρ.ρ₀_nonneg i) (hρ.ρ₁_nonneg i))
    exact ⟨by linarith only [h₁, h₂, h₃, hρ.ρ₁_nonneg i], by linarith only [h₁, h₂, h₃, hρ.ρ₀_nonneg i]⟩
  have hc : ρ.c ≤ 1 / 16 := by
    have h₁ : 1 * ρ.c ≤ (13 + 3 * (1024 * (N : ℝ))) * ρ.CJ * ρ.Cα * ρ.c := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hN]) hρ.one_le_CJ) hρ.one_le_Cα) hc₀
    have h₂ : ρ.θ * ρ.β ≤ 1 * (1 / 4) := mul_le_mul hρ.lt_one.le hρ.β_le hρ.β_nonneg zero_le_one
    linarith only [h₁, h₂, hρ.step]
  have hP₀ (i : ℕ) : 0 ≤ ρ.ρ₂ i := mul_nonneg hc₀ (hρ.ρ₀_nonneg i)
  have hP (i : ℕ) : ρ.ρ₂ i ≤ 1 / 8192 := (mul_le_mul hc (hr₀ i).1 (hρ.ρ₀_nonneg i) (by norm_num)).trans (by norm_num)
  -- a bound in the unit of a scale in the unit of a lower one
  have hlow {i g : ℕ} (hig : i < g) {v c : ℝ} (hv : 0 ≤ v) (hc' : 0 ≤ c) : (sp S.L S.k g * v ≤ c * ρ.ρ₂ g → sp S.L S.k i * v ≤ c / 16 * ρ.ρ₂ i) ∧ (sp S.L S.k g ^ 2 * v ≤ c * ρ.ρ₂ g → sp S.L S.k i ^ 2 * v ≤ c / 16 * ρ.ρ₂ i) := by
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = (1 / 28 : ℝ) ^ (g - i) := ⟨_, rfl⟩
    have he₀ : 0 < e := he ▸ by positivity
    have he₁ : e ≤ 1 := he ▸ pow_le_one₀ (by norm_num) (by norm_num)
    have h₁ : sp S.L S.k i ≤ e * sp S.L S.k g := by
      have h₂ : sp S.L S.k g = (S.L : ℝ) ^ (g - i) * sp S.L S.k i := by
        rw [sp, sp, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hig.le]
      have h₃ : 1 ≤ e * (S.L : ℝ) ^ (g - i) := by
        rw [he, ← mul_pow]
        exact one_le_pow₀ (by linarith only [hL₁])
      rw [h₂, ← mul_assoc]
      exact le_mul_of_one_le_left (hsp i).le h₃
    have h₄ : e * ρ.ρ₂ g ≤ 1 / 16 * ρ.ρ₂ i := by
      have h₅ : ρ.ρ₂ g ≤ 3 / 4 * 2 ^ (g - i) * ρ.ρ₂ i := by
        have h₆ := mul_le_mul_of_nonneg_left (hρ.growth₀ i g hig) hc₀
        rw [StepRadii.ρ₂, StepRadii.ρ₂]
        linarith only [h₆]
      have h₆ : e * 2 ^ (g - i) ≤ 1 / 14 := by
        rw [he, ← mul_pow]
        refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ g - i)).trans ?_
        norm_num
      have h₇ := mul_le_mul_of_nonneg_left h₅ he₀.le
      have h₈ := mul_le_mul_of_nonneg_right h₆ (hP₀ i)
      linarith only [h₇, h₈, hP₀ i]
    have h₅ : c * (e * ρ.ρ₂ g) ≤ c * (1 / 16 * ρ.ρ₂ i) := mul_le_mul_of_nonneg_left h₄ hc'
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h₆ := mul_le_mul_of_nonneg_right h₁ hv
      have h₇ := mul_le_mul_of_nonneg_left h he₀.le
      linarith only [h₅, h₆, h₇]
    · have h₆ : sp S.L S.k i ^ 2 ≤ e * sp S.L S.k g ^ 2 := by
        have h₇ := pow_le_pow_left₀ (hsp i).le h₁ 2
        have h₈ : e * (e * sp S.L S.k g ^ 2) ≤ 1 * (e * sp S.L S.k g ^ 2) := mul_le_mul_of_nonneg_right he₁ (by positivity)
        linarith only [h₇, h₈]
      have h₇ := mul_le_mul_of_nonneg_right h₆ hv
      have h₈ := mul_le_mul_of_nonneg_left h he₀.le
      linarith only [h₅, h₇, h₈]
  have hle {i g : ℕ} (hig : i ≤ g) {v c : ℝ} (hv : 0 ≤ v) (hc' : 0 ≤ c) : (sp S.L S.k g * v ≤ c * ρ.ρ₂ g → sp S.L S.k i * v ≤ c * ρ.ρ₂ i) ∧ (sp S.L S.k g ^ 2 * v ≤ c * ρ.ρ₂ g → sp S.L S.k i ^ 2 * v ≤ c * ρ.ρ₂ i) := by
    rcases hig.eq_or_lt with rfl | hlt
    · exact ⟨id, id⟩
    · have h₁ : c / 16 * ρ.ρ₂ i ≤ c * ρ.ρ₂ i := mul_le_mul_of_nonneg_right (by linarith only [hc']) (hP₀ i)
      exact ⟨fun h ↦ ((hlow hlt hv hc').1 h).trans h₁, fun h ↦ ((hlow hlt hv hc').2 h).trans h₁⟩
  -- the invariant: the constant is `2`, and `4` after a twist
  obtain ⟨κ, hκ⟩ : ∃ κ : Bool → ℝ, κ = fun b ↦ if b then 4 else 2 := ⟨_, rfl⟩
  have hκt : κ true = 4 := by rw [hκ]; rfl
  have hκf : κ false = 2 := by rw [hκ]; rfl
  have hκ₄ (b : Bool) : 0 ≤ κ b ∧ κ b ≤ 4 := by cases b <;> [rw [hκf]; rw [hκt]] <;> norm_num
  suffices H : ∃ 𝔄 : Form1 N (SequenceAverages.N0 S), (∀ μ x, x ∈ bondsOf (fineSet S P.X) μ → (𝔄 μ x ∈ G.lieC ∧ sp S.L S.k P.j * ‖𝔄 μ x‖ ≤ κ tw * ρ.ρ₂ P.j) ∧ P.Ub μ x = expU (Complex.I • (aC S • 𝔄 μ x)) * r.W μ x) ∧
      ∀ μ ν x, PlaqIn (fineSet S P.X) μ ν x → sp S.L S.k P.j ^ 2 * ‖Transports.gradU (aC S) r.P.U 𝔄 (μ, ν) x‖ ≤ κ tw * ρ.ρ₂ P.j by
    obtain ⟨𝔄, h₁, h₂⟩ := H
    have h₃ : κ tw * ρ.ρ₂ P.j ≤ 4 * ρ.ρ₂ P.j := mul_le_mul_of_nonneg_right (hκ₄ tw).2 (hP₀ _)
    exact ⟨𝔄, fun μ x hx ↦ ⟨⟨(h₁ μ x hx).1.1, (h₁ μ x hx).1.2.trans h₃⟩, (h₁ μ x hx).2⟩, fun μ ν x hx ↦ by rw [h.shape.2.2.1]; exact (h₂ μ ν x hx).trans h₃⟩
  have hbm {Y Z : Set (Tor (ellT S.L S.mT))} (hYZ : Y ⊆ Z) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S Y) μ) : x ∈ bondsOf (fineSet S Z) μ := ⟨hYZ hx.1, hYZ hx.2⟩
  have hpm {Y Z : Set (Tor (ellT S.L S.mT))} (hYZ : Y ⊆ Z) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (fineSet S Y) μ ν x) : PlaqIn (fineSet S Z) μ ν x := ⟨hYZ hx.1, hYZ hx.2.1, hYZ hx.2.2.1, hYZ hx.2.2.2⟩
  have hsup {Y : Set (Tor (ellT S.L S.mT))} {A : Form1 N (SequenceAverages.N0 S)} {g : ℕ} (h : sp S.L S.k g * sup1On S Y A ≤ ρ.ρ₂ g) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S Y) μ) : sp S.L S.k g * ‖A μ x‖ ≤ ρ.ρ₂ g :=
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) ↦ q.2 ∈ bondsOf (fineSet S Y) q.1) (f := fun q ↦ ‖A q.1 q.2‖) (a := (μ, x)) hx) (hsp g).le).trans h
  have hgrad {Y : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {A : Form1 N (SequenceAverages.N0 S)} {g : ℕ} (h : sp S.L S.k g ^ 2 * supGradOn S Y V A ≤ ρ.ρ₂ g) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : PlaqIn (fineSet S Y) μ ν x) :
      sp S.L S.k g ^ 2 * ‖Transports.gradU (aC S) V A (μ, ν) x‖ ≤ ρ.ρ₂ g :=
    (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) ↦ PlaqIn (fineSet S Y) q.1 q.2.1 q.2.2) (f := fun q ↦ ‖Transports.gradU (aC S) V A (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) hx) (sq_nonneg _)).trans h
  induction h with
  | root hr hb =>
    have hg (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) : Transports.gradU (aC S) r.P.U (0 : Form1 N (SequenceAverages.N0 S)) (μ, ν) x = 0 := by
      have hA (V : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad V (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := map_zero (RelativeAverage.AdL V)
      simp [Transports.gradU, Dfw, hA]
    refine ⟨0, fun μ x hx ↦ ⟨⟨G.lie_subset_lieC G.zero_mem_lie, ?_⟩, ?_⟩, fun μ ν x hx ↦ ?_⟩
    · rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]
      exact mul_nonneg (hκ₄ false).1 (hP₀ _)
    · rw [Pi.zero_apply, Pi.zero_apply, smul_zero, smul_zero, expU_zero, one_mul]
      exact hW μ x (hbm hb.set hx)
    · rw [hg, norm_zero, mul_zero]
      exact mul_nonneg (hκ₄ false).1 (hP₀ _)
  | @moved tw' P' R' n j Ω X A ψ' hP' hex hbase hPj hjn hb hA ih =>
    obtain ⟨𝔄, h₁, h₂⟩ := ih
    have hPU : P'.U = r.P.U := hP'.shape.2.2.1
    have hlt : n < P'.j := by omega
    have hκ' : κ tw' / 16 * ρ.ρ₂ n ≤ 1 / 4 * ρ.ρ₂ n := mul_le_mul_of_nonneg_right (by linarith only [(hκ₄ tw').2]) (hP₀ n)
    have hs (v : ℝ) (hv : v ≤ 9 / 8 * (ρ.ρ₂ n + 1 / 4 * ρ.ρ₂ n)) : v ≤ 2 * ρ.ρ₂ n := by linarith only [hv, hP₀ n]
    obtain ⟨hB₁, hB₂⟩ := movedForm_bounds (S := S) (X := X) (U := r.P.U) hG hU (A := A) (B := 𝔄) (s := sp S.L S.k n) (p := ρ.ρ₂ n) (q := 1 / 4 * ρ.ρ₂ n) (ha n) (by linarith only [hP n]) (by linarith only [hP n]) (hP₀ n) (by linarith only [hP₀ n])
      (fun μ x hx ↦ ⟨hA.form_mem μ x, hsup hA.form.sup hx⟩) (fun μ ν x hx ↦ hPU ▸ hgrad hA.form.grad hx) (fun μ x hx ↦ ⟨(h₁ μ x (hbm hb.set hx)).1.1, ((hlow hlt (norm_nonneg _) (hκ₄ tw').1).1 (h₁ μ x (hbm hb.set hx)).1.2).trans hκ'⟩)
      fun μ ν x hx ↦ ((hlow hlt (norm_nonneg _) (hκ₄ tw').1).2 (h₂ μ ν x (hpm hb.set hx))).trans hκ'
    rw [hκf]
    refine ⟨movedForm (a0 S) A 𝔄, fun μ x hx ↦ ⟨⟨(hB₁ μ x hx).1, (hle hjn (norm_nonneg _) (by norm_num)).1 (hs _ (hB₁ μ x hx).2.1)⟩, ?_⟩, fun μ ν x hx ↦ (hle hjn (norm_nonneg _) (by norm_num)).2 (hs _ (hB₂ μ ν x hx))⟩
    rw [(hB₁ μ x hx).2.2, mul_assoc, ← (h₁ μ x (hbm hb.set hx)).2]
    rfl
  | @free i j Ω' Ω X' X A J hr hb hex hb' hA =>
    have hX : X ⊆ r.P.X := hb'.set.trans hb.set
    have hs (v : ℝ) (hv : v ≤ ρ.ρ₂ i) : v ≤ 2 * ρ.ρ₂ i := by linarith only [hv, hP₀ i]
    rw [hκf]
    refine ⟨A, fun μ x hx ↦ ⟨⟨hA.form_mem μ x, (hle hb'.scale (norm_nonneg _) (by norm_num)).1 (hs _ (hsup hA.form_sup hx))⟩, ?_⟩, fun μ ν x hx ↦ (hle hb'.scale (norm_nonneg _) (by norm_num)).2 (hs _ (hgrad hA.form_grad hx))⟩
    rw [← hW μ x (hbm hX hx)]
    rfl
  | @twisted P' R' j Ω X l hP' hex hbase hb hl ih =>
    obtain ⟨𝔄, h₁, h₂⟩ := ih
    have hPU : P'.U = r.P.U := hP'.shape.2.2.1
    obtain ⟨-, A', K, ψ, p, hE⟩ := hex
    have hΩ₀ : P'.Ω 0 = Set.univ := Set.eq_univ_of_univ_subset (hb.zero ▸ hb.seq 0 (Nat.zero_le _))
    -- the function of the twist and its transport are small
    have hl₀ {z : Site (SequenceAverages.N0 S)} (hz : z ∈ fineSet S X) : ‖l z‖ ≤ 1 / 2048 := by
      obtain ⟨i, hi, -⟩ := exists_inLayer hb.zero j z
      exact (hl.size i z hi z hz (by rw [dist_self]; exact (hsp i).le)).1
    have hl₁ {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) μ) : ‖Ad (P'.Ub μ x) (l (x + unit _ μ))‖ ≤ 1 / 1024 := by
      obtain ⟨i, hi, -⟩ := exists_inLayer hΩ₀ P'.j x
      have h₃ := (mul_le_mul_of_nonneg_right (ha i) (norm_nonneg (A' μ x))).trans (hE.form_sup i x hi μ (hbm hb.set hx))
      have h₄ : ρ.factor .large P'.j i * ρ.ρ₁ i ≤ 1 * (1 / 512) := mul_le_mul (hρ.factor_mem .large hi.le).2 (hr₀ i).2 (hρ.ρ₁_nonneg i) zero_le_one
      have h₅ : ‖aC S • A' μ x‖ ≤ 1 / 8 := by
        rw [norm_smul]
        refine (congrArg (· * ‖A' μ x‖) ((Complex.norm_real _).trans (Real.norm_of_nonneg (a0_pos S).le))).trans_le ?_
        linarith only [h₃, h₄]
      rw [hE.rep μ x (hbm hb.set hx), mul_smul]
      have h₆ := norm_Ad_expU_mul_le h₅ (G.unitary _ (hE.real_mem μ x)) (l (x + unit _ μ))
      linarith only [h₆, hl₀ hx.2]
    have hmem {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (fineSet S X) μ) : twistForm P'.Ub l μ x ∈ G.lieC :=
      (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG (hl.mem x) ((G.lieCSubmodule hG).neg_mem (G.Ad_mem_lieC hG (hE.pair_mem μ x) (hl.mem _))) (by linarith only [hl₀ hx.1]) (by rw [norm_neg]; linarith only [hl₁ hx]))
    obtain ⟨g, hg⟩ : ∃ g, g = P'.j := ⟨_, rfl⟩
    rw [hκf, ← hg] at h₁ h₂
    have hf := hl.form_sup
    have hf' := hl.form_grad
    rw [← hg] at hf hf'
    have hjg : j ≤ g := hg ▸ hb.scale
    have hs (v : ℝ) (hv : v ≤ 9 / 8 * (ρ.ρ₂ g + 2 * ρ.ρ₂ g)) : v ≤ 4 * ρ.ρ₂ g := by linarith only [hv, hP₀ g]
    obtain ⟨hB₁, hB₂⟩ := movedForm_bounds (S := S) (X := X) (U := r.P.U) hG hU (A := twistForm P'.Ub l) (B := 𝔄) (s := sp S.L S.k g) (p := ρ.ρ₂ g) (q := 2 * ρ.ρ₂ g) (ha g) (by linarith only [hP g]) (by linarith only [hP g]) (hP₀ g) (by linarith only [hP₀ g])
      (fun μ x hx ↦ ⟨hmem hx, hsup hf hx⟩) (fun μ ν x hx ↦ hPU ▸ hgrad hf' hx) (fun μ x hx ↦ (h₁ μ x (hbm hb.set hx)).1) fun μ ν x hx ↦ h₂ μ ν x (hpm hb.set hx)
    rw [hκt]
    refine ⟨movedForm (a0 S) (twistForm P'.Ub l) 𝔄, fun μ x hx ↦ ⟨⟨(hB₁ μ x hx).1, (hle hjg (norm_nonneg _) (by norm_num)).1 (hs _ (hB₁ μ x hx).2.1)⟩, ?_⟩, fun μ ν x hx ↦ (hle hjg (norm_nonneg _) (by norm_num)).2 (hs _ (hB₂ μ ν x hx))⟩
    rw [(hB₁ μ x hx).2.2, mul_assoc, ← (h₁ μ x (hbm hb.set hx)).2]
    exact gauge_twist_eq P'.Ub l (by linarith only [hl₀ hx.1, hl₁ hx])

end CoreLean.WilsonLoop

end
