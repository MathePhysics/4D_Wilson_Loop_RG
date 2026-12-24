module

public import CoreLean.BlockInverseKernel
public import CoreLean.ParametrixIII

@[expose] public section

/-! # `lem:block-inverse-walks`, (P4): an operator on the data on a set of bonds and its scaled kernel

The chart of `block_extension` speaks about the scaled kernels of the block forms: the entry `𝒜[c, c']` multiplied by
`a_c a_{c'}^{-3}` (`a_c = c.ac`, the spacing of the bond), as an operator on `ℂ^{N×N}` (`flat`). For a finite set `s`
of bonds (a `Finset` of a set `R` of bonds) and an operator `F` on the data with `F = 1_sF1_s`, whose scaled entries on
`s` form the kernel `𝒦`: with the scalings `f ↦ (a_c³f(c))_c` of the inputs (`scIn`) and `g ↦ (a_cg(c))_c` of the
outputs (`scOut`), `scOut∘F = 𝒦∘scIn` (`scOut_comp_eq`). If `𝒦` is invertible and the solutions of `𝒦u = δ_{c'}w`
satisfy `‖u(c)‖ ≤ C(c, c')‖w‖`, then `F` is invertible on the functions on `s` with the inverse
`Γ = scIn^{-1}𝒦^{-1}scOut`, whose entries are at most `√N a_c^{-3}a_{c'}C(c, c')` (`scaled_inverse`): the factor `√N`
compares the operator norm of `ℂ^{N×N}` with that of the matrices. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SequenceIndex
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom} {R : Set (LBond S)} [Fintype R] (s : Finset R)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)
local notation "Dat" => (LBond S → Mat) →L[ℂ] (LBond S → Mat)

/-- The bonds of `s`. -/
def sBonds : Set (LBond S) := {b | ∃ hb : b ∈ R, (⟨b, hb⟩ : R) ∈ s}

lemma mem_sBonds (k : s) : k.1.1 ∈ sBonds s := ⟨k.1.2, k.2⟩

/-- The scaling `f ↦ (a_c³f(c))_{c ∈ s}` of the inputs. -/
def scIn : (LBond S → Mat) →ₗ[ℂ] L2 s EN where
  toFun f := WithLp.toLp 2 fun k => flat ((((k.1.1.ac ^ 3 : ℝ)) : ℂ) • f k.1.1)
  map_add' f g := PiLp.ext fun k => by simp [smul_add]
  map_smul' a f := PiLp.ext fun k => by
    simp only [Pi.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, RingHom.id_apply, ← map_smul]
    rw [smul_comm]

/-- The scaling `g ↦ (a_cg(c))_{c ∈ s}` of the outputs. -/
def scOut : (LBond S → Mat) →ₗ[ℂ] L2 s EN where
  toFun g := WithLp.toLp 2 fun k => flat ((((k.1.1.ac : ℝ)) : ℂ) • g k.1.1)
  map_add' f g := PiLp.ext fun k => by simp [smul_add]
  map_smul' a f := PiLp.ext fun k => by
    simp only [Pi.smul_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, RingHom.id_apply, ← map_smul]
    rw [smul_comm]

open Classical in
/-- The inverse of the input scaling, extended by `0` off `s`. -/
def unIn : L2 s EN →ₗ[ℂ] (LBond S → Mat) where
  toFun u b := if h : b ∈ sBonds s then (((b.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (u.ofLp ⟨⟨b, h.1⟩, h.2⟩) else 0
  map_add' u v := funext fun b => by
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, smul_add]
    split_ifs <;> simp
  map_smul' a u := funext fun b => by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
    split_ifs
    · rw [smul_comm]
    · simp

lemma scIn_apply (f : LBond S → Mat) (k : s) :
    (scIn s f).ofLp k = flat ((((k.1.1.ac ^ 3 : ℝ)) : ℂ) • f k.1.1) := rfl

lemma scOut_apply (g : LBond S → Mat) (k : s) : (scOut s g).ofLp k = flat ((((k.1.1.ac : ℝ)) : ℂ) • g k.1.1) := rfl

open Classical in
lemma unIn_apply_mem (u : L2 s EN) (k : s) :
    unIn s u k.1.1 = (((k.1.1.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (u.ofLp k) := by
  show (if h : k.1.1 ∈ sBonds s then _ else 0) = _
  rw [dite_cond_eq_true (eq_true (mem_sBonds s k))]

open Classical in
lemma unIn_apply_not (u : L2 s EN) {b : LBond S} (hb : b ∉ sBonds s) : unIn s u b = 0 := by
  show (if h : b ∈ sBonds s then _ else 0) = _
  rw [dite_cond_eq_false (eq_false hb)]

/-- The element of `s` over a bond of `s`. -/
def sElem {b : LBond S} (h : b ∈ sBonds s) : s := ⟨⟨b, h.1⟩, h.2⟩

lemma sElem_val {b : LBond S} (h : b ∈ sBonds s) : (sElem s h).1.1 = b := rfl

lemma sElem_eq (k : s) : sElem s (mem_sBonds s k) = k := rfl

lemma val_val_injective : Function.Injective fun k : s => k.1.1 :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

lemma ac3_ne (b : LBond S) : (((b.ac ^ 3 : ℝ)) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (pow_ne_zero _ b.ac_pos.ne')

lemma ac_ne (b : LBond S) : (((b.ac : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr b.ac_pos.ne'

/-- `scIn∘unIn = 1`. -/
lemma scIn_unIn (u : L2 s EN) : scIn s (unIn s u) = u := by
  refine PiLp.ext fun k => ?_
  show (scIn s (unIn s u)).ofLp k = u.ofLp k
  rw [scIn_apply, unIn_apply_mem, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (pow_ne_zero _ k.1.1.ac_pos.ne'),
    Complex.ofReal_one, one_smul, LinearEquiv.apply_symm_apply]

/-- `unIn∘scIn = 1_s`. -/
lemma unIn_scIn (f : LBond S → Mat) : unIn s (scIn s f) = restrBonds (sBonds s) f := by
  funext b
  rw [restr_apply]
  by_cases hb : b ∈ sBonds s
  · rw [if_pos hb, ← sElem_val s hb, unIn_apply_mem, scIn_apply, LinearEquiv.symm_apply_apply, smul_smul,
      ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_ne_zero _ (sElem s hb).1.1.ac_pos.ne'), Complex.ofReal_one, one_smul]
  · rw [if_neg hb, unIn_apply_not s _ hb]

/-- The outputs are read on `s`. -/
lemma scOut_restr (g : LBond S → Mat) : scOut s (restrBonds (sBonds s) g) = scOut s g := by
  refine PiLp.ext fun k => ?_
  show (scOut s _).ofLp k = (scOut s g).ofLp k
  rw [scOut_apply, scOut_apply, restr_apply, if_pos (mem_sBonds s k)]

lemma restr_unIn (u : L2 s EN) : restrBonds (sBonds s) (unIn s u) = unIn s u := by
  funext b
  rw [restr_apply]
  split_ifs with hb
  · rfl
  · rw [unIn_apply_not s _ hb]

lemma restr_restr_self (g : LBond S → Mat) :
    restrBonds (sBonds s) (restrBonds (sBonds s) g) = restrBonds (N := N) (sBonds s) g := by
  funext b
  rw [restr_apply, restr_apply]
  split_ifs <;> rfl

/-- **The output scaling is injective on the functions on `s`.** -/
lemma eq_of_scOut {g₁ g₂ : LBond S → Mat} (h₁ : restrBonds (sBonds s) g₁ = g₁) (h₂ : restrBonds (sBonds s) g₂ = g₂)
    (h : scOut s g₁ = scOut s g₂) : g₁ = g₂ := by
  funext b
  by_cases hb : b ∈ sBonds s
  · have hk := congrArg (fun v : L2 s EN => v.ofLp (sElem s hb)) h
    simp only [scOut_apply, sElem_val] at hk
    exact smul_right_injective Mat (ac_ne b) (flat.injective hk)
  · rw [← h₁, ← h₂, restr_apply, restr_apply, if_neg hb, if_neg hb]

lemma entry_smul (F : Dat) (c c' : LBond S) (a : ℂ) (Z : Mat) : entry F c c' (a • Z) = a • entry F c c' Z := by
  unfold entry
  rw [Pi.single_smul, map_smul, Pi.smul_apply]

/-- `1_s f = Σ_{c' ∈ s} δ_{c'}f(c')`. -/
lemma restr_eq_sum (f : LBond S → Mat) :
    restrBonds (sBonds s) f = ∑ k' : s, Pi.single k'.1.1 (f k'.1.1) := by
  funext b
  rw [restr_apply, Finset.sum_apply]
  by_cases hb : b ∈ sBonds s
  · rw [if_pos hb, Finset.sum_eq_single (sElem s hb)]
    · rw [sElem_val, Pi.single_eq_same]
    · intro k' _ hk'
      have hne : b ≠ k'.1.1 := fun he =>
        hk' (val_val_injective s (show k'.1.1 = (sElem s hb).1.1 from he.symm))
      rw [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    refine (Finset.sum_eq_zero fun k' _ => ?_).symm
    have hne : b ≠ k'.1.1 := fun he => hb (he ▸ mem_sBonds s k')
    rw [Pi.single_eq_of_ne hne]

/-- **The scaled kernel**: if the scaled entries of `F` on `s` form `𝒦`, then `scOut∘F∘1_s = 𝒦∘scIn`. -/
lemma scOut_comp_eq (F : Dat) (Kf : s → s → (EN →L[ℂ] EN))
    (hK : ∀ (k k' : s) (Z : Mat), Kf k k' (flat Z) =
      flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry F k.1.1 k'.1.1 Z))
    (f : LBond S → Mat) : scOut s (F (restrBonds (sBonds s) f)) = kerApply Kf (scIn s f) := by
  refine PiLp.ext fun k => ?_
  show (scOut s _).ofLp k = (kerApply Kf (scIn s f)).ofLp k
  rw [scOut_apply, kerApply_apply, restr_eq_sum, map_sum, Finset.sum_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun k' _ => ?_
  rw [scIn_apply, hK, entry_smul, smul_smul, ← Complex.ofReal_mul]
  have e : k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ * k'.1.1.ac ^ 3 = k.1.1.ac := by
    rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ k'.1.1.ac_pos.ne'), mul_one]
  rw [e]
  rfl

lemma scOut_single (k' : s) (Z : Mat) :
    scOut s (Pi.single k'.1.1 Z) = single k' (flat ((((k'.1.1.ac : ℝ)) : ℂ) • Z)) := by
  refine PiLp.ext fun k => ?_
  show (scOut s _).ofLp k = (single k' _).ofLp k
  rw [scOut_apply]
  simp only [single, WithLp.ofLp_toLp]
  by_cases h : k = k'
  · subst h
    rw [Pi.single_eq_same, Pi.single_eq_same]
  · have hne : k.1.1 ≠ k'.1.1 := fun he => h (val_val_injective s he)
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne h, smul_zero, map_zero]

/-- **The inverse from the scaled kernel**: if `F = 1_sF1_s` has the scaled kernel `𝒦` on `s`, `𝒦` is invertible, and
the solutions of `𝒦u = δ_{c'}w` satisfy `‖u(c)‖ ≤ C(c, c')‖w‖`, then `F` is invertible on the functions on `s`, with
an inverse `Γ = 1_sΓ1_s` whose entries are at most `√N a_c^{-3}a_{c'}C(c, c')`. -/
theorem scaled_inverse (F : Dat) (hFl : (restrBonds (sBonds s)).comp F = F)
    (hFr : F.comp (restrBonds (sBonds s)) = F) (Kf : s → s → (EN →L[ℂ] EN))
    (hK : ∀ (k k' : s) (Z : Mat), Kf k k' (flat Z) =
      flat ((((k.1.1.ac * (k'.1.1.ac ^ 3)⁻¹ : ℝ)) : ℂ) • entry F k.1.1 k'.1.1 Z))
    (hbij : Function.Bijective (kerLin Kf)) (C : s → s → ℝ) (hC0 : ∀ k k', 0 ≤ C k k')
    (hC : ∀ (k k' : s) (u : L2 s EN) (w : EN), kerApply Kf u = single k' w → ‖u.ofLp k‖ ≤ C k k' * ‖w‖) :
    ∃ Γ : Dat, F.comp Γ = restrBonds (sBonds s) ∧ Γ.comp F = restrBonds (sBonds s) ∧
      Γ.comp (restrBonds (sBonds s)) = Γ ∧ (restrBonds (sBonds s)).comp Γ = Γ ∧
      ∀ (k k' : s) (Z : Mat), ‖entry Γ k.1.1 k'.1.1 Z‖ ≤
        Real.sqrt N * ((k.1.1.ac ^ 3)⁻¹ * k'.1.1.ac) * C k k' * ‖Z‖ := by
  let e := LinearEquiv.ofBijective (kerLin Kf) hbij
  have he : ∀ x, e x = kerApply Kf x := fun _ => rfl
  let Γ : Dat := LinearMap.toContinuousLinearMap (unIn s ∘ₗ e.symm.toLinearMap ∘ₗ scOut s)
  have hΓ : ∀ g, Γ g = unIn s (e.symm (scOut s g)) := fun _ => rfl
  have hFrf : ∀ f, F (restrBonds (sBonds s) f) = F f := fun f => by
    rw [← ContinuousLinearMap.comp_apply, hFr]
  refine ⟨Γ, ?_, ?_, ?_, ?_, ?_⟩
  · -- `FΓ = 1_s`
    ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ]
    refine eq_of_scOut s ?_ (restr_restr_self s g) ?_
    · rw [← ContinuousLinearMap.comp_apply, hFl]
    · rw [← restr_unIn, scOut_comp_eq s F Kf hK, scIn_unIn, ← he, LinearEquiv.apply_symm_apply, scOut_restr]
  · -- `ΓF = 1_s`
    ext1 f
    rw [ContinuousLinearMap.comp_apply, hΓ, ← hFrf, scOut_comp_eq s F Kf hK, ← he, LinearEquiv.symm_apply_apply,
      unIn_scIn]
  · ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ, hΓ, scOut_restr]
  · ext1 g
    rw [ContinuousLinearMap.comp_apply, hΓ, restr_unIn]
  · -- the entries
    intro k k' Z
    set w : EN := flat ((((k'.1.1.ac : ℝ)) : ℂ) • Z) with hw
    set u := e.symm (single k' w) with hu
    have hsol : kerApply Kf u = single k' w := by rw [← he, hu, LinearEquiv.apply_symm_apply]
    have hent : entry Γ k.1.1 k'.1.1 Z = (((k.1.1.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm (u.ofLp k) := by
      unfold entry
      rw [hΓ, scOut_single, unIn_apply_mem]
    have hw' : ‖w‖ ≤ Real.sqrt N * (k'.1.1.ac * ‖Z‖) := by
      rw [hw, norm_flat]
      refine mul_le_mul_of_nonneg_left ((hs_le_opNorm (NeZero.pos N) _).trans_eq ?_) (Real.sqrt_nonneg _)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg k'.1.1.ac_pos.le]
    have hu' : ‖flat.symm (u.ofLp k)‖ ≤ ‖u.ofLp k‖ := by
      have h := opNorm_le_sqrt_mul_hs (flat.symm (u.ofLp k))
      rwa [← norm_flat, LinearEquiv.apply_symm_apply] at h
    have ha : 0 ≤ (k.1.1.ac ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg k.1.1.ac_pos.le _)
    rw [hent, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
    calc (k.1.1.ac ^ 3)⁻¹ * ‖flat.symm (u.ofLp k)‖ ≤ (k.1.1.ac ^ 3)⁻¹ * (C k k' * ‖w‖) :=
          mul_le_mul_of_nonneg_left (hu'.trans (hC k k' u w hsol)) ha
      _ ≤ (k.1.1.ac ^ 3)⁻¹ * (C k k' * (Real.sqrt N * (k'.1.1.ac * ‖Z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (hC0 k k')) ha
      _ = _ := by ring

end WalkFamilies
end CoreLean

end
