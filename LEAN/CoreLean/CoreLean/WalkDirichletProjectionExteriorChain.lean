module

public import CoreLean.WalkDirichletProjectionFar
public import CoreLean.WalkProjIIIO5

@[expose] public section

/-! The far contributions in a block projection chain. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation:max "Form[" T "]" => (Site (SequenceAverages.N0 T) → Mat)

open scoped Classical in
private theorem projection_comp_half (T : SeqDom)
    {V₁ V₂ V₃ : Type*} {n₁ : V₁ → Bp T → ℝ} {n₂ : V₂ → Bp T → ℝ} {n₃ : V₃ → Bp T → ℝ}
    (hn₁ : ∀ f y, 0 ≤ n₁ f y) (hn₂ : ∀ f y, 0 ≤ n₂ f y)
    {A : V₂ → V₃} {R : V₁ → V₂} {Xo Xm1 Xm2 Xi : Finset (Bp T)}
    {bA bR τ c : ℝ} {pA pR : ℤ} (hbA : 0 ≤ bA) (hbR : 0 ≤ bR) (hτ : 0 ≤ τ)
    (hε : (pR.natAbs : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ τ / 4)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(τ / 4 * dB T y z)) ≤ c)
    (hA : BB (aB T) (dB T) A n₂ n₃ Xo Xm1 bA pA τ)
    (hR : BB (aB T) (dB T) R n₁ n₂ Xm2 Xi bR pR τ) :
    BB (aB T) (dB T) (A ∘ R) n₁ n₃ Xo Xi (c * (T.L : ℝ) ^ pR.natAbs * (bA * bR)) (pA + pR) (τ / 2) := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL) (by positivity : 0 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  have hr : (1 / 2 : ℝ) * τ / 2 = τ / 4 := by ring
  have h := BB_comp (aB_pos T) (dB_nonneg T) (fun y z w => T.dF_triangle y.1 z.1 w.1)
    hL hε₀ (aB_up T) (aB_dn T) hn₁ hn₂ hbA hbR hτ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hr]) (by rwa [hr]) hA hR
  rwa [show (1 - 1 / 2 : ℝ) * τ = τ / 2 by ring] at h

open scoped Classical in
private theorem projection_comp_far_half (T : SeqDom)
    {V₁ V₂ V₃ : Type*} {n₁ : V₁ → Bp T → ℝ} {n₂ : V₂ → Bp T → ℝ} {n₃ : V₃ → Bp T → ℝ}
    (hn₁ : ∀ f y, 0 ≤ n₁ f y) (hn₂ : ∀ f y, 0 ≤ n₂ f y)
    {A : V₂ → V₃} {R : V₁ → V₂} {Xo Xm1 Xm2 Xi : Finset (Bp T)}
    {bA bR τ c D : ℝ} {pA pR : ℤ} (hbA : 0 ≤ bA) (hbR : 0 ≤ bR) (hτ : 0 ≤ τ)
    (hε : (pR.natAbs : ℝ) * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ τ / 4)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(τ / 8 * dB T y z)) ≤ c)
    (hfar : ∀ y ∈ Xo, ∀ z ∈ Xm2, D ≤ dB T y z)
    (hA : BB (aB T) (dB T) A n₂ n₃ Xo Xm1 bA pA τ)
    (hR : BB (aB T) (dB T) R n₁ n₂ Xm2 Xi bR pR τ) :
    BB (aB T) (dB T) (A ∘ R) n₁ n₃ Xo Xi
      (c * (T.L : ℝ) ^ pR.natAbs * (bA * bR) * Real.exp (-(τ / 8 * D))) (pA + pR) (τ / 2) := by
  have hL : (1 : ℝ) ≤ T.L := by exact_mod_cast T.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL) (by positivity : 0 ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
  have h := BB_comp_far (aB_pos T) (dB_nonneg T) (fun y z w => T.dF_triangle y.1 z.1 w.1)
    hL hε₀ (aB_up T) (aB_dn T) hn₁ hn₂ hbA hbR hτ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [show (1 / 2 : ℝ) * τ / 2 = τ / 4 by ring])
    (by rwa [show (1 / 2 : ℝ) * τ / 4 = τ / 8 by ring]) hfar hA hR
  rwa [show (1 - 1 / 2 : ℝ) * τ = τ / 2 by ring, show (1 / 2 : ℝ) * τ / 4 = τ / 8 by ring] at h

open scoped Classical in
-- Each far intermediate block is separated from the inner end of the chain.
/-- The two exterior contributions of a projection chain have the
large-block gain whenever either end is separated from the cutoff complement. -/
theorem projection_exterior_chain_bound (T : SeqDom) (A C R : Form[T] → Form[T])
    (χ : Site (SequenceAverages.N0 T) → ℝ) (hχ : ∀ z, |χ z| ≤ 1)
    (hχc : ∀ z, |1 - χ z| ≤ 1) (Yo Yi : Finset (Bp T))
    {bA bC bR ρ c D : ℝ} (hbA : 0 ≤ bA) (hbC : 0 ≤ bC) (hbR : 0 ≤ bR)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hε : 64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c)
    (hA : BB (aB T) (dB T) A (nrmD T) (nrmB T) Yo Finset.univ bA 1 ρ)
    (hC : BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ bC (-4) ρ)
    (hR : BB (aB T) (dB T) R (nrmB T) (nrmD T) Finset.univ Yi bR 1 ρ) :
    let φ := fun z => 1 - χ z
    let O := Finset.univ.filter (fun y : Bp T => φ y.1 ≠ 0)
    let b := 2 * (c ^ 2 * (T.L : ℝ) ^ 5 * (bA * bC * bR) * Real.exp (-(ρ / 16 * D)))
    ((∀ z ∈ O, ∀ y ∈ Yi, D ≤ dB T z y) ∨ (∀ y ∈ Yo, ∀ z ∈ O, D ≤ dB T y z)) →
    BB (aB T) (dB T) (fun f => A (hmul φ (C (R f))) + A (hmul χ (C (hmul φ (R f)))))
      (nrmB T) (nrmB T) Yo Yi b (-2) (ρ / 8) := by
  dsimp only
  intro hfar
  let φ := fun z => 1 - χ z
  let L := (T.L : ℝ)
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let b := c ^ 2 * L ^ 5 * (bA * bC * bR) * Real.exp (-(ρ / 16 * D))
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast T.Lpos
  have hnD (f : Form[T]) (y : Bp T) : 0 ≤ nrmD T f y := nrmD_nonneg _ f y
  have hnB (f : Form[T]) (y : Bp T) : 0 ≤ nrmB T f y := nrmB_nonneg f y
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
  have hs (s : ℝ) (hr : ρ / 16 ≤ s) (y : Bp T) :
      ∑ z : Bp T, Real.exp (-(s * dB T y z)) ≤ c := by
    exact (Finset.sum_le_sum fun z _ =>
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hr (dB_nonneg T y z)))).trans (hsum y)
  have lower {X Y : Finset (Bp T)} {F : Form[T] → Form[T]} {n₁ n₂ : Form[T] → Bp T → ℝ}
      (hn : ∀ f y, 0 ≤ n₁ f y) {b τ τ' : ℝ} {p : ℤ} (hb : 0 ≤ b) (hτ : τ' ≤ τ)
      (hF : BB (aB T) (dB T) F n₁ n₂ X Y b p τ) :=
    BB_rate_mono (dB_nonneg T) hn (fun y _ => mul_nonneg hb (zpow_pos (aB_pos T y) _).le) hτ hF
  have coef (k : ℕ) (hk : k ≤ 5) (s : ℝ) (hs : ρ / 16 ≤ s) :
      c ^ 2 * L ^ k * (bA * bC * bR) * Real.exp (-(s * D)) ≤ b := by
    have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hs hD))
    unfold b
    gcongr
  have finish {F : Form[T] → Form[T]} {b' τ : ℝ} (hb' : b' ≤ b) (hτ : ρ / 8 ≤ τ)
      (hF : BB (aB T) (dB T) F (nrmB T) (nrmB T) Yo Yi b' (-2) τ) :
      BB (aB T) (dB T) F (nrmB T) (nrmB T) Yo Yi b (-2) (ρ / 8) :=
    lower hnB (by dsimp only [b]; positivity) hτ (BB_mono hnB (aB_pos T) hb' hF)
  have hε₁ : ε ≤ ρ / 16 := by linarith only [hε, hρ]
  have hε₃ : 3 * ε ≤ ρ / 16 := by linarith only [hε, hρ]
  have hε₄ : 4 * ε ≤ ρ / 4 := by linarith only [hε, hρ]
  have hCR := projection_comp_half T hnB hnD (pR := 1) hbC hbR hρ
    (by simpa only [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using
      hε₁.trans (by linarith : ρ / 16 ≤ ρ / 4)) (hs _ (by linarith)) hC hR
  simp only [show (1 : ℤ).natAbs = 1 by norm_num, pow_one, show (-4 + 1 : ℤ) = -3 by norm_num] at hCR
  have hFarCR := BB_hmul_out' T (φ := φ) hχc hCR
  have hFarR := BB_hmul_out' T (φ := φ) hχc hR
  suffices h : BB (aB T) (dB T) (fun f => A (hmul φ (C (R f)))) (nrmB T) (nrmB T) Yo Yi
      b (-2) (ρ / 8) ∧
      BB (aB T) (dB T) (fun f => A (hmul χ (C (hmul φ (R f))))) (nrmB T) (nrmB T) Yo Yi b (-2) (ρ / 8) by
    simpa only [show b + b = 2 * b by ring] using
      BB_add (fun f g y => nrmB_add_le f g y) hnB h.1 h.2
  rcases hfar with hIn | hOut
  · have hGainCR := BB_gain hnB (by positivity : 0 ≤ ρ / 2)
      (fun y _ => by have := aB_pos T y; positivity) hIn hFarCR
    rw [show ρ / 2 / 2 = ρ / 4 by ring] at hGainCR
    have ha := projection_comp_half T hnB hnD (pR := -3) hbA
      (by positivity : 0 ≤ c * (T.L : ℝ) * (bC * bR) * Real.exp (-(ρ / 4 * D)))
      (by positivity : 0 ≤ ρ / 4)
      (by simpa only [show (-3 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat,
        show ρ / 4 / 4 = ρ / 16 by ring] using hε₃)
      (hs _ (by linarith)) (lower hnD hbA (by linarith : ρ / 4 ≤ ρ) hA)
      hGainCR
    have hGainR := BB_gain hnB hρ
      (fun y _ => by have := aB_pos T y; positivity) hIn hFarR
    have hMid := projection_comp_half T hnB hnD (pR := 1) hbC
      (by positivity : 0 ≤ bR * Real.exp (-(ρ / 2 * D))) (by positivity : 0 ≤ ρ / 2)
      (by simpa only [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using
        hε₁.trans (by linarith : ρ / 16 ≤ ρ / 2 / 4))
      (hs _ (by linarith)) (lower hnD hbC (by linarith : ρ / 2 ≤ ρ) hC) hGainR
    simp only [show (1 : ℤ).natAbs = 1 by norm_num, pow_one,
      show (-4 + 1 : ℤ) = -3 by norm_num, show ρ / 2 / 2 = ρ / 4 by ring] at hMid
    have hb := projection_comp_half T hnB hnD (pR := -3) hbA
      (by positivity : 0 ≤ c * (T.L : ℝ) * (bC * (bR * Real.exp (-(ρ / 2 * D)))))
      (by positivity : 0 ≤ ρ / 4)
      (by simpa only [show (-3 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat,
        show ρ / 4 / 4 = ρ / 16 by ring] using hε₃)
      (hs _ (by linarith)) (lower hnD hbA (by linarith : ρ / 4 ≤ ρ) hA)
      (BB_hmul_out' T hχ hMid)
    simp only [show (-3 : ℤ).natAbs = 3 by norm_num, show (1 - 3 : ℤ) = -2 by norm_num,
      show ρ / 4 / 2 = ρ / 8 by ring, show ρ / 2 / 2 = ρ / 4 by ring] at ha hb
    refine ⟨finish ?_ le_rfl ha, finish ?_ le_rfl hb⟩
    · convert coef 4 (by norm_num) (ρ / 4) (by linarith) using 1 <;> simp only [L] <;> ring
    · convert coef 4 (by norm_num) (ρ / 2) (by linarith) using 1 <;> simp only [L] <;> ring
  · have ha := projection_comp_far_half T hnB hnD (pR := -3) hbA
      (by positivity : 0 ≤ c * (T.L : ℝ) * (bC * bR)) (by positivity : 0 ≤ ρ / 2)
      (by simpa only [show (-3 : ℤ).natAbs = 3 by norm_num, Nat.cast_ofNat] using
        hε₃.trans (by linarith : ρ / 16 ≤ ρ / 2 / 4))
      (hs _ (by linarith)) hOut (lower hnD hbA (by linarith : ρ / 2 ≤ ρ) hA) hFarCR
    have hAC := projection_comp_half T hnD hnD (pR := -4) hbA hbC hρ
      (by simpa only [show (-4 : ℤ).natAbs = 4 by norm_num, Nat.cast_ofNat] using hε₄)
      (hs _ (by linarith)) hA (BB_hmul_out' T hχ hC)
    simp only [show (-4 : ℤ).natAbs = 4 by norm_num, show (1 + -4 : ℤ) = -3 by norm_num] at hAC
    have hb := projection_comp_far_half T hnB hnD (pR := 1)
      (by positivity : 0 ≤ c * (T.L : ℝ) ^ 4 * (bA * bC)) hbR (by positivity : 0 ≤ ρ / 2)
      (by simpa only [show (1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using
        hε₁.trans (by linarith : ρ / 16 ≤ ρ / 2 / 4))
      (hs _ (by linarith)) hOut hAC (lower hnB hbR (by linarith : ρ / 2 ≤ ρ) hFarR)
    simp only [show (-3 : ℤ).natAbs = 3 by norm_num, show (1 : ℤ).natAbs = 1 by norm_num, pow_one,
      show (1 - 3 : ℤ) = -2 by norm_num, show (-3 + 1 : ℤ) = -2 by norm_num,
      show ρ / 2 / 2 = ρ / 4 by ring, show ρ / 2 / 8 = ρ / 16 by ring] at ha hb
    refine ⟨finish ?_ (by linarith : ρ / 8 ≤ ρ / 4) ha, finish ?_ (by linarith : ρ / 8 ≤ ρ / 4) hb⟩
    · convert coef 4 (by norm_num) (ρ / 16) le_rfl using 1 <;> simp only [L] <;> ring
    · convert coef 5 (by norm_num) (ρ / 16) le_rfl using 1 <;> simp only [L] <;> ring

/-- The coefficient after the two within-block averaging maps. -/
noncomputable def projectionExteriorCoeff (T : SeqDom) (c bA bC bR ρ D : ℝ) : ℝ :=
  2 * (c ^ 2 * (T.L : ℝ) ^ 5 * ((bA * 2) * bC * (2 * bR)) * Real.exp (-(ρ / 16 * D)))

variable [NeZero N]
local notation:max "Op[" T "]" => Module.End ℂ (Form[T])

open scoped Classical in
-- The averaging maps are diagonal in the block estimates.
/-- Insert the actual averaging maps into the exterior projection chain. -/
theorem projection_exterior_with_averages (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T))
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (A C R V W : Op[T]) (χ : Site (SequenceAverages.N0 T) → ℝ)
    (hχ : ∀ z, |χ z| ≤ 1) (hχc : ∀ z, |1 - χ z| ≤ 1) (Yo Yi : Finset (Bp T))
    {bA bC bR ρ c D : ℝ} (hbA : 0 ≤ bA) (hbC : 0 ≤ bC) (hbR : 0 ≤ bR)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hε : 64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c)
    (hA : BB (aB T) (dB T) (V * A : Op[T]) (nrmB T) (nrmB T) Yo Finset.univ bA 1 ρ)
    (hC : BB (aB T) (dB T) C (nrmD T) (nrmD T) Finset.univ Finset.univ bC (-4) ρ)
    (hR : BB (aB T) (dB T) (R * W : Op[T]) (nrmB T) (nrmB T) Finset.univ Yi bR 1 ρ) :
    let O := Finset.univ.filter (fun y : Bp T => 1 - χ y.1 ≠ 0)
    let J : Op[T] := hmulL χ
    ((∀ z ∈ O, ∀ y ∈ Yi, D ≤ dB T z y) ∨ (∀ y ∈ Yo, ∀ z ∈ O, D ≤ dB T y z)) →
    BB (aB T) (dB T) (V * A * Qsd T U * ((1 - J) * C + J * C * (1 - J)) * Qd T U * R * W : Op[T])
      (nrmB T) (nrmB T) Yo Yi (projectionExteriorCoeff T c bA bC bR ρ D) (-2) (ρ / 8) := by
  dsimp only
  intro hfar
  have hL := BB_diag_right (T₁ := ⇑(V * A : Op[T])) (T₂ := ⇑(Qsd T U))
    (fun y => T.dF_self y.1) (nrmD_nonneg T) (fun f y => nrmB_nonneg f y)
    (by norm_num : (0 : ℝ) ≤ 2) hA (Qsd_le T U hW)
    (fun y _ => mul_nonneg hbA (zpow_pos (aB_pos T y) _).le)
  have hQ := BB_diag_left (T₁ := ⇑(Qd T U)) (T₂ := ⇑(R * W : Op[T]))
    (by norm_num : (0 : ℝ) ≤ 2) (Qd_le T U hW) hR (nrmD_nonneg T)
  have h := projection_exterior_chain_bound T _ C _ χ hχ hχc Yo Yi
    (by positivity : 0 ≤ bA * 2) hbC (by positivity : 0 ≤ 2 * bR) hρ hD
    hε hsum hL hC hQ hfar
  refine BB_congr (fun f => ?_) h
  simp only [Function.comp_apply, Module.End.mul_apply, LinearMap.add_apply, map_add, one_sub_hmulL] <;> rfl

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {G : GaugeGroup N} (hG : G.LieInput)

open scoped Classical in
-- The same separation inequality applies in the local distance, which dominates the given one.
/-- Terms four and five of the differentiated Dirichlet projection
comparison on the inner blocks, when one end meets the cutoff stencil. -/
theorem block_dirichlet_projection_exterior_terms_bound
    (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq (T.toDomSeq.sc y) y, ∀ Z : Mat,
        ‖Ad (Wf T U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf T U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (Yo Yi : Finset (Bp S)) (hYo : Yo ⊆ inF hM hR (q := q)) (hYi : Yi ⊆ inF hM hR (q := q))
    (hside : Yi ⊆ projectionNearF hM hR q ∨ Yo ⊆ projectionNearF hM hR q)
    (κ ν : Fin 4) {bA bC bR bAl bCl bRl ρ cS cT : ℝ}
    (hbA : 0 ≤ bA) (hbC : 0 ≤ bC) (hbR : 0 ≤ bR)
    (hbAl : 0 ≤ bAl) (hbCl : 0 ≤ bCl) (hbRl : 0 ≤ bRl) (hρ : 0 ≤ ρ)
    (hεS : 64 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      64 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 16 * dB S y z)) ≤ cS)
    (hsumT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ cT) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let F := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Fl : Op[T] := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let C := blockSiteInverse hG S D U
    let Cl : Op[T] := blockSiteInverse hG T Dl U
    let J : Op[S] := hmulL (inC hM hR (q := q))
    let Jl : Op[T] := hmulL (inC (S := S) hM hR (q := q))
    let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
    let A : Op[S] := DfwL S U κ * F
    let R : Op[S] := F * DbwL S U ν
    let Al : Op[T] := DfwL T U κ * Fl
    let Rl : Op[T] := Fl * DbwL T U ν
    let V₄ : Op[S] := A * Qsd S U * ((1 - J) * C + J * C * (1 - J)) * Qd S U * R
    let V₅ : Op[T] := Al * Qsd T U * ((1 - Jl) * Cl + Jl * Cl * (1 - Jl)) * Qd T U * Rl
    BB (aB S) (dB S) A (nrmB S) (nrmB S) Finset.univ Finset.univ bA 1 ρ →
    BB (aB S) (dB S) C (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) ρ →
    BB (aB S) (dB S) R (nrmB S) (nrmB S) Finset.univ Finset.univ bR 1 ρ →
    BB (aB T) (dB T) Al (nrmB T) (nrmB T) Finset.univ Finset.univ bAl 1 ρ →
    BB (aB T) (dB T) Cl (nrmD T) (nrmD T) Finset.univ Finset.univ bCl (-4) ρ →
    BB (aB T) (dB T) Rl (nrmB T) (nrmB T) Finset.univ Finset.univ bRl 1 ρ →
    BB (aB S) (dB S) (fun f => hmul (blkI S Yo) (V₄ (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) Yo Yi (projectionExteriorCoeff S cS bA bC bR ρ gap) (-2) (ρ / 8) ∧
    BB (aB S) (dB S) (fun f => hmul (blkI S Yo) (V₅ (hmul (blkI S Yi) f)))
      (nrmB S) (nrmB S) Yo Yi (projectionExteriorCoeff T cT bAl bCl bRl ρ gap) (-2) (ρ / 8) := by
  dsimp only
  intro hA hC hR₀ hAl hCl hRl
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let χ := inC hM hR (q := q)
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let F : Op[S] := Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Fl : Op[T] := Gp T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let A : Op[S] := DfwL S U κ * F
  let R : Op[S] := F * DbwL S U ν
  let Al : Op[T] := DfwL T U κ * Fl
  let Rl : Op[T] := Fl * DbwL T U ν
  let C := blockSiteInverse hG S D U
  let Cl := blockSiteInverse hG T Dl U
  let J : Op[S] := hmulL χ
  let Jl : Op[T] := hmulL χ
  let V : Op[S] := hmulL (blkI S Yo)
  let W : Op[S] := hmulL (blkI S Yi)
  let Vl : Op[T] := hmulL (blkI S Yo)
  let Wl : Op[T] := hmulL (blkI S Yi)
  let YTl (Y : Finset (Bp S)) := Finset.univ.filter (fun y : Bp T => blkI S Y y.1 ≠ 0)
  let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
  have hgap : 0 ≤ gap := by dsimp only [gap]; positivity
  have hO : NearPts hM hR (q := q) Yo := fun y hy => inF_near hM hR hqt y (hYo hy)
  have hI : NearPts hM hR (q := q) Yi := fun y hy => inF_near hM hR hqt y (hYi hy)
  have hdist {Y : Finset (Bp S)} (hY : Y ⊆ projectionNearF hM hR q)
      (y : Bp S) (hy : y ∈ Y) (z : Site (SequenceAverages.N0 S)) (hz : χ z = 0) :
      gap ≤ S.dF y.1 z := (projectionNearF_distance hM hR hqt hML y (hY hy)).2 z hz
  have hSsep :
      (∀ z ∈ Finset.univ.filter (fun z : Bp S => 1 - χ z.1 ≠ 0), ∀ y ∈ Yi, gap ≤ dB S z y) ∨
      (∀ y ∈ Yo, ∀ z ∈ Finset.univ.filter (fun z : Bp S => 1 - χ z.1 ≠ 0), gap ≤ dB S y z) := by
    rcases hside with hYi' | hYo'
    · left
      intro z hz y hy
      exact (hdist hYi' y hy z.1 (one_sub_inC_ne hM hR (Finset.mem_filter.mp hz).2)).trans_eq
        (S.dF_comm _ _)
    · right
      intro y hy z hz
      exact hdist hYo' y hy z.1 (one_sub_inC_ne hM hR (Finset.mem_filter.mp hz).2)
  have hTsep :
      (∀ z ∈ Finset.univ.filter (fun z : Bp T => 1 - χ z.1 ≠ 0), ∀ y ∈ YTl Yi, gap ≤ dB T z y) ∨
      (∀ y ∈ YTl Yo, ∀ z ∈ Finset.univ.filter (fun z : Bp T => 1 - χ z.1 ≠ 0), gap ≤ dB T y z) := by
    rcases hside with hYi' | hYo'
    · exact Or.inl (hfar_local hM hR hqt hme heM hI
        (fun y hy z hz => (hdist hYi' y hy z hz).trans_eq (S.dF_comm _ _)))
    · exact Or.inr (hfar_local_out hM hR hqt hme heM hO (hdist hYo'))
  have hAg : BB (aB S) (dB S) (V * A : Op[S]) (nrmB S) (nrmB S) Yo Finset.univ bA 1 ρ :=
    BB_congr (T := fun f => hmul (blkI S Yo) (A f)) (fun _ => rfl) (BB_blk_out hA)
  have hRg : BB (aB S) (dB S) (R * W : Op[S]) (nrmB S) (nrmB S) Finset.univ Yi bR 1 ρ :=
    BB_congr (T := fun f => R (hmul (blkI S Yi) f)) (fun _ => rfl) (BB_blk_in hbR hR₀)
  have hg := projection_exterior_with_averages S U hWS A C R V W χ
    (inC_abs hM hR) (one_sub_inC_abs hM hR) Yo Yi hbA hbC hbR hρ hgap hεS hsumS hAg hC hRg hSsep
  refine ⟨?_, ?_⟩
  · exact BB_congr (fun f => by simp only [Module.End.mul_apply]; rfl) hg
  · have hAt : BB (aB T) (dB T) (Vl * Al : Op[T]) (nrmB T) (nrmB T) (YTl Yo) Finset.univ bAl 1 ρ :=
      BB_congr (T := fun f => hmul (blkI S Yo) (Al f)) (fun _ => rfl) (BB_blk_out_local hM hR hqt hme heM hO hAl)
    have hRt : BB (aB T) (dB T) (Rl * Wl : Op[T]) (nrmB T) (nrmB T) Finset.univ (YTl Yi) bRl 1 ρ :=
      BB_congr (T := fun f => Rl (hmul (blkI S Yi) f)) (fun _ => rfl) (BB_blk_in_local hM hR hqt hme heM hI hbRl hRl)
    have hl := projection_exterior_with_averages T U hWT Al Cl Rl Vl Wl χ
      (inC_abs hM hR) (one_sub_inC_abs hM hR) (YTl Yo) (YTl Yi)
      hbAl hbCl hbRl hρ hgap hεT hsumT hAt hCl hRt hTsep
    let b := projectionExteriorCoeff T cT bAl bCl bRl ρ gap
    have hcT : 0 ≤ cT := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
      (hsumT ⟨bc T.toDomSeq 0, bc_mem_detB T 0⟩)
    have hb : 0 ≤ b := by dsimp only [b, projectionExteriorCoeff]; positivity
    have hlu := BB_out_univ (fun f y => nrmB_nonneg f y)
      (fun y => mul_nonneg hb (zpow_pos (aB_pos T y) (-2 : ℤ)).le) hl
    let Z : Op[T] := Al * Qsd T U * ((1 - Jl) * Cl + Jl * Cl * (1 - Jl)) * Qd T U * Rl
    have hlu' : BB (aB T) (dB T) (fun f => hmul (blkI S Yo) (Z (hmul (blkI S Yi) f))) (nrmB T) (nrmB T)
        Finset.univ (YTl Yi) b (-2) (ρ / 8) :=
      BB_congr (fun f => by simp only [Module.End.mul_apply]; rfl) hlu
    have hout := BB_given_of_local_B hM hR hqt hme heM (Top := fun f => hmul (blkI S Yo) (Z f))
      hO hI hb (by positivity : 0 ≤ ρ / 8) hlu'
    exact BB_congr (fun f => blkI_idem S Yo (Z (W f))) hout

end WalkLocal
end CoreLean
