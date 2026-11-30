/-
`lem:walk-units`(iv) of BALABAN_CORE.tex on the fine model, in the frame of `ScalarHyp`: the `L²` norms of `gFλ` and of
`gD_{𝐔,ρ}Fλ`, `F = hG'h`, for `g` supported in `Δ(y)` and `λ` supported in `Δ(y')`, from the bounds (vi) of
`prop:sf-bounds` (`SFBHyp.l2_bounds`); the weighted norms are written as the norms of `gv` (`hs2_rsmul`).

* `hs2_rsmul`, `l2_hmul_le`: `|cZ|² = c²|Z|²`; `‖hv‖₂ ≤ ‖v‖₂` for `|h| ≤ 1`;
* `L2_F`: `‖gFλ‖₂ ≤ a_je^{2δ}e^{-δd(y, y')}‖g‖_∞ C_*e^{2δ}a_{j'}‖λ‖₂`;
* `L2_DF_fw`: `‖gD_{𝐔,ρ}Fλ‖₂ ≤ (3L + m₁a_j)e^{2δ}e^{-δd(y, y')}‖g‖_∞ C_*e^{2δ}a_{j'}‖λ‖₂`.
-/
import CoreLean.WalkUnitsW

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma hs2_rsmul (c : ℝ) (X : Matrix (Fin N) (Fin N) ℂ) : hs2 (((c : ℝ) : ℂ) • X) = c ^ 2 * hs2 X := by
  rw [← hs_sq, RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hs_sq]

lemma l2_hmul_le {n : ℕ} [NeZero n] (h : Site n → ℝ) (hh1 : ∀ z, |h z| ≤ 1) (v : Site n → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (∑ x, hs2 (hmul h v x)) ≤ Real.sqrt (∑ x, hs2 (v x)) := by
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
  simp only [hmul]
  rw [hs2_rsmul]
  have h1 : h x ^ 2 ≤ 1 := by
    have := hh1 x; rw [← sq_abs]; nlinarith [abs_nonneg (h x)]
  have h0 := hs2_nonneg (v x)
  nlinarith

variable [NeZero N]

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- The data of `prop:sf-bounds` for the source `hλ`, `λ` supported in `Δ(y')`. -/
lemma sfb_of {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y' : Site (SequenceAverages.N0 T)} (hy' : y' ∈ detB T.toDomSeq)
    {f : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x' = 0) :
    SFBHyp T X α₁ ΩD δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)
      (fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) 0)) (fun (_ : Fin 1) => f)
      (fun (_ : Fin 1) => 0) 0
      (fun (_ : Fin 1) x => -Ncon T.toDomSeq W (Gp' T.toDomSeq (cfgX X) W ΩD (f + Ds1L a1 (cfgX X) 0)) x) 0 0
      y' (∑ x, hs (f x)) 0 :=
  H.sfbHyp hy' (Finset.sum_nonneg fun x _ => hs_nonneg _) le_rfl
    (fun x' hx' => hsupp x' fun hm => absurd (SFBounds.dinf_lt_of_blk T hm) (not_lt.2 hx'))
    (fun μ x' _ => rfl)
    (fun x => Finset.single_le_sum (f := fun x => hs (f x)) (fun x _ => hs_nonneg _) (Finset.mem_univ x))
    (fun μ x => by simp [hs, hs2, ntr])

lemma nsq_one (v : Matrix (Fin N) (Fin N) ℂ) : nsq (fun (_ : Fin 1) => v) = hs2 v := by
  simp [nsq]

lemma hs2_zero0 : hs2 (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp [hs2, ntr]

lemma nsq_zero4 : (∑ μ : Fin 4, nsq (fun (_ : Fin 1) => (0 : Matrix (Fin N) (Fin N) ℂ))) = 0 := by
  simp [nsq, hs2, ntr]

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(iv), `‖gFλ‖₂`**, in the frame. -/
theorem L2_F {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (FL T (cfgX X) W ΩD h lam) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  have Hb := sfb_of H hy' hs'
  have hw : ∀ x, |g x * h x| ≤ Gg := fun x => by
    rw [abs_mul]; nlinarith [hgb x, hh1 x, abs_nonneg (g x), abs_nonneg (h x)]
  have hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x * h x = 0 := fun x hx => by
    rw [hgs x hx, zero_mul]
  have hb := (Hb.l2_bounds hy (fun k x hx => hs' x hx) (fun k μ x hx => rfl) hGg hws hw).1
  simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb
  have e : ∀ x, hs2 (hmul g (FL T (cfgX X) W ΩD h lam) x) =
      (g x * h x) ^ 2 * hs2 (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam) x) := fun x => by
    rw [FL_apply]; simp only [hmul]; rw [hs2_rsmul, hs2_rsmul]; ring
  simp only [e]
  refine hb.trans ?_
  have hsrc := l2_hmul_le h hh1 lam
  have hCs := Hb.hCs
  have hL : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  gcongr

set_option maxHeartbeats 3200000 in
/-- **`lem:walk-units`(iv), `‖gD_{𝐔,ρ}Fλ‖₂`**, in the frame, with `|∂_ρh| ≤ m₁` everywhere. -/
theorem L2_DF_fw {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 : ℝ}
    (ρ : Fin 4) (hm1 : ∀ z, |h (z + unit _ ρ) - h z| ≤ m1)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dfw 1 (cfgX X) ρ (FL T (cfgX X) W ΩD h lam)) x)) ≤
      (3 * T.L + m1 * (T.L : ℝ) ^ (T.toDomSeq).sc y) *
        (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg) *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  have Hb := sfb_of H hy' hs'
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 y)
  set u := Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam)
  -- `g D(hu) = (g h^D) Du + (g ∂h) u`
  have hsplit : hmul g (Dfw 1 (cfgX X) ρ (FL T (cfgX X) W ΩD h lam)) =
      hmul (fun x => g x * h (x + unit _ ρ)) (Dfw 1 (cfgX X) ρ u) +
        hmul (fun x => g x * (h (x + unit _ ρ) - h x)) u := by
    funext x
    simp only [Pi.add_apply]
    rw [FL_apply]
    show ((g x : ℝ) : ℂ) • Dfw 1 (cfgX X) ρ (hmul h u) x = _
    rw [Dfw_hmul]
    simp only [hmul]
    push_cast
    simp only [smul_add, smul_smul]
  rw [hsplit]
  refine (SFBounds.l2_tri T _ _).trans ?_
  -- the gradient term
  have hw1 : ∀ x, |g x * h (x + unit _ ρ)| ≤ Gg := fun x => by
    rw [abs_mul]; nlinarith [hgb x, hh1 (x + unit _ ρ), abs_nonneg (g x), abs_nonneg (h (x + unit _ ρ))]
  have hws1 : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x * h (x + unit _ ρ) = 0 := fun x hx => by
    rw [hgs x hx, zero_mul]
  have hb1 := (Hb.l2_bounds hy (fun k x hx => hs' x hx) (fun k μ x hx => rfl) hGg hws1 hw1).2
  simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb1
  have e1 : ∑ x, hs2 (hmul (fun x => g x * h (x + unit _ ρ)) (Dfw 1 (cfgX X) ρ u) x) ≤
      ∑ x, (g x * h (x + unit _ ρ)) ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 (cfgX X) ν u x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [hmul]; rw [hs2_rsmul]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    exact Finset.single_le_sum (f := fun ν => hs2 (Dfw 1 (cfgX X) ν u x)) (fun ν _ => hs2_nonneg _)
      (Finset.mem_univ ρ)
  -- the value term
  have hw2 : ∀ x, |g x * (h (x + unit _ ρ) - h x)| ≤ Gg * m1 := fun x => by
    rw [abs_mul]; exact mul_le_mul (hgb x) (hm1 x) (abs_nonneg _) hGg
  have hws2 : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x * (h (x + unit _ ρ) - h x) = 0 :=
    fun x hx => by rw [hgs x hx, zero_mul]
  have hb2 := (Hb.l2_bounds hy (fun k x hx => hs' x hx) (fun k μ x hx => rfl) (mul_nonneg hGg hm10) hws2 hw2).1
  simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb2
  have e2 : ∑ x, hs2 (hmul (fun x => g x * (h (x + unit _ ρ) - h x)) u x) =
      ∑ x, (g x * (h (x + unit _ ρ) - h x)) ^ 2 * hs2 (u x) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hmul]; rw [hs2_rsmul]
  have hsrc := l2_hmul_le h hh1 lam
  have hCs := Hb.hCs
  set A := Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (hmul h lam x)))
  set A' := Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))
  have hAA : A ≤ A' := by
    have : (0 : ℝ) ≤ Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y' := by
      have : (0 : ℝ) ≤ Csc T N := by linarith
      positivity
    simp only [A, A']
    nlinarith [mul_le_mul_of_nonneg_left hsrc this]
  have hA : 0 ≤ A := by
    have : (0 : ℝ) ≤ Csc T N := by linarith
    positivity
  have t1 := (Real.sqrt_le_sqrt e1).trans hb1
  have t2 := (le_of_eq (congrArg Real.sqrt e2)).trans hb2
  have hE : 0 ≤ Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg := by positivity
  have hL : (0 : ℝ) ≤ T.L := by positivity
  calc _ ≤ 3 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg) * A +
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1) * A :=
        add_le_add t1 t2
    _ ≤ 3 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Gg) * A' +
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1) * A' := by
        gcongr
    _ = _ := by ring

end Frame

section Tools

variable {n : ℕ} [NeZero n]

/-- **Minkowski's inequality for finite sums** of forms. -/
lemma l2_sum_le {ι : Type*} (s : Finset ι) (f : ι → Site n → Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (∑ x, hs2 ((∑ i ∈ s, f i) x)) ≤ ∑ i ∈ s, Real.sqrt (∑ x, hs2 (f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hs2, ntr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 : ∀ (f g : Site n → Matrix (Fin N) (Fin N) ℂ),
        Real.sqrt (∑ x, hs2 ((f + g) x)) ≤ Real.sqrt (∑ x, hs2 (f x)) + Real.sqrt (∑ x, hs2 (g x)) := by
      intro f g
      set u : EuclideanSpace ℝ (Site n) := WithLp.toLp 2 (fun x => hs (f x))
      set v : EuclideanSpace ℝ (Site n) := WithLp.toLp 2 (fun x => hs (g x))
      have hu : ‖u‖ = Real.sqrt (∑ x, hs2 (f x)) := by
        rw [EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [u, Real.norm_eq_abs, sq_abs, hs_sq]
      have hv : ‖v‖ = Real.sqrt (∑ x, hs2 (g x)) := by
        rw [EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [v, Real.norm_eq_abs, sq_abs, hs_sq]
      have huv : ‖u + v‖ = Real.sqrt (∑ x, (hs (f x) + hs (g x)) ^ 2) := by
        rw [EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [u, v, Real.norm_eq_abs, sq_abs]; rfl
      rw [← hu, ← hv]
      refine le_trans ?_ (norm_add_le u v)
      rw [huv]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
      rw [← hs_sq]
      have := hs_add_le (f x) (g x)
      have h0 := hs_nonneg ((f + g) x)
      exact pow_le_pow_left₀ h0 (by simpa using this) 2
    exact (h2 _ _).trans (add_le_add le_rfl ih)

lemma avgW_sub (S : Blocks.DomSeq n) (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y : Site n)
    (f g : Site n → Matrix (Fin N) (Fin N) ℂ) : avgW S W y (f - g) = avgW S W y f - avgW S W y g := by
  simp only [avgW, Pi.sub_apply, Ad_sub, Finset.sum_sub_distrib, smul_sub]

lemma avgW_smul (S : Blocks.DomSeq n) (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y : Site n) (c : ℂ)
    (f : Site n → Matrix (Fin N) (Fin N) ℂ) : avgW S W y (c • f) = c • avgW S W y f := by
  simp only [avgW, Pi.smul_apply, Ad_smul, Finset.smul_sum, smul_comm c]

/-- **The commutator with `𝒩`** is `𝒩` of the argument multiplied by `h(x) - h(·)`. -/
lemma Ncon_comm_eq (S : Blocks.DomSeq n) (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h : Site n → ℝ)
    (u : Site n → Matrix (Fin N) (Fin N) ℂ) (x : Site n) :
    ((h x : ℝ) : ℂ) • Ncon S W u x - Ncon S W (hmul h u) x =
      Ncon S W (fun x' => (((h x - h x' : ℝ)) : ℂ) • u x') x := by
  have e : (fun x' => (((h x - h x' : ℝ)) : ℂ) • u x') = ((h x : ℝ) : ℂ) • u - hmul h u := by
    funext x'; simp only [Pi.sub_apply, Pi.smul_apply, hmul]; push_cast; rw [sub_smul]
  rw [e]
  simp only [Ncon, avgW_sub, avgW_smul, Ad_sub, Ad_smul, smul_sub, smul_comm ((h x : ℝ) : ℂ)]

end Tools

section FrameE

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **The commutator with `𝒩` in `L²`**: for `g` supported in `Δ(y)`, `|g| ≤ G_g`, and `|h(x) - h(x')| ≤ m₃` on
`Δ(y)`, `‖g(h𝒩u - 𝒩(hu))‖₂ ≤ G_g·4Na_j^{-2}m₃‖u‖_{2,Δ(y)}`. -/
theorem L2_Ncomm {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : WBound T W) (h : Site (SequenceAverages.N0 T) → ℝ) (u : Site (SequenceAverages.N0 T) → Mat)
    {y : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg m3 : ℝ} (hGg : 0 ≤ Gg) (hm3 : 0 ≤ m3)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    (hh : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W u x -
        Ncon T.toDomSeq W (hmul h u) x) x)) ≤
      Gg * (4 * N * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc y))⁻¹ * m3) *
        Real.sqrt (∑ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, hs2 (u x)) := by
  classical
  set j := (T.toDomSeq).sc y
  set Bk := Blk T.toDomSeq j y
  set B := Real.sqrt (∑ x ∈ Bk, hs2 (u x))
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set K := 4 * N * ((T.L : ℝ) ^ (4 * j))⁻¹ * m3 * B
  have hK : 0 ≤ K := by positivity
  -- the value at a site of the block
  have hval : ∀ x ∈ Bk, hs (((h x : ℝ) : ℂ) • Ncon T.toDomSeq W u x - Ncon T.toDomSeq W (hmul h u) x) ≤ K := by
    intro x hx
    rw [Ncon_comm_eq]
    have hbx : bc T.toDomSeq x = y := bc_of_mem_blk T.toDomSeq hy hx
    have hsx : (T.toDomSeq).sc x = j := by show (T.toDomSeq).sc x = (T.toDomSeq).sc y; rw [← hbx, sc_bc]
    refine (Ncon_bound T hW _ x).trans ?_
    rw [hbx, hsx]
    refine le_trans (mul_le_mul_of_nonneg_left (?_ : _ ≤ m3 * B) (by positivity)) (le_of_eq (by simp only [K]; ring))
    have : ∑ x' ∈ Bk, hs2 ((((h x - h x' : ℝ)) : ℂ) • u x') ≤ m3 ^ 2 * ∑ x' ∈ Bk, hs2 (u x') := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x' hx' => ?_
      rw [hs2_rsmul]
      have h1 : (h x - h x') ^ 2 ≤ m3 ^ 2 := by
        have := hh x hx x' hx'
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      exact mul_le_mul_of_nonneg_right h1 (hs2_nonneg _)
    calc Real.sqrt (∑ x' ∈ Bk, hs2 ((((h x - h x' : ℝ)) : ℂ) • u x')) ≤ Real.sqrt (m3 ^ 2 * ∑ x' ∈ Bk, hs2 (u x')) :=
          Real.sqrt_le_sqrt this
      _ = m3 * B := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm3]
  -- the sum over the block
  have hsum : ∑ x, hs2 (hmul g (fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W u x -
      Ncon T.toDomSeq W (hmul h u) x) x) ≤ (Bk.card : ℝ) * (Gg * K) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ Bk) (fun x _ hx => by
      simp only [hmul, hgs x hx, Complex.ofReal_zero, zero_smul, hs2_zero0])]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    simp only [hmul]
    rw [hs2_rsmul, ← hs_sq, mul_pow]
    have h1 : g x ^ 2 ≤ Gg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hgb x) 2
    have h2 : hs (((h x : ℝ) : ℂ) • Ncon T.toDomSeq W u x - Ncon T.toDomSeq W (hmul h u) x) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (hs_nonneg _) (hval x hx) 2
    exact mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
  have hcard : (Bk.card : ℝ) = (T.L : ℝ) ^ (4 * j) := card_Blk T hy
  rw [hcard] at hsum
  refine (Real.sqrt_le_sqrt hsum).trans (le_of_eq ?_)
  have hp : (T.L : ℝ) ^ (4 * j) = ((T.L : ℝ) ^ (2 * j)) ^ 2 := by rw [← pow_mul]; ring_nf
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hp, Real.sqrt_sq (by positivity)]
  simp only [K]
  field_simp
  ring

end FrameE

section FrameE2

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

/-- The commutator expression as the sum of the twelve terms of `Lap_comm` and the commutator with `𝒩`, multiplied by
`g`. -/
lemma hmul_commE_eq {n : ℕ} [NeZero n] (S : Blocks.DomSeq n) (U : Config N n)
    (W : Site n → Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (h g : Site n → ℝ) (v : Site n → Matrix (Fin N) (Fin N) ℂ) :
    hmul g (fun x => commE S U W h x v) =
      (∑ μ : Fin 4, (hmul (fun x => g x * (h (x + unit n μ) - h x)) (Dfw 1 U μ v) +
        hmul (fun x => g x * (h (x - unit n μ) - h x)) (Dbw 1 U μ v) +
        hmul (fun x => g x * (h (x + unit n μ) + h (x - unit n μ) - 2 * h x)) v)) +
      hmul g (fun x => ((h x : ℝ) : ℂ) • Ncon S W v x - Ncon S W (hmul h v) x) := by
  funext x
  simp only [Pi.add_apply, Finset.sum_apply, hmul, commE]
  rw [DeltaS_comm, Lap_comm, smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun μ _ => ?_
  push_cast
  simp only [smul_add, smul_smul]

set_option maxHeartbeats 6400000 in
/-- **`lem:walk-units`(iv), `‖gEλ‖₂`**, `E = K'(h)G'h`, in the frame: with `|∂^{±}_μh| ≤ m₁`, `|∂_μ∂^*_μh| ≤ m₂`
everywhere and `|h(x) - h(x')| ≤ m₃` on `Δ(y)`,
`‖gEλ‖₂ ≤ (4(15Lm₁ + m₂a_j) + 4Nm₃a_j^{-1})G_ge^{2δ}e^{-δd(y, y')}C_*e^{2δ}a_{j'}‖λ‖₂`. -/
theorem L2_E {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 m3 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (hm2 : ∀ μ z, |h (z + unit _ μ) + h (z - unit _ μ) - 2 * h z| ≤ m2) (hm3 : 0 ≤ m3)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (hh3 : ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y,
      |h x - h x'| ≤ m3)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (fun x => commE T.toDomSeq (cfgX X) W h x
        (Gp' T.toDomSeq (cfgX X) W ΩD (hmul h lam))) x)) ≤
      (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) +
          4 * N * ((T.L : ℝ) ^ (T.toDomSeq).sc y)⁻¹ * m3) *
        (Gg * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))) *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))) := by
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  have Hb := sfb_of H hy' hs'
  have hδ := H.hδ0
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0 y)
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  set j := (T.toDomSeq).sc y
  set V := cfgX X
  set v := Gp' T.toDomSeq V W ΩD (hmul h lam)
  set e := Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y'))
  have he : 0 ≤ e := by positivity
  set M := Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (hmul h lam x)))
  set M' := Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (lam x)))
  have hCs := Hb.hCs
  have hM0 : 0 ≤ M := by have : (0 : ℝ) ≤ Csc T N := by linarith
                         positivity
  have hMM : M ≤ M' := by
    have hsrc := l2_hmul_le h hh1 lam
    have : (0 : ℝ) ≤ Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y' := by
      have : (0 : ℝ) ≤ Csc T N := by linarith
      positivity
    simp only [M, M']
    nlinarith [mul_le_mul_of_nonneg_left hsrc this]
  -- the weighted `L²` bounds of `v`, `∇v`, `∇^*v`
  have hvals : ∀ w : Site (SequenceAverages.N0 T) → ℝ, ∀ Hw : ℝ, 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq j y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w v x)) ≤ (T.L : ℝ) ^ j * (Hw * e) * M := fun w Hw hHw hws hwb => by
    have hb := (Hb.l2_bounds hy (fun k x hx => hs' x hx) (fun k μ x hx => rfl) hHw hws hwb).1
    simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb
    have e1 : ∑ x, hs2 (hmul w v x) = ∑ x, w x ^ 2 * hs2 (v x) :=
      Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
    rw [e1]; refine hb.trans (le_of_eq ?_); simp only [e, M]; ring
  have hgrad : ∀ μ, ∀ w : Site (SequenceAverages.N0 T) → ℝ, ∀ Hw : ℝ, 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq j y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w (Dfw 1 V μ v) x)) ≤ 3 * T.L * (Hw * e) * M := fun μ w Hw hHw hws hwb => by
    have hb := (Hb.l2_bounds hy (fun k x hx => hs' x hx) (fun k μ x hx => rfl) hHw hws hwb).2
    simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb
    have e1 : ∑ x, hs2 (hmul w (Dfw 1 V μ v) x) ≤ ∑ x, w x ^ 2 * ∑ ν : Fin 4, hs2 (Dfw 1 V ν v x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [hmul]; rw [hs2_rsmul]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun ν => hs2 (Dfw 1 V ν v x))
        (fun ν _ => hs2_nonneg _) (Finset.mem_univ μ)) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt e1).trans (hb.trans (le_of_eq ?_)); simp only [e, M]; ring
  have hM2 : Real.sqrt (wN T (eF T (phiY T δ y') (fun (_ : Fin 1) => v))) +
      Real.sqrt (dN T (eF T (phiY T δ y') (fun (_ : Fin 1) => v))) ≤ M := by
    have h1 := Hb.H1 _ Hb.phi_lip'
    have hf := fN_le_l2 T hδ.le hy' (f := fun (_ : Fin 1) => hmul h lam) (fun k x hx => hs' x hx)
    have hg := gN_le_l2 T hδ.le hy' (g := fun (_ : Fin 1) => (0 : Fin 4 → Site (SequenceAverages.N0 T) → Mat)) (fun k μ x hx => rfl)
    simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, mul_zero] at hf hg
    simp only [map_zero, add_zero] at h1
    have hgN0 : Real.sqrt (gN T (phiY T δ y') (fun (_ : Fin 1) => (0 : Fin 4 → Site (SequenceAverages.N0 T) → Mat))) = 0 :=
      le_antisymm hg (Real.sqrt_nonneg _)
    rw [hgN0, add_zero] at h1
    refine h1.trans ?_
    simp only [M]
    have := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ Csc T N)
    linarith
  have hgradbw : ∀ μ, ∀ w : Site (SequenceAverages.N0 T) → ℝ, ∀ Hw : ℝ, 0 ≤ Hw →
      (∀ x, x ∉ Blk T.toDomSeq j y → w x = 0) → (∀ x, |w x| ≤ Hw) →
      Real.sqrt (∑ x, hs2 (hmul w (Dbw 1 V μ v) x)) ≤ 12 * T.L * (Hw * e) * M := fun μ w Hw hHw hws hwb => by
    have hb := Hb.l2_grad_bw hy hHw hws hwb
    simp only [nsq_one, map_zero, add_zero] at hb
    have e1 : ∑ x, hs2 (hmul w (Dbw 1 V μ v) x) ≤ ∑ x, w x ^ 2 * ∑ ν : Fin 4, hs2 (Dbw 1 V ν v x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      simp only [hmul]; rw [hs2_rsmul]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun ν => hs2 (Dbw 1 V ν v x))
        (fun ν _ => hs2_nonneg _) (Finset.mem_univ μ)) (sq_nonneg _)
    refine (Real.sqrt_le_sqrt e1).trans (hb.trans ?_)
    have hk : 0 ≤ 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw) := by positivity
    calc 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw) *
          (Real.sqrt (dN T (eF T (phiY T δ y') (fun (_ : Fin 1) => v))) +
            Real.sqrt (wN T (eF T (phiY T δ y') (fun (_ : Fin 1) => v))))
        ≤ 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw) * M :=
          mul_le_mul_of_nonneg_left (by linarith) hk
      _ = _ := by simp only [e]; ring
  -- the decomposition and the triangle inequality
  rw [hmul_commE_eq]
  refine (SFBounds.l2_tri T _ _).trans ?_
  have hsupp_w : ∀ (c : Site (SequenceAverages.N0 T) → ℝ), ∀ x, x ∉ Blk T.toDomSeq j y → g x * c x = 0 :=
    fun c x hx => by rw [hgs x hx, zero_mul]
  have hLap : Real.sqrt (∑ x, hs2 ((∑ μ : Fin 4, (hmul (fun x => g x * (h (x + unit _ μ) - h x)) (Dfw 1 V μ v) +
        hmul (fun x => g x * (h (x - unit _ μ) - h x)) (Dbw 1 V μ v) +
        hmul (fun x => g x * (h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x)) v)) x)) ≤
      4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * (Gg * e) * M := by
    refine (l2_sum_le _ _).trans ?_
    rw [show (4 : ℝ) * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * (Gg * e) * M =
      ∑ _μ : Fin 4, (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * (Gg * e) * M by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp; ring]
    refine Finset.sum_le_sum fun μ _ => ?_
    refine (SFBounds.l2_tri T _ _).trans ?_
    refine (add_le_add (SFBounds.l2_tri T _ _) le_rfl).trans ?_
    have b1 := hgrad μ (fun x => g x * (h (x + unit _ μ) - h x)) (Gg * m1) (mul_nonneg hGg hm10) (hsupp_w _)
      (fun x => by rw [abs_mul]; exact mul_le_mul (hgb x) (hm1 μ x).1 (abs_nonneg _) hGg)
    have b2 := hgradbw μ (fun x => g x * (h (x - unit _ μ) - h x)) (Gg * m1) (mul_nonneg hGg hm10) (hsupp_w _)
      (fun x => by rw [abs_mul]; exact mul_le_mul (hgb x) (hm1 μ x).2 (abs_nonneg _) hGg)
    have b3 := hvals (fun x => g x * (h (x + unit _ μ) + h (x - unit _ μ) - 2 * h x)) (Gg * m2)
      (mul_nonneg hGg hm20) (hsupp_w _)
      (fun x => by rw [abs_mul]; exact mul_le_mul (hgb x) (hm2 μ x) (abs_nonneg _) hGg)
    have : 3 * T.L * (Gg * m1 * e) * M + 12 * T.L * (Gg * m1 * e) * M + (T.L : ℝ) ^ j * (Gg * m2 * e) * M =
        (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * (Gg * e) * M := by ring
    linarith
  have hN : Real.sqrt (∑ x, hs2 (hmul g (fun x => ((h x : ℝ) : ℂ) • Ncon T.toDomSeq W v x -
        Ncon T.toDomSeq W (hmul h v) x) x)) ≤ 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3 * (Gg * e) * M := by
    refine (L2_Ncomm H.hW h v hy g hGg hm3 hgs hgb hh3).trans ?_
    -- the norm of `v` on the block
    have hind := hvals (fun x => if x ∈ Blk T.toDomSeq j y then 1 else 0) 1 zero_le_one
      (fun x hx => by simp [hx]) (fun x => by split_ifs <;> simp)
    have e1 : ∑ x, hs2 (hmul (fun x => if x ∈ Blk T.toDomSeq j y then (1 : ℝ) else 0) v x) =
        ∑ x ∈ Blk T.toDomSeq j y, hs2 (v x) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Blk T.toDomSeq j y)) (fun x _ hx => by
        simp only [hmul, if_neg hx, Complex.ofReal_zero, zero_smul, hs2_zero0])]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hmul, if_pos hx, Complex.ofReal_one, one_smul]
    rw [e1] at hind
    have hp : (0 : ℝ) ≤ Gg * (4 * N * ((T.L : ℝ) ^ (2 * j))⁻¹ * m3) := by positivity
    refine (mul_le_mul_of_nonneg_left hind hp).trans (le_of_eq ?_)
    have hLj : (T.L : ℝ) ^ (2 * j) = (T.L : ℝ) ^ j * (T.L : ℝ) ^ j := by rw [two_mul, pow_add]
    rw [hLj]
    have : (T.L : ℝ) ^ j ≠ 0 := by positivity
    field_simp
  have hfin : (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) + 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3) * (Gg * e) * M ≤
      (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) + 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3) * (Gg * e) * M' := by
    have : (0 : ℝ) ≤ (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) + 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3) * (Gg * e) := by
      positivity
    exact mul_le_mul_of_nonneg_left hMM this
  calc _ ≤ 4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) * (Gg * e) * M +
        4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3 * (Gg * e) * M := add_le_add hLap hN
    _ = (4 * (15 * T.L * m1 + m2 * (T.L : ℝ) ^ j) + 4 * N * ((T.L : ℝ) ^ j)⁻¹ * m3) * (Gg * e) * M := by ring
    _ ≤ _ := hfin.trans (le_of_eq (by simp only [e]; ring))

end FrameE2

end WalkLocal
end CoreLean

end
