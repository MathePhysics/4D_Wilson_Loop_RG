/-
`lem:walk-units`(iv), the second order, in the frame of `ScalarHyp` (BALABAN_CORE.tex): the bound of
`‖g𝒟𝒟'Fλ‖₂` for differences `𝒟`, `𝒟'` of either kind, by the identity of the proof (the first identity
`eq:unit-leibniz` twice)
`𝒟𝒟'(hv) = (h^{𝒟'})^𝒟𝒟𝒟'v + (∂_𝒟h^{𝒟'})𝒟'v + (∂_{𝒟'}h)^𝒟𝒟v + (∂_𝒟∂_{𝒟'}h)v`, `v = G'(hλ)`,
and the frame bounds of `v`, `∇v`, `∇^*v` (`l2_bounds`, `l2_grad_bw`) and of the second differences of `v`
(`l2_second_f`, `l2_second_bw_f`).

* `Dd b U κ`: `D_{𝐔,κ}` for `b = true`, `D^*_{𝐔,κ}` for `b = false`; `sh b κ = ±e_κ`; `Dd_hmul`, `Dd_add`;
* `SFBounds.SFBHyp.wnorm_M`: the weighted norms of the solution by the `L²`-norms of sources supported in `Δ(y')`;
* `fr_vals`, `fr_grad`, `fr_second`: the frame bounds of `G'f`, `𝒟G'f`, `𝒟𝒟'G'f` for `f` supported in `Δ(y')`;
* `L2_DDF`: `‖g𝒟𝒟'Fλ‖₂ ≤ G_ge^{-(7/8)δd(y, y')}(K₂ + (24Lm₁ + m₂a_j)e^{2δ}C_*e^{2δ}a_{j'})‖λ‖₂`.
-/
import CoreLean.WalkUnitsL2FB

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace SFBounds
namespace SFBHyp

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal

variable {S : SeqDom} {N m : ℕ} {X : Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {ΩD : Set (Site (SequenceAverages.N0 S))} {δ₁ Cs CN : ℝ}
  {u f : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {g : Fin m → Fin 4 → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zu Nu Fu : Fin m → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {Zc : Site (SequenceAverages.N0 S) → (Fin 4 → ℤ) → (SFLocal.VS N m →L[ℝ] SFLocal.VS N m)}
  {y' : Site (SequenceAverages.N0 S)} {F G : ℝ}

/-- **The weighted norms of the solution** by the `L²`-norms of sources supported in `Δ(y')`:
`‖e^φu‖_w + ‖∂(e^φu)‖₂ ≤ C_*e^{2δ}(a_{j'}‖f‖₂ + ‖g‖₂)`. -/
theorem wnorm_M (H : SFBHyp S X α₁ ΩD δ₁ Cs CN u f g Zu Nu Fu Zc y' F G)
    (hfs' : ∀ k x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → f k x = 0)
    (hgs' : ∀ k μ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g k μ x = 0) :
    Real.sqrt (wN S (eF S (phiY S δ₁ y') u)) + Real.sqrt (dN S (eF S (phiY S δ₁ y') u)) ≤
      Cs * Real.exp (2 * δ₁) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * Real.sqrt (∑ x, nsq fun k => f k x) +
        Real.sqrt (∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by
  have hδ := H.hδ0.le
  have hCs := H.hCs
  have h1 := H.H1 _ H.phi_lip'
  have hf := fN_le_l2 S hδ H.hy' hfs'
  have hg := gN_le_l2 S hδ H.hy' hgs'
  refine h1.trans ?_
  have : Real.sqrt (fN S (phiY S δ₁ y') f) + Real.sqrt (gN S (phiY S δ₁ y') g) ≤
      Real.exp (2 * δ₁) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * Real.sqrt (∑ x, nsq fun k => f k x) +
        Real.sqrt (∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x)) := by nlinarith
  calc Cs * (Real.sqrt (fN S (phiY S δ₁ y') f) + Real.sqrt (gN S (phiY S δ₁ y') g))
      ≤ Cs * (Real.exp (2 * δ₁) * ((S.L : ℝ) ^ (S.toDomSeq).sc y' * Real.sqrt (∑ x, nsq fun k => f k x) +
        Real.sqrt (∑ x, ∑ μ : Fin 4, nsq fun k => g k μ x))) := mul_le_mul_of_nonneg_left this (by linarith)
    _ = _ := by ring

end SFBHyp
end SFBounds

namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SFLocal LocalLaplacian InteriorSchauder
  SmallFieldDecay SmallFieldCoercivity SequenceOperators CompressedInverse SFBounds

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Dd

variable {n : ℕ} [NeZero n]

/-- A difference of either kind: `D_{𝐔,κ}` for `b = true`, `D^*_{𝐔,κ}` for `b = false`. -/
def Dd (b : Bool) (U : Config N n) (κ : Fin 4) (w : Site n → Mat) : Site n → Mat :=
  if b then Dfw 1 U κ w else Dbw 1 U κ w

/-- The shift of `Dd b · κ`: `e_κ` for `b = true`, `-e_κ` for `b = false`. -/
def sh (b : Bool) (κ : Fin 4) : Site n := if b then unit n κ else -unit n κ

lemma Dd_true (U : Config N n) (κ : Fin 4) (w : Site n → Mat) : Dd true U κ w = Dfw 1 U κ w := rfl

lemma Dd_false (U : Config N n) (κ : Fin 4) (w : Site n → Mat) : Dd false U κ w = Dbw 1 U κ w := rfl

/-- **The first identity `eq:unit-leibniz` for either kind**: `𝒟(hw) = h^𝒟𝒟w + (∂_𝒟h)w`. -/
lemma Dd_hmul (b : Bool) (U : Config N n) (κ : Fin 4) (h : Site n → ℝ) (w : Site n → Mat) (x : Site n) :
    Dd b U κ (hmul h w) x = ((h (x + sh b κ) : ℝ) : ℂ) • Dd b U κ w x +
      (((h (x + sh b κ) - h x : ℝ)) : ℂ) • w x := by
  cases b
  · have e : x + sh (n := n) false κ = x - unit n κ := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e, Dd_false, Dd_false]
    exact Dbw_hmul U κ h w x
  · have e : x + sh (n := n) true κ = x + unit n κ := by simp only [sh]; simp
    rw [e, Dd_true, Dd_true]
    exact Dfw_hmul U κ h w x

lemma Dd_add (b : Bool) (U : Config N n) (κ : Fin 4) (v w : Site n → Mat) :
    Dd b U κ (v + w) = Dd b U κ v + Dd b U κ w := by
  cases b
  · rw [Dd_false, Dd_false, Dd_false]
    funext x
    simp only [Dbw, Pi.add_apply, Ad_add]
    module
  · rw [Dd_true, Dd_true, Dd_true]
    funext x
    simp only [Dfw, Pi.add_apply, Ad_add]
    module

/-- The first differences of either kind from those of both signs. -/
lemma hm1_sh (h : Site n → ℝ) {m1 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit n μ) - h z| ≤ m1 ∧ |h (z - unit n μ) - h z| ≤ m1) (b : Bool) (κ : Fin 4)
    (z : Site n) : |h (z + sh b κ) - h z| ≤ m1 := by
  cases b
  · have e : z + sh (n := n) false κ = z - unit n κ := by simp only [sh]; simp [sub_eq_add_neg]
    rw [e]; exact (hm1 κ z).2
  · have e : z + sh (n := n) true κ = z + unit n κ := by simp only [sh]; simp
    rw [e]; exact (hm1 κ z).1

end Dd

variable [NeZero N]

/-- The number of the second differences of `G'` in the frame, `K₂^{L²} + K₂^{L²,b}`. -/
def K2s (T : SeqDom) (N : ℕ) (δ : ℝ) : ℝ :=
  K2L T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) + K2Lb T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)

lemma K2L_nonneg (T : SeqDom) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ K2L T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
  unfold K2L Kdd K2b
  have : 0 ≤ CF T δ := by
    unfold CF; have : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  have : 0 ≤ Csc T N := by unfold Csc; positivity
  positivity

lemma K2Lb_nonneg (T : SeqDom) (N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ K2Lb T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
  unfold K2Lb KddSh K2b
  have : 0 ≤ CF T δ := by
    unfold CF; have : 0 ≤ (T.toContSeq).c1 (1 / 2) δ := by unfold Summation.ContSeq.c1; positivity
    positivity
  have : 0 ≤ Csc T N := by unfold Csc; positivity
  positivity

section Frame

variable {T : SeqDom} {X : Fin 4 → Site (SequenceAverages.N0 T) → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ}
  {η : ℝ} {ΩD : Set (Site (SequenceAverages.N0 T))} {δ : ℝ}

set_option maxHeartbeats 3200000 in
/-- **The frame bound of `G'f`** for `f` supported in `Δ(y')`. -/
theorem fr_vals {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x' = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw) :
    Real.sqrt (∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x)) ≤
      (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (f x)))) := by
  have Hb := sfb_of H hy' hfs
  have hb := (Hb.l2_bounds hy (fun k x hx => hfs x hx) (fun k μ x hx => rfl) hHw hws hwb).1
  simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero, map_zero] at hb
  have e : ∑ x, hs2 (hmul w (Gp' T.toDomSeq (cfgX X) W ΩD f) x) =
      ∑ x, w x ^ 2 * hs2 (Gp' T.toDomSeq (cfgX X) W ΩD f x) :=
    Finset.sum_congr rfl fun x _ => by simp only [hmul]; rw [hs2_rsmul]
  rw [e]
  exact hb

set_option maxHeartbeats 3200000 in
/-- **The frame bound of `𝒟G'f`** for `f` supported in `Δ(y')`, either kind. -/
theorem fr_grad {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x' = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    (b : Bool) (κ : Fin 4) :
    Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f)) x)) ≤
      12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw) *
        (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (f x)))) := by
  have Hb := sfb_of H hy' hfs
  have hδ0 := H.hδ0
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hle : ∀ b : Bool, ∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Gp' T.toDomSeq (cfgX X) W ΩD f)) x) ≤
      ∑ x, w x ^ 2 * ∑ ν : Fin 4, hs2 (Dd b (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD f) x) := fun b =>
    Finset.sum_le_sum fun x _ => by
      simp only [hmul]; rw [hs2_rsmul]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
        (f := fun ν => hs2 (Dd b (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD f) x)) (fun ν _ => hs2_nonneg _)
        (Finset.mem_univ κ)) (sq_nonneg _)
  have hP : 0 ≤ Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * Real.sqrt (∑ x, hs2 (f x))) := by
    positivity
  have hA : 0 ≤ Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * Hw := by positivity
  cases b
  · have hM := Hb.wnorm_M (fun k x hx => hfs x hx) (fun k μ x hx => rfl)
    simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero,
      map_zero] at hM
    have hb := Hb.l2_grad_bw hy hHw hws hwb
    simp only [nsq_one, map_zero, add_zero] at hb
    refine (Real.sqrt_le_sqrt (hle false)).trans ?_
    simp only [Dd_false]
    refine hb.trans ?_
    have hs := Real.sqrt_nonneg (dN T (eF T (phiY T δ y') fun (_ : Fin 1) => Gp' T.toDomSeq (cfgX X) W ΩD f))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · have hb := (Hb.l2_bounds hy (fun k x hx => hfs x hx) (fun k μ x hx => rfl) hHw hws hwb).2
    simp only [nsq_one, Pi.zero_apply, hs2_zero0, Finset.sum_const_zero, Real.sqrt_zero, add_zero,
      map_zero] at hb
    refine (Real.sqrt_le_sqrt (hle true)).trans ?_
    simp only [Dd_true]
    refine hb.trans ?_
    have hL : (0 : ℝ) ≤ T.L := by positivity
    have := mul_nonneg (mul_nonneg hL hA) hP
    nlinarith

set_option maxHeartbeats 6400000 in
/-- **The frame bound of `𝒟𝒟'G'f`** for `f` supported in `Δ(y')`, either kinds. -/
theorem fr_second {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq)
    (hy' : y' ∈ detB T.toDomSeq) {f : Site (SequenceAverages.N0 T) → Mat}
    (hfs : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → f x' = 0)
    (w : Site (SequenceAverages.N0 T) → ℝ) {Hw : ℝ} (hHw : 0 ≤ Hw)
    (hws : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → w x = 0) (hwb : ∀ x, |w x| ≤ Hw)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) :
    Real.sqrt (∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Dd b' (cfgX X) ν (Gp' T.toDomSeq (cfgX X) W ΩD f))) x)) ≤
      Hw * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) * Real.sqrt (∑ x, hs2 (f x))) := by
  have Hb := sfb_of H hy' hfs
  have hδ0 := H.hδ0
  have hK1 := K2L_nonneg T N hδ0.le
  have hK2 := K2Lb_nonneg T N hδ0.le
  have hle : ∀ b b' : Bool, ∑ x, hs2 (hmul w (Dd b (cfgX X) κ (Dd b' (cfgX X) ν
        (Gp' T.toDomSeq (cfgX X) W ΩD f))) x) ≤
      ∑ x, w x ^ 2 * ∑ κ' : Fin 4, ∑ ν' : Fin 4, hs2 (Dd b (cfgX X) κ' (Dd b' (cfgX X) ν'
        (Gp' T.toDomSeq (cfgX X) W ΩD f)) x) := fun b b' =>
    Finset.sum_le_sum fun x _ => by
      simp only [hmul]; rw [hs2_rsmul]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      refine le_trans ?_ (Finset.single_le_sum (f := fun κ' => ∑ ν' : Fin 4, hs2 (Dd b (cfgX X) κ'
        (Dd b' (cfgX X) ν' (Gp' T.toDomSeq (cfgX X) W ΩD f)) x))
        (fun κ' _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _) (Finset.mem_univ κ))
      exact Finset.single_le_sum (f := fun ν' => hs2 (Dd b (cfgX X) κ (Dd b' (cfgX X) ν'
        (Gp' T.toDomSeq (cfgX X) W ΩD f)) x)) (fun ν' _ => hs2_nonneg _) (Finset.mem_univ ν)
  have hS := Real.sqrt_nonneg (∑ x, hs2 (f x))
  have hE := Real.exp_pos (-(7 / 8 * δ * T.dF y y'))
  have k1 : Hw * (K2L T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      Real.sqrt (∑ x, hs2 (f x))) ≤ Hw * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      Real.sqrt (∑ x, hs2 (f x))) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold K2s; linarith) hE.le) hS) hHw
  have k2 : Hw * (K2Lb T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      Real.sqrt (∑ x, hs2 (f x))) ≤ Hw * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) *
      Real.sqrt (∑ x, hs2 (f x))) := by
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold K2s; linarith) hE.le) hS) hHw
  have hfs' : ∀ (k : Fin 1) x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → (fun (_ : Fin 1) => f) k x = 0 :=
    fun k x hx => hfs x hx
  cases b <;> cases b'
  · have hb := (Hb.l2_second_bw_f (fun k μ x => rfl) hy hfs' hHw hws hwb).2.2
    simp only [nsq_one, map_zero, add_zero] at hb
    refine (Real.sqrt_le_sqrt (hle false false)).trans ?_
    simp only [Dd_false]
    exact hb.trans k2
  · have hb := (Hb.l2_second_bw_f (fun k μ x => rfl) hy hfs' hHw hws hwb).1
    simp only [nsq_one, map_zero, add_zero] at hb
    refine (Real.sqrt_le_sqrt (hle false true)).trans ?_
    simp only [Dd_false, Dd_true]
    exact hb.trans k2
  · have hb := (Hb.l2_second_bw_f (fun k μ x => rfl) hy hfs' hHw hws hwb).2.1
    simp only [nsq_one, map_zero, add_zero] at hb
    refine (Real.sqrt_le_sqrt (hle true false)).trans ?_
    simp only [Dd_false, Dd_true]
    exact hb.trans k2
  · have hb := Hb.l2_second_f (fun k μ x => rfl) hy hfs' hHw hws hwb
    simp only [nsq_one, map_zero, add_zero] at hb
    refine (Real.sqrt_le_sqrt (hle true true)).trans ?_
    simp only [Dd_true]
    exact hb.trans k1

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(iv), `‖g𝒟𝒟'Fλ‖₂`**, in the frame, differences of either kinds. -/
theorem L2_DDF_on {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    (hm20 : 0 ≤ m2)
    (hm2 : ∀ z ∈ ΩD, |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dd b (cfgX X) κ (Dd b' (cfgX X) ν (FL T (cfgX X) W ΩD h lam))) x)) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        (K2s T N δ + (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) * Real.exp (2 * δ) *
          (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y')) *
        Real.sqrt (∑ x, hs2 (lam x)) := by
  have hs' : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → hmul h lam x' = 0 := fun x' hx' => by
    simp only [hmul, hsupp x' hx', smul_zero]
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 y).1
  have hδ0 := H.hδ0
  set U := cfgX X
  set u := Gp' T.toDomSeq U W ΩD (hmul h lam) with hu
  set s : Site (SequenceAverages.N0 T) := sh b κ
  set s' : Site (SequenceAverages.N0 T) := sh b' ν
  -- the weights
  set w1 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * h (x + s + s')
  set w2 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * (h (x + s + s') - h (x + s'))
  set w3 : Site (SequenceAverages.N0 T) → ℝ := fun x => g x * (h (x + s + s') - h (x + s))
  classical
  set w4 : Site (SequenceAverages.N0 T) → ℝ := fun x =>
    if x ∈ ΩD then g x * (h (x + s + s') - h (x + s) - h (x + s') + h x) else 0
  have e0 : Dd b' U ν (hmul h u) = hmul (fun z => h (z + s')) (Dd b' U ν u) +
      hmul (fun z => h (z + s') - h z) u := by
    funext x
    rw [Dd_hmul]
    rfl
  have hsplit : hmul g (Dd b U κ (Dd b' U ν (FL T U W ΩD h lam))) =
      hmul w1 (Dd b U κ (Dd b' U ν u)) + hmul w2 (Dd b' U ν u) + hmul w3 (Dd b U κ u) + hmul w4 u := by
    rw [FL_apply, ← hu, e0, Dd_add]
    funext x
    simp only [Pi.add_apply, Dd_hmul, hmul, w1, w2, w3, w4]
    by_cases hx : x ∈ ΩD
    · simp only [ite_eq_left hx]
      push_cast
      module
    · have hu0 : u x = 0 := by
        change piD ΩD (Ring.inverse (ckern (piD ΩD) (DeltaS T.toDomSeq U W)) (hmul h lam)) x = 0
        rw [piD_apply, ite_eq_right hx]
      simp only [ite_eq_right hx, hu0, smul_zero, Complex.ofReal_zero, add_zero]
      push_cast
      module
  rw [hsplit]
  -- the bounds of the weights
  have hw1 : ∀ x, |w1 x| ≤ Gg := fun x => by
    simp only [w1]; rw [abs_mul]
    nlinarith [hgb x, hh1 (x + s + s'), abs_nonneg (g x), abs_nonneg (h (x + s + s'))]
  have hw2 : ∀ x, |w2 x| ≤ Gg * m1 := fun x => by
    simp only [w2]; rw [abs_mul]
    have := hm1_sh h hm1 b κ (x + s')
    rw [add_right_comm] at this
    exact mul_le_mul (hgb x) this (abs_nonneg _) hGg
  have hw3 : ∀ x, |w3 x| ≤ Gg * m1 := fun x => by
    simp only [w3]; rw [abs_mul]
    exact mul_le_mul (hgb x) (hm1_sh h hm1 b' ν (x + s)) (abs_nonneg _) hGg
  have hw4 : ∀ x, |w4 x| ≤ Gg * m2 := fun x => by
    by_cases hx : x ∈ ΩD
    · simp only [w4, ite_eq_left hx, abs_mul]
      exact mul_le_mul (hgb x) (hm2 x hx) (abs_nonneg _) hGg
    · simp only [w4, ite_eq_right hx, abs_zero]
      exact mul_nonneg hGg hm20
  have b1 := fr_second H hy hy' hs' w1 hGg (fun x hx => by simp only [w1]; rw [hgs x hx, zero_mul]) hw1 b κ b' ν
  have b2 := fr_grad H hy hy' hs' w2 (mul_nonneg hGg hm10)
    (fun x hx => by simp only [w2]; rw [hgs x hx, zero_mul]) hw2 b' ν
  have b3 := fr_grad H hy hy' hs' w3 (mul_nonneg hGg hm10)
    (fun x hx => by simp only [w3]; rw [hgs x hx, zero_mul]) hw3 b κ
  have b4 := fr_vals H hy hy' hs' w4 (mul_nonneg hGg hm20)
    (fun x hx => by simp [w4, hgs x hx]) hw4
  -- the triangle inequality
  have t1 := SFBounds.l2_tri T (hmul w1 (Dd b U κ (Dd b' U ν u)) + hmul w2 (Dd b' U ν u) +
    hmul w3 (Dd b U κ u)) (hmul w4 u)
  have t2 := SFBounds.l2_tri T (hmul w1 (Dd b U κ (Dd b' U ν u)) + hmul w2 (Dd b' U ν u)) (hmul w3 (Dd b U κ u))
  have t3 := SFBounds.l2_tri T (hmul w1 (Dd b U κ (Dd b' U ν u))) (hmul w2 (Dd b' U ν u))
  have tri := t1.trans (add_le_add (t2.trans (add_le_add t3 le_rfl)) le_rfl)
  refine tri.trans ?_
  -- the common factors
  have hsrc := l2_hmul_le h hh1 lam
  set nl := Real.sqrt (∑ x, hs2 (lam x))
  set nh := Real.sqrt (∑ x, hs2 (hmul h lam x))
  have hnh : 0 ≤ nh := Real.sqrt_nonneg _
  have hCs : 0 ≤ Csc T N := by unfold Csc; positivity
  have hK := add_nonneg (K2L_nonneg T N hδ0.le) (K2Lb_nonneg T N hδ0.le)
  have hEE : Real.exp (-(δ * T.dF y y')) ≤ Real.exp (-(7 / 8 * δ * T.dF y y')) :=
    Real.exp_le_exp.2 (by have := T.dF_nonneg y y'; nlinarith)
  have hE0 := Real.exp_pos (-(δ * T.dF y y'))
  have hE7 := Real.exp_pos (-(7 / 8 * δ * T.dF y y'))
  have he2 := Real.exp_pos (2 * δ)
  have hL : (0 : ℝ) ≤ T.L := by positivity
  have haj : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y := by positivity
  have haj' : (0 : ℝ) ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y' := by positivity
  have hPn : Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh) ≤
      Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y' * nl := by
    rw [mul_assoc (Csc T N * Real.exp (2 * δ))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc haj') (mul_nonneg hCs he2.le)
  have hPn0 : 0 ≤ Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh) :=
    mul_nonneg (mul_nonneg hCs he2.le) (mul_nonneg haj' hnh)
  have c1 : Gg * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) * nh) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) * K2s T N δ * nl := by
    have hK' : 0 ≤ K2s T N δ := by unfold K2s; exact hK
    calc Gg * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) * nh)
        = (Gg * K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y'))) * nh := by ring
      _ ≤ (Gg * K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y'))) * nl :=
        mul_le_mul_of_nonneg_left hsrc (mul_nonneg (mul_nonneg hGg hK') hE7.le)
      _ = _ := by ring
  have c2 : 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1)) *
      (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh)) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) * (12 * T.L * m1 * Real.exp (2 * δ) *
        (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y')) * nl := by
    have h2 : 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1)) ≤
        12 * T.L * (Real.exp (2 * δ) * Real.exp (-(7 / 8 * δ * T.dF y y')) * (Gg * m1)) := by
      gcongr
    calc _ ≤ 12 * T.L * (Real.exp (2 * δ) * Real.exp (-(7 / 8 * δ * T.dF y y')) * (Gg * m1)) *
          (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y' * nl) :=
          mul_le_mul h2 hPn hPn0 (by positivity)
      _ = _ := by ring
  have c4 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m2) *
      (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh)) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) * (m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) *
        (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y')) * nl := by
    have h2 : (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m2) ≤
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(7 / 8 * δ * T.dF y y')) * (Gg * m2) := by
      gcongr
    calc _ ≤ (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(7 / 8 * δ * T.dF y y')) *
          (Gg * m2) * (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y' * nl) :=
          mul_le_mul h2 hPn hPn0 (by positivity)
      _ = _ := by ring
  calc _ ≤ Gg * (K2s T N δ * Real.exp (-(7 / 8 * δ * T.dF y y')) * nh) +
        12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1)) * (Csc T N * Real.exp (2 * δ) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh)) +
        12 * T.L * (Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m1)) * (Csc T N * Real.exp (2 * δ) *
          ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh)) +
        (T.L : ℝ) ^ (T.toDomSeq).sc y * Real.exp (2 * δ) * Real.exp (-(δ * T.dF y y')) * (Gg * m2) *
          (Csc T N * Real.exp (2 * δ) * ((T.L : ℝ) ^ (T.toDomSeq).sc y' * nh)) :=
        add_le_add (add_le_add (add_le_add b1 b2) b3) b4
    _ ≤ _ := add_le_add (add_le_add (add_le_add c1 c2) c2) c4
    _ = _ := by ring

/-- The second-output L² estimate with a global second-difference cutoff bound. -/
theorem L2_DDF {W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (H : ScalarHyp T X α₁ W η ΩD δ) (h : Site (SequenceAverages.N0 T) → ℝ) (hh1 : ∀ z, |h z| ≤ 1) {m1 m2 : ℝ}
    (hm1 : ∀ μ z, |h (z + unit _ μ) - h z| ≤ m1 ∧ |h (z - unit _ μ) - h z| ≤ m1)
    (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4)
    (hm2 : ∀ z, |h (z + sh b κ + sh b' ν) - h (z + sh b κ) - h (z + sh b' ν) + h z| ≤ m2)
    {y y' : Site (SequenceAverages.N0 T)} (hy : y ∈ detB T.toDomSeq) (hy' : y' ∈ detB T.toDomSeq)
    (g : Site (SequenceAverages.N0 T) → ℝ) {Gg : ℝ} (hGg : 0 ≤ Gg)
    (hgs : ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y) y → g x = 0) (hgb : ∀ x, |g x| ≤ Gg)
    {lam : Site (SequenceAverages.N0 T) → Mat}
    (hsupp : ∀ x', x' ∉ Blk T.toDomSeq ((T.toDomSeq).sc y') y' → lam x' = 0) :
    Real.sqrt (∑ x, hs2 (hmul g (Dd b (cfgX X) κ (Dd b' (cfgX X) ν (FL T (cfgX X) W ΩD h lam))) x)) ≤
      Gg * Real.exp (-(7 / 8 * δ * T.dF y y')) *
        (K2s T N δ + (24 * T.L * m1 + m2 * (T.L : ℝ) ^ (T.toDomSeq).sc y) * Real.exp (2 * δ) *
          (Csc T N * Real.exp (2 * δ) * (T.L : ℝ) ^ (T.toDomSeq).sc y')) *
        Real.sqrt (∑ x, hs2 (lam x)) :=
  L2_DDF_on H h hh1 hm1 b κ b' ν ((abs_nonneg _).trans (hm2 y))
    (fun z _ => hm2 z) hy hy' g hGg hgs hgb hsupp

end Frame

end WalkLocal
end CoreLean

end
