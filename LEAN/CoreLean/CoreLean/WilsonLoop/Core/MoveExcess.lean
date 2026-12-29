module

public import CoreLean.LADivRestrict
public import CoreLean.LAFieldConfig
public import CoreLean.LAIVDirect
public import CoreLean.SS5
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.RangedFieldBounds
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted

/-!
# The change of a pair by a move, on a small set

`prop:space-stability`(i) (Core, `BALABAN_CORE.tex`) in the form in which the proof of `prop:membership-step` uses it: "the proof is made
at one bond, one plaquette, and one pair of sites at a time". On a set `X` of the torus which contains no box of cubes of `π_i`
(a ball of a radius of order `a_i`), for a pair `𝐔 = e^{ia₀A'}U` with bounds in the unit `a_i` (`SmallPairOn`) and fields `𝐀`, `ψ'` with
five numbers at most `ρ`, the changes of the plaquettes, of `A'`, and of the forms of the second entry are at most multiples of `ρ`,
without the bounds of the pair (`MoveExcess`, `moveExcess_of_small`). It is upstream's theorem for the pair with second entry `0`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability MovedPlaquette RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- A pair `𝐔 = e^{ia₀A'}U` with bounds in the unit `a_i` on the set `X`. -/
structure SmallPairOn (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT))) (i : ℕ) (α₀ α₁ : ℝ) (Ub U : Cfg) (A' : Forms) : Prop where
  rep : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → Ub μ x = expU ((Complex.I * aC S) • A' μ x) * U μ x
  real_mem : ∀ μ x, U μ x ∈ G.carrier
  form_mem : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → A' μ x ∈ G.lieC
  plaq_real : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2
  plaq_pair : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → hs ((plaq Ub μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2
  form_sup : sp S.L S.k i * sup1On S X A' ≤ α₁
  form_grad : sp S.L S.k i ^ 2 * supGradOn S X U A' ≤ α₁

/-- The changes by the move with the fields `𝐀`, `ψ'`. -/
structure MoveExcess [NeZero N] (hG : G.LieInput) (βd : ℝ) (X : Set (Tor (ellT S.L S.mT))) (i : ℕ) (Ub U : Cfg) (A' A : Forms)
    (ψ' : Form0 N (SequenceAverages.N0 S)) (ρ : ℝ) : Prop where
  rep : ∀ μ x, x ∈ bondsOf (fineSet S X) μ →
    move Ub A (a0 S) μ x = expU ((Complex.I * aC S) • movedForm S A A' μ x) * U μ x
  form_mem : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → movedForm S A A' μ x ∈ G.lieC
  plaq : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
    hs ((plaq (move Ub A (a0 S)) μ ν x : Mat) - (plaq Ub μ ν x : Mat)) ≤ 10 * ρ * (a0 S / sp S.L S.k i) ^ 2
  form_sup : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖movedForm S A A' μ x - A' μ x‖ ≤ 2 * ρ
  form_grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 *
    ‖Transports.gradU (aC S) U (movedForm S A A') (μ, ν) x - Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ 2 * ρ
  K_sup : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x → sp S.L S.k i ^ 2 * ‖D1 (aC S) Ub A μ ν x‖ ≤ 3 * ρ
  K_holder : sp S.L S.k i ^ 2 * holder2On S X i U βd (D1 (aC S) Ub A) ≤ 3 * ρ
  p_sup : ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
    sp S.L S.k i ^ 3 * ‖pMoved S hG Ub U 0 A ψ' μ x‖ ≤ (1 + 3 * (512 * N)) * ρ

variable {S}

theorem moveExcess_of_small [NeZero N] (hG : G.LieInput) (hComplex : G.carrier ≤ G.complexified) (Q : PairSetting hG S) {i : ℕ}
    (hik : i ≤ S.k) {X : Set (Tor (ellT S.L S.mT))} (hbox : ∀ B, ¬ PairBox S X i B)
    (hN : 4 * (S.L ^ i + 2) < SequenceAverages.N0 S) {α₀ α₁ : ℝ} {Ub U : Cfg} {A' : Forms}
    (hq : SmallPairOn S G X i α₀ α₁ Ub U A') (hα₀ : 0 ≤ α₀) (hsm : Real.sqrt N * α₀ ≤ 1 / 512) (hα₁ : 512 * α₁ ≤ 1)
    {A : Forms} (hAl : ∀ μ x, A μ x ∈ G.lieC) {ψ' : Form0 N (SequenceAverages.N0 S)} {ρ : ℝ}
    (hρs : 512 * Real.sqrt N * ρ ≤ 1) (hA : FieldBounds S X i U Q.βd ρ A) (hψ1 : sp S.L S.k i ^ 2 * sup0On S X ψ' ≤ ρ) :
    MoveExcess S hG Q.βd X i Ub U A' A ψ' ρ := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos i
  have ha := a0_pos S
  have hρ0 : 0 ≤ ρ := hA.nonneg
  have hsqrt : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hρ512 : 512 * ρ ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hsqrt hρ0
    linarith only [this, hρs]
  -- the pair on the bonds of `X` with the second entry `0`
  let q : RetainedSmallField.PairOn (N := N) S X := (restrictSupport S (fineSet S X) Ub, 0)
  let Ur : SupportedConfig S (fineSet S X) N := restrictSupport S (fineSet S X) U
  let A₁ : XBonds S X → Mat := restrictForm S X A'
  have eB : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → pairConfig S q μ x = Ub μ x := fun μ x hx => by
    show supportedConfigValue S (fineSet S X) q.1 μ x = _
    rw [configValue_on S q.1 hx]; rfl
  have eU : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → supportedConfigValue S (fineSet S X) Ur μ x = U μ x := fun μ x hx => by
    rw [configValue_on S Ur hx]; rfl
  have eA' : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → formValue S X A₁ μ x = A' μ x := fun μ x hx => by
    rw [formValue_on S A₁ hx]; rfl
  have eq2 : formValue S X q.2 = 0 := by
    funext μ x
    simp only [formValue, q, Pi.zero_apply]
    split_ifs <;> rfl
  have eplaq : ∀ (V V' : Cfg), (∀ μ x, x ∈ bondsOf (fineSet S X) μ → V μ x = V' μ x) → ∀ μ ν x, PlaqIn (fineSet S X) μ ν x →
      plaq V μ ν x = plaq V' μ ν x := fun V V' h μ ν x hx => by
    obtain ⟨h0, h1, h2, h3⟩ := hx
    rw [plaq_eq, plaq_eq, h μ x ⟨h0, h1⟩, h ν _ ⟨h1, h3⟩, h μ _ ⟨h2, by rwa [add_right_comm]⟩, h ν x ⟨h0, h2⟩]
  have hz1 : sp S.L S.k i * sup1On S X (formValue S X A₁) ≤ α₁ := by rw [sup1On_congr eA']; exact hq.form_sup
  have hz2 : sp S.L S.k i ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) Ur) (formValue S X A₁) ≤ α₁ :=
    (mul_le_mul_of_nonneg_left (supGradOn_restrict S (subset_refl X) eU eA') (sq_nonneg _)).trans hq.form_grad
  have hAr : FieldBounds S X i (supportedConfigValue S (fineSet S X) Ur) Q.βd ρ A :=
    hA.congr_config hN fun μ x hx => (eU μ x hx).symm
  have hA2 := hAr.grad
  have hhol : ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (0 : Fin 4 → ℤ) ∈ O → ∀ x x' γ, pairBox S O hO x x' ⊆ X →
      Blocks.d1 x x' ≤ S.L ^ i → Transports.IsShortest x x' γ → (supportedConfigValue S (fineSet S X) Ur).hol γ = U.hol γ :=
    fun O hO h0 x x' γ hb hd hγ => hol_of_pairBox S hO h0 hγ (fourD1_lt S hik hd) hb eU
  have h0sq : ∀ μ ν, (0 : Fin 4 → ℤ) ∈ squareOffsets μ ν := fun μ ν => by simp [squareOffsets]
  have hPC : PairConditions Q i X α₀ α₁ 0 q Ur A₁ :=
    { second_mem := fun b => (G.lieCSubmodule hG).zero_mem
      rep := fun b => hq.rep _ _ b.2
      real_mem := fun b => hq.real_mem _ _
      real_plaq := fun μ ν x hne hP => by rw [eplaq _ _ eU μ ν x hP]; exact hq.plaq_real μ ν x hne hP
      real_boxes := fun B hB => absurd hB (hbox B)
      form_mem := fun b => hq.form_mem _ _ b.2
      form_sup := hz1
      form_grad := hz2
      plaq_bound := fun μ ν x hne hP => by rw [eplaq _ _ eB μ ν x hP]; exact hq.plaq_pair μ ν x hne hP
      second_size := by
        rw [eq2]
        have hAd0 : ∀ u : GLN, Ad u (0 : Mat) = 0 := fun u => by simp [Ad]
        refine ⟨le_rfl, 0, 0, 0, fun _ _ _ _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ => (G.lieCSubmodule hG).zero_mem,
          fun _ _ _ => (G.lieCSubmodule hG).zero_mem, fun μ x _ => ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ => neg_zero.symm⟩
        · have h1 : Ds2 (aC S) (supportedConfigValue S (fineSet S X) Ur) (0 : Form2 N _) = 0 := by
            funext μ x
            simp [Ds2, Dbw, hAd0]
          have h2 : D0 (aC S) (supportedConfigValue S (fineSet S X) Ur) (0 : Form0 N _) = 0 := by
            funext μ x
            simp [D0, Dfw, hAd0]
          rw [h1, h2]; simp
        · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((supOn_le_iff le_rfl).2 fun a _ => by simp)
        · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((holderNormOn_le_iff le_rfl).2 fun a x x' γ _ _ _ _ => by simp [hAd0])
        · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((supOn_le_iff le_rfl).2 fun a _ => by simp)
        · exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ((holderNormOn_le_iff le_rfl).2 fun a x x' γ _ _ _ _ => by simp [hAd0])
        · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ((supOn_le_iff le_rfl).2 fun a _ => by simp) }
  have haj : a0 S ≤ sp S.L S.k i := by
    have e : sp S.L S.k 0 = a0 S := by simp [sp, a0]
    rw [← e]; unfold sp; gcongr
    all_goals first | exact (eta_pos S.Lpos).le | exact_mod_cast S.Lpos | omega
  have hz0 : 0 ≤ sup1On S X A' := supOn_nonneg fun _ => norm_nonneg _
  have hA0 : 0 ≤ sup1On S X A := supOn_nonneg fun _ => norm_nonneg _
  have hα₁0 : 0 ≤ α₁ := (mul_nonneg hsj.le hz0).trans hq.form_sup
  have pz : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖A' μ x‖ ≤ α₁ := fun μ x hx =>
    (mul_le_mul_of_nonneg_left (norm_le_sup1On S A' hx) hsj.le).trans hq.form_sup
  have pA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k i * ‖A μ x‖ ≤ ρ := fun μ x hx =>
    (mul_le_mul_of_nonneg_left (norm_le_sup1On S A hx) hsj.le).trans hA.sup
  have sz : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → a0 S * ‖A' μ x‖ ≤ α₁ := fun μ x hx =>
    (mul_le_mul_of_nonneg_right haj (norm_nonneg _)).trans (pz μ x hx)
  have sA : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → a0 S * ‖A μ x‖ ≤ ρ := fun μ x hx =>
    (mul_le_mul_of_nonneg_right haj (norm_nonneg _)).trans (pA μ x hx)
  have h32 : ∀ {t : ℝ}, t ≤ α₁ → t ≤ 1 / 32 := fun ht => by linarith only [ht, hα₁, hα₁0]
  have h32' : ∀ {t : ℝ}, t ≤ ρ → t ≤ 1 / 32 := fun ht => by linarith only [ht, hρ512, hρ0]
  have hbond := fun μ x (hx : x ∈ bondsOf (fineSet S X) μ) =>
    psi_bond hG ha (h32' (sA μ x hx)) (h32 (sz μ x hx)) (hAl μ x) (hq.form_mem μ x hx)
  have hmoveB : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → move (pairConfig S q) A (a0 S) μ x = move Ub A (a0 S) μ x := fun μ x hx => by
    show expU _ * pairConfig S q μ x = expU _ * Ub μ x
    rw [eB μ x hx]
  have hD1 : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → D1 (aC S) (pairConfig S q) A μ ν x = D1 (aC S) Ub A μ ν x := fun μ ν x hP => by
    simp only [D1, Dfw]
    rw [eB μ x ⟨hP.1, hP.2.1⟩, eB ν x ⟨hP.1, hP.2.2.1⟩]
  have hKs := Kprime_sup S hG hPC A hA.sup hA2 hα₁
  refine ⟨fun μ x hx => ?_, fun μ x hx => (hbond μ x hx).2.1, fun μ ν x hne hP => ?_, fun μ x hx => ?_, fun μ ν x hP => ?_,
    fun μ ν x hne hP => ?_, ?_, fun μ x hI => ?_⟩
  · show expU (Complex.I • ((a0 S : ℂ) • A μ x)) * Ub μ x = _
    rw [hq.rep μ x hx, ← mul_assoc, ← mul_smul]
    exact congrArg (· * U μ x) (hbond μ x hx).1.symm
  · -- the plaquettes
    obtain ⟨h0, hμ, hν, hμν⟩ := hP
    have hAd : ∀ κ y, y ∈ bondsOf (fineSet S X) κ → ∀ W : Mat, ‖Ad (Ub κ y) W‖ ≤ 2 * ‖W‖ := fun κ y hy W => by
      rw [hq.rep κ y hy]; exact Ad_moved_le ha (h32 (sz κ y hy)) (hq.real_mem κ y) W
    have hD := grad_moved_le S hG hPC A hA.sup hA2 hα₁
    have hDc : ∀ κ la y, PlaqIn (fineSet S X) κ la y → sp S.L S.k i ^ 2 * ‖Dcov Ub A (a0 S) κ la y‖ ≤ 2 * ρ := fun κ la y hy => by
      have h1 := hD κ la y hy
      unfold Dcov at h1 ⊢
      rwa [eB κ y ⟨hy.1, hy.2.1⟩] at h1
    have hνμ : x + unit _ ν + unit _ μ ∈ fineSet S X := by rwa [add_right_comm]
    have hpl := moved_plaquette_cfg (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) Ub A μ ν x ha haj hα₀ hρ0 (hAd μ x ⟨h0, hμ⟩)
      (hAd ν x ⟨h0, hν⟩) (hq.plaq_pair μ ν x hne ⟨h0, hμ, hν, hμν⟩) (pA μ x ⟨h0, hμ⟩) (pA ν _ ⟨hμ, hμν⟩) (pA μ _ ⟨hν, hνμ⟩)
      (pA ν x ⟨h0, hν⟩) (hDc μ ν x ⟨h0, hμ, hν, hμν⟩) (hDc ν μ x ⟨h0, hν, hμ, hνμ⟩) hsm (by linarith only [hρ512])
    exact hpl.1.trans hpl.2
  · -- the values of the form
    have h1 : ‖movedForm S A A' μ x - A' μ x - A μ x‖ ≤ 256 * a0 S * ‖A' μ x‖ * ‖A μ x‖ := (hbond μ x hx).2.2
    have h2 := norm_le_insert' (movedForm S A A' μ x - A' μ x) (A μ x)
    have h3 : ‖movedForm S A A' μ x - A' μ x‖ ≤ ‖A μ x‖ + 256 * a0 S * ‖A' μ x‖ * ‖A μ x‖ := by linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 hsj.le
    have h5 := mul_le_mul (sz μ x hx) (pA μ x hx) (by positivity) hα₁0
    have h6 := mul_le_mul_of_nonneg_right hα₁ hρ0
    have e : sp S.L S.k i * (‖A μ x‖ + 256 * a0 S * ‖A' μ x‖ * ‖A μ x‖) =
        sp S.L S.k i * ‖A μ x‖ + 256 * ((a0 S * ‖A' μ x‖) * (sp S.L S.k i * ‖A μ x‖)) := by ring
    linarith only [h4, h5, h6, e, pA μ x hx, hρ0]
  · -- the differences of the form
    obtain ⟨h0, hμ, hν, hμν⟩ := hP
    have b1 : x ∈ bondsOf (fineSet S X) ν := ⟨h0, hν⟩
    have b2 : x + unit _ μ ∈ bondsOf (fineSet S X) ν := ⟨hμ, hμν⟩
    have gz : sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U A' (μ, ν) x‖ ≤ α₁ :=
      (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fin 4 × Fine => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) U A' (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) ⟨h0, hμ, hν, hμν⟩)
          (sq_nonneg _)).trans hq.form_grad
    have gA : sp S.L S.k i ^ 2 * ‖Transports.gradU (aC S) U A (μ, ν) x‖ ≤ ρ :=
      (mul_le_mul_of_nonneg_left (le_supOn (P := fun q : Fin 4 × Fin 4 × Fine => PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) U A (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) ⟨h0, hμ, hν, hμν⟩)
          (sq_nonneg _)).trans hA.grad
    have hd := psi_difference ha (hq.real_mem μ x) (h32' (sA _ _ b1)) (h32' (sA _ _ b2)) (h32 (sz _ _ b1)) (h32 (sz _ _ b2))
    have eg : ∀ f : Forms, Transports.gradU (aC S) U f (μ, ν) x = (aC S)⁻¹ • (Ad (U μ x) (f ν (x + unit _ μ)) - f ν x) :=
      fun f => rfl
    have hW : ∀ f : Forms, ‖Ad (U μ x) (f ν (x + unit _ μ)) - f ν x‖ = a0 S * ‖Transports.gradU (aC S) U f (μ, ν) x‖ :=
      fun f => by rw [eg, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_inv_cancel_left₀ ha.ne']
    rw [hW A', hW A] at hd
    have hd' : ‖Transports.gradU (aC S) U (movedForm S A A') (μ, ν) x - Transports.gradU (aC S) U A' (μ, ν) x -
        Transports.gradU (aC S) U A (μ, ν) x‖ ≤ 256 * (‖A' ν (x + unit _ μ)‖ * (a0 S * ‖Transports.gradU (aC S) U A (μ, ν) x‖) +
          ‖A ν x‖ * (a0 S * ‖Transports.gradU (aC S) U A' (μ, ν) x‖)) := hd
    generalize Transports.gradU (aC S) U (movedForm S A A') (μ, ν) x - Transports.gradU (aC S) U A' (μ, ν) x = P at hd' ⊢
    have h2 := norm_le_insert' P (Transports.gradU (aC S) U A (μ, ν) x)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add_right hd' _)) (sq_nonneg (sp S.L S.k i))
    have k1 := mul_le_mul (sz _ _ b2) gA (by positivity) hα₁0
    have k2 := mul_le_mul (sA _ _ b1) gz (by positivity) hρ0
    have e : ∀ a b c d g : ℝ, g ^ 2 * (b + 256 * (c * (a0 S * b) + d * (a0 S * a))) =
        g ^ 2 * b + 256 * ((a0 S * c) * (g ^ 2 * b)) + 256 * ((a0 S * d) * (g ^ 2 * a)) := fun a b c d g => by ring
    rw [e] at h3
    have k3 := mul_le_mul_of_nonneg_right hα₁ hρ0
    linarith only [h3, k1, k2, k3, gA, hρ0]
  · have h1 : ‖D1 (aC S) (pairConfig S q) A μ ν x‖ ≤ sup2On S X (D1 (aC S) (pairConfig S q) A) :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Fine => q.1 ≠ q.2.1 ∧ PlaqIn (fineSet S X) q.1 q.2.1 q.2.2)
        (f := fun r => ‖D1 (aC S) (pairConfig S q) A r.1 r.2.1 r.2.2‖) (a := (μ, ν, x)) ⟨hne, hP⟩
    rw [hD1 μ ν x hP] at h1
    exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans hKs
  · -- the Hölder number of `D_𝐔𝐀`
    have hKh := Kprime_holder S hG hik hPC A hA.sup hA2 hAr.holder hα₀ hsm hα₁
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) hKh
    rw [holder2On_congr (K' := D1 (aC S) (pairConfig S q) A) (by omega) fun μ ν x _ hP => (hD1 μ ν x hP).symm]
    exact holderNormOn_mono S.Lpos le_rfl Q.βd_pos.le fun q x x' γ hbx _ hd hγ =>
      ⟨hbx, (hhol _ _ (h0sq q.1 q.2) x x' γ hbx.2 hd hγ).symm⟩
  · -- the remainder
    have h0 : sp S.L S.k i ^ 3 * supInteriorOn S X (0 : Forms) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) ((supOn_le_iff le_rfl).2 fun a _ => by simp)
    have h1 := pprime_sup S hG hComplex hPC 0 h0 A hAl ψ' hA.sup hA2 hψ1 hKs hα₀ hsm hα₁ hρs
    rw [zero_add] at h1
    have hsw : ∀ ν, ν ≠ μ → PlaqIn (fineSet S X) ν μ x ∧ PlaqIn (fineSet S X) ν μ (x - unit _ ν) := fun ν hν => by
      obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3, b4⟩⟩ := hI.2 ν hν
      exact ⟨⟨a1, a3, a2, by rwa [add_right_comm]⟩, ⟨b1, b3, b2, by rwa [add_right_comm]⟩⟩
    have eDs : ∀ V V' : Cfg, (∀ κ y, y ∈ bondsOf (fineSet S X) κ → V κ y = V' κ y) →
        Ds2 (aC S) V (D1 (aC S) (pairConfig S q) A) μ x = Ds2 (aC S) V' (D1 (aC S) Ub A) μ x := fun V V' h =>
      Ds2_congr_stencil (fun ν hν => h ν _ ⟨(hsw ν hν).2.1, (hsw ν hν).2.2.1⟩) fun ν hν => ⟨hD1 ν μ x (hsw ν hν).1, hD1 ν μ _ (hsw ν hν).2⟩
    have eD0 : ∀ V V' : Cfg, (∀ κ y, y ∈ bondsOf (fineSet S X) κ → V κ y = V' κ y) → D0 (aC S) V ψ' μ x = D0 (aC S) V' ψ' μ x :=
      fun V V' h => by simp only [D0, Dfw]; rw [h μ x hI.1]
    have eF : Fcur S hG (pairConfig S q) A μ x = Fcur S hG Ub A μ x := by
      have c1 := current_congr_interior hG (U := expMul (aC S) A (pairConfig S q)) (U' := expMul (aC S) A Ub) (W := fineSet S X)
        (fun ν y hy => congrArg (expU ((Complex.I * aC S) • A ν y) * ·) (eB ν y hy)) hI
      have c2 := current_congr_interior hG (U := pairConfig S q) (U' := Ub) (W := fineSet S X) (fun ν y hy => eB ν y hy) hI
      show current (aC S) hG (expMul (aC S) A (pairConfig S q)) μ x - current (aC S) hG (pairConfig S q) μ x -
        Ds2 (aC S) (pairConfig S q) (D1 (aC S) (pairConfig S q) A) μ x = current (aC S) hG (expMul (aC S) A Ub) μ x -
          current (aC S) hG Ub μ x - Ds2 (aC S) Ub (D1 (aC S) Ub A) μ x
      rw [c1, c2, eDs _ _ eB]
    have e : pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) Ur) 0 A ψ' μ x = pMoved S hG Ub U 0 A ψ' μ x := by
      simp only [pMoved]
      rw [eDs _ _ eB, eDs _ _ eU, eD0 _ _ eB, eD0 _ _ eU, eF]
    have h2 := le_supOn (P := fun q : Fin 4 × Fine => IsInteriorBond S (fineSet S X) q.1 q.2)
      (f := fun b => ‖pMoved S hG (pairConfig S q) (supportedConfigValue S (fineSet S X) Ur) 0 A ψ' b.1 b.2‖) (a := (μ, x)) hI
    have h3 := (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ sp S.L S.k i ^ 3)).trans h1
    simp only [e] at h3
    exact h3

end CoreLean.WilsonLoop

end
