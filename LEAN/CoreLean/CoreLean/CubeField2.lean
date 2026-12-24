module

public import CoreLean.CubeField1
public import CoreLean.LocalUnitsCubeGeom
public import CoreLean.ProductExp
public import CoreLean.CubicNorms
public import CoreLean.RetainedUnitLatticeKernel

@[expose] public section

/-! # `lem:cube-field`: the field `𝐀 = Ad_Θ(ζ𝓗)` and its first differences at the trivial gauge field

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-field`: "the maps `Ad_{Θ(x)}^{±1}` change the operator norm by a
factor of at most `K ≔ 3` … `a_n‖𝔥‖_∞ ⩽ 1/16` and `a_n²‖∇_{id}𝔥‖_∞ ⩽ 1/16`. Let `𝖾(Z, W) ≔ a₀^{−1}(Ad_{e^{ia₀Z}} − 1)W`,
so that … `‖𝖾(Z, W)‖ ⩽ 8‖Z‖‖W‖` …", and "The differences at the trivial gauge field. Let `b = (x, x + e)` … be a bond of
`□^{∼4}`. Since `Θ(x)𝐔(b)Θ(x + e)^{−1} = e^{ia₀𝔥(b)}`, … `Ad_{Θ(x)}(∇_{𝐔,μ}𝓗'_ν)(x) = (∇_{id,μ}𝐀_ν)(x) +
𝖾(𝔥_μ(x), 𝐀_ν(x + e))`. With `a_n‖𝐀‖_∞ ⩽ Kη` this gives `a_n²‖∇_{id}𝐀‖_∞ ⩽ K(1 + c_ζ)η + ½Kη` on `□^{∼4}`."

The setting (`CubeFieldHyp`): sets `X₄ ⊂ X₀` of the torus (`□^{∼4} ⊂ □₀`), a configuration `𝐔`, a transformation `Θ`
with `‖Ad_{Θ(x)}^{±1}Z‖ ⩽ 3‖Z‖` at the sites of `X₀` and `𝐔^Θ = e^{ia₀𝔥}` on the bonds of `X₀`, the bounds
`a_n‖𝔥‖_{∞,X₄}, a_n²‖∇_{id}𝔥‖_{∞,X₄} ⩽ 1/16` and `3a₀ ⩽ a_n`, and a function `ζ` with values in `[0, 1]` on the sites of
`X₀` which vanishes at the sites of `X₀` within the `ℓ^∞`-distance `2a_n` of the complement of `X₄` (stated as: where
`ζ ≠ 0`, the points within `2a_n` lie in `X₄`). The field is `𝐀_ν(y) = Ad_{Θ(y)}(ζ(y)𝓗_ν(y))` (`cubeFieldA`).
* `cubeFieldA`, `CubeFieldHyp`, `CubeFieldHyp.deep`, `gauge_difference_identity`, `norm_comm_le`,
  `CubeFieldHyp.norm_A_le`, `CubeFieldHyp.grad_A_eq`, `CubeFieldHyp.sup_A`, `CubeFieldHyp.grad_A`. The core's
  constant `8` of `𝖾` is `6` here (`norm_Ad_exp_sub_le`, for `a₀‖Z‖ ⩽ 1/32`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- **`𝐀 = Ad_Θ(ζ𝓗)`**: `𝐀_ν(y) = Ad_{Θ(y)}(ζ(y)𝓗_ν(y))`. -/
def cubeFieldA (Θ : Site (SequenceAverages.N0 S) → GLN) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (H : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun ν y => Ad (Θ y) (zetaField S ζ H ν y)

/-- **The setting of `lem:cube-field`** (see the module documentation). -/
structure CubeFieldHyp (n : ℕ) (X₄ X₀ : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (Θ : Site (SequenceAverages.N0 S) → GLN) (h : Form1 N (SequenceAverages.N0 S))
    (ζ : Site (SequenceAverages.N0 S) → ℝ) : Prop where
  sub : X₄ ⊆ X₀
  adK : ∀ x ∈ fineSet S X₀, ∀ Z : Mat, ‖Ad (Θ x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (Θ x)⁻¹ Z‖ ≤ 3 * ‖Z‖
  gauge : ∀ μ x, x ∈ bondsOf (fineSet S X₀) μ → U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x)
  hsup : sp S.L S.k n * sup1On S X₄ h ≤ 1 / 16
  hgrad : sp S.L S.k n ^ 2 * supGradOn S X₄ (fun _ _ => 1) h ≤ 1 / 16
  a0_le : 3 * a0 S ≤ sp S.L S.k n
  zrange : ∀ x ∈ fineSet S X₀, 0 ≤ ζ x ∧ ζ x ≤ 1
  zdeep : ∀ x ∈ fineSet S X₀, ζ x ≠ 0 → ∀ p, dist p (S.ef x) ≤ 2 * sp S.L S.k n → p ∈ X₄

variable {S}

variable {n : ℕ} {X₄ X₀ : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {h : Form1 N (SequenceAverages.N0 S)}
  {ζ : Site (SequenceAverages.N0 S) → ℝ}

omit [NeZero N] in
/-- **The sites near a site of `X₀` where `ζ ≠ 0` lie in `X₄`**: within `ℓ^∞`-distance `2L^n` fine steps. -/
theorem CubeFieldHyp.deep (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ fineSet S X₀) (hζ : ζ x ≠ 0) {y : Site (SequenceAverages.N0 S)} (hy : Blocks.dinf y x ≤ 2 * S.L ^ n) :
    y ∈ fineSet S X₄ := by
  refine hc.zdeep x hx hζ _ ?_
  rw [WalkFamilies.dist_ef_le_dinf]
  have heta := eta_pos (k := S.k) S.Lpos
  have : (Blocks.dinf y x : ℝ) ≤ 2 * (S.L : ℝ) ^ n := by exact_mod_cast hy
  calc (Blocks.dinf y x : ℝ) * eta S.L S.k ≤ 2 * (S.L : ℝ) ^ n * eta S.L S.k :=
        mul_le_mul_of_nonneg_right this heta.le
    _ = 2 * sp S.L S.k n := by simp only [sp]; ring

omit [NeZero N] in
/-- **The identity of the differences**: if `Θ(x)𝐔(x, x + e_μ)Θ(x + e_μ)^{−1} = e^{ia₀𝔥}`, then
`Ad_{Θ(x)}(∇_{𝐔,μ}H_ν)(x) = (∇_{id,μ}𝐀_ν)(x) + a₀^{−1}(Ad_{e^{ia₀𝔥}} − 1)𝐀_ν(x + e_μ)` with `𝐀_ν = Ad_ΘH_ν`. -/
theorem gauge_difference_identity (U : Config N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → GLN)
    (H : Form1 N (SequenceAverages.N0 S)) (μ ν : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : Mat)
    (hg : U.gauge Θ μ x = expU ((Complex.I * aC S) • hx)) :
    Ad (Θ x) (Transports.gradU (aC S) U H (μ, ν) x) =
      Transports.gradU (aC S) (fun _ _ => 1) (fun κ y => Ad (Θ y) (H κ y)) (μ, ν) x +
        (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • hx)) (Ad (Θ (x + unit _ μ)) (H ν (x + unit _ μ))) -
          Ad (Θ (x + unit _ μ)) (H ν (x + unit _ μ))) := by
  have e1 : Θ x * U μ x = expU ((Complex.I * aC S) • hx) * Θ (x + unit _ μ) := by
    rw [← hg]; simp only [Config.gauge]; group
  simp only [Transports.gradU, Dfw, Ad_smul, Ad_sub, Ad_one]
  rw [← Ad_mul, e1, Ad_mul]
  module

omit [NeZero N] in
/-- **`‖a₀^{−1}(Ad_{e^{ia₀Z}} − 1)W‖ ⩽ 6‖Z‖‖W‖`** for `a₀‖Z‖ ⩽ 1/32` (`eq:adjoint-lipschitz`). -/
theorem norm_comm_le {Z : Mat} (hZ : a0 S * ‖Z‖ ≤ 1 / 32) (W : Mat) :
    ‖(aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • Z)) W - W)‖ ≤ 6 * ‖Z‖ * ‖W‖ := by
  have ha := a0_pos S
  have hX : ‖aC S • Z‖ = a0 S * ‖Z‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have e : (Complex.I * aC S) • Z = Complex.I • (aC S • Z) := by rw [mul_smul]
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h := norm_Ad_exp_sub_le (X := aC S • Z) (by rw [hX]; exact hZ) W
  rw [hX] at h
  calc (a0 S)⁻¹ * ‖Ad (expU (Complex.I • (aC S • Z))) W - W‖ ≤ (a0 S)⁻¹ * (6 * (a0 S * ‖Z‖) * ‖W‖) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 ha.le)
    _ = 6 * ‖Z‖ * ‖W‖ := by field_simp

/-- **`‖𝐀_ν(y)‖ ⩽ 3‖𝓗‖_{∞,X₄}`** at the sites `y` of `X₀`. -/
theorem CubeFieldHyp.norm_A_le (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) (H : Form1 N (SequenceAverages.N0 S))
    (ν : Fin 4) {y : Site (SequenceAverages.N0 S)} (hy : y ∈ fineSet S X₀) :
    ‖cubeFieldA S Θ ζ H ν y‖ ≤ 3 * sup1On S X₄ H := by
  have hS1 : 0 ≤ sup1On S X₄ H := supOn_nonneg fun _ => norm_nonneg _
  by_cases hz : ζ y = 0
  · simp only [cubeFieldA, zetaField, hz, Complex.ofReal_zero, zero_smul]
    have : Ad (Θ y) (0 : Mat) = 0 := by simp [Ad]
    rw [this, norm_zero]; positivity
  · have hy4 : y ∈ fineSet S X₄ := hc.deep hy hz (by rw [RetainedUnit.dinf_self_zero]; exact Nat.zero_le _)
    have hy4' : y + unit _ ν ∈ fineSet S X₄ :=
      hc.deep hy hz ((CoreLean.dinf_add_unit y ν).trans (by have := Nat.one_le_pow n S.L S.Lpos; omega))
    have hb : ‖H ν y‖ ≤ sup1On S X₄ H :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X₄) q.1)
        (f := fun q => ‖H q.1 q.2‖) (a := (ν, y)) ⟨hy4, hy4'⟩
    have hz1 : |ζ y| ≤ 1 := by rw [abs_of_nonneg (hc.zrange y hy).1]; exact (hc.zrange y hy).2
    refine ((hc.adK y hy _).1).trans ?_
    show 3 * ‖((ζ y : ℝ) : ℂ) • H ν y‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have : |ζ y| * ‖H ν y‖ ≤ sup1On S X₄ H := (mul_le_of_le_one_left (norm_nonneg _) hz1).trans hb
    linarith only [this]

/-- **`a_n‖𝐀‖_{∞,X₀} ⩽ 3a_n‖𝓗‖_{∞,X₄}`.** -/
theorem CubeFieldHyp.sup_A (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) (H : Form1 N (SequenceAverages.N0 S)) :
    sup1On S X₀ (cubeFieldA S Θ ζ H) ≤ 3 * sup1On S X₄ H := by
  have hS1 : 0 ≤ sup1On S X₄ H := supOn_nonneg fun _ => norm_nonneg _
  exact (supOn_le_iff (by positivity)).2 fun q hq => hc.norm_A_le H q.1 hq.1

/-- **The first differences of `𝐀` at the trivial gauge field on `X₀`**: `0` where `ζ` vanishes at both ends, and
otherwise, the cell lying in `X₄`, `Ad_{Θ(x)}(∇_{𝐔,μ}(ζ𝓗)_ν)(x) − 𝖾(𝔥_μ(x), 𝐀_ν(x + e_μ))`. -/
theorem CubeFieldHyp.grad_A_cases (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) (H : Form1 N (SequenceAverages.N0 S))
    {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hP : PlaqIn (fineSet S X₀) μ ν x) :
    (ζ x = 0 ∧ ζ (x + unit _ μ) = 0 ∧
      Transports.gradU (aC S) (fun _ _ => 1) (cubeFieldA S Θ ζ H) (μ, ν) x = 0) ∨
    (PlaqIn (fineSet S X₄) μ ν x ∧
      Transports.gradU (aC S) (fun _ _ => 1) (cubeFieldA S Θ ζ H) (μ, ν) x =
        Ad (Θ x) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x) -
          (aC S)⁻¹ • (Ad (expU ((Complex.I * aC S) • h μ x)) (cubeFieldA S Θ ζ H ν (x + unit _ μ)) -
            cubeFieldA S Θ ζ H ν (x + unit _ μ))) := by
  by_cases hz : ζ x = 0 ∧ ζ (x + unit _ μ) = 0
  · left
    refine ⟨hz.1, hz.2, ?_⟩
    have h0 : ∀ y, ζ y = 0 → cubeFieldA S Θ ζ H ν y = 0 := fun y hy => by
      simp only [cubeFieldA, zetaField, hy, Complex.ofReal_zero, zero_smul]
      simp [Ad]
    simp only [Transports.gradU, Dfw, h0 x hz.1, h0 _ hz.2, Ad_one, sub_self, smul_zero]
  · right
    have hL1 : 1 ≤ S.L ^ n := Nat.one_le_pow n S.L S.Lpos
    -- a site of the cell where `ζ ≠ 0`
    have hcell : PlaqIn (fineSet S X₄) μ ν x := by
      have key : ∀ w, w ∈ fineSet S X₀ → ζ w ≠ 0 → Blocks.dinf w x ≤ 1 →
          PlaqIn (fineSet S X₄) μ ν x := fun w hw hzw hwx => by
        have hL3 : 3 ≤ 2 * S.L ^ n := by
          have h3 := hc.a0_le
          have ha := a0_pos S
          have e : sp S.L S.k n = (S.L : ℝ) ^ n * a0 S := by simp only [sp, a0]
          rw [e] at h3
          have : (3 : ℝ) ≤ (S.L : ℝ) ^ n := le_of_mul_le_mul_right (by linarith only [h3]) ha
          have : 3 ≤ S.L ^ n := by exact_mod_cast this
          omega
        have hd : ∀ y, Blocks.dinf y x ≤ 2 → Blocks.dinf y w ≤ 2 * S.L ^ n := fun y hy => by
          have t := Blocks.dinf_triangle y x w
          rw [Blocks.dinf_comm x w] at t
          omega
        have hμ := (CoreLean.dinf_add_unit x μ).trans (by norm_num : 1 ≤ 2)
        have hν := (CoreLean.dinf_add_unit x ν).trans (by norm_num : 1 ≤ 2)
        have hμν : Blocks.dinf (x + unit _ μ + unit _ ν) x ≤ 2 := by
          have t := Blocks.dinf_triangle (x + unit _ μ + unit _ ν) (x + unit _ μ) x
          have t1 := CoreLean.dinf_add_unit (x + unit _ μ) ν
          have t2 := CoreLean.dinf_add_unit x μ
          omega
        exact ⟨hc.deep hw hzw (hd x (by rw [RetainedUnit.dinf_self_zero]; exact Nat.zero_le _)),
          hc.deep hw hzw (hd _ hμ), hc.deep hw hzw (hd _ hν), hc.deep hw hzw (hd _ hμν)⟩
      by_cases hzx : ζ x = 0
      · have hzμ : ζ (x + unit _ μ) ≠ 0 := fun h' => hz ⟨hzx, h'⟩
        exact key _ hP.2.1 hzμ (CoreLean.dinf_add_unit x μ)
      · exact key x hP.1 hzx (by rw [RetainedUnit.dinf_self_zero]; exact Nat.zero_le _)
    refine ⟨hcell, ?_⟩
    have hb : x ∈ bondsOf (fineSet S X₀) μ := ⟨hP.1, hP.2.1⟩
    have hid := gauge_difference_identity U Θ (zetaField S ζ H) μ ν x (h μ x) (hc.gauge μ x hb)
    rw [hid]
    simp only [cubeFieldA]
    abel

/-- **`a₀‖𝔥_μ(x)‖ ⩽ 1/32`** at the bonds of `X₄`. -/
theorem CubeFieldHyp.a0_h_le (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) {μ : Fin 4} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ bondsOf (fineSet S X₄) μ) : a0 S * ‖h μ x‖ ≤ 1 / 32 := by
  have hb : ‖h μ x‖ ≤ sup1On S X₄ h :=
    le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X₄) q.1)
      (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) hx
  have hs := Lattices.sp_pos (k := S.k) S.Lpos n
  have h1 : sp S.L S.k n * ‖h μ x‖ ≤ 1 / 16 := (mul_le_mul_of_nonneg_left hb hs.le).trans hc.hsup
  have h2 : 3 * (a0 S * ‖h μ x‖) ≤ sp S.L S.k n * ‖h μ x‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc.a0_le (norm_nonneg _)
  linarith only [h1, h2]

/-- **`‖∇_{id}𝐀‖_{∞,X₀} ⩽ 3‖∇_𝐔(ζ𝓗)‖_{∞,X₄} + 18‖𝔥‖_{∞,X₄}‖𝓗‖_{∞,X₄}`.** -/
theorem CubeFieldHyp.grad_A (hc : CubeFieldHyp S n X₄ X₀ U Θ h ζ) (H : Form1 N (SequenceAverages.N0 S)) :
    supGradOn S X₀ (fun _ _ => 1) (cubeFieldA S Θ ζ H) ≤
      3 * supGradOn S X₄ U (zetaField S ζ H) + 18 * (sup1On S X₄ h * sup1On S X₄ H) := by
  have hS1 : 0 ≤ sup1On S X₄ H := supOn_nonneg fun _ => norm_nonneg _
  have hSh : 0 ≤ sup1On S X₄ h := supOn_nonneg fun _ => norm_nonneg _
  have hSG : 0 ≤ supGradOn S X₄ U (zetaField S ζ H) := supOn_nonneg fun _ => norm_nonneg _
  refine (supOn_le_iff (by positivity)).2 fun q hq => ?_
  obtain ⟨μ, ν, x⟩ := q
  show ‖Transports.gradU (aC S) (fun _ _ => 1) (cubeFieldA S Θ ζ H) (μ, ν) x‖ ≤ _
  rcases hc.grad_A_cases H hq with ⟨-, -, h0⟩ | ⟨hcell, heq⟩
  · rw [h0, norm_zero]; positivity
  · rw [heq]
    have hbx : x ∈ bondsOf (fineSet S X₄) μ := ⟨hcell.1, hcell.2.1⟩
    have hg : ‖Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x‖ ≤ supGradOn S X₄ U (zetaField S ζ H) :=
      le_supOn (P := fun q : Fin 4 × Fin 4 × Site (SequenceAverages.N0 S) => PlaqIn (fineSet S X₄) q.1 q.2.1 q.2.2)
        (f := fun q => ‖Transports.gradU (aC S) U (zetaField S ζ H) (q.1, q.2.1) q.2.2‖) (a := (μ, ν, x)) hcell
    have hhb : ‖h μ x‖ ≤ sup1On S X₄ h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S X₄) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := (μ, x)) hbx
    have hA := hc.norm_A_le H ν (hc.sub hcell.2.1)
    have k1 : ‖Ad (Θ x) (Transports.gradU (aC S) U (zetaField S ζ H) (μ, ν) x)‖ ≤
        3 * supGradOn S X₄ U (zetaField S ζ H) :=
      ((hc.adK x (hc.sub hcell.1) _).1).trans (by linarith only [hg])
    have k2 := norm_comm_le (S := S) (hc.a0_h_le hbx) (cubeFieldA S Θ ζ H ν (x + unit _ μ))
    have k2' : 6 * ‖h μ x‖ * ‖cubeFieldA S Θ ζ H ν (x + unit _ μ)‖ ≤ 18 * (sup1On S X₄ h * sup1On S X₄ H) := by
      have := mul_le_mul hhb hA (norm_nonneg _) hSh
      nlinarith only [this]
    exact (norm_sub_le _ _).trans (add_le_add k1 (k2.trans k2'))

end RetainedSmallField
end CoreLean

end
