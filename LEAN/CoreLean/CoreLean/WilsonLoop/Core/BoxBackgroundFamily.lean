module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.BoxWeightLocality
public import CoreLean.WilsonLoop.Core.FreeDataActionOnBonds
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz
public import CoreLean.WilsonLoop.Lattice.ForestGaugeMove

/-!
# The background of the box is a holomorphic function of the outer field

`prop:free-data`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) continues the critical
field of the box to complex outer fields: for `B'` on the outer bonds with values in `𝔤^c` there is
`B(B')` on `𝖻_Λ`, holomorphic in `B'`, such that `e^{iB(B')} e^{iB'} V^e` is critical for real `B'`.
The function vanishes on the bonds `𝗀_Λ`, which is a partial gauge.  The normalisation of the box
(`def:box-weight`, `prop:box-denominator`) uses the background `V^r_Λ` in the gauge of the tree
`G_r`, in which the field is determined by the outer field.  This file passes to that gauge: around
an outer field `V` the background is

  `V^r_Λ(e^{iB'} V) = e^{iB_r(B')} e^{iB'} V^r_Λ(V)`

with `B_r` holomorphic in `B'`, zero on `G_r`, and bounded by `C M⁷ ε₁` for `‖B'‖_∞ ≤ ε₁`
(`IsBoxBackgroundFamily`).  This is the first step of the extension of `prop:box-denominator` to
the pairs of `def:pair-space`: at a complex `B'` the right side is the continuation of `V^r_Λ`.

## The proof

`prop:free-data` is applied at the extension `V^e = V^r_Λ(V)` itself, whose plaquettes are at most
`B₈ M⁶ ε`.  As this field equals `1` on `G_r`, the transformation which puts the continued field
into the gauge of `G_r` is a product of the factors `e^{± iB(b)}`, `b ∈ G_r`, along a path of at
most `400 M` bonds, and `RootedForest.gaugedForm` is the exponent in this gauge.  At real `B'` it is
the exponent of `V^r_Λ`, which is the only element of the critical orbit equal to `1` on `G_r`.

## Main definitions

* `CoreLean.WilsonLoop.pairForm`: the form of the exponents on two sets of bonds;
  `toConfig_vary_vary`: two variations on disjoint sets of bonds are one move.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxBackgroundFamily`: `B_r` continues `V^r_Λ` to the complex
  outer fields around `V`.

## Main statements

* `CoreLean.WilsonLoop.gaugeTreeForestOfEqBox_height_lt`: the heights of `G_r` for a box with at
  most `ℓ` points on a side are less than `4ℓ`.
* `CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty.exists_isBoxBackgroundFamily`: the family
  from the conclusion of `prop:free-data` at an extension which equals `1` on `G_r`.
* `CoreLean.WilsonLoop.CubeTestParams.IsBoxBackgroundFamily.apply_zero`,
  `IsBoxBackgroundFamily.norm_le_mul_norm`: `B_r(0) = 0`, and `‖B_r(B')‖ ≤ (2β/ε₁) ‖B'‖`.
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants.freeDataProperty_vary`:
  `prop:free-data` at the outer fields `e^{iB'} V`, `B'` real and small.
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants.exists_isBoxBackgroundFamily`: the
  family for a pair of regions of `prop:free-data`.

## References

* Core, `prop:free-data`(iii), `def:box-background`(ii), (iii), `prop:box-general`(i),
  `prop:box-denominator` ("The extension").
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open GaugeGroup AverageHolo Complex

/-- **The heights of the gauge tree `G_r`** (Core, `def:box-background`(ii)): for a box with at most
`ℓ` points on a side they are less than `4ℓ`, being sums of four coordinates relative to the
root. -/
theorem gaugeTreeForestOfEqBox_height_lt {m : ℕ} [NeZero m] (h : LatticeSymm m)
    {Q : Finset (Site m)} {x₀ : Site m} {ℓv : Fin 4 → ℕ} (hℓ : ∀ μ, ℓv μ < m)
    (hQ : Q = Cubes.box x₀ ℓv) {ℓ : ℕ} (hℓ' : ∀ μ, ℓv μ ≤ ℓ) {x : Site m} (hx : x ∈ Q) :
    (gaugeTreeForestOfEqBox h hℓ hQ).height x < 4 * ℓ := by
  have hx' : h.site x ∈ Cubes.box
      (h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)))
      (ℓv ∘ h.perm.symm) := by
    rw [← h.image_site_box, h.site_mem_image_site, ← hQ]
    exact hx
  simp only [Cubes.mem_box, Cubes.mem_arc] at hx'
  calc (gaugeTreeForestOfEqBox h hℓ hQ).height x
      = ∑ μ, (h.site x μ -
          h.site (x₀ + fun μ ↦ if h.sign μ then 0 else ((ℓv μ - 1 : ℕ) : ZMod m)) μ).val := rfl
    _ < ∑ _μ : Fin 4, ℓ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun μ _ ↦
        (hx' μ).trans_le (hℓ' _)
    _ = 4 * ℓ := by simp

/-! ### Two variations as one move -/

section TwoVariations

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ} {T T' : Finset (Fin 4 × Site n)}

/-- **The form of the exponents on two sets of bonds**, extended by zero. -/
def pairForm (hG : G.LieInput) (T T' : Finset (Fin 4 × Site n)) :
    ((T → G.lieCSubmodule hG) × (T' → G.lieCSubmodule hG)) →L[ℂ] Form1 N n :=
  ContinuousLinearMap.pi fun μ ↦ ContinuousLinearMap.pi fun x ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 × Site n ↦ Mat) (μ, x)).comp
      ((extendLieC hG T).coprod (extendLieC hG T'))

theorem pairForm_apply (B : T → G.lieCSubmodule hG) (B' : T' → G.lieCSubmodule hG) (μ : Fin 4)
    (x : Site n) :
    pairForm hG T T' (B, B') μ x = extendLieC hG T B (μ, x) + extendLieC hG T' B' (μ, x) := rfl

/-- The form of two exponents with values in `𝔤^c` has values in `𝔤^c`. -/
theorem pairForm_mem_lieC (B : T → G.lieCSubmodule hG) (B' : T' → G.lieCSubmodule hG) (μ : Fin 4)
    (x : Site n) : pairForm hG T T' (B, B') μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).add_mem (extendLieC_mem_lieC B _) (extendLieC_mem_lieC B' _)

/-- On `T` the form is the first exponent. -/
theorem pairForm_apply_left (hTT' : Disjoint T' T) (B : T → G.lieCSubmodule hG)
    (B' : T' → G.lieCSubmodule hG) {b : Fin 4 × Site n} (hb : b ∈ T) :
    pairForm hG T T' (B, B') b.1 b.2 = B ⟨b, hb⟩ := by
  rw [pairForm_apply, extendLieC_apply_of_mem B hb,
    extendLieC_apply_of_notMem B' (Finset.disjoint_right.1 hTT' hb), add_zero]

/-- On `T'` the form is the second exponent. -/
theorem pairForm_apply_right (hTT' : Disjoint T' T) (B : T → G.lieCSubmodule hG)
    (B' : T' → G.lieCSubmodule hG) {b : Fin 4 × Site n} (hb : b ∈ T') :
    pairForm hG T T' (B, B') b.1 b.2 = B' ⟨b, hb⟩ := by
  rw [pairForm_apply, extendLieC_apply_of_mem B' hb,
    extendLieC_apply_of_notMem B (Finset.disjoint_left.1 hTT' hb), zero_add]

/-- Off `T` and `T'` the form is zero. -/
theorem pairForm_apply_of_notMem (B : T → G.lieCSubmodule hG) (B' : T' → G.lieCSubmodule hG)
    {b : Fin 4 × Site n} (hb : b ∉ T) (hb' : b ∉ T') : pairForm hG T T' (B, B') b.1 b.2 = 0 := by
  rw [pairForm_apply, extendLieC_apply_of_notMem B hb, extendLieC_apply_of_notMem B' hb', add_zero]

/-- The extension by zero of a field with values in `𝔤` has values in `𝔤`. -/
theorem extendLieC_mem_lie {B : T → G.lieCSubmodule hG} (hB : ∀ c, (B c : Mat) ∈ G.lie)
    (b : Fin 4 × Site n) : extendLieC hG T B b ∈ G.lie := by
  by_cases hb : b ∈ T
  · rw [extendLieC_apply_of_mem B hb]
    exact hB _
  · rw [extendLieC_apply_of_notMem B hb]
    exact G.zero_mem_lie

/-- The form of two exponents with values in `𝔤` has values in `𝔤`. -/
theorem pairForm_mem_lie {B : T → G.lieCSubmodule hG} {B' : T' → G.lieCSubmodule hG}
    (hB : ∀ c, (B c : Mat) ∈ G.lie) (hB' : ∀ c, (B' c : Mat) ∈ G.lie) (μ : Fin 4) (x : Site n) :
    pairForm hG T T' (B, B') μ x ∈ G.lie :=
  hG.add_mem _ (extendLieC_mem_lie hB _) _ (extendLieC_mem_lie hB' _)

/-- On disjoint sets of bonds the form of two exponents is bounded by their common bound. -/
theorem norm_pairForm_apply_le (hTT' : Disjoint T' T) {B : T → G.lieCSubmodule hG}
    {B' : T' → G.lieCSubmodule hG} {a : ℝ} (ha : 0 ≤ a) (hB : ∀ c, ‖(B c : Mat)‖ ≤ a)
    (hB' : ∀ c, ‖(B' c : Mat)‖ ≤ a) (μ : Fin 4) (x : Site n) :
    ‖pairForm hG T T' (B, B') μ x‖ ≤ a := by
  by_cases h : (μ, x) ∈ T
  · exact (congrArg norm (pairForm_apply_left hTT' B B' h)).trans_le (hB _)
  by_cases h' : (μ, x) ∈ T'
  · exact (congrArg norm (pairForm_apply_right hTT' B B' h')).trans_le (hB' _)
  · exact (congrArg norm (pairForm_apply_of_notMem B B' h h')).trans_le (norm_zero.trans_le ha)

/-- **Two variations on disjoint sets of bonds are one move**: `e^{iB} e^{iB'} V` for `B` on `T` and
`B'` on `T'` with values in `𝔤`. -/
theorem toConfig_vary_vary (hTT' : Disjoint T' T) (B : T → G.lie) (B' : T' → G.lie)
    (V : GField G n) :
    (GField.vary T B 1 (GField.vary T' B' 1 V)).toConfig = moveC V.toConfig
      (pairForm hG T T' (fun c ↦ ⟨B c, lie_subset_lieC (B c).2⟩,
        fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩)) := by
  funext μ x
  rw [moveC, GField.toConfig]
  by_cases h : (μ, x) ∈ T
  · have h' : (μ, x) ∉ T' := Finset.disjoint_right.1 hTT' h
    rw [pairForm_apply_left hTT' _ _ (b := (μ, x)) h, GField.vary_of_mem _ _ _ h,
      GField.vary_of_notMem _ _ _ h']
    simp [GField.toConfig]
  rw [GField.vary_of_notMem _ _ _ h]
  by_cases h' : (μ, x) ∈ T'
  · rw [pairForm_apply_right hTT' _ _ (b := (μ, x)) h', GField.vary_of_mem _ _ _ h']
    simp [GField.toConfig]
  · rw [pairForm_apply_of_notMem _ _ (b := (μ, x)) h h', GField.vary_of_notMem _ _ _ h']
    simp [GField.toConfig]

/-- The variation `e^{i0} V` is `V`. -/
theorem vary_const_zero (V : GField G n) (t : ℝ) :
    GField.vary T (fun _ ↦ ⟨0, G.zero_mem_lie⟩) t V = V := by
  funext μ x
  by_cases hb : (μ, x) ∈ T
  · rw [GField.vary_of_mem _ _ _ hb]
    exact mul_eq_right.2 (Subtype.ext (by simp))
  · rw [GField.vary_of_notMem _ _ _ hb]

end TwoVariations

/-! ### The family -/

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The continuation of the background of the box to complex outer fields** (Core,
`prop:free-data`(iii) in the gauge of `def:box-background`(iii); `prop:box-denominator`, "The
extension"): `B_r` is a function of the fields `B'` on the outer bonds with values in `𝔤^c` and
`‖B'‖_∞ ≤ ε₁`, with values in the fields on `𝖻_Λ` with values in `𝔤^c`, which is holomorphic, zero
on the tree `G_r` and at most `β`, and for real `B'`

  `V^r_Λ(e^{iB'} V) = e^{iB_r(B')} e^{iB'} V^r_Λ(V)`, with `B_r(B')` real. -/
structure IsBoxBackgroundFamily (h : LatticeSymm (C.cellNum n)) (V : GField G (C.cellNum n))
    (ε₁ β : ℝ) (Br : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
      C.bondsMeeting n hn Λ → lieCSubmodule P.hG) : Prop where
  differentiableOn : DifferentiableOn ℂ Br (Metric.closedBall 0 ε₁)
  eq_zero_of_mem_gaugeTree : ∀ B', ‖B'‖ ≤ ε₁ → ∀ c : C.bondsMeeting n hn Λ,
    c.1 ∈ gaugeTree h ((C.cells n hn).pointsIn Λ) → Br B' c = 0
  norm_le : ∀ B', ‖B'‖ ≤ ε₁ → ‖Br B'‖ ≤ β
  /-- The background is defined at the real outer fields near `V`. -/
  hasBoxBackground : ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε₁) →
    P.HasBoxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 V)
  boxBackground_eq : ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε₁) →
    ∃ B : C.bondsMeeting n hn Λ → G.lie,
      (∀ c, (B c : Mat) = Br (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) c) ∧
      P.boxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 V) =
        GField.vary _ B 1 (GField.vary _ B' 1 (P.boxBackground 𝔱 n hn Z Λ s h V))

variable {P 𝔱 n hn Z Λ s} {h : LatticeSymm (C.cellNum n)} {V : GField G (C.cellNum n)}

namespace IsBoxBackgroundFamily

variable {ε₁ β β' : ℝ} {Br : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
  C.bondsMeeting n hn Λ → lieCSubmodule P.hG}

/-- The bound may be increased. -/
theorem mono (H : P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁ β Br) (hβ : β ≤ β') :
    P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁ β' Br :=
  { H with norm_le := fun B' hB' ↦ (H.norm_le B' hB').trans hβ }

/-- **`B_r(0) = 0`**. -/
theorem apply_zero (H : P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁ β Br) (hε₁ : 0 ≤ ε₁)
    (hβ : β < Real.log 2) : Br 0 = 0 := by
  obtain ⟨B, hB, hE⟩ := H.boxBackground_eq (fun _ ↦ ⟨0, G.zero_mem_lie⟩) fun _ ↦ by simpa
  rw [vary_const_zero, vary_const_zero] at hE
  funext c
  refine Subtype.ext ((hB c).symm.trans ?_)
  have hc := congrFun (congrFun hE c.1.1) c.1.2
  rw [GField.vary_of_mem _ _ _ c.2, eq_comm, mul_eq_right] at hc
  have hexp : NormedSpace.exp (I • (B c : Mat)) = 1 := by
    simpa using congrArg (fun g : G.carrier ↦ ((g : GLN) : Mat)) hc
  have hn : ‖I • (B c : Mat)‖ < Real.log 2 := by
    rw [norm_smul, norm_I, one_mul, hB c]
    exact ((norm_le_pi_norm (Br 0) c).trans (H.norm_le 0 (by simpa))).trans_lt hβ
  have := LogM_exp hn
  rw [hexp, LogM_one] at this
  simpa using this.symm

/-- **`B_r` is at most linear**: `‖B_r(B')‖_∞ ≤ (2β/ε₁) ‖B'‖_∞`, by the lemma of Schwarz. -/
theorem norm_le_mul_norm (H : P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁ β Br) (hε₁ : 0 < ε₁)
    (hβ : β < Real.log 2) {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : ‖B'‖ ≤ ε₁) :
    ‖Br B'‖ ≤ 2 * β / ε₁ * ‖B'‖ := by
  have := Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le (c := 0) (z := B') (M := β)
    (H.differentiableOn.mono Metric.ball_subset_closedBall) hε₁
    (fun w hw ↦ H.norm_le w (mem_ball_zero_iff.1 hw).le) (mem_closedBall_zero_iff.2 hB')
    (H.norm_le _ hB')
  rwa [H.apply_zero hε₁.le hβ, sub_zero, sub_zero] at this

end IsBoxBackgroundFamily

/-- **The continuation of `V^r_Λ` from that of `prop:free-data`(iii)** (Core, `prop:free-data`(iii),
the remark after `def:box-background`): if the conclusion of `prop:free-data` holds at the extension
`V^e = V^r_Λ(V)` with the smallness `ε₁`, the critical orbit exists at the outer fields `e^{iB'} V`,
`‖B'‖_∞ ≤ ε₁`, and the points of `T^{(n)}` in `Λ` form a box shorter than the torus with at most
`ℓ` points on a side, then `V^r_Λ` has a continuation `B_r` with the bound
`2 (8ℓ + 1) B₈ M⁶ ε₁`. -/
theorem FreeDataProperty.exists_isBoxBackgroundFamily {ε₁ B₈ : ℝ}
    (H : P.FreeDataProperty 𝔱 n hn Z Λ V (P.boxBackground 𝔱 n hn Z Λ s h V) ε₁ s B₈)
    (hB₈ : 1 ≤ B₈) (hε₁ : 0 ≤ ε₁) {x₀ : Site (C.cellNum n)} {ℓv : Fin 4 → ℕ} {ℓ : ℕ}
    (hℓ : ∀ μ, ℓv μ < C.cellNum n) (hℓ' : ∀ μ, ℓv μ ≤ ℓ)
    (hbox : (C.cells n hn).pointsIn Λ = Cubes.box x₀ ℓv)
    (hsmall : 512 * (8 * ℓ + 1) * (B₈ * (C.M : ℝ) ^ 6 * ε₁) ≤ 1)
    (hO : ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε₁) →
      P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s (GField.vary _ B' 1 V)) :
    ∃ Br, P.IsBoxBackgroundFamily 𝔱 n hn Z Λ s h V ε₁
      (2 * (8 * ℓ + 1) * (B₈ * (C.M : ℝ) ^ 6 * ε₁)) Br := by
  obtain ⟨Bf, hd, -, hBf, hreal⟩ := H.holomorphic
  set W := P.boxBackground 𝔱 n hn Z Λ s h V
  set a := B₈ * (C.M : ℝ) ^ 6 * ε₁ with ha_def
  set F := gaugeTreeForestOfEqBox h hℓ hbox
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hεa : ε₁ ≤ a := le_mul_of_one_le_left hε₁ (one_le_mul_of_one_le_of_one_le hB₈ hM)
  have ha₀ : 0 ≤ a := hε₁.trans hεa
  have ha₂ : a < Real.log 2 := by
    have : 0 ≤ (ℓ : ℝ) * a := by positivity
    linarith [Real.log_two_gt_d9]
  have hW : ∀ b ∈ (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n))),
      W.toConfig b.1 b.2 = 1 := fun b hb ↦ congrArg Subtype.val
    ((boxBackground_spec (H.orbit.hasBoxBackground_of_eq_box hℓ hbox)).2 b hb)
  have hWG : ∀ μ x, W.toConfig μ x ∈ G.carrier := fun μ x ↦ (W μ x).2
  have hD : ∀ x ∈ ((C.cells n hn).pointsIn Λ : Set (C.cells n hn).Idx), F.height x < 4 * ℓ :=
    fun x hx ↦ gaugeTreeForestOfEqBox_height_lt h hℓ hbox hℓ' hx
  have hsm : 512 * (2 * ((4 * ℓ : ℕ) : ℝ) + 1) * a ≤ 1 := by
    push_cast
    linarith
  have hdisj := Scales.disjoint_outerBonds_bondsMeeting (S := C.toScales) (n := n) (hn := hn) Z Λ
  set X : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) → Form1 N (C.cellNum n) := fun B' ↦
    pairForm P.hG (C.bondsMeeting n hn Λ) (C.outerBonds n hn Z Λ) (Bf B', B')
  have hXC : ∀ B' μ x, X B' μ x ∈ G.lieC := fun B' ↦ pairForm_mem_lieC _ _
  have hXn : ∀ B', ‖B'‖ ≤ ε₁ → ∀ μ x, ‖X B' μ x‖ ≤ a := fun B' hB' ↦
    norm_pairForm_apply_le hdisj ha₀ (fun c ↦ (norm_le_pi_norm (Bf B') c).trans (hBf B' hB'))
      fun c ↦ (norm_le_pi_norm B' c).trans (hB'.trans hεa)
  have hXd : DifferentiableOn ℂ X (Metric.closedBall 0 ε₁) :=
    (pairForm P.hG _ _).differentiable.comp_differentiableOn (hd.prodMk differentiableOn_id)
  let R : Form1 N (C.cellNum n) →L[ℂ] (C.bondsMeeting n hn Λ → Mat) :=
    ContinuousLinearMap.pi fun c ↦ (ContinuousLinearMap.proj (R := ℂ) c.1.2).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site (C.cellNum n) → Mat) c.1.1)
  have hBr : ∀ B', ‖B'‖ ≤ ε₁ → ∀ c, ((RetainedSmallField.projL P.hG
      (R (F.gaugedForm W.toConfig (X B'))) c : lieCSubmodule P.hG) : Mat) =
        F.gaugedForm W.toConfig (X B') c.1.1 c.1.2 := fun B' hB' c ↦
    RetainedSmallField.lieCProj_coe P.hG
      (F.gaugedForm_mem_lieC P.hG hWG hW hD (hXC B') (hXn B' hB') hsm _ _)
  refine ⟨fun B' ↦ RetainedSmallField.projL P.hG (R (F.gaugedForm W.toConfig (X B'))), ?_, ?_, ?_,
    fun B' hB' ↦ (hO B' hB').hasBoxBackground_of_eq_box hℓ hbox, ?_⟩
  · refine ((RetainedSmallField.projL P.hG).comp R).differentiable.comp_differentiableOn ?_
    intro B' hB'
    have hB'n := mem_closedBall_zero_iff.1 hB'
    have hg : DifferentiableAt ℂ (F.gaugedForm W.toConfig) (X B') :=
      differentiableAt_pi.2 fun μ ↦ differentiableAt_pi.2 fun x ↦
        (F.analyticAt_gaugedForm P.hG hWG hW hD (hXC B') (hXn B' hB'n) hsm (Y := id) (z := X B')
          (fun μ x ↦ ((ContinuousLinearMap.proj (R := ℂ) x).comp (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin 4 ↦ Site (C.cellNum n) → Mat) μ)).analyticAt _) rfl μ
              x).differentiableAt
    exact hg.comp_differentiableWithinAt B' (hXd B' hB')
  · intro B' hB' c hc
    refine Subtype.ext ((hBr B' hB' c).trans ?_)
    exact F.gaugedForm_eq_zero hW hc
  · intro B' hB'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦ ?_
    refine (congrArg norm (hBr B' hB' c)).trans_le ((F.norm_gaugedForm_le P.hG hWG hW hD (hXC B')
      (hXn B' hB') hsm _ _).trans (le_of_eq ?_))
    push_cast
    ring
  · intro B' hB'
    have hB'n : ‖(fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩ :
        C.outerBonds n hn Z Λ → lieCSubmodule P.hG)‖ ≤ ε₁ :=
      (pi_norm_le_iff_of_nonneg hε₁).2 hB'
    obtain ⟨B, hB, hmem⟩ := hreal B' hB'
    set A : C.outerBonds n hn Z Λ → lieCSubmodule P.hG :=
      fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩
    have hBA : (fun c ↦ ⟨B c, lie_subset_lieC (B c).2⟩ :
        C.bondsMeeting n hn Λ → lieCSubmodule P.hG) = Bf A := funext fun c ↦ Subtype.ext (hB c)
    set Y := GField.vary _ B 1 (GField.vary _ B' 1 W)
    have hY : Y.toConfig = moveC W.toConfig (X A) := by
      rw [toConfig_vary_vary (hG := P.hG) hdisj B B' W, hBA]
    have hXr : ∀ μ x, X A μ x ∈ G.lie :=
      pairForm_mem_lie (fun c ↦ hB c ▸ (B c).2) fun c ↦ (B' c).2
    have hgauge : ∀ μ x, F.gaugedForm W.toConfig (X A) μ x ∈ G.lie :=
      F.gaugedForm_mem_lie P.hG hWG hW hD (hXC A) (hXn A hB'n) hsm hXr
    refine ⟨fun c ↦ ⟨_, hgauge c.1.1 c.1.2⟩, fun c ↦ (hBr A hB'n c).symm, ?_⟩
    have hbg : P.boxBackground 𝔱 n hn Z Λ s h (GField.vary _ B' 1 V) = F.transform Y • Y := by
      refine boxBackground_eq_of_mem ((hO B' hB').hasBoxBackground_of_eq_box hℓ hbox)
        ⟨?_, fun b hb ↦ F.smul_transform_apply_eq_one Y hb⟩
      obtain ⟨W', hW'⟩ := hO B' hB'
      rw [hW'] at hmem ⊢
      obtain ⟨u, hu, hu'⟩ := Scales.mem_boxOrbit_iff.1 hmem
      exact Scales.mem_boxOrbit_iff.2 ⟨F.transform Y * u,
        mul_mem (F.transform_mem_trivialOff Y) hu, by rw [mul_smul, hu']⟩
    rw [hbg]
    refine GField.toConfig_injective ?_
    have hmap : GaugeTransform.map G.carrier.subtype (F.transform Y) =
        F.transform Y.toConfig := (F.transform_map G.carrier.subtype Y).symm
    rw [GField.toConfig_smul, hmap, hY,
      ← F.moveC_gaugedForm P.hG hWG hW hD (hXC A) (hXn A hB'n) hsm,
      toConfig_vary_vary (hG := P.hG) hdisj]
    congr 1
    funext μ x
    by_cases hb : (μ, x) ∈ C.bondsMeeting n hn Λ
    · exact (pairForm_apply_left (b := (μ, x)) hdisj
        (fun c ↦ ⟨_, lie_subset_lieC (hgauge c.1.1 c.1.2)⟩) _ hb).symm
    obtain ⟨hx, hx'⟩ := Scales.notMem_pointsIn_of_notMem_bondsMeeting hb
    rw [F.gaugedForm_of_notMem hx hx' ((hXn A hB'n μ x).trans_lt ha₂)]
    by_cases hb' : (μ, x) ∈ C.outerBonds n hn Z Λ
    · exact (pairForm_apply_right hdisj _ _ (b := (μ, x)) hb').trans
        (pairForm_apply_right hdisj _ _ (b := (μ, x)) hb').symm
    · exact (pairForm_apply_of_notMem _ _ (b := (μ, x)) hb hb').trans
        (pairForm_apply_of_notMem _ _ (b := (μ, x)) hb hb').symm

end CubeTestParams

/-! ### The family for the regions of `prop:free-data` -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The conclusion of `prop:free-data` at the real outer fields near `V`** (Core,
`prop:free-data`; used in `prop:box-denominator`, "The extension"): let `W` extend `V`, with
plaquettes in `Z` at most `ε₁`.  A real move `e^{iB'}`, `‖B'‖_∞ ≤ ε₁`, of the field on the outer
bonds costs at most `4 ε₁` on a plaquette, so that the proposition holds at `e^{iB'} V` with the
extension `e^{iB'} W`, whose plaquettes are at most `5 ε₁`. -/
theorem MinimiserConstants.IsFreeDataConstants.freeDataProperty_vary {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {C : CubeSystem} (hL : C.L = L)
    (heMc : eMc ≤ C.mT) (hM₂ : eMc ≤ C.eM₂) (𝔱 : TransportRule G C.toScales) {n : ℕ} (hn : n ≤ C.k)
    (hn₁ : 1 ≤ n) {Z Λ : Finset (Site C.size)} (hR : C.IsFreeDataRegion n hn Z Λ)
    {V W : GField G (C.cellNum n)} {ε₁ : ℝ}
    (hW : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V) (hWp : C.PlaqSmallOn n hn Z ε₁ W)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * (5 * ε₁) ≤ c₉) (h5 : (C.M : ℝ) ^ 5 * C.R n * (5 * ε₁) ≤ c₉)
    {B' : C.outerBonds n hn Z Λ → G.lie} (hB' : ∀ c, ‖(B' c : Matrix (Fin N) (Fin N) ℂ)‖ ≤ ε₁) :
    (K.cubeTestParams hr hG C eMc heMc).FreeDataProperty 𝔱 n hn Z Λ (GField.vary _ B' 1 V)
      (GField.vary _ B' 1 W) (5 * ε₁) (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₈ := by
  have hε₁ := hR.plaqSmallOn_nonneg hWp
  refine hc.property C hL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR _ _ _ (fun b hb ↦ ?_) ?_ h16 h5
  · by_cases hb' : b ∈ C.outerBonds n hn Z Λ
    · rw [GField.vary_of_mem _ _ _ hb', GField.vary_of_mem _ _ _ hb', hW b hb]
    · rw [GField.vary_of_notMem _ _ _ hb', GField.vary_of_notMem _ _ _ hb', hW b hb]
  · rw [show 5 * ε₁ = ε₁ + 4 * ε₁ by ring]
    refine hWp.of_expU (B := fun b ↦ GaugeGroup.extendLieC hG (C.outerBonds n hn Z Λ)
      (fun c ↦ ⟨B' c, GaugeGroup.lie_subset_lieC (B' c).2⟩) b)
      ⟨extendLieC_mem_lie fun c ↦ (B' c).2, ?_⟩ fun b ↦ ?_
    · exact (GaugeGroup.norm_extendLieC_le _).trans ((pi_norm_le_iff_of_nonneg hε₁).2 hB')
    · by_cases hb : b ∈ C.outerBonds n hn Z Λ
      · rw [GField.vary_of_mem _ _ _ hb, GaugeGroup.extendLieC_apply_of_mem _ hb]
        simp
      · rw [GField.vary_of_notMem _ _ _ hb, GaugeGroup.extendLieC_apply_of_notMem _ hb]
        simp

/-- **The background `V^r_Λ` is a holomorphic function of the outer field** (Core,
`prop:free-data`(iii) with `def:box-background`(iii); the step of `prop:box-denominator`, "The
extension", for the background).  Let `c₉`, `B₈` be the numbers of `prop:free-data`, `Z ⊃ Λ` a pair
of its regions, and `V` an outer field with an extension whose plaquettes in `Z` are at most `ε`.
For every `ε₁ ≥ B₈ M⁶ ε` with `5 B₈ M^{16} ε₁ ≤ c₉`, `5 M⁵ R_n ε₁ ≤ c₉` and
`512 · 801 B₈ M⁷ ε₁ ≤ 1` there is a continuation `B_r` of `V^r_Λ` to the complex fields
`‖B'‖_∞ ≤ ε₁` on the outer bonds, with `‖B_r‖_∞ ≤ 1602 B₈ M⁷ ε₁`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_isBoxBackgroundFamily {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {c₉ B₈ : ℝ}
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) {C : CubeSystem} (hL : C.L = L)
    (heMc : eMc ≤ C.mT) (hM₂ : eMc ≤ C.eM₂) (𝔱 : TransportRule G C.toScales) {n : ℕ} (hn : n ≤ C.k)
    (hn₁ : 1 ≤ n) {Z Λ : Finset (Site C.size)} (hR : C.IsFreeDataRegion n hn Z Λ)
    {V Ve : GField G (C.cellNum n)} {ε ε₁ : ℝ}
    (hVe : Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V) (hV : C.PlaqSmallOn n hn Z ε Ve)
    (hεε₁ : B₈ * (C.M : ℝ) ^ 6 * ε ≤ ε₁) (h16 : B₈ * (C.M : ℝ) ^ 16 * (5 * ε₁) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (5 * ε₁) ≤ c₉)
    (h7 : 512 * 801 * (B₈ * (C.M : ℝ) ^ 7 * ε₁) ≤ 1) (h : LatticeSymm (C.cellNum n)) :
    ∃ Br, (K.cubeTestParams hr hG C eMc heMc).IsBoxBackgroundFamily 𝔱 n hn Z Λ
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) h V ε₁ (1602 * (B₈ * (C.M : ℝ) ^ 7 * ε₁)) Br := by
  have hB₈ := hc.one_le
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hε : 0 ≤ ε := hR.plaqSmallOn_nonneg hV
  have hε' : ε ≤ ε₁ := (le_mul_of_one_le_left hε
    (one_le_mul_of_one_le_of_one_le hB₈ (one_le_pow₀ hM))).trans hεε₁
  have hε₁ : 0 ≤ ε₁ := hε.trans hε'
  obtain ⟨x₀, ℓv, hℓ, hℓ100, hbox⟩ := hR.exists_pointsIn_eq_box_le
  -- `prop:free-data` at an extension with plaquettes at most `t ≤ 5 ε₁`
  have key : ∀ (V Ve : GField G (C.cellNum n)) (t : ℝ), t ≤ 5 * ε₁ →
      Ve ∈ GField.extensions (C.bondsMeeting n hn Λ) V → C.PlaqSmallOn n hn Z t Ve →
      (K.cubeTestParams hr hG C eMc heMc).FreeDataProperty 𝔱 n hn Z Λ V Ve t
        (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₈ := fun V Ve t ht hVe hV ↦
    hc.property C hL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR V Ve t hVe hV ((by gcongr : _ ≤ _).trans h16)
      ((by gcongr : _ ≤ _).trans h5)
  have H₀ := key V Ve ε (by linarith) hVe hV
  have hbg := CubeTestParams.boxBackground_spec
    (H₀.orbit.hasBoxBackground_of_eq_box (h := h) hℓ hbox)
  set W := (K.cubeTestParams hr hG C eMc heMc).boxBackground 𝔱 n hn Z Λ
    (c₉ * (C.M : ℝ)⁻¹ ^ 10) h V
  have hWp : C.PlaqSmallOn n hn Z ε₁ W := fun p hp ↦ (H₀.plaqSmallOn W hbg.1 p hp).trans hεε₁
  have hWe : W ∈ GField.extensions (C.bondsMeeting n hn Λ) V := hbg.1.1.1
  have ha₀ : 0 ≤ B₈ * (C.M : ℝ) ^ 6 * ε₁ := by positivity
  have h801 : 8 * ((100 * C.M : ℕ) : ℝ) + 1 ≤ 801 * C.M := by
    push_cast
    linarith
  obtain ⟨Br, hBr⟩ := (key V W ε₁ (by linarith) hWe hWp).exists_isBoxBackgroundFamily hB₈ hε₁ hℓ
    hℓ100 hbox (le_trans (by
      calc 512 * (8 * ((100 * C.M : ℕ) : ℝ) + 1) * (B₈ * (C.M : ℝ) ^ 6 * ε₁)
          ≤ 512 * (801 * C.M) * (B₈ * (C.M : ℝ) ^ 6 * ε₁) := by gcongr
        _ = 512 * 801 * (B₈ * (C.M : ℝ) ^ 7 * ε₁) := by ring) h7) fun B' hB' ↦
    (hc.freeDataProperty_vary hL heMc hM₂ 𝔱 hn hn₁ hR hWe hWp h16 h5 hB').orbit
  refine ⟨Br, hBr.mono ?_⟩
  calc 2 * (8 * ((100 * C.M : ℕ) : ℝ) + 1) * (B₈ * (C.M : ℝ) ^ 6 * ε₁)
      ≤ 2 * (801 * C.M) * (B₈ * (C.M : ℝ) ^ 6 * ε₁) := by gcongr
    _ = 1602 * (B₈ * (C.M : ℝ) ^ 7 * ε₁) := by ring

end WilsonLoop

end CoreLean
