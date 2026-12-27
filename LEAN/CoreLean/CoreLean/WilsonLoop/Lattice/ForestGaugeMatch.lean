module

public import CoreLean.WilsonLoop.Lattice.ForestGaugeMove

/-!
# Matching a field with another field on a forest

Two fields `V`, `P` with values in a group: exactly one gauge transformation of the points of a set
`A` makes `V` agree with `P` on the bonds of a forest which spans `A` and is rooted outside `A`.
With `P = 1` it is the transformation into the gauge of the forest (`forestGauge`).

## Main definitions

* `CoreLean.WilsonLoop.forestMatch A T V P`: this transformation.

## Main statements

* `CoreLean.WilsonLoop.forestMatch_smul_apply`: the transform of `V` equals `P` on the forest.
* `CoreLean.WilsonLoop.forestMatch_add_unit`: its recursion along the bonds of the forest.
* `CoreLean.WilsonLoop.eq_forestMatch`: it is the only one.
* `CoreLean.WilsonLoop.forestMatch_congr`: it reads the two fields on the forest only.
* `CoreLean.WilsonLoop.forestMatch_map`: it commutes with the homomorphisms of the group.
* `CoreLean.WilsonLoop.forestGauge_forestMatch_smul`: the transformation of the matched field into
  the gauge of another forest, in which it has the same representative as `V`.
* `CoreLean.WilsonLoop.forestMatch_mem`, `CoreLean.WilsonLoop.analyticAt_forestMatch`: its values
  are in every subgroup which contains those of the fields, and it is analytic in the two fields.

## References

* Core `def:chain-fields` (the representative `F^d` with `F^d = P` on `𝗀_Λ`), `lem:box-gauges`(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {n : ℕ} {K : Type*} [Group K] {A : Set (Site n)} {T T' : Set (Fin 4 × Site n)}
  {V V' P P' : Fin 4 → Site n → K}

/-- **The transformation which matches `V` with `P` on a forest** (Core `def:chain-fields`): the
gauge transformation `d` of the points of `A` with `V^d = P` on the bonds of `T`, if `T` is a forest
which spans `A` and is rooted outside `A`, and `1` otherwise. -/
def forestMatch (A : Set (Site n)) (T : Set (Fin 4 × Site n)) (V P : Fin 4 → Site n → K) :
    GaugeTransform K n :=
  (forestGauge A T P)⁻¹ * forestGauge A T V

/-- The matching transformation is a transformation of the points of `A`. -/
theorem forestMatch_mem_trivialOff : forestMatch A T V P ∈ GaugeTransform.trivialOff A :=
  mul_mem (inv_mem (forestGauge_mem_trivialOff P)) (forestGauge_mem_trivialOff V)

/-- **The transform of `V` equals `P` on the forest.** -/
theorem forestMatch_smul_apply (F : RootedForest A T) {b : Fin 4 × Site n} (hb : b ∈ T) :
    (forestMatch A T V P • V) b.1 b.2 = P b.1 b.2 := by
  have h : (forestGauge A T V • V) b.1 b.2 = (forestGauge A T P • P) b.1 b.2 := by
    rw [forestGauge_smul_apply_eq_one F V hb, forestGauge_smul_apply_eq_one F P hb]
  rw [forestMatch, mul_smul, GaugeTransform.smul_apply, h, ← GaugeTransform.smul_apply,
    inv_smul_smul]

/-- **The recursion of the matching transformation** along the bonds of the forest (Core
`def:chain-fields`): `d(y) = P(x,y)⁻¹ d(x) V(x,y)` for the ends `x`, `y = x + e_μ` of a bond. -/
theorem forestMatch_add_unit (F : RootedForest A T) {b : Fin 4 × Site n} (hb : b ∈ T) :
    forestMatch A T V P (b.2 + unit n b.1) =
      (P b.1 b.2)⁻¹ * forestMatch A T V P b.2 * V b.1 b.2 := by
  have h := forestMatch_smul_apply (V := V) (P := P) F hb
  rw [GaugeTransform.smul_apply] at h
  rw [← h]
  group

/-- **The transformation which matches two fields on a forest is the only one.** -/
theorem eq_forestMatch (F : RootedForest A T) {d : GaugeTransform K n}
    (hd : d ∈ GaugeTransform.trivialOff A) (h : ∀ b ∈ T, (d • V) b.1 b.2 = P b.1 b.2) :
    d = forestMatch A T V P := by
  rw [forestMatch, forestGauge_eq F, forestGauge_eq F, ← F.transform_congr h, F.transform_smul hd,
    mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- The matching transformation reads the two fields on the forest only. -/
theorem forestMatch_congr (F : RootedForest A T) (hV : ∀ b ∈ T, V b.1 b.2 = V' b.1 b.2)
    (hP : ∀ b ∈ T, P b.1 b.2 = P' b.1 b.2) : forestMatch A T V P = forestMatch A T V' P' := by
  rw [forestMatch, forestMatch, forestGauge_eq F, forestGauge_eq F, forestGauge_eq F,
    forestGauge_eq F, F.transform_congr hV, F.transform_congr hP]

/-- Fields which agree on the forest are matched by `1` (Core `def:chain-fields`: "`d = 1` at the
new background"). -/
theorem forestMatch_eq_one (F : RootedForest A T) (h : ∀ b ∈ T, V b.1 b.2 = P b.1 b.2) :
    forestMatch A T V P = 1 :=
  (eq_forestMatch F (one_mem _) fun b hb ↦ by rw [one_smul, h b hb]).symm

/-- The matching transformation commutes with the homomorphisms of the groups of the values
(`RootedForest.transform_map`). -/
theorem forestMatch_map {K' : Type*} [Group K'] (F : RootedForest A T) (f : K →* K') :
    forestMatch A T (fun μ x ↦ f (V μ x)) (fun μ x ↦ f (P μ x)) =
      GaugeTransform.map f (forestMatch A T V P) := by
  rw [forestMatch, forestMatch, forestGauge_eq F, forestGauge_eq F, forestGauge_eq F,
    forestGauge_eq F, F.transform_map, F.transform_map, map_mul, map_inv]

/-- **The transformation of the matched field into the gauge of a second forest** which spans the
same points is `h d⁻¹`, if that of the field is `h` (Core `def:chain-fields`). -/
theorem forestGauge_forestMatch_smul (F' : RootedForest A T') :
    forestGauge A T' (forestMatch A T V P • V) =
      forestGauge A T' V * (forestMatch A T V P)⁻¹ := by
  rw [forestGauge_eq F', forestGauge_eq F']
  exact F'.transform_smul forestMatch_mem_trivialOff

/-- **The matching transformation has its values in every subgroup which contains those of the two
fields on the forest** (`forestGauge_mem`). -/
theorem forestMatch_mem {S : Subgroup K} (hV : ∀ b ∈ T, V b.1 b.2 ∈ S) (hP : ∀ b ∈ T, P b.1 b.2 ∈ S)
    (x : Site n) : forestMatch A T V P x ∈ S :=
  mul_mem (inv_mem (forestGauge_mem hP x)) (forestGauge_mem hV x)

section Analytic

open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {e₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transformation into the gauge of a forest is an analytic function of the field on the bonds
of the forest (`RootedForest.analyticAt_transform`). -/
theorem analyticAt_forestGauge (F : RootedForest A T) {V : E → Config N n}
    (hV : ∀ b ∈ T, AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) (x : Site n) :
    AnalyticAt ℂ (fun e ↦ (forestGauge (K := GLN) A T (V e) x : Mat)) e₀ := by
  simp only [forestGauge_eq F]
  exact F.analyticAt_transform hV x

/-- The matching transformation is an analytic function of the two fields on the bonds of the
forest. -/
theorem analyticAt_forestMatch (F : RootedForest A T) {V P : E → Config N n}
    (hV : ∀ b ∈ T, AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀)
    (hP : ∀ b ∈ T, AnalyticAt ℂ (fun e ↦ (P e b.1 b.2 : Mat)) e₀) (x : Site n) :
    AnalyticAt ℂ (fun e ↦ (forestMatch (K := GLN) A T (V e) (P e) x : Mat)) e₀ :=
  (analyticAt_forestGauge F hP x).val_units_inv.fun_mul (analyticAt_forestGauge F hV x)

/-- The transform of an analytic family of fields by an analytic family of gauge transformations is
analytic at a bond. -/
theorem _root_.CoreLean.GaugeTransform.analyticAt_smul_apply {g : E → GaugeTransform GLN n}
    {V : E → Config N n} {b : Fin 4 × Site n} (hg : ∀ x, AnalyticAt ℂ (fun e ↦ (g e x : Mat)) e₀)
    (hV : AnalyticAt ℂ (fun e ↦ (V e b.1 b.2 : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ ((g e • V e) b.1 b.2 : Mat)) e₀ := by
  simp only [GaugeTransform.smul_apply, Units.val_mul]
  exact ((hg _).fun_mul hV).fun_mul (hg _).val_units_inv

end Analytic

end CoreLean.WilsonLoop
