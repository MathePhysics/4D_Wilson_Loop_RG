module

public import CoreLean.GWG1
public import CoreLean.KindsBlockNorm
public import CoreLean.WalkGRemainder
public import CoreLean.Projection

@[expose] public section

/-! # Pointwise operators between `0`-forms and `1`-forms for `lem:g-walks`

The component maps `ι_μ` (a `0`-form as the `μ`-th component of a `1`-form) and `pr_ν` (the `ν`-th component), and the
projections `π` onto `𝔤^c` on `0`-forms and on `1`-forms, with their block bounds for sources
(`‖ι_μg‖ = ‖g‖`, `‖pr_νJ‖ ≤ ‖J‖`, `‖πg‖ ≤ √N‖g‖`), their commutation with the restrictions and with the action of
`G^c`, and the families composed with them (`GWG1`).
* `iotaL`, `prL`, `piL`, `piL1`; `iota_blk`, `pr_blk`, `pi_blk`, `pi1_blk`, `*_rest`, `*_act`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkLocal SequenceOperators

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`ι_μ`**: a `0`-form as the `μ`-th component of a `1`-form. -/
def iotaL (S : SeqDom) (N : ℕ) (μ : Fin 4) :
    (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun g ν => if ν = μ then g else 0
      map_add' := fun g g' => by funext ν; by_cases h : ν = μ <;> simp [h]
      map_smul' := fun c g => by funext ν; by_cases h : ν = μ <;> simp [h] }

/-- **`pr_ν`**: the `ν`-th component of a `1`-form. -/
def prL (S : SeqDom) (N : ℕ) (ν : Fin 4) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap (LinearMap.proj ν)

omit [NeZero N] in
lemma iotaL_apply (μ : Fin 4) (g : Fine → Mat) (ν : Fin 4) (x : Fine) :
    iotaL S N μ g ν x = if ν = μ then g x else 0 := by
  change (if ν = μ then g else 0) x = _
  split_ifs <;> rfl

omit [NeZero N] in
lemma prL_apply (ν : Fin 4) (J : Forms) : prL S N ν J = J ν := rfl

omit [NeZero N] in
/-- The sup norm of the vector of the components of `ι_μg` at a site. -/
lemma norm_iota (μ : Fin 4) (g : Fine → Mat) (x : Fine) :
    ‖fun i => iotaL S N μ g i x‖ = ‖g x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_) ?_
  · rw [iotaL_apply]
    split_ifs
    · exact le_rfl
    · simp
  · have h := norm_le_pi_norm (fun i => iotaL S N μ g i x) μ
    rwa [iotaL_apply, ite_eq_left rfl] at h

omit [NeZero N] in
lemma norm_unit (X : Mat) : ‖fun _ : Unit => X‖ = ‖X‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ => le_rfl) (norm_le_pi_norm (fun _ : Unit => X) ())

omit [NeZero N] in
lemma norm_le_supSet {ι : Type*} [Fintype ι] (F : ι → Fine → Mat) {X : Set Fine} {x : Fine} (hx : x ∈ X) :
    ‖fun i => F i x‖ ≤ supSet F X :=
  le_csSup ((Set.finite_range fun x : Fine => ‖fun i => F i x‖).subset (by
    rintro t ⟨x, -, rfl⟩; exact ⟨x, rfl⟩)).bddAbove ⟨x, hx, rfl⟩

omit [NeZero N] in
lemma supSet_comp_le {ι ι' : Type*} [Fintype ι] [Fintype ι'] (F : ι → Fine → Mat) (F' : ι' → Fine → Mat)
    (X : Set Fine) {c : ℝ} (hc : 0 ≤ c) (h : ∀ x ∈ X, ‖fun i => F' i x‖ ≤ c * ‖fun i => F i x‖) :
    supSet F' X ≤ c * supSet F X := by
  have h0 : 0 ≤ supSet F X := Real.sSup_nonneg (by rintro t ⟨x, -, rfl⟩; exact norm_nonneg _)
  have h1 : ∀ t ∈ {t | ∃ x ∈ X, t = ‖fun i => F' i x‖}, t ≤ c * supSet F X := by
    rintro t ⟨x, hx, rfl⟩
    exact (h x hx).trans (mul_le_mul_of_nonneg_left (norm_le_supSet F hx) hc)
  exact Real.sSup_le h1 (mul_nonneg hc h0)

omit [NeZero N] in
lemma src1_eq (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U J y = supSet J (blockOf y : Set Fine) := rfl

/-- **`‖ι_μg‖_{∞,Δ(y)} ≤ ‖g‖_{∞,Δ(y)}`.** -/
lemma iota_blk (μ : Fin 4) (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U (iotaL S N μ g) y ≤ 1 * (sourceKind (N := N) (S := S)).blk U g y := by
  rw [src1_eq]
  exact supSet_comp_le _ _ _ zero_le_one fun x _ => by rw [norm_iota, norm_unit, one_mul]

/-- **`‖pr_νJ‖_{∞,Δ(y)} ≤ ‖J‖_{∞,Δ(y)}`.** -/
lemma pr_blk (ν : Fin 4) (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U (prL S N ν J) y ≤ 1 * (sourceKind1 (N := N) (S := S)).blk U J y := by
  rw [src1_eq]
  exact supSet_comp_le _ _ _ zero_le_one fun x _ => by
    rw [norm_unit, one_mul, prL_apply]
    exact norm_le_pi_norm (fun i => J i x) ν

omit [NeZero N] in
lemma iota_rest (μ : Fin 4) (X : Set Fine) (g : Fine → Mat) :
    (sourceKind1 (N := N) (S := S)).rest X (iotaL S N μ g) = iotaL S N μ ((sourceKind (N := N) (S := S)).rest X g) := by
  classical
  funext ν x
  change (if x ∈ X then iotaL S N μ g ν x else 0) = iotaL S N μ (fun x => if x ∈ X then g x else 0) ν x
  rw [iotaL_apply, iotaL_apply]
  by_cases hν : ν = μ <;> by_cases hx : x ∈ X <;> simp [hν, hx]

omit [NeZero N] in
lemma pr_rest (ν : Fin 4) (X : Set Fine) (J : Forms) :
    (sourceKind (N := N) (S := S)).rest X (prL S N ν J) = prL S N ν ((sourceKind1 (N := N) (S := S)).rest X J) := by
  classical
  rfl

omit [NeZero N] in
lemma iota_act (μ : Fin 4) (u : Fine → GLN) (g : Fine → Mat) :
    iotaL S N μ ((sourceKind (N := N) (S := S)).act u g) = (sourceKind1 (N := N) (S := S)).act u (iotaL S N μ g) := by
  funext ν x
  change iotaL S N μ (fun x => Ad (u x) (g x)) ν x = Ad (u x) (iotaL S N μ g ν x)
  rw [iotaL_apply, iotaL_apply]
  by_cases hν : ν = μ <;> simp [hν, Ad]

omit [NeZero N] in
lemma pr_act (ν : Fin 4) (u : Fine → GLN) (J : Forms) :
    prL S N ν ((sourceKind1 (N := N) (S := S)).act u J) = (sourceKind (N := N) (S := S)).act u (prL S N ν J) := rfl

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **`π` on `0`-forms** as a continuous linear map. -/
def piL (S : SeqDom) : (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
    (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  LinearMap.toContinuousLinearMap (piF0 hG Set.univ)

/-- **`π` on the `1`-forms on the bonds of `Ω_D`** as a continuous linear map. -/
def piL1 (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT))) : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
  LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))

lemma piL_apply (g : Fine → Mat) (x : Fine) : piL hG S g x = piProj hG (g x) := by
  change (Set.univ : Set Fine).indicator (fun z => piProj hG (g z)) x = _
  rw [Set.indicator_of_mem (Set.mem_univ x)]

lemma piL1_apply (ΩD : Set (Tor (ellT S.L S.mT))) (J : Forms) (μ : Fin 4) (x : Fine) :
    piL1 hG S ΩD J μ x = (bondsOf (S.ef ⁻¹' ΩD) μ).indicator (fun z => piProj hG (J μ z)) x := rfl

lemma piProj_zero : piProj hG (0 : Mat) = 0 := by simpa using proj_smul hG 0 (0 : Mat)

/-- **`‖πg‖_{∞,Δ(y)} ≤ √N‖g‖_{∞,Δ(y)}`.** -/
lemma pi_blk (U : Config N (SequenceAverages.N0 S)) (g : Fine → Mat) (y : Bp S) :
    (sourceKind (N := N) (S := S)).blk U (piL hG S g) y ≤ Real.sqrt N * (sourceKind (N := N) (S := S)).blk U g y :=
  supSet_comp_le _ _ _ (Real.sqrt_nonneg _) fun x _ => by
    rw [norm_unit, norm_unit, piL_apply]
    exact WalkGSeries.norm_piProj_le hG _

/-- **`‖πJ‖_{∞,Δ(y)} ≤ √N‖J‖_{∞,Δ(y)}`.** -/
lemma pi1_blk (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk U (piL1 hG S ΩD J) y ≤
      Real.sqrt N * (sourceKind1 (N := N) (S := S)).blk U J y := by
  rw [src1_eq, src1_eq]
  exact supSet_comp_le _ _ _ (Real.sqrt_nonneg _) fun x _ => by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr fun i => ?_
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · rw [piL1_apply, Set.indicator_of_mem hx]
      exact (WalkGSeries.norm_piProj_le hG _).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => J i x) i) (Real.sqrt_nonneg _))
    · rw [piL1_apply, Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

lemma pi_rest (X : Set Fine) (g : Fine → Mat) :
    (sourceKind (N := N) (S := S)).rest X (piL hG S g) = piL hG S ((sourceKind (N := N) (S := S)).rest X g) := by
  classical
  funext x
  change (if x ∈ X then piL hG S g x else 0) = piL hG S (fun x => if x ∈ X then g x else 0) x
  rw [piL_apply, piL_apply]
  by_cases hx : x ∈ X <;> simp [hx, piProj_zero]

lemma pi1_rest (ΩD : Set (Tor (ellT S.L S.mT))) (X : Set Fine) (J : Forms) :
    (sourceKind1 (N := N) (S := S)).rest X (piL1 hG S ΩD J) =
      piL1 hG S ΩD ((sourceKind1 (N := N) (S := S)).rest X J) := by
  classical
  funext μ x
  change (if x ∈ X then piL1 hG S ΩD J μ x else 0) = piL1 hG S ΩD (fun μ x => if x ∈ X then J μ x else 0) μ x
  rw [piL1_apply, piL1_apply]
  by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb]
    by_cases hx : x ∈ X <;> simp [hx, piProj_zero]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb, ite_self]

lemma pi_act (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified) (g : Fine → Mat) :
    piL hG S ((sourceKind (N := N) (S := S)).act u g) = (sourceKind (N := N) (S := S)).act u (piL hG S g) := by
  funext x
  change piL hG S (fun x => Ad (u x) (g x)) x = Ad (u x) (piL hG S g x)
  rw [piL_apply, piL_apply, proj_Ad hG (hu x)]

lemma pi1_act (ΩD : Set (Tor (ellT S.L S.mT))) (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified) (J : Forms) :
    piL1 hG S ΩD ((sourceKind1 (N := N) (S := S)).act u J) = (sourceKind1 (N := N) (S := S)).act u (piL1 hG S ΩD J) := by
  funext μ x
  change piL1 hG S ΩD (fun μ x => Ad (u x) (J μ x)) μ x = Ad (u x) (piL1 hG S ΩD J μ x)
  rw [piL1_apply, piL1_apply]
  by_cases hb : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ
  · rw [Set.indicator_of_mem hb, Set.indicator_of_mem hb, proj_Ad hG (hu x)]
  · rw [Set.indicator_of_notMem hb, Set.indicator_of_notMem hb]
    simp [Ad]

end WalkFamilies
end CoreLean

end
