module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.Core.WalkTermFamily
public import CoreLean.DataKindBlockNorm
public import CoreLean.UnitWalksStatement
public import CoreLean.ConcretePairing

/-!
# The data on the layers: values in `𝔤` and `𝔤^c`, the adjoint, the norm `‖·‖₂` —
`def:unit-walks`(iii), `def:block-bounds`, `lem:real-walk-families`

The families of walk terms of the unit lattice (Core, `def:unit-walks`(iii), §12.3) act on the
data on the layers of the old sequence, the functions `μ` on the layer bonds with values in
`M_N(ℂ)` (upstream's `WalkFamilies.dataKind`), and between the data with values in `𝔤^c`.  This file
gives the objects which the statements about these families need:

* the data with values in `𝔤` and in `𝔤^c` (`lieData`, `lieCData`), on which the forms of the
  unit lattice are inverted, are symmetric and positive definite, and have square roots and
  logarithms;
* the adjoint `μ ↦ μ^*` of the data (`dataKindConjStr`), with which `lem:real-walk-families`
  forms the real versions of the families;
* the triangle inequality of the block norms of the data (`dataKind_isBlockSeminorm`);
* the norm `‖μ‖₂ = (Σ_c |μ(c)|²)^{1/2}` of the data (`dataNorm₂`), in which the Core bounds the
  operators of the unit lattice (`lem:unit-second-entry`(ii), l. 10851);
* the idempotence of the restrictions `1_S` (`restrS_isIdempotentElem`).

## Main definitions

* `CoreLean.WilsonLoop.lieData`, `CoreLean.WilsonLoop.lieCData`.
* `CoreLean.WilsonLoop.dataKindConjStr`.
* `CoreLean.WilsonLoop.dataNorm₂`, with `dataNorm₂_nonneg` and `dataNorm₂_sq`.

## Main statements

* `CoreLean.WilsonLoop.dataKind_isBlockSeminorm`.
* `CoreLean.WilsonLoop.restrS_isIdempotentElem`.

## Implementation notes

The norm of the matrices in `dataKind` is the operator norm (`Matrix.Norms.L2Operator`), as
upstream's; `‖·‖₂` is formed with upstream's Hilbert–Schmidt square `hs2 X = Re tr X^*X` with the
normalised trace of `def:group`(ii).

## References

* Core, `def:group`, `def:block-bounds`, `def:unit-walks`, `lem:real-walk-families`,
  `lem:unit-second-entry`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages

variable {N : ℕ} {G : GaugeGroup N}

variable (G) in
/-- **The data with values in `𝔤`** on the layers of `T` (Core, `lem:square-root-walks`,
`lem:logarithm-walks`: "the functions with values in `𝔤`"). -/
def lieData (T : SeqDom) : Set (LBond T → Matrix (Fin N) (Fin N) ℂ) :=
  {μ | ∀ c, μ c ∈ G.lie}

@[simp]
theorem mem_lieData {T : SeqDom} {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} :
    μ ∈ lieData G T ↔ ∀ c, μ c ∈ G.lie :=
  Iff.rfl

/-- **The data with values in `𝔤^c`** on the layers of `T`, a complex subspace (Core,
`def:unit-walks`(iii), `thm:unit-lattice`(v)). -/
def lieCData (hG : G.LieInput) (T : SeqDom) : Submodule ℂ (LBond T → Matrix (Fin N) (Fin N) ℂ) :=
  Submodule.pi Set.univ fun _ ↦ GaugeGroup.lieCSubmodule hG

@[simp]
theorem mem_lieCData {hG : G.LieInput} {T : SeqDom} {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} :
    μ ∈ lieCData hG T ↔ ∀ c, μ c ∈ G.lieC := by
  simp [lieCData, Submodule.mem_pi, GaugeGroup.mem_lieCSubmodule]

theorem lieData_subset_lieCData (hG : G.LieInput) (T : SeqDom) :
    lieData G T ⊆ lieCData hG T :=
  fun _ hμ ↦ mem_lieCData.2 fun c ↦ GaugeGroup.lie_subset_lieC (hμ c)

open Finset in
/-- **The pairing is positive definite on the data with Hermitian values**: for positive weights
`r` and data `u ≠ 0` with Hermitian values, `0 < Re Σ_i r_i tr(u(i) u(i))`. -/
theorem _root_.CoreLean.ConcretePairing.re_wpair_self_pos {N : ℕ} [NeZero N] {ι : Type*}
    [Fintype ι] (r : ι → ℝ) (hr : ∀ i, 0 < r i) {u : ι → Matrix (Fin N) (Fin N) ℂ}
    (hu : ∀ i, (u i)ᴴ = u i) (h0 : u ≠ 0) :
    0 < (ConcretePairing.wpair (fun i ↦ (r i : ℂ)) u u).re := by
  have key : (ConcretePairing.wpair (fun i ↦ (r i : ℂ)) u u).re =
      ∑ i, r i * ((N : ℝ)⁻¹ * ∑ a, ∑ b, Complex.normSq (u i b a)) := by
    simp only [ConcretePairing.wpair_apply, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show u i * u i = u i * (u i)ᴴ by rw [hu i], ConcretePairing.ntr_mul_conj,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  obtain ⟨a, b, hab⟩ : ∃ a b, u i a b ≠ 0 := by
    by_contra! h
    exact hi (Matrix.ext h)
  have hnn : ∀ j a', 0 ≤ ∑ b', Complex.normSq (u j b' a') :=
    fun _ _ ↦ sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [key]
  have hN : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  refine (mul_pos (hr i) (mul_pos hN ?_)).trans_le
    (single_le_sum (f := fun j ↦ r j * ((N : ℝ)⁻¹ * ∑ a, ∑ b, Complex.normSq (u j b a)))
      (fun j _ ↦ mul_nonneg (hr j).le (mul_nonneg hN.le (sum_nonneg fun _ _ ↦ hnn j _)))
      (mem_univ i))
  exact (Complex.normSq_pos.2 hab).trans_le
    ((single_le_sum (f := fun b' ↦ Complex.normSq (u i b' b))
      (fun _ _ ↦ Complex.normSq_nonneg _) (mem_univ a)).trans
      (single_le_sum (f := fun a' ↦ ∑ b', Complex.normSq (u i b' a')) (fun _ _ ↦ hnn i _)
        (mem_univ b)))

/-- **The data with values in `𝔤` are closed under real linear combinations**
(`lem:lie-algebra`). -/
theorem real_smul_add_smul_mem_lieData (hG : G.LieInput) {T : SeqDom}
    {μ ν : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : μ ∈ lieData G T) (hν : ν ∈ lieData G T)
    (a b : ℝ) : (a : ℂ) • μ + (b : ℂ) • ν ∈ lieData G T :=
  fun c ↦ hG.add_mem _ (G.smul_mem_lie (hμ c) a) _ (G.smul_mem_lie (hν c) b)

/-- **The pairing `⟨μ, ν⟩ = Σ_c tr μ(c)ν(c)` is positive definite on the data with values in
`𝔤`**, the elements of `𝔤` being Hermitian. -/
theorem re_wpair_one_pos_of_mem_lieData [NeZero N] {T : SeqDom}
    {μ : LBond T → Matrix (Fin N) (Fin N) ℂ} (hμ : μ ∈ lieData G T) (h0 : μ ≠ 0) :
    0 < (ConcretePairing.wpair 1 μ μ).re := by
  rw [show (1 : LBond T → ℂ) = fun _ ↦ ((1 : ℝ) : ℂ) by ext; simp]
  exact ConcretePairing.re_wpair_self_pos _ (fun _ ↦ one_pos) (fun c ↦ (hμ c).1) h0

/-- **The block norms of the data are seminorms** (Core, `def:block-bounds`(iii): the block norm
`[ν]_y = max_{c₋ = y}‖ν(c)‖` is a maximum of norms).  The fields of `ObjKind.IsBlockNorm` are
upstream's `WalkFamilies.dataKind_isBlockNorm`, which is not reused because it carries a hypothesis
`S.L ≤ S.R * S.L ^ S.mM` that its proof does not use and that does not hold for every sequence.
That is why this theorem is not derived from upstream's `WalkFamilies.dataKind_isSeminormKind`. -/
theorem dataKind_isBlockSeminorm [NeZero N] (T : SeqDom) :
    (dataKind (N := N) T).IsBlockSeminorm where
  nonneg := dataKind_blk_nonneg T
  smul U a ν y := by
    refine le_antisymm (dataKind_blk_le T U _ y (fun c hc ↦ ?_) (by
      exact mul_nonneg (norm_nonneg a) (dataKind_blk_nonneg T U ν y))) ?_
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (le_dataKind_blk T U ν hc) (norm_nonneg a)
    · rcases eq_or_ne a 0 with rfl | ha
      · rw [norm_zero, zero_mul]
        exact dataKind_blk_nonneg T U _ y
      rw [← le_div_iff₀' (norm_pos_iff.2 ha)]
      refine dataKind_blk_le T U ν y (fun c hc ↦ ?_)
        (div_nonneg (dataKind_blk_nonneg T U _ y) (norm_nonneg a))
      rw [le_div_iff₀' (norm_pos_iff.2 ha), ← norm_smul]
      exact le_dataKind_blk T U (a • ν) hc
  dominates U := ⟨1, fun ν ↦ by
    rw [one_mul]
    refine (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun y _ ↦ dataKind_blk_nonneg T U ν y)).2 fun c ↦ ?_
    exact (le_dataKind_blk T U ν rfl).trans
      (Finset.single_le_sum (fun y _ ↦ dataKind_blk_nonneg T U ν y) (Finset.mem_univ _))⟩
  add_le U ν μ y := dataKind_blk_le T U _ y (fun c hc ↦ (norm_add_le _ _).trans
      (add_le_add (le_dataKind_blk T U ν hc) (le_dataKind_blk T U μ hc)))
    (add_nonneg (dataKind_blk_nonneg T U ν y) (dataKind_blk_nonneg T U μ y))

/-- **The adjoint of the data** (Core, `lem:real-walk-families`): `μ ↦ μ^*` pointwise, an
antilinear continuous involution which keeps the block norms and commutes with the restrictions
and with the adjoint action (`Ad_{ū}μ^* = (Ad_uμ)^*`), with the data with values in `𝔤^c` as the
objects with values in `𝔤^c`.  The data with values in `𝔤` are those with values in `𝔤^c` and
`μ^* = μ` (`GaugeGroup.mem_lie_iff`). -/
def dataKindConjStr (hG : G.LieInput) (T : SeqDom) : (dataKind (N := N) T).ConjStr where
  star ν c := (ν c)ᴴ
  lieC := lieCData hG T
  star_star ν := funext fun c ↦ Matrix.conjTranspose_conjTranspose (ν c)
  star_add ν μ := funext fun c ↦ Matrix.conjTranspose_add (ν c) (μ c)
  star_smul a ν := funext fun c ↦ Matrix.conjTranspose_smul a (ν c)
  cont := continuous_pi fun c ↦
    (AddMonoidHomClass.isometry_of_norm (Matrix.conjTransposeAddEquiv (Fin N) (Fin N) ℂ)
      Matrix.l2_opNorm_conjTranspose).continuous.comp (continuous_apply c)
  blk_star U ν y := by
    simp only [dataKind, Matrix.l2_opNorm_conjTranspose]
  rest_star X ν := funext fun c ↦ by
    simp only [dataKind]
    split_ifs <;> simp
  act_star u ν := funext fun c ↦ by
    simp only [dataKind, Ad, conjGauge, inv_inv, Matrix.conjTranspose_mul, ← star_inv,
      Units.coe_star, Matrix.star_eq_conjTranspose, Matrix.mul_assoc]
  lieC_star ν hν := mem_lieCData.2 fun c ↦ GaugeGroup.conjTranspose_mem_lieC (mem_lieCData.1 hν c)

@[simp]
theorem dataKindConjStr_star (hG : G.LieInput) (T : SeqDom)
    (ν : LBond T → Matrix (Fin N) (Fin N) ℂ) (c : LBond T) :
    (dataKindConjStr hG T).star ν c = (ν c)ᴴ :=
  rfl

@[simp]
theorem dataKindConjStr_lieC (hG : G.LieInput) (T : SeqDom) :
    (dataKindConjStr hG T).lieC = lieCData hG T :=
  rfl

/-- The data with values in `𝔤^c` do not see the block size of the sequence: those on the layers
of `retainedBaseReblock T m hm hC` are those on the layers of `T`. -/
@[simp]
theorem lieCData_retainedBaseReblock (hG : G.LieInput) (T : SeqDom) (m : ℕ) (hm : m ≤ T.mM)
    (hC : RetainedBaseCells T m) :
    lieCData hG (retainedBaseReblock T m hm hC) = lieCData hG T :=
  rfl

/-- **The norm `‖μ‖₂`** of the data (Core, l. 10810, 10851): `‖μ‖₂² = Σ_c |μ(c)|²`, with
upstream's Hilbert–Schmidt square `hs2 X = Re tr X^*X` of the normalised trace `tr = N⁻¹ Tr` of
`def:group`(ii).  The Core's `Σ_c tr μ(c)^*μ(c)` differs by a constant factor, which no bound
of an operator in this norm sees.  It is the root of upstream's `SFBounds.nsq` (on
`Fin m → M_N(ℂ)`) for the data; owed is its bridge to upstream's Hilbert space `L2 ι (lieCE hG)`
(`norm_sq_L2`) on the data with values in `𝔤^c`. -/
def dataNorm₂ {T : SeqDom} (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  √(∑ c, hs2 (μ c))

theorem dataNorm₂_nonneg {T : SeqDom} (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ dataNorm₂ μ :=
  Real.sqrt_nonneg _

theorem dataNorm₂_sq {T : SeqDom} (μ : LBond T → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ μ ^ 2 = ∑ c, hs2 (μ c) :=
  Real.sq_sqrt (Finset.sum_nonneg fun c _ ↦ hs2_nonneg (μ c))

/-- **The restriction `1_S` is idempotent.**  Upstream proves the same as `restrS_idem`
(`UnitFormGammaFamily.lean`, with `restrS_apply` in `UnitFormData.lean`), in modules outside the
imports of this file. -/
theorem restrS_isIdempotentElem (S : SeqDom) (n : ℕ)
    (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) :
    IsIdempotentElem (restrS (N := N) S n Sb) := by
  ext ν c : 2
  change restrS S n Sb (restrS S n Sb ν) c = restrS S n Sb ν c
  simp only [restrS, LinearMap.coe_toContinuousLinearMap', LinearMap.pi_apply]
  split_ifs with h <;> simp [h]

end CoreLean.WilsonLoop
