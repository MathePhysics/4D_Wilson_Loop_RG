module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.PartitionSplitting
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.MultilinearExt
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.Comp
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Multilinear.PartitionSplitting

/-!
# The tensor product splits over the partitions of its factors

For a finite family of seminormed spaces `E i`, the tensor product `tprodL : Π_i E i → ⨂_i E i`
with the projective seminorms splits over the partitions of the factors
(`ContinuousMultilinearMap.PartitionSplitting`): the product of the factors of a set `S` is the
tensor product `⨂_{i ∈ S} E i`, and the map of the products of the parts of a partition `𝔓` is the
identification `⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i`, an isometry
(`PiTensorProduct.finpartitionIsometry`).  So the map of a partition has norm at most `1`
(`PartitionSplitting.norm_tprodL_glue_le`).  Every continuous multilinear map `m` of the family is
`L ∘ tprodL` for the continuous linear map `L = liftIsometry m` of norm `‖m‖`, and splits through
it, with maps of norm at most `‖m‖` (`PartitionSplitting.norm_ofPiTensorProduct_glue_le`).

This is the splitting of the Balaban Core's `lem:fluctuation-identity`(iii): "the tensor product
of the spaces of all the factors being identified with the product over the classes of the
products over `𝔊(C)`".  The Core's spaces are finite-dimensional, where the tensor products are
normed and complete (`Analysis/Normed/Module/PiTensorProduct/FiniteDimensional.lean`).

## Main definitions

* `ContinuousMultilinearMap.PartitionSplitting.tprodL`: the splitting of the tensor product.
* `ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct`: the splitting of a continuous
  multilinear map through the tensor products of the parts.

## Main statements

* `ContinuousMultilinearMap.PartitionSplitting.norm_tprodL_glue_apply`:
  `‖J_𝔓 (t_S)_S‖ = ‖⨂ₜ_S t_S‖`; `norm_tprodL_glue_apply_le`: `‖J_𝔓 (t_S)_S‖ ≤ Π_S ‖t_S‖`;
  `norm_tprodL_glue_le`: `‖J_𝔓‖ ≤ 1`.
* `ContinuousMultilinearMap.PartitionSplitting.norm_ofPiTensorProduct_glue_le`: `‖J_𝔓‖ ≤ ‖m‖`;
  `norm_ofPiTensorProduct_glueAlong_apply_le`: `m` contracted with tensors `y_a` on the sets `b a`
  of an indexed partition is bounded by `‖m‖ Π_a ‖y_a‖` ([WL] `lem:word-norm`).
* `ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct_tprodL_glue`: for `m = tprodL`
  the maps of `ofPiTensorProduct` are those of `PartitionSplitting.tprodL`.
* `ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct_glueAlong_parts`: the map of a
  partition is the contraction along its parts, `glueAlong id 𝔓.parts`.
* `ContinuousMultilinearMap.PartitionSplitting.ofPiTensorProduct_glueAlong_glue_tprod_tprod`: for
  the contraction `m_b` of `m` along an indexed partition `b`, the map of a partition `𝔓` of the
  parts of `b` is `m` on the products of elementary tensors,
  `J_𝔓((⨂ₜ_{a ∈ S} ⨂ₜ_{i ∈ b a} x i)_S) = m x`.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:fluctuation-identity`(iii)
  and (iv); [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`) `prop:marked-polymers`, whose marked factors
  are tensors with one factor for each piece, the projective norm `eq:projective-norm`, and the
  bound `lem:word-norm` of the words in which they are contracted (`eq:pre-grouping`).
-/

@[expose] public section

open Finset PiTensorProduct

open scoped TensorProduct

namespace ContinuousMultilinearMap.PartitionSplitting

variable (𝕜 : Type*) {ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι]
  (E : ι → Type*) [∀ i, SeminormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

/-- **The tensor product splits over the partitions of its factors**: the products of the parts
are their tensor products `⨂_{i ∈ S} E i`, and the map of a partition `𝔓` is the isometry
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i` for the projective seminorms. -/
@[simps]
noncomputable def tprodL :
    (PiTensorProduct.tprodL 𝕜 : ContinuousMultilinearMap 𝕜 E (⨂[𝕜] i, E i)).PartitionSplitting
      fun S ↦ ⨂[𝕜] i : S, E i where
  blockProd _ := PiTensorProduct.tprodL 𝕜
  glue 𝔓 := ((finpartitionIsometry 𝕜 E 𝔓).toContinuousLinearEquiv :
    _ →L[𝕜] _).compContinuousMultilinearMap (PiTensorProduct.tprodL 𝕜)
  apply_eq_glue 𝔓 x := by
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      tprodL_toFun, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      coe_finpartitionIsometry, finpartitionEquiv_tprod_tprod]

variable {𝕜 E}

/-- The map of a partition `𝔓` sends `(t_S)_S` to the image of `⨂ₜ_S t_S` under
`⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≃ ⨂_i E i`. -/
theorem tprodL_glue_apply (𝔓 : Finpartition (univ : Finset ι))
    (t : ∀ S : 𝔓.parts, ⨂[𝕜] i : S.1, E i) :
    (tprodL 𝕜 E).glue 𝔓 t = finpartitionEquiv 𝕜 E 𝔓 (⨂ₜ[𝕜] S, t S) :=
  rfl

/-- **The map of a partition preserves the projective norm of the tensor product of its
arguments**: `‖J_𝔓 (t_S)_S‖ = ‖⨂ₜ_S t_S‖`. -/
theorem norm_tprodL_glue_apply (𝔓 : Finpartition (univ : Finset ι))
    (t : ∀ S : 𝔓.parts, ⨂[𝕜] i : S.1, E i) :
    ‖(tprodL 𝕜 E).glue 𝔓 t‖ = ‖⨂ₜ[𝕜] S, t S‖ := by
  rw [tprodL_glue_apply, norm_finpartitionEquiv]

/-- **The map of a partition is a contraction**: `‖J_𝔓‖ ≤ 1`. -/
theorem norm_tprodL_glue_le (𝔓 : Finpartition (univ : Finset ι)) :
    ‖(tprodL 𝕜 E).glue 𝔓‖ ≤ 1 :=
  (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _)
      (finpartitionIsometry 𝕜 E 𝔓).toLinearIsometry.norm_toContinuousLinearMap_le).trans
      (opNorm_tprodL_le 𝕜 _)

/-- **The map of a partition is a contraction, pointwise**: `‖J_𝔓 (t_S)_S‖ ≤ Π_S ‖t_S‖`. -/
theorem norm_tprodL_glue_apply_le (𝔓 : Finpartition (univ : Finset ι))
    (t : ∀ S : 𝔓.parts, ⨂[𝕜] i : S.1, E i) :
    ‖(tprodL 𝕜 E).glue 𝔓 t‖ ≤ ∏ S, ‖t S‖ :=
  ((tprodL 𝕜 E).glue 𝔓).le_of_opNorm_le (norm_tprodL_glue_le 𝔓) t |>.trans_eq (one_mul _)

variable {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A continuous multilinear map splits over the partitions of its variables** through the
tensor products of the parts: `m = L ∘ tprodL` for the continuous linear map `L = liftIsometry m`
of the tensor product, and the maps of the partitions are
`L ∘ (⨂_{S ∈ 𝔓} ⨂_{i ∈ S} E i ≅ ⨂_i E i)`. -/
noncomputable def ofPiTensorProduct (m : ContinuousMultilinearMap 𝕜 E G) :
    m.PartitionSplitting fun S ↦ ⨂[𝕜] i : S, E i :=
  ((liftIsometry 𝕜 E G m).compPartitionSplitting (tprodL 𝕜 E)).ofEq <| by
    rw [← liftIsometry_symm_apply, LinearIsometryEquiv.symm_apply_apply]

@[simp]
theorem ofPiTensorProduct_blockProd (m : ContinuousMultilinearMap 𝕜 E G) (S : Finset ι) :
    (ofPiTensorProduct m).blockProd S = PiTensorProduct.tprodL 𝕜 :=
  rfl

@[simp]
theorem ofPiTensorProduct_glue (m : ContinuousMultilinearMap 𝕜 E G)
    (𝔓 : Finpartition (univ : Finset ι)) :
    (ofPiTensorProduct m).glue 𝔓 = (liftIsometry 𝕜 E G m).compContinuousMultilinearMap
      ((tprodL 𝕜 E).glue 𝔓) :=
  rfl

/-- For `m = tprodL` the maps of `ofPiTensorProduct` are the identifications of
`PartitionSplitting.tprodL`. -/
theorem ofPiTensorProduct_tprodL_glue (𝔓 : Finpartition (univ : Finset ι)) :
    (ofPiTensorProduct (PiTensorProduct.tprodL 𝕜 :
      ContinuousMultilinearMap 𝕜 E (⨂[𝕜] i, E i))).glue 𝔓 = (tprodL 𝕜 E).glue 𝔓 := by
  simp

/-- **The maps of `ofPiTensorProduct m` have norm at most `‖m‖`**: `‖J_𝔓‖ ≤ ‖m‖`. -/
theorem norm_ofPiTensorProduct_glue_le (m : ContinuousMultilinearMap 𝕜 E G)
    (𝔓 : Finpartition (univ : Finset ι)) :
    ‖(ofPiTensorProduct m).glue 𝔓‖ ≤ ‖m‖ := by
  rw [ofPiTensorProduct_glue]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_of_le_one_right (norm_nonneg m) (norm_tprodL_glue_le 𝔓)

/-- **The maps of `ofPiTensorProduct m` along an indexed family have norm at most `‖m‖`**. -/
theorem norm_ofPiTensorProduct_glueAlong_le (m : ContinuousMultilinearMap 𝕜 E G) {κ : Type*}
    (b : κ → Finset ι) (𝔐 : Finset κ) :
    ‖(ofPiTensorProduct m).glueAlong b 𝔐‖ ≤ ‖m‖ :=
  (ofPiTensorProduct m).norm_glueAlong_le (norm_ofPiTensorProduct_glue_le m)

/-- **A continuous multilinear map contracted with tensors on the parts of an indexed partition**
([WL] `lem:word-norm`, `eq:pre-grouping`): for tensors `y_a ∈ ⨂_{i ∈ b a} E i`, `a ∈ 𝔐`,
`‖J((y_a)_a)‖ ≤ ‖m‖ Π_{a ∈ 𝔐} ‖y_a‖` for the projective norms (`eq:projective-norm`).  On
elementary tensors `y_a = ⨂ₜ_{i ∈ b a} x i` the contraction is `m x`
(`PartitionSplitting.apply_eq_glueAlong`), and it is defined from them by multilinearity. -/
theorem norm_ofPiTensorProduct_glueAlong_apply_le (m : ContinuousMultilinearMap 𝕜 E G)
    {κ : Type*} {b : κ → Finset ι} {𝔐 : Finset κ} (y : ∀ a : 𝔐, ⨂[𝕜] i : b a, E i) :
    ‖(ofPiTensorProduct m).glueAlong b 𝔐 y‖ ≤ ‖m‖ * ∏ a, ‖y a‖ :=
  (ofPiTensorProduct m).norm_glueAlong_apply_le (norm_ofPiTensorProduct_glue_le m) y

/-- **The map of a partition is the contraction along its parts**: for `ofPiTensorProduct m`, the
map `J_𝔓` of a partition `𝔓` is the contraction `glueAlong` of `m` with tensors on the parts of
`𝔓`, indexed by themselves (`Finpartition.toIndexedPartition`).  Both are `m` on elementary
tensors, and they are determined by these values. -/
theorem ofPiTensorProduct_glueAlong_parts (m : ContinuousMultilinearMap 𝕜 E G)
    (𝔓 : Finpartition (univ : Finset ι)) :
    (ofPiTensorProduct m).glueAlong id 𝔓.parts = (ofPiTensorProduct m).glue 𝔓 := by
  refine toMultilinearMap_injective <| PiTensorProduct.multilinearMap_ext fun x ↦ ?_
  obtain ⟨y, rfl⟩ : ∃ y : ∀ i, E i, x = fun (S : 𝔓.parts) (i : S.1) ↦ y i := by
    refine ⟨fun i ↦ x ⟨_, 𝔓.part_mem.2 (mem_univ i)⟩ ⟨i, 𝔓.mem_part_self.2 (mem_univ i)⟩,
      funext fun ⟨S, hS⟩ ↦ funext fun ⟨i, hi⟩ ↦ ?_⟩
    obtain rfl := 𝔓.part_eq_of_mem hS hi
    rfl
  exact ((ofPiTensorProduct m).apply_eq_glueAlong 𝔓.toIndexedPartition y).symm.trans
    ((ofPiTensorProduct m).apply_eq_glue 𝔓 y)

/-- **The contraction along the groups of an indexed partition, on elementary tensors**: for an
indexed partition of the variables into the sets `b a`, `a ∈ 𝔐`, and a partition `𝔓` of `𝔐`, the
map `J_𝔓` of the splitting of the contraction `m_b = (ofPiTensorProduct m).glueAlong b 𝔐` is `m`
on the products over the parts of `𝔓` of the elementary tensors over the sets `b a`:
`J_𝔓((⨂ₜ_{a ∈ S} ⨂ₜ_{i ∈ b a} x i)_{S ∈ 𝔓}) = m x`.  In [WL] `lem:word-expansion`, `m_b` is the word
of a family as a function of its factors, and `J_𝔓` the word formed from the tensors of the
groups `𝔓` of factors. -/
theorem ofPiTensorProduct_glueAlong_glue_tprod_tprod (m : ContinuousMultilinearMap 𝕜 E G)
    {κ : Type*} [DecidableEq κ] {b : κ → Finset ι} {𝔐 : Finset κ}
    (P : IndexedPartition fun a : 𝔐 ↦ (b a : Set ι)) (𝔓 : Finpartition (univ : Finset 𝔐))
    (x : ∀ i, E i) :
    (ofPiTensorProduct ((ofPiTensorProduct m).glueAlong b 𝔐)).glue 𝔓
      (fun S ↦ ⨂ₜ[𝕜] a : S.1, ⨂ₜ[𝕜] i : b a, x i) = m x :=
  ((ofPiTensorProduct _).apply_eq_glue 𝔓 fun a ↦ ⨂ₜ[𝕜] i : b a, x i).symm.trans
    ((ofPiTensorProduct m).apply_eq_glueAlong P x).symm

end ContinuousMultilinearMap.PartitionSplitting
