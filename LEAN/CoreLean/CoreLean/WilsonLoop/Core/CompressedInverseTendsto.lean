module

public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto

/-!
# The compressed inverses converge with their operators

Upstream's concrete operators (Core `def:operators`, `def:landau-operators`) are built from the
configuration by compositions, transposes for the pairings, the symmetric operators of bilinear
forms, and the compressed inverses `cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (`CompressedInverse`).  On
finite-dimensional spaces each of these operations preserves the pointwise convergence of a family
of operators along a filter, the compressed inverses where the compressed operator `ΠTΠ + 1 - Π`
of the limit is invertible; and invertibility of the compressed operator is an open condition.
These are the steps by which the operators of a pair converge with the pair
(`Core/LandauOperatorsTendsto.lean`).

## Main statements

* `CompressedInverse.tendsto_ckern_apply`, `CompressedInverse.eventually_isUnit_ckern`: the
  compressed operators converge, and are eventually invertible where the limit is.
* `CompressedInverse.tendsto_cinv_apply`: **the compressed inverses converge** where the
  compressed operator of the limit is invertible.
* `CompressedInverse.tendsto_hop_apply`, `CompressedInverse.tendsto_gtop_apply`,
  `CompressedInverse.tendsto_xop_apply`, `CompressedInverse.tendsto_rop_apply`:
  `H = GQ^*(QGQ^*)⁻¹`, `G̃`, `P` and `R = I - P` converge where the inverses of the limit exist.
* `ConcretePairing.tendsto_transpose_apply`, `PairConcrete.tendsto_symOp_apply`: the transposes
  and the symmetric operators of converging bilinear forms converge.

## Implementation notes

Convergence of a family of linear maps `T i` to `T₀` is pointwise convergence,
`∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))`, on finite-dimensional topological vector spaces
(`LinearMap.tendsto_apply_apply`, `LinearMap.tendsto_ringInverse_apply`).  For the parameters of
the renormalisation group, `l = 𝓝 t₀` and the statements are continuity at `t₀`.

## References

* Core `def:operators`, `def:landau-operators`; Supplement `S-prop:current-terms`(a).
-/

@[expose] public section

open Filter Topology

noncomputable section

variable {ι : Type*} {l : Filter ι}

namespace CoreLean

namespace CompressedInverse

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V] [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [IsTopologicalAddGroup W]
  [ContinuousSMul ℂ W] [T2Space W] [FiniteDimensional ℂ W]

section Endomorphisms

variable (P : Module.End ℂ V) {T : ι → Module.End ℂ V} {T₀ : Module.End ℂ V}

/-- **The compressed operators `ΠTΠ + 1 - Π` converge with `T`.** -/
theorem tendsto_ckern_apply (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v))) (v : V) :
    Tendsto (fun i ↦ ckern P (T i) v) l (𝓝 (ckern P T₀ v)) := by
  simp only [ckern_apply]
  exact ((P.continuous_of_finiteDimensional.tendsto _).comp (hT (P v))).add tendsto_const_nhds

/-- **Invertibility of the compressed operator is an open condition.** -/
theorem eventually_isUnit_ckern (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v)))
    (hK : IsUnit (ckern P T₀)) : ∀ᶠ i in l, IsUnit (ckern P (T i)) :=
  LinearMap.eventually_isUnit_of_tendsto (tendsto_ckern_apply P hT) hK

/-- **The compressed inverses `Π(ΠTΠ + 1 - Π)⁻¹` converge with `T`**, where the compressed operator
of the limit is invertible. -/
theorem tendsto_cinv_apply (hT : ∀ v, Tendsto (fun i ↦ T i v) l (𝓝 (T₀ v)))
    (hK : IsUnit (ckern P T₀)) (v : V) :
    Tendsto (fun i ↦ cinv P (T i) v) l (𝓝 (cinv P T₀ v)) := by
  simp only [cinv_apply]
  exact (P.continuous_of_finiteDimensional.tendsto _).comp
    (LinearMap.tendsto_ringInverse_apply (tendsto_ckern_apply P hT) hK v)

end Endomorphisms

variable {G : ι → Module.End ℂ V} {G₀ : Module.End ℂ V} {Q : ι → V →ₗ[ℂ] W} {Q₀ : V →ₗ[ℂ] W}
  {Qs : ι → W →ₗ[ℂ] V} {Qs₀ : W →ₗ[ℂ] V}

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℂ V] [T2Space V]
  [FiniteDimensional ℂ V] in
/-- The composite `A B C` of three converging families converges. -/
private theorem tendsto_comp₃_apply {X Y Z : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X] [T2Space X]
    [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℂ Y] [T2Space Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z] [IsTopologicalAddGroup Z]
    [ContinuousSMul ℂ Z] {A : ι → Y →ₗ[ℂ] Z} {A₀ : Y →ₗ[ℂ] Z} {B : ι → X →ₗ[ℂ] Y}
    {B₀ : X →ₗ[ℂ] Y} {C : ι → V →ₗ[ℂ] X} {C₀ : V →ₗ[ℂ] X}
    (hA : ∀ y, Tendsto (fun i ↦ A i y) l (𝓝 (A₀ y)))
    (hB : ∀ x, Tendsto (fun i ↦ B i x) l (𝓝 (B₀ x)))
    (hC : ∀ v, Tendsto (fun i ↦ C i v) l (𝓝 (C₀ v))) (v : V) :
    Tendsto (fun i ↦ (A i ∘ₗ B i ∘ₗ C i) v) l (𝓝 ((A₀ ∘ₗ B₀ ∘ₗ C₀) v)) :=
  LinearMap.tendsto_apply_apply hA (LinearMap.tendsto_apply_apply hB (hC v))

/-- **`H = GQ^*(QGQ^*)⁻¹` converges** with `G`, `Q` and `Q^*`, where the compressed `QGQ^*` of
the limit is invertible. -/
theorem tendsto_hop_apply (PF : Module.End ℂ W) (hG : ∀ v, Tendsto (fun i ↦ G i v) l (𝓝 (G₀ v)))
    (hQ : ∀ v, Tendsto (fun i ↦ Q i v) l (𝓝 (Q₀ v)))
    (hQs : ∀ w, Tendsto (fun i ↦ Qs i w) l (𝓝 (Qs₀ w)))
    (hK : IsUnit (ckern PF (Q₀ ∘ₗ G₀ ∘ₗ Qs₀))) (w : W) :
    Tendsto (fun i ↦ Hop PF (G i) (Q i) (Qs i) w) l (𝓝 (Hop PF G₀ Q₀ Qs₀ w)) :=
  tendsto_comp₃_apply hG hQs (tendsto_cinv_apply PF (tendsto_comp₃_apply hQ hG hQs) hK) w

/-- **`G̃ = G - GQ^*(QGQ^*)⁻¹QG` converges** with `G`, `Q` and `Q^*`, where the compressed `QGQ^*`
of the limit is invertible. -/
theorem tendsto_gtop_apply (PF : Module.End ℂ W) (hG : ∀ v, Tendsto (fun i ↦ G i v) l (𝓝 (G₀ v)))
    (hQ : ∀ v, Tendsto (fun i ↦ Q i v) l (𝓝 (Q₀ v)))
    (hQs : ∀ w, Tendsto (fun i ↦ Qs i w) l (𝓝 (Qs₀ w)))
    (hK : IsUnit (ckern PF (Q₀ ∘ₗ G₀ ∘ₗ Qs₀))) (v : V) :
    Tendsto (fun i ↦ Gtop PF (G i) (Q i) (Qs i) v) l (𝓝 (Gtop PF G₀ Q₀ Qs₀ v)) :=
  (hG v).sub (tendsto_comp₃_apply (tendsto_hop_apply PF hG hQ hQs hK) hQ hG v)

omit [T2Space W] [FiniteDimensional ℂ W] in
/-- **`Q'G'²Q'^*` converges** with `G'`, `Q'` and `Q'^*`. -/
theorem tendsto_mop_apply (hG : ∀ v, Tendsto (fun i ↦ G i v) l (𝓝 (G₀ v)))
    (hQ : ∀ v, Tendsto (fun i ↦ Q i v) l (𝓝 (Q₀ v)))
    (hQs : ∀ w, Tendsto (fun i ↦ Qs i w) l (𝓝 (Qs₀ w))) (w : W) :
    Tendsto (fun i ↦ Mop (G i) (Q i) (Qs i) w) l (𝓝 (Mop G₀ Q₀ Qs₀ w)) :=
  tendsto_comp₃_apply hQ hG (LinearMap.tendsto_comp_apply hG hQs) w

/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` converges** with `G'`, `Q'` and `Q'^*`, where the compressed
`Q'G'²Q'^*` of the limit is invertible. -/
theorem tendsto_xop_apply (PB : Module.End ℂ W) (hG : ∀ v, Tendsto (fun i ↦ G i v) l (𝓝 (G₀ v)))
    (hQ : ∀ v, Tendsto (fun i ↦ Q i v) l (𝓝 (Q₀ v)))
    (hQs : ∀ w, Tendsto (fun i ↦ Qs i w) l (𝓝 (Qs₀ w)))
    (hK : IsUnit (ckern PB (Mop G₀ Q₀ Qs₀))) (v : V) :
    Tendsto (fun i ↦ Xop PB (G i) (Q i) (Qs i) v) l (𝓝 (Xop PB G₀ Q₀ Qs₀ v)) := by
  simp only [Xop_apply]
  exact LinearMap.tendsto_apply_apply hG <| LinearMap.tendsto_apply_apply hQs <|
    LinearMap.tendsto_apply_apply (tendsto_cinv_apply PB (tendsto_mop_apply hG hQ hQs) hK) <|
      LinearMap.tendsto_apply_apply hQ (hG v)

/-- **`R = Π₀ - P` converges** with `G'`, `Q'` and `Q'^*`, where the compressed `Q'G'²Q'^*` of
the limit is invertible. -/
theorem tendsto_rop_apply (P0 : Module.End ℂ V) (PB : Module.End ℂ W)
    (hG : ∀ v, Tendsto (fun i ↦ G i v) l (𝓝 (G₀ v)))
    (hQ : ∀ v, Tendsto (fun i ↦ Q i v) l (𝓝 (Q₀ v)))
    (hQs : ∀ w, Tendsto (fun i ↦ Qs i w) l (𝓝 (Qs₀ w)))
    (hK : IsUnit (ckern PB (Mop G₀ Q₀ Qs₀))) (v : V) :
    Tendsto (fun i ↦ Rop P0 PB (G i) (Q i) (Qs i) v) l (𝓝 (Rop P0 PB G₀ Q₀ Qs₀ v)) :=
  tendsto_const_nhds.sub (tendsto_xop_apply PB hG hQ hQs hK v)

end CompressedInverse

namespace ConcretePairing

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℂ E] [T2Space E] [FiniteDimensional ℂ E]
  [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℂ F] [T2Space F] [FiniteDimensional ℂ F]

omit [T2Space E] in
/-- **The transposes of a converging family converge**: `B_E(T^T μ, ·) = B_F(μ, T ·)` converges
pointwise with `T`, and the operator of a functional is a linear function of it
(`LinearMap.tendsto_apply_dual`). -/
theorem tendsto_transpose_apply (BE : LinearMap.BilinForm ℂ E) (BF : LinearMap.BilinForm ℂ F)
    (hE : BE.Nondegenerate) {T : ι → E →ₗ[ℂ] F} {T₀ : E →ₗ[ℂ] F}
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) (μ : F) :
    Tendsto (fun i ↦ transpose BE BF hE (T i) μ) l (𝓝 (transpose BE BF hE T₀ μ)) :=
  LinearMap.tendsto_apply_dual (BE.toDual hE).symm.toLinearMap (φ := fun i ↦ (T i).dualMap (BF μ))
    fun e ↦ ((BF μ).continuous_of_finiteDimensional.tendsto _).comp (hT e)

end ConcretePairing

namespace PairConcrete

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [T2Space E] [FiniteDimensional ℂ E]

omit [T2Space E] in
/-- **The symmetric operators of a converging family of bilinear forms converge**:
`⟨S_β A, ·⟩ = ½ (β(A, ·) + β(·, A))` converges pointwise with `β`, and the operator of a
functional is a linear function of it (`LinearMap.tendsto_apply_dual`). -/
theorem tendsto_symOp_apply (BE : LinearMap.BilinForm ℂ E) (hE : BE.Nondegenerate)
    {β : ι → LinearMap.BilinForm ℂ E} {β₀ : LinearMap.BilinForm ℂ E}
    (hβ : ∀ A B, Tendsto (fun i ↦ β i A B) l (𝓝 (β₀ A B))) (A : E) :
    Tendsto (fun i ↦ symOp BE hE (β i) A) l (𝓝 (symOp BE hE β₀ A)) :=
  LinearMap.tendsto_apply_dual (BE.toDual hE).symm.toLinearMap
    (φ := fun i ↦ ((2 : ℂ)⁻¹ • (β i + (β i).flip)) A) fun B ↦ by
      simpa only [LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.BilinForm.flip_apply] using
        ((hβ A B).add (hβ B A)).const_smul (2 : ℂ)⁻¹

end PairConcrete

end CoreLean
