module

public import CoreLean.PairConcrete
public import CoreLean.WilsonLoop.Core.CompressedDrazinAnalytic

/-!
# The compressed inverses of analytic families are analytic

Upstream's concrete operators (Core `def:operators`, `def:landau-operators`) are built from the
configuration by compositions, transposes for the pairings, the symmetric operators of bilinear
forms, and the compressed inverses `cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (`CompressedInverse`).  On
finite-dimensional complex spaces each of these operations preserves the real analyticity of a
family of operators in a real parameter, the compressed inverses where the compressed operator
`ΠTΠ + 1 - Π` is invertible at the base point.  These are the steps by which the operators of a
pair are analytic in the pair (`Core/LandauOperatorsAnalytic.lean`); they are the analytic
counterparts of `Core/CompressedInverseTendsto.lean`.

A family `T` of `ℂ`-linear maps is analytic when `t ↦ T t v` is real analytic for every `v`: this
is `AnalyticAtMapsTo ℝ T ⊤ ⊤ t₀` (`AnalyticAtMapsTo.top_iff`), and the statements here are the
instances on the whole space of the calculus of `AnalyticAtMapsTo`
(`ForMathlib/Analysis/Analytic/InvariantSubspace.lean`).

## Main statements

* `AnalyticAt.linearMap_apply_apply`, `AnalyticAt.linearMap_apply_apply₂`: an analytic family of
  linear (bilinear) maps applied to analytic families of vectors.
* `AnalyticAt.linearMap_apply_dual`: a linear function of an analytic family of functionals.
* `CompressedInverse.analyticAt_ckern_apply`,
  `CompressedInverse.eventually_isUnit_ckern_of_analyticAt`: the compressed operators are
  analytic, and invertible near a point where they are.
* `CompressedInverse.analyticAt_cdrazin_apply`, `CompressedInverse.analyticAt_cinv_apply`: **the
  compressed Drazin inverses and the compressed inverses are analytic** where the compressed
  operator is invertible at the base point.
* `CompressedInverse.analyticAt_hop_apply`, `analyticAt_mop_apply`, `analyticAt_xop_apply`,
  `analyticAt_rop_apply`: `H = GQ^*(QGQ^*)⁻¹`, `Q'G'²Q'^*`, `P` and `R = I - P` are analytic
  where the inverses exist at the base point.
* `ConcretePairing.analyticAt_transpose_apply`, `PairConcrete.analyticAt_symOp_apply`: the
  transposes and the symmetric operators of analytic families of bilinear forms are analytic.

## Implementation notes

Upstream proves the holomorphic counterparts, for families in a complex parameter
(`SFAnalytic.cinv_analyticAt`, `WalkLocal.analyticAt_linearMap_apply`).  The configurations of the
renormalisation group near `U = 1` are real analytic families of `G`-valued fields, not
holomorphic ones, so the statements here are real analyticity in a real parameter of the complex
operators; they follow from the calculus of `AnalyticAtMapsTo` over `ℝ` with `ℂ`-linear maps.

## References

* Core `def:operators`, `def:landau-operators`; Supplement `S-prop:current-terms`(c).
-/

@[expose] public section

open Filter LinearMap
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ : E}
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **A family of maps is analytic on the whole space iff its values are**: on `⊤` the condition
on the maps of `AnalyticAtMapsTo` is empty. -/
theorem AnalyticAtMapsTo.top_iff {f : E → V →ₗ[ℂ] W} :
    AnalyticAtMapsTo ℝ f ⊤ ⊤ t₀ ↔ ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀ :=
  ⟨fun h v ↦ h.analyticAt v trivial,
    fun h ↦ .of_analyticAt h (.of_forall fun _ _ _ ↦ trivial)⟩

variable [FiniteDimensional ℂ V]

/-- **An analytic family of linear maps applied to an analytic family of vectors is analytic**
(`AnalyticAt.linearMap_apply_of_eventually_mem` on the whole space). -/
theorem AnalyticAt.linearMap_apply_apply {f : E → V →ₗ[ℂ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀) {g : E → V} (hg : AnalyticAt ℝ g t₀) :
    AnalyticAt ℝ (fun t ↦ f t (g t)) t₀ :=
  AnalyticAt.linearMap_apply_of_eventually_mem (p := ⊤) (fun v _ ↦ hf v) hg
    (.of_forall fun _ ↦ trivial)

/-- **An analytic family of bilinear maps applied to analytic families of vectors is analytic.** -/
theorem AnalyticAt.linearMap_apply_apply₂ {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {β : E → V →ₗ[ℂ] Y →ₗ[ℂ] Z} (hβ : ∀ v y, AnalyticAt ℝ (fun t ↦ β t v y) t₀) {x : E → V}
    {y : E → Y} (hx : AnalyticAt ℝ x t₀) (hy : AnalyticAt ℝ y t₀) :
    AnalyticAt ℝ (fun t ↦ β t (x t) (y t)) t₀ :=
  .linearMap_apply_apply (f := fun t ↦ β t (x t)) (fun w ↦
    .linearMap_apply_apply (f := fun t ↦ (β t).flip w) (fun v ↦ hβ v w) hx) hy

/-- **A linear function of an analytic family of functionals is analytic**: in a basis `b`,
`Φ ψ = Σ_k ψ(b_k) Φ(b^*_k)`, and the coordinates `ψ(b_k)` are analytic. -/
theorem AnalyticAt.linearMap_apply_dual {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    [FiniteDimensional ℂ Y] (Φ : Module.Dual ℂ Y →ₗ[ℂ] W) {φ : E → Module.Dual ℂ Y}
    (hφ : ∀ y, AnalyticAt ℝ (fun t ↦ φ t y) t₀) : AnalyticAt ℝ (fun t ↦ Φ (φ t)) t₀ := by
  set b := Module.finBasis ℂ Y
  have e (ψ : Module.Dual ℂ Y) : Φ ψ = ∑ k, ψ (b k) • Φ (b.coord k) := by
    simpa only [map_sum, map_smul] using congrArg Φ (b.sum_dual_apply_smul_coord ψ).symm
  rw [show (fun t ↦ Φ (φ t)) = fun t ↦ ∑ k, φ t (b k) • Φ (b.coord k) from
    funext fun t ↦ e (φ t)]
  exact Finset.analyticAt_fun_sum _ fun k _ ↦ (hφ (b k)).smul analyticAt_const

variable [FiniteDimensional ℂ W]

namespace CoreLean

namespace CompressedInverse

section Endomorphisms

variable (P : Module.End ℂ V) {T : E → Module.End ℂ V}

/-- **The compressed operators `ΠTΠ + 1 - Π` are analytic with `T`.** -/
theorem analyticAt_ckern_apply (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀) (v : V) :
    AnalyticAt ℝ (fun t ↦ ckern P (T t) v) t₀ :=
  ((AnalyticAtMapsTo.top_iff.2 hT).ckern (P := P) fun _ _ ↦ trivial).analyticAt v trivial

/-- **Invertibility of the compressed operator is an open condition** along an analytic family. -/
theorem eventually_isUnit_ckern_of_analyticAt (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (hK : IsUnit (ckern P (T t₀))) : ∀ᶠ t in 𝓝 t₀, IsUnit (ckern P (T t)) := by
  have hinj : Disjoint (⊤ : Submodule ℂ V) (ker (ckern P (T t₀))) := by
    rw [((LinearMap.isUnit_iff_ker_eq_bot _).1 hK)]
    exact disjoint_bot_right
  filter_upwards [(AnalyticAtMapsTo.top_iff.2 (analyticAt_ckern_apply P hT)).eventually_disjoint_ker
    hinj] with t ht
  exact (LinearMap.isUnit_iff_ker_eq_bot _).2 (disjoint_top.1 ht.symm)

/-- **The compressed Drazin inverses `Π(ΠTΠ + 1 - Π)ᴰ` are analytic with `T`**, where the
compressed operator is invertible at the base point (`AnalyticAtMapsTo.drazinInverse` on the whole
space).  Near the base point they are the compressed inverses (`analyticAt_cinv_apply`). -/
theorem analyticAt_cdrazin_apply (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (hK : IsUnit (ckern P (T t₀))) (v : V) :
    AnalyticAt ℝ (fun t ↦ cdrazin P (T t) v) t₀ := by
  have hinj : Disjoint (⊤ : Submodule ℂ V) (ker (ckern P (T t₀))) := by
    rw [((LinearMap.isUnit_iff_ker_eq_bot _).1 hK)]
    exact disjoint_bot_right
  exact ((AnalyticAtMapsTo.const (f := P) (p := ⊤) (q := ⊤) fun _ _ ↦ trivial).mul
    ((AnalyticAtMapsTo.top_iff.2 (analyticAt_ckern_apply P hT)).drazinInverse hinj)).analyticAt v
    trivial

/-- **The compressed inverses `Π(ΠTΠ + 1 - Π)⁻¹` are analytic with `T`**, where the compressed
operator is invertible at the base point: near it the compressed operators are invertible
(`eventually_isUnit_ckern_of_analyticAt`), and their inverses are the compressed Drazin inverses,
which are analytic (`analyticAt_cdrazin_apply`). -/
theorem analyticAt_cinv_apply (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (hK : IsUnit (ckern P (T t₀))) (v : V) :
    AnalyticAt ℝ (fun t ↦ cinv P (T t) v) t₀ :=
  (analyticAt_cdrazin_apply P hT hK v).congr <| by
    filter_upwards [eventually_isUnit_ckern_of_analyticAt P hT hK] with t ht
    rw [cdrazin_eq_cinv_of_isUnit ht]

end Endomorphisms

variable {G : E → Module.End ℂ V} {Q : E → V →ₗ[ℂ] W} {Qs : E → W →ₗ[ℂ] V}

/-- **`H = GQ^*(QGQ^*)⁻¹` is analytic** with `G`, `Q` and `Q^*`, where the compressed `QGQ^*` is
invertible at the base point. -/
theorem analyticAt_hop_apply (PF : Module.End ℂ W) (hG : ∀ v, AnalyticAt ℝ (fun t ↦ G t v) t₀)
    (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀) (hQs : ∀ w, AnalyticAt ℝ (fun t ↦ Qs t w) t₀)
    (hK : IsUnit (ckern PF (Q t₀ ∘ₗ G t₀ ∘ₗ Qs t₀))) (w : W) :
    AnalyticAt ℝ (fun t ↦ Hop PF (G t) (Q t) (Qs t) w) t₀ :=
  .linearMap_apply_apply hG <| .linearMap_apply_apply hQs <|
    analyticAt_cinv_apply PF (T := fun t ↦ Q t ∘ₗ G t ∘ₗ Qs t)
      (fun w ↦ .linearMap_apply_apply hQ (.linearMap_apply_apply hG (hQs w))) hK w

omit [FiniteDimensional ℂ W] in
/-- **`Q'G'²Q'^*` is analytic** with `G'`, `Q'` and `Q'^*`. -/
theorem analyticAt_mop_apply (hG : ∀ v, AnalyticAt ℝ (fun t ↦ G t v) t₀)
    (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀) (hQs : ∀ w, AnalyticAt ℝ (fun t ↦ Qs t w) t₀)
    (w : W) : AnalyticAt ℝ (fun t ↦ Mop (G t) (Q t) (Qs t) w) t₀ :=
  .linearMap_apply_apply hQ <| .linearMap_apply_apply hG <| .linearMap_apply_apply hG (hQs w)

/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` is analytic** with `G'`, `Q'` and `Q'^*`, where the
compressed `Q'G'²Q'^*` is invertible at the base point. -/
theorem analyticAt_xop_apply (PB : Module.End ℂ W) (hG : ∀ v, AnalyticAt ℝ (fun t ↦ G t v) t₀)
    (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀) (hQs : ∀ w, AnalyticAt ℝ (fun t ↦ Qs t w) t₀)
    (hK : IsUnit (ckern PB (Mop (G t₀) (Q t₀) (Qs t₀)))) (v : V) :
    AnalyticAt ℝ (fun t ↦ Xop PB (G t) (Q t) (Qs t) v) t₀ := by
  simp only [Xop_apply]
  exact .linearMap_apply_apply hG <| .linearMap_apply_apply hQs <|
    .linearMap_apply_apply (analyticAt_cinv_apply PB (analyticAt_mop_apply hG hQ hQs) hK) <|
      .linearMap_apply_apply hQ (hG v)

/-- **`R = Π₀ - P` is analytic** with `G'`, `Q'` and `Q'^*`, where the compressed `Q'G'²Q'^*` is
invertible at the base point. -/
theorem analyticAt_rop_apply (P0 : Module.End ℂ V) (PB : Module.End ℂ W)
    (hG : ∀ v, AnalyticAt ℝ (fun t ↦ G t v) t₀) (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀)
    (hQs : ∀ w, AnalyticAt ℝ (fun t ↦ Qs t w) t₀)
    (hK : IsUnit (ckern PB (Mop (G t₀) (Q t₀) (Qs t₀)))) (v : V) :
    AnalyticAt ℝ (fun t ↦ Rop P0 PB (G t) (Q t) (Qs t) v) t₀ :=
  analyticAt_const.sub (analyticAt_xop_apply PB hG hQ hQs hK v)

end CompressedInverse

namespace ConcretePairing

/-- **The transposes of an analytic family are analytic**: `B_V(T^T w, ·) = B_W(w, T ·)` is
analytic with `T`, and the operator of a functional is a linear function of it
(`AnalyticAt.linearMap_apply_dual`). -/
theorem analyticAt_transpose_apply (BV : LinearMap.BilinForm ℂ V) (BW : LinearMap.BilinForm ℂ W)
    (hV : BV.Nondegenerate) {T : E → V →ₗ[ℂ] W} (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (w : W) : AnalyticAt ℝ (fun t ↦ transpose BV BW hV (T t) w) t₀ :=
  AnalyticAt.linearMap_apply_dual (BV.toDual hV).symm.toLinearMap
    (φ := fun t ↦ (T t).dualMap (BW w)) fun v ↦
      (((BW w).restrictScalars ℝ).toContinuousLinearMap.analyticAt _).comp (hT v)

end ConcretePairing

namespace PairConcrete

/-- **The symmetric operators of an analytic family of bilinear forms are analytic**:
`⟨S_β A, ·⟩ = ½ (β(A, ·) + β(·, A))` is analytic with `β`, and the operator of a functional is a
linear function of it (`AnalyticAt.linearMap_apply_dual`). -/
theorem analyticAt_symOp_apply (BV : LinearMap.BilinForm ℂ V) (hV : BV.Nondegenerate)
    {β : E → LinearMap.BilinForm ℂ V} (hβ : ∀ A B, AnalyticAt ℝ (fun t ↦ β t A B) t₀) (A : V) :
    AnalyticAt ℝ (fun t ↦ symOp BV hV (β t) A) t₀ :=
  AnalyticAt.linearMap_apply_dual (BV.toDual hV).symm.toLinearMap
    (φ := fun t ↦ ((2 : ℂ)⁻¹ • (β t + (β t).flip)) A) fun B ↦ by
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.BilinForm.flip_apply,
        smul_eq_mul]
      exact analyticAt_const.fun_mul ((hβ A B).fun_add (hβ B A))

end PairConcrete

end CoreLean
