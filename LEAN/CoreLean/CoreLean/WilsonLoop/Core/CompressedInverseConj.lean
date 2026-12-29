module

public import CoreLean.PairConcrete
public import CoreLean.SFOpBridge
public import CoreLean.WilsonLoop.Lattice.SpacingHomogeneity

/-!
# The compressed inverses and the transposes along linear equivalences — conjugation, scaling

The operators of `def:operators` and `def:landau-operators` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) are built from a few operations: the compressed
inverse `cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (upstream's `CoreLean.CompressedInverse.cinv`), the
operators `P`, `R`, `H`, `G̃` built from it (`Xop`, `Rop`, `Hop`, `Gtop`), the transpose with
respect to two pairings (`CoreLean.ConcretePairing.transpose`, `def:operators`(iii)) and the
symmetric operator of a bilinear form (`CoreLean.PairConcrete.symOp`).  This file proves that each
of them is natural under linear equivalences of the spaces (conjugation) and homogeneous under
scalings of its arguments, so that the covariance of any operator built from them follows from the
covariance of the inputs by rewriting.

## Main statements

* `CompressedInverse.cinv_conj`, `Mop_conj`, `Xop_conj`, `Rop_conj`, `Hop_conj`, `Gtop_conj`: the
  operations commute with the conjugation by linear equivalences `e : V ≃ V'`, `f : W ≃ W'`.
* `CompressedInverse.cinv_conj_smul`: `cinv (eΠe⁻¹) (c eTe⁻¹) = c⁻¹ e (cinv Π T) e⁻¹`.
* `CompressedInverse.Mop_smul`, `Xop_smul`, `Rop_smul`, `Hop_smul`: `P`, `R` are of degree `0` in
  `(G', Q', Q'^*)`, and `H` is of degree `-1` in `Q` and `0` in `G`, `Q^*`; `Xop_smul_Gp`,
  `Rop_smul_Gp`, `Hop_smul_G` are the cases in which only the inverse is scaled.
* `ConcretePairing.mulW_comp`, `SequenceOperators.piFun_conj_funCongrLeft`: the weights and the
  compression `π` of functions on a finite set along an equivalence of the index sets.
* `ConcretePairing.transpose_congr`, `PairConcrete.symOp_congr`: the transpose and the symmetric
  operator with respect to forms pulled back along linear equivalences are the conjugated ones;
  `ConcretePairing.transpose_eq_smul_arrowCongr`, `PairConcrete.symOp_eq_smul_conj`: with scaled
  forms as well (combined with `transpose_smul_forms`, `symOp_smul_forms`).

## Implementation notes

The conjugation is Mathlib's `LinearEquiv.conj` (an endomorphism) and `LinearEquiv.arrowCongr`
(a map between two spaces); the compressed inverse uses `Ring.inverse` in `Module.End`, which a
ring isomorphism preserves (`map_ringInverse` with `LinearEquiv.conjRingEquiv`), so no
invertibility is assumed.  The scaling lemmas need the scalars to be nonzero, since `cinv` of `0`
is not the inverse of anything.

## References

* Core `def:operators`(iii), `def:dirichlet-domain`(i), `def:landau-operators`.
* [WL] proof of `lem:infinite-volume` (the change of units): the operators of a sequence and of its
  dilation are conjugate up to powers of the factor.
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  (e : V ≃ₗ[ℂ] V') (f : W ≃ₗ[ℂ] W')

/-! ### Conjugation -/

/-- The conjugation by a linear equivalence is the ring isomorphism `LinearEquiv.conjRingEquiv`. -/
private theorem conj_eq_conjRingEquiv (T : Module.End ℂ V) : e.conj T = e.conjRingEquiv T :=
  rfl

/-- The conjugate of an idempotent is idempotent. -/
theorem conj_idem {P : Module.End ℂ V} (hP : ∀ x, P (P x) = P x) (x : V') :
    e.conj P (e.conj P x) = e.conj P x := by
  simp [hP]

/-- **The compressed inverse commutes with the conjugation by a linear equivalence**:
`cinv (eΠe⁻¹) (eTe⁻¹) = e (cinv Π T) e⁻¹`. -/
theorem cinv_conj (P T : Module.End ℂ V) : cinv (e.conj P) (e.conj T) = e.conj (cinv P T) := by
  simp only [cinv, ckern, conj_eq_conjRingEquiv, ← map_mul, ← map_one e.conjRingEquiv, ← map_sub,
    ← map_add, ← map_ringInverse]

/-- **The compressed inverse of a scaled conjugate**:
`cinv (eΠe⁻¹) (c eTe⁻¹) = c⁻¹ e (cinv Π T) e⁻¹` for an idempotent `Π` and `c ≠ 0`. -/
theorem cinv_conj_smul {P : Module.End ℂ V} (hP : ∀ x, P (P x) = P x) (T : Module.End ℂ V)
    {c : ℂ} (hc : c ≠ 0) : cinv (e.conj P) (c • e.conj T) = c⁻¹ • e.conj (cinv P T) := by
  rw [SFBounds.cinv_smul _ _ (conj_idem e hP) hc, cinv_conj]

/-- `Q'G'²Q'^*` commutes with the conjugation. -/
theorem Mop_conj (Gp : Module.End ℂ V) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) :
    Mop (e.conj Gp) (e.arrowCongr f Q) (f.arrowCongr e Qs) = f.conj (Mop Gp Q Qs) := by
  ext; simp [Mop]

/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` commutes with the conjugation.** -/
theorem Xop_conj (PB : Module.End ℂ W) (Gp : Module.End ℂ V) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) :
    Xop (f.conj PB) (e.conj Gp) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      e.conj (Xop PB Gp Q Qs) := by
  ext; simp [Xop, Mop_conj, cinv_conj]

/-- **`R = Π₀ - P` commutes with the conjugation.** -/
theorem Rop_conj (P0 : Module.End ℂ V) (PB : Module.End ℂ W) (Gp : Module.End ℂ V)
    (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) :
    Rop (e.conj P0) (f.conj PB) (e.conj Gp) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      e.conj (Rop P0 PB Gp Q Qs) := by
  rw [Rop, Rop, Xop_conj, map_sub]

/-- **`H = GQ^*(QGQ^*)⁻¹` commutes with the conjugation.** -/
theorem Hop_conj (PF : Module.End ℂ W) (G : Module.End ℂ V) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) :
    Hop (f.conj PF) (e.conj G) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      f.arrowCongr e (Hop PF G Q Qs) := by
  have hM : e.arrowCongr f Q ∘ₗ e.conj G ∘ₗ f.arrowCongr e Qs = f.conj (Q ∘ₗ G ∘ₗ Qs) := by
    ext; simp
  ext; simp [Hop, hM, cinv_conj]

/-- **`G̃ = G - GQ^*(QGQ^*)⁻¹QG` commutes with the conjugation.**  (API for the operators of
`eq:second-operators`; not yet used.) -/
theorem Gtop_conj (PF : Module.End ℂ W) (G : Module.End ℂ V) (Q : V →ₗ[ℂ] W) (Qs : W →ₗ[ℂ] V) :
    Gtop (f.conj PF) (e.conj G) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      e.conj (Gtop PF G Q Qs) := by
  rw [Gtop, Gtop, Hop_conj, map_sub]
  congr 1
  ext; simp

/-! ### Scaling -/

variable {PB PF : Module.End ℂ W} (hPB : ∀ y, PB (PB y) = PB y) (hPF : ∀ y, PF (PF y) = PF y)
  {P0 Gp G : Module.End ℂ V} {Q : V →ₗ[ℂ] W} {Qs : W →ₗ[ℂ] V} {a b c : ℂ}

omit [Module ℂ V'] in
/-- `Q'G'²Q'^*` is of degree `(2, 1, 1)` in `(G', Q', Q'^*)`. -/
theorem Mop_smul : Mop (a • Gp) (b • Q) (c • Qs) = (a ^ 2 * b * c) • Mop Gp Q Qs := by
  simp only [Mop, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
  congr 1
  ring

include hPB in
/-- **`P = G'Q'^*(Q'G'²Q'^*)⁻¹Q'G'` is of degree `0` in `(G', Q', Q'^*)`.** -/
theorem Xop_smul (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Xop PB (a • Gp) (b • Q) (c • Qs) = Xop PB Gp Q Qs := by
  have habc : a ^ 2 * b * c ≠ 0 := by positivity
  ext x
  simp only [Xop_apply, Mop_smul, SFBounds.cinv_smul _ _ hPB habc, LinearMap.smul_apply, map_smul,
    smul_smul]
  refine (congrArg (· • _) ?_).trans (one_smul ℂ _)
  field_simp

include hPB in
/-- **`R = Π₀ - P` is of degree `0` in `(G', Q', Q'^*)`.**  (API; the dilation covariance uses
only the case `Rop_smul_Gp`.) -/
theorem Rop_smul (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Rop P0 PB (a • Gp) (b • Q) (c • Qs) = Rop P0 PB Gp Q Qs := by
  rw [Rop, Rop, Xop_smul hPB ha hb hc]

include hPB in
/-- `P` does not change when `G'` is scaled by a nonzero number. -/
theorem Xop_smul_Gp (ha : a ≠ 0) : Xop PB (a • Gp) Q Qs = Xop PB Gp Q Qs := by
  simpa using Xop_smul (Q := Q) (Qs := Qs) hPB ha one_ne_zero one_ne_zero

include hPB in
/-- `R` does not change when `G'` is scaled by a nonzero number. -/
theorem Rop_smul_Gp (ha : a ≠ 0) : Rop P0 PB (a • Gp) Q Qs = Rop P0 PB Gp Q Qs := by
  rw [Rop, Rop, Xop_smul_Gp hPB ha]

include hPF in
/-- **`H = GQ^*(QGQ^*)⁻¹` is of degree `-1` in `Q` and `0` in `(G, Q^*)`.** -/
theorem Hop_smul (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Hop PF (a • G) (b • Q) (c • Qs) = b⁻¹ • Hop PF G Q Qs := by
  have hM : (b • Q) ∘ₗ (a • G) ∘ₗ (c • Qs) = (a * b * c) • (Q ∘ₗ G ∘ₗ Qs) := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
    congr 1
    ring
  have habc : a * b * c ≠ 0 := by positivity
  ext μ
  simp only [Hop, hM, SFBounds.cinv_smul _ _ hPF habc, LinearMap.comp_apply, LinearMap.smul_apply,
    map_smul, smul_smul]
  congr 1
  field_simp

include hPF in
/-- `H` does not change when `G` is scaled by a nonzero number. -/
theorem Hop_smul_G (ha : a ≠ 0) : Hop PF (a • G) Q Qs = Hop PF G Q Qs := by
  simpa using Hop_smul (Q := Q) (Qs := Qs) hPF ha one_ne_zero one_ne_zero

end CompressedInverse

/-! ### The transpose and the symmetric operator -/

section Duality

variable {E E' F F' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']
  [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] [FiniteDimensional ℂ F] [FiniteDimensional ℂ F']
  (e : E ≃ₗ[ℂ] E') (f : F ≃ₗ[ℂ] F')

/-- **The transpose along linear equivalences**: the transpose of `f T e⁻¹` with respect to the
forms pulled back along `e` and `f` is `e T^T f⁻¹`. -/
theorem ConcretePairing.transpose_congr {BE : BilinForm ℂ E} (BF : BilinForm ℂ F)
    (hE : BE.Nondegenerate) (hE' : (BilinForm.congr e BE).Nondegenerate) (T : E →ₗ[ℂ] F) :
    ConcretePairing.transpose (BilinForm.congr e BE) (BilinForm.congr f BF) hE' (e.arrowCongr f T) =
      f.arrowCongr e (ConcretePairing.transpose BE BF hE T) := by
  refine (ConcretePairing.transpose_unique _ _ hE' _ _ fun μ A ↦ ?_).symm
  simp [ConcretePairing.transpose_spec]

/-- **The transpose along linear equivalences and scalings of the forms**: if `B_E' = c (B_E ∘ e⁻¹)`
and `B_F' = d (B_F ∘ f⁻¹)`, the transpose of `f T e⁻¹` is `c⁻¹ d e T^T f⁻¹`. -/
theorem ConcretePairing.transpose_eq_smul_arrowCongr {BE : BilinForm ℂ E} {BF : BilinForm ℂ F}
    {BE' : BilinForm ℂ E'} {BF' : BilinForm ℂ F'} (c d : ℂ) (hE : BE.Nondegenerate)
    (hE' : BE'.Nondegenerate) (hBE : BE' = c • BilinForm.congr e BE)
    (hBF : BF' = d • BilinForm.congr f BF) (T : E →ₗ[ℂ] F) :
    ConcretePairing.transpose BE' BF' hE' (e.arrowCongr f T) =
      (c⁻¹ * d) • f.arrowCongr e (ConcretePairing.transpose BE BF hE T) := by
  subst hBE hBF
  rw [ConcretePairing.transpose_smul_forms c d _ (hE.congr e),
    ConcretePairing.transpose_congr e f BF hE]

/-- **The symmetric operator along a linear equivalence**: the symmetric operator of `β ∘ e⁻¹`
with respect to `B_E ∘ e⁻¹` is `e S e⁻¹`. -/
theorem PairConcrete.symOp_congr {BE : BilinForm ℂ E} (hE : BE.Nondegenerate)
    (hE' : (BilinForm.congr e BE).Nondegenerate) (β : BilinForm ℂ E) :
    PairConcrete.symOp (BilinForm.congr e BE) hE' (BilinForm.congr e β) =
      e.conj (PairConcrete.symOp BE hE β) := by
  refine LinearMap.ext fun A ↦ sub_eq_zero.1 <| hE'.1 _ fun B ↦ ?_
  rw [map_sub, LinearMap.sub_apply, PairConcrete.symOp_spec, sub_eq_zero]
  simp [PairConcrete.symOp_spec]

/-- **The symmetric operator along a linear equivalence and scalings**: if `B_E' = c (B_E ∘ e⁻¹)`
and `β' = d (β ∘ e⁻¹)`, the symmetric operator of `β'` is `c⁻¹ d e S e⁻¹`. -/
theorem PairConcrete.symOp_eq_smul_conj {BE : BilinForm ℂ E} {BE' : BilinForm ℂ E'}
    {β : BilinForm ℂ E} {β' : BilinForm ℂ E'} (c d : ℂ) (hE : BE.Nondegenerate)
    (hE' : BE'.Nondegenerate) (hBE : BE' = c • BilinForm.congr e BE)
    (hβ : β' = d • BilinForm.congr e β) :
    PairConcrete.symOp BE' hE' β' = (c⁻¹ * d) • e.conj (PairConcrete.symOp BE hE β) := by
  subst hBE hβ
  rw [PairConcrete.symOp_smul_forms c d (hE.congr e), PairConcrete.symOp_congr e hE]

end Duality

/-! ### Functions on a finite set along an equivalence of the index sets -/

section Reindex

variable {N : ℕ} {ι ι' : Type*} (σ : ι' ≃ ι)

/-- The multiplication by weights `v` transported along an equivalence `σ` of the index sets is
the multiplication by the weights `v ∘ σ`. -/
theorem ConcretePairing.mulW_comp (v : ι → ℂ) :
    ConcretePairing.mulW (N := N) (v ∘ σ) =
      (LinearEquiv.funCongrLeft ℂ (Matrix (Fin N) (Fin N) ℂ) σ).conj (ConcretePairing.mulW v) := by
  ext; simp [ConcretePairing.mulW, LinearEquiv.funCongrLeft_apply]

/-- The compression `π` of functions on a finite set (`def:dirichlet-domain`(i)) is invariant under
an equivalence of the index sets. -/
theorem SequenceOperators.piFun_conj_funCongrLeft {G : GaugeGroup N} (hG : G.LieInput) :
    (LinearEquiv.funCongrLeft ℂ (Matrix (Fin N) (Fin N) ℂ) σ).conj (SequenceOperators.piFun hG ι) =
      SequenceOperators.piFun hG ι' := by
  ext; simp [SequenceOperators.piFun, LinearEquiv.funCongrLeft_apply]

end Reindex

end CoreLean
