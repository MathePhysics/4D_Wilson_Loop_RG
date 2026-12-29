module

public import CoreLean.CompressedInverse
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

/-!
# The compressed Drazin inverse: inverses taken block by block

Upstream's compressed inverse `cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (`CompressedInverse.lean`) inverts
an operator `T` on the range of an idempotent `Π` with `Ring.inverse`, so that it vanishes
identically as soon as `ΠTΠ` has a kernel anywhere on the range of `Π`.  The Supplement takes
its inverses fibre by fibre (`S-sec:symbols`, "Symbols": "inverses, projections, and Schur
complements are taken fibrewise"), and an operator which is singular on one fibre (the coset
`ℤp`, at `U = 1`) still has its inverse on the others.

The **compressed Drazin inverse** `cdrazin Π T = Π (ΠTΠ + 1 - Π)ᴰ` replaces `Ring.inverse` by the
Drazin inverse (`Module.End.drazinInverse`).  For an idempotent `Π` it is the Drazin inverse of the
compression `ΠTΠ` (`cdrazin_eq_drazinInverse`).  It is upstream's compressed inverse wherever that
exists (`cdrazin_eq_cinv_of_isUnit`), it commutes with every operator which commutes with `Π`
and `T`, such as the translations of a Bloch decomposition (`Commute.cdrazin_right`), and on
every block invariant under `Π` and `T` on which `ΠTΠ` is injective it is the inverse of `ΠTΠ`
on that block (`cdrazin_apply_mem_of_mem`, `P_apply_cdrazin_apply_of_mem`,
`eq_cdrazin_apply_iff_of_mem`), whatever `T` is on the
other blocks (`cdrazin_apply_eq_of_eqOn`).

## Main definitions

* `CoreLean.CompressedInverse.cdrazin Π T`: `Π (ΠTΠ + 1 - Π)ᴰ`.
* `CoreLean.CompressedInverse.hdrazin Π_F G Q Q^*`: `H = G Q^* (Q G Q^*)ᴰ`, upstream's `Hop` with
  the compressed Drazin inverse.

## Main statements

* `CoreLean.CompressedInverse.cdrazin_eq_drazinInverse`: `cdrazin Π T = (ΠTΠ)ᴰ` for an idempotent
  `Π`; `cdrazin_one`: `cdrazin 1 T = Tᴰ`.
* `CoreLean.CompressedInverse.cdrazin_eq_cinv_of_isUnit`: it is `cinv Π T` where
  `ΠTΠ + 1 - Π` is invertible.
* `Commute.cdrazin_right`: an operator commuting with `Π` and `T` commutes with `cdrazin Π T`.
* `CoreLean.CompressedInverse.P_cdrazin`, `cdrazin_P`: `Π cdrazin = cdrazin = cdrazin Π`.
* `CoreLean.CompressedInverse.disjoint_ker_ckern`: `ΠTΠ + 1 - Π` is injective on every block on
  which `ΠTΠ` is.
* `CoreLean.CompressedInverse.cdrazin_apply_mem_of_mem`, `P_apply_cdrazin_apply_of_mem`,
  `eq_cdrazin_apply_iff_of_mem`: on an invariant block `W` on which `ΠTΠ` is injective,
  `x = cdrazin Π T y` is the unique `x ∈ W` with `Π x = x` and `Π T x = Π y`.
* `CoreLean.CompressedInverse.cdrazin_apply_eq_of_eqOn`: two operators which agree on such a block
  have the same compressed Drazin inverse there; `cinv_apply_eq_cdrazin_apply_of_eqOn`: where
  `ΠTΠ + 1 - Π` is a unit (`eq_zero_of_isUnit_ckern`), the compressed inverse of `T` is there the
  compressed Drazin inverse of any operator which agrees with `T` on the block.
* `CoreLean.CompressedInverse.hdrazin_eq_Hop_of_isUnit`, `Q_hdrazin_of_mem`: `hdrazin` is `Hop`
  where `(Q G Q^*)⁻¹` exists, and `Q H = I` on every block on which `Q G Q^*` is injective.
* `CoreLean.CompressedInverse.cdrazin_eq_comp_drazinInverse_comp_of_eq`:
  `cdrazin Π T = i (r T i)ᴰ r` through an exact model `r i = 1`, `i r = Π` of the range of `Π`.
* `CoreLean.CompressedInverse.cdrazin_conj_of_compress`, `cdrazin_conj`, `hdrazin_conj`: the
  compressed Drazin inverse and `hdrazin` commute with the conjugation by linear equivalences, as
  `cinv_conj`, `Hop_conj` for upstream's compressed inverse.

## References

* Supplement `S-sec:symbols` ("Symbols").
* Core `def:operators` (the compressed inverses of the concrete layer, `CONCRETE_LAYER.md`).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- **The compressed Drazin inverse** `Π (ΠTΠ + 1 - Π)ᴰ`: the inverse of `ΠTΠ` on the range of
`Π`, taken block by block (`cdrazin_apply_of_mem`); upstream's `cinv Π T` where that exists
(`cdrazin_eq_cinv_of_isUnit`). -/
def cdrazin (P T : Module.End ℂ V) : Module.End ℂ V :=
  P * (ckern P T).drazinInverse

variable {P T : Module.End ℂ V}

theorem cdrazin_apply (x : V) : cdrazin P T x = P ((ckern P T).drazinInverse x) :=
  rfl

/-- **Where `ΠTΠ + 1 - Π` is invertible, the compressed Drazin inverse is upstream's compressed
inverse.** -/
theorem cdrazin_eq_cinv_of_isUnit (h : IsUnit (ckern P T)) : cdrazin P T = cinv P T := by
  rw [cdrazin, cinv, Module.End.drazinInverse_of_isUnit _ h]

omit [FiniteDimensional ℂ V] in
/-- **Where the compressed kernel is a unit, `ΠT` has no kernel on the range of `Π`**: the
converse of `injective_ckern`. -/
theorem eq_zero_of_isUnit_ckern (hK : IsUnit (ckern P T)) {x : V} (hx : P x = x)
    (hTx : P (T x) = 0) : x = 0 := by
  refine ((Module.End.isUnit_iff _).1 hK).injective ?_
  rw [ckern_apply, hx, hTx, sub_self, add_zero, map_zero]

/-- **An operator commuting with `Π` and `T` commutes with the compressed Drazin inverse**, as the
translations of a Bloch decomposition. -/
theorem _root_.Commute.cdrazin_right {g : Module.End ℂ V} (hP : Commute g P) (hT : Commute g T) :
    Commute g (cdrazin P T) :=
  hP.mul_right <| Commute.drazinInverse_right <|
    ((hP.mul_right hT).mul_right hP).add_right ((Commute.one_right g).sub_right hP)

/-- With `Π = 1` the compressed Drazin inverse is the Drazin inverse. -/
@[simp]
theorem cdrazin_one (T : Module.End ℂ V) : cdrazin 1 T = T.drazinInverse := by
  simp [cdrazin, ckern]

/-- **The compressed Drazin inverse is the Drazin inverse of the compression** `ΠTΠ`, for an
idempotent `Π`: `ΠTΠ + 1 - Π` is `ΠTΠ` on the range of `Π` and the identity on its kernel, and
both commute with `Π`.  The proof checks the three equations of `Module.End.eq_drazinInverse_iff`
for `Π (ΠTΠ + 1 - Π)ᴰ`. -/
theorem cdrazin_eq_drazinInverse (hP : IsIdempotentElem P) :
    cdrazin P T = (P * T * P).drazinInverse := by
  set K := ckern P T
  have hPK : P * K = P * T * P := by
    simp only [K, ckern, mul_add, mul_sub, mul_one, ← mul_assoc, hP.eq, sub_self, add_zero]
  have hKP : K * P = P * T * P := by
    simp only [K, ckern, add_mul, sub_mul, one_mul, mul_assoc, hP.eq, sub_self, add_zero]
  have cPK : Commute P K := hPK.trans hKP.symm
  have cPD : Commute P K.drazinInverse := cPK.drazinInverse_right
  have cKD : Commute K K.drazinInverse := K.commute_drazinInverse
  have hpow (k : ℕ) : (P * K) ^ (k + 1) = P * K ^ (k + 1) := by
    rw [cPK.mul_pow, hP.pow_succ_eq]
  rw [← hPK, Module.End.eq_drazinInverse_iff, show cdrazin P T = P * K.drazinInverse from rfl]
  refine ⟨?_, ((Commute.refl P).mul_right cPD).mul_left (cPK.symm.mul_right cKD), ?_⟩
  · calc P * K.drazinInverse * (P * K) * (P * K.drazinInverse)
        = P * P * P * (K.drazinInverse * K * K.drazinInverse) := by
          simp only [mul_assoc, cPD.left_comm, cPK.left_comm]
      _ = P * K.drazinInverse := by
          rw [Module.End.drazinInverse_mul_self_mul_drazinInverse, hP.eq, hP.eq]
  · obtain ⟨k, hk⟩ := K.exists_pow_succ_mul_drazinInverse
    refine ⟨k + 1, ?_⟩
    calc (P * K) ^ (k + 1 + 1) * (P * K.drazinInverse)
        = P * (K ^ (k + 2) * P) * K.drazinInverse := by rw [hpow]; simp only [mul_assoc]
      _ = P * P * (K * (K ^ (k + 1) * K.drazinInverse)) := by
          rw [← (cPK.pow_right _).eq, pow_succ']; simp only [mul_assoc]
      _ = (P * K) ^ (k + 1) := by rw [hk, hP.eq, ← pow_succ', hpow]

omit [FiniteDimensional ℂ V] in
private theorem ckern_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) {x : V} (hx : x ∈ W) : ckern P T x ∈ W :=
  (ckern_apply (P := P) (T := T) x) ▸
    W.add_mem (hPW _ (hTW _ (hPW x hx))) (W.sub_mem hx (hPW x hx))

section Idem

variable (hP : ∀ x, P (P x) = P x)
include hP

/-- The compressed Drazin inverse takes values in the range of `Π`. -/
theorem P_cdrazin (x : V) : P (cdrazin P T x) = cdrazin P T x := by
  rw [cdrazin_apply, hP]

/-- The compressed Drazin inverse factors through `Π`. -/
theorem cdrazin_P (x : V) : cdrazin P T (P x) = cdrazin P T x := by
  have cPK : Commute P (ckern P T) := LinearMap.ext fun y ↦ by
    change P (ckern P T y) = ckern P T (P y)
    rw [P_ckern hP, ckern_P hP]
  have h := LinearMap.congr_fun cPK.drazinInverse_right.eq x
  simp only [mul_apply_eq_comp] at h
  rw [cdrazin_apply, cdrazin_apply, ← h, hP]

omit [FiniteDimensional ℂ V] in
/-- **`ΠTΠ + 1 - Π` is injective on a block on which `ΠTΠ` is injective**: for an idempotent `Π`
and a subspace `W` on which `x = Π x`, `Π T x = 0` force `x = 0`, the kernel of `ckern Π T` meets
`W` only in `0`. -/
theorem disjoint_ker_ckern {W : Submodule ℂ V}
    (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) :
    Disjoint W (LinearMap.ker (ckern P T)) := by
  refine Submodule.disjoint_def.2 fun x hx hKx ↦ ?_
  rw [LinearMap.mem_ker] at hKx
  have h1 : P (T (P x)) = 0 := by rw [← P_ckern hP, hKx, map_zero]
  have h2 : P x = x := by
    have h := ckern_apply (P := P) (T := T) x
    rw [hKx, h1, zero_add] at h
    exact (sub_eq_zero.1 h.symm).symm
  exact hinj x hx h2 (h2 ▸ h1)

/-- **The compressed Drazin inverse preserves an invariant block on which `ΠTΠ` is injective**
(Supplement `S-sec:symbols`: the inverses are taken fibrewise). -/
theorem cdrazin_apply_mem_of_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {y : V}
    (hy : y ∈ W) : cdrazin P T y ∈ W :=
  hPW _ ((ckern P T).drazinInverse_apply_mem_of_mem (fun _ ↦ ckern_mem hPW hTW)
    (disjoint_ker_ckern hP hinj) hy)

/-- **On an invariant block on which `ΠTΠ` is injective, the compressed Drazin inverse is a right
inverse of `ΠTΠ`** (Supplement `S-sec:symbols`: the inverses are taken fibrewise): for a subspace
`W` invariant under `Π` and `T`, on which `ΠTΠ` is injective, and `y ∈ W`,
`Π T (cdrazin Π T y) = Π y`. -/
theorem P_apply_cdrazin_apply_of_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {y : V}
    (hy : y ∈ W) : P (T (cdrazin P T y)) = P y := by
  rw [cdrazin_apply, ← P_ckern (T := T) hP, (ckern P T).apply_drazinInverse_apply_of_mem
    (fun _ ↦ ckern_mem hPW hTW) (disjoint_ker_ckern hP hinj) hy]

/-- **The compressed Drazin inverse on an invariant block is the unique solution there**: on a
subspace `W` invariant under `Π` and `T` on which `ΠTΠ` is injective, for `x, y ∈ W`,
`x = cdrazin Π T y` if and only if `Π x = x` and `Π T x = Π y`. -/
theorem eq_cdrazin_apply_iff_of_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) :
    x = cdrazin P T y ↔ P x = x ∧ P (T x) = P y := by
  have h1 := cdrazin_apply_mem_of_mem hP hPW hTW hinj hy
  have h2 := P_cdrazin (T := T) hP y
  have h3 := P_apply_cdrazin_apply_of_mem hP hPW hTW hinj hy
  refine ⟨fun h ↦ h ▸ ⟨h2, h3⟩, fun ⟨hx1, hx2⟩ ↦ sub_eq_zero.1 ?_⟩
  refine hinj _ (W.sub_mem hx h1) (by rw [map_sub, hx1, h2]) ?_
  rw [map_sub, map_sub, hx2, h3, sub_self]

/-- **The compressed Drazin inverse on a block depends only on the operator on that block**: if
`T` and `T'` leave `W` invariant, agree on it after compression, and `ΠTΠ` is injective on it,
then `cdrazin Π T` and `cdrazin Π T'` agree on `W`. -/
theorem cdrazin_apply_eq_of_eqOn {T' : Module.End ℂ V} {W : Submodule ℂ V}
    (hPW : ∀ x ∈ W, P x ∈ W) (hTW : ∀ x ∈ W, T x ∈ W) (hT'W : ∀ x ∈ W, T' x ∈ W)
    (heq : ∀ x ∈ W, P x = x → P (T x) = P (T' x))
    (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {y : V} (hy : y ∈ W) :
    cdrazin P T y = cdrazin P T' y := by
  have hinj' : ∀ x ∈ W, P x = x → P (T' x) = 0 → x = 0 := fun x hx hPx h ↦
    hinj x hx hPx (by rw [heq x hx hPx, h])
  have h1 := cdrazin_apply_mem_of_mem hP hPW hTW hinj hy
  have h2 := P_cdrazin (T := T) hP y
  have h3 := P_apply_cdrazin_apply_of_mem hP hPW hTW hinj hy
  exact (eq_cdrazin_apply_iff_of_mem hP hPW hT'W hinj' h1 hy).2 ⟨h2, by rw [← heq _ h1 h2, h3]⟩

/-- **A compressed inverse is the compressed Drazin inverse of any operator which agrees with it on
an invariant subspace**: where `ΠTΠ + 1 - Π` is a unit, and `T'` agrees with `T` after `Π` on the
compressed vectors of a subspace `W` invariant under `Π`, `T` and `T'`, the compressed inverse of
`T` and the compressed Drazin inverse of `T'` agree on `W` (`cdrazin_apply_eq_of_eqOn`). -/
theorem cinv_apply_eq_cdrazin_apply_of_eqOn (hK : IsUnit (ckern P T)) {T' : Module.End ℂ V}
    {W : Submodule ℂ V}
    (hPW : ∀ x ∈ W, P x ∈ W) (hTW : ∀ x ∈ W, T x ∈ W) (hT'W : ∀ x ∈ W, T' x ∈ W)
    (heq : ∀ x ∈ W, P x = x → P (T x) = P (T' x)) {y : V} (hy : y ∈ W) :
    cinv P T y = cdrazin P T' y := by
  rw [← cdrazin_eq_cinv_of_isUnit hK]
  exact cdrazin_apply_eq_of_eqOn hP hPW hTW hT'W heq
    (fun _ _ hx hTx ↦ eq_zero_of_isUnit_ckern hK hx hTx) hy

end Idem

/-! ### `H = G Q^* (Q G Q^*)ᴰ` -/

section Hop

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [FiniteDimensional ℂ F]

/-- **`H = G Q^* (Q G Q^*)ᴰ`**: upstream's `Hop` with the compressed Drazin inverse of `Q G Q^*`
in place of its compressed inverse, so that it is taken block by block; it is `Hop` where
`Π_F Q G Q^* Π_F + 1 - Π_F` is invertible (`hdrazin_eq_Hop_of_isUnit`). -/
def hdrazin (PF : Module.End ℂ F) (G : Module.End ℂ E) (Q : E →ₗ[ℂ] F) (Qs : F →ₗ[ℂ] E) :
    F →ₗ[ℂ] E :=
  G ∘ₗ Qs ∘ₗ cdrazin PF (Q ∘ₗ G ∘ₗ Qs)

variable {PF : Module.End ℂ F} {G : Module.End ℂ E} {Q : E →ₗ[ℂ] F} {Qs : F →ₗ[ℂ] E}

/-- Where `Π_F Q G Q^* Π_F + 1 - Π_F` is invertible, `hdrazin` is upstream's `Hop`. -/
theorem hdrazin_eq_Hop_of_isUnit (h : IsUnit (ckern PF (Q ∘ₗ G ∘ₗ Qs))) :
    hdrazin PF G Q Qs = Hop PF G Q Qs := by
  rw [hdrazin, Hop, cdrazin_eq_cinv_of_isUnit h]

/-- **`Q H = I` on a block** (the block form of upstream's `Q_Hop`): on a subspace `W` invariant
under `Π_F` and `Q G Q^*`, on which `Π_F Q G Q^* Π_F` is injective, `Π_F Q H μ = Π_F μ`. -/
theorem Q_hdrazin_of_mem (hPF : ∀ y, PF (PF y) = PF y) {W : Submodule ℂ F}
    (hPW : ∀ y ∈ W, PF y ∈ W) (hTW : ∀ y ∈ W, Q (G (Qs y)) ∈ W)
    (hinj : ∀ y ∈ W, PF y = y → PF (Q (G (Qs y))) = 0 → y = 0) {μ : F} (hμ : μ ∈ W) :
    PF (Q (hdrazin PF G Q Qs μ)) = PF μ :=
  P_apply_cdrazin_apply_of_mem (T := Q ∘ₗ G ∘ₗ Qs) hPF hPW hTW hinj hμ

end Hop

/-! ### Through a model of the range of `Π` -/

section Model

variable {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] {r : V →ₗ[ℂ] W}
  {i : W →ₗ[ℂ] V}

/-- **The compressed Drazin inverse through an exact model of the range of `Π`**: when `r i = 1`
and `i r = Π`, `cdrazin Π T = i (r T i)ᴰ r` for every operator `T`, the analogue of
`cinv_eq_comp_ringInverse_comp_of_eq` with no invertibility: `ΠTΠ = i (r T i) r` and the Drazin
inverse is natural for `i` (`Module.End.drazinInverse_comp_of_comp_eq`). -/
theorem cdrazin_eq_comp_drazinInverse_comp_of_eq (hri : r ∘ₗ i = LinearMap.id)
    (hir : i ∘ₗ r = P) (T : Module.End ℂ V) :
    cdrazin P T = i ∘ₗ Module.End.drazinInverse (r ∘ₗ T ∘ₗ i) ∘ₗ r := by
  have hr (w : W) : r (i w) = w := LinearMap.congr_fun hri w
  have hi (v : V) : i (r v) = P v := LinearMap.congr_fun hir v
  have hP : IsIdempotentElem P := LinearMap.ext fun v ↦ by
    change P (P v) = P v
    rw [← hi, ← hi, hr]
  have hc : (P * T * P) ∘ₗ i = i ∘ₗ (r ∘ₗ T ∘ₗ i) := LinearMap.ext fun w ↦ by
    change P (T (P (i w))) = i (r (T (i w)))
    rw [← hi (i w), hr, hi]
  refine LinearMap.ext fun v ↦ ?_
  rw [← cdrazin_P (fun x ↦ LinearMap.congr_fun hP.eq x), cdrazin_eq_drazinInverse hP, ← hi,
    Module.End.drazinInverse_apply_of_comp_eq hc]
  rfl

end Model

/-! ### Conjugation -/

section Conj

variable {V V' W W' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V'] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W']
  (e : V ≃ₗ[ℂ] V') (f : W ≃ₗ[ℂ] W')

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- `ckern Π T = ΠTΠ + 1 - Π` depends on `T` only through `ΠTΠ`, and commutes with the
conjugation: if `Π' = eΠe⁻¹` and `Π'T'Π' = e(ΠTΠ)e⁻¹`, then `ckern Π' T' = e (ckern Π T) e⁻¹`. -/
theorem ckern_conj_of_compress {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'}
    (hP : P' = e.conj P) (hT : P' * T' * P' = e.conj (P * T * P)) :
    ckern P' T' = e.conj (ckern P T) := by
  rw [ckern, ckern, hT, hP]
  change e.conjRingEquiv _ + (1 - e.conjRingEquiv P) = e.conjRingEquiv (P * T * P + (1 - P))
  rw [map_add, map_sub, map_one]

/-- **The compressed Drazin inverse along a conjugation of the compressed operator**: if
`Π' = eΠe⁻¹` and `Π'T'Π' = e(ΠTΠ)e⁻¹`, then `cdrazin Π' T' = e (cdrazin Π T) e⁻¹` (`cdrazin`
depends on `T` only through `ΠTΠ`); the analogue of `cinv_conj_of_compress`. -/
theorem cdrazin_conj_of_compress {P T : Module.End ℂ V} {P' T' : Module.End ℂ V'}
    (hP : P' = e.conj P) (hT : P' * T' * P' = e.conj (P * T * P)) :
    cdrazin P' T' = e.conj (cdrazin P T) := by
  rw [cdrazin, cdrazin, ckern_conj_of_compress e hP hT, hP]
  change e.conjRingEquiv P * (e.conjRingEquiv _).drazinInverse = e.conjRingEquiv (P * _)
  rw [Module.End.drazinInverse_conjRingEquiv, map_mul]

/-- **The compressed Drazin inverse commutes with the conjugation by a linear equivalence**:
`cdrazin (eΠe⁻¹) (eTe⁻¹) = e (cdrazin Π T) e⁻¹`. -/
theorem cdrazin_conj (P T : Module.End ℂ V) :
    cdrazin (e.conj P) (e.conj T) = e.conj (cdrazin P T) :=
  cdrazin_conj_of_compress e rfl (by
    change e.conjRingEquiv P * e.conjRingEquiv T * e.conjRingEquiv P = e.conjRingEquiv _
    rw [map_mul, map_mul])

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ V'] in
/-- **`hdrazin` commutes with the conjugation**: `H = GQ^*(QGQ^*)ᴰ` at the conjugated operators is
the conjugate of `H`; the analogue of `Hop_conj`. -/
theorem hdrazin_conj (PF : Module.End ℂ W) (G : Module.End ℂ V) (Q : V →ₗ[ℂ] W)
    (Qs : W →ₗ[ℂ] V) :
    hdrazin (f.conj PF) (e.conj G) (e.arrowCongr f Q) (f.arrowCongr e Qs) =
      f.arrowCongr e (hdrazin PF G Q Qs) := by
  have hM : e.arrowCongr f Q ∘ₗ e.conj G ∘ₗ f.arrowCongr e Qs = f.conj (Q ∘ₗ G ∘ₗ Qs) := by
    ext; simp
  ext; simp [hdrazin, hM, cdrazin_conj]

end Conj

end CompressedInverse

end CoreLean
