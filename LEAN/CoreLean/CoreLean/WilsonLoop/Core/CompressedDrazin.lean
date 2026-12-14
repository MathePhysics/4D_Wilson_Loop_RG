import CoreLean.CompressedInverse
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

/-!
# The compressed Drazin inverse: inverses taken block by block

Upstream's compressed inverse `cinv Π T = Π (ΠTΠ + 1 - Π)⁻¹` (`CompressedInverse.lean`) inverts
an operator `T` on the range of an idempotent `Π` with `Ring.inverse`, so that it vanishes
identically as soon as `ΠTΠ` has a kernel anywhere on the range of `Π`.  The Supplement takes
its inverses fibre by fibre (`S-sec:symbols`, "Symbols": "inverses, projections, and Schur
complements are taken fibrewise"), and an operator which is singular on one fibre (the coset
`ℤp`, at `U = 1`) still has its inverse on the others.

The **compressed Drazin inverse** `cdrazin Π T = Π (ΠTΠ + 1 - Π)ᴰ` replaces `Ring.inverse` by the
Drazin inverse (`Module.End.drazinInverse`).  It is upstream's compressed inverse wherever that
exists (`cdrazin_eq_cinv_of_isUnit`), it commutes with every operator which commutes with `Π`
and `T`, such as the translations of a Bloch decomposition (`Commute.cdrazin_right`), and on
every block invariant under `Π` and `T` on which `ΠTΠ` is injective it is the inverse of `ΠTΠ`
on that block (`cdrazin_apply_of_mem`, `eq_cdrazin_apply_iff_of_mem`), whatever `T` is on the
other blocks (`cdrazin_apply_eq_of_eqOn`).

## Main definitions

* `CoreLean.CompressedInverse.cdrazin Π T`: `Π (ΠTΠ + 1 - Π)ᴰ`.
* `CoreLean.CompressedInverse.hdrazin Π_F G Q Q^*`: `H = G Q^* (Q G Q^*)ᴰ`, upstream's `Hop` with
  the compressed Drazin inverse.

## Main statements

* `CoreLean.CompressedInverse.cdrazin_eq_cinv_of_isUnit`: it is `cinv Π T` where
  `ΠTΠ + 1 - Π` is invertible.
* `Commute.cdrazin_right`: an operator commuting with `Π` and `T` commutes with `cdrazin Π T`.
* `CoreLean.CompressedInverse.cdrazin_apply_of_mem`, `eq_cdrazin_apply_iff_of_mem`: on an
  invariant block `W` on which `ΠTΠ` is injective, `x = cdrazin Π T y` is the unique `x ∈ W` with
  `Π x = x` and `Π T x = Π y`.
* `CoreLean.CompressedInverse.cdrazin_apply_eq_of_eqOn`: two operators which agree on such a block
  have the same compressed Drazin inverse there.
* `CoreLean.CompressedInverse.hdrazin_eq_Hop_of_isUnit`, `Q_hdrazin_of_mem`: `hdrazin` is `Hop`
  where `(Q G Q^*)⁻¹` exists, and `Q H = I` on every block on which `Q G Q^*` is injective.

## References

* Supplement `S-sec:symbols` ("Symbols").
* Core `def:operators` (the compressed inverses of the concrete layer, `CONCRETE_LAYER.md`).
-/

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

/-- **An operator commuting with `Π` and `T` commutes with the compressed Drazin inverse**, as the
translations of a Bloch decomposition. -/
theorem _root_.Commute.cdrazin_right {g : Module.End ℂ V} (hP : Commute g P) (hT : Commute g T) :
    Commute g (cdrazin P T) :=
  hP.mul_right <| Commute.drazinInverse_right <|
    ((hP.mul_right hT).mul_right hP).add_right ((Commute.one_right g).sub_right hP)

section Idem

variable (hP : ∀ x, P (P x) = P x)
include hP

/-- **On an invariant block on which `ΠTΠ` is injective, the compressed Drazin inverse is the
inverse of `ΠTΠ`** (Supplement `S-sec:symbols`: the inverses are taken fibrewise): for
a subspace `W` invariant under `Π` and `T`, on which `ΠTΠ` is injective, and `y ∈ W`, the vector
`x = cdrazin Π T y` lies in `W` and in the range of `Π`, and `Π T x = Π y`. -/
theorem cdrazin_apply_of_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {y : V}
    (hy : y ∈ W) :
    cdrazin P T y ∈ W ∧ P (cdrazin P T y) = cdrazin P T y ∧ P (T (cdrazin P T y)) = P y := by
  set K := ckern P T
  have hKW : ∀ x ∈ W, K x ∈ W := fun x hx ↦ (ckern_apply (P := P) (T := T) x) ▸
    W.add_mem (hPW _ (hTW _ (hPW x hx))) (W.sub_mem hx (hPW x hx))
  have hKinj : Disjoint W (LinearMap.ker K) := by
    refine Submodule.disjoint_def.2 fun x hx hKx ↦ ?_
    rw [LinearMap.mem_ker] at hKx
    have h1 : P (T (P x)) = 0 := by rw [← P_ckern hP, hKx, map_zero]
    have h2 : P x = x := by
      have h := ckern_apply (P := P) (T := T) x
      rw [hKx, h1, zero_add] at h
      exact (sub_eq_zero.1 h.symm).symm
    exact hinj x hx h2 (h2 ▸ h1)
  have hsW := K.drazinInverse_apply_mem_of_mem hKW hKinj hy
  have hKs := K.apply_drazinInverse_apply_of_mem hKW hKinj hy
  refine ⟨hPW _ hsW, hP _, ?_⟩
  rw [cdrazin_apply, ← P_ckern (T := T) hP, hKs]

/-- **The compressed Drazin inverse on an invariant block is the unique solution there**: on a
subspace `W` invariant under `Π` and `T` on which `ΠTΠ` is injective, for `x, y ∈ W`,
`x = cdrazin Π T y` if and only if `Π x = x` and `Π T x = Π y`. -/
theorem eq_cdrazin_apply_iff_of_mem {W : Submodule ℂ V} (hPW : ∀ x ∈ W, P x ∈ W)
    (hTW : ∀ x ∈ W, T x ∈ W) (hinj : ∀ x ∈ W, P x = x → P (T x) = 0 → x = 0) {x y : V}
    (hx : x ∈ W) (hy : y ∈ W) :
    x = cdrazin P T y ↔ P x = x ∧ P (T x) = P y := by
  obtain ⟨h1, h2, h3⟩ := cdrazin_apply_of_mem hP hPW hTW hinj hy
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
  obtain ⟨h1, h2, h3⟩ := cdrazin_apply_of_mem hP hPW hTW hinj hy
  exact (eq_cdrazin_apply_iff_of_mem hP hPW hT'W hinj' h1 hy).2 ⟨h2, by rw [← heq _ h1 h2, h3]⟩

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
  (cdrazin_apply_of_mem (T := Q ∘ₗ G ∘ₗ Qs) hPF hPW hTW hinj hμ).2.2

end Hop

end CompressedInverse

end CoreLean
