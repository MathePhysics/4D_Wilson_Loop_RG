module

public import CoreLean.WilsonLoop.Core.InfiniteVolume
public import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The characters of a torus as its momenta

The characters of the torus `(ℤ/N)^d` are its plane waves `x ↦ e^{ip·x}`
(`planeWaveAddEquiv : (Fin d → ZMod N) ≃+ AddChar (Fin d → ZMod N) ℂ`), and the multiples `ℤψ₀`
of the plane wave `ψ₀` of a label `q` are the plane waves of the multiples of `q`, whose momenta
are the momenta in `ℤp + 2πℤ^d`, `p` the momentum of `q`
(`torusMomentum_mem_momentumMultiples_iff`).  So a sum over the characters `χ ∉ ℤψ₀` of the torus
is `N^d` times the mean over its momenta off `ℤp + 2πℤ^d` (`torusMean`): the sum
`Σ_{p' ∉ ℤp} 𝓜(p', p)` of Supplement `S-sec:symbols` ("Symbols"), whose normalisation is
`Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)` (`sum_not_mem_zmultiples_planeWave_eq_torusMean`).  With
the fibre traces of `ForMathlib/RepresentationTheory/BlochTrace.lean` this turns the coset sums of
`log det` over the real Bloch blocks into the means of `S-lem:infinite-volume`.

## Main definitions

* `CoreLean.WilsonLoop.planeWaveAddEquiv`: the labels of the torus as its characters.

## Main statements

* `CoreLean.WilsonLoop.planeWave_mem_zmultiples_iff`: `ψ_{q'} ∈ ℤψ_q ↔ q' ∈ ℤq`.
* `CoreLean.WilsonLoop.torusMomentum_mem_momentumMultiples_iff`: the momentum of `q'` lies in
  `ℤp + 2πℤ^ι` iff `q' ∈ ℤq`.
* `CoreLean.WilsonLoop.torusMean_momentumMultiples_torusMomentum`: the mean off `ℤp + 2πℤ^ι` is
  `N^{-#ι} Σ_{q' ∉ ℤq} f(p_{q'})`.
* `CoreLean.WilsonLoop.sum_not_mem_zmultiples_planeWave_eq_torusMean`:
  `Σ_{χ ∉ ℤψ_q} g(χ) = N^d torusMean (ℤp + 2πℤ^d) f N` for `f(p_{q'}) = g(ψ_{q'})`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-lem:infinite-volume`.
-/

@[expose] public section

open Finset EuclideanSpace
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The plane waves are the characters -/

section PlaneWave

variable {d N : ℕ} [NeZero N]

/-- The plane wave of a sum of labels is the product of the plane waves. -/
@[simp]
theorem planeWave_add (q q' : Fin d → ZMod N) :
    planeWave (q + q') = planeWave q + planeWave q' := by
  ext x
  simp [add_dotProduct, AddChar.map_add_eq_mul]

/-- Distinct labels have distinct plane waves. -/
theorem planeWave_injective : Function.Injective (planeWave : (Fin d → ZMod N) → _) := by
  intro q q' h
  funext i
  have := DFunLike.congr_fun h (Pi.single i 1)
  simp only [planeWave_apply, dotProduct_single, mul_one] at this
  exact ZMod.injective_stdAddChar this

/-- **The labels of the torus `(ℤ/N)^d` are its characters**: `q ↦ (x ↦ e^{2πi q·x/N})`
(`planeWave`), a bijection since the dual of a finite abelian group has its cardinality. -/
def planeWaveAddEquiv : (Fin d → ZMod N) ≃+ AddChar (Fin d → ZMod N) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := planeWave
       map_zero' := by ext; simp
       map_add' := planeWave_add } : (Fin d → ZMod N) →+ AddChar (Fin d → ZMod N) ℂ) <|
    (Fintype.bijective_iff_injective_and_card _).2 ⟨planeWave_injective, AddChar.card_eq.symm⟩

@[simp]
theorem planeWaveAddEquiv_apply (q : Fin d → ZMod N) : planeWaveAddEquiv q = planeWave q :=
  rfl

/-- **The multiples of a plane wave are the plane waves of the multiples**:
`ψ_{q'} ∈ ℤψ_q ↔ q' ∈ ℤq`. -/
theorem planeWave_mem_zmultiples_iff {q q' : Fin d → ZMod N} :
    planeWave q' ∈ AddSubgroup.zmultiples (planeWave q) ↔ q' ∈ AddSubgroup.zmultiples q := by
  simp only [AddSubgroup.mem_zmultiples_iff, ← planeWaveAddEquiv_apply, ← map_zsmul,
    planeWaveAddEquiv.injective.eq_iff]

end PlaneWave

/-! ### The momenta of the multiples -/

section Momentum

variable {ι : Type*} {N : ℕ} [NeZero N]

/-- **Two momenta of the torus differ by a period exactly when their labels agree**, up to an
integer multiple: `p_{q'} - k p_q ∈ 2πℤ^ι ↔ q' = k q`. -/
theorem torusMomentum_sub_zsmul_mem_cubicLattice_iff {q q' : ι → ZMod N} {k : ℤ} :
    torusMomentum q' - k • torusMomentum q ∈ cubicLattice ι π ↔ q' = k • q := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [mem_cubicLattice, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.smul_apply, ← sub_eq_zero, ← ZMod.coe_valMinAbs (q' i), ← ZMod.coe_valMinAbs (q i),
    zsmul_eq_mul, ← Int.cast_mul, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [PiLp.sub_apply, PiLp.smul_apply, torusMomentum_apply, zsmul_eq_mul]
  have hform : 2 * π * ((q' i).valMinAbs : ℝ) / N - k * (2 * π * (q i).valMinAbs / N) =
      (2 * π / N) * ((q' i).valMinAbs - k * (q i).valMinAbs) := by ring
  rw [hform]
  refine exists_congr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' : ((q' i).valMinAbs - k * (q i).valMinAbs : ℝ) = N * m := by
      field_simp at h
      linarith
    exact_mod_cast h'
  · have h' : ((q' i).valMinAbs - k * (q i).valMinAbs : ℝ) = N * m := by exact_mod_cast h
    rw [h']
    field_simp

/-- **The momenta in `ℤp + 2πℤ^ι` are those of the multiples of the label**: the momentum of `q'`
lies in `ℤp_q + 2πℤ^ι` (`momentumMultiples`) iff `q' ∈ ℤq`. -/
theorem torusMomentum_mem_momentumMultiples_iff {q q' : ι → ZMod N} :
    torusMomentum q' ∈ momentumMultiples (torusMomentum q) ↔ q' ∈ AddSubgroup.zmultiples q := by
  simp only [momentumMultiples, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff,
    exists_exists_eq_and]
  refine ⟨fun ⟨k, z, hz, h⟩ ↦ ⟨k, ?_⟩, fun ⟨k, h⟩ ↦ ⟨k, _, ?_, add_sub_cancel _ _⟩⟩
  · rw [← torusMomentum_sub_zsmul_mem_cubicLattice_iff.1 (by rwa [← h, add_sub_cancel_left])]
  · exact torusMomentum_sub_zsmul_mem_cubicLattice_iff.2 h.symm

variable [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mean off `ℤp + 2πℤ^ι` is the mean over the labels off `ℤq`**:
`torusMean (ℤp_q + 2πℤ^ι) f N = N^{-#ι} Σ_{q' ∉ ℤq} f(p_{q'})`. -/
theorem torusMean_momentumMultiples_torusMomentum (q : ι → ZMod N)
    (f : EuclideanSpace ℝ ι → E) :
    torusMean (momentumMultiples (torusMomentum q)) f N =
      ((N : ℝ) ^ Fintype.card ι)⁻¹ •
        ∑ q' with q' ∉ AddSubgroup.zmultiples q, f (torusMomentum q') := by
  classical
  rw [torusMean, sum_filter]
  congr 1
  refine sum_congr rfl fun q' _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_compl_iff, SetLike.mem_coe,
    torusMomentum_mem_momentumMultiples_iff]

end Momentum

/-- **A sum over the characters off `ℤψ_q` is `N^d` times the mean over the momenta off
`ℤp + 2πℤ^d`** (Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`):
for `g` on the characters and `f` on the momenta with `f(p_{q'}) = g(ψ_{q'})` at every label
`q' ∉ ℤq`,
`Σ_{χ ∉ ℤψ_q} g(χ) = N^d torusMean (ℤp_q + 2πℤ^d) f N`. -/
theorem sum_not_mem_zmultiples_planeWave_eq_torusMean {d N : ℕ} [NeZero N] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Fin d → ZMod N)
    (g : AddChar (Fin d → ZMod N) ℂ → E) (f : EuclideanSpace ℝ (Fin d) → E)
    (hfg : ∀ q' ∉ AddSubgroup.zmultiples q, f (torusMomentum q') = g (planeWave q')) :
    ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g χ =
      ((N : ℝ) ^ d) • torusMean (momentumMultiples (torusMomentum q)) f N := by
  classical
  have hN : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  rw [torusMean_momentumMultiples_torusMomentum, Fintype.card_fin, smul_smul,
    mul_inv_cancel₀ hN, one_smul, sum_filter, sum_filter]
  refine Fintype.sum_equiv planeWaveAddEquiv.toEquiv.symm _ _ fun χ ↦ ?_
  obtain ⟨q', rfl⟩ := planeWaveAddEquiv.surjective χ
  rw [show planeWaveAddEquiv.toEquiv.symm (planeWaveAddEquiv q') = q' from
    planeWaveAddEquiv.symm_apply_apply q']
  simp only [planeWaveAddEquiv_apply, planeWave_mem_zmultiples_iff]
  split_ifs with h
  · rfl
  · exact (hfg q' h).symm

end CoreLean.WilsonLoop
