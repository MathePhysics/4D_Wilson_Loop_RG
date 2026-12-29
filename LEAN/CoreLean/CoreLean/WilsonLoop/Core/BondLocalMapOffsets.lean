module

public import CoreLean.RelativeAverageTransfer
public import CoreLean.WilsonLoop.Core.BondLocalMapComp
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.DependsOn

/-!
# Bond-local maps given by one formula on every torus

Supplement `S-sec:symbols` ("Symbols"): the local operators of the lattice have one stencil for
all the tori, hence symbols; the mechanism behind is Core `prop:relative-average`(viii) ("One
function for all scales").  The local operators of the lattice (the current, the covariant
differences, the plaquette variables) are given on every torus `(ℤ/n)^4` by one formula `G` of the
values of the field at the bonds `(κ, x + w)`, `w ∈ ℤ^4` an integer offset, which reads only the
offsets in the box `[-R, R]^4` (`DependsOn G (offsetBox ι R)`).  Such a family has one stencil for
all the tori: the stencil of its member on the torus of side `2R + 1`, read at the origin
(`BondLocalMapStencil.ofTorus`), whose slots are all the bonds of that torus, at the offsets of
their signed representatives (`ZMod.piValMinAbs`).  On the torus of side `2R + 1` the signed
representatives of the offsets in the box are the offsets themselves, so the formula reads the
same values on both tori (`BondLocalMapStencil.isStencilOf_ofTorus`, for any decimation).  The
stencil is as regular at `0` as the member on the small torus
(`BondLocalMapStencil.isRegular_ofTorus`).  A linear family given by such a formula is, on every
torus, one `stencilOp` followed by a pull-back, with shifts and coefficients independent of the
torus (`eq_funLeft_comp_stencilOp_of_dependsOn`).

For a family of linear operators whose coefficients vary with a second field, see
`isDecimatedBondLocalStencil_of_reference` in `CoreLean.WilsonLoop.Core.ReferenceBondStencil`.
It reads the matrix entries in cell charts on a reference torus.

## Main definitions

* `offsetBox ι R`: the box `[-R, R]^4` of integer offsets, for the fields with components `ι`.
* `BondLocalMapStencil.ofTorus F`: the stencil of a map `F` of the fields of a torus, read at the
  origin.

## Main statements

* `BondLocalMapStencil.isStencilOf_ofTorus`: a map given by a formula reading the box has the
  stencil of the member of the family on the torus of side `2R + 1`, decimated as the map is;
  `BondLocalMapStencil.isStencilOf_one_ofTorus`, the undecimated case.
* `BondLocalMapStencil.isRegular_ofTorus`: that stencil is regular if the member is.
* `sum_sum_single_piValMinAbs_apply`: the field of the values in the box, as a sum over the
  torus of side `2R + 1`.
* `eq_funLeft_comp_stencilOp_of_dependsOn`: the linear case, as a `stencilOp` followed by a
  pull-back.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
* Core (`BALABAN_CORE.tex`) `prop:relative-average`(viii).
-/

@[expose] public section

open AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The box of integer offsets -/

section OffsetBox

variable (ι : Type*)

/-- **The box `[-R, R]^4` of integer offsets**, for the fields with components `ι` (the
directions of the bonds, for the fields of the bonds): the points `(κ, w)` with `|w_i| ≤ R`.  A
formula `G` of the values at the integer offsets reads the box only if
`DependsOn G (offsetBox ι R)`. -/
def offsetBox (R : ℕ) : Set (ι × (Fin 4 → ℤ)) :=
  {b | ∀ i, |b.2 i| ≤ R}

variable {ι}

@[simp]
theorem mem_offsetBox {R : ℕ} {b : ι × (Fin 4 → ℤ)} : b ∈ offsetBox ι R ↔ ∀ i, |b.2 i| ≤ R :=
  Iff.rfl

theorem offsetBox_mono {R R' : ℕ} (h : R ≤ R') : offsetBox ι R ⊆ offsetBox ι R' :=
  fun _ hb i ↦ (hb i).trans (by exact_mod_cast h)

/-- **The box `[-h, 3h + 1]^4` of the averages of the blocks of side `2h + 1`**
(`RelativeAverage.InR`) lies in the box `[-(3h + 1), 3h + 1]^4`. -/
theorem setOf_inR_subset_offsetBox (h : ℕ) :
    {b : ι × (Fin 4 → ℤ) | RelativeAverage.InR h b.2} ⊆ offsetBox ι (3 * h + 1) := fun b hb i ↦ by
  have := hb i
  rw [abs_le]
  push_cast
  omega

end OffsetBox

/-- **The offsets of the box are the offsets of the points of the torus of side `2R + 1`**: the
signed representatives of the residues of `w ∈ [-R, R]^4` are `w`. -/
theorem piValMinAbs_intCast_of_abs_le {R : ℕ} {w : Fin 4 → ℤ} (hw : ∀ μ, |w μ| ≤ R) :
    ZMod.piValMinAbs (fun μ ↦ (w μ : ZMod (2 * R + 1))) = w :=
  ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun μ ↦ by push_cast; linarith [hw μ]

/-! ### The stencil of a map on a small torus -/

namespace BondLocalMapStencil

variable {E W : Type*}

/-- **The stencil of a map of the fields of the torus `(ℤ/s)^4`, read at the origin**: its slots
are the bonds `(κ, y)` of the torus, at the offsets `ỹ = (valMinAbs y_i)_i ∈ (-s/2, s/2]^4` of
their signed representatives, and its coefficient `C_μ` is the value of `F` at the bond `(μ, 0)`.
The values of `F` are the fields of a torus `(ℤ/s')^4`, which may be another one: the averages go
to a coarser lattice. -/
@[simps]
def ofTorus {s s' : ℕ} [NeZero s]
    (F : (Fin 4 × Site s → E) → PiLp 2 (fun _ : Fin 4 × Site s' ↦ W)) :
    BondLocalMapStencil (Fin 4 × Unit) E W where
  J := Fin 4 × Site s
  κ := Prod.fst
  w j := ZMod.piValMinAbs j.2
  C d Z := (F Z).ofLp (d.1, 0)

attribute [local instance] AddAction.prodSnd in
/-- **A map given by a formula reading the box has the stencil of the torus of side `2R + 1`**
(Supplement `S-sec:symbols`; Core `prop:relative-average`(viii), "One function for all scales"):
if the value of `F(X)` at the bond `(μ, y)` of the torus `(ℤ/n')^4` is `G_μ` of the values
`X(κ, ι(y) + w)` of the field of `(ℤ/n)^4` at the integer offsets `w`, `G_μ` reading the offsets in
`[-R, R]^4` only, `ι` scaling the offsets by `k` and fixing the origin, and the map `F_s` of the
fields of the torus of side `s = 2R + 1`, with values on any torus `(ℤ/s')^4`, is given at the
origin by the same formula, then `F` has the stencil of `F_s` (`ofTorus`), decimated by `k`: the
signed representatives of the offsets in the box on `(ℤ/s)^4` are the offsets themselves
(`piValMinAbs_intCast_of_abs_le`). -/
theorem isStencilOf_ofTorus {R : ℕ} {G : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → E) → W}
    (hG : ∀ μ, DependsOn (G μ) (offsetBox (Fin 4) R))
    {s' : ℕ} {Fs : (Fin 4 × Site (2 * R + 1) → E) → PiLp 2 (fun _ : Fin 4 × Site s' ↦ W)}
    (hFs : ∀ X μ, (Fs X).ofLp (μ, 0) =
      G μ fun b ↦ X (b.1, fun i ↦ (b.2 i : ZMod (2 * R + 1))))
    {k : ℤ} {n n' : ℕ} {ι : Site n' → Site n} (hι : IsScaling k ι) (hι₀ : ι 0 = 0)
    {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Fin 4 × Site n' ↦ W)}
    (hF : ∀ X μ y, (F X).ofLp (μ, y) = G μ fun b ↦ X (b.1, ι y + fun i ↦ (b.2 i : ZMod n))) :
    (ofTorus Fs).IsStencilOf k F := by
  refine ⟨ι, hι, hι₀, fun X y d ↦ ?_⟩
  rw [FundamentalChart.prodSnd_equiv_apply, FundamentalChart.self_equiv_apply, hF]
  refine (hG d.1 fun b hb ↦ ?_).trans (hFs _ d.1).symm
  change _ = X (b.1, ι y + fun i ↦
    (ZMod.piValMinAbs (fun μ ↦ (b.2 μ : ZMod (2 * R + 1))) i : ZMod n))
  rw [piValMinAbs_intCast_of_abs_le hb]

/-- **A map given by a formula reading the box has the stencil of the torus of side `2R + 1`**,
undecimated: the case `k = 1`, `ι = id` of `isStencilOf_ofTorus`. -/
theorem isStencilOf_one_ofTorus {R : ℕ} {G : Fin 4 → (Fin 4 × (Fin 4 → ℤ) → E) → W}
    (hG : ∀ μ, DependsOn (G μ) (offsetBox (Fin 4) R))
    {s' : ℕ} {Fs : (Fin 4 × Site (2 * R + 1) → E) → PiLp 2 (fun _ : Fin 4 × Site s' ↦ W)}
    (hFs : ∀ X μ, (Fs X).ofLp (μ, 0) =
      G μ fun b ↦ X (b.1, fun i ↦ (b.2 i : ZMod (2 * R + 1))))
    {n : ℕ} {F : (Fin 4 × Site n → E) → PiLp 2 (fun _ : Fin 4 × Site n ↦ W)}
    (hF : ∀ X μ x, (F X).ofLp (μ, x) = G μ fun b ↦ X (b.1, x + fun i ↦ (b.2 i : ZMod n))) :
    (ofTorus Fs).IsStencilOf 1 F :=
  isStencilOf_ofTorus hG hFs (ι := id) (fun _ _ ↦ by simp) rfl hF

/-- **The stencil of a map on a small torus is as regular as the map**: its coefficients are the
values of `F` at the bonds `(μ, 0)`. -/
theorem isRegular_ofTorus [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {s s' : ℕ} [NeZero s] [NeZero s'] {k : WithTop ℕ∞}
    {F : (Fin 4 × Site s → E) → PiLp 2 (fun _ : Fin 4 × Site s' ↦ W)} (hF : ContDiffAt ℝ k F 0)
    (h₀ : F 0 = 0) : (ofTorus F).IsRegular k where
  contDiffAt d :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 × Site s' ↦ W) (d.1, 0)).contDiff.contDiffAt.comp 0 hF
  map_zero d := congrArg (fun f : PiLp 2 (fun _ : Fin 4 × Site s' ↦ W) ↦ f.ofLp (d.1, 0)) h₀

end BondLocalMapStencil

/-! ### Linear maps given by one formula reading the box -/

section Linear

variable {𝕜 ι ι' Y V W : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid V]

/-- **The field of the values in the box, as a sum over the torus of side `2R + 1`**: the sum,
over the points `p` of `(ℤ/(2R+1))^4` and the components `i`, of the fields with the one value
`f(i, x + p̃)` at `(i, p̃)`, `p̃` the signed representative of `p`, takes at a point `b` of the box
`[-R, R]^4` the value `f(b.1, x + b.2)`. -/
theorem sum_sum_single_piValMinAbs_apply {R n : ℕ} (f : ι × Site n → V) (x : Site n)
    {b : ι × (Fin 4 → ℤ)} (hb : b ∈ offsetBox ι R) :
    (∑ p : Site (2 * R + 1), ∑ i, (Pi.single (i, ZMod.piValMinAbs p)
      (f (i, x + fun μ ↦ (ZMod.piValMinAbs p μ : ZMod n))) : ι × (Fin 4 → ℤ) → V)) b =
      f (b.1, x + fun μ ↦ (b.2 μ : ZMod n)) := by
  obtain ⟨i, w⟩ := b
  have hw : ZMod.piValMinAbs (fun μ ↦ (w μ : ZMod (2 * R + 1))) = w :=
    piValMinAbs_intCast_of_abs_le hb
  simp only [Finset.sum_apply, Pi.single_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem (fun μ ↦ (w μ : ZMod (2 * R + 1))) (Finset.mem_univ _)
      fun p _ hp ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦
        hp (by rw [← ZMod.intCast_piValMinAbs p, ← h.2]),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj ↦ ite_eq_right fun h ↦ hj h.1.symm,
    ite_eq_left ⟨rfl, hw.symm⟩, hw]

variable [Semiring 𝕜] [Module 𝕜 V] [AddCommMonoid W] [Module 𝕜 W]

/-- **A linear map given by one linear formula reading the box is a stencil followed by a
pull-back** (Supplement `S-sec:symbols`; `stencilOp`, `LinearMap.funLeft`): if `T f` at `y` is
`G_{i'}` of the values `f(i, x + w)` at the integer offsets `w`, with `(i', x) = g(y)` and `G_{i'}`
linear and reading the offsets in `[-R, R]^4` only, then `T` is the stencil with the shifts the
points `p` of the torus of side `2R + 1` at their signed representatives `p̃`
(`ZMod.piValMinAbs`) and the coefficients `A(p, i', i) = G_{i'}` of the field with the value at
`(i, p̃)` only, followed by a pull-back along `g` (e.g. a decimation).  The shifts and the
coefficients do not depend on the torus `(ℤ/n)^4`.

It serves the fibre symbols of the operators given by one local formula
(`exists_hasFibreSymbol_of_apply_eq_formula`), through those of a stencil followed by a decimation
(`exists_hasFibreSymbol_funLeft_comp_stencilOp`): the symbols of `C(1) = 1 - L³ ι_{b₀} L Q̃(1)`
(`exists_hasFibreSymbol_extend_bondProj_levelUnitData_one`) and of the gauge-fixing map `A(1)`
(`exists_hasFibreSymbol_extend_levelGaugeFixingMapOne`). -/
theorem eq_funLeft_comp_stencilOp_of_dependsOn {R : ℕ}
    {G : ι' → (ι × (Fin 4 → ℤ) → V) →ₗ[𝕜] W} (hG : ∀ i', DependsOn (G i') (offsetBox ι R))
    {n : ℕ} (g : Y → ι' × Site n) {T : (ι × Site n → V) →ₗ[𝕜] (Y → W)}
    (hT : ∀ f y, T f y = G (g y).1 fun b ↦ f (b.1, (g y).2 + fun μ ↦ (b.2 μ : ZMod n))) :
    T = LinearMap.funLeft 𝕜 W g ∘ₗ
      stencilOp (fun (p : Site (2 * R + 1)) μ ↦ (ZMod.piValMinAbs p μ : ZMod n))
        fun p i' i ↦
          G i' ∘ₗ LinearMap.single 𝕜 (fun _ : ι × (Fin 4 → ℤ) ↦ V) (i, ZMod.piValMinAbs p) := by
  refine LinearMap.ext fun f ↦ funext fun y ↦ ?_
  rw [hT, LinearMap.comp_apply, LinearMap.funLeft_apply, stencilOp_apply]
  simp only [LinearMap.comp_apply, ← map_sum, LinearMap.single_apply]
  exact hG _ fun b hb ↦ (sum_sum_single_piValMinAbs_apply f _ hb).symm

end Linear

end CoreLean.WilsonLoop
