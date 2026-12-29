module

public import CoreLean.WilsonLoop.Core.TorusMomentumPolarisation
public import CoreLean.WilsonLoop.Core.TorusStencil
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

/-!
# Fibre symbols of families of operators on tori

Supplement `S-sec:symbols`, "Symbols": the Bloch fibres of the local operators at `U = 1` are
"the infinite-volume symbols", read at the quasi-momenta of the torus.  For a family of tori
`(ℤ/K_m)^d` acting on `X m`, `Y m` with fundamental charts whose cells do not depend on `m`,
`HasFibreSymbol l c c' T s` says that eventually along a filter `l` the fibre of `T m` at the plane
wave of every label `q` is `s(p)` at the momentum `p = 2πq̃/K_m` of `q` (`torusMomentum`), a
function of the momentum alone, the same on all the tori.  The fibres compose
(`IsIntertwiningMap.blochFibre_comp`), so the symbols of the operators which commute with the
translations do (`HasFibreSymbol.comp`), and so do their inverses (`HasFibreSymbol.ringInverse`,
`IsIntertwiningMap.blochFibre_ringInverse`); they add (`HasFibreSymbol.add`), scale
(`HasFibreSymbol.smul`) and subtract (`HasFibreSymbol.sub`), and the identity has the identity
symbol (`HasFibreSymbol.id`).

The symbol comes from the kernel: `HasLimitKernel l c c' T κ` (`Core/TorusStencil.lean`) says that
eventually the kernel of `T m` in the charts (`Representation.chartKernel`) is `κ` at the
representatives `h̃ ∈ (-K_m/2, K_m/2]^d` of the translations, and a finitely supported limit
kernel has the symbol `Σ_k e^{ip·k} κ(k)` (`HasLimitKernel.hasFibreSymbol`, `kernelSymbol`), a
continuous function of the momentum (`continuous_kernelSymbol`), periodic modulo `2π ℤ^d`
(`kernelSymbol_add_of_mem_cubicLattice`).

## Main definitions

* `HasFibreSymbol l c c' T s`: eventually along `l`, the fibre of `T m` at the plane wave of every
  label `q` of the torus is `s` at the momentum of `q`.
* `intPhase p m`: the phase `e^{ip·m}` of an integer vector `m` at the momentum `p`.
* `kernelSymbol S κ`: the trigonometric polynomial `p ↦ Σ_{k ∈ S} e^{ip·k} κ(k)`.

## Main statements

* `HasFibreSymbol.id`, `HasFibreSymbol.comp`, `HasFibreSymbol.ringInverse`, `HasFibreSymbol.add`,
  `HasFibreSymbol.smul`, `HasFibreSymbol.sub`.
* `HasFibreSymbol.eventually_blochFibre_zero`: the fibre at the trivial character is the symbol at
  `0`.
* `HasFibreSymbol.comp_funLeft_snd`, `HasFibreSymbol.funLeft_comp`: the symbols of the fields
  with components `ι × X`, read on the fields on `X`.
* `HasLimitKernel.hasFibreSymbol`: a finitely supported limit kernel gives a fibre symbol.
* `continuous_kernelSymbol`, `kernelSymbol_add_of_mem_cubicLattice`: the symbol of a kernel is
  continuous and periodic modulo `2π ℤ^d` (`intPhase_add_of_mem_cubicLattice`).
* `star_exp_I_mul_sum`: the conjugate of the phase `e^{ip·k}` is the phase `e^{i(-p)·k}`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The phase `e^{ip·m}` of an integer vector `m ∈ ℤ^d` at the momentum `p`**: the value at the
translation by `m` of the plane wave of momentum `p` on `ℤ^d`, the building block of the symbols
of the operators of finite range (`kernelSymbol`). -/
def intPhase {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) : ℂ :=
  Complex.exp (Complex.I * ∑ i, (p i * m i : ℝ))

theorem intPhase_def {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    intPhase p m = Complex.exp (Complex.I * ∑ i, (p i * m i : ℝ)) :=
  rfl

@[fun_prop]
theorem continuous_intPhase {d : ℕ} (m : Fin d → ℤ) :
    Continuous fun p : EuclideanSpace ℝ (Fin d) ↦ intPhase p m := by
  unfold intPhase
  fun_prop

/-- **The phases of the integer vectors are periodic modulo `2π ℤ^d`**:
`e^{i(p + ℓ)·m} = e^{ip·m}` for `ℓ ∈ 2π ℤ^d` and `m ∈ ℤ^d`. -/
theorem intPhase_add_of_mem_cubicLattice {d : ℕ} (p : EuclideanSpace ℝ (Fin d))
    {ℓ : EuclideanSpace ℝ (Fin d)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π)
    (m : Fin d → ℤ) : intPhase (p + ℓ) m = intPhase p m := by
  choose n hn using EuclideanSpace.mem_cubicLattice.1 hℓ
  have : Complex.I * ∑ i, ((p + ℓ) i * m i : ℝ) =
      Complex.I * ∑ i, (p i * m i : ℝ) + (∑ i, n i * m i : ℤ) * (2 * π * Complex.I) := by
    simp only [PiLp.add_apply, ← hn, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_intCast, Complex.ofReal_ofNat, Int.cast_sum, Int.cast_mul, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [intPhase, intPhase, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **The phase of an integer multiple**: `e^{i(εp)·m} = e^{ip·(εm)}`. -/
theorem intPhase_zsmul {d : ℕ} (ε : ℤ) (p : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    intPhase (ε • p) m = intPhase p (ε • m) := by
  simp only [intPhase, PiLp.smul_apply, Pi.smul_apply, zsmul_eq_mul, Int.cast_mul]
  congr 3
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring

/-- **The conjugate phase**: `star e^{ip·k} = e^{i(-p)·k}` for `k ∈ ℤ^d`. -/
theorem star_exp_I_mul_sum {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) (k : Fin d → ℤ) :
    star (Complex.exp (Complex.I * ∑ i, (p i * k i : ℝ))) =
      Complex.exp (Complex.I * ∑ i, ((-p) i * k i : ℝ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, PiLp.neg_apply, neg_mul,
    Complex.ofReal_neg, Finset.sum_neg_distrib, mul_neg]

/-! ### Fibre symbols along a family of tori -/

section HasFibreSymbol

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' D'' V W U : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] {X Y Z : ι → Type*}
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Z m)]

variable (l) in
/-- **A family of operators on tori has the fibre symbol `s`** (Supplement `S-sec:symbols`,
"Symbols"): for the tori `(ℤ/K_m)^d` acting on `X m`, `Y m` with fundamental charts `c m`, `c' m`
whose cells `D`, `D'` do not depend on `m`, eventually along `l` the Bloch fibre of `T m` at the
plane wave of every label `q` is `s` at the momentum `2πq̃/K_m` of `q` (`torusMomentum`). -/
def HasFibreSymbol (c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m))
    (c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m))
    (T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W))
    (s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)) : Prop :=
  ∀ᶠ m in l, ∀ q : Fin d → ZMod (K m),
    blochFibre (c m) (c' m) (planeWave q) (T m) = s (torusMomentum q)

variable {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
  {c'' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D'' (Z m)}

variable (l c) in
/-- **The identity has the identity symbol.** -/
theorem HasFibreSymbol.id :
    HasFibreSymbol l c c (fun _ ↦ (LinearMap.id : (X _ → V) →ₗ[ℂ] (X _ → V)))
      fun _ ↦ LinearMap.id :=
  Eventually.of_forall fun _ _ ↦ blochFibre_id _ _

/-- **The symbol of a composite of operators commuting with the translations is the composite of
the symbols** (`IsIntertwiningMap.blochFibre_comp`). -/
theorem HasFibreSymbol.comp {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {T' : ∀ m, (Y m → W) →ₗ[ℂ] (Z m → U)} {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {s' : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D'' → U)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c' c'' T' s')
    (hT : ∀ᶠ m in l, (translation ℂ V (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ W (Fin d → ZMod (K m)) (Y m)) (T m)) :
    HasFibreSymbol l c c'' (fun m ↦ T' m ∘ₗ T m) fun p ↦ s' p ∘ₗ s p := by
  filter_upwards [h, h', hT] with m hm hm' hTm q
  rw [hTm.blochFibre_comp, hm, hm']

/-- **The symbol of the inverse of an operator commuting with the translations is the inverse of
the symbol** (Supplement `S-sec:symbols`, "Symbols": "inverses ... are taken fibrewise";
`IsIntertwiningMap.blochFibre_ringInverse`). -/
theorem HasFibreSymbol.ringInverse {T : ∀ m, Module.End ℂ (X m → V)}
    {s : EuclideanSpace ℝ (Fin d) → Module.End ℂ (D → V)} (h : HasFibreSymbol l c c T s)
    (hT : ∀ᶠ m in l, (translation ℂ V (Fin d → ZMod (K m)) (X m)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K m)) (X m)) (T m))
    (hU : ∀ᶠ m in l, IsUnit (T m)) :
    HasFibreSymbol l c c (fun m ↦ Ring.inverse (T m)) fun p ↦ Ring.inverse (s p) := by
  filter_upwards [h, hT, hU] with m hm hTm hUm q
  rw [hTm.blochFibre_ringInverse hUm, hm]

/-- **Symbols add** (`blochFibre_add`). -/
theorem HasFibreSymbol.add {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c c' T' s') :
    HasFibreSymbol l c c' (fun m ↦ T m + T' m) fun p ↦ s p + s' p := by
  filter_upwards [h, h'] with m hm hm' q
  rw [blochFibre_add, hm, hm']

/-- **Symbols scale** (`blochFibre_smul`). -/
theorem HasFibreSymbol.smul {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (a : ℂ) : HasFibreSymbol l c c' (fun m ↦ a • T m) fun p ↦ a • s p := by
  filter_upwards [h] with m hm q
  rw [blochFibre_smul, hm]

/-- **Symbols subtract** (`HasFibreSymbol.add`, `HasFibreSymbol.smul`). -/
theorem HasFibreSymbol.sub {T T' : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (h' : HasFibreSymbol l c c' T' s') :
    HasFibreSymbol l c c' (fun m ↦ T m - T' m) fun p ↦ s p - s' p := by
  simpa only [sub_eq_add_neg, neg_one_smul] using h.add (h'.smul (-1))

/-- **The fibre at the trivial character is the symbol at `0`**: the label `0` has the momentum
`0` (`torusMomentum_zero`). -/
theorem HasFibreSymbol.eventually_blochFibre_zero {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s) :
    ∀ᶠ m in l, blochFibre (c m) (c' m) (planeWave 0) (T m) = s 0 := by
  filter_upwards [h] with m hm
  rw [hm 0, torusMomentum_zero]

section Components

attribute [local instance] AddAction.prodSnd

variable {ι' : Type*}

/-- **A fibre symbol of the fields with components `ι' × X`, read on the fields on `X`**: if `T`
has the symbol `s` in the charts `c m` read on `ι' × X m` (`FundamentalChart.prodSnd`), then
`T ∘ (f ↦ f ∘ Prod.snd)` has the symbol `s ∘ (v ↦ v ∘ Prod.snd)` in the charts `c m`
(`blochFibre_comp_funLeft_snd`).  The stencils of the fields on the sites, such as the gradient
of the `0`-forms, are read on the fields `Unit × X → V` with one component. -/
theorem HasFibreSymbol.comp_funLeft_snd {T : ∀ m, (ι' × X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (ι' × D → V) →ₗ[ℂ] (D' → W)}
    (h : HasFibreSymbol l (fun m ↦ (c m).prodSnd ι') c' T s) :
    HasFibreSymbol l c c' (fun m ↦ T m ∘ₗ LinearMap.funLeft ℂ V Prod.snd)
      fun p ↦ s p ∘ₗ LinearMap.funLeft ℂ V Prod.snd := by
  filter_upwards [h] with m hm q
  rw [blochFibre_comp_funLeft_snd, hm]

/-- **A fibre symbol to the fields with components `ι' × Y`, read at one component**: if `T`
has the symbol `s` in the charts `c' m` read on `ι' × Y m`, then `(f ↦ f (i, ·)) ∘ T` has the
symbol `(v ↦ v (i, ·)) ∘ s` in the charts `c' m` (`blochFibre_funLeft_comp`). -/
theorem HasFibreSymbol.funLeft_comp {T : ∀ m, (X m → V) →ₗ[ℂ] (ι' × Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (ι' × D' → W)}
    (h : HasFibreSymbol l c (fun m ↦ (c' m).prodSnd ι') T s) (i : ι') :
    HasFibreSymbol l c c' (fun m ↦ LinearMap.funLeft ℂ W (fun y : Y m ↦ (i, y)) ∘ₗ T m)
      fun p ↦ LinearMap.funLeft ℂ W (fun d' : D' ↦ (i, d')) ∘ₗ s p := by
  filter_upwards [h] with m hm q
  rw [blochFibre_funLeft_comp, hm]

end Components

end HasFibreSymbol

/-! ### Limit kernels -/

section LimitKernel

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [Fintype D] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : ι → Type*} [∀ m, DecidableEq (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]

/-- **The symbol of a kernel on `ℤ^d` supported in `S`**: the trigonometric polynomial
`p ↦ Σ_{k ∈ S} e^{ip·k} κ(k)`, `κ(k)` the operator on the functions on the cells with the kernel
`κ k` (`cellOperator`).  It is the infinite-volume form of the symbols `Σ_x K(x) e^{ip·x̃}` of the
kernels on a torus of `Core/KernelSymbol.lean`, for a kernel of finite range between cells. -/
def kernelSymbol (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W)
    (p : EuclideanSpace ℝ (Fin d)) : (D → V) →ₗ[ℂ] (D' → W) :=
  ∑ k ∈ S, intPhase p k • cellOperator (κ k)

/-- **The symbol of a finitely supported kernel is continuous**, for every topology on the
operators on the cells for which the addition and the scalar multiplication are continuous (for
instance that of a finite-dimensional space). -/
theorem continuous_kernelSymbol [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((D → V) →ₗ[ℂ] (D' → W))] [ContinuousSMul ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W) :
    Continuous (kernelSymbol S κ) := by
  unfold kernelSymbol
  fun_prop

/-- **The symbol of a kernel on `ℤ^d` is periodic** modulo `2π ℤ^d`
(`intPhase_add_of_mem_cubicLattice`). -/
theorem kernelSymbol_add_of_mem_cubicLattice (S : Finset (Fin d → ℤ))
    (κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W) (p : EuclideanSpace ℝ (Fin d))
    {ℓ : EuclideanSpace ℝ (Fin d)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin d) π) :
    kernelSymbol S κ (p + ℓ) = kernelSymbol S κ p := by
  simp only [kernelSymbol, intPhase_add_of_mem_cubicLattice p hℓ]

/-- **A finitely supported limit kernel gives a fibre symbol**: if the tori grow and the limit
kernel `κ` vanishes off a finite set `S`, the fibres of `T` at the plane waves are eventually the
symbol `Σ_{k ∈ S} e^{ip·k} κ(k)` of `κ` at the momenta (`blochFibre_eq_sum`,
`planeWave_apply_eq_exp_torusMomentum`, `ZMod.sum_comp_valMinAbs_eq_sum`). -/
theorem HasLimitKernel.hasFibreSymbol {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W}
    (h : HasLimitKernel l c c' T κ) (hK : Tendsto K l atTop) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, κ k = 0) : HasFibreSymbol l c c' T (kernelSymbol S κ) := by
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ k ∈ S, ∀ i, |k i| ≤ R :=
    ⟨S.sup fun k : Fin d → ℤ ↦ ∑ i, (k i).natAbs, fun k hk i ↦ by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact (Finset.single_le_sum (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun k : Fin d → ℤ ↦ ∑ i, (k i).natAbs) hk)⟩
  filter_upwards [h, hK.eventually_ge_atTop (2 * R + 1)] with m hm hKm q
  rw [blochFibre_eq_sum, kernelSymbol]
  refine (Fintype.sum_congr _ _ fun a ↦ ?_).trans (ZMod.sum_comp_valMinAbs_eq_sum
    (f := fun k ↦ Complex.exp (Complex.I * ∑ i, (torusMomentum q i * k i : ℝ)) •
      cellOperator (κ k)) (fun k hk i ↦ ?_) fun k hk ↦ by simp [hS k hk])
  · rw [planeWave_apply_eq_exp_torusMomentum,
      show chartKernel (c m) (c' m) (T m) a = κ _ from funext₂ (hm a)]
  · have := hR k hk i
    have : (2 * R + 1 : ℤ) ≤ K m := by exact_mod_cast hKm
    linarith

end LimitKernel

end CoreLean.WilsonLoop
