module

public import CoreLean.WilsonLoop.Core.FibreSymbol

/-!
# The symbols of stencils on boxes

Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol".  On a lattice whose sites are
read in the cells of a coarser lattice of spacing `s`, the cells being the boxes
`{0, …, s - 1}^d` (up to a common offset), a stencil `Σ_r A(r) f(· + v_r)` with integer shifts has
an explicit symbol: the point `y + v_r` reached from a point `y` of a box lies in the box
`⌊(y + v_r)/s⌋` (`boxDiv`) at the point `(y + v_r) mod s` (`boxMod`), and the symbol at the
momentum `p` carries the phase `e^{ip·⌊(y + v_r)/s⌋}` of the boxes crossed (`boxStencilSymbol`):
`(σ(p) w)(b) = Σ_r e^{ip·⌊(y_b + v_r)/s⌋} Σ_i A(r, pr b, i) w(i, (y_b + v_r) mod s)`.  It is the
symbol `kernelSymbol` of the limit kernel `stencilKernel` of the stencil in charts affine in
integer coordinates (`kernelSymbol_stencilKernel_eq_boxStencilSymbol`), whatever the finite set of
translations over which that is summed (`kernelSymbol_eq_of_subset`).  It extends the symbol
`stencilSymbol` of `Core/StencilSymbol.lean` of the stencils on the one-point cells (`s = 1`, up
to the identification of the one-point box `Fin d → Fin 1` with `Unit`, which is not formalised
here); the target points `y_b` need not lie in the boxes, so that the stencils followed by a
decimation, such as the block averages, are covered.

The gradient of the `0`-forms is the first example (`boxGradientSymbol`):
`(σ(p) w)(μ, t) = a⁻¹ (e^{ip_μ [t_μ = s - 1]} w(t + e_μ mod s) - w(t))`, the forward difference in
the box with the phase `e^{ip_μ}` where it wraps; it is injective at the momenta `p ∉ 2πℤ^d`
(`boxGradientSymbol_injective`), whose phases `e^{ip_μ}` are not all `1`, and at the periods its
kernel is the constants (`ker_boxGradientSymbol_of_mem`).

## Main definitions

* `boxDiv s y`, `boxMod s y`: the box `⌊y/s⌋ ∈ ℤ^d` of an integer point and its position in the
  box.
* `boxStencilSymbol s pr y v A p`: the explicit symbol of a stencil on the boxes of side `s`.
* `boxGradientSymbol s a p`: the symbol of the gradient at the spacing `a`, on the boxes of side
  `s`.

## Main statements

* `eq_boxDiv_and_eq_boxMod_iff`: `y = s k + t` with `t` in the box exactly when `k = ⌊y/s⌋`,
  `t = y mod s`.
* `kernelSymbol_eq_of_subset`: the symbol of a kernel does not depend on the finite set of
  translations over which it is summed, as long as it contains the support.
* `kernelSymbol_comp_funLeft_snd`: the symbol of a kernel read on the fields with one component.
* `kernelSymbol_stencilKernel_eq_boxStencilSymbol`: the symbol of the limit kernel of a stencil in
  box charts is `boxStencilSymbol`.
* `boxGradientSymbol_apply_of_lt`, `boxGradientSymbol_apply_of_eq`: the gradient symbol is the
  forward difference inside the box, with the phase `e^{ip_μ}` at the wrap.
* `boxGradientSymbol_injective`, `boxGradientSymbol_injective_iff`: it is injective exactly at
  `p ∉ 2πℤ^d`, for `a ≠ 0`.
* `ker_boxGradientSymbol_of_mem`: at `p ∈ 2πℤ^d` its kernel is the constants.
* `EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one`: the periods are the momenta whose
  phases `e^{ip_μ}` are `1`.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-prop:top-level`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Representation

variable {d : ℕ}

/-! ### The boxes of the integer points -/

section Box

variable (s : ℕ)

/-- **The box of an integer point**: `⌊y/s⌋ ∈ ℤ^d`, componentwise. -/
def boxDiv (y : Fin d → ℤ) : Fin d → ℤ :=
  fun μ ↦ y μ / s

variable [NeZero s]

/-- **The position of an integer point in its box** `{0, …, s - 1}^d`: `y mod s`, componentwise. -/
def boxMod (y : Fin d → ℤ) : Fin d → Fin s :=
  fun μ ↦ ⟨(y μ % s).toNat, by
    have hs : (0 : ℤ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
    have := Int.emod_lt_of_pos (y μ) hs
    omega⟩

variable {s}

omit [NeZero s] in
@[simp]
theorem boxDiv_apply (y : Fin d → ℤ) (μ : Fin d) : boxDiv s y μ = y μ / s := rfl

@[simp]
theorem coe_boxMod_apply (y : Fin d → ℤ) (μ : Fin d) : ((boxMod s y μ : ℕ) : ℤ) = y μ % s :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast NeZero.ne s))

/-- `y = s ⌊y/s⌋ + (y mod s)`. -/
theorem mul_boxDiv_add_boxMod (y : Fin d → ℤ) (μ : Fin d) :
    s * boxDiv s y μ + (boxMod s y μ : ℤ) = y μ := by
  rw [boxDiv_apply, coe_boxMod_apply]
  exact Int.mul_ediv_add_emod _ _

/-- **The decomposition of an integer point into a box and a point of the box is unique**:
`y = s k + t` with `t ∈ {0, …, s - 1}^d` exactly when `k = ⌊y/s⌋` and `t = y mod s`. -/
theorem eq_boxDiv_and_eq_boxMod_iff {y k : Fin d → ℤ} {t : Fin d → Fin s} :
    (∀ μ, y μ = s * k μ + t μ) ↔ k = boxDiv s y ∧ t = boxMod s y := by
  have hs : (0 : ℤ) < s := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne s)
  have key (μ : Fin d) : y μ = s * k μ + t μ ↔ y μ / s = k μ ∧ y μ % s = t μ := by
    rw [Int.ediv_emod_unique hs]
    have := (t μ).isLt
    constructor
    · intro h; refine ⟨by linarith, by omega, by omega⟩
    · rintro ⟨h, -, -⟩; linarith
  simp only [key, forall_and, funext_iff, Fin.ext_iff, ← Int.natCast_inj, coe_boxMod_apply,
    boxDiv_apply]
  exact ⟨fun h ↦ ⟨fun μ ↦ (h.1 μ).symm, fun μ ↦ (h.2 μ).symm⟩,
    fun h ↦ ⟨fun μ ↦ (h.1 μ).symm, fun μ ↦ (h.2 μ).symm⟩⟩

/-- The integer points of a box are their own positions. -/
theorem boxMod_natCast (t : Fin d → Fin s) : boxMod s (fun μ ↦ (t μ : ℤ)) = t :=
  ((eq_boxDiv_and_eq_boxMod_iff (k := 0)).1 fun μ ↦ by simp).2.symm

/-- The integer points of a box lie in the box `0`. -/
theorem boxDiv_natCast (t : Fin d → Fin s) : boxDiv s (fun μ ↦ (t μ : ℤ)) = 0 :=
  ((eq_boxDiv_and_eq_boxMod_iff (t := t)).1 fun μ ↦ by simp).1.symm

end Box

/-! ### The symbols of kernels -/

section KernelSymbol

variable {D D' V W : Type*} [Fintype D] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

/-- **The symbol of a kernel does not depend on the set of translations** over which it is summed,
as long as that contains the support of the kernel. -/
theorem kernelSymbol_eq_of_subset {S S' : Finset (Fin d → ℤ)}
    {κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W} (hSS' : S ⊆ S') (hS : ∀ k ∈ S', k ∉ S → κ k = 0) :
    kernelSymbol S' κ = kernelSymbol S κ :=
  funext fun p ↦ (Finset.sum_subset hSS' fun k hk hkS ↦ by
    rw [hS k hk hkS, cellOperator_zero, smul_zero]).symm

/-- **The symbol of a kernel read on the fields with one component**: the kernel
`κ'(k, d', d) = κ(k, d', (∗, d))` of `T ∘ (f ↦ f ∘ Prod.snd)` (`HasLimitKernel.comp_funLeft_snd`)
has the symbol of `κ` composed with `f ↦ f ∘ Prod.snd`. -/
theorem kernelSymbol_comp_funLeft_snd {ι : Type*} [Unique ι] (S : Finset (Fin d → ℤ))
    (κ : (Fin d → ℤ) → D' → ι × D → V →ₗ[ℂ] W) (p : EuclideanSpace ℝ (Fin d)) :
    kernelSymbol S (fun k d' d ↦ κ k d' (default, d)) p =
      kernelSymbol S κ p ∘ₗ LinearMap.funLeft ℂ V Prod.snd := by
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  simp only [kernelSymbol, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.smul_apply, cellOperator_apply, LinearMap.funLeft_apply]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_
  rw [Fintype.sum_prod_type]
  simp

end KernelSymbol

/-! ### The symbols of stencils on boxes -/

section Stencil

variable {P ι ι' D' V W : Type*} [Fintype P] [Fintype ι] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (s : ℕ) [NeZero s]

/-- **The symbol of a stencil on the boxes of side `s`** (Supplement `S-sec:symbols`,
"Symbols"): with the target points `y_b ∈ ℤ^d` read from the corner of the box `0`, and the
components `pr b` of the targets,
`(σ(p) w)(b) = Σ_r e^{ip·⌊(y_b + v_r)/s⌋} Σ_i A(r, pr b, i) w(i, (y_b + v_r) mod s)`: the phase is
that of the box (`boxDiv`) in which the shifted point lies, and `w` is read at its position there
(`boxMod`).  It is the symbol of the limit kernel of the stencil in box charts
(`kernelSymbol_stencilKernel_eq_boxStencilSymbol`). -/
def boxStencilSymbol (pr : D' → ι') (y : D' → Fin d → ℤ) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) (p : EuclideanSpace ℝ (Fin d)) :
    (ι × (Fin d → Fin s) → V) →ₗ[ℂ] (D' → W) :=
  LinearMap.pi fun b ↦ ∑ r, ∑ i,
    Complex.exp (Complex.I * ∑ μ, (p μ * boxDiv s (y b + v r) μ : ℝ)) •
      (A r (pr b) i ∘ₗ LinearMap.proj (i, boxMod s (y b + v r)))

variable {s}

@[simp]
theorem boxStencilSymbol_apply (pr : D' → ι') (y : D' → Fin d → ℤ) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) (p : EuclideanSpace ℝ (Fin d)) (w : ι × (Fin d → Fin s) → V)
    (b : D') :
    boxStencilSymbol s pr y v A p w b = ∑ r, ∑ i,
      Complex.exp (Complex.I * ∑ μ, (p μ * boxDiv s (y b + v r) μ : ℝ)) •
        A r (pr b) i (w (i, boxMod s (y b + v r))) := by
  simp [boxStencilSymbol]

/-- **The symbol of the limit kernel of a stencil in box charts is `boxStencilSymbol`**: for the
charts `(h, t) ↦ s h̃ + t + c` of the boxes (the offsets `o(t) = t + c`), and the target points
`o'(b) = y_b + c`, the symbol `Σ_{k ∈ S} e^{ip·k} κ(k)` of the stencil kernel
(`stencilKernel`, `hasLimitKernel_stencilOp`, `hasLimitKernel_funLeft_comp_stencilOp`), over any
finite set `S` of translations off which it vanishes, is the explicit symbol: the only
translation `k` with `y_b + v_r = s k + t` for a point `t` of the box is `⌊(y_b + v_r)/s⌋`
(`eq_boxDiv_and_eq_boxMod_iff`). -/
theorem kernelSymbol_stencilKernel_eq_boxStencilSymbol {o : (Fin d → Fin s) → Fin d → ℤ}
    {c : Fin d → ℤ} (ho : ∀ t μ, o t μ = t μ + c μ) (pr : D' → ι') {o' : D' → Fin d → ℤ}
    (y : D' → Fin d → ℤ) (hy : ∀ b μ, o' b μ = y b μ + c μ) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[ℂ] W) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, stencilKernel s o pr o' v A k = 0) :
    kernelSymbol S (stencilKernel s o pr o' v A) = boxStencilSymbol s pr y v A := by
  classical
  funext p
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  -- sum over a set containing the boxes reached from `b`
  rw [← kernelSymbol_eq_of_subset (Finset.subset_union_left
    (s₂ := Finset.univ.image fun r ↦ boxDiv s (y b + v r))) fun k _ hk ↦ hS k hk,
    boxStencilSymbol_apply]
  have hcond (k : Fin d → ℤ) (t : Fin d → Fin s) (r : P) :
      (∀ μ, o' b μ + v r μ = s * k μ + o t μ) ↔
        k = boxDiv s (y b + v r) ∧ t = boxMod s (y b + v r) := by
    rw [← eq_boxDiv_and_eq_boxMod_iff]
    simp only [hy, ho, Pi.add_apply]
    exact forall_congr' fun μ ↦ by constructor <;> intro h <;> linarith
  simp only [kernelSymbol, intPhase, stencilKernel, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, cellOperator_apply, hcond,
    Finset.smul_sum, Fintype.sum_prod_type]
  -- the only box and point reached by the shift `v r` from `b`
  have hin (k : Fin d → ℤ) (i : ι) (z : ℂ) :
      ∑ t, ∑ r, z • (if k = boxDiv s (y b + v r) ∧ t = boxMod s (y b + v r) then A r (pr b) i
        else 0) (w (i, t)) =
      ∑ r, if k = boxDiv s (y b + v r) then z • A r (pr b) i (w (i, boxMod s (y b + v r)))
        else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [ite_and]
    split_ifs
    · rw [Finset.sum_eq_single_of_mem (boxMod s (y b + v r)) (Finset.mem_univ _)
        fun t _ ht ↦ by simp [ht]]
      simp
    · simp
  simp only [hin]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Finset.sum_ite_eq']

end Stencil

/-! ### The gradient -/

section Gradient

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {s : ℕ} [NeZero s]

/-- The point `t + e_μ` of `ℤ^d` above a point `t` of the box. -/
theorem boxDiv_add_single_of_lt {t : Fin d → Fin s} {μ : Fin d} (h : (t μ : ℕ) + 1 < s) :
    boxDiv s ((fun ν ↦ (t ν : ℤ)) + Pi.single μ 1) = 0 ∧
      boxMod s ((fun ν ↦ (t ν : ℤ)) + Pi.single μ 1) = Function.update t μ ⟨t μ + 1, h⟩ := by
  refine (eq_boxDiv_and_eq_boxMod_iff.1 fun ν ↦ ?_).imp Eq.symm Eq.symm
  rcases eq_or_ne ν μ with rfl | hν <;> simp [*]

/-- The point `t + e_μ` of `ℤ^d` above a point `t` on the last face of the box lies in the next
box, at the first face. -/
theorem boxDiv_add_single_of_eq {t : Fin d → Fin s} {μ : Fin d} (h : (t μ : ℕ) + 1 = s) :
    boxDiv s ((fun ν ↦ (t ν : ℤ)) + Pi.single μ 1) = Pi.single μ 1 ∧
      boxMod s ((fun ν ↦ (t ν : ℤ)) + Pi.single μ 1) =
        Function.update t μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩ := by
  refine (eq_boxDiv_and_eq_boxMod_iff.1 fun ν ↦ ?_).imp Eq.symm Eq.symm
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
    push_cast
    omega
  · simp [hν]

variable (s) in
/-- **The symbol of the gradient on the boxes of side `s`** (Supplement `S-sec:symbols`,
"Symbols"; Core `def:differences`(i), (v)), at the spacing `a`:
`(σ(p) w)(μ, t) = a⁻¹ (e^{ip·⌊(t + e_μ)/s⌋} w((t + e_μ) mod s) - w(t))`, the forward difference
in the box, with the phase `e^{ip_μ}` where it wraps (`boxGradientSymbol_apply_of_lt`,
`boxGradientSymbol_apply_of_eq`).  It is the symbol of the gradient of the `0`-forms in the
charts of the boxes. -/
def boxGradientSymbol (a : ℂ) (p : EuclideanSpace ℝ (Fin d)) :
    ((Fin d → Fin s) → V) →ₗ[ℂ] (Fin d × (Fin d → Fin s) → V) :=
  LinearMap.pi fun b ↦ a⁻¹ •
    (Complex.exp (Complex.I *
        ∑ ν, (p ν * boxDiv s ((fun ν ↦ (b.2 ν : ℤ)) + Pi.single b.1 1) ν : ℝ)) •
      LinearMap.proj (boxMod s ((fun ν ↦ (b.2 ν : ℤ)) + Pi.single b.1 1)) -
      LinearMap.proj b.2)

theorem boxGradientSymbol_apply (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → Fin s) → V) (b : Fin d × (Fin d → Fin s)) :
    boxGradientSymbol s a p w b = a⁻¹ •
      (Complex.exp (Complex.I *
          ∑ ν, (p ν * boxDiv s ((fun ν ↦ (b.2 ν : ℤ)) + Pi.single b.1 1) ν : ℝ)) •
        w (boxMod s ((fun ν ↦ (b.2 ν : ℤ)) + Pi.single b.1 1)) - w b.2) := by
  simp [boxGradientSymbol]

/-- **Inside the box the gradient symbol is the forward difference**. -/
theorem boxGradientSymbol_apply_of_lt (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → Fin s) → V) {μ : Fin d} {t : Fin d → Fin s} (h : (t μ : ℕ) + 1 < s) :
    boxGradientSymbol s a p w (μ, t) = a⁻¹ • (w (Function.update t μ ⟨t μ + 1, h⟩) - w t) := by
  rw [boxGradientSymbol_apply, (boxDiv_add_single_of_lt h).1, (boxDiv_add_single_of_lt h).2]
  simp

/-- **Where it wraps the gradient symbol carries the phase `e^{ip_μ}`**. -/
theorem boxGradientSymbol_apply_of_eq (a : ℂ) (p : EuclideanSpace ℝ (Fin d))
    (w : (Fin d → Fin s) → V) {μ : Fin d} {t : Fin d → Fin s} (h : (t μ : ℕ) + 1 = s) :
    boxGradientSymbol s a p w (μ, t) = a⁻¹ • (Complex.exp (Complex.I * p μ) •
      w (Function.update t μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩) - w t) := by
  rw [boxGradientSymbol_apply, (boxDiv_add_single_of_eq h).1, (boxDiv_add_single_of_eq h).2]
  simp [Pi.single_apply]

/-- **The periods are the momenta whose phases are `1`**: `p ∈ 2πℤ^ι` exactly when
`e^{ip_μ} = 1` for every `μ`. -/
theorem EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one {ι : Type*}
    {p : EuclideanSpace ℝ ι} :
    p ∈ EuclideanSpace.cubicLattice ι Real.pi ↔ ∀ μ, Complex.exp (Complex.I * p μ) = 1 := by
  refine ⟨fun hp μ ↦ ?_, fun h ↦ EuclideanSpace.mem_cubicLattice.2 fun μ ↦ ?_⟩
  · obtain ⟨n, hn⟩ := EuclideanSpace.mem_cubicLattice.1 hp μ
    exact Complex.exp_eq_one_iff.2 ⟨n, by rw [← hn]; push_cast; ring⟩
  · obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (h μ)
    refine ⟨n, Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ?_)⟩
    push_cast
    linear_combination -hn

/-- **A function in the kernel of the gradient symbol is constant along every direction inside
the box**: `σ(p) w = 0` makes the forward differences of `w` along `μ` vanish inside the box
(`boxGradientSymbol_apply_of_lt`). -/
theorem apply_update_eq_of_boxGradientSymbol_eq_zero {a : ℂ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin d)} {w : (Fin d → Fin s) → V} (hw : boxGradientSymbol s a p w = 0)
    (μ : Fin d) (t : Fin d → Fin s) (r : ℕ) (hr : r < s) :
    w (Function.update t μ ⟨r, hr⟩) =
      w (Function.update t μ ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := congrFun hw (μ, Function.update t μ ⟨r, by omega⟩)
    rw [boxGradientSymbol_apply_of_lt a p w (by simpa using hr), Pi.zero_apply,
      smul_eq_zero] at this
    simpa [ha, sub_eq_zero, ih (by omega)] using this

/-- **The gradient symbol is injective off the periods** (Supplement `S-sec:symbols`: the
propagators of the levels are the inverses of `σ(p)^* σ(p)` off `p ≡ 0`): if `σ(p) w = 0`, `w` is
constant along every direction `μ` of the box (`apply_update_eq_of_boxGradientSymbol_eq_zero`),
and equal to `e^{ip_μ}` times itself where the direction wraps; at `p ∉ 2πℤ^d` some
`e^{ip_μ} ≠ 1` (`EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one`), so `w = 0`. -/
theorem boxGradientSymbol_injective {a : ℂ} (ha : a ≠ 0) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∉ EuclideanSpace.cubicLattice (Fin d) Real.pi) :
    Function.Injective (boxGradientSymbol (V := V) s a p) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  obtain ⟨μ, hμ⟩ := not_forall.1 (mt EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one.2 hp)
  have hs : 0 < s := Nat.pos_of_ne_zero (NeZero.ne s)
  have hconst := apply_update_eq_of_boxGradientSymbol_eq_zero ha hw μ
  -- `w` is `e^{ip_μ}` times itself where it wraps
  have hwrap (t : Fin d → Fin s) : w (Function.update t μ ⟨0, hs⟩) = 0 := by
    have := congrFun hw (μ, Function.update t μ ⟨s - 1, by omega⟩)
    rw [boxGradientSymbol_apply_of_eq a p w (by simp; omega), Pi.zero_apply, smul_eq_zero] at this
    simp only [inv_eq_zero, ha, false_or, Function.update_idem,
      hconst t (s - 1) (by omega), sub_eq_zero] at this
    have h1 : (Complex.exp (Complex.I * p μ) - 1) • w (Function.update t μ ⟨0, hs⟩) = 0 := by
      rw [sub_smul, one_smul, this, sub_self]
    exact (smul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hμ)
  funext t
  have := hconst t (t μ) (t μ).isLt
  rwa [Fin.eta, Function.update_eq_self, hwrap] at this

/-- **At the periods the gradient symbol vanishes on the constants**: all the phases are `1`
(`EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one`). -/
theorem boxGradientSymbol_const_of_mem {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi) (a : ℂ) (v : V) :
    boxGradientSymbol s a p (fun _ ↦ v) = 0 := by
  funext ⟨μ, t⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (t μ).isLt) with hlt | heq
  · simp [boxGradientSymbol_apply_of_lt a p _ hlt]
  · simp [boxGradientSymbol_apply_of_eq a p _ heq,
      EuclideanSpace.mem_cubicLattice_pi_iff_forall_exp_eq_one.1 hp μ]

/-- **The gradient symbol is injective exactly off the periods**, for nonzero values: at
`p ∈ 2πℤ^d` the constants are in its kernel (`boxGradientSymbol_const_of_mem`,
`boxGradientSymbol_injective`). -/
theorem boxGradientSymbol_injective_iff [Nontrivial V] {a : ℂ} (ha : a ≠ 0)
    {p : EuclideanSpace ℝ (Fin d)} :
    Function.Injective (boxGradientSymbol (V := V) s a p) ↔
      p ∉ EuclideanSpace.cubicLattice (Fin d) Real.pi := by
  refine ⟨fun h hp ↦ ?_, boxGradientSymbol_injective ha⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact hv (congrFun (h ((boxGradientSymbol_const_of_mem hp a v).trans (map_zero _).symm))
    fun _ ↦ ⟨0, Nat.pos_of_ne_zero (NeZero.ne s)⟩)

/-- **At the periods the kernel of the gradient symbol is the constants**, for nonzero values
(Supplement `S-sec:symbols`, "Cosets": the gradient is injective except on the constants): a
function in the kernel is constant along every direction of the box
(`apply_update_eq_of_boxGradientSymbol_eq_zero`), so constant, and the constants are in the kernel
(`boxGradientSymbol_const_of_mem`). -/
theorem ker_boxGradientSymbol_of_mem {a : ℂ} (ha : a ≠ 0) {p : EuclideanSpace ℝ (Fin d)}
    (hp : p ∈ EuclideanSpace.cubicLattice (Fin d) Real.pi) :
    LinearMap.ker (boxGradientSymbol (V := V) s a p) =
      LinearMap.range (LinearMap.pi fun _ : Fin d → Fin s ↦ (LinearMap.id : V →ₗ[ℂ] V)) := by
  ext w
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hw ↦ ⟨w 0, ?_⟩, ?_⟩
  · -- `w` takes the same values at points which agree off a finite set of directions
    have key (S : Finset (Fin d)) : ∀ t t' : Fin d → Fin s, (∀ ν ∉ S, t ν = t' ν) → w t = w t' := by
      induction S using Finset.induction_on with
      | empty => exact fun t t' h ↦ congrArg w (funext fun ν ↦ h ν (Finset.notMem_empty ν))
      | insert μ S _ ih =>
        intro t t' h
        have hμ := apply_update_eq_of_boxGradientSymbol_eq_zero ha hw μ t
        rw [← Function.update_eq_self μ t, ← Fin.eta (t μ) (t μ).isLt, hμ, ← hμ (t' μ) (t' μ).isLt,
          Fin.eta]
        refine ih _ _ fun ν hν ↦ ?_
        rcases eq_or_ne ν μ with rfl | hνμ
        · simp
        · rw [Function.update_of_ne hνμ]
          exact h ν (by simp [hνμ, hν])
    exact funext fun t ↦ key Finset.univ 0 t (by simp)
  · rintro ⟨v, rfl⟩
    exact boxGradientSymbol_const_of_mem hp a v

end Gradient

end CoreLean.WilsonLoop
