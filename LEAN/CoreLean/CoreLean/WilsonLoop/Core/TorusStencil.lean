import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel

/-!
# Stencil operators on tori and their kernels in fundamental charts

A *stencil* on the fields `ι × (ℤ/N)^d → V` with components `ι` is an operator
`(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)`, given by finitely many shifts `v_p ∈ ℤ^d` and
coefficients `A(p, i', i) : V → W` which do not depend on the torus (`stencilOp`).  The finite
difference operators of the lattice at `U = 1` (the differentials, the Hessian `𝐇(1) = ∂^T ∂`, the
straight block averages) are stencils.  Stencils compose (`stencilOp_comp`), with the sums of the
shifts.

Read in the fundamental charts `(h, (i, t)) ↦ (i, s h̃ + o(t))` of the translations `h ↦ s h` of
the coarse tori `(ℤ/K)^d` on the fine ones `(ℤ/sK)^d`, with offsets `o` of the cells, the kernel of
a stencil from the point `(h, (i, t))` to the point `(0, (i', t'))` is, once the torus is larger
than the range of the stencil, `Σ_p [o(t') + v_p = s h̃ + o(t)] A(p, i', i)`: a function of the
representative `h̃ ∈ (-K/2, K/2]^d` of `h` alone, the same on all the large tori
(`eventually_chartKernel_stencilOp`, `stencilKernel`), which vanishes off a finite set of `h̃`
(`exists_finset_stencilKernel_eq_zero`).  This is the locality of Supplement `S-sec:symbols`,
"Symbols": "for `N` larger than the ranges of the local operators the fibre of each operator at
`U = 1` is its infinite-volume symbol".

## Main definitions

* `stencilOp N v A`: the stencil with the shifts `v` and the coefficients `A` on the torus
  `(ℤ/N)^d`.
* `stencilKernel s o o' v A`: its kernel between the cells of the charts with the offsets `o`, `o'`.
* `scalarStencilOp R N v c`: the stencil with scalar coefficients `c(p, i', i) • 1`.

## Main statements

* `stencilOp_comp`: the composite of two stencils is the stencil of the sums of the shifts;
  `scalarStencilOp_comp`.
* `scalarStencilOp_apply_mem`, `map_scalarStencilOp_apply`: scalar stencils preserve the
  submodules of values and commute with the maps of the values.
* `eventually_chartKernel_stencilOp`: the kernel of a stencil in the charts is eventually
  `stencilKernel`.
* `exists_finset_stencilKernel_eq_zero`: `stencilKernel` has finite support.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Stencil

variable {R : Type*} [CommRing R] {d : ℕ} {P Q ι ι' ι'' V W U : Type*} [Fintype P] [Fintype Q]
  [Fintype ι] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U] [Module R U]

variable (N : ℕ)

/-- **A stencil on the torus `(ℤ/N)^d`**: the operator
`(T f)(i', x) = Σ_p Σ_i A(p, i', i) f(i, x + v_p)` on the fields `ι × (ℤ/N)^d → V`, with the
shifts `v_p ∈ ℤ^d` and the coefficients `A(p, i', i) : V → W`, indexed by a finite type `P`. -/
def stencilOp (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) :
    (ι × (Fin d → ZMod N) → V) →ₗ[R] (ι' × (Fin d → ZMod N) → W) :=
  LinearMap.pi fun b ↦ ∑ p, ∑ i, A p b.1 i ∘ₗ
    LinearMap.proj (R := R) (φ := fun _ : ι × (Fin d → ZMod N) ↦ V)
      (i, b.2 + fun μ ↦ (v p μ : ZMod N))

@[simp]
theorem stencilOp_apply (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W)
    (f : ι × (Fin d → ZMod N) → V) (b : ι' × (Fin d → ZMod N)) :
    stencilOp N v A f b = ∑ p, ∑ i, A p b.1 i (f (i, b.2 + fun μ ↦ (v p μ : ZMod N))) := by
  simp [stencilOp]

/-- **Stencils compose**: the composite is the stencil of the sums of the shifts, with the
products of the coefficients summed over the intermediate components. -/
theorem stencilOp_comp [Fintype ι'] (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W)
    (w : Q → Fin d → ℤ) (B : Q → ι'' → ι' → W →ₗ[R] U) :
    stencilOp N w B ∘ₗ stencilOp N v A =
      stencilOp N (fun q : Q × P ↦ w q.1 + v q.2) fun q i'' i ↦
        ∑ i', B q.1 i'' i' ∘ₗ A q.2 i' i := by
  refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
  simp only [LinearMap.comp_apply, stencilOp_apply, map_sum, Fintype.sum_prod_type,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  rw [add_assoc]
  congr 4
  funext μ
  simp

/-! ### Stencils with scalar coefficients -/

section Scalar

variable {S : Type*} [CommSemiring S] [Module S V]

variable (R) in
/-- **A stencil with scalar coefficients**, `A(p, i', i) = c(p, i', i) • 1`:
`(T f)(i', x) = Σ_p Σ_i c(p, i', i) f(i, x + v_p)`.  The finite difference operators of the
lattice at `U = 1` are of this kind, with the same coefficients on the matrices and on `𝔤^c`. -/
abbrev scalarStencilOp [SMulCommClass R S V] (v : P → Fin d → ℤ) (c : P → ι' → ι → S) :
    (ι × (Fin d → ZMod N) → V) →ₗ[R] (ι' × (Fin d → ZMod N) → V) :=
  stencilOp N v fun p i' i ↦ c p i' i • LinearMap.id

variable [SMulCommClass R S V]

theorem scalarStencilOp_apply (v : P → Fin d → ℤ) (c : P → ι' → ι → S)
    (f : ι × (Fin d → ZMod N) → V) (b : ι' × (Fin d → ZMod N)) :
    scalarStencilOp R N v c f b = ∑ p, ∑ i, c p b.1 i • f (i, b.2 + fun μ ↦ (v p μ : ZMod N)) := by
  simp

/-- **Scalar stencils compose**, with the sums of the shifts and the products of the
coefficients. -/
theorem scalarStencilOp_comp [Fintype ι'] (v : P → Fin d → ℤ) (c : P → ι' → ι → S)
    (w : Q → Fin d → ℤ) (c' : Q → ι'' → ι' → S) :
    (scalarStencilOp R N w c' : (ι' × (Fin d → ZMod N) → V) →ₗ[R] _) ∘ₗ scalarStencilOp R N v c =
      scalarStencilOp R N (fun q : Q × P ↦ w q.1 + v q.2) fun q i'' i ↦
        ∑ i', c' q.1 i'' i' * c q.2 i' i := by
  rw [stencilOp_comp]
  congr
  funext q i'' i
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i' _ ↦ by rw [LinearMap.smul_comp, LinearMap.id_comp, mul_smul]

/-- **A scalar stencil preserves a submodule of values.** -/
theorem scalarStencilOp_apply_mem (v : P → Fin d → ℤ) (c : P → ι' → ι → S) {M : Submodule S V}
    {f : ι × (Fin d → ZMod N) → V} (hf : ∀ a, f a ∈ M) (b : ι' × (Fin d → ZMod N)) :
    scalarStencilOp R N v c f b ∈ M := by
  rw [scalarStencilOp_apply]
  exact M.sum_mem fun p _ ↦ M.sum_mem fun i _ ↦ M.smul_mem _ (hf _)

omit [Module R U] in
/-- **Scalar stencils commute with the maps of the values** which commute with the scalars. -/
theorem map_scalarStencilOp_apply [Module S U] (φ : V →+ U)
    (hφ : ∀ (r : S) x, φ (r • x) = r • φ x) (v : P → Fin d → ℤ) (c : P → ι' → ι → S)
    (f : ι × (Fin d → ZMod N) → V) (b : ι' × (Fin d → ZMod N)) :
    φ (scalarStencilOp R N v c f b) =
      ∑ p, ∑ i, c p b.1 i • φ (f (i, b.2 + fun μ ↦ (v p μ : ZMod N))) := by
  simp only [scalarStencilOp_apply, map_sum, hφ]

end Scalar

end Stencil

/-! ### The kernel of a stencil in fundamental charts -/

section Kernel

variable {R : Type*} [CommRing R] {d : ℕ} {P ι ι' C C' V W : Type*} [Fintype P]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **The kernel of a stencil between the cells of fundamental charts** of the translations
`h ↦ s h` of `(ℤ/K)^d` on `(ℤ/sK)^d`, with the offsets `o`, `o'` of the points of the cells: from
the point `(h, (i, t))` to the point `(0, (i', t'))` it is
`Σ_p [o(t') + v_p = s h̃ + o(t)] A(p, i', i)` at the representative `k = h̃`
(`eventually_chartKernel_stencilOp`). -/
def stencilKernel (s : ℕ) (o : C → Fin d → ℤ) (o' : C' → Fin d → ℤ) (v : P → Fin d → ℤ)
    (A : P → ι' → ι → V →ₗ[R] W) (k : Fin d → ℤ) (b : ι' × C') (a : ι × C) : V →ₗ[R] W :=
  ∑ p, if ∀ μ, o' b.2 μ + v p μ = s * k μ + o a.2 μ then A p b.1 a.1 else 0

/-- **A stencil kernel has finite support.** -/
theorem exists_finset_stencilKernel_eq_zero [Finite C] [Finite C'] {s : ℕ} (hs : s ≠ 0)
    (o : C → Fin d → ℤ) (o' : C' → Fin d → ℤ) (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) :
    ∃ S : Finset (Fin d → ℤ), ∀ k ∉ S, stencilKernel s o o' v A k = 0 := by
  classical
  have := Fintype.ofFinite C
  have := Fintype.ofFinite C'
  refine ⟨Finset.univ.image fun x : C' × P × C ↦ fun μ ↦ (o' x.1 μ + v x.2.1 μ - o x.2.2 μ) / s,
    fun k hk ↦ funext fun b ↦ funext fun a ↦ Finset.sum_eq_zero fun p _ ↦
      ite_eq_right_iff.2 fun h ↦ absurd ?_ hk⟩
  refine Finset.mem_image.2 ⟨(b.2, p, a.2), Finset.mem_univ _, funext fun μ ↦ ?_⟩
  rw [show o' b.2 μ + v p μ - o a.2 μ = s * k μ by linarith [h μ]]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hs)

variable {α : Type*} {l : Filter α} {K N : α → ℕ}
  [∀ m, AddAction (Fin d → ZMod (K m)) (ι × (Fin d → ZMod (N m)))]
  [∀ m, AddAction (Fin d → ZMod (K m)) (ι' × (Fin d → ZMod (N m)))]

/-- **The kernel of a stencil in fundamental charts does not depend on the torus**: on the tori
`(ℤ/N_m)^d`, `N_m = s K_m`, with the charts `(h, (i, t)) ↦ (i, s h̃ + o(t))` of the translations of
`(ℤ/K_m)^d`, the kernel of a stencil (`chartKernel`) is eventually, as `K_m → ∞`, the stencil
kernel `stencilKernel s o o' v A` at the representative `h̃ ∈ (-K_m/2, K_m/2]^d` of `h`: the
congruences `o(t') + v_p ≡ s h̃ + o(t)` modulo `N_m` are equalities once `N_m` exceeds twice the
range of the stencil. -/
theorem eventually_chartKernel_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] [Finite C] [Finite C'] (hK : Tendsto K l atTop) {s : ℕ}
    (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {o' : C' → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) (ι × C) (ι × (Fin d → ZMod (N m)))}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) (ι' × C') (ι' × (Fin d → ZMod (N m)))}
    (hc : ∀ m h a, (c m).equiv (h, a) =
      (a.1, fun μ ↦ ((s * (h μ).valMinAbs + o a.2 μ : ℤ) : ZMod (N m))))
    (hc' : ∀ m b, (c' m).equiv (0, b) = (b.1, fun μ ↦ ((o' b.2 μ : ℤ) : ZMod (N m))))
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) :
    ∀ᶠ m in l, ∀ h b a, chartKernel (c m) (c' m) (stencilOp (N m) v A) h b a =
      stencilKernel s o o' v A (fun μ ↦ (h μ).valMinAbs) b a := by
  classical
  have := Fintype.ofFinite C
  have := Fintype.ofFinite C'
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ b a p μ, |o' b μ + v p μ - o a μ| ≤ R :=
    ⟨Finset.univ.sup fun x : C' × C × P × Fin d ↦ (o' x.1 x.2.2.2 + v x.2.2.1 x.2.2.2 -
      o x.2.1 x.2.2.2).natAbs, fun b a p μ ↦ by
      rw [Int.abs_eq_natAbs, Nat.cast_le]
      exact Finset.le_sup (f := fun x : C' × C × P × Fin d ↦ (o' x.1 x.2.2.2 + v x.2.2.1 x.2.2.2 -
        o x.2.1 x.2.2.2).natAbs) (Finset.mem_univ (b, a, p, μ))⟩
  filter_upwards [hK.eventually_ge_atTop (2 * R + 1)] with m hm h b a
  have hs : 1 ≤ s := Nat.pos_of_ne_zero fun hs ↦ NeZero.ne (N m) (by rw [← hN m, hs, zero_mul])
  -- the congruence of the shift is an equality on the large tori
  have hcong (p : P) (μ : Fin d) : ((o' b.2 μ + v p μ : ℤ) : ZMod (N m)) =
      ((s * (h μ).valMinAbs + o a.2 μ : ℤ) : ZMod (N m)) ↔
      o' b.2 μ + v p μ = s * (h μ).valMinAbs + o a.2 μ := by
    refine ZMod.intCast_eq_intCast_iff_of_abs_sub_lt ?_
    have h1 := abs_le.1 (hR b.2 a.2 p μ)
    have h2 := abs_le.1 (show |(h μ).valMinAbs| ≤ ((K m / 2 : ℕ) : ℤ) by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (h μ))
    have h3 : 2 * ((K m / 2 : ℕ) : ℤ) ≤ K m := by exact_mod_cast Nat.mul_div_le (K m) 2
    have h4 : (2 * R + 1 : ℤ) ≤ K m := by exact_mod_cast hm
    have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
    rw [← hN m, Nat.cast_mul, abs_lt]
    constructor <;> nlinarith
  refine LinearMap.ext fun z ↦ ?_
  rw [chartKernel_apply, hc, hc', stencilOp_apply, stencilKernel, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.single_apply, Prod.mk.injEq, funext_iff, Pi.add_apply, ← Int.cast_add, hcong]
  split_ifs with hp
  · rw [Finset.sum_eq_single a.1 (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hp]
  · rw [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hp]

end Kernel

end CoreLean.WilsonLoop
