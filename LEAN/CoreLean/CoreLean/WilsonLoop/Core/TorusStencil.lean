import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Stencil

/-!
# Limit kernels, and the kernels of stencils on tori in fundamental charts

A family of operators `T m` on the fields of tori has the *limit kernel* `κ` along a filter if
eventually the kernel of `T m` in fundamental charts of translations of `(ℤ/K_m)^d`
(`Representation.chartKernel`) is `κ` at the representatives `h̃ ∈ (-K_m/2, K_m/2]^d` of the
translations (`HasLimitKernel`): the operators are those of the infinite lattice, read on the tori.

The stencils on the tori `(ℤ/N_m)^d` with integer shifts (`stencilOp`) have limit kernels.  In
the charts `(h, t) ↦ s h̃ + o(t)` of the translations `h ↦ s h` of `(ℤ/K_m)^d` on
`(ℤ/N_m)^d`, `N_m = s K_m`, with the offsets `o` of the points of the cells
(`FundamentalChart.IsAffineIntChart`), and with components `ι` (`FundamentalChart.prodSnd`), the
kernel of a stencil from the point `(h, (i, t))` to the point `(0, (i', t'))` is, once the torus is
larger than the range of the stencil, `Σ_p [o(t') + v_p = s h̃ + o(t)] A(p, i', i)`: a function of
`h̃` alone, the same on all the large tori (`hasLimitKernel_stencilOp`, `stencilKernel`), which
vanishes off a finite set (`exists_finset_stencilKernel_eq_zero`).  This is the locality of
Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol".

## Main definitions

* `FundamentalChart.IsAffineIntChart s o`: the chart is `(h, t) ↦ s h̃ + o(t)`.
* `HasLimitKernel l c c' T κ`: eventually along `l`, the kernel of `T m` in the charts is `κ` at
  the representatives of the translations.
* `stencilKernel s o o' v A`: the kernel of the stencil `stencilOp v A` between the cells of the
  charts with the offsets `o`, `o'`.

## Main statements

* `HasLimitKernel.comp_funLeft_snd`: a limit kernel on the fields on `ι × X`, `ι` with one
  element, is one on the fields on `X`.
* `hasLimitKernel_stencilOp`: a stencil has the limit kernel `stencilKernel`.
* `exists_finset_stencilKernel_eq_zero`: `stencilKernel` has finite support;
  `exists_hasLimitKernel_stencilOp`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

open Filter Representation

namespace AddAction.FundamentalChart

variable {d K N : ℕ} {C : Type*} [AddAction (Fin d → ZMod K) (Fin d → ZMod N)]

/-- **A chart affine in integer coordinates**, with the scale `s` and the offsets `o` of the points
of the cell: `c(h, t) = s h̃ + o(t)` modulo `N`, `h̃` the representative of `h` in
`(-K/2, K/2]^d` (`ZMod.valMinAbs`).  The charts of the cells of a coarse lattice acting on a finer
one through the centres of the cells are of this kind. -/
def IsAffineIntChart (c : FundamentalChart (Fin d → ZMod K) C (Fin d → ZMod N)) (s : ℕ)
    (o : C → Fin d → ℤ) : Prop :=
  ∀ h t, c.equiv (h, t) = fun μ ↦ ((s * (h μ).valMinAbs + o t μ : ℤ) : ZMod N)

theorem IsAffineIntChart.equiv_zero {c : FundamentalChart (Fin d → ZMod K) C (Fin d → ZMod N)}
    {s : ℕ} {o : C → Fin d → ℤ} (hc : c.IsAffineIntChart s o) (t : C) :
    c.equiv (0, t) = fun μ ↦ ((o t μ : ℤ) : ZMod N) := by
  simp [hc 0 t]

end AddAction.FundamentalChart

namespace CoreLean.WilsonLoop

open AddAction

/-! ### Limit kernels -/

section LimitKernel

variable {k : Type*} [CommRing k] {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ}
  {D D' V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {X Y : α → Type*} [∀ m, DecidableEq (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]

variable (l) in
/-- **A family of operators on tori has the limit kernel `κ`** (Supplement `S-sec:symbols`,
"Symbols": the operators are those of the infinite lattice, read on the tori): eventually along
`l`, the kernel of `T m` from the point `c(h, d)` to the point `c'(0, d')` of the charts
(`chartKernel`) is `κ` at the representative `h̃ ∈ (-K_m/2, K_m/2]^d` of `h`. -/
def HasLimitKernel (c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m))
    (c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m))
    (T : ∀ m, (X m → V) →ₗ[k] (Y m → W)) (κ : (Fin d → ℤ) → D' → D → V →ₗ[k] W) : Prop :=
  ∀ᶠ m in l, ∀ h d' d, chartKernel (c m) (c' m) (T m) h d' d = κ (fun i ↦ (h i).valMinAbs) d' d

section Unique

attribute [local instance] AddAction.prodSnd

/-- **A limit kernel on `ι × X` is one on `X`**, `ι` with one element
(`chartKernel_comp_funLeft_snd`): if `T` acting on the fields on `ι × X m` has the limit kernel `κ`
in the charts `c m` read on `ι × X m` (`FundamentalChart.prodSnd`), then
`T ∘ (f ↦ f ∘ Prod.snd)`, acting on the fields on `X m`, has the limit kernel `κ` in the charts
`c m`.  The stencils of the fields on the sites, such as the gradient of the `0`-forms, are read
on the fields `Unit × X → V` with one component. -/
theorem HasLimitKernel.comp_funLeft_snd {ι : Type*} [Unique ι]
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (ι × X m → V) →ₗ[k] (Y m → W)} {κ : (Fin d → ℤ) → D' → ι × D → V →ₗ[k] W}
    (h : HasLimitKernel l (fun m ↦ (c m).prodSnd ι) c' T κ) :
    HasLimitKernel l c c' (fun m ↦ T m ∘ₗ LinearMap.funLeft k V Prod.snd)
      fun k' d' d ↦ κ k' d' (default, d) := by
  filter_upwards [h] with m hm a d' d
  rw [chartKernel_comp_funLeft_snd, hm]

end Unique

end LimitKernel

/-! ### The kernels of stencils -/

section Kernel

variable {R : Type*} [CommRing R] {d : ℕ} {P ι ι' C C' V W : Type*} [Fintype P]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **The kernel of a stencil between the cells of fundamental charts** of the translations
`h ↦ s h` of `(ℤ/K)^d` on `(ℤ/sK)^d`, with the offsets `o`, `o'` of the points of the cells: from
the point `(h, (i, t))` to the point `(0, (i', t'))` it is
`Σ_p [o(t') + v_p = s h̃ + o(t)] A(p, i', i)` at the representative `k = h̃`
(`hasLimitKernel_stencilOp`). -/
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
  [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]

attribute [local instance] AddAction.prodSnd

/-- **A stencil has the stencil kernel as its limit kernel**: on the tori `(ℤ/N_m)^d`,
`N_m = s K_m`, with charts `(h, t) ↦ s h̃ + o(t)` of the translations of `(ℤ/K_m)^d`
(`FundamentalChart.IsAffineIntChart`) and the components `ι`, `ι'` (`FundamentalChart.prodSnd`),
the kernel of a stencil with integer shifts (`chartKernel`) is eventually, as `K_m → ∞`, the
stencil kernel `stencilKernel s o o' v A` at the representative `h̃ ∈ (-K_m/2, K_m/2]^d` of `h`: the
congruences `o(t') + v_p ≡ s h̃ + o(t)` modulo `N_m` are equalities once `N_m` exceeds twice the
range of the stencil. -/
theorem hasLimitKernel_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {o' : C' → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C' (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) (hc' : ∀ m, (c' m).IsAffineIntChart s o')
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) [Finite C] [Finite C'] :
    HasLimitKernel l (fun m ↦ (c m).prodSnd ι) (fun m ↦ (c' m).prodSnd ι')
      (fun m ↦ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A) (stencilKernel s o o' v A) := by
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
  rw [chartKernel_apply, FundamentalChart.prodSnd_equiv_apply,
    FundamentalChart.prodSnd_equiv_apply, hc m, (hc' m).equiv_zero, stencilOp_apply,
    stencilKernel, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.single_apply, Prod.mk.injEq, funext_iff, Pi.add_apply, ← Int.cast_add, hcong]
  split_ifs with hp
  · rw [Finset.sum_eq_single a.1 (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hp]
  · rw [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hp]

/-- **A stencil has a limit kernel of finite range** (`hasLimitKernel_stencilOp`,
`exists_finset_stencilKernel_eq_zero`). -/
theorem exists_hasLimitKernel_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {o' : C' → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C' (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) (hc' : ∀ m, (c' m).IsAffineIntChart s o')
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) [Finite C] [Finite C'] :
    ∃ (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → ι' × C' → ι × C → V →ₗ[R] W),
      (∀ k ∉ S, κ k = 0) ∧ HasLimitKernel l (fun m ↦ (c m).prodSnd ι)
        (fun m ↦ (c' m).prodSnd ι') (fun m ↦ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A) κ := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨∅, 0, fun _ _ ↦ rfl, Eventually.of_forall fun m ↦
      absurd (hN m).symm (by rw [zero_mul]; exact NeZero.ne _)⟩
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero hs o o' v A
  exact ⟨S, _, hS, hasLimitKernel_stencilOp hK hN hc hc' v A⟩

end Kernel

end CoreLean.WilsonLoop
