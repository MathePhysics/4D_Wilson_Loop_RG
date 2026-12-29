module

public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochKernel
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Stencil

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
vanishes off a finite set (`exists_finset_stencilKernel_eq_zero`).  The same holds for a stencil
followed by a decimation `g` to a coarser torus, read in a chart whose points `b` at `h = 0` go to
the points `(π b, o'(b))` (`hasLimitKernel_funLeft_comp_stencilOp`): the kernel is
`Σ_p [o'(b) + v_p = s h̃ + o(t)] A(p, π b, i)`.  This is the locality of
Supplement `S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol".

## Main definitions

* `FundamentalChart.IsAffineIntChart s o`: the chart is `(h, t) ↦ s h̃ + o(t)`.
* `FundamentalChart.IsAffineIntOver cc cf s o π`: the coarse chart `cc` is
  `(h, b) ↦ cf(s h̃ + o(b), π(b))` in the fine chart `cf`.
* `HasLimitKernel l c c' T κ`: eventually along `l`, the kernel of `T m` in the charts is `κ` at
  the representatives of the translations.
* `stencilKernel s o π o' v A`: the kernel of the stencil `stencilOp v A` from the cells of the
  chart with the offsets `o` to the points `b` with the components `π b` and the offsets `o' b`.

## Main statements

* `HasLimitKernel.comp_funLeft_snd`: a limit kernel on the fields on `ι × X`, `ι` with one
  element, is one on the fields on `X`.
* `hasLimitKernel_funLeft_comp_stencilOp`: a stencil followed by a decimation has the limit
  kernel `stencilKernel`; `exists_hasLimitKernel_funLeft_comp_stencilOp`.
* `hasLimitKernel_stencilOp`: a stencil has the limit kernel `stencilKernel`.
* `exists_finset_stencilKernel_eq_zero`: `stencilKernel` has finite support;
  `exists_hasLimitKernel_stencilOp`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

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

/-- The points `(i, c(0, t)) = (i, o(t))` of the chart of the fields with components
(`FundamentalChart.prodSnd`) of an affine chart. -/
theorem IsAffineIntChart.prodSnd_equiv_zero
    {c : FundamentalChart (Fin d → ZMod K) C (Fin d → ZMod N)} {s : ℕ} {o : C → Fin d → ℤ}
    (hc : c.IsAffineIntChart s o) {ι : Type*} (b : ι × C) :
    letI := AddAction.prodSnd (Fin d → ZMod K) ι (Fin d → ZMod N)
    (c.prodSnd ι).equiv (0, b) = (b.1, fun μ ↦ ((o b.2 μ : ℤ) : ZMod N)) := by
  rw [prodSnd_equiv_apply, hc.equiv_zero]

end AddAction.FundamentalChart

/-! ### Charts affine over a fine chart -/

namespace AddAction.FundamentalChart

variable {d K N : ℕ} {Dc D Y : Type*} [AddAction (Fin d → ZMod K) Y]
  [AddAction (Fin d → ZMod N) Y]

/-- **A chart of the coarse translations affine over a fine chart**: the point `cc(h, b)` is the
point `cf(s h̃ + o(b), π(b))` of the fine chart, `h̃` the representative of `h` in
`(-K/2, K/2]^d` (`ZMod.valMinAbs`), `o(b)` the integer offset and `π(b)` the component of the
point `b` of the cell.  An affine chart (`FundamentalChart.IsAffineIntChart`) is of this kind over
the chart of the torus itself (`IsAffineIntChart.isAffineIntOver_self`), and so are the charts of
the fields with components (`IsAffineIntChart.prodSnd_isAffineIntOver`). -/
def IsAffineIntOver (cc : FundamentalChart (Fin d → ZMod K) Dc Y)
    (cf : FundamentalChart (Fin d → ZMod N) D Y) (s : ℕ) (o : Dc → Fin d → ℤ) (π : Dc → D) :
    Prop :=
  ∀ h b, cc.equiv (h, b) = cf.equiv ((fun μ ↦ ((s * (h μ).valMinAbs + o b μ : ℤ) : ZMod N)), π b)

variable {cc : FundamentalChart (Fin d → ZMod K) Dc Y} {cf : FundamentalChart (Fin d → ZMod N) D Y}
  {s : ℕ} {o : Dc → Fin d → ℤ} {π : Dc → D}

/-- **The chart at an integer translation**: `cc(k, b) = cf(s k + o(b), π(b))` for every
`k ∈ ℤ^d`, `N = sK`. -/
theorem IsAffineIntOver.equiv_intCast (hc : cc.IsAffineIntOver cf s o π) (hN : s * K = N)
    (k : Fin d → ℤ) (b : Dc) :
    cc.equiv ((fun μ ↦ (k μ : ZMod K)), b) =
      cf.equiv ((fun μ ↦ ((s * k μ + o b μ : ℤ) : ZMod N)), π b) := by
  rw [hc]
  congr 2
  funext μ
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ K).1
    (ZMod.coe_valMinAbs (k μ : ZMod K))
  refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).2 ⟨m, ?_⟩
  rw [← hN]
  push_cast
  linear_combination (s : ℤ) * hm

/-- **The origin of the coarse chart**: `cc(0, b) = cf(o(b), π(b))`. -/
theorem IsAffineIntOver.equiv_zero (hc : cc.IsAffineIntOver cf s o π) (b : Dc) :
    cc.equiv (0, b) = cf.equiv ((fun μ ↦ ((o b μ : ℤ) : ZMod N)), π b) := by
  simp [hc 0 b]

/-- **An affine chart of a torus is affine over the chart of the torus itself**
(`FundamentalChart.self`). -/
theorem IsAffineIntChart.isAffineIntOver_self [AddAction (Fin d → ZMod K) (Fin d → ZMod N)]
    {c : FundamentalChart (Fin d → ZMod K) Dc (Fin d → ZMod N)} (hc : c.IsAffineIntChart s o) :
    c.IsAffineIntOver (FundamentalChart.self (Fin d → ZMod N)) s o fun _ ↦ () :=
  fun h b ↦ hc h b

attribute [local instance] AddAction.prodSnd in
/-- **The chart of the fields with components of an affine chart is affine over the chart of the
fields with components of the torus itself** (`FundamentalChart.prodSnd`). -/
theorem IsAffineIntChart.prodSnd_isAffineIntOver [AddAction (Fin d → ZMod K) (Fin d → ZMod N)]
    {c : FundamentalChart (Fin d → ZMod K) Dc (Fin d → ZMod N)} (hc : c.IsAffineIntChart s o)
    (ι : Type*) :
    (c.prodSnd ι).IsAffineIntOver ((FundamentalChart.self (Fin d → ZMod N)).prodSnd ι) s
      (fun b ↦ o b.2) fun b ↦ (b.1, ()) := fun h b ↦ by
  rw [prodSnd_equiv_apply, prodSnd_equiv_apply, hc h b.2, self_equiv_apply]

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

variable {R : Type*} [CommRing R] {d : ℕ} {P ι ι' C C' D' V W : Type*} [Fintype P]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]

/-- **The kernel of a stencil between the cells of fundamental charts** of the translations
`h ↦ s h` of `(ℤ/K)^d` on `(ℤ/sK)^d`, with the offsets `o` of the points of the source cells, and
the target points `(π b, o'(b))` in integer coordinates: from the point `(h, (i, t))` to the
target point of `b` it is `Σ_p [o'(b) + v_p = s h̃ + o(t)] A(p, π b, i)` at the representative
`k = h̃` (`hasLimitKernel_funLeft_comp_stencilOp`, `hasLimitKernel_stencilOp`). -/
def stencilKernel (s : ℕ) (o : C → Fin d → ℤ) (π : D' → ι') (o' : D' → Fin d → ℤ)
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) (k : Fin d → ℤ) (b : D') (a : ι × C) :
    V →ₗ[R] W :=
  ∑ p, if ∀ μ, o' b μ + v p μ = s * k μ + o a.2 μ then A p (π b) a.1 else 0

/-- **A stencil kernel has finite support**, when the target points take finitely many
values. -/
theorem exists_finset_stencilKernel_eq_zero [Finite C] {s : ℕ} (hs : s ≠ 0)
    (o : C → Fin d → ℤ) (π : D' → ι') {o' : D' → Fin d → ℤ} (ho' : (Set.range o').Finite)
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) :
    ∃ S : Finset (Fin d → ℤ), ∀ k ∉ S, stencilKernel s o π o' v A k = 0 := by
  classical
  have := Fintype.ofFinite C
  refine ⟨(ho'.toFinset ×ˢ (Finset.univ : Finset (P × C))).image
      fun x ↦ fun μ ↦ (x.1 μ + v x.2.1 μ - o x.2.2 μ) / s,
    fun k hk ↦ funext fun b ↦ funext fun a ↦ Finset.sum_eq_zero fun p _ ↦
      ite_eq_right_iff.2 fun h ↦ absurd ?_ hk⟩
  refine Finset.mem_image.2 ⟨(o' b, p, a.2), Finset.mem_product.2
    ⟨ho'.mem_toFinset.2 ⟨b, rfl⟩, Finset.mem_univ _⟩, funext fun μ ↦ ?_⟩
  rw [show o' b μ + v p μ - o a.2 μ = s * k μ by linarith [h μ]]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hs)

variable {α : Type*} {l : Filter α} {K N : α → ℕ}
  [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]

attribute [local instance] AddAction.prodSnd

/-- **A stencil followed by a map of the points has the stencil kernel as its limit kernel**: on
the tori `(ℤ/N_m)^d`, `N_m = s K_m`, with charts `(h, t) ↦ s h̃ + o(t)` of the translations of
`(ℤ/K_m)^d` (`FundamentalChart.IsAffineIntChart`) and the components `ι`
(`FundamentalChart.prodSnd`), let `T_m = (f ↦ f ∘ g_m) ∘ S_m` be a stencil `S_m` with integer
shifts followed by the pull-back along maps `g_m : Y_m → ι' × (ℤ/N_m)^d` which send the points
`c'(0, b)` of the target charts to the points `(π b, o'(b))` of integer coordinates.  Then the
kernel of `T_m` (`chartKernel`) is eventually, as `K_m → ∞`, the stencil kernel
`stencilKernel s o π o' v A` at the representative `h̃ ∈ (-K_m/2, K_m/2]^d` of `h`: the
congruences `o'(b) + v_p ≡ s h̃ + o(t)` modulo `N_m` are equalities once `N_m` exceeds twice the
range of the stencil.  With `g_m` the decimation `y ↦ L y` of a coarser torus, `T_m` is a block
average; with `g_m = id`, a stencil (`hasLimitKernel_stencilOp`). -/
theorem hasLimitKernel_funLeft_comp_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {π : D' → ι'} {o' : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (π b, fun μ ↦ ((o' b μ : ℤ) : ZMod (N m))))
    (ho' : (Set.range o').Finite) (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W)
    [Finite C] :
    HasLimitKernel l (fun m ↦ (c m).prodSnd ι) c'
      (fun m ↦ LinearMap.funLeft R W (g m) ∘ₗ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A)
      (stencilKernel s o π o' v A) := by
  classical
  have := Fintype.ofFinite C
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ b a p μ, |o' b μ + v p μ - o a μ| ≤ R := by
    let f := fun x : (Fin d → ℤ) × C × P × Fin d ↦ (x.1 x.2.2.2 + v x.2.2.1 x.2.2.2 -
      o x.2.1 x.2.2.2).natAbs
    refine ⟨(ho'.toFinset ×ˢ (Finset.univ : Finset (C × P × Fin d))).sup f,
      fun b a p μ ↦ ?_⟩
    rw [Int.abs_eq_natAbs, Nat.cast_le]
    exact Finset.le_sup (f := f) (b := (o' b, a, p, μ)) (Finset.mem_product.2
      ⟨ho'.mem_toFinset.2 ⟨b, rfl⟩, Finset.mem_univ _⟩)
  filter_upwards [hK.eventually_ge_atTop (2 * R + 1)] with m hm h b a
  have hs : 1 ≤ s := Nat.pos_of_ne_zero fun hs ↦ NeZero.ne (N m) (by rw [← hN m, hs, zero_mul])
  -- the congruence of the shift is an equality on the large tori
  have hcong (p : P) (μ : Fin d) : ((o' b μ + v p μ : ℤ) : ZMod (N m)) =
      ((s * (h μ).valMinAbs + o a.2 μ : ℤ) : ZMod (N m)) ↔
      o' b μ + v p μ = s * (h μ).valMinAbs + o a.2 μ := by
    refine ZMod.intCast_eq_intCast_iff_of_abs_sub_lt ?_
    have h1 := abs_le.1 (hR b a.2 p μ)
    have h2 := abs_le.1 (show |(h μ).valMinAbs| ≤ ((K m / 2 : ℕ) : ℤ) by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast ZMod.natAbs_valMinAbs_le (h μ))
    have h3 : 2 * ((K m / 2 : ℕ) : ℤ) ≤ K m := by exact_mod_cast Nat.mul_div_le (K m) 2
    have h4 : (2 * R + 1 : ℤ) ≤ K m := by exact_mod_cast hm
    have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
    rw [← hN m, Nat.cast_mul, abs_lt]
    constructor <;> nlinarith
  refine LinearMap.ext fun z ↦ ?_
  rw [chartKernel_apply, LinearMap.comp_apply, LinearMap.funLeft_apply, hg m,
    FundamentalChart.prodSnd_equiv_apply, hc m, stencilOp_apply, stencilKernel, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp only [Pi.single_apply, Prod.mk.injEq, funext_iff, Pi.add_apply, ← Int.cast_add, hcong]
  split_ifs with hp
  · rw [Finset.sum_eq_single a.1 (fun i _ hi ↦ by simp [hi])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hp]
  · rw [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hp]

/-- **A stencil followed by a map of the points has a limit kernel of finite range**
(`hasLimitKernel_funLeft_comp_stencilOp`, `exists_finset_stencilKernel_eq_zero`). -/
theorem exists_hasLimitKernel_funLeft_comp_stencilOp [Fintype ι] [DecidableEq ι]
    [∀ m, NeZero (K m)] [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ}
    (hN : ∀ m, s * K m = N m) {o : C → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {π : D' → ι'} {o' : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (π b, fun μ ↦ ((o' b μ : ℤ) : ZMod (N m))))
    (ho' : (Set.range o').Finite) (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W)
    [Finite C] :
    ∃ (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → D' → ι × C → V →ₗ[R] W),
      (∀ k ∉ S, κ k = 0) ∧ HasLimitKernel l (fun m ↦ (c m).prodSnd ι) c'
        (fun m ↦ LinearMap.funLeft R W (g m) ∘ₗ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A)
        κ := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact ⟨∅, 0, fun _ _ ↦ rfl, Eventually.of_forall fun m ↦
      absurd (hN m).symm (by rw [zero_mul]; exact NeZero.ne _)⟩
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero hs o π ho' v A
  exact ⟨S, _, hS, hasLimitKernel_funLeft_comp_stencilOp hK hN hc g hg ho' v A⟩

/-- **A stencil has the stencil kernel as its limit kernel**, in charts of the same scale `s` on
the source and the target (`hasLimitKernel_funLeft_comp_stencilOp` with `g_m = id`). -/
theorem hasLimitKernel_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {o' : C' → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C' (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) (hc' : ∀ m, (c' m).IsAffineIntChart s o')
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) [Finite C] [Finite C'] :
    HasLimitKernel l (fun m ↦ (c m).prodSnd ι) (fun m ↦ (c' m).prodSnd ι')
      (fun m ↦ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A)
      (stencilKernel s o Prod.fst (fun b ↦ o' b.2) v A) :=
  hasLimitKernel_funLeft_comp_stencilOp hK hN hc (c' := fun m ↦ (c' m).prodSnd ι') (fun _ ↦ id)
    (fun m ↦ (hc' m).prodSnd_equiv_zero) ((Set.finite_range o').subset
      (Set.range_comp_subset_range Prod.snd o')) v A

/-- **A stencil has a limit kernel of finite range**: the case `g = id` of
`exists_hasLimitKernel_funLeft_comp_stencilOp`. -/
theorem exists_hasLimitKernel_stencilOp [Fintype ι] [DecidableEq ι] [∀ m, NeZero (K m)]
    [∀ m, NeZero (N m)] (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m)
    {o : C → Fin d → ℤ} {o' : C' → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C' (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) (hc' : ∀ m, (c' m).IsAffineIntChart s o')
    (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[R] W) [Finite C] [Finite C'] :
    ∃ (S : Finset (Fin d → ℤ)) (κ : (Fin d → ℤ) → ι' × C' → ι × C → V →ₗ[R] W),
      (∀ k ∉ S, κ k = 0) ∧ HasLimitKernel l (fun m ↦ (c m).prodSnd ι)
        (fun m ↦ (c' m).prodSnd ι') (fun m ↦ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A) κ :=
  exists_hasLimitKernel_funLeft_comp_stencilOp hK hN hc (c' := fun m ↦ (c' m).prodSnd ι')
    (fun _ ↦ id) (fun m ↦ (hc' m).prodSnd_equiv_zero) ((Set.finite_range o').subset
      (Set.range_comp_subset_range Prod.snd o')) v A

end Kernel

end CoreLean.WilsonLoop
