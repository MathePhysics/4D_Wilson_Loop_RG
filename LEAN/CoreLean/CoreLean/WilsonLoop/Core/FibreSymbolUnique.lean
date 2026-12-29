module

public import CoreLean.WilsonLoop.Core.FibreSymbol
public import CoreLean.WilsonLoop.Core.SignedPermLabels
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Uniqueness of the fibre symbols

Supplement `S-sec:symbols`, "Symbols": the fibre of an operator at `U = 1` is "its
infinite-volume symbol".  A fibre symbol (`HasFibreSymbol`) is read only at the momenta
`2πq̃/K_m` of the tori, points of the zone `[-π, π]^d`; as the tori grow, these momenta are dense
in the zone, within `(π/K_m) √d` of every point modulo the periods `2πℤ^d`
(`exists_norm_sub_torusMomentum_add_le`).  So a closed condition satisfied by a continuous
function of the momentum, periodic modulo `2πℤ^d`, at the momenta of the tori holds everywhere
(`mem_of_eventually_forall_torusMomentum`): a continuous periodic symbol satisfies the closed
conditions satisfied by the fibres (`HasFibreSymbol.apply_mem_of_isClosed`).  In particular two
continuous functions of the momentum, periodic modulo `2πℤ^d`, which agree at the momenta of the
tori, agree everywhere
(`eq_of_eventually_forall_torusMomentum`; without periodicity, functions agreeing on the whole
lattices `(2π/K_m) ℤ^d` agree, `eq_of_eventually_eqOn_torusMomenta`), and a family of operators
has at most one continuous periodic symbol (`HasFibreSymbol.unique`).

The periodicity modulo `2πℤ^d` of a function of the momentum is `MomentumPeriodic`: every
vector of the lattice `2πℤ^d` (`EuclideanSpace.cubicLattice`) is a period
(`Function.Periodic`).

A family `R_m` of right inverses of `T_m`, `T_m R_m = 1`, with symbols `r` and `s`, has
`s(p) r(p) = 1` at every momentum, the fibres of the composite being the composites of the fibres
when `R_m` commutes with the translations (`HasFibreSymbol.comp_eq_id`); then `s(p)` is onto at
every momentum (`HasFibreSymbol.surjective_of_comp_eq_id`).  Without the periodicity the
symbols are fixed only on the zone, and a continuous symbol may vanish far outside it.

"For `N` larger than the ranges of the local operators the fibre of each operator at `U = 1` is
its infinite-volume symbol": a family of operators with a limit kernel of finite range
(`HasLimitKernel`) has the symbol of the kernel as its fibre symbol
(`HasLimitKernel.hasFibreSymbol`), continuous (`continuous_kernelSymbol`) and periodic
(`momentumPeriodic_kernelSymbol`), the form in which the symbols are unique.  A linear stencil with
integer shifts, followed by a map of the points such as a decimation, has such a limit kernel in
affine integer charts (`exists_hasLimitKernel_funLeft_comp_stencilOp`), hence such a symbol.

## Main definitions

* `MomentumPeriodic s`: the function `s` of the momentum is periodic modulo `2πℤ^d`.

## Main statements

* `exists_mem_torusMomenta_norm_sub_le`, `exists_norm_sub_torusMomentum_add_le`: every point is
  within `(π/N) √d` of the momentum lattice of the torus of side `N`, and of a momentum of a label
  modulo the periods.
* `eq_of_eventually_eqOn_torusMomenta`: continuous functions agreeing on the momentum lattices of
  growing tori are equal.
* `eq_of_eventually_forall_torusMomentum`: continuous periodic functions agreeing at the momenta
  of growing tori are equal.
* `mem_of_eventually_mem_torusMomenta`, `mem_of_eventually_forall_torusMomentum`: closed
  conditions satisfied by a continuous function on the momenta of growing tori hold everywhere.
* `HasFibreSymbol.unique`: a family of operators has at most one continuous periodic symbol.
* `HasFibreSymbol.apply_mem_of_isClosed`: a continuous periodic symbol satisfies the closed
  conditions satisfied by the fibres.
* `HasFibreSymbol.comp_eq_id`, `HasFibreSymbol.surjective_of_comp_eq_id`: the symbol of a right
  inverse is a right inverse of the symbol, which is then onto.
* `momentumPeriodic_kernelSymbol`: the symbol of a kernel on `ℤ^d` is periodic.
* `HasLimitKernel.exists_hasFibreSymbol`: a limit kernel of finite range gives a continuous
  periodic fibre symbol.
* `exists_hasFibreSymbol_funLeft_comp_stencilOp`: **a linear stencil, followed by a map of the
  points, has a continuous periodic fibre symbol** in affine integer charts of the tori.

## Implementation notes

The density argument is stated once, for any family of tori whose sides tend to infinity along a
filter, such as the top lattices of a chain (`ZeroCouplingSetting.tendsto_chainScales_cellNum`)
or all the tori `(ℤ/K)^d`, `K : ℕ+` (`eq_of_eventually_eqOn_torusMomenta`;
`WeaklyContDiff.eq_of_forall_toLp_two_pi_mul_div` is derived from it).  `IsTorusSymbolOf.eqOn`
(`Core/TorusSymbolUnique.lean`) is a variant for symbols of pairs of momenta with singular
points, read at the pairs of labels away from them.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter Representation AddAction Topology
open scoped Real

noncomputable section

namespace CoreLean.WilsonLoop

open EuclideanSpace

/-! ### Periodic functions of the momentum -/

section Periodic

variable {ι β γ δ : Type*}

/-- **A function of the momentum periodic modulo `2πℤ^ι`**: every vector of the lattice
`2πℤ^ι` (`EuclideanSpace.cubicLattice ι π`) is a period of `s`.  The symbols of the operators of
the tori are such functions of the quasi-momentum (Supplement `S-sec:symbols`, "Symbols"). -/
def MomentumPeriodic (s : EuclideanSpace ℝ ι → β) : Prop :=
  ∀ ℓ ∈ cubicLattice ι π, Function.Periodic s ℓ

namespace MomentumPeriodic

variable {s : EuclideanSpace ℝ ι → β} {t : EuclideanSpace ℝ ι → γ}

theorem apply_add (h : MomentumPeriodic s) {ℓ : EuclideanSpace ℝ ι} (hℓ : ℓ ∈ cubicLattice ι π)
    (p : EuclideanSpace ℝ ι) : s (p + ℓ) = s p :=
  h ℓ hℓ p

theorem apply_sub (h : MomentumPeriodic s) {ℓ : EuclideanSpace ℝ ι} (hℓ : ℓ ∈ cubicLattice ι π)
    (p : EuclideanSpace ℝ ι) : s (p - ℓ) = s p :=
  (h ℓ hℓ).sub_eq p

/-- A constant function is periodic. -/
theorem const (b : β) : MomentumPeriodic fun _ : EuclideanSpace ℝ ι ↦ b :=
  fun _ _ _ ↦ rfl

/-- A function of a periodic function is periodic. -/
theorem comp (h : MomentumPeriodic s) (f : β → γ) : MomentumPeriodic fun p ↦ f (s p) :=
  fun ℓ hℓ ↦ (h ℓ hℓ).comp f

/-- A function of two periodic functions is periodic. -/
theorem map₂ (hs : MomentumPeriodic s) (ht : MomentumPeriodic t) (f : β → γ → δ) :
    MomentumPeriodic fun p ↦ f (s p) (t p) :=
  fun ℓ hℓ p ↦ by simp only [hs.apply_add hℓ, ht.apply_add hℓ]

/-- The pair of two periodic functions is periodic. -/
theorem prodMk (hs : MomentumPeriodic s) (ht : MomentumPeriodic t) :
    MomentumPeriodic fun p ↦ (s p, t p) :=
  hs.map₂ ht Prod.mk

end MomentumPeriodic

end Periodic

/-- **Every point is near the momentum lattice of a torus**: for a torus of side `N ≠ 0`, every
`x` is within `(π/N) √#ι` of a point of the lattice `(2π/N) ℤ^ι` of its momenta
(`exists_add_mem_cubeIco`, `cube_subset_closedBall`). -/
theorem exists_mem_torusMomenta_norm_sub_le {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (x : EuclideanSpace ℝ ι) :
    ∃ y ∈ torusMomenta ι N, ‖x - y‖ ≤ π / N * √(Fintype.card ι) := by
  have hN : (0 : ℝ) < π / N :=
    div_pos Real.pi_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N)))
  obtain ⟨g, hg, hgx⟩ := exists_add_mem_cubeIco hN x
  refine ⟨-g, neg_mem hg, ?_⟩
  rw [sub_neg_eq_add, add_comm]
  exact mem_closedBall_zero_iff.1 (cube_subset_closedBall (cubeIco_subset_cube hgx))

/-- **Every point is near the momentum of a label, modulo the periods**: for a torus of side
`N ≠ 0`, every `x` is within `(π/N) √#ι` of `p_q + ℓ` for a label `q` and a period
`ℓ ∈ 2πℤ^ι` (`exists_mem_torusMomenta_norm_sub_le`,
`exists_sub_torusMomentum_mem_cubicLattice`). -/
theorem exists_norm_sub_torusMomentum_add_le {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (x : EuclideanSpace ℝ ι) :
    ∃ (q : ι → ZMod N), ∃ ℓ ∈ cubicLattice ι π,
      ‖x - (torusMomentum q + ℓ)‖ ≤ π / N * √(Fintype.card ι) := by
  obtain ⟨y, hy, hxy⟩ := exists_mem_torusMomenta_norm_sub_le (N := N) x
  obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubicLattice hy
  exact ⟨q, _, hq, by rwa [add_sub_cancel]⟩

/-- **Closed conditions pass from the momentum lattices of growing tori to every point**: if the
sides `K_a` of the tori tend to infinity along a nontrivial filter, and the continuous function `f`
eventually takes values in the closed set `C` on the lattices `(2π/K_a) ℤ^ι` (`torusMomenta`),
then it takes values in `C` everywhere: every `x` is a limit of points of these lattices
(`exists_mem_torusMomenta_norm_sub_le`). -/
theorem mem_of_eventually_mem_torusMomenta {ι α T : Type*} [Finite ι] {l : Filter α} [l.NeBot]
    {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [TopologicalSpace T]
    {f : EuclideanSpace ℝ ι → T} (hf : Continuous f) {C : Set T} (hC : IsClosed C)
    (h : ∀ᶠ a in l, ∀ p ∈ torusMomenta ι (K a), f p ∈ C) (x : EuclideanSpace ℝ ι) : f x ∈ C := by
  have := Fintype.ofFinite ι
  choose y hy hx using fun a ↦ exists_mem_torusMomenta_norm_sub_le (N := K a) x
  have hyx : Tendsto y l (𝓝 x) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun a ↦ (norm_sub_rev _ _).trans_le (hx a)) ?_)
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat π).comp hK).mul_const
      (√(Fintype.card ι : ℝ))
  refine hC.mem_of_tendsto ((hf.tendsto x).comp hyx) ?_
  filter_upwards [h] with a ha
  exact ha _ (hy a)

/-- **Continuous functions agreeing on the momentum lattices of growing tori are equal**: if the
sides `K_a` of the tori tend to infinity along a nontrivial filter, and the continuous functions
`f`, `g` eventually agree on the lattices `(2π/K_a) ℤ^ι` (`torusMomenta`), then `f = g`: the pair
`(f, g)` takes values in the diagonal, a closed set (`mem_of_eventually_mem_torusMomenta`). -/
theorem eq_of_eventually_eqOn_torusMomenta {ι α T : Type*} [Finite ι] {l : Filter α} [l.NeBot]
    {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [TopologicalSpace T] [T2Space T]
    {f g : EuclideanSpace ℝ ι → T} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ a in l, ∀ p ∈ torusMomenta ι (K a), f p = g p) : f = g :=
  funext <| mem_of_eventually_mem_torusMomenta hK (hf.prodMk hg) isClosed_diagonal h

/-- **Closed conditions pass from the momenta of growing tori to every point, for periodic
functions**: if the sides `K_a` of the tori tend to infinity along a nontrivial filter, and the
continuous function `f`, periodic modulo `2πℤ^ι`, eventually takes values in the closed set `C`
at all the momenta `2πq̃/K_a` of the labels of the tori, then it takes values in `C` everywhere:
by periodicity it does on the lattices `(2π/K_a) ℤ^ι`
(`exists_sub_torusMomentum_mem_cubicLattice`, `mem_of_eventually_mem_torusMomenta`). -/
theorem mem_of_eventually_forall_torusMomentum {ι α T : Type*} [Finite ι] {l : Filter α}
    [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [TopologicalSpace T]
    {f : EuclideanSpace ℝ ι → T} (hf : Continuous f)
    (hfp : MomentumPeriodic f) {C : Set T} (hC : IsClosed C)
    (h : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), f (torusMomentum q) ∈ C) (x : EuclideanSpace ℝ ι) :
    f x ∈ C := by
  refine mem_of_eventually_mem_torusMomenta hK hf hC ?_ x
  filter_upwards [h] with a ha p hp
  obtain ⟨q, hq⟩ := exists_sub_torusMomentum_mem_cubicLattice hp
  rw [← add_sub_cancel (torusMomentum q) p, hfp _ hq]
  exact ha q

/-- **Continuous periodic functions agreeing at the momenta of growing tori are equal**: if the
sides `K_a` of the tori tend to infinity along a nontrivial filter, and the continuous functions
`f`, `g`, periodic modulo `2πℤ^ι`, eventually agree at all the momenta `2πq̃/K_a` of the labels
of the tori, then `f = g`: the pair `(f, g)` takes values in the diagonal, a closed set
(`mem_of_eventually_forall_torusMomentum`). -/
theorem eq_of_eventually_forall_torusMomentum {ι α T : Type*} [Finite ι] {l : Filter α}
    [l.NeBot] {K : α → ℕ} [∀ a, NeZero (K a)] (hK : Tendsto K l atTop) [TopologicalSpace T]
    [T2Space T] {f g : EuclideanSpace ℝ ι → T} (hf : Continuous f) (hg : Continuous g)
    (hfp : MomentumPeriodic f) (hgp : MomentumPeriodic g)
    (h : ∀ᶠ a in l, ∀ q : ι → ZMod (K a), f (torusMomentum q) = g (torusMomentum q)) :
    f = g :=
  funext <| mem_of_eventually_forall_torusMomentum hK (hf.prodMk hg)
    (hfp.prodMk hgp) isClosed_diagonal h

variable {ι : Type*} {l : Filter ι} {d : ℕ} {K : ι → ℕ} [∀ m, NeZero (K m)]
  {D D' : Type*} [Finite D] [Finite D'] {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {X Y : ι → Type*}
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
  {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}

omit [Finite D] [Finite D'] in
/-- **A family of operators has at most one continuous periodic symbol** (Supplement
`S-sec:symbols`, "Symbols"): two symbols agree at the momenta of the tori, and these are dense
modulo the periods as the tori grow (`eq_of_eventually_forall_torusMomentum`). -/
theorem HasFibreSymbol.unique [l.NeBot] (hK : Tendsto K l atTop)
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [T2Space ((D → V) →ₗ[ℂ] (D' → W))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {s s' : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    (h : HasFibreSymbol l c c' T s) (h' : HasFibreSymbol l c c' T s') (hs : Continuous s)
    (hs' : Continuous s') (hsp : MomentumPeriodic s) (hsp' : MomentumPeriodic s') : s = s' :=
  eq_of_eventually_forall_torusMomentum hK hs hs' hsp hsp' <| by
    filter_upwards [h, h'] with m hm hm' q
    rw [← hm, ← hm']

omit [Finite D] [Finite D'] in
/-- **A continuous periodic symbol satisfies the closed conditions satisfied by the fibres**
(Supplement `S-sec:symbols`, "Symbols"): if eventually the fibres of `T_m` at the plane waves of
all the labels lie in a closed set `C`, then so does `s(p)` at every momentum `p`; the fibres are
`s` at the momenta of the tori, which are dense modulo the periods
(`mem_of_eventually_forall_torusMomentum`).  Coercivity is such a condition
(`HasFibreSymbol.mul_re_sesqExtend_le_extend`). -/
theorem HasFibreSymbol.apply_mem_of_isClosed [l.NeBot] (hK : Tendsto K l atTop)
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)} (h : HasFibreSymbol l c c' T s)
    (hs : Continuous s) (hsp : MomentumPeriodic s)
    {C : Set ((D → V) →ₗ[ℂ] (D' → W))} (hC : IsClosed C)
    (hT : ∀ᶠ m in l, ∀ q, blochFibre (c m) (c' m) (planeWave q) (T m) ∈ C)
    (p : EuclideanSpace ℝ (Fin d)) : s p ∈ C :=
  mem_of_eventually_forall_torusMomentum hK hs hsp hC (by
    filter_upwards [h, hT] with m hm hTm q
    exact hm q ▸ hTm q) p

open scoped LinearMap.ModuleTopology in
/-- **The symbol of a right inverse is a right inverse of the symbol**: if `T_m R_m = 1`
eventually, `R_m` commuting with the translations, and `T`, `R` have continuous periodic symbols
`s`, `r`, then `s(p) r(p) = 1` at every momentum.  The fibres of `T_m R_m` are `s r` at the
momenta of the tori (`HasFibreSymbol.comp`) and `1` (`HasFibreSymbol.id`), and the momenta are
dense modulo the periods (`eq_of_eventually_forall_torusMomentum`). -/
theorem HasFibreSymbol.comp_eq_id [l.NeBot] (hK : Tendsto K l atTop) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    [TopologicalSpace ((D' → W) →ₗ[ℂ] (D → V))] [IsModuleTopology ℂ ((D' → W) →ₗ[ℂ] (D → V))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {R : ∀ m, (Y m → W) →ₗ[ℂ] (X m → V)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {r : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D → V)}
    (hT : HasFibreSymbol l c c' T s) (hR : HasFibreSymbol l c' c R r)
    (hRi : ∀ᶠ m in l, (translation ℂ W (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K m)) (X m)) (R m))
    (hTR : ∀ᶠ m in l, T m ∘ₗ R m = LinearMap.id) (hs : Continuous s) (hr : Continuous r)
    (hsp : MomentumPeriodic s) (hrp : MomentumPeriodic r) (p : EuclideanSpace ℝ (Fin d)) :
    s p ∘ₗ r p = LinearMap.id := by
  have := IsModuleTopology.t2Space ℂ ((D' → W) →ₗ[ℂ] (D' → W))
  refine congrFun (eq_of_eventually_forall_torusMomentum (g := fun _ ↦ LinearMap.id) hK
    (hs.linearMap_comp hr) continuous_const (hsp.map₂ hrp fun a b ↦ a ∘ₗ b)
    (MomentumPeriodic.const _) ?_) p
  filter_upwards [hR.comp hT hRi, hTR] with m hm hm' q
  rw [← hm q, hm', blochFibre_id]

/-- **A symbol with a right inverse symbol is onto at every momentum**
(`HasFibreSymbol.comp_eq_id`): if `T_m R_m = 1` eventually, with `R_m` commuting with the
translations, then every continuous periodic symbol `s` of `T` is onto at every `p`, given a
continuous periodic symbol of `R`. -/
theorem HasFibreSymbol.surjective_of_comp_eq_id [l.NeBot] (hK : Tendsto K l atTop)
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [IsModuleTopology ℂ ((D → V) →ₗ[ℂ] (D' → W))]
    [TopologicalSpace ((D' → W) →ₗ[ℂ] (D → V))] [IsModuleTopology ℂ ((D' → W) →ₗ[ℂ] (D → V))]
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {R : ∀ m, (Y m → W) →ₗ[ℂ] (X m → V)}
    {s : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W)}
    {r : EuclideanSpace ℝ (Fin d) → (D' → W) →ₗ[ℂ] (D → V)}
    (hT : HasFibreSymbol l c c' T s) (hR : HasFibreSymbol l c' c R r)
    (hRi : ∀ᶠ m in l, (translation ℂ W (Fin d → ZMod (K m)) (Y m)).IsIntertwiningMap
      (translation ℂ V (Fin d → ZMod (K m)) (X m)) (R m))
    (hTR : ∀ᶠ m in l, T m ∘ₗ R m = LinearMap.id) (hs : Continuous s) (hr : Continuous r)
    (hsp : MomentumPeriodic s) (hrp : MomentumPeriodic r) (p : EuclideanSpace ℝ (Fin d)) :
    Function.Surjective (s p) := fun v ↦
  ⟨r p v, by rw [← LinearMap.comp_apply, hT.comp_eq_id hK hR hRi hTR hs hr hsp hrp p,
    LinearMap.id_apply]⟩

/-! ### Limit kernels -/

/-- **The symbol of a kernel on `ℤ^d` is periodic** modulo `2π ℤ^d`
(`kernelSymbol_add_of_mem_cubicLattice`). -/
theorem momentumPeriodic_kernelSymbol {d : ℕ} {C C' E F : Type*} [Fintype C] [AddCommGroup E]
    [Module ℂ E] [AddCommGroup F] [Module ℂ F] (S : Finset (Fin d → ℤ))
    (κ : (Fin d → ℤ) → C' → C → E →ₗ[ℂ] F) : MomentumPeriodic (kernelSymbol S κ) :=
  fun _ hℓ p ↦ kernelSymbol_add_of_mem_cubicLattice S κ p hℓ

section LimitKernel

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ m, NeZero (K m)]
  {D D' V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {X Y : α → Type*} [∀ m, DecidableEq (X m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (X m)] [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
  [Finite D]
  [TopologicalSpace ((D → V) →ₗ[ℂ] (D' → W))] [ContinuousAdd ((D → V) →ₗ[ℂ] (D' → W))]
  [ContinuousSMul ℂ ((D → V) →ₗ[ℂ] (D' → W))]

/-- **A limit kernel of finite range gives a continuous periodic fibre symbol** (Supplement
`S-sec:symbols`, "Symbols"): as the tori grow, the fibres of a family with a limit kernel `κ`
vanishing off a finite set are eventually the symbol of `κ` (`HasLimitKernel.hasFibreSymbol`), a
continuous function of the momentum (`continuous_kernelSymbol`), periodic modulo `2π ℤ^d`
(`momentumPeriodic_kernelSymbol`). -/
theorem HasLimitKernel.exists_hasFibreSymbol
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D (X m)}
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    {T : ∀ m, (X m → V) →ₗ[ℂ] (Y m → W)} {κ : (Fin d → ℤ) → D' → D → V →ₗ[ℂ] W}
    (h : HasLimitKernel l c c' T κ) (hK : Tendsto K l atTop) {S : Finset (Fin d → ℤ)}
    (hS : ∀ k ∉ S, κ k = 0) :
    ∃ g : EuclideanSpace ℝ (Fin d) → (D → V) →ₗ[ℂ] (D' → W),
      Continuous g ∧ MomentumPeriodic g ∧ HasFibreSymbol l c c' T g := by
  classical
  have := Fintype.ofFinite D
  exact ⟨kernelSymbol S κ, continuous_kernelSymbol S κ,
    momentumPeriodic_kernelSymbol S κ, h.hasFibreSymbol hK hS⟩

end LimitKernel

/-! ### Stencils -/

section Stencil

variable {d : ℕ} {P ι ι' C D' V W : Type*} [Fintype P] [Fintype ι]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {α : Type*} {l : Filter α} {K N : α → ℕ} [∀ m, NeZero (K m)] [∀ m, NeZero (N m)]
  [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]

attribute [local instance] AddAction.prodSnd

/-- **A linear stencil followed by a map of the points has a continuous periodic fibre symbol**
(Supplement `S-sec:symbols`, "Symbols"): on the tori `(ℤ/N_m)^d`, `N_m = s K_m`, with affine
integer charts of the translations of `(ℤ/K_m)^d` on the source
(`FundamentalChart.IsAffineIntChart`) and target charts whose points `c'(0, b)` the maps `g_m`
send to points of integer coordinates `(r b, o'(b))`, the operators `(f ↦ f ∘ g_m) ∘ S_m` of a
stencil `S_m` with integer shifts have a limit kernel of finite range
(`exists_hasLimitKernel_funLeft_comp_stencilOp`), hence a continuous periodic fibre symbol
(`HasLimitKernel.exists_hasFibreSymbol`).  With `g_m` the decimation
`y ↦ L y` of a coarser torus the operators are block averages; with `g_m = id`, stencils. -/
theorem exists_hasFibreSymbol_funLeft_comp_stencilOp [Finite C]
    [TopologicalSpace ((ι × C → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((ι × C → V) →ₗ[ℂ] (D' → W))] [ContinuousSMul ℂ ((ι × C → V) →ₗ[ℂ] (D' → W))]
    (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m) {o : C → Fin d → ℤ}
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) C (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {r : D' → ι'} {o' : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (r b, fun μ ↦ ((o' b μ : ℤ) : ZMod (N m))))
    (ho' : (Set.range o').Finite) (v : P → Fin d → ℤ) (A : P → ι' → ι → V →ₗ[ℂ] W) :
    ∃ σ : EuclideanSpace ℝ (Fin d) → (ι × C → V) →ₗ[ℂ] (D' → W),
      Continuous σ ∧ MomentumPeriodic σ ∧ HasFibreSymbol l (fun m ↦ (c m).prodSnd ι) c'
        (fun m ↦ LinearMap.funLeft ℂ W (g m) ∘ₗ stencilOp (fun p μ ↦ (v p μ : ZMod (N m))) A)
        σ := by
  classical
  obtain ⟨S, κ, hS, h⟩ := exists_hasLimitKernel_funLeft_comp_stencilOp hK hN hc g hg ho' v A
  exact h.exists_hasFibreSymbol hK hS

end Stencil

end CoreLean.WilsonLoop
