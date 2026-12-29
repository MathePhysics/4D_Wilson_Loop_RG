module

public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets
public import CoreLean.WilsonLoop.Core.FibreSymbolUnique
public import CoreLean.WilsonLoop.Core.LevelCoordinateCharts

/-!
# Operators given by one local formula have a fibre symbol

Supplement `S-sec:symbols`, "Symbols": at `U = 1` the fibres of the local operators of a step are
their infinite-volume symbols.  The local operators at `U = 1` (the projection `C(1)`, the
gauge-fixing map `A(1)`) are, on every torus of a sequence, given by one formula: at a point `y` of
the target, the value is a fixed linear map `A_i` of the values of the field at the integer offsets
`b` of a box from a point `g(y)` of the torus, the same on every torus.  If the points `g(y)` of the
points `y` of the cell at the origin of the target chart have integer coordinates which do not
depend on the torus, the operator is a decimated stencil (`eq_funLeft_comp_stencilOp_of_dependsOn`)
and its fibres in affine integer charts have a continuous periodic symbol
(`exists_hasFibreSymbol_funLeft_comp_stencilOp`).

## Main statements

* `exists_hasFibreSymbol_of_apply_eq_formula`: an operator given by one local formula on every
  torus of a sequence has a continuous periodic fibre symbol.
* `ZeroCouplingSetting.exists_hasFibreSymbol_of_apply_eq_formula`: the same for the operators of a
  level along the chain, from the bonds of the fine lattice of the level in the charts by the cells
  of `T^{(n+1)}` (`levelBondChart`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open AddAction Filter

noncomputable section

namespace CoreLean.WilsonLoop

section General

variable {α : Type*} {l : Filter α} {K N : α → ℕ} [∀ m, NeZero (K m)] [∀ m, NeZero (N m)]
  [∀ m, AddAction (Site (K m)) (Site (N m))]
  {ι ι' C D' V W : Type*} [Finite ι] [Finite C] [Finite D']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

attribute [local instance] AddAction.prodSnd

/-- **An operator given by one local formula has a fibre symbol** (Supplement `S-sec:symbols`,
"Symbols"): on the tori `(ℤ/N_m)^4`, `N_m = s K_m`, with affine integer charts `c_m` of the
translations of `(ℤ/K_m)^4` on the source (`FundamentalChart.IsAffineIntChart`), let `T_m` map the
fields with components `ι` to the functions on a space `Y_m` with a chart `c'_m` by the cell `D'`,
such that at every `y`, `T_m f (y)` is a fixed linear map `A_i` of the values of `f` at the integer
offsets of a box `[-R, R]⁴` from a point of the torus (`g_m y = (i, x)`, the same `A_i` on every
torus).  If the points `g_m` of the points of the cell at the origin of `c'_m` have labels `r d` and
integer coordinates `o d` which do not depend on the torus, then the fibres of `T_m` in the charts
`c_m` (on every component) and `c'_m` are, along `l` with `K_m → ∞`, a continuous periodic function
of the momentum alone: `T_m` is a stencil followed by the pull-back along `g_m`
(`eq_funLeft_comp_stencilOp_of_dependsOn`), whose fibres have such a symbol
(`exists_hasFibreSymbol_funLeft_comp_stencilOp`). -/
theorem exists_hasFibreSymbol_of_apply_eq_formula
    [TopologicalSpace ((ι × C → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((ι × C → V) →ₗ[ℂ] (D' → W))] [ContinuousSMul ℂ ((ι × C → V) →ₗ[ℂ] (D' → W))]
    (hK : Tendsto K l atTop) {s : ℕ} (hN : ∀ m, s * K m = N m) {o : C → Fin 4 → ℤ}
    {c : ∀ m, FundamentalChart (Site (K m)) C (Site (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*} [∀ m, AddAction (Site (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Site (K m)) D' (Y m)} {R : ℕ}
    {A : ι' → (ι × (Fin 4 → ℤ) → V) →ₗ[ℂ] W} (hA : ∀ i, DependsOn (A i) (offsetBox ι R))
    (g : ∀ m, Y m → ι' × Site (N m)) {r : D' → ι'} {o' : D' → Fin 4 → ℤ}
    (hg : ∀ m d, g m ((c' m).equiv (0, d)) = (r d, fun μ ↦ ((o' d μ : ℤ) : ZMod (N m))))
    {T : ∀ m, (ι × Site (N m) → V) →ₗ[ℂ] (Y m → W)}
    (hT : ∀ m f y, T m f y = A (g m y).1 fun b ↦
      f (b.1, (g m y).2 + fun μ ↦ (b.2 μ : ZMod (N m)))) :
    ∃ σ : EuclideanSpace ℝ (Fin 4) → (ι × C → V) →ₗ[ℂ] (D' → W),
      Continuous σ ∧ MomentumPeriodic σ ∧ HasFibreSymbol l (fun m ↦ (c m).prodSnd ι) c' T σ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨σ, hσ, hσp, hs⟩ := exists_hasFibreSymbol_funLeft_comp_stencilOp hK hN hc g hg
    (Set.toFinite _) (fun p : Site (2 * R + 1) ↦ ZMod.piValMinAbs p)
    fun p i i' ↦
      A i ∘ₗ LinearMap.single ℂ (fun _ : ι × (Fin 4 → ℤ) ↦ V) (i', ZMod.piValMinAbs p)
  refine ⟨σ, hσ, hσp, hs.mono fun m hm q ↦ ?_⟩
  rw [← hm q]
  congr 1
  exact eq_funLeft_comp_stencilOp_of_dependsOn hA _ (hT m)

end General

namespace ZeroCouplingSetting

open GaugeGroup
open scoped LevelAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **An operator of a level given by one local formula has a fibre symbol along the chain**
(Supplement `S-sec:symbols`, "Symbols"): `exists_hasFibreSymbol_of_apply_eq_formula` for maps from
the forms of the fine lattice of the level `j` of the step `n + 1` on the tori of the chain, in the
charts of the bonds by the cells of `T^{(n+1)}` (`levelBondChart`, affine by
`levelFineSiteChart_isAffineIntChart`). -/
theorem exists_hasFibreSymbol_of_apply_eq_formula (n j : ℕ) (hj : j ≤ n) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {ι D : Type*} [Finite D] {R : ℕ}
    {A : ι → (Fin 4 × (Fin 4 → ℤ) → V) →ₗ[ℂ] W} (hA : ∀ i, DependsOn (A i) (offsetBox (Fin 4) R))
    {Y : ℕ → Type*} [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
    {c : ∀ m, FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
    (g : ∀ m, Y m → ι × Site (P.levelFineSize n m j)) {r : D → ι} {o : D → Fin 4 → ℤ}
    (hg : ∀ m d, g m ((c m).equiv (0, d)) =
      (r d, fun μ ↦ ((o d μ : ℤ) : ZMod (P.levelFineSize n m j))))
    {T : ∀ m, (Fin 4 × Site (P.levelFineSize n m j) → V) →ₗ[ℂ] (Y m → W)}
    (hT : ∀ m f y, T m f y = A (g m y).1 fun b ↦
      f (b.1, (g m y).2 + fun μ ↦ (b.2 μ : ZMod (P.levelFineSize n m j)))) :
    ∃ σ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → V) →ₗ[ℂ] (D → W),
      Continuous σ ∧ MomentumPeriodic σ ∧
      HasFibreSymbol atTop (fun m ↦ P.levelBondChart n m j hj) c T σ :=
  let _ (m : ℕ) := P.levelFineSiteAction n m j
  CoreLean.WilsonLoop.exists_hasFibreSymbol_of_apply_eq_formula
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ (P.chainScales n m).L_pow_sub_mul_cellNum (hj.trans n.le_succ)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _))
      |>.trans ((P.chainScales n m).L_mul_cellNum_succ
        ((P.le_chainScales_k m (Nat.succ_le_succ hj)).trans (Nat.le_add_left _ _))).symm)
    (fun m ↦ P.levelFineSiteChart_isAffineIntChart n m j hj) hA g hg hT

end ZeroCouplingSetting

end CoreLean.WilsonLoop
