module

public import CoreLean.WilsonLoop.Core.LandauSystemOneKernel
public import CoreLean.WilsonLoop.Core.MomentumDist

/-!
# The symbols of the Landau system at `U = 1` have no common kernel off the periods

The linearised Landau system at `U = 1` on the tori of the chain consists of the constraint
`E₁ = Q_{n+1}(1)`, the criticality `E₂ = Π 𝐇(1)` and the Landau gauge `E₃ = Π' Δ Dᵀ`
(`Core/LandauSystemOne.lean`).  Its normal equations have the Gram operator
`A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃`, with the symbol `q^*q + e₂^*e₂ + e₃^*e₃`, invertible at every
momentum (`exists_hasFibreSymbol_chainLandauGramOne`): at `p ≢ 0` the three symbols have no common
kernel (`inf_ker_chainLandauSymbols_eq_bot`, Supplement `S-lem:top-taylor` (i)), and at `p ≡ 0`
the system itself has none (`isUnit_chainLandauGramSymbol_zero`,
`Core/LandauSystemOneKernel.lean`).

This is the argument of `DomainSeq.eq_zero_of_inLandauGauge_oneC` on one fibre.  The symbols being
fixed by the operators (`HasFibreSymbol.unique`), `e₂ = (1 - q^*(qq^*)⁻¹q) h` and
`e₃ = (1 - g^*g) d^*d d^*` (`criticalitySymbol`, `landauGaugeSymbol`), and
`q d = d̄ g` (`comp_levelGaugeSymbol_eq`, from `Q_{n+1}(1)D = D̄_{n+1}(1)P_{n+1}(1)`,
`chainAverageOne_comp_chainLevelGaugeAction_one`).  Let `qv = e₂v = e₃v = 0`.
* `e₂v = 0` puts `hv` in the range of `q^*`, so `⟨v, hv⟩ = 0` as `qv = 0`
  (`RealForm.sesqExtend_inner_eq_zero_of_mem_range_adjoint`); at `p ≢ 0` this makes `v` a twisted
  gradient, `v = dω` (`mem_range_levelGaugeSymbol_of_sesqExtend_hessian_eq_zero`: the fibre of
  `𝐇(1)` is `½ c^*c`, `c` the symbol of the curvature, and the twisted cell complex has no harmonic
  `1`-forms, `Core/TowerCurvatureSymbol.lean`).
* `d̄gω = qdω = 0` and `d̄` is injective at `p ≢ 0` (`levelGaugeSymbol_injective`), so `gω = 0`.
* `e₃v = 0` puts `Δ²ω` in the range of `g^*`, `Δ = d^*d`, so `Δω = 0`
  (`RealForm.eq_zero_of_adjoint_comp_self_apply_mem_range_adjoint`), and `v = dω = 0`
  (`RealForm.ker_adjoint_comp_self`).

## Main statements

* `ZeroCouplingSetting.comp_levelGaugeSymbol_eq`: `q(p) d(p) = d̄(p) g(p)` for the symbols of
  `Q_{n+1}(1)` and `P_{n+1}(1)`.
* `ZeroCouplingSetting.mem_range_levelGaugeSymbol_of_sesqExtend_hessian_eq_zero`: the null vectors
  of the symbol of `𝐇(1)` are twisted gradients at `p ≢ 0`.
* `ZeroCouplingSetting.inf_ker_chainLandauSymbols_eq_bot`: the symbols of the three equations have
  no common kernel at `p ≢ 0`.
* `ZeroCouplingSetting.exists_hasFibreSymbol_chainLandauGramOne`: the symbol of `A`, invertible at
  every `p`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:top-taylor` (i), `S-sec:symbols` ("Symbols"),
  `S-eq:covariance-of-average`.
* Core `prop:fixed-points`, `def:landau-gauge`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction LieSpace LinearMap.ModuleTopology InnerProductSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The symbols of the averages intertwine the symbols of the gradients**:
`q(p) d(p) = d̄(p) g(p)` at every momentum, for continuous periodic symbols `q` of `Q_{n+1}(1)` and
`g` of `P_{n+1}(1)` along the chain, `d`, `d̄` the symbols of the gradients `D̄_0(1)`, `D̄_{n+1}(1)`
(`levelGaugeSymbol`).  Both sides are symbols of `Q_{n+1}(1)D = D̄_{n+1}(1)P_{n+1}(1)`
(`chainAverageOne_comp_chainLevelGaugeAction_one`, `HasFibreSymbol.comp`), continuous and periodic,
hence equal (`HasFibreSymbol.unique`). -/
theorem comp_levelGaugeSymbol_eq (n : ℕ)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl) (fun m ↦ P.complexChainAverageOne n m) q)
    (hqc : Continuous q)
    (hqper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p)
    {g : EuclideanSpace ℝ (Fin 4) →
      ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hg : HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m (n + 1) le_rfl)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m (n + 1)))) (P.chainGaugeAverageOne n m)) g)
    (hgc : Continuous g)
    (hgper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, g (p + ℓ) = g p)
    (p : EuclideanSpace ℝ (Fin 4)) :
    q p ∘ₗ P.levelGaugeSymbol n 0 p = P.levelGaugeSymbol n (n + 1) p ∘ₗ g p := by
  have hPi (m : ℕ) :=
    (P.isIntertwiningMap_chainGaugeAverageOne (n := n) (m := m)).extendHom_translationL2
      (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
  have h₁ := (P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)).comp hq
    (.of_forall fun m ↦
      P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one (m := m) (Nat.zero_le _))
  have h₂ := hg.comp (P.hasFibreSymbol_chainLevelGaugeAction_one n (n + 1) le_rfl)
    (.of_forall hPi)
  have hT : ∀ m, P.complexChainAverageOne n m ∘ₗ P.complexChainLevelGaugeAction n m 1 0 =
      P.complexChainLevelGaugeAction n m 1 (n + 1) ∘ₗ
        (cellForm (Site (P.levelSize n m 0))).extendHom
          (cellForm (Site (P.levelSize n m (n + 1)))) (P.chainGaugeAverageOne n m) := fun m ↦ by
    rw [← RealForm.extendHom_comp, ← RealForm.extendHom_comp,
      P.chainAverageOne_comp_chainLevelGaugeAction_one]
  simp only [hT] at h₁
  exact congrFun (h₁.unique (P.tendsto_chainScales_cellNum n (n + 1)) h₂
    (hqc.linearMap_comp (P.continuous_levelGaugeSymbol n 0))
    ((P.continuous_levelGaugeSymbol n (n + 1)).linearMap_comp hgc)
    (fun ℓ hℓ p ↦ by
      dsimp only; rw [hqper ℓ hℓ, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ])
    fun ℓ hℓ p ↦ by rw [hgper ℓ hℓ, P.levelGaugeSymbol_add_of_mem_cubicLattice n (n + 1) p hℓ]) p

/-- **The null vectors of the symbol of the Hessian are twisted gradients off the periods**
(Supplement `S-sec:symbols`, "Cosets": "the kernel of `h` on `(ran D)^⊥` consists of harmonic
`1`-forms, which are constant"; read on one fibre): for a continuous periodic symbol `h` of `𝐇(1)`
on the bonds of the fine lattice along the chain, at a momentum `p ≢ 0` a vector `v` of the fibre
with `⟨v, h(p)v⟩ = 0` is `d(p)ω` for a vector `ω` of the fibre of the sites, `d = levelGaugeSymbol`
the symbol of the gradient `D̄_0(1)`.  The symbol is `h(p) = ½ c(p)^* c(p)`, `c` the symbol of the
curvature (`eq_hessianSymbol_of_hasFibreSymbol`), so `c(p)v = 0`
(`sesqExtend_hessianSymbol_apply_self_eq_zero_iff`), and `ker c(p) = ran d(p)` off the periods
(`ker_hessianSymbol_eq_range_levelGaugeSymbol`). -/
theorem mem_range_levelGaugeSymbol_of_sesqExtend_hessian_eq_zero (n : ℕ)
    {h : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hh : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (levelHessian G.lieInput_of_compactSpace (1 : Config N (P.levelSize n m 0)))) h)
    (hhc : Continuous h)
    (hhper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, h (p + ℓ) = h p)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p)
    {v : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ}
    (hv : (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).sesqExtend (innerₗ _) v (h p v) = 0) :
    v ∈ LinearMap.range (P.levelGaugeSymbol n 0 p) := by
  obtain rfl := P.eq_hessianSymbol_of_hasFibreSymbol n hh hhc hhper
  rw [P.sesqExtend_hessianSymbol_apply_self_eq_zero_iff] at hv
  rw [← P.ker_hessianSymbol_eq_range_levelGaugeSymbol n (momentumDist_pos_iff.1 hp),
    ker_hessianSymbol]
  exact hv

/-- **The symbols of the three equations have no common kernel off `p ≡ 0`** (Supplement
`S-lem:top-taylor` (i): `X = H_kB` is the only solution of the equations of the lift; Core
`prop:fixed-points`, `def:landau-gauge`): for continuous periodic symbols `q`, `e₂`, `e₃` of the
constraint `Q_{n+1}(1)`, the criticality `E₂` and the Landau gauge `E₃` along the chain, at every
momentum `p ≢ 0` the three fibres have no common kernel.  The symbols are fixed by the operators
(`HasFibreSymbol.unique`: the momenta of the tori are dense, and the symbols periodic), so the
statement does not depend on the choice of `q`, `e₂`, `e₃`.  The periodicity is needed: the
operators fix their symbols only at the momenta of the tori, in `(-π, π]^4`; multiplied by a
continuous function equal to `1` on `[-π, π]^4` and vanishing at a point `p₀` outside, continuous
symbols stay symbols, and all vanish at `p₀`.

The argument of `DomainSeq.eq_zero_of_inLandauGauge_oneC` on one fibre (module docstring). -/
theorem inf_ker_chainLandauSymbols_eq_bot (n : ℕ)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    {e₂ : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    {e₃ : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ P.complexChainAverageOne n m) q)
    (he₂ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainCriticalityOne n m) e₂)
    (he₃ : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainLandauGaugeOne n m) e₃)
    (hqc : Continuous q) (he₂c : Continuous e₂) (he₃c : Continuous e₃)
    (hqper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p)
    (he₂per : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, e₂ (p + ℓ) = e₂ p)
    (he₃per : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, e₃ (p + ℓ) = e₃ p)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : 0 < momentumDist p) :
    LinearMap.ker (q p) ⊓ LinearMap.ker (e₂ p) ⊓ LinearMap.ker (e₃ p) = ⊥ := by
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  -- the symbols are the explicit ones
  obtain ⟨q₀, hq₀, hq₀c, hq₀per, hsurj⟩ :=
    P.exists_hasFibreSymbol_seqComp_chainLevelStep_one n (n + 1) le_rfl
  obtain rfl : q = q₀ := hq.unique hK hq₀ hqc hq₀c hqper hq₀per
  have hh := P.hasFibreSymbol_levelHessian_one n
  have hhc := P.continuous_hessianSymbol n
  have hhper (ℓ) (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) (p) :=
    P.hessianSymbol_add_of_mem_cubicLattice n p hℓ
  obtain ⟨hE₂, hE₂c, hE₂per⟩ :=
    P.hasFibreSymbol_chainCriticalityOne n hq hqc hqper hsurj hh hhc hhper
  obtain rfl := he₂.unique hK hE₂ he₂c hE₂c he₂per hE₂per
  obtain ⟨g, hg, hgc, hgper⟩ := P.exists_hasFibreSymbol_chainGaugeAverageOne n
  obtain ⟨hE₃, hE₃c, hE₃per⟩ := P.hasFibreSymbol_chainLandauGaugeOne n hg hgc hgper
  obtain rfl := he₃.unique hK hE₃ he₃c hE₃c he₃per hE₃per
  refine eq_bot_iff.2 fun v hv ↦ ?_
  obtain ⟨⟨hv₁, hv₂⟩, hv₃⟩ := hv
  rw [SetLike.mem_coe, LinearMap.mem_ker] at hv₁ hv₂ hv₃
  rw [Submodule.mem_bot]
  -- `e₂v = 0`: `hv` is in the range of `q^*`, so `v = dω`
  rw [criticalitySymbol, averageKerProjSymbol, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] at hv₂
  obtain ⟨ω, rfl⟩ := P.mem_range_levelGaugeSymbol_of_sesqExtend_hessian_eq_zero n hh hhc hhper hp
    (RealForm.sesqExtend_inner_eq_zero_of_mem_range_adjoint hv₁ ⟨_, hv₂.symm⟩)
  -- `qv = 0`: `d̄gω = qdω = 0`, so `gω = 0`
  have hgω : g p ω = 0 := P.levelGaugeSymbol_injective n (n + 1) (momentumDist_pos_iff.1 hp) <| by
    rw [map_zero, ← LinearMap.comp_apply,
      ← P.comp_levelGaugeSymbol_eq n hq hqc hqper hg hgc hgper p, LinearMap.comp_apply, hv₁]
  -- `e₃v = 0`: `Δ²ω` is in the range of `g^*`, so `Δω = 0` and `dω = 0`
  rw [landauGaugeSymbol, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero] at hv₃
  have hΔ := RealForm.eq_zero_of_adjoint_comp_self_apply_mem_range_adjoint hgω
    (e := cellForm (Fin 4 → Fin (L ^ (n + 1 - 0))))
    (e₁ := cellForm (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))
    (e₂ := cellForm (Fin 4 → Fin (L ^ (n + 1 - 0))))
    (T := (cellForm (Fin 4 → Fin (L ^ (n + 1 - 0)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0))))) (P.levelGaugeSymbol n 0 p) ∘ₗ
        P.levelGaugeSymbol n 0 p) (by
      rw [RealForm.adjoint_comp _ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))))
        (cellForm (Fin 4 → Fin (L ^ (n + 1 - 0)))), RealForm.adjoint_adjoint]
      exact ⟨_, hv₃.symm⟩)
  rw [← LinearMap.mem_ker, RealForm.ker_adjoint_comp_self, LinearMap.mem_ker] at hΔ
  exact hΔ

/-- **The symbol of the Gram operator of the Landau system** (Supplement `S-sec:symbols`,
"Symbols"): for a symbol `q` of `Q_{n+1}(1)` along the chain, continuous and periodic, the complex
extension of `A = E₁ᵀE₁ + E₂ᵀE₂ + E₃ᵀE₃` (`chainLandauGramOne`) has a symbol `s`, continuous and
periodic, invertible at every `p`: `s(p) = q(p)^*q(p) + e₂(p)^*e₂(p) + e₃(p)^*e₃(p)`
(`HasFibreSymbol.adjoint_comp`), whose kernel is the common kernel of `q(p)`, `e₂(p)`, `e₃(p)`
(`RealForm.ker_adjoint_comp_self_add_add`), trivial off `p ≡ 0`
(`inf_ker_chainLandauSymbols_eq_bot`); at `p ≡ 0` the symbol is `s(0)` (periodicity), invertible as
the Landau system at `U = 1` has no kernel (`isUnit_chainLandauGramSymbol_zero`). -/
theorem exists_hasFibreSymbol_chainLandauGramOne (n : ℕ)
    {q : EuclideanSpace ℝ (Fin 4) → (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))) → 𝔤ᶜ)}
    (hq : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m (n + 1) le_rfl)
      (fun m ↦ P.complexChainAverageOne n m) q)
    (hqc : Continuous q)
    (hqper : ∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, q (p + ℓ) = q p) :
    ∃ s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ),
      HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.complexChainLandauGramOne n m)
        s ∧
      Continuous s ∧ (∀ ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi, ∀ p, s (p + ℓ) = s p) ∧
      ∀ p, IsUnit (s p) := by
  obtain ⟨e₂, he₂, he₂c, he₂per⟩ := P.exists_hasFibreSymbol_chainCriticalityOne n
  obtain ⟨e₃, he₃, he₃c, he₃per⟩ := P.exists_hasFibreSymbol_chainLandauGaugeOne n
  have h := ((HasFibreSymbol.adjoint_comp _ _ _ hq hq
    (.of_forall fun _ ↦ P.isIntertwiningMap_chainAverageOne)
    (.of_forall fun _ ↦ P.isIntertwiningMap_chainAverageOne)).add
    (HasFibreSymbol.adjoint_comp _ _ _ he₂ he₂
      (.of_forall fun _ ↦ P.isIntertwiningMap_chainCriticalityOne)
      (.of_forall fun _ ↦ P.isIntertwiningMap_chainCriticalityOne))).add
    (HasFibreSymbol.adjoint_comp _ _ _ he₃ he₃
      (.of_forall fun _ ↦ P.isIntertwiningMap_chainLandauGaugeOne)
      (.of_forall fun _ ↦ P.isIntertwiningMap_chainLandauGaugeOne))
  have hadj {D D' : Type} [Fintype D] [Fintype D']
      {t : EuclideanSpace ℝ (Fin 4) → (D → 𝔤ᶜ) →ₗ[ℂ] (D' → 𝔤ᶜ)} (ht : Continuous t) :
      Continuous fun p ↦ (cellForm D).adjoint (cellForm D') (t p) ∘ₗ t p :=
    ((RealForm.continuous_adjoint _ _).comp ht).linearMap_comp ht
  set s : EuclideanSpace ℝ (Fin 4) → Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
    fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (n + 1)))))) (q p) ∘ₗ q p +
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (e₂ p) ∘ₗ e₂ p +
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).adjoint
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (e₃ p) ∘ₗ e₃ p
  have h' : HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _)) (fun m ↦ P.complexChainLandauGramOne n m)
      s := by
    convert h using 2 with m
    rw [complexChainLandauGramOne, chainLandauGramOne, RealForm.extend_add, RealForm.extend_add,
      RealForm.extendHom_self, RealForm.extendHom_self, RealForm.extendHom_self]
  have hper (ℓ) (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) (p) : s (p + ℓ) = s p := by
    simp only [s, hqper ℓ hℓ, he₂per ℓ hℓ, he₃per ℓ hℓ]
  refine ⟨s, h', ?_, hper, fun p ↦ ?_⟩
  · exact ((hadj hqc).add (hadj he₂c)).add (hadj he₃c)
  -- at `p ≢ 0` the symbols have no common kernel, at `p ≡ 0` the system has none
  by_cases hp : 0 < momentumDist p
  · rw [LinearMap.isUnit_iff_ker_eq_bot, RealForm.ker_adjoint_comp_self_add_add]
    exact P.inf_ker_chainLandauSymbols_eq_bot n hq he₂ he₃ hqc he₂c he₃c hqper he₂per he₃per hp
  · rw [← zero_add p, hper p (not_not.1 (mt momentumDist_pos_iff.2 hp)) 0]
    exact P.isUnit_chainLandauGramSymbol_zero n h'

end ZeroCouplingSetting

end CoreLean.WilsonLoop
