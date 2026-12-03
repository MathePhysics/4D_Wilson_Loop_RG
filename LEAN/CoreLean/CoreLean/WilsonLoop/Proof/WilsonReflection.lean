import CoreLean.WilsonLoop.Proof.ReflectionPositivity
import CoreLean.WilsonLoop.Proof.ConjugateRep

/-!
# Reflection positivity for Wilson loops on the lattice

The observable of a loop ensemble whose loops lie in the closed positive half of the torus
belongs to the algebra `𝒜₊` of [WL] l.4433, and the reflection positivity of the lattice theory
gives the positivity of the matrices of expectations `𝔼[W_{𝒟_a} · Θ W_{𝒟_b}]` ([WL] l.4462 and
`cor:reflection-positivity` at a fixed cutoff, before the division by the normalisations).

## Main definitions

* `CoreLean.WilsonLoop.Reflection.posCoord`: the positive bond which carries the value of the
  field on a bond.
* `CoreLean.WilsonLoop.Reflection.PathInPositive`: a path all of whose bonds lie in `E₊ ∪ E₀`.
* `CoreLean.WilsonLoop.Reflection.EnsembleInPositive`: an ensemble whose loops, read on a finer
  lattice, are such paths.

## Main results

* `CoreLean.WilsonLoop.Reflection.dependsOnPositive_observable`: the observable of such an
  ensemble depends only on the field on `E₊ ∪ E₀`.
* `CoreLean.WilsonLoop.Reflection.expect_sum_observable_mul_conj_pullback`: the matrix
  `(𝔼[W_{𝒟_a} · Θ W_{𝒟_b}])` is positive semidefinite.
-/

open scoped ComplexConjugate

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Reflection

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N} (μ : Fin 4) (a : ZMod n) (m : ℕ)

/-- The positive bond which carries the value of the field on the bond `b`: `b` itself if it is
positive, and the reversed bond otherwise. -/
def posCoord (b : Bond n) : Fin 4 × Site n :=
  (b.dir, if b.pos then b.site else b.site - unit n b.dir)

omit [NeZero n] in
theorem val_eq_of_posCoord {V W : GField G n} {b : Bond n}
    (h : V (posCoord b).1 (posCoord b).2 = W (posCoord b).1 (posCoord b).2) :
    V.val b = W.val b := by
  refine Subtype.ext ?_
  obtain ⟨x, ν, s⟩ := b
  cases s <;> simp_all [posCoord, GField.val, Config.val, GField.toConfig]

/-- All the bonds of the path lie in the closed positive half `E₊ ∪ E₀` of the torus. -/
def PathInPositive (γ : List (Bond n)) : Prop :=
  ∀ b ∈ γ, OnPositive μ a m (posCoord b) ∨ OnPlane μ a m (posCoord b)

variable {μ a m}

omit [NeZero n] in
/-- The parallel transport along a path in the closed positive half depends only on the field
on `E₊ ∪ E₀`. -/
theorem PathInPositive.hol_congr {γ : List (Bond n)} (hγ : PathInPositive μ a m γ)
    {V W : GField G n}
    (h : ∀ ν x, OnPositive μ a m (ν, x) ∨ OnPlane μ a m (ν, x) → V ν x = W ν x) :
    V.hol γ = W.hol γ := by
  rw [GField.hol_eq_prod, GField.hol_eq_prod]
  exact congrArg List.prod (List.map_congr_left fun b hb ↦
    val_eq_of_posCoord (h _ _ (hγ b hb)))

omit [NeZero n] in
theorem level_sub_unit_of_ne (x : Site n) {ρ : Fin 4} (hρ : ρ ≠ μ) :
    level μ a (x - unit n ρ) = level μ a x := by
  simp [level, unit, Pi.single_eq_of_ne hρ.symm]

/-- The site lies in the open positive half `{a < x_μ < a + m}` of the torus
([WL] l.212). -/
def InOpenHalf (μ : Fin 4) (a : ZMod n) (m : ℕ) (x : Site n) : Prop :=
  0 < level μ a x ∧ level μ a x < m

omit [NeZero n] in
/-- A bond with both ends in the open positive half belongs to `E₊`. -/
theorem onPositive_posCoord {b : Bond n} (h₁ : InOpenHalf μ a m b.site)
    (h₂ : InOpenHalf μ a m b.plus) : OnPositive μ a m (posCoord b) := by
  obtain ⟨x, ν, s⟩ := b
  unfold InOpenHalf at h₁ h₂
  by_cases hν : ν = μ
  · subst hν
    cases s
    · simpa [OnPositive, posCoord, Bond.plus] using h₂.2
    · simpa [OnPositive, posCoord] using h₁.2
  · cases s
    · simpa [OnPositive, posCoord, hν, level_sub_unit_of_ne x hν] using h₁
    · simpa [OnPositive, posCoord, hν] using h₁

omit [NeZero n] in
/-- A path whose bonds have their ends in the open positive half lies in the closed positive
half. -/
theorem pathInPositive_of_inOpenHalf {γ : List (Bond n)}
    (h : ∀ b ∈ γ, InOpenHalf μ a m b.site ∧ InOpenHalf μ a m b.plus) :
    PathInPositive μ a m γ :=
  fun b hb ↦ Or.inl (onPositive_posCoord (h b hb).1 (h b hb).2)

end Reflection

namespace Reflection

variable {N n : ℕ} {G : GaugeGroup N} {r : ℕ} [NeZero (r * n)] (μ : Fin 4) (a : ZMod (r * n))
  (m : ℕ)

/-- The loops of the ensemble, read on the lattice with `r * n` sites per side, lie in the closed
positive half of the torus. -/
def EnsembleInPositive (E : Ensemble n G) : Prop :=
  ∀ p ∈ E.loops, PathInPositive μ a m (refinePath r p.1.bonds)

variable {μ a m}

omit [NeZero (r * n)] in
/-- The observable of an ensemble in the closed positive half belongs to `𝒜₊`. -/
theorem dependsOnPositive_observable {E : Ensemble n G} (hE : EnsembleInPositive μ a m E) :
    DependsOnPositive μ a m (E.observable r) := by
  intro V W h
  unfold Ensemble.observable Loop.hol
  exact congrArg List.prod (List.map_congr_left fun p hp ↦ by
    rw [(hE p hp).hol_congr h])

variable [CompactSpace G.carrier]

/-- **Reflection positivity for Wilson loops** at a fixed cutoff: for ensembles
`𝒟_1, …, 𝒟_k` whose loops lie in the closed positive half of the torus, the matrix
`(𝔼[W_{𝒟_a} · Θ W_{𝒟_b}])_{a,b}`, with `(Θ F)(U) = conj (F(θ U))`, is positive semidefinite
([WL] `lem:lattice-reflection-positivity` and l.4462). -/
theorem expect_sum_observable_mul_conj_pullback (hn : r * n = 2 * m) (β : ℝ) {ι : Type*}
    [Fintype ι] {E : ι → Ensemble n G} (hE : ∀ i, EnsembleInPositive μ a m (E i)) (c : ι → ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∑ i, ∑ j, c i * conj (c j) * expect G (r * n) β
      (fun V ↦ (E i).observable r V *
        conj ((E j).observable r ((LatticeSymm.reflection μ a).pullback V))) = t :=
  expect_sum_mul_conj_pullback hn β (fun i ↦ ((E i).continuous_observable r).measurable)
    (fun i V ↦ (E i).norm_observable_le_one r V) (fun i ↦ dependsOnPositive_observable (hE i)) c

end Reflection

/-! ### The reflected ensemble -/

section Reflected

variable {N n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- The position of the reflection hyperplane `{x_μ = a}` of the lattice with `n` sites per side
on the lattice with `r * n` sites per side. -/
def scaleCoord (r : ℕ) (μ : Fin 4) (a : ZMod n) : ZMod (r * n) :=
  scaleSite r (Pi.single μ a) μ

/-- A reflection of the lattice with `n` sites per side is a reflection of the lattice with
`r * n` sites per side. -/
theorem LatticeSymm.scale_reflection (r : ℕ) (μ : Fin 4) (a : ZMod n) :
    (LatticeSymm.reflection μ a).scale r = LatticeSymm.reflection μ (scaleCoord r μ a) := by
  have h2 : (Pi.single μ (2 * a) : Site n) = Pi.single μ a + Pi.single μ a := by
    rw [← Pi.single_add, two_mul]
  have hs : scaleSite r (Pi.single μ a : Site n) = Pi.single μ (scaleCoord r μ a) := by
    funext ν
    by_cases hν : ν = μ
    · subst hν; simp [scaleCoord]
    · simp [scaleSite, Pi.single_eq_of_ne hν]
  have hshift : scaleSite r (Pi.single μ (2 * a) : Site n) =
      Pi.single μ (2 * scaleCoord r μ a) := by
    rw [h2, scaleSite_add, hs, ← Pi.single_add, two_mul]
  simp only [LatticeSymm.scale, LatticeSymm.reflection, hshift]

/-- `Θ W_𝒟 = W_{θ 𝒟̄}`: the reflection of the observable of an ensemble is the observable of the
ensemble of the reflected loops with the conjugate characters ([WL] `eq:reflected-loop`). -/
theorem Ensemble.observable_map_reflection_conj (E : Ensemble n G) (r : ℕ) [NeZero (r * n)]
    (μ : Fin 4) (a : ZMod n) (V : GField G (r * n)) :
    (E.conj.map (LatticeSymm.reflection μ a)).observable r V =
      conj (E.observable r ((LatticeSymm.reflection μ (scaleCoord r μ a)).pullback V)) := by
  rw [Ensemble.observable_map, Ensemble.observable_conj, LatticeSymm.scale_reflection]

/-- **Reflection positivity for Wilson loops**: for ensembles `𝒟_1, …, 𝒟_k` at one level whose
loops lie in the closed positive half of the torus, the matrix
`(𝔼[W_{𝒟_a} · W_{θ 𝒟̄_b}])_{a,b}` is positive semidefinite at every cutoff
([WL] `cor:reflection-positivity`(i), before the division by the normalisations). -/
theorem Reflection.expect_sum_observable_mul_observable_reflection [CompactSpace G.carrier]
    {r : ℕ} [NeZero (r * n)] {m : ℕ} (hn : r * n = 2 * m) (β : ℝ) (μ : Fin 4) (a : ZMod n)
    {ι : Type*} [Fintype ι] {E : ι → Ensemble n G}
    (hE : ∀ i, Reflection.EnsembleInPositive μ (scaleCoord r μ a) m (E i)) (c : ι → ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∑ i, ∑ j, c i * conj (c j) * expect G (r * n) β
      (fun V ↦ (E i).observable r V *
        ((E j).conj.map (LatticeSymm.reflection μ a)).observable r V) = t := by
  simpa only [Ensemble.observable_map_reflection_conj] using
    Reflection.expect_sum_observable_mul_conj_pullback hn β hE c

end Reflected

end WilsonLoop

end CoreLean
