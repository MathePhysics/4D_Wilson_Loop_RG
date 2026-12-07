import CoreLean.WilsonLoop.Proof.ReflectionPositivity
import CoreLean.WilsonLoop.Proof.ConjugateRep

/-!
# Reflection positivity for Wilson loops on the lattice

The observable of a loop ensemble whose loops lie in the closed positive half of the torus
belongs to the algebra `𝒜₊` of [WL] `sec:lattice-reflection-positivity`, and the reflection
positivity of the lattice theory gives the positivity of the matrices of expectations
`𝔼[W_{𝒟_a} · Θ W_{𝒟_b}]` ([WL] `eq:reflected-loop` and `cor:reflection-positivity` at a fixed
cutoff, before the division by the normalisations).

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
([WL], before `cor:reflection-positivity`). -/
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
([WL] `lem:lattice-reflection-positivity` and `eq:reflected-loop`). -/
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

/-! ### Loops of the coarse lattice in the open positive half -/

namespace Reflection

variable {n : ℕ} (μ : Fin 4) (a : ZMod n)

/-- The level of a site of the finer lattice on the line in the direction `e_μ` through the
image of a site of the coarse lattice. -/
theorem level_scaleSite_add {r : ℕ} [NeZero n] [NeZero (r * n)] (x : Site n) (k : ℤ)
    (h0 : 0 ≤ (r : ℤ) * level μ a x + k) (h1 : (r : ℤ) * level μ a x + k < (r * n : ℕ)) :
    (level μ (scaleCoord r μ a) (scaleSite r x + k • unit (r * n) μ) : ℤ) =
      r * level μ a x + k := by
  have hmod : ((level μ a x : ℕ) : ℤ) ≡ ((x μ).val : ℤ) - (a.val : ℤ) [ZMOD n] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp [level]
  have hmod' := hmod.mul_left' (c := (r : ℤ))
  have he : (scaleSite r x + k • unit (r * n) μ) μ - scaleCoord r μ a =
      (((r : ℤ) * level μ a x + k : ℤ) : ZMod (r * n)) := by
    have h2 : (((r : ℤ) * level μ a x : ℤ) : ZMod (r * n)) =
        (((r : ℤ) * (((x μ).val : ℤ) - a.val) : ℤ) : ZMod (r * n)) := by
      rw [ZMod.intCast_eq_intCast_iff]
      simpa [Nat.cast_mul] using hmod'
    have hk : (k • unit (r * n) μ) μ = (k : ZMod (r * n)) := by simp [unit]
    simp only [scaleCoord, scaleSite, Pi.add_apply, hk, Pi.single_eq_same, Int.cast_add]
    rw [h2]
    push_cast
    ring
  rw [level, he, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

/-- A step orthogonal to `e_μ` does not change the level. -/
theorem level_add_zsmul_unit_of_ne (x : Site n) (k : ℤ) {ρ : Fin 4} (hρ : ρ ≠ μ) :
    level μ a (x + k • unit n ρ) = level μ a x := by
  simp [level, unit, Pi.single_eq_of_ne hρ.symm]

/-- A step in the direction `-e_μ` from a site of positive level lowers the level by one. -/
theorem level_sub_unit_self [NeZero n] (x : Site n) (h : 0 < level μ a x) :
    level μ a (x - unit n μ) = level μ a x - 1 := by
  unfold level at h ⊢
  have e : (x - unit n μ) μ - a = ((x μ - a).val - 1 : ℕ) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val]; simp [unit]; ring
  rw [e, ZMod.val_natCast_of_lt (by have := ZMod.val_lt (x μ - a); omega)]

variable {μ a}

/-- A path of the lattice with `n = 2m` sites per side whose bonds have their ends in the open
positive half of the torus lies, read on the lattice with `r * n` sites per side, in the closed
positive half of the finer torus. -/
theorem pathInPositive_refinePath {r m : ℕ} [NeZero n] [NeZero (r * n)] (hr : 0 < r)
    (hn : n = 2 * m) {γ : List (Bond n)}
    (h : ∀ b ∈ γ, InOpenHalf μ a m b.site ∧ InOpenHalf μ a m b.plus) :
    PathInPositive μ (scaleCoord r μ a) (r * m) (refinePath r γ) := by
  refine pathInPositive_of_inOpenHalf fun fb hfb ↦ ?_
  obtain ⟨cb, hcb, hfb⟩ := List.mem_flatMap.1 hfb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hfb
  rw [List.mem_range] at hj
  obtain ⟨x, ν, s⟩ := cb
  obtain ⟨⟨hℓ0, hℓm⟩, hp0, hpm⟩ := h _ hcb
  change 0 < level μ a x at hℓ0
  change level μ a x < m at hℓm
  set ℓ := level μ a x with hℓ
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hjZ : (j : ℤ) < r := by exact_mod_cast hj
  have hℓ0Z : (0 : ℤ) < ℓ := by exact_mod_cast hℓ0
  have hℓmZ : (ℓ : ℤ) < m := by exact_mod_cast hℓm
  -- the levels of the sites of the finer lattice on the line through the site
  have key : ∀ k : ℤ, 0 < (r : ℤ) * ℓ + k → (r : ℤ) * ℓ + k < (r * m : ℕ) →
      InOpenHalf μ (scaleCoord r μ a) (r * m) (scaleSite r x + k • unit (r * n) μ) := by
    intro k hk0 hkm
    have hlt : (r : ℤ) * ℓ + k < (r * n : ℕ) := by
      refine hkm.trans_le ?_
      exact_mod_cast Nat.mul_le_mul_left r (by omega)
    have e := level_scaleSite_add μ a x k hk0.le hlt
    refine ⟨?_, ?_⟩
    · have : (0 : ℤ) < level μ (scaleCoord r μ a) (scaleSite r x + k • unit (r * n) μ) := by
        rw [e]; exact hk0
      exact_mod_cast this
    · have : (level μ (scaleCoord r μ a) (scaleSite r x + k • unit (r * n) μ) : ℤ) <
          (r * m : ℕ) := by rw [e]; exact hkm
      exact_mod_cast this
  have hrm : (r : ℤ) * ℓ < (r * m : ℕ) := by push_cast; nlinarith
  have eneg : scaleSite r x + (-(j : ℤ)) • unit (r * n) ν - unit (r * n) ν =
      scaleSite r x + (-((j : ℤ) + 1)) • unit (r * n) ν := by
    rw [neg_add, add_smul, neg_one_smul, sub_eq_add_neg, add_assoc]
  have epos : scaleSite r x + (j : ℤ) • unit (r * n) ν + unit (r * n) ν =
      scaleSite r x + ((j : ℤ) + 1) • unit (r * n) ν := by
    rw [add_smul, one_smul, add_assoc]
  by_cases hν : ν = μ
  · subst hν
    cases s
    · -- the bond `(x, x - e_μ)`: the levels `r ℓ - j` and `r ℓ - j - 1`
      have hp : 0 < level ν a (x - unit n ν) := hp0
      rw [level_sub_unit_self ν a x hℓ0] at hp
      have h2 : (2 : ℤ) ≤ ℓ := by omega
      refine ⟨key (-(j : ℤ)) (by nlinarith) (by linarith), ?_⟩
      change InOpenHalf ν _ _ (scaleSite r x + (-(j : ℤ)) • unit (r * n) ν - unit (r * n) ν)
      rw [eneg]
      exact key _ (by nlinarith) (by linarith)
    · -- the bond `(x, x + e_μ)`: the levels `r ℓ + j` and `r ℓ + j + 1`
      have hp : level ν a (x + unit n ν) < m := hpm
      rw [level_add_unit_self ν a x (by omega)] at hp
      have h2 : (ℓ : ℤ) + 1 < m := by omega
      have hm : (r : ℤ) * (ℓ + 1) < (r * m : ℕ) := by push_cast; nlinarith
      refine ⟨key (j : ℤ) (by nlinarith) (by nlinarith), ?_⟩
      change InOpenHalf ν _ _ (scaleSite r x + (j : ℤ) • unit (r * n) ν + unit (r * n) ν)
      rw [epos]
      exact key _ (by nlinarith) (by nlinarith)
  · -- a bond orthogonal to `e_μ`: all its sites have the level `r ℓ`
    have h0 := key 0 (by simpa using mul_pos hrZ hℓ0Z) (by simpa using hrm)
    rw [zero_smul, add_zero] at h0
    have hsite : ∀ k : ℤ, InOpenHalf μ (scaleCoord r μ a) (r * m)
        (scaleSite r x + k • unit (r * n) ν) := fun k ↦ by
      unfold InOpenHalf at h0 ⊢
      rwa [level_add_zsmul_unit_of_ne _ _ _ _ hν]
    cases s
    · refine ⟨hsite _, ?_⟩
      change InOpenHalf μ _ _ (scaleSite r x + (-(j : ℤ)) • unit (r * n) ν - unit (r * n) ν)
      rw [eneg]
      exact hsite _
    · refine ⟨hsite _, ?_⟩
      change InOpenHalf μ _ _ (scaleSite r x + (j : ℤ) • unit (r * n) ν + unit (r * n) ν)
      rw [epos]
      exact hsite _


/-- An ensemble of the lattice with `n = 2m` sites per side whose bonds have their ends in the
open positive half of the torus lies, read on the lattice with `r * n` sites per side, in the
closed positive half of the finer torus. -/
theorem ensembleInPositive_of_inOpenHalf {N r m : ℕ} {G : GaugeGroup N} [NeZero n]
    [NeZero (r * n)] (hr : 0 < r) (hn : n = 2 * m) {E : Ensemble n G}
    (h : ∀ p ∈ E.loops, ∀ b ∈ p.1.bonds, InOpenHalf μ a m b.site ∧ InOpenHalf μ a m b.plus) :
    EnsembleInPositive μ (scaleCoord r μ a) (r * m) E :=
  fun p hp ↦ pathInPositive_refinePath hr hn (h p hp)

end Reflection

open scoped ComplexConjugate in
/-- **Reflection positivity for Wilson loops** ([WL] `cor:reflection-positivity`(i) at a fixed
cutoff, before the division by the normalisations): let the lattice of the level have `n = 2m`
sites per side, and let `θ` be the reflection `x_μ ↦ 2a - x_μ`.  For ensembles
`𝒟_1, …, 𝒟_k` whose loops lie in the open half `{a < x_μ < a + m}`, the matrix
`(𝔼[W_{𝒟_a} · W_{θ 𝒟̄_b}])_{a,b}` of the lattice theory with `r * n` sites per side is positive
semidefinite. -/
theorem Reflection.posSemidef_of_inOpenHalf {N n : ℕ}
    [NeZero n] {G : GaugeGroup N} [CompactSpace G.carrier] {r m : ℕ} [NeZero (r * n)]
    (hr : 0 < r) (hn : n = 2 * m) (β : ℝ) (μ : Fin 4) (a : ZMod n) {ι : Type*} [Fintype ι]
    {E : ι → Ensemble n G}
    (hE : ∀ i, ∀ p ∈ (E i).loops, ∀ b ∈ p.1.bonds,
      Reflection.InOpenHalf μ a m b.site ∧ Reflection.InOpenHalf μ a m b.plus) (c : ι → ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ ∑ i, ∑ j, c i * conj (c j) * expect G (r * n) β
      (fun V ↦ (E i).observable r V *
        ((E j).conj.map (LatticeSymm.reflection μ a)).observable r V) = t :=
  Reflection.expect_sum_observable_mul_observable_reflection (m := r * m) (by rw [hn]; ring) β μ a
    (fun i ↦ Reflection.ensembleInPositive_of_inOpenHalf (μ := μ) (a := a) hr hn (hE i)) c

end WilsonLoop

end CoreLean
