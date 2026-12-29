module

public import CoreLean.WilsonLoop.Core.BondsInEmpty
public import CoreLean.WilsonLoop.Core.JacobianFactor
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.TorusOldActionBound
public import CoreLean.WilsonLoop.Core.UnitLattice

/-!
# The regular configurations of a level of a torus

The induction of Core `thm:small-field-step` (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads
the old action at configurations whose pairs lie in the spaces `𝔘^c_j(·; ᾱ₀, ᾱ₁)` of
`def:pair-space`.  The configurations at which the old action of a torus is read
(`torusOldAction`) are minimal configurations of their averages: the backgrounds `U_{j+1}(W)` and
the moved minimisers `U_j(A)` of the fluctuations.  At such a *critical* configuration the
condition (iv) of `def:pair-space` costs nothing, a critical configuration being its own derived
configuration (`lem:critical-membership`), and the conditions on the plaquettes and the current
are those of the regular fields `𝔘(α)` of the torus sequence of the level (`def:regular-fields`).
This file defines these configurations, `torusRegularLevel`, and proves at them the properties of
the step which the induction on the levels reads (`IsOldActionChain`), with numbers uniform in the
torus and the level:

* the form `Γ = C^* Δ^{(j)} C` of the step is coercive and positive definite
  (`thm:unit-lattice`(i));
* the average of the step is real and invertible, and the factor `z^{(j)}` of the central bonds is
  bounded (`prop:unit-linearising`(iv), `lem:jacobian-factor`(ii), (iv));
* the reference field `V^{(j)} = M^j(U)` of the step is a setting of the coordinates
  (`prop:unit-linearising`(iv)), so that the Jacobian ratio of the fluctuation is bounded
  (`lem:jacobian-factor`).

## Main definitions

* `CoreLean.WilsonLoop.torusAverageMinimiser`: the minimal configuration `U_p(M^p U)` of the
  averages of a field `U` of the torus.
* `CoreLean.WilsonLoop.torusRegularLevel`: the configurations `U` of the torus with
  `U_p(M^p U) = U` which lie in `𝔘(α)` of the torus sequence of the order `p`.

## Main statements

* `CoreLean.WilsonLoop.posDef_of_mul_sum_norm_sq_le`: a quadratic form on the functions `T → F`
  bounded below by `γ Σ_b ‖x(b)‖²`, `γ > 0`, is positive definite.
* `CoreLean.WilsonLoop.exists_mul_sum_norm_sq_le_torusGaussForm`,
  `CoreLean.WilsonLoop.exists_posDef_torusGaussForm`: `Γ` is coercive and positive definite at the
  regular configurations of a level.
* `CoreLean.WilsonLoop.exists_isRealUnitAverage_and_centralFactor_le`: the average of the step is
  real and invertible and `z^{(j)} ≤ (L^{3d} e^{d/3})^{#𝖼}` there.
* `CoreLean.WilsonLoop.exists_isCoordinateSetting_torusReference`: the reference field of the step
  is a setting of the coordinates there.
* `CoreLean.WilsonLoop.regularFields_torus_succ_subset`,
  `CoreLean.WilsonLoop.mem_regularFields_torus_of_mem_orbit` (`lem:restriction`): a regular field
  of the order `p + 1`, and its transforms by `𝒢_𝐁` of the order `p`, are regular for the order
  `p` with the constant `α/L²`; `CoreLean.WilsonLoop.regularFields_torus_subset_of_le`: it is
  regular for every lower order with the constant `α`.

## Implementation notes

* **The pairs of the configurations.** `torusRegularLevel` is the set of the critical configurations
  of `𝔘(α)`, whose pairs `(U, J(U))` lie in `𝔘^c_j` by `lem:critical-membership`
  (`Core/ChainRegularPairs.lean`, on the tori of the chain); cf. `pairSpace`. That lemma takes the
  representative `A' = 0`: the condition (ii) of `def:pair-space` is empty, (iii) is the bound of
  the plaquettes of (i) and that of the current, and (iv) holds since a critical configuration is
  its own derived configuration. It assumes the gauges of (i) on the boxes of the covering space
  (`HasGaugeOn`), which the regular fields have by `prop:landau-variants`; they are not part of the
  definition, the properties of this file not reading them, and the configurations are not given as
  elements of `pairSpace`, whose cube system and numbers the torus sequences do not carry.
* **The numbers.**  `γ₀` and `M_c` of the coercivity depend on `L` and `G` only, the other numbers
  on `L`, `G` and `r`; none depends on the torus or the level.  The block size enters through
  `M α ≤ a₉` only, so that a regular constant `α` can be chosen for every setting of the regime.
* **No upper bound of `Γ` is needed**: the induction bounds `𝐏 - ⟨A, Γ A⟩/2`, the term
  `⟨A, Γ A⟩/2` of the remainder cancelling against the density of the Gaussian measure
  (`gaussianNormalisation_mul_torusMovedIntegral_le`).  The bound of the kernels of `Γ`
  (`DomainSeq.exists_blockKernel_decay_stepData_of_mem_regularFields`) asks for a block size
  `M ≥ M_c(r)` depending on the radius `r`, which the regime does not control.

## References

* Core `def:pair-space`, `lem:critical-membership`, `def:regular-fields`, `thm:unit-lattice`(i),
  (ii), `prop:unit-linearising`(iv), `lem:jacobian-factor`(ii), (iv), `thm:small-field-step`(iii),
  `lem:restriction`.
-/

@[expose] public section

open Filter MeasureTheory Finset
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup Scales

/-! ### Quadratic forms on the fluctuation fields -/

section Forms

variable {T : Type*} [Fintype T] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **A quadratic form bounded below by `γ Σ_b ‖x(b)‖²`, `γ > 0`, is positive definite.** -/
theorem posDef_of_mul_sum_norm_sq_le {Q : QuadraticForm ℝ (T → F)} {γ : ℝ} (hγ : 0 < γ)
    (h : ∀ x, γ * ∑ b, ‖x b‖ ^ 2 ≤ Q x) : Q.PosDef := fun x hx ↦ by
  have hpos := mul_pos hγ (fluctPairing_self_pos hx)
  rw [fluctPairing_self_eq_sum_norm_sq] at hpos
  exact hpos.trans_le (h x)

end Forms

/-! ### The regular configurations of a level -/

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

/-- **The minimal configuration of the averages** `U_p(M^p U)` of a gauge field `U` of the torus
(Core `def:minimal`): the minimal configuration of the torus sequence of the order `p`
(`torusBackground`) for the data `M^p U` (`fieldAverage`). -/
abbrev torusAverageMinimiser (p : ℕ) (hp : p ≤ S.k) (U : GField G S.size) : GField G S.size :=
  torusBackground hr hG S e he R a₀v a₁v p hp (fieldAverage S hr p hp U)

/-- **The regular configurations of the level `p` of a torus** (Core, `def:pair-space` at a
critical configuration, `lem:critical-membership`, `def:regular-fields`): the gauge fields `U` of
the torus which are the minimal configurations of their averages, `U_p(M^p U) = U`, and which lie
in the set `𝔘(α)` of the torus sequence of the order `p`: `|U(∂p') - 1| ≤ α (a₀/a_p)²` for the
plaquettes `p'` and `‖J(U)(b)‖ ≤ α a_p⁻³` for the bonds `b` of the torus.

These are the critical configurations of `𝔘(α)`, whose pairs `(U, J(U))` lie in
`𝔘^c_p(𝕋; α₀, α₁)` for `α` small against `α₀` and every `α₁ > 0`, by `lem:critical-membership` with
the representative `A' = 0`; cf. `pairSpace`.  On the tori of the chain this is
`ZeroCouplingSetting.eventually_currentPair_mem_pairSpace_of_mem_chainRegularLevel`.  The gauges of
`def:pair-space`(i) on the boxes of the covering space, which that lemma assumes, are given at the
regular fields by `prop:landau-variants`, at the cost of a constant factor between `α` and `α₀`;
they are not part of this definition. -/
def torusRegularLevel (α : ℝ) (p : ℕ) (hp : p ≤ S.k) : Set (GField G S.size) :=
  {U | torusAverageMinimiser hr hG S e he R a₀v a₁v p hp U = U ∧
    SupportField.restrict univ U ∈ regularFields (DomainSeq.torus S e he R p hp) univ hG α}

variable {hr hG S e he R a₀v a₁v}

omit [NeZero N] [NeZero R] in
theorem mem_torusRegularLevel {α : ℝ} {p : ℕ} {hp : p ≤ S.k} {U : GField G S.size} :
    U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α p hp ↔
      torusAverageMinimiser hr hG S e he R a₀v a₁v p hp U = U ∧
        SupportField.restrict univ U ∈ regularFields (DomainSeq.torus S e he R p hp) univ hG α :=
  Iff.rfl

omit [NeZero N] [NeZero R] in
/-- The regular configurations increase with the constant. -/
@[gcongr]
theorem torusRegularLevel_mono {α α' : ℝ} (h : α ≤ α') {p : ℕ} (hp : p ≤ S.k) :
    torusRegularLevel hr hG S e he R a₀v a₁v α p hp ⊆
      torusRegularLevel hr hG S e he R a₀v a₁v α' p hp :=
  fun _ hU ↦ ⟨hU.1, regularFields_mono h hU.2⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- The data of the form of the step on the torus are those of the step of the torus sequence of
the order `n + 1`, at the pair `(U, J(U))`. -/
theorem torusUnitData_eq_stepData {n : ℕ} (hn : n + 1 ≤ S.k) (U : Config N S.size) :
    torusUnitData hG S e he R r n hn U =
      (DomainSeq.torus S e he R (n + 1) hn).stepData r n hn U
        (current (S.spacing 0 : ℂ) hG U) :=
  rfl

/-- **At a regular configuration of the level `n + 1`, `Γ` is the form of the unit lattice of the
step at the configuration itself**: the background `U_{n+1}(M^{n+1} U)` is `U`. -/
theorem torusGaussForm_fieldAverage {α : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k} {U : GField G S.size}
    (hU : U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn) :
    torusGaussForm hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U) =
      unitRealForm hG (torusUnitData hG S e he R r n hn U.toConfig)
        (torusStepSets S e he R n hn).starBonds := by
  rw [torusGaussForm, ← torusAverageMinimiser, hU.1]

/-! ### The restriction to the coarser level -/

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **A regular field of the torus sequence of the order `p + 1` is regular for the order `p`, with
the constant `α/L²`** (Core, `lem:restriction`, the bounds of the plaquettes and of the current,
read on the torus sequences): its plaquettes are at most `α (a₀/a_{p+1})² = L⁻² α (a₀/a_p)²` and
its current at most `α a_{p+1}⁻³ = L⁻³ α a_p⁻³`, while the conditions of the order `p` are read
at the scales `j ≤ p`, where `a_j ≤ a_p`.  This is the margin of the critical configurations in
which the moves of the fluctuations take place (the remark after `lem:critical-membership`). -/
theorem regularFields_torus_succ_subset {p : ℕ} (hp : p + 1 ≤ S.k) {W : Finset (Site S.size)}
    {α : ℝ} (hα : 0 ≤ α) :
    regularFields (DomainSeq.torus S e he R (p + 1) hp) W hG α ⊆
      regularFields (DomainSeq.torus S e he R p (Nat.le_of_succ_le hp)) W hG (α / S.L ^ 2) := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  have hap := S.spacing_pos p
  have hsp := S.spacing_succ p
  rintro U ⟨h1, h2⟩
  refine ⟨fun j hj q hq ↦ ?_, fun j hj b hb hbj ↦ ?_⟩
  · rcases le_or_gt j p with hjp | hjp
    · rw [DomainSeq.torus_Ω_of_le hjp] at hq
      have h := h1 (p + 1) hp q (by rwa [DomainSeq.torus_Ω_of_le le_rfl])
      have haj := S.spacing_pos j
      have hmono : (S.spacing 0 / S.spacing p) ^ 2 ≤ (S.spacing 0 / S.spacing j) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le hap.le)
          (div_le_div_of_nonneg_left (S.spacing_pos 0).le haj (S.spacing_monotone hjp)) 2
      calc (plaqDev (U.extend 1) q : ℝ) ≤ α * (S.spacing 0 / S.spacing (p + 1)) ^ 2 := h
        _ = α / S.L ^ 2 * (S.spacing 0 / S.spacing p) ^ 2 := by
          rw [← S.spacing_zero_div_succ_sq_mul p]
          field_simp
        _ ≤ α / S.L ^ 2 * (S.spacing 0 / S.spacing j) ^ 2 := by gcongr
    · rw [DomainSeq.torus_Ω_of_lt hjp, inter_empty, plaquettesIn_empty] at hq
      exact absurd hq (notMem_empty _)
  · rcases le_or_gt j p with hjp | hjp
    · rw [DomainSeq.torus_Ω_of_le hjp] at hbj
      have h := h2 (p + 1) hp b hb (by rwa [DomainSeq.torus_Ω_of_le le_rfl])
      have haj := S.spacing_pos j
      have h3 : S.spacing j ^ 3 ≤ S.L * S.spacing p ^ 3 :=
        (pow_le_pow_left₀ haj.le (S.spacing_monotone hjp) 3).trans (le_mul_of_one_le_left
          (by positivity) hL1)
      calc ‖current (S.spacing 0 : ℂ) hG (U.extend 1).toConfig b.1 b.2‖
          ≤ α / S.spacing (p + 1) ^ 3 := h
        _ = α / S.L ^ 2 / (S.L * S.spacing p ^ 3) := by
          rw [hsp, div_div]
          ring
        _ ≤ α / S.L ^ 2 / S.spacing j ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    · rw [DomainSeq.torus_Ω_of_lt hjp, bondsIn_empty] at hbj
      exact absurd hbj (notMem_empty _)

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **A regular field of the torus sequence of the order `p` is regular for every order `q ≤ p`,
with the same constant** (Core, `lem:restriction`; `regularFields_torus_succ_subset`, with
`α/L² ≤ α`). -/
theorem regularFields_torus_subset_of_le {q p : ℕ} (hqp : q ≤ p) (hp : p ≤ S.k)
    {W : Finset (Site S.size)} {α : ℝ} (hα : 0 ≤ α) :
    regularFields (DomainSeq.torus S e he R p hp) W hG α ⊆
      regularFields (DomainSeq.torus S e he R q (hqp.trans hp)) W hG α := by
  have hL : (1 : ℝ) ≤ (S.L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast S.L_pos)
  induction p, hqp using Nat.le_induction with
  | base => exact subset_rfl
  | succ p hqp ih =>
    exact ((regularFields_torus_succ_subset hp hα).trans
      (regularFields_mono (div_le_self hα hL))).trans (ih (Nat.le_of_succ_le hp))

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **The transforms by `𝒢_𝐁` of a regular field are regular, with the same constant**
(`gauge_mem_regularFields`, `DomainSeq.mem_orbit_detGauges_iff`). -/
theorem mem_regularFields_of_mem_orbit_detGauges {D : DomainSeq S e he R}
    {W : Finset (Site S.size)} {α : ℝ} {U U' : SupportField G W}
    (hU : U ∈ regularFields D W hG α) (h : U' ∈ MulAction.orbit (D.detGauges G) U) :
    U' ∈ regularFields D W hG α := by
  obtain ⟨u, -, rfl⟩ := DomainSeq.mem_orbit_detGauges_iff.1 h
  exact gauge_mem_regularFields hU u

omit [NeZero N] [CompactSpace G.carrier] [NeZero R] in
/-- **The transforms by `𝒢_𝐁` of the order `p` of a regular field of the order `p + 1` are regular
for the order `p`, with the constant `α/L²`** (`regularFields_torus_succ_subset`,
`mem_regularFields_of_mem_orbit_detGauges`).  With the nesting of the minimal configurations
(`restrict_torusBackground_fieldAverage_mem_orbit`), it places the minimal configuration
`U_p(M^p U)` of the averages of a regular configuration `U` of the level `p + 1` in `𝔘(α/L²)` of
the level `p`. -/
theorem mem_regularFields_torus_of_mem_orbit {p : ℕ} (hp : p + 1 ≤ S.k) {α : ℝ} (hα : 0 ≤ α)
    {U U' : SupportField G (univ : Finset (Site S.size))}
    (hU : U ∈ regularFields (DomainSeq.torus S e he R (p + 1) hp) univ hG α)
    (h : U' ∈ MulAction.orbit
      ((DomainSeq.torus S e he R p (Nat.le_of_succ_le hp)).detGauges G) U) :
    U' ∈ regularFields (DomainSeq.torus S e he R p (Nat.le_of_succ_le hp)) univ hG
      (α / S.L ^ 2) :=
  mem_regularFields_of_mem_orbit_detGauges (regularFields_torus_succ_subset hp hα hU) h

omit [NeZero N] [NeZero R] in
/-- At the level `0`, the minimal configuration `U_0(M^0 U)` of the averages of `U` is `U`. -/
@[simp]
theorem torusBackground_zero_fieldAverage (h : 0 ≤ S.k) (U : GField G S.size) :
    torusBackground hr hG S e he R a₀v a₁v 0 h (fieldAverage S hr 0 h U) = U := by
  rw [torusBackground_zero, fieldAverage, averagePow_zero, id]
  exact (GField.cast_cast (n' := S.cellNum 0) _ _ U).trans rfl

/-! ### The form `Γ` -/

variable (hG) in
/-- **`Γ` is coercive at the regular configurations of a level, with numbers uniform in the torus
and the level** (Core, `thm:unit-lattice`(i)): for a connected `G` there are numbers `γ₀ > 0` and
`M_c ≥ L`, depending on `L` and `G` only, and for every logarithm radius `r` a number `a₉ > 0`,
depending on `L`, `G` and `r` only, such that for every torus with the scale factor `L`, `R ≥ 27`
and the block size `M = L^e ≥ M_c`, and every regular configuration `U` of the level `n + 1` with
a constant `0 ≤ α`, `M α ≤ a₉`, `γ₀ Σ_b ‖A(b)‖² ≤ ⟨A, Γ A⟩` for the fluctuations of the step
`n → n + 1` at `M^{n+1} U` (`exists_unitLattice_positivity_of_mem_regularFields`). -/
theorem exists_mul_sum_norm_sq_le_torusGaussForm [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 27 ≤ R →
      Mc ≤ S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      ∀ A, γ₀ * ∑ b, ‖A b‖ ^ 2 ≤
        torusGaussForm hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U) A := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := DomainSeq.exists_unitLattice_positivity_of_mem_regularFields hG L
  refine ⟨γ₀, hγ₀, Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  refine ⟨a₉, ha₉, fun {S} hS e he R _ hR hMc a₀v a₁v α hα hMα n hn U hU A ↦ ?_⟩
  have hT := ((DomainSeq.torus S e he R (n + 1) hn).starBonds_stepCoordinateSets n hn).subset
  have hK := mul_sum_norm_sq_le_unitRealForm_of_le (h hS _ hn hR hMc
    (DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)) hα hMα U hU.2 _ hT) A
  rw [torusGaussForm_fieldAverage hU, torusUnitData_eq_stepData]
  exact hK

variable (hG) in
/-- **`Γ` is positive definite at the regular configurations of a level** (Core,
`thm:unit-lattice`(i), `def:unit-form`(iii)), with the numbers of
`exists_mul_sum_norm_sq_le_torusGaussForm`. -/
theorem exists_posDef_torusGaussForm [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 27 ≤ R →
      Mc ≤ S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      (torusGaussForm hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U)).PosDef := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := exists_mul_sum_norm_sq_le_torusGaussForm hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact ⟨a₉, ha₉, fun hS _ _ _ _ hR hMc _ _ _ hα hMα _ hn U hU ↦
    posDef_of_mul_sum_norm_sq_le hγ₀ (h hS hR hMc hα hMα hn U hU)⟩

/-! ### The reference field of the step -/

omit [NeZero N] [NeZero R] in
/-- **At a minimal configuration of its averages, the reference field of the step is `M^n U`**
(Core, `def:step-setting`(iii), `eq:evaluation-field`): if `U_{n+1}(M^{n+1} U) = U`, the field
`V^{(n)} = M^n U_{n+1}(M^{n+1} U)` (`torusReference`) is `M^n U`, read on the unit lattice of
`T^{(n+1)}`. -/
theorem torusReference_fieldAverage {n : ℕ} (hn : n + 1 ≤ S.k) {U : GField G S.size}
    (hU : torusAverageMinimiser hr hG S e he R a₀v a₁v (n + 1) hn U = U) :
    torusReference hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U) =
      (fieldAverage S hr n (by omega) U).cast (S.L_mul_cellNum_succ (by omega)).symm := by
  rw [torusReference, evaluationField, ← torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn
    n.succ_ne_zero, ← torusAverageMinimiser, hU]

variable (hG) in
/-- **At the regular configurations of a level, the reference field of the step is a setting of the
coordinates** (Core, `prop:unit-linearising`(iv), the case of a step): there is a number `β > 0`,
depending on `L`, `G` and `r` only, such that for every torus with the scale factor `L` and
`2L ≤ RM`, and every regular configuration `U` of the level `n + 1` with a constant `0 ≤ α ≤ β`, the
reference field `V^{(n)} = M^n(U)` of the step at `M^{n+1} U` is a setting of the coordinates
(`DomainSeq.exists_isCoordinateSetting_fieldAverage`: the configuration has the data
`M^{n+1} U`, `torus_mem_fieldsWithData_univ_iff`). -/
theorem exists_isCoordinateSetting_torusReference (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R],
      2 * S.L ≤ R * S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      IsCoordinateSetting G r (torusStepSets S e he R n hn)
        (torusReference hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U)).toConfig
        (torusReference hr hG S e he R a₀v a₁v n hn (fieldAverage S hr (n + 1) hn U)).toConfig := by
  obtain ⟨β, hβ, h⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage (G := G) r L
  refine ⟨β, hβ, fun {S} hS e he R _ hRM a₀v a₁v α hα hαβ n hn U hU ↦ ?_⟩
  set D := DomainSeq.torus S e he R (n + 1) hn
  set V := Data.ofLayer (n + 1) (fieldAverage S hr (n + 1) hn U)
  have hUV : SupportField.restrict univ U ∈ fieldsWithData hr D univ V := by
    rw [DomainSeq.torus_mem_fieldsWithData_univ_iff, SupportField.extend_restrict_univ]
    exact (Data.ofLayer_same _ _).symm
  have hset := h hr hS D hRM hn (fun _ _ ↦ subset_univ _) hG hα hαβ hU.2 hUV
  rw [SupportField.extend_restrict_univ] at hset
  rw [torusReference_fieldAverage hn hU.1]
  exact isCoordinateSetting_self_iff.2 hset.near

/-! ### The average of the step and the factor of the central bonds -/

variable (hG) in
/-- **At the regular configurations of a level, the average of the step is real and invertible and
the factor of the central bonds is bounded** (Core, `prop:unit-linearising`(iv), the case of a step,
`lem:unit-average-bond`(i), (iv), `lem:jacobian-factor`(ii), (iv)): there is a number `β > 0`,
depending on `L`, `G` and `r` only, such that for every torus with the scale factor `L` and
`2L ≤ RM`, and every regular configuration `U` of the level `n + 1` with a constant `0 ≤ α ≤ β`, the
average `M^n(U)` of the data of the step at `U` is a real invertible average at the bonds of `𝖼(𝕋)`
(`DomainSeq.exists_isRealUnitAverage_stepData`), and the factor `z^{(n)}(U) = ∏_c |det(L q_c)|⁻¹`
of the central bonds is at most `(L^{3d} e^{d/3})^{#𝖼(𝕋)}`, `d = dim 𝔤`
(`DomainSeq.exists_isNearTrivialWith_stepData`, `centralFactor_le_of_isRealNearTrivial`). -/
theorem exists_isRealUnitAverage_and_centralFactor_le (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R],
      2 * S.L ≤ R * S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → α ≤ β →
      ∀ {n : ℕ} (hn : n + 1 ≤ S.k), ∀ U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (n + 1) hn,
      IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn U.toConfig).config
          (torusStepSets S e he R n hn).coarse ∧
        centralFactor hG r S.L (torusUnitData hG S e he R r n hn U.toConfig).config
            (torusStepSets S e he R n hn).coarse ≤
          ((L : ℝ) ^ (3 * Module.finrank ℝ (LieSpace hG)) *
            Real.exp (Module.finrank ℝ (LieSpace hG) / 3)) ^
              (torusStepSets S e he R n hn).coarse.card := by
  obtain ⟨β, hβ, hreal⟩ := DomainSeq.exists_isRealUnitAverage_stepData (N := N) hr hG L
  obtain ⟨β', hβ', hnear⟩ := DomainSeq.exists_isNearTrivialWith_stepData (G := G) (N := N) hr L
  refine ⟨min β β', lt_min hβ hβ', fun {S} hS e he R _ hRM a₀v a₁v α hα hαβ n hn U hU ↦ ?_⟩
  have hplaq := DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα hU.2
    (show n ≤ S.k by omega)
  refine ⟨hreal hS _ hRM hn U hα (hαβ.trans (min_le_left _ _)) hplaq _, ?_⟩
  rw [← hS]
  refine centralFactor_le_of_isRealNearTrivial hG hr S.odd_L
    ((by norm_num : 2 ≤ 3).trans (S.three_le_cellNum_succ hn)) unitNearRadius_le_two_mul
    fun c hc ↦ ?_
  obtain ⟨u, A, hA, hAg, -⟩ := hnear hS _ hRM hn U hα (hαβ.trans (min_le_right _ _)) hplaq
    (current (S.spacing 0 : ℂ) hG U.toConfig) c hc
  exact ⟨u, A, hA, hAg⟩

end Torus

end CoreLean.WilsonLoop
