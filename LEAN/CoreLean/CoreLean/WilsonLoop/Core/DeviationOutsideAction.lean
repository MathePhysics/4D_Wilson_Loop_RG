module

public import CoreLean.WilsonLoop.Core.BlockWeightedAction
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.DeviationLower
public import CoreLean.WilsonLoop.Core.FinerGeometry
public import CoreLean.WilsonLoop.Core.DeviationMove

/-!
# The plaquettes outside the neighbourhood of a failed deviation test

The last step of the proof of Core `lem:deviation-test-action`
(`Continuum Limit Drafts/BALABAN_CORE.tex`, "The plaquettes outside `N`") compares the actions of
the configuration `U` of the lemma and of the minimal configuration `Ũ` of the sequence `𝒮` of the
cube on the plaquettes based outside the neighbourhood `N` of the bonds `𝖻(𝒪)`:
`|A(1 - χ_N, U) - A(1 - χ_N, Ũ)| ≤ C₄ N_𝒪 e^{-½δ₂ r_𝖰} b_⋆²`.  By `prop:action-fluctuation`,
`U` is a gauge transform of `e^{ia₀𝓗}Ũ`; by `thm:background-field`(iv), integrated along the
segment from `0` to the coordinates `B'` one bond of `𝖻(𝒪)` at a time,
`a_j ‖𝓗‖ + a_j² ‖∇_Ũ 𝓗‖ ≤ h(y) = B₆ b_⋆ ∑_{c' ∈ 𝖻(𝒪)} e^{-δ₂ d(y, c'_-)}` on the cell `Δ(y)`;
`lem:weighted-action` on each cell outside `N` and `eq:summation` give the bound.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.mem_deviationNbhd_iff`: a site lies in `N` if and only if its
  block centre for `Σ_1 ⊃ ⋯ ⊃ Σ_n` is within the weighted distance `ρ` of the first end of a bond
  of `B`; `N` is a union of blocks.
* `CoreLean.WilsonLoop.HistoryTests.exists_deviationBackground_move`: `prop:action-fluctuation`
  and `thm:background-field`(iv) in the setting of the lemma.
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.hs_plaq_deviationBackground_le`: the
  plaquettes of `Ũ` based in a cell of the layer `j`, `thm:minimiser`(i).
* `CoreLean.WilsonLoop.HistoryTests.exists_abs_regionAction_compl_sub_le`: the bound of the
  plaquettes outside `N`, for numbers `Kd` of `thm:background-field` and the rates `δ₂` of
  `lem:localised-background` at most the rate `Kd.δ₂`.

## Implementation notes

* **The rate.**  The Core has one rate `δ₂`, that of `thm:background-field`, which
  `lem:localised-background` uses too.  The statements take numbers `Kd` for which
  `thm:background-field` holds (`BackgroundFieldNumbers.IsTorusBackgroundField`); their field
  `Kd.δ₂` is the rate.  The numbers `Q` of `lem:localised-background`
  (`LocalisedBackgroundConstants`) carry a rate `Q.δ₂` of their own, which may be lowered
  (`IsLocalisedBackgroundConstants.withδ₂`); the bound holds for `Q.δ₂ ≤ Kd.δ₂`, and for a larger
  `Q.δ₂` it does not follow, since the action outside `N` decays only like the derivative of the
  background field.  At `Q.δ₂ = Kd.δ₂` it is the Core's statement.
* **The distance.**  By `prop:action-fluctuation` the field `𝓗` is that of `thm:background-field`
  at the base `Ũ` for the old sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n`, so `h(y)` is read with the weighted
  distance and the cells of `Σ_1 ⊃ ⋯ ⊃ Σ_n` (`D.truncate n`), with which `N` is defined
  (`DomainSeq.deviationNbhd`).  The Core's proof calls `𝓗` "the field of `thm:background-field`
  at the base `Ũ`" without naming the sequence.  The distance of the sequence `𝒮` of the cube would
  not do: crossing `𝒪`, a domain of the order `n + 1` of `𝒮`, costs about `3 M R_{n+1}` in the
  units of `Σ_1 ⊃ ⋯ ⊃ Σ_n`, not a constant.
* **The block size.**  `thm:background-field` holds for a connected group and a block size
  `M ≥ M_c` (`exists_isBackgroundFieldOn`), the Core's standing assumptions (`sec:small-field`,
  `def:block-size`); the statements here take both, `M_c` that of the numbers `Kd`.
* **The plaquettes.**  A plaquette based in a cell of the layer `j` has its corners in `Σ_{j-1}`,
  not always in `Σ_j`, so that `thm:minimiser`(i) bounds it by `L² B₃ ε'' (a₀/a_j)²`; the constant
  `C₄` carries the factor `L²` in its first term.

## References

* Core, the proof of `lem:deviation-test-action` ("The plaquettes outside `N`"),
  `prop:action-fluctuation`, `thm:background-field`(iv), `lem:weighted-action`, `eq:summation`,
  `thm:minimiser`(i).
-/

@[expose] public section

open Finset CoreLean.SmallFieldBlocks
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

/-- **The neighbourhood `N` is a union of blocks** (Core, `lem:deviation-test-action`): a site lies
in `N` if and only if the centre of its block for `Σ_1 ⊃ ⋯ ⊃ Σ_n` (`D.truncate n`) is within the
weighted distance `ρ` of the first end of a bond of `B`.  The cell `Δ(y)` of a point `y` of the
layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n` is its block, and `y` its block centre. -/
theorem mem_deviationNbhd_iff {n : ℕ} (hn : n ≤ S.k) {B : Finset (Fin 4 × Site (S.cellNum n))}
    {ρ : ℝ} {x : Site S.size} :
    x ∈ D.deviationNbhd n hn B ρ ↔ ∃ b ∈ B, (D.truncate n).siteDist
      (bc (D.truncate n).toDomSeq x) ((S.cells n hn).centre b.2) < ρ := by
  set D' := D.truncate n
  have hsc : D'.toDomSeq.sc x ≤ n := by
    by_contra h
    have := (mem_sdiff.1 (D'.mem_sdiff_sc x)).1
    rw [D.truncate_Ω_of_lt (not_le.1 h)] at this
    exact absurd this (notMem_empty _)
  -- the layer of `x` is its scale, and the centre of its cell there its block centre
  have hlayer : ∀ j (hj : j ≤ n),
      ((S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∈ D.Ω j ∧
        (j < n → (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∉
          D.Ω (j + 1))) ↔ j = D'.toDomSeq.sc x := fun j hj ↦ by
    rw [← (D.isUnion_cells (hj.trans hn)).mem_iff_centre x,
      ← (D.isUnion_cells_succ (hj.trans hn)).mem_iff_centre x, ← D'.mem_sdiff_iff_eq_sc,
      mem_sdiff, D.truncate_Ω_of_le hj]
    rcases hj.lt_or_eq with hj' | rfl
    · rw [D.truncate_Ω_of_le hj']
      exact and_congr_right fun _ ↦ ⟨fun h ↦ h hj', fun h _ ↦ h⟩
    · rw [D.truncate_Ω_of_lt (Nat.lt_succ_self _)]
      simp
  have hbc : bc D'.toDomSeq x = (S.cells _ (hsc.trans hn)).centre
      ((S.cells _ (hsc.trans hn)).cubeOf x) := D'.bc_toDomSeq_eq_centre_cubeOf x
  constructor
  · rintro hx
    obtain ⟨j, hj, h₁, h₂, b, hb, hd⟩ := (mem_filter.1 hx).2
    obtain rfl := (hlayer j hj).1 ⟨h₁, h₂⟩
    exact ⟨b, hb, hbc ▸ hd⟩
  · rintro ⟨b, hb, hd⟩
    obtain ⟨h₁, h₂⟩ := (hlayer _ hsc).2 rfl
    exact mem_filter.2 ⟨mem_univ _, _, hsc, h₁, h₂, b, hb, hbc ▸ hd⟩

omit [NeZero R] in
/-- **A centre of a cell of `T^{(n)}` in `Σ_n` is a point of `𝐁` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`**: its block
is its cell. -/
theorem centre_mem_detB_truncate {n : ℕ} (hn : n ≤ S.k) {y : Site (S.cellNum n)}
    (hy : (S.cells n hn).centre y ∈ D.Ω n) :
    (S.cells n hn).centre y ∈ detB (D.truncate n).toDomSeq := by
  set D' := D.truncate n
  have hsc : n = D'.toDomSeq.sc ((S.cells n hn).centre y) := by
    rw [← D'.mem_sdiff_iff_eq_sc, D.truncate_Ω_of_le le_rfl,
      D.truncate_Ω_of_lt (Nat.lt_succ_self _), sdiff_empty]
    exact hy
  rw [mem_detB_iff_bc_eq, D'.bc_toDomSeq_eq_centre_cubeOf]
  have : ∀ (j : ℕ) (hj : j ≤ S.k), j = n →
      (S.cells j hj).centre ((S.cells j hj).cubeOf ((S.cells n hn).centre y)) =
        (S.cells n hn).centre y := by
    rintro j hj rfl
    exact congrArg (S.cells j hn).centre (CubeGrid.cubeOf_centre (g := S.cells j hn) y)
  exact this _ _ hsc.symm

end DomainSeq

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}
  {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- **The first ends of the bonds of `𝖻(𝒪)` are points of `𝐁` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`**: they lie in
`H ⊆ Σ_n` (`bondsMeeting_deviationDomain_subset_bondsWithin`). -/
theorem centre_mem_detB_truncate {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsMeeting n hk.le (deviationDomain hk c)) :
    (C.cells n hk.le).centre b.2 ∈ detB (D.truncate n).toDomSeq :=
  D.centre_mem_detB_truncate hk.le (hS.hull_subset n le_rfl
    (Scales.mem_bondsWithin.1 (bondsMeeting_deviationDomain_subset_bondsWithin hS.eight_le_R hb)).1)

/-- **The bonds of `𝖻(𝒪)`** (Core, the proof of `lem:deviation-test-action`, "The place of
`𝒪`"): `𝒪` lies in a cube of the side `3 M R_{n+1} a_{n+1}`, which contains at most
`2 (3 L M R_{n+1})⁴` points of `T^{(n)}`, each the end of at most eight positive bonds, so that
`𝖻(𝒪)` has at most `N_𝒪 = 16 (3 L M R_{n+1})⁴` bonds. -/
theorem card_bondsMeeting_deviationDomain_le :
    #(C.bondsMeeting n hk.le (deviationDomain hk c)) ≤ deviationBondCount L C.M (C.R (n + 1)) := by
  set P := CubeGrid.parent (C.s (n + 1) hk) (C.r (n + 1) hk) c
  have hE : #(Cubes.enlarge {P}) ≤ 81 := by
    simpa using Cubes.card_enlargeIter_le_two_mul_add_one 1 ({P} : Finset _)
  have hdvd : (C.cells n hk.le).side ∣ (C.r (n + 1) hk).side :=
    (C.cells_side_dvd_pi_succ hk).trans (C.pi_side_dvd_r hk)
  have hside : (C.r (n + 1) hk).side / (C.cells n hk.le).side = C.L * C.M * C.R (n + 1) := by
    rw [C.r_side, Scales.cells_side, pow_succ]
    exact Nat.div_eq_of_eq_mul_left (pow_pos C.L_pos n) (by ring)
  have hpts : #((C.cells n hk.le).pointsIn (deviationDomain hk c)) ≤
      81 * (C.L * C.M * C.R (n + 1)) ^ 4 := by
    refine (card_le_card <| CubeGrid.pointsIn_mono <|
      deviationDomain_subset_unionSites_enlarge hk c).trans ?_
    rw [CubeGrid.card_pointsIn_unionSites hdvd, hside]
    exact Nat.mul_le_mul_right _ hE
  refine (Scales.card_bondsMeeting_le hk.le _).trans ?_
  rw [deviationBondCount, ← hS.fits.L_eq]
  calc 8 * #((C.cells n hk.le).pointsIn (deviationDomain hk c))
      ≤ 8 * (81 * (C.L * C.M * C.R (n + 1)) ^ 4) := Nat.mul_le_mul_left _ hpts
    _ ≤ 16 * (3 * C.L * C.M * C.R (n + 1)) ^ 4 := by ring_nf; omega

/-- **The plaquettes of `Ũ` in the cells of the layers** (Core, the proof of
`lem:deviation-test-action`, "The sequence of the cube": "by `thm:minimiser`(i) the plaquettes of
`Ũ` are at most `B₃ ε'' (a₀/a_j)²` in the layer `j` of `𝒮`"): a plaquette based at a site `x` of
the layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n` has its corners in `Σ_{j-1}` (the separation of the domains),
a domain of `𝒮`, so that it is at most `L² B₃ ε'' (a₀/a_j)²`. -/
theorem hs_plaq_deviationBackground_le (ha : DeviationExplicitConstants K Q a)
    (h𝒮 : IsDeviationSeq K D 𝒮 c) (x : Site C.size) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    hs (((plaq (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig μ ν x :
        GLN) : Mat) - 1) ≤
      (L : ℝ) ^ 2 * (K.B₃ * deviationEps L K.B₃ a) *
        (C.spacing 0 / C.spacing ((D.truncate n).toDomSeq.sc x)) ^ 2 := by
  set D' := D.truncate n
  set j := D'.toDomSeq.sc x
  have hα : 0 ≤ K.B₃ * deviationEps L K.B₃ a :=
    mul_nonneg K.B₃_pos.le (deviationEps_nonneg K.B₃_pos.le ha.pos.le)
  have hxj := (mem_sdiff.1 (D'.mem_sdiff_sc x)).1
  have hjn : j ≤ n := by
    by_contra h
    rw [D.truncate_Ω_of_lt (not_le.1 h)] at hxj
    exact absurd hxj (notMem_empty _)
  rw [D.truncate_Ω_of_le hjn] at hxj
  have hsp := (hS.isStepSetting ha h𝒮).hasSmallPlaquettes_stepBackgroundField hS.L_le_pow_eMc
    K.B₃_pos.le ha.deviationEps_le_a₁v H.𝔱 (i := j - 1) ((Nat.sub_le _ _).trans (hjn.trans hk.le))
  -- the corners of the plaquette lie in `Σ_{j-1}`, a domain of `𝒮`
  have hcorners : plaqCorners x μ ν ⊆ 𝒮.Ω (j - 1) := by
    rw [h𝒮.Ω_eq _ ((Nat.sub_le _ _).trans hjn)]
    rcases Nat.lt_or_ge j 2 with hj | hj
    · rw [show j - 1 = 0 by omega, D.Ω_zero]
      exact subset_univ _
    intro z hz
    by_contra hzΩ
    have hzx : Blocks.dinf z x ≤ 1 := Blocks.dinf_le_iff.2 <| Cubes.near_iff.1 <|
      touch_of_corners hμν (by simpa [plaqCorners] using hz)
        (by simp)
    have := D.sep (j - 1) (by omega) (by have := hk; omega) z (mem_compl.2 hzΩ) x
      (by rwa [show j - 1 + 1 = j by omega])
    omega
  have h₁ := hsp.plaqDev_le hcorners
  rw [coe_plaqDev] at h₁
  refine h₁.trans ?_
  have hL : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast K.L_pos)
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [hj, Nat.zero_sub]
    calc _ = 1 * (K.B₃ * deviationEps L K.B₃ a * (C.spacing 0 / C.spacing 0) ^ 2) := by ring
      _ ≤ (L : ℝ) ^ 2 * (K.B₃ * deviationEps L K.B₃ a * (C.spacing 0 / C.spacing 0) ^ 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      _ = _ := by ring
  · obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [hi, Nat.add_sub_cancel, ← C.spacing_zero_div_succ_sq_mul i, hS.fits.L_eq]
    exact le_of_eq (by ring)

end DeviationTestSetting

variable (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- **The configuration `U` is a gauge transform of a move of `Ũ`, with the bounds of
`thm:background-field`(iv)** (Core, the proof of `lem:deviation-test-action`, "The plaquettes
outside `N`"): for a connected group there are a factor `A ≥ 0` and a block size `M₀`, such that
for all numbers `Kd` of `thm:background-field` with the block size `M_c` (`IsTorusBackgroundField`)
and the numbers `K`, `Q` there is an upper bound `b₀ > 0` on `b_⋆` such that in the setting of the
lemma with a block size `M ≥ M₀, M_c`, if
`‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)` (`exists_bondsDeviation_le`), then
`U = (e^{ia₀𝓗}Ũ)^u` for a form `𝓗` and a gauge transformation `u`, and at a site `x` of the block
of the point `y` of the layer `j` of `Σ_1 ⊃ ⋯ ⊃ Σ_n`,
`a_j ‖𝓗(x)‖ + a_j² ‖(∇_Ũ 𝓗)(x)‖ ≤ h(y) = A B₆ b_⋆ ∑_{c' ∈ 𝖻(𝒪)} e^{-δ₂ d(y, c'_-)}`, with the
constant `B₆ = Kd.B₆` and the rate `δ₂ = Kd.δ₂`.

The Core: by `prop:action-fluctuation`, `U` and `e^{ia₀𝓗(𝔟)}Ũ` are minimal configurations of the
same data, `𝓗(𝔟)` the field of `thm:background-field` at the base `Ũ` with the constraint field
`𝔟 = a_n⁻¹ B'` on `𝖻(𝒪)`, `B'(b)` the logarithm of `V_n(b) V^{(n)}(b)⁻¹`, `‖B'‖_∞ ≤ b_⋆`; they lie
in one orbit of the gauge transformations (`thm:minimiser`(ii)).  The bound is
`thm:background-field`(iv) integrated along the segment from `0` to `B'`, one bond of `𝖻(𝒪)` at a
time.  The weighted distance is that of `Σ_1 ⊃ ⋯ ⊃ Σ_n`, not that of `𝒮` (see the module
docstring); it is upstream's distance of `eq:background-derivative` (`DomainSeq.siteDist`), so the
rate is that of `Kd`.  The factor `A` absorbs the conventions of the norms of the matrices and of
the derivative, which differ from upstream's (`RetainedBackgroundDerivativeBounds`) by factors
depending on `N` only; the Core has `A = 1`.  The statement lets `A` depend on `G`, `r` and `L`
too (it is chosen after them), which its uses allow.  The connectedness of the group and the block
size `M ≥ M_c` are the hypotheses of `thm:background-field`.  The statement also allows a block
size `M ≥ M₀`, `M₀` chosen with `A` before the numbers `Kd`, `K`, `Q` (the Core's standing block
size `M ≥ M_*`, `def:block-size`); the proof does not use it (`M₀ = 0`).

The proof here takes `A = 1` and `M₀ = 0`: `prop:action-fluctuation` at the numbers `Kd`
(`BackgroundFieldNumbers.IsTorusBackgroundField.exists_isStepMoveField`) at the step of `𝒮` with
the averages of `U` gives the moves `𝓗(𝔟)`; at the move `B'` (`GField.logMoveOn`) the configuration
`e^{ia₀𝓗(B')}Ũ` is minimal for the data `e^{iB'}V^{(n)}` of the old sequence, which are the
averages of `U` where the old sequence reads them
(`DeviationTestSetting.eqOnProblem_oldMovedData`), and `U` is minimal for them too
(`DeviationTestSetting.isMinimal_truncate_averages`); `thm:minimiser`(ii) puts the two in one
orbit. -/
theorem exists_deviationBackground_move [ConnectedSpace G.carrier] :
    ∃ A ≥ (0 : ℝ), ∃ M₀ : ℕ, ∀ (βb : ℝ) (Kd : BackgroundFieldNumbers) (Mc : ℕ),
      Kd.IsTorusBackgroundField hG L βb Mc → ∀ (K : MinimiserConstants G r L)
      (Q : LocalisedBackgroundConstants), ∃ b₀ > (0 : ℝ),
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, M₀ ≤ C.M → Mc ≤ C.M →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ b₀ →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∃ (𝓗 : Form1 N C.size) (u : Site C.size → GLN),
        (U'.extend V'.background).toConfig = (expMul (C.spacing 0 : ℂ) 𝓗
          (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig).gauge u ∧
        ∀ x μ ν, C.spacing ((D.truncate n).toDomSeq.sc x) * ‖𝓗 μ x‖ +
          C.spacing ((D.truncate n).toDomSeq.sc x) ^ 2 * ‖Dfw (C.spacing 0 : ℂ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig ν (𝓗 μ) x‖ ≤
          A * Kd.B₆ * deviationBStar N L K.B₃ a *
            ∑ b ∈ C.bondsMeeting n hk.le (deviationDomain hk c), Real.exp (-(Kd.δ₂ *
              (D.truncate n).siteDist (bc (D.truncate n).toDomSeq x)
                ((C.cells n hk.le).centre b.2))) := by
  refine ⟨1, zero_le_one, 0, fun βb Kd Mc hKd K Q ↦ ?_⟩
  by_cases hK : K.IsMinimalOrbit hr hG
  swap
  · exact ⟨1, one_pos, fun _ _ hS ↦ absurd hS.minimiserSetting.isMinimalOrbit hK⟩
  -- `prop:action-fluctuation` at the numbers `Kd`: the radius `a₈` and the bound `ε₀`
  obtain ⟨a₈, ha₈, ε₀, hε₀, hmove⟩ := hKd.exists_isStepMoveField hK
  refine ⟨min (min (a₈ / 2) ε₀) r, lt_min (lt_min (by positivity) hε₀) hr.pos,
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} _ hMc hS h𝒮 ha hb hcl ↦ ?_⟩
  have hb0 := ha.bStar_nonneg
  have hba₈ : deviationBStar N L K.B₃ a ≤ a₈ / 2 :=
    hb.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hbr : deviationBStar N L K.B₃ a / 2 ≤ r :=
    (half_le_self hb0).trans (hb.trans (min_le_right _ _))
  -- the field `𝓗` of the moves of the step of `𝒮` at its minimal configuration `Ũ`
  have hset := hS.isStepSetting ha h𝒮
  have hold := hK.minimalOrbit_truncate h𝒮.fits n
  obtain ⟨𝓗, h𝓗⟩ := hmove h𝒮.fits hMc hk.le hset
    ((deviationEps_le_deviationBStar (hS.fits.L_eq ▸ C.L_pos) K.one_le_B₃ ha.pos.le).trans
      (hb.trans ((min_le_left _ _).trans (min_le_right _ _))))
    (hset.isMinimal_stepBackgroundField hS.L_le_pow_eMc ha.deviationEps_le_a₁v H.𝔱)
  -- the move `B'` from `V^{(n)}` to `V_n` on `𝖻(𝒪)`, of size at most `(π/4) b_⋆ ≤ b_⋆`
  set B := GField.logMoveOn hG (C.bondsMeeting n hk.le (deviationDomain hk c))
    (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) Vn with hBdef
  have hBle : ∀ c', ‖GaugeGroup.LieSpace.toLieC hG (B c')‖ ≤ deviationBStar N L K.B₃ a :=
      fun c' ↦ by
    rw [GaugeGroup.LieSpace.norm_toLieC]
    refine (GField.norm_val_logMoveOn_le hG hr (by positivity) hbr hcl c').trans ?_
    nlinarith [Real.pi_lt_four]
  have hB : (fun c' ↦ GaugeGroup.LieSpace.toLieC hG (B c')) ∈ Metric.ball 0 a₈ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff ha₈]
    exact fun c' ↦ (hBle c').trans_lt (by linarith)
  -- `U` and `(e^{ia₀𝓗}Ũ)^w` are minimal for the old sequence and the moved data
  obtain ⟨hH, w, hmin⟩ := h𝓗.isMinimal B hB
    (GField.isLevelMove_logMoveOn hG hk (h𝒮.Ω_succ ▸ subset_rfl) _ _)
  have hU := (isMinimal_congr (fieldsWithData_congr
    (hS.eqOnProblem_oldMovedData ha h𝒮 hbr hcl)) _).2 (hS.isMinimal_truncate_averages ha h𝒮)
  obtain ⟨g, hg⟩ := hold.isMinimal_orbit _ K.a₁v K.a₁v_pos.le le_rfl (h𝓗.isRegularData B hB) _ _
    hmin hU
  -- so `U = (e^{ia₀𝓗}Ũ)^{gw}` for the element `g` of `𝒢_𝐁` which moves one to the other
  have e1 := SupportField.extend_restrict_univ (U'.extend V'.background) 1
  simp only at hg
  rw [← hg] at e1
  obtain ⟨u, hUeq⟩ : ∃ u, U'.extend V'.background =
      (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).spacingMove hH u := by
    refine ⟨⇑(g : GaugeTransform G.carrier C.size) * w, ?_⟩
    conv_lhs => rw [← e1]
    rw [← GField.gauge_spacingMove, Subgroup.smul_def, ← SupportField.restrict_smul,
      SupportField.extend_restrict_univ, GField.smul_eq_gauge]
    rfl
  refine ⟨𝓗 fun c' ↦ GaugeGroup.LieSpace.toLieC hG (B c'), fun x ↦ (u x : GLN), ?_,
    fun x μ ν ↦ ?_⟩
  · conv_lhs => rw [hUeq, GField.spacingMove, GField.toConfig_gauge, GField.toConfig_move_smul _ hH]
  -- the bound of `IsStepMoveField`, the move vanishing off `𝖻(𝒪)`
  rw [← h𝒮.truncate_eq, one_mul, mul_assoc]
  refine (h𝓗.norm_le _ hB μ ν x).trans (mul_le_mul_of_nonneg_left ?_ Kd.B₆_nonneg)
  rw [← Finset.sum_subset (subset_univ _) fun c' _ hc' ↦ by
    rw [hBdef, GField.logMoveOn_of_notMem hG hc', map_zero, norm_zero, zero_mul], Finset.mul_sum]
  exact Finset.sum_le_sum fun c' _ ↦ mul_le_mul_of_nonneg_right (hBle c') (Real.exp_pos _).le

/-- **The plaquettes outside `N`** (Core, the proof of `lem:deviation-test-action`): for a
connected group there is a block size `M₀` (that of `exists_deviationBackground_move`) such that
for numbers `Kd` of `thm:background-field` with the block size `M_c`
(`IsTorusBackgroundField`), and the numbers `K` of the minimiser and `Q` of
`lem:localised-background` with `Q.δ₂ ≤ Kd.δ₂`, there are numbers
`C₄ = 360 B₆ c₁(½, δ₂)(√N L² B₃ + 80 B₆ c₁(½, δ₂))`, with `B₆ = A Kd.B₆`, `A` the factor of
`exists_deviationBackground_move`, and `b_outer = min(b₀, 1/(4096 B₆ c₁(½, δ₂) + 1)) > 0`, `b₀`
the threshold of `exists_deviationBackground_move`, such that, in the setting of the lemma with a
block size `M ≥ M₀, M_c` and the conditions of `eq:deviation-a-star`
(`DeviationExplicitConstants`), if `‖V_n(b) V^{(n)}(b)⁻¹ - id‖ ≤ b_⋆/2` on `𝖻(𝒪)`
(`exists_bondsDeviation_le`), then for every
radius `ρ`, with the neighbourhood `N` of the radius `ρ`,
`|A(1 - χ_N, U) - A(1 - χ_N, Ũ)| ≤ C₄ N_𝒪 e^{-½ δ₂ ρ} b_⋆²`.  The hypothesis
`27 M ≥ r₁(½, δ₂)` of `eq:summation` is the field `summationR1_le` of the setting, so that `C₄`
and `b_outer` do not depend on `M`.

The Core has one rate `δ₂`, that of `thm:background-field`, which `lem:localised-background` uses
too; here it is `Kd.δ₂`, and the statement takes the rates `Q.δ₂ ≤ Kd.δ₂`, at `Q.δ₂ = Kd.δ₂` the
Core's.  For a larger `Q.δ₂` the bound does not follow: the action outside `N` decays only like
the background field.  The factor `L²`
in `C₄` (the Core has `√N B₃`) comes from the plaquettes of a cell of the layer `j` with a corner in
`Σ_{j-1}` (`hs_plaq_deviationBackground_le`).

The proof is the Core's: `U` is a gauge transform of `e^{ia₀𝓗}Ũ`
(`exists_deviationBackground_move`), the actions are gauge invariant, the complement of `N` is the
union of the blocks `Δ(y)` with `d(y, c'_-) ≥ ρ` for all `c' ∈ 𝖻(𝒪)` (`mem_deviationNbhd_iff`), on
which `lem:weighted-action` applies (`norm_weightedAction_expMul_sub_le_blocks`) with
`h(y) ≤ 4 B₆ c₁(½, δ₂) b_⋆` (`sum_exp_neg_siteDist_centre_le`), and `eq:summation`
(`sum_sum_exp_neg_siteDist_le`) sums `h` over these blocks. -/
theorem exists_abs_regionAction_compl_sub_le [ConnectedSpace G.carrier] :
    ∃ M₀ : ℕ, ∀ (βb : ℝ) (Kd : BackgroundFieldNumbers) (Mc : ℕ),
      Kd.IsTorusBackgroundField hG L βb Mc → ∀ (K : MinimiserConstants G r L)
      (Q : LocalisedBackgroundConstants), Q.δ₂ ≤ Kd.δ₂ →
      ∃ C₄, 0 ≤ C₄ ∧ ∃ bOuter > 0,
      ∀ {C : CubeSystem} {H : HistoryTests C G} {eMc n : ℕ} {ℓ : Label C n} {hk : n < C.k}
      {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
      {Vn : GField G (C.cellNum n)} {D : DomainSeq C.toScales C.eM C.eM_le_mT 27}
      {V' : Data G C.toScales} {U' : SupportField G (univ : Finset (Site C.size))}
      {𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27}, M₀ ≤ C.M → Mc ≤ C.M →
      H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U' → IsDeviationSeq K D 𝒮 c →
      DeviationExplicitConstants K Q a → deviationBStar N L K.B₃ a ≤ bOuter →
      bondsDeviation (C.bondsMeeting n hk.le (deviationDomain hk c)) Vn
          (H.deviationField hk hr hG K 𝒮 (U'.extend V'.background)) ≤
        ENNReal.ofReal (deviationBStar N L K.B₃ a / 2) →
      ∀ ρ : ℝ,
        |regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (U'.extend V'.background).toConfig -
          regionAction 1 (plaquettesBasedIn
            (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ)ᶜ)
            (H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)).toConfig| ≤
          C₄ * deviationBondCount L C.M (C.R (n + 1)) * Real.exp (-(Q.δ₂ / 2 * ρ)) *
            deviationBStar N L K.B₃ a ^ 2 := by
  obtain ⟨A, hA, M₀, hmove⟩ := exists_deviationBackground_move (L := L) hr hG
  refine ⟨M₀, fun βb Kd Mc hKd K Q hQδ ↦ ?_⟩
  obtain ⟨b₀, hb₀, hmv⟩ := hmove βb Kd Mc hKd K Q
  have hB₆ : 0 ≤ A * Kd.B₆ := mul_nonneg hA Kd.B₆_nonneg
  set B₆ := A * Kd.B₆
  set δ := Kd.δ₂
  set c₁ := summationC1 L (1 / 2) Q.δ₂
  have hc₁ : 0 ≤ c₁ := summationC1_nonneg _ _ _
  have hB₃ := K.B₃_pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast K.L_pos
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨360 * B₆ * c₁ * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁), by positivity,
    min b₀ (1 / (4096 * B₆ * c₁ + 1)), lt_min hb₀ (by positivity),
    fun {C H eMc n ℓ hk a P Q' c Vn D V' U' 𝒮} hM₀ hM hS h𝒮 ha hb hcl ρ ↦ ?_⟩
  obtain ⟨𝓗, u, hU, hbd⟩ := hmv hM₀ hM hS h𝒮 ha (hb.trans (min_le_left _ _)) hcl
  set D' := D.truncate n
  set B := C.bondsMeeting n hk.le (deviationDomain hk c)
  set bS := deviationBStar N L K.B₃ a
  set ε'' := deviationEps L K.B₃ a
  set Ũ := H.deviationBackground hr hG K 𝒮 (U'.extend V'.background)
  set z : Fin 4 × Site (C.cellNum n) → Site C.size := fun b ↦ (C.cells n hk.le).centre b.2
  set Y := (detB D'.toDomSeq).filter fun y ↦ ∀ b ∈ B, ρ ≤ D'.siteDist y (z b)
  set h : Site C.size → ℝ := fun y ↦ B₆ * bS * ∑ b ∈ B, Real.exp (-(δ * D'.siteDist y (z b)))
  have hL : C.L = L := hS.fits.L_eq
  have hbS : 0 ≤ bS := ha.bStar_nonneg
  have hεb : ε'' ≤ bS := deviationEps_le_deviationBStar K.L_pos K.one_le_B₃ ha.pos.le
  have hε : 0 ≤ ε'' := deviationEps_nonneg hB₃.le ha.pos.le
  have hb₁ : bS ≤ 1 / (4096 * B₆ * c₁ + 1) := hb.trans (min_le_right _ _)
  have hR : summationR1 C.L (1 / 2) Q.δ₂ ≤ ((27 : ℕ) : ℝ) * (C.L : ℝ) ^ C.eM := by
    have := hS.summationR1_le
    rw [CubeSystem.M] at this
    push_cast at this ⊢
    exact this
  have hz : ∀ b ∈ B, z b ∈ detB D'.toDomSeq := fun b hb ↦ hS.centre_mem_detB_truncate hb
  -- `h(y) ≤ 4 B₆ c₁(½, δ₂) b_⋆`
  have hexp : ∀ y, ∑ b ∈ B, Real.exp (-(δ * D'.siteDist y (z b))) ≤
      ∑ b ∈ B, Real.exp (-(Q.δ₂ * D'.siteDist y (z b))) := fun y ↦
    sum_le_sum fun b _ ↦ Real.exp_le_exp.2 (by nlinarith [D'.siteDist_nonneg y (z b)])
  have hhy : ∀ y ∈ detB D'.toDomSeq, h y ≤ B₆ * bS * (4 * c₁) := fun y hy ↦ by
    have h₁ := D'.sum_exp_neg_siteDist_centre_le Q.δ₂_pos hR hk.le hz hy
    rw [hL] at h₁
    exact mul_le_mul_of_nonneg_left ((hexp y).trans h₁) (by positivity)
  have hh : ∀ y, 0 ≤ h y := fun y ↦ by positivity
  -- the complement of `N` is the union of the blocks of `Y`
  have hXc : (D.deviationNbhd n hk.le B ρ)ᶜ = univ.filter fun x ↦ bc D'.toDomSeq x ∈ Y := by
    ext x
    simp only [mem_compl, mem_filter, mem_univ, true_and, Y, D.mem_deviationNbhd_iff, not_exists,
      not_and, not_lt]
    exact ⟨fun h' ↦ ⟨mem_image_of_mem _ (mem_univ _), h'⟩, fun h' ↦ h'.2⟩
  -- `lem:weighted-action` on the blocks of `Y`
  have hα : 0 ≤ (L : ℝ) ^ 2 * (K.B₃ * ε'') := by positivity
  -- `√N L² B₃ ε'' = b_⋆/5800 ≤ 1/512`
  have hsm : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) ≤ 1 / 512 := by
    have h₁ : bS = 5800 * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε''))) := by
      simp only [bS, ε'', deviationBStar]
      ring
    linarith [ha.bStar_le_one]
  have hhs : ∀ y ∈ Y, 2 * h y ≤ 1 / 512 := fun y hy ↦ by
    have h₁ := hhy y (mem_filter.1 hy).1
    rw [le_div_iff₀ (by positivity)] at hb₁
    nlinarith [mul_nonneg hB₆ hc₁, mul_nonneg (mul_nonneg hB₆ hc₁) hbS]
  have key := D'.norm_weightedAction_expMul_sub_le_blocks Ũ.isGField_toConfig (filter_subset _ _)
    hα hsm (fun y _ ↦ hh y) hhs (fun x _ μ ν hμν ↦ hS.hs_plaq_deviationBackground_le ha h𝒮 x hμν)
    (fun x _ μ ν ↦ hbd x μ ν)
  -- the sum of `h` over the blocks of `Y`
  have hsum : ∑ y ∈ Y, h y ≤ B₆ * bS * (#B * c₁ * Real.exp (-(Q.δ₂ / 2 * ρ))) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_le_sum fun y _ ↦ hexp y).trans ?_
    have := D'.sum_sum_exp_neg_siteDist_le (Y := Y) (ρ := ρ) Q.δ₂_pos hR (filter_subset _ _) B z
      hz fun y hy ↦ (mem_filter.1 hy).2
    rwa [hL] at this
  have hcard : (#B : ℝ) ≤ deviationBondCount L C.M (C.R (n + 1)) := by
    exact_mod_cast hS.card_bondsMeeting_deviationDomain_le
  have hE := (Real.exp_pos (-(Q.δ₂ / 2 * ρ))).le
  rw [hXc, regionAction_plaquettesBasedIn_eq, regionAction_plaquettesBasedIn_eq, hU,
    weightedAction_gauge, ← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (key.trans ?_)
  calc 360 * ∑ y ∈ Y, h y * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) + 20 * h y)
      ≤ 360 * ∑ y ∈ Y, h y * ((Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS) := by
        gcongr with y hy
        have h₁ := hhy y (mem_filter.1 hy).1
        have : Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * ε'')) ≤
            Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ * bS := by
          have := mul_le_mul_of_nonneg_left hεb (by positivity :
            (0 : ℝ) ≤ Real.sqrt N * (L : ℝ) ^ 2 * K.B₃)
          linarith
        nlinarith
    _ = 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS * ∑ y ∈ Y, h y := by
        rw [← sum_mul, mul_comm (∑ y ∈ Y, h y)]
        ring
    _ ≤ 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS *
          (B₆ * bS * (#B * c₁ * Real.exp (-(Q.δ₂ / 2 * ρ)))) := by gcongr
    _ ≤ 360 * (Real.sqrt N * (L : ℝ) ^ 2 * K.B₃ + 80 * B₆ * c₁) * bS *
          (B₆ * bS * (deviationBondCount L C.M (C.R (n + 1)) * c₁ *
            Real.exp (-(Q.δ₂ / 2 * ρ)))) := by gcongr
    _ = _ := by ring

end HistoryTests

end WilsonLoop

end CoreLean
