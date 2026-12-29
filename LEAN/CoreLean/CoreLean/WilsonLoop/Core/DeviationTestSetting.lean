module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.CubeSystemMargins
public import CoreLean.WilsonLoop.Core.DeviationActionConstants
public import CoreLean.WilsonLoop.Core.L1Dist
public import CoreLean.WilsonLoop.Core.LargeFieldFactors
public import CoreLean.WilsonLoop.Core.OldTestsReference
public import CoreLean.WilsonLoop.Core.SequenceTruncateSucc
public import CoreLean.WilsonLoop.Core.StepTests
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The setting of `lem:deviation-test-action`: the place of `𝒪` and the sequence of the cube

At a cube `□'` of a set `𝖰` of a term of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6) the test of the deviation fails:
`f'_{□'}(V_n) > 2ϑ_n`.  The action of the background gives no factor there by itself, since a
field which differs from the reference field by a gauge transformation of the points of the blocks
has the same action; the action together with the weight of the gauge fixing does
(`lem:deviation-test-action`): on a neighbourhood `N` of `□'` of a radius `r_𝖰`,
`A(χ_N, U) + 𝐆(𝖯_N, V_n) ≥ γ₀ ϑ_n² / (8 N_G)`, for every minimal configuration `U` whose sequence
and data agree with those of the term near the cube.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.deviationNbhd`: the set `N`, the union of the cells `Δ(y)` of
  the points `y` of the layers `j ≤ n` of a sequence whose weighted distance from the first ends of
  a set of bonds is less than a radius.
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting`: the setting of the lemma: a term of a
  step at a cube of its set `𝖰` where the test of the deviation fails, and a configuration `U` of
  the lemma.
* `CoreLean.WilsonLoop.HistoryTests.IsDeviationSeq`: the sequence `𝒮` of the proof, with the
  domain `𝒪` in the place of the index `n + 1`.
* `CoreLean.WilsonLoop.HistoryTests.deviationDomain`, `deviationHull`, `deviationCubes`: the sets
  `𝒪`, `H` and the cubes of `𝗋_{n+1}` touching the cube of `□'`.

## Main statements

* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.exists_isDeviationSeq`: the place of `𝒪`
  and the sequence of the cube.
* The place of `𝒪`: `deviationDomain_subset_unionSites_enlarge` (in the cubes of `𝗋_{n+1}` touching
  that of `□'`), `deviationDomain_subset_deviationHull` (`𝒪 ⊆ H`), `deviationDomain_subset_D₂`,
  `disjoint_deviationDomain_newΩ` (`𝒪 ⊆ D₂ \ Ω_{n+1}`).
* `DomainSeq.exists_d1_le_of_mem_deviationNbhd`: the neighbourhood `N` lies within the
  `ℓ¹`-distance `(ρ + 3) a_n` of `𝒪`.
* The cubes of `𝗋_{n+1}` touching the cube of `□'` (`deviationCubes`): they contain `𝒪` with the
  points of `T^{(n+1)}` next to it (`mem_deviationCubes_of_dinf_le`), and lie in `H`
  (`deviationCubes_subset_deviationHull`) and in `D₂ \ Ω_{n+1}` (`deviationCubes_subset_D₂`,
  `disjoint_deviationCubes_newΩ`).
* The sides of the grids: `CubeSystem.nine_mul_m_side_le_r_side`,
  `CubeSystem.eight_mul_pi_side_le_r_side`.
* `CoreLean.WilsonLoop.HistoryTests.DeviationTestSetting.cubeGaugePoints_subset`: `𝖯_𝒪 ⊂ 𝖯_N`.

The bounds on the blocks of `𝒪` are in `Core/DeviationBlockBounds.lean`, the lemma itself in
`Core/DeviationTestAction.lean`.

## Implementation notes

* **The term.**  What the proof uses of the term is: its label `ℓ` of the order `n`, the pair
  `(𝖯, 𝖰)` of its weight with the new domain `Ω_{n+1} = newΩ 𝖯 𝖰` (`def:step-weights`(i)), the
  cube `□' ∈ 𝖰 ⊆ D₃`, the failed test `f'_{□'}(V_n) > 2ϑ_n` (the factor
  `1 - χ̄(f'_{□'}/(2ϑ_n))` does not vanish), the factor `χ̄(f_{□'}(V_{n+1})/ε_{n+1})` of the
  plaquette test of `□'` (`□' ⊂ D₁`, `□' ∉ 𝖯`), which does not vanish, so that `f_{□'}(V_{n+1})` is
  finite and the cube minimiser of `□'` is defined, and the factor `χ_Ax(𝖯¹ \ Ω_{n+1}, V_n)` of the
  weight of the gauge fixing, which does not vanish.  `DeviationTestSetting` lists these.
* **The configuration `U`** is a minimal configuration in the axial gauge of the rule of the tests,
  on the torus, of a sequence `Σ` with the block size `M` and the separation `27` of the labels,
  for data regular with the constant `2a_⋆`, whose domains `Σ_j`, `j ≤ n`, contain the set `H` of
  the points within `2 M R_{n+1} a_{n+1}` of `□'`, whose domains `Σ_j`, `j > n`, do not meet `H`,
  and whose data on the bonds of `T^{(n)}` in `H` are `V_n`.
* **The conditions on `γ`.**  The Core asks `γ` so small that "the conditions named in the proof
  hold at the order `n`".  They are fields of `DeviationTestSetting`: the bound
  `4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n` of `eq:deviation-cube` and
  `4 ε_n ≤ 100 L² B₃ ε''` of the coordinates; the others belong to the named steps.  So is
  `R_{n+1} ≥ 8` of "The place of `𝒪`", which makes `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` separated: the Core draws
  it from `R ≥ 50` at the steps and `def:admissible`(iii), and it is kept as a hypothesis on the
  cube system, as `R_j ≥ 7` in `lem:plaquette-test-action`.  The block-size condition
  `27 M ≥ r₁(½, δ₂)` of `eq:summation`, part of the Core's standing `M ≥ M_*` (`def:block-size`),
  is a field too.
* **The block size.**  The thresholds of `eq:deviation-a-star` (`b_lower`, so `a_𝖰`) depend on the
  block size `M` (`C_V ∝ M⁸`, and `M ε₁ ≤ a₉` of `thm:unit-lattice`): the statements fix
  `M = L^{eM}` before choosing them.  `γ₀` and `C₄` depend on `L` and `G` only.
* **The weighted distance of `N`** is that of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` (`DomainSeq.truncate`),
  whose spacings are at most `a_n`, as in the Core.
* **The domain `𝒪` in the place of `Ω_{n+1}`.**  The proof applies `lem:localised-background`
  and `lem:old-tests`(ii) to the sequence `𝒮` whose domain of the index `n + 1` is `𝒪`, not the
  `Ω_{n+1}` of the term.  The Lean form of `lem:old-tests`(ii), `bondDeviation_cubeMinimiser_le`,
  is stated for a general sequence of domains with its own domain of the index `n + 1`, so it
  applies to `𝒮` directly; results stated only at the `Ω_{n+1}` of a label should get their
  general form here, and the `Ω_{n+1}` versions become specialisations of it.
## References

* Core, `lem:deviation-test-action` and its proof, `eq:deviation-a-star`, `eq:deviation-radius`,
  `lem:block-bond-comparison`, `def:step-weights`(i), `def:step-setting`(ii), (iii),
  `thm:unit-lattice`(i), `lem:localised-background`, `lem:old-tests`(iii).
-/

@[expose] public section

open Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open Cubes CubeGrid

namespace CubeGrid

-- The home of this lemma is next to `CubeGrid.IsUnion.meeting_eq_inner`
-- (`Core/EnlargeSites.lean`); it is here to spare the many dependents of that file a rebuild.
variable {n : ℕ} [NeZero n] {g : CubeGrid n} in
/-- **The cubes which meet a subset of a union `X` of cubes lie in `X`.** -/
theorem IsUnion.unionSites_meeting_subset {X S : Finset (Site n)} (hX : g.IsUnion X)
    (hS : S ⊆ X) : g.unionSites (g.meeting S) ⊆ X := fun x hx ↦ by
  obtain ⟨z, hz, hzx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
  exact hX z (hS hz) (mem_sites.2 hzx.symm)

end CubeGrid

-- The home of this lemma is next to `Blocks.dinf_le_iff` (`Core/LinfDist.lean`); it is here to
-- spare the many dependents of that file a rebuild.
/-- **A site within `h + l` of a site `y` is within `l` of a site within `h` of `y`**: in each
direction the displacement splits (`exists_cd_split`). -/
theorem exists_dinf_le_of_dinf_le_add {n : ℕ} [NeZero n] {x y : Site n} {h l : ℕ}
    (hxy : Blocks.dinf x y ≤ h + l) : ∃ z, Blocks.dinf z y ≤ h ∧ Blocks.dinf x z ≤ l := by
  choose w hw hw' using fun μ ↦ exists_cd_split (Blocks.dinf_le_iff.1 hxy μ)
  refine ⟨y + w, Blocks.dinf_le_iff.2 fun μ ↦ ?_, Blocks.dinf_le_iff.2 fun μ ↦ ?_⟩
  · simpa using hw μ
  · simpa [sub_add_eq_sub_sub] using hw' μ

/-! ### The neighbourhood `N` -/

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R)

open Classical in
/-- **The neighbourhood `N`** (Core, `lem:deviation-test-action`): the union of the cells `Δ(y)` of
the points `y` of the layers of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n` (the points of `T^{(j)}` in
`Σ_j \ Σ_{j+1}` for `j < n`, in `Σ_n` for `j = n`) whose weighted distance from the first end of
a bond of `B` is less than `ρ`.  The weighted distance is that of the sequence `Σ_1 ⊃ ⋯ ⊃ Σ_n`
(`D.truncate n`), whose spacings are at most `a_n`, not that of `Σ`, whose domains `Σ_j`, `j > n`,
would shorten the paths through them. -/
def deviationNbhd (n : ℕ) (hn : n ≤ S.k) (B : Finset (Fin 4 × Site (S.cellNum n))) (ρ : ℝ) :
    Finset (Site S.size) :=
  univ.filter fun x ↦ ∃ j, ∃ hj : j ≤ n,
    (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∈ D.Ω j ∧
    (j < n → (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) ∉ D.Ω (j + 1)) ∧
    ∃ b ∈ B, (D.truncate n).siteDist
      ((S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x))
      ((S.cells n hn).centre b.2) < ρ

/-- **`N` lies near the bonds** (Core, `lem:deviation-test-action`: `N` lies within the
`ℓ¹`-distance `(r_𝖰 + 4) a_n` of `𝒪`): a point of the neighbourhood of the radius `ρ` of the bonds
of `T^{(n)}` meeting a set `Λ` lies within the `ℓ¹`-distance `(ρ + 3) a_n` of `Λ`.  A point
`x ∈ N` lies within `2 a_n` of the centre `p` of its cell of a layer `j ≤ n`; `p` lies within the
weighted distance `ρ`, so the `ℓ¹`-distance `ρ a_n`, of the first end `q` of a bond meeting `Λ`
(`d1_div_pow_le_siteDist`, the domains of `Σ_1 ⊃ ⋯ ⊃ Σ_n` above `n` being empty); and `q` lies
within `a_n` of an end of that bond in `Λ`.  The Core's `+ 4` has one `a_n` to spare. -/
theorem exists_d1_le_of_mem_deviationNbhd {n : ℕ} {hn : n ≤ S.k} {Λ : Finset (Site S.size)}
    {ρ : ℝ} {x : Site S.size} (hx : x ∈ D.deviationNbhd n hn (S.bondsMeeting n hn Λ) ρ) :
    ∃ y ∈ Λ, (Blocks.d1 x y : ℝ) ≤ (ρ + 3) * S.L ^ n := by
  obtain ⟨j, hj, -, -, b, hb, hd⟩ := (mem_filter.1 hx).2
  -- `|x - p|₁ ≤ 2 a_n`
  have hxp := (S.cells j (hj.trans hn)).d1_centre_cubeOf_le x
  rw [Scales.cells_side] at hxp
  have hjn : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hj
  -- an end `y ∈ Λ` of the bond, `|q - y|₁ ≤ a_n`
  obtain ⟨y, hy, hqy⟩ : ∃ y ∈ Λ, Blocks.d1 ((S.cells n hn).centre b.2) y ≤ S.L ^ n := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h
    · exact ⟨_, h, by simp [Transports.d1_self]⟩
    · exact ⟨_, h, (S.cells n hn).d1_centre_add_unit_le b.2 b.1⟩
  generalize (S.cells j (hj.trans hn)).centre ((S.cells j (hj.trans hn)).cubeOf x) = p at hd hxp
  generalize (S.cells n hn).centre b.2 = q at hd hqy
  -- `|p - q|₁ < ρ a_n`
  have hL : (0 : ℝ) < (S.L : ℝ) ^ n := by have := S.L_pos; positivity
  have hpq := (D.truncate n).d1_div_pow_le_siteDist (truncate_Ω_of_lt (lt_add_one n)) p q
  rw [div_le_iff₀ hL] at hpq
  refine ⟨y, hy, ?_⟩
  have h₁ := Transports.d1_triangle x p y
  have h₂ := Transports.d1_triangle p q y
  have h₃ : (Blocks.d1 x y : ℝ) ≤ 2 * S.L ^ n + Blocks.d1 p q + S.L ^ n := by
    exact_mod_cast (by omega)
  have h₄ : (D.truncate n).siteDist p q * (S.L : ℝ) ^ n < ρ * S.L ^ n :=
    mul_lt_mul_of_pos_right hd hL
  linarith

end DomainSeq

open Classical in
/-- The positive plaquettes based in a set `X` of sites: `A(χ_X, U)` is the action of these
(`regionAction` with the weight `1`). -/
def plaquettesBasedIn {n : ℕ} [NeZero n] (X : Finset (Site n)) : Finset (Site n × Fin 4 × Fin 4) :=
  (plaquettesIn univ).filter fun p ↦ p.1 ∈ X

/-- The plaquettes based in `X` and those based outside `X` make up all the positive plaquettes, so
that `A(U) = A(χ_X, U) + A(1 - χ_X, U)`. -/
theorem regionAction_plaquettesBasedIn_add_compl {n : ℕ} [NeZero n] (X : Finset (Site n))
    (w : Site n → ℝ) (U : Config N n) :
    regionAction w (plaquettesBasedIn X) U + regionAction w (plaquettesBasedIn Xᶜ) U =
      regionAction w (plaquettesIn univ) U := by
  classical
  have hX : plaquettesBasedIn Xᶜ = (plaquettesIn univ).filter fun p ↦ ¬ p.1 ∈ X := by
    simp only [plaquettesBasedIn, mem_compl]
  rw [← regionAction_union, plaquettesBasedIn, hX, filter_union_filter_not_eq]
  rw [plaquettesBasedIn, hX]
  exact disjoint_filter.2 fun _ _ h h' ↦ h' h

/-- **The action of the plaquettes based in a set is a weighted action**: `A(w χ_X, U)` with the
weight `w` on the sites of `X` and `0` off `X`. -/
theorem regionAction_plaquettesBasedIn_eq {n : ℕ} [NeZero n] (X : Finset (Site n))
    (w : Site n → ℝ) (U : Config N n) :
    regionAction w (plaquettesBasedIn X) U =
      (weightedAction ((X : Set (Site n)).indicator w) U).re := by
  classical
  rw [← regionAction_plaquettesIn_univ]
  unfold regionAction
  congr 2
  funext p
  by_cases hp : p ∈ plaquettesIn univ
  · by_cases hx : p.1 ∈ X
    · simp [plaquettesBasedIn, hp, hx]
    · simp [plaquettesBasedIn, hp, hx]
  · simp [plaquettesBasedIn, hp]

/-- **The action of the plaquettes in `Z` is at most `A(w χ_W, U)`** for `Z ⊆ W` and a weight
`w ≥ 0`: a plaquette in `Z` is based in `W`. -/
theorem regionAction_plaquettesIn_le_weightedAction [NeZero N] {n : ℕ} [NeZero n] {w : Site n → ℝ}
    {U : Config N n} {Z W : Finset (Site n)} (h : Z ⊆ W) (hw : ∀ x, 0 ≤ w x)
    (hU : U.IsGaugeField) :
    regionAction w (plaquettesIn Z) U ≤ (weightedAction ((W : Set (Site n)).indicator w) U).re := by
  rw [← regionAction_plaquettesBasedIn_eq]
  refine regionAction_le_of_subset (fun p hp ↦ ?_) (fun p _ ↦ hw p.1) hU
  obtain ⟨hp₁, hp₂⟩ := mem_plaquettesIn.1 hp
  exact mem_filter.2 ⟨mem_plaquettesIn.2 ⟨hp₁, subset_univ _⟩,
    h (hp₂ (mem_plaqCorners_self p.1 p.2.1 p.2.2))⟩

/-! ### The setting of the lemma -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) (n : ℕ) (hn : n + 1 ≤ S.k)

-- The home of this lemma is next to `TransportRule.gaugeFixingFunction_nonneg`
-- (`Core/StepWeights.lean`); it is here to spare the many dependents of that file a rebuild.
/-- **`𝐆(𝖯, V_n)` is monotone in `𝖯`**: its terms are nonnegative. -/
theorem gaugeFixingFunction_mono {P P' : Finset (S.cells (n + 1) hn).Idx} (h : P ⊆ P')
    (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingFunction n hn P V ≤ 𝔱.gaugeFixingFunction n hn P' V :=
  sum_le_sum_of_subset_of_nonneg (S.offCentrePoints_mono h) fun _ _ _ ↦
    sub_nonneg.2 (GaugeGroup.re_ntr_le_one _)

end TransportRule

namespace CubeSystem

/-- `9 M₂ R_j a_j ≤ M R_j a_j`: nine sides of `𝗆_j` make at most one side of `𝗋_j`, by
`L² ≥ 9` sides of `𝗆_j` in `L` sides of `𝗌_j` (`s_side_eq_mul_m_side`, `mul_s_side_le_r_side`). -/
theorem nine_mul_m_side_le_r_side {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k) :
    9 * (C.m j hj).side ≤ (C.r j hj).side := by
  have h := C.mul_s_side_le_r_side hj
  rw [C.s_side_eq_mul_m_side hj, ← mul_assoc] at h
  have hL := C.three_le_L
  exact le_trans (Nat.mul_le_mul_right _ (by nlinarith)) h

/-- `8 M a_j ≤ M R_j a_j` for `R_j ≥ 8`: eight sides of `π_j` make at most one side of `𝗋_j`. -/
theorem eight_mul_pi_side_le_r_side {C : CubeSystem} {j : ℕ} (hj : j ≤ C.k) (hR : 8 ≤ C.R j) :
    8 * (C.pi j hj).side ≤ (C.r j hj).side := by
  rw [C.pi_side hj, C.r_side hj, mul_right_comm C.M]
  calc 8 * (C.M * C.L ^ j) ≤ C.R j * (C.M * C.L ^ j) := Nat.mul_le_mul_right _ hR
    _ = C.M * C.L ^ j * C.R j := by ring

end CubeSystem

namespace HistoryTests

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {C : CubeSystem} (H : HistoryTests C G) {n : ℕ} (ℓ : Label C n) (hk : n < C.k)

/-- **The domain `𝒪`** (Core, `lem:deviation-test-action`): the union of the cubes of `π_{n+1}`
which meet `□'^{∼4}`. -/
def deviationDomain (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  (C.pi (n + 1) hk).unionSites ((C.pi (n + 1) hk).meeting (cubeSupport C (n + 1) hk c 4))

/-- **The set `H`** (Core, `lem:deviation-test-action`): the points within the `ℓ^∞`-distance
`2 M R_{n+1} a_{n+1}` of `□'`. -/
def deviationHull (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  siteNbhd ((C.s (n + 1) hk).unionSites {c}) (2 * C.M * C.R (n + 1) * C.L ^ (n + 1))

/-- **The cubes of `𝗋_{n+1}` touching the cube of `□'`**, as a set of fine sites (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): they contain `𝒪`
(`deviationDomain_subset_unionSites_enlarge`) with the points of `T^{(n+1)}` next to it
(`mem_deviationCubes_of_dinf_le`), and lie in `H` (`deviationCubes_subset_deviationHull`) and, for a
cube of `𝖰`, in `D₂ \ Ω_{n+1}` (`deviationCubes_subset_D₂`, `disjoint_deviationCubes_newΩ`). -/
def deviationCubes (c : (C.s (n + 1) hk).Idx) : Finset (Site C.size) :=
  (C.r (n + 1) hk).unionSites (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c})

/-- `𝒪` is a union of cells of `T^{(n+1)}`: the cubes of `π_{n+1}` are. -/
theorem isUnion_deviationDomain (c : (C.s (n + 1) hk).Idx) :
    (C.cells (n + 1) hk).IsUnion (deviationDomain hk c) :=
  (isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi hk)

/-- The cubes of `𝗋_{n+1}` touching the cube of `□'` form a union of cells of `T^{(n+1)}`. -/
theorem isUnion_deviationCubes (c : (C.s (n + 1) hk).Idx) :
    (C.cells (n + 1) hk).IsUnion (deviationCubes hk c) :=
  (isUnion_unionSites _).of_dvd (C.cells_side_dvd_r hk)

/-! ### The place of `𝒪` -/

/-- **`𝒪` lies in the cubes of `𝗋_{n+1}` touching the cube of `□'`** (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): `□'^{∼4}` lies there, by
`(L + 4) M₂ ≤ L² M₂ ≤ M` (`cubeSupport_subset_unionSites_enlarge`), and these cubes form a union of
cubes of `π_{n+1}`. -/
theorem deviationDomain_subset_unionSites_enlarge (c : (C.s (n + 1) hk).Idx) :
    deviationDomain hk c ⊆
      (C.r (n + 1) hk).unionSites (enlarge {parent (C.s (n + 1) hk) (C.r (n + 1) hk) c}) :=
  ((isUnion_unionSites _).of_dvd (C.pi_side_dvd_r hk)).unionSites_meeting_subset
    (cubeSupport_subset_unionSites_enlarge C (n + 1) hk c (by nlinarith [C.three_le_L]))

/-- **The cubes of `𝗋_{n+1}` touching the cube of `□'` lie in `H`** (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): their points lie within `(r - 1)/2 + r` of the
centre of the cube `P` of `□'`, which is within `(r - 1)/2` of the centre of `□'`; so they are
within `2 M R_{n+1} a_{n+1}` of `□'`. -/
theorem deviationCubes_subset_deviationHull (c : (C.s (n + 1) hk).Idx) :
    deviationCubes hk c ⊆ deviationHull hk c := by
  set P := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c
  intro x hx
  obtain ⟨Q, hQ, hPQ⟩ := mem_enlarge.1 (mem_unionSites.1 hx)
  rw [mem_singleton.1 hQ] at hPQ
  have h₁ : Blocks.dinf x ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 1 :=
    near_cubeOf_iff_dinf_centre_le.1 hPQ.symm
  have h₂ : Blocks.dinf ((C.s (n + 1) hk).centre c) ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (by
      rw [mem_sites.1 (centre_mem_sites_parent (C.s_side_dvd_r hk) c)]; exact near_refl _ _)
  refine mem_siteNbhd.2 ⟨_, mem_unionSites.2 (by rw [cubeOf_centre]; exact mem_singleton_self c),
    ?_⟩
  have h₃ := Blocks.dinf_triangle x ((C.r (n + 1) hk).centre P) ((C.s (n + 1) hk).centre c)
  rw [Blocks.dinf_comm ((C.r (n + 1) hk).centre P)] at h₃
  have hr : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.r (n + 1) hk).side := by
    rw [C.r_side hk, mul_assoc 2, mul_assoc 2]
  omega

/-- **`𝒪` lies in `H`** (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`"): it
lies in the cubes of `𝗋_{n+1}` touching the cube of `□'`, which lie in `H`. -/
theorem deviationDomain_subset_deviationHull (c : (C.s (n + 1) hk).Idx) :
    deviationDomain hk c ⊆ deviationHull hk c :=
  (deviationDomain_subset_unionSites_enlarge hk c).trans (deviationCubes_subset_deviationHull hk c)

/-- **The points of `𝒪` lie within `4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of `□'`** (Core, the proof
of `lem:deviation-test-action`, "The place of `𝒪`"): a point of `𝒪` shares its cube of `π_{n+1}`
with a point of `□'^{∼4}`, which lies within `4 M₂ R_{n+1} a_{n+1}` of `□'`. -/
theorem exists_dinf_le_of_mem_deviationDomain (c : (C.s (n + 1) hk).Idx) {x : Site C.size}
    (hx : x ∈ deviationDomain hk c) :
    ∃ z ∈ (C.s (n + 1) hk).sites c,
      Blocks.dinf x z ≤ 4 * (C.m (n + 1) hk).side + (C.pi (n + 1) hk).side := by
  obtain ⟨w, hw, hwx⟩ := mem_meeting_iff_exists_cubeOf_eq.1 (mem_unionSites.1 hx)
  -- `x` and `w` lie in one cube of `π_{n+1}`
  have hx' : Blocks.dinf x ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) ≤
      ((C.pi (n + 1) hk).side - 1) / 2 + (C.pi (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (near_refl _ _)
  have hw' : Blocks.dinf w ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) ≤
      ((C.pi (n + 1) hk).side - 1) / 2 + (C.pi (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (by rw [hwx]; exact near_refl _ _)
  have h₁ := Blocks.dinf_triangle x ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) w
  have hcw := Blocks.dinf_comm ((C.pi (n + 1) hk).centre ((C.pi (n + 1) hk).cubeOf x)) w
  -- `w` lies within `4 m` of a point `z` of `□'`
  obtain ⟨z, hz, hwz⟩ := exists_dinf_le_of_dinf_le_add (CubeSystem.mem_cubeSupport_iff.1 hw)
  refine ⟨z, mem_sites.2 (near_zero.1 (near_cubeOf_iff_dinf_centre_le.2 (by omega))), ?_⟩
  have h₂ := Blocks.dinf_triangle x w z
  have : ((C.pi (n + 1) hk).side - 1) / 2 + ((C.pi (n + 1) hk).side - 1) / 2 ≤
      (C.pi (n + 1) hk).side := by omega
  omega

/-- **`Σ_n ⊃ 𝒪` is separated** (Core, the proof of `lem:deviation-test-action`, "The sequence of the
cube"): for `R_{n+1} ≥ 8` and a set `X ⊇ H`, `dist(Xᶜ, 𝒪) > 27 M a_n`.  A point outside `H` is
farther than `2 M R_{n+1} a_{n+1}` from `□'`, and a point of `𝒪` within
`4 M₂ R_{n+1} a_{n+1} + M a_{n+1}` of it; `(2 R - 4 R/9 - 1) L > 27` for `M ≥ L² M₂ ≥ 9 M₂`,
`R ≥ 8` and `L ≥ 3`. -/
theorem distGE_compl_deviationDomain (c : (C.s (n + 1) hk).Idx) {X : Finset (Site C.size)}
    (hX : deviationHull hk c ⊆ X) (hR : 8 ≤ C.R (n + 1)) :
    DistGE (27 * C.L ^ C.eM * C.L ^ n + 1) Xᶜ (deviationDomain hk c) := by
  intro x hx y hy
  obtain ⟨z, hz, hyz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hy
  have hxz : ¬ Blocks.dinf x z ≤ 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) := fun h ↦
    mem_compl.1 hx (hX (mem_siteNbhd.2 ⟨z, mem_unionSites.2 (mem_singleton.2 (mem_sites.1 hz)),
      h⟩))
  have h₁ := Blocks.dinf_triangle x y z
  -- the arithmetic of the sides
  have hL := C.three_le_L
  have h9 : 9 * (C.m (n + 1) hk).side ≤ (C.r (n + 1) hk).side :=
    CubeSystem.nine_mul_m_side_le_r_side hk
  have h8 : 8 * (C.pi (n + 1) hk).side ≤ (C.r (n + 1) hk).side :=
    CubeSystem.eight_mul_pi_side_le_r_side hk hR
  have hr : (C.r (n + 1) hk).side = C.M * C.R (n + 1) * C.L ^ (n + 1) := C.r_side hk
  have h3 : 3 * (C.L ^ C.eM * C.L ^ n) ≤ C.M * C.L ^ (n + 1) := by
    calc 3 * (C.L ^ C.eM * C.L ^ n) ≤ C.L * (C.L ^ C.eM * C.L ^ n) := Nat.mul_le_mul_right _ hL
      _ = C.M * C.L ^ (n + 1) := by rw [CubeSystem.M, pow_succ]; ring
  have h1 : 1 ≤ C.M * C.L ^ (n + 1) := Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (pow_ne_zero _ C.L_pos.ne') (pow_ne_zero _ C.L_pos.ne'))
  have hp : (C.pi (n + 1) hk).side = C.M * C.L ^ (n + 1) := C.pi_side hk
  have h2 : 2 * C.M * C.R (n + 1) * C.L ^ (n + 1) = 2 * (C.M * C.R (n + 1) * C.L ^ (n + 1)) := by
    ring
  have h27 : 27 * C.L ^ C.eM * C.L ^ n = 27 * (C.L ^ C.eM * C.L ^ n) := by ring
  omega

/-- **The points next to `𝒪` lie in the cubes of `𝗋_{n+1}` touching the cube of `□'`** (Core, the
proof of `lem:deviation-test-action`, "The place of `𝒪`": "`𝒪`, with the points of `T^{(n+1)}`
within the distance `a_{n+1}` of it"): for `R_{n+1} ≥ 8`, a site within `a_{n+1}` of a point of
`𝒪` is within `a_{n+1} + 4 M₂ R_{n+1} a_{n+1} + M a_{n+1} ≤ M R_{n+1} a_{n+1}` of `□'`, so within
`(r - 1)/2 + r` of the centre of the cube of `𝗋_{n+1}` of `□'`, `r` its side. -/
theorem mem_deviationCubes_of_dinf_le (c : (C.s (n + 1) hk).Idx) (hR : 8 ≤ C.R (n + 1))
    {x y : Site C.size} (hy : y ∈ deviationDomain hk c) (hxy : Blocks.dinf x y ≤ C.L ^ (n + 1)) :
    x ∈ deviationCubes hk c := by
  set P := parent (C.s (n + 1) hk) (C.r (n + 1) hk) c
  obtain ⟨z, hz, hyz⟩ := exists_dinf_le_of_mem_deviationDomain hk c hy
  have hzP : Blocks.dinf z ((C.r (n + 1) hk).centre P) ≤
      ((C.r (n + 1) hk).side - 1) / 2 + (C.r (n + 1) hk).side * 0 :=
    near_cubeOf_iff_dinf_centre_le.1 (by
      rw [← parent_cubeOf (C.s_side_dvd_r hk), mem_sites.1 hz]; exact near_refl _ _)
  have h₁ := Blocks.dinf_triangle x y z
  have h₂ := Blocks.dinf_triangle x z ((C.r (n + 1) hk).centre P)
  have h9 : 9 * (C.m (n + 1) hk).side ≤ (C.r (n + 1) hk).side :=
    CubeSystem.nine_mul_m_side_le_r_side hk
  have h8 : 8 * (C.pi (n + 1) hk).side ≤ (C.r (n + 1) hk).side :=
    CubeSystem.eight_mul_pi_side_le_r_side hk hR
  have hL : C.L ^ (n + 1) ≤ (C.pi (n + 1) hk).side := by
    rw [C.pi_side hk]; exact Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _)
  refine mem_unionSites.2 (mem_enlarge.2 ⟨P, mem_singleton_self _, ?_⟩)
  exact (near_cubeOf_iff_dinf_centre_le.2 (by omega)).symm

variable {ℓ hk}

/-- **The cubes of `𝗋_{n+1}` touching the cube of `□'` lie in `D₂`** (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): for a cube `□'` of `𝗌_{n+1}` in
`D₃ = D₂^{∼-1}`. -/
theorem deviationCubes_subset_D₂ {P : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) :
    deviationCubes hk c ⊆ (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) :=
  unionSites_mono <| by
    rw [← enlargeIter_one, enlargeIter_subset_iff, singleton_subset_iff]
    exact mem_refine.1 hc

/-- **`𝒪` lies in `D₂`** (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`"): for a
cube `□'` of `𝗌_{n+1}` in `D₃ = D₂^{∼-1}`, the cubes of `𝗋_{n+1}` touching the cube of `□'` lie in
`D₂`. -/
theorem deviationDomain_subset_D₂ {P : Finset (C.s (n + 1) hk).Idx} {c : (C.s (n + 1) hk).Idx}
    (hc : c ∈ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)) :
    deviationDomain hk c ⊆ (C.r (n + 1) hk).unionSites (ℓ.D₂ hk P) :=
  (deviationDomain_subset_unionSites_enlarge hk c).trans (deviationCubes_subset_D₂ hc)

/-- **The cubes of `𝗋_{n+1}` touching the cube of `□'` do not meet `Ω_{n+1}`** (Core, the proof of
`lem:deviation-test-action`, "The place of `𝒪`"): for a cube `□'` of `𝖰` they lie in `𝖰'^{∼2}`,
which `Ω_{n+1}` does not meet (`eq:new-omega`). -/
theorem disjoint_deviationCubes_newΩ {P Q' : Finset (C.s (n + 1) hk).Idx}
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ Q') :
    Disjoint (deviationCubes hk c) ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q')) := by
  refine disjoint_left.2 fun x hx hxΩ ↦ ?_
  have h := mem_unionSites.1 hx
  rw [mem_unionSites, Label.newΩ, mem_compl] at hxΩ
  refine hxΩ (mem_union_left _ (enlargeIter_mono_left (by norm_num : 1 ≤ 2) _
    (enlargeIter_mono (singleton_subset_iff.2 ?_) 1 h)))
  exact cover_subset_meet _ (mem_cover.2 ⟨c, hc, rfl⟩)

/-- **`𝒪` does not meet `Ω_{n+1}`** (Core, the proof of `lem:deviation-test-action`, "The place of
`𝒪`"): for a cube `□'` of `𝖰`, the cubes of `𝗋_{n+1}` touching the cube of `□'` lie in `𝖰'^{∼2}`,
which `Ω_{n+1}` does not meet (`eq:new-omega`). -/
theorem disjoint_deviationDomain_newΩ {P Q' : Finset (C.s (n + 1) hk).Idx}
    {c : (C.s (n + 1) hk).Idx} (hc : c ∈ Q') :
    Disjoint (deviationDomain hk c) ((C.r (n + 1) hk).unionSites (ℓ.newΩ hk P Q')) :=
  (disjoint_deviationCubes_newΩ hc).mono_left (deviationDomain_subset_unionSites_enlarge hk c)

variable (ℓ hk)

open Classical in
/-- **The points `𝖯_𝒪` of `T^{(n+1)}` in `𝒪`**, the layer `Γ_{n+1}` of the sequence `𝒮` of the
proof of `lem:deviation-test-action`. -/
def cubeGaugePoints (c : (C.s (n + 1) hk).Idx) : Finset (C.cells (n + 1) hk).Idx :=
  univ.filter fun y ↦ (C.cells (n + 1) hk).centre y ∈ deviationDomain hk c

open Classical in
/-- **The points `𝖯_X` of `𝖯¹ \ Ω_{n+1}` in a set `X`** (Core, `lem:deviation-test-action`: "`𝖯_N`
the set of the points of `𝖯¹ \ Ω_{n+1}` in `N`"), for the pair `(𝖯, 𝖰)` of the weight of a term
with the new domain `Ω_{n+1} = newΩ 𝖯 𝖰`. -/
def gaugePointsIn (P Q' : Finset (C.s (n + 1) hk).Idx) (X : Finset (Site C.size)) :
    Finset (C.cells (n + 1) hk).Idx :=
  (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q')).filter fun y ↦ (C.cells (n + 1) hk).centre y ∈ X

variable (hr : G.IsLogRadius r) (hG : G.LieInput) (K : MinimiserConstants G r L)
  (𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)

/-- **The configuration `Ũ`** of the proof of `lem:deviation-test-action` (Core): the minimal
configuration in the axial gauge of the rule of the tests, on the torus, of the sequence `𝒮` for
the averages of `U` on the layers. -/
def deviationBackground (U : GField G C.size) : GField G C.size :=
  stepBackgroundField hr 𝒮 univ hG H.𝔱 K.a₀v K.a₁v (Data.averages hr U)

/-- **The field `V^{(n)} = M^n(Ũ)`** of the proof of `lem:deviation-test-action` (Core). -/
def deviationField (U : GField G C.size) : GField G (C.cellNum n) :=
  evaluationField hr 𝒮 univ hG H.𝔱 K.a₀v K.a₁v n hk (Data.averages hr U)

omit [NeZero N] [CompactSpace G.carrier] in
variable {hk} in
/-- **`β̃² = Σ_{b ∈ 𝖻^*(𝒪)} tr B̃(b)²`** (Core, `eq:deviation-size`), with
`B̃(b) = (1/i) log(V_n(b) V^{(n)}(b)⁻¹)` (`eq:deviation-coordinates`, `bondLog`) and the
normalised trace. -/
def deviationSq (c : (C.s (n + 1) hk).Idx) (Vn W : GField G (C.cellNum n)) : ℝ :=
  ∑ b ∈ C.stepStarBonds n hk (deviationDomain hk c), (ntr (bondLog Vn W b * bondLog Vn W b)).re

variable {hk} in
/-- **The setting of `lem:deviation-test-action`** (Core): a term of a step of the order `n` with
the label `ℓ` and the pair `(𝖯, 𝖰)` of its weight, at the field `V_n` of the layer `n`; a cube `□'`
of `𝖰` at which the deviation test fails, `f'_{□'}(V_n) > 2ϑ_n`, the factor `χ_Ax` of the gauge
fixing of `𝖯¹ \ Ω_{n+1}` and the plaquette test of `□'` not vanishing; and a configuration
`U = U'` continued by the datum `V'_0`, minimal in the axial gauge of the rule of the tests on the
torus for a sequence `Σ` with the block size and the separation of the labels and data `V'` regular
with the constant `2a`, whose domains contain `H` up to the index `n` and do not meet it above,
with the data `V_n` on the bonds of `T^{(n)}` in `H`.  The numbers are those `K` of
`thm:minimiser`, which holds at them, and with which the tests are formed (`MinimiserSetting`), and
`Q` of `lem:localised-background`.  The last four fields are conditions on the parameters which the
proof names: `R_{n+1} ≥ 50`, the block-size condition `27 M ≥ r₁(½, δ₂)` of `eq:summation`, and the
two conditions on `γ`. -/
structure DeviationTestSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) (Q : LocalisedBackgroundConstants) (a : ℝ)
    (P Q' : Finset (C.s (n + 1) hk).Idx) (c : (C.s (n + 1) hk).Idx) (Vn : GField G (C.cellNum n))
    (D : DomainSeq C.toScales C.eM C.eM_le_mT 27) (V' : Data G C.toScales)
    (U' : SupportField G (univ : Finset (Site C.size))) : Prop where
  /-- `thm:minimiser` holds at the numbers `K`, with which the tests are formed, and
  `R₂ M₁ ≤ M_c ≤ M₂` (`def:parameters`, `eq:layer-condition`). -/
  minimiserSetting : H.MinimiserSetting K hr hG eMc
  /-- `Q` are numbers of `lem:localised-background` for `K`. -/
  isLocalisedBackgroundConstants : K.IsLocalisedBackgroundConstants hr hG eMc Q
  /-- The rule of the tests is the rule `m` of the mean transports.  The Core fixes the rule
  throughout an argument (`def:transports`), and the proof of the lemma uses
  `lem:localised-background` and the argument of `lem:old-tests`(iii), of the rule `m`. -/
  𝔱_eq : H.𝔱 = TransportRule.mean C.toScales hr hG
  /-- `𝖰 ⊆ D₃` (`def:step-weights`(i)). -/
  subset_D₃ : Q' ⊆ refine (C.s (n + 1) hk) (C.r (n + 1) hk) (ℓ.D₃ hk P)
  /-- `□' ∈ 𝖰`. -/
  mem : c ∈ Q'
  /-- The deviation test fails at `□'`: `f'_{□'}(V_n) > 2ϑ_n`. -/
  deviation_gt : 2 * H.ϑ n < H.deviation n hk c Vn
  /-- The plaquette test of `□'` is finite, `f_{□'}(V_{n+1}) < ∞`, `V_{n+1} = M(V_n)`: its factor
  `χ̄(f_{□'}(V_{n+1})/ε_{n+1})` is a factor of the term (`□' ⊂ D₁`, `□' ∉ 𝖯`) and does not vanish,
  so that the cube minimiser of `□'` is defined (Core, the proof, "The place of `𝒪`"). -/
  test_ne_top : H.cubeTest.test (n + 1) hk c (stepAverage C.toScales H.cubeTest.hr n hk Vn) ≠ ⊤
  /-- The factor `χ_Ax(𝖯¹ \ Ω_{n+1}, V_n)` of the weight of the gauge fixing does not vanish. -/
  axialCutoff_ne_zero :
    H.𝔱.axialCutoff n hk (H.ε n).toReal (ℓ.gaugePointsOff hk P (ℓ.newΩ hk P Q')) Vn ≠ 0
  /-- The sequence `Σ` fits the numbers of `thm:minimiser`. -/
  fits : K.Fits D
  /-- The data `V'` of `Σ` are regular with the constant `2a`. -/
  isRegularData : IsRegularData hr D univ V' (2 * a)
  /-- `U` is a minimal configuration of `Σ` for `V'`, on the torus. -/
  isMinimal : IsMinimal hr D univ hG K.a₀v V' U'
  /-- `U` is in the axial gauge of the rule of the tests. -/
  isAxialGaugeOn : D.IsAxialGaugeOn univ H.𝔱 hr V' U'
  /-- The domains `Σ_j`, `j ≤ n`, contain `H`. -/
  hull_subset : ∀ j ≤ n, deviationHull hk c ⊆ D.Ω j
  /-- The domains `Σ_j`, `j > n`, do not meet `H`. -/
  disjoint_hull : ∀ j, n < j → Disjoint (deviationHull hk c) (D.Ω j)
  /-- The data on the bonds of `T^{(n)}` in `H` are `V_n`. -/
  data_eq : ∀ b ∈ C.bondsWithin n hk.le (deviationHull hk c), V' n b.1 b.2 = Vn b.1 b.2
  /-- `R_{n+1} ≥ 50`, a hypothesis of `lem:old-tests` on the numbers (`OldTestsNumbers.fifty_le_R`).
  The proof uses it twice: "since `M ≥ 8 M₂` and `R_{n+1} ≥ 8`" in "The place of `𝒪`"
  (`eight_le_R`), and in "The comparison with the cube" (`eq:deviation-cube`): "As there [the
  proof of `lem:old-tests`(iii)], a bond `b` of `(□'^{∼2})^*` has its ends at a weighted distance of
  at least `M₂ R_{n+1}` from the ends of the bonds of the set `S`", the distance
  `2 M₂ R_{n+1} - 20 M_c - 3 ≥ M₂ R_{n+1}` of that proof, which reads `R_{n+1} ≥ 50`
  (`isDeep_cubeSeq_of_mem_deviationBonds`).  `R_{n+1}` is not a number of the lemma: the Core takes
  it large with `γ` small (`R_{n+1} ≥ (log ĝ_{n+1}^{-2})^r`), and it is a hypothesis on the cube
  system here, as `R_j ≥ 7` in `lem:plaquette-test-action`. -/
  fifty_le_R : 50 ≤ C.R (n + 1)
  /-- The block-size condition `27 M ≥ r₁(½, δ₂)` of `eq:summation`, contained in
  `def:block-size` (the Core's `M ≥ M_*`), which the step "the plaquettes outside `N`" uses. -/
  summationR1_le : summationR1 C.L (1 / 2) Q.δ₂ ≤ 27 * (C.M : ℝ)
  /-- The condition on `γ` of `eq:deviation-cube`: `4 K₃ C_c C_s B₃ ε'' e^{-½ δ₂ M₂ R_{n+1}} ≤ ϑ_n`.
  -/
  cube_le : Q.K₃ * Q.ρ (K.B₃ * deviationEps L K.B₃ a) ((C.M₂ * C.R (n + 1) : ℕ) : ℝ) ≤
    (H.ϑ n).toReal
  /-- The condition on `γ` of the coordinates: `4 ε_n ≤ 100 L² B₃ ε''`. -/
  four_mul_ε_le : 4 * (H.ε n).toReal ≤ 100 * (L : ℝ) ^ 2 * K.B₃ * deviationEps L K.B₃ a

variable {H ℓ hk} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ} {Q : LocalisedBackgroundConstants} {a : ℝ} {P Q' : Finset (C.s (n + 1) hk).Idx}
  {c : (C.s (n + 1) hk).Idx} {Vn : GField G (C.cellNum n)}
  {D : DomainSeq C.toScales C.eM C.eM_le_mT 27} {V' : Data G C.toScales}
  {U' : SupportField G (univ : Finset (Site C.size))}

variable (K) in
/-- **The sequence `𝒮` of the cube** (Core, the proof of `lem:deviation-test-action`): the sequence
`Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` with the block size and the separation of the labels, which fits the numbers
of `thm:minimiser`. -/
structure IsDeviationSeq (D 𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27)
    (c : (C.s (n + 1) hk).Idx) : Prop where
  /-- `𝒮_j = Σ_j` for `j ≤ n`. -/
  Ω_eq : ∀ j ≤ n, 𝒮.Ω j = D.Ω j
  /-- `𝒮_{n+1} = 𝒪`. -/
  Ω_succ : 𝒮.Ω (n + 1) = deviationDomain hk c
  /-- `𝒮` has no domain above `𝒪`. -/
  Ω_succ_succ : 𝒮.Ω (n + 2) = ∅
  /-- `𝒮` fits the numbers of `thm:minimiser`. -/
  fits : K.Fits 𝒮

namespace DeviationTestSetting

variable (hS : H.DeviationTestSetting ℓ K hr hG eMc Q a P Q' c Vn D V' U')
include hS

/-- `R_{n+1} ≥ 8` (Core, the proof of `lem:deviation-test-action`, "The place of `𝒪`": "since
`M ≥ 8 M₂` and `R_{n+1} ≥ 8`"), by which `𝒪` lies within `⅝ M R_{n+1} a_{n+1}` of `□'` and
`dist(Σ_nᶜ, 𝒪) > 27 M a_n`: from `R_{n+1} ≥ 50` (`fifty_le_R`). -/
theorem eight_le_R : 8 ≤ C.R (n + 1) := by
  have := hS.fifty_le_R
  omega

/-- **The place of `𝒪` and the sequence of the cube** (Core, the proof of
`lem:deviation-test-action`, the first two steps): `𝒪` lies in `H`, outside `Ω_{n+1}` and in
`D₂`, at least four layers of cubes of `𝗋_{n+1}` from `Z_n`; and `Σ_1 ⊃ ⋯ ⊃ Σ_n ⊃ 𝒪` is a
sequence of domains with the block size `M` and the separation of the labels. -/
theorem exists_isDeviationSeq :
    ∃ 𝒮 : DomainSeq C.toScales C.eM C.eM_le_mT 27, IsDeviationSeq K D 𝒮 c := by
  have hX := hS.hull_subset n le_rfl
  refine ⟨D.truncateSucc n (deviationDomain hk c) hk (isUnion_unionSites _)
    ((deviationDomain_subset_deviationHull hk c).trans hX)
    (fun _ ↦ distGE_compl_deviationDomain hk c hX hS.eight_le_R), ?_⟩
  exact
    { Ω_eq := fun _ hj ↦ DomainSeq.truncateSucc_Ω_of_le hj
      Ω_succ := DomainSeq.truncateSucc_Ω_succ
      Ω_succ_succ := DomainSeq.truncateSucc_Ω_of_lt (by omega)
      fits := ⟨hS.fits.L_eq, hS.fits.eM₁_le, hS.fits.R₂_mul_le, hS.fits.ten_mul_lt⟩ }

/-- **`𝖯_𝒪 ⊂ 𝖯_N`** (Core, the proof of `lem:deviation-test-action`, "Conclusion"): the points of
`T^{(n+1)}` in `𝒪` lie in `𝖯¹ \ Ω_{n+1}` (the place of `𝒪`), and in `N` for every `ρ > 0`, at the
weighted distance zero from an end of a bond of `𝖻(𝒪)`. -/
theorem cubeGaugePoints_subset {ρ : ℝ} (hρ : 0 < ρ) :
    cubeGaugePoints hk c ⊆ gaugePointsIn ℓ hk P Q'
      (D.deviationNbhd n hk.le (C.bondsMeeting n hk.le (deviationDomain hk c)) ρ) := by
  intro y hy
  set x := (C.cells (n + 1) hk).centre y
  have hO : x ∈ deviationDomain hk c := (mem_filter.1 hy).2
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,
    deviationDomain_subset_D₂ (hS.subset_D₃ hS.mem) hO⟩,
    disjoint_left.1 (disjoint_deviationDomain_newΩ hS.mem) hO⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
  -- the cell of `x` of the layer `n` lies in `Σ_n`, at the weighted distance `0` from the first end
  -- of a bond of `𝖻(𝒪)` which starts there
  have hxD := hS.hull_subset n le_rfl (deviationDomain_subset_deviationHull hk c hO)
  have hO' : ((C.cells n hk.le).IsUnion (deviationDomain hk c)) :=
    (isUnion_unionSites _).of_dvd (C.cells_side_dvd_pi_succ hk)
  refine ⟨n, le_rfl, ((D.isUnion_cells hk.le).mem_iff_centre x).1 hxD,
    fun h ↦ absurd h (lt_irrefl n), (0, (C.cells n hk.le).cubeOf x),
    Scales.mem_bondsMeeting.2 (Or.inl ((hO'.mem_iff_centre x).1 hO)), ?_⟩
  rwa [DomainSeq.siteDist_self]

end DeviationTestSetting

end HistoryTests

end WilsonLoop

end CoreLean
