module

public import CoreLean.WilsonLoop.Proof.TailToSum

/-!
# The comparison regions of a group — [WL] `eq:insertion-deviation`, `def:dressed-loop`(ii)

The bound of each insertion of the deviation species of a dressed loop ([WL] `eq:per-insertion`)
refers to a region of the background, its *comparison region*, and the tail clause
(`eq:tail-clause`) sorts the groups by how far that region reaches from a traversal of a later
step.  This file defines these quantities for a group `W` made at a step `j`, on the grid `π_j` of
side `M L^j`, whose traversals have `s = L^j = side / M` fine bonds (`InsertionGroup.traversals`),
with the radii `R_t = R₀ (t + 1)` in the units of the scale (`R₀ = C_box M`):

* `reachIndex`: `t_𝔫(W)`, the least `t ≥ 1` for which the domain `X_W` lies in the ball of
  radius `R_t` about the traversal `𝔫` of the step `j`;
* `comparisonRegion`: the ball of radius `R_{t_𝔫(W)+1}` about `𝔫`;
* `insertionDeviation`: `Dev_𝔫(W; U) = ℓ_W L^{2j} max_p |U(∂p) - 1|` over the plaquettes of the
  comparison region, with `ℓ_W = #_j(X_W)` (`eq:insertion-deviation`);
* `stepReachIndex`: `t^{(k)}_𝔫(W)`, for a traversal `𝔫` of a later step `k` (of `s'` fine
  bonds), the least `t ≥ 1` for which the comparison regions at the traversals of the step `j`
  which lie in `𝔫` (`TraversalLiesIn`) lie within the distance `R_t` of `𝔫` in the units of the
  scale `k`;
* `extentRadius`, `extent`: `ext(W)`, the least `R ≥ 0` such that `X_W` and the comparison regions
  at all the traversals of the intervals lie in the ball of radius `R M` about each traversal;
* `Embeds`: the group has one interval, and its comparison regions are boxes of side less than the
  smallest period `N^{(j)}_min` of the torus.

## Main statements

* `InsertionGroup.reachIndex_spec`, `InsertionGroup.stepReachIndex_spec`,
  `InsertionGroup.extentRadius_spec`: the least numbers have their defining properties.
* `InsertionGroup.unionSites_domain_subset_comparisonRegion`: `X_W` lies in each comparison region.
* `InsertionGroup.dependenceSet_subset_comparisonRegion`: so does its dependence set.
* `InsertionGroup.exists_stepReachIndex_le`: **[WL] `prop:carried-real`(ii)**, "a group `W` of
  the sum has a traversal `𝔫 ⊂ 𝔫'` of the step `k` in its interval … and
  `t^{(k)}_𝔫(W) ≥ t^{(k+1)}_{𝔫'}(W)`", the form of the remark of [WL] `def:dressed-loop`(ii)
  which that proof uses (see the implementation notes).

## Implementation notes

* **Units.**  All the sets are sets of fine sites; a radius `R` in the units of a scale whose
  traversals have `s` fine bonds is the fine radius `R s`.
* **Least numbers** are infima (`sInf`) of sets of natural numbers; the sets are nonempty on the
  torus, which the specifications prove from `siteNbhd_eq_univ`.
* **The extent** is the real number `ρ / (M s)` for the least fine radius `ρ`: the fine
  `ℓ^∞`-distances are integers, so that the least real radius is attained at a fine radius.
* **The reach at a later step.**  [WL] `def:dressed-loop`(ii) remarks that
  `t^{(k+1)}_{𝔫'}(W) ≤ t^{(k)}_𝔫(W)` for every `𝔫 ⊂ 𝔫'`.  The comparison regions which
  `t^{(k+1)}_{𝔫'}` controls are those at the traversals of the step `j` in any of the `L`
  traversals of the step `k` in `𝔫'`, of which `t^{(k)}_𝔫` controls only those in `𝔫`.  For the
  arbitrary lists of bonds of this file the per-`𝔫` form is false; for [WL]'s lattice paths it is
  neither proved nor refuted here.  The statement proved, `exists_stepReachIndex_le`, is the
  existential form, which is exactly what [WL] `prop:carried-real`(ii) states and uses.

## References

* [WL] `def:dressed-loop`(ii), `eq:insertion-deviation`, `eq:per-insertion`, `eq:tail-clause`,
  `prop:carried-real`.
-/

@[expose] public section

open Finset CoreLean.Blocks

noncomputable section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} [NeZero n]

/-- **The neighbourhood of a nonempty set of radius at least `n / 2` is the torus**: the box of
that radius about any site is the torus (`siteBox_eq_univ`).  (It belongs beside `siteNbhd_mono`
in `Core/SiteNeighbourhood.lean`, whose importers have large downstream closures.) -/
theorem siteNbhd_eq_univ {S : Finset (Site n)} (hS : S.Nonempty) {ρ : ℕ} (hρ : n / 2 ≤ ρ) :
    siteNbhd S ρ = univ := by
  obtain ⟨y, hy⟩ := hS
  exact eq_univ_of_forall fun x ↦ mem_biUnion.2 ⟨y, hy, siteBox_eq_univ y hρ ▸ mem_univ x⟩

omit [NeZero n] in
/-- On a torus of `n` sites per side, a fine radius `R (t + 1) s` with `t ≥ n` reaches across. -/
theorem half_le_radius {R s t : ℕ} (hR : 0 < R * s) (ht : n ≤ t) : n / 2 ≤ R * (t + 1) * s := by
  nlinarith [Nat.div_le_self n 2]

namespace InsertionGroup

variable {g : CubeGrid n} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond n)}
  (W : InsertionGroup g γ) (M R₀ : ℕ)

/-- **The reach of a group at a traversal of its step** ([WL] `def:dressed-loop`(ii)):
`t_𝔫(W)`, the least `t ≥ 1` for which the domain `X_W` lies in the ball of radius
`R_t = R₀ (t + 1)` (in the units of the scale, `side / M` fine bonds) about the traversal `𝔫`. -/
def reachIndex (𝔫 : κ × ℕ) : ℕ :=
  sInf {t | 1 ≤ t ∧ g.unionSites W.domain ⊆
    siteNbhd (traversalSites γ (g.side / M) 𝔫) (R₀ * (t + 1) * (g.side / M))}

/-- **The comparison region of a group at a traversal of its step** ([WL] `def:dressed-loop`(ii)):
the ball `B_∞(𝔫, R_{t_𝔫(W)+1})` about the traversal. -/
def comparisonRegion (𝔫 : κ × ℕ) : Finset (Site n) :=
  siteNbhd (traversalSites γ (g.side / M) 𝔫) (R₀ * (W.reachIndex M R₀ 𝔫 + 2) * (g.side / M))

variable {G : GaugeGroup N}

/-- **The deviation of the background at a group** ([WL] `eq:insertion-deviation`):
`Dev_𝔫(W; U) = ℓ_W L^{2j} max_p |U(∂p) - 1|`, the maximum over the plaquettes of the comparison
region of `W` at `𝔫`, with the number `ℓ_W = #_j(X_W)` of the cubes of the domain and
`L^j = side / M`. -/
def insertionDeviation (𝔫 : κ × ℕ) (U : GField G n) : ℝ :=
  W.domain.card * ((g.side / M : ℕ) : ℝ) ^ 2 *
    maxPlaqDev U (plaquettesMeeting (W.comparisonRegion M R₀ 𝔫))

theorem insertionDeviation_nonneg (𝔫 : κ × ℕ) (U : GField G n) :
    0 ≤ W.insertionDeviation M R₀ 𝔫 U :=
  mul_nonneg (by positivity) (maxPlaqDev_nonneg _ _)

/-- **The reach of a group at a traversal of a later step** ([WL] `def:dressed-loop`(ii)):
`t^{(k)}_𝔫(W)`, the least `t ≥ 1` for which the comparison regions of `W` at the traversals of its
step which lie in the traversal `𝔫` (of `s'` fine bonds) lie within the distance
`R_t = R₀ (t + 1)` of `𝔫` in the units of the later scale. -/
def stepReachIndex (s' : ℕ) (𝔫 : κ × ℕ) : ℕ :=
  sInf {t | 1 ≤ t ∧ ∀ 𝔪 ∈ W.traversals M, TraversalLiesIn (g.side / M) s' 𝔪 𝔫 →
    W.comparisonRegion M R₀ 𝔪 ⊆ siteNbhd (traversalSites γ s' 𝔫) (R₀ * (t + 1) * s')}

/-- **The fine radius of the extent of a group**: the least `ρ` such that the domain `X_W` and the
comparison regions of `W` at all the traversals of its intervals lie in the fine ball of radius
`ρ` about each of these traversals. -/
def extentRadius : ℕ :=
  sInf {ρ | ∀ 𝔫 ∈ W.traversals M, g.unionSites W.domain ∪
    (W.traversals M).biUnion (W.comparisonRegion M R₀) ⊆
      siteNbhd (traversalSites γ (g.side / M) 𝔫) ρ}

/-- **The extent of a group** `ext(W)` ([WL] `def:dressed-loop`(ii)): the least `R ≥ 0` such that
`X_W` and the comparison regions of `W` at all the traversals of its intervals lie in the ball of
radius `R M` about each of these traversals, in the units of the scale of `W`. -/
def extent : ℝ := W.extentRadius M R₀ / (M * (g.side / M) : ℕ)

theorem extent_nonneg : 0 ≤ W.extent M R₀ := by
  unfold extent; positivity

/-- **A group embeds in the torus** ([WL] `def:dressed-loop`(ii)): it has one interval, and each
of its comparison regions, a box of side `2 R_{t_𝔫(W)+1} + 1` in the units of its scale, has a
side less than the smallest period `N_min` of the torus in these units. -/
def Embeds (Nmin : ℕ) : Prop :=
  ¬W.IsCross ∧ ∀ 𝔫 ∈ W.traversals M, 2 * (R₀ * (W.reachIndex M R₀ 𝔫 + 2)) + 1 < Nmin

/-! ### The specifications of the least numbers -/

variable {W M R₀}

/-- **The reach of a group** at a traversal of its step in an interval: `t_𝔫(W) ≥ 1`, and `X_W`
lies within `R_{t_𝔫(W)}` of the traversal, for `R₀ (side / M) > 0`. -/
theorem reachIndex_spec {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversals M) (hR : 0 < R₀ * (g.side / M)) :
    1 ≤ W.reachIndex M R₀ 𝔫 ∧ g.unionSites W.domain ⊆
      siteNbhd (traversalSites γ (g.side / M) 𝔫) (R₀ * (W.reachIndex M R₀ 𝔫 + 1) * (g.side / M)) :=
  Nat.sInf_mem (s := {t | 1 ≤ t ∧ g.unionSites W.domain ⊆
      siteNbhd (traversalSites γ (g.side / M) 𝔫) (R₀ * (t + 1) * (g.side / M))})
    ⟨n + 1, by omega, by
      rw [siteNbhd_eq_univ (traversalSites_nonempty_of_mem_traversalsAt h𝔫)
        (half_le_radius hR (Nat.le_succ n))]
      exact subset_univ _⟩

/-- **The domain lies in each comparison region**, at the traversals of the step in an interval. -/
theorem unionSites_domain_subset_comparisonRegion {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversals M)
    (hR : 0 < R₀ * (g.side / M)) : g.unionSites W.domain ⊆ W.comparisonRegion M R₀ 𝔫 :=
  (reachIndex_spec h𝔫 hR).2.trans (siteNbhd_mono le_rfl (by gcongr; omega))

/-- **The dependence set lies in each comparison region** ([WL] `lem:cube-set-sizes`(i): "the
comparison region at that traversal already contains the whole dependence set",
`R_{t+1} - R_t ≥ 8 M L^{-j}`): the `ρ`-neighbourhood of the domain lies in the comparison region at
a traversal of the step in an interval, if `ρ ≤ R₀ (side / M)`. -/
theorem dependenceSet_subset_comparisonRegion {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversals M)
    (hR : 0 < R₀ * (g.side / M)) {ρ : ℕ} (hρ : ρ ≤ R₀ * (g.side / M)) :
    W.dependenceSet ρ ⊆ W.comparisonRegion M R₀ 𝔫 := by
  refine (siteNbhd_mono (reachIndex_spec h𝔫 hR).2 le_rfl).trans
    ((siteNbhd_siteNbhd_subset _ _ _).trans (siteNbhd_mono le_rfl ?_))
  calc R₀ * (W.reachIndex M R₀ 𝔫 + 1) * (g.side / M) + ρ
      ≤ R₀ * (W.reachIndex M R₀ 𝔫 + 1) * (g.side / M) + R₀ * (g.side / M) := by omega
    _ = R₀ * (W.reachIndex M R₀ 𝔫 + 2) * (g.side / M) := by ring

/-- **The reach of a group at a later step**: if the traversal `𝔫` of the later step has sites and
`R₀ s' > 0`, then `t^{(k)}_𝔫(W) ≥ 1` and the comparison regions of `W` at the traversals of its
step which lie in `𝔫` lie within the distance `R_{t^{(k)}_𝔫(W)}` of `𝔫`. -/
theorem stepReachIndex_spec {s' : ℕ} {𝔫 : κ × ℕ} (h𝔫 : (traversalSites γ s' 𝔫).Nonempty)
    (hR : 0 < R₀ * s') :
    1 ≤ W.stepReachIndex M R₀ s' 𝔫 ∧ ∀ 𝔪 ∈ W.traversals M,
      TraversalLiesIn (g.side / M) s' 𝔪 𝔫 → W.comparisonRegion M R₀ 𝔪 ⊆
        siteNbhd (traversalSites γ s' 𝔫) (R₀ * (W.stepReachIndex M R₀ s' 𝔫 + 1) * s') :=
  Nat.sInf_mem (s := {t | 1 ≤ t ∧ ∀ 𝔪 ∈ W.traversals M,
      TraversalLiesIn (g.side / M) s' 𝔪 𝔫 → W.comparisonRegion M R₀ 𝔪 ⊆
        siteNbhd (traversalSites γ s' 𝔫) (R₀ * (t + 1) * s')})
    ⟨n + 1, by omega, fun 𝔪 _ _ ↦ by
      rw [siteNbhd_eq_univ h𝔫 (half_le_radius hR (Nat.le_succ n))]
      exact subset_univ _⟩

/-- **The extent radius**: `X_W` and the comparison regions of `W` at the traversals of its
intervals lie within the fine distance `extentRadius` of each of these traversals. -/
theorem extentRadius_spec {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversals M) :
    g.unionSites W.domain ∪ (W.traversals M).biUnion (W.comparisonRegion M R₀) ⊆
      siteNbhd (traversalSites γ (g.side / M) 𝔫) (W.extentRadius M R₀) :=
  Nat.sInf_mem (s := {ρ | ∀ 𝔫 ∈ W.traversals M, g.unionSites W.domain ∪
      (W.traversals M).biUnion (W.comparisonRegion M R₀) ⊆
        siteNbhd (traversalSites γ (g.side / M) 𝔫) ρ})
    ⟨n / 2, fun 𝔫 (h𝔫 : 𝔫 ∈ W.traversals M) ↦ by
      rw [siteNbhd_eq_univ (traversalSites_nonempty_of_mem_traversalsAt h𝔫) le_rfl]
      exact subset_univ _⟩ 𝔫 h𝔫

/-- **The reach decreases from a step to the next** ([WL] `prop:carried-real`(ii): "a group `W` of
the sum has a traversal `𝔫 ⊂ 𝔫'` of the step `k` in its interval … and
`t^{(k)}_𝔫(W) ≥ t^{(k+1)}_{𝔫'}(W)`"): for traversals of `s'` and `s''` fine bonds with
`s ∣ s' ∣ s''` (`s = side / M` the scale of `W`), a traversal `𝔫'` of the later step in an
interval of `W` contains a traversal `𝔫` of the step `s'` in an interval of `W` with
`t_{𝔫'}(W) ≤ t_𝔫(W)`.  The remark of [WL] `def:dressed-loop`(ii) claims this for every `𝔫 ⊂ 𝔫'`,
which is false for arbitrary lists of bonds and not proved here for lattice paths (see the module
docstring). -/
theorem exists_stepReachIndex_le {s' s'' : ℕ} (hss' : g.side / M ∣ s') (hs's'' : s' ∣ s'')
    (hs'' : 0 < s'') (hR : 0 < R₀) {𝔫' : κ × ℕ} (h𝔫' : 𝔫' ∈ W.traversalsAt s'') :
    ∃ 𝔫 ∈ W.traversalsAt s', TraversalLiesIn s' s'' 𝔫 𝔫' ∧
      W.stepReachIndex M R₀ s'' 𝔫' ≤ W.stepReachIndex M R₀ s' 𝔫 := by
  have hs' : 0 < s' := Nat.pos_of_dvd_of_pos hs's'' hs''
  have hs : 0 < g.side / M := Nat.pos_of_dvd_of_pos hss' hs'
  have hne : ((W.traversalsAt s').filter (TraversalLiesIn s' s'' · 𝔫')).Nonempty := by
    obtain ⟨𝔫, h𝔫, h⟩ := W.exists_mem_traversalsAt_liesIn hs' hs's'' h𝔫'
    exact ⟨𝔫, mem_filter.2 ⟨h𝔫, h⟩⟩
  obtain ⟨𝔫, h𝔫f, hmax⟩ := exists_max_image _ (W.stepReachIndex M R₀ s') hne
  obtain ⟨h𝔫, h𝔫𝔫'⟩ := mem_filter.1 h𝔫f
  refine ⟨𝔫, h𝔫, h𝔫𝔫', Nat.sInf_le ⟨(stepReachIndex_spec
    (traversalSites_nonempty_of_mem_traversalsAt h𝔫) (Nat.mul_pos hR hs')).1, fun 𝔪 h𝔪 h ↦ ?_⟩⟩
  set 𝔫₂ : κ × ℕ := (𝔪.1, 𝔪.2 * (g.side / M) / s')
  have h₂ : TraversalLiesIn (g.side / M) s' 𝔪 𝔫₂ := ⟨rfl, rfl⟩
  have h₂' : TraversalLiesIn s' s'' 𝔫₂ 𝔫' := by
    have h₃ : TraversalLiesIn s' s'' 𝔫₂ (𝔫₂.1, 𝔫₂.2 * s' / s'') := ⟨rfl, rfl⟩
    rwa [← (h₂.trans hs hss' hs's'' h₃).eq_right h]
  have hm₂ := W.mem_traversalsAt_of_liesIn hs hss' h𝔪 h₂
  refine ((stepReachIndex_spec (traversalSites_nonempty_of_mem_traversalsAt hm₂)
    (Nat.mul_pos hR hs')).2 𝔪 h𝔪 h₂).trans (siteNbhd_mono
      (traversalSites_subset_of_liesIn γ hs' hs's'' h₂') ?_)
  have := hmax 𝔫₂ (mem_filter.2 ⟨hm₂, h₂'⟩)
  have := Nat.le_of_dvd hs'' hs's''
  gcongr

end InsertionGroup

end CoreLean.WilsonLoop
