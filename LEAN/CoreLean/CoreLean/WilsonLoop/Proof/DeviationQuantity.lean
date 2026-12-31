module

public import CoreLean.WilsonLoop.Core.InsertionGroups
public import CoreLean.WilsonLoop.Proof.EnsembleDistance
public import CoreLean.WilsonLoop.Proof.PlaquetteTest
public import Mathlib.Algebra.Order.Floor.Div

/-!
# The quantities of the insertion bound — [WL] `eq:deviation-quantity`, `eq:tail-weights`,
`eq:marks`

The bound `eq:insertion-bound` of the insertions of a dressed loop ([WL] `def:dressed-loop`(ii))
is stated at a traversal `𝔫` of the step `k`, a run of `L^k` consecutive fine bonds of a loop,
with four quantities of the background `U_k` and of the label of the term:

* the *deviation* `δ*_𝔫(U) = L^{2k} Σ_{t ≥ 1} w_t max{|U(∂p) - 1| : p ∈ 𝒫_t(𝔫)}`
  (`eq:deviation-quantity`), with the tail weights `w_t = (t + 1)³ e^{-η_w t}` (`eq:tail-weights`)
  and the fine plaquettes `𝒫_t(𝔫)` of `Ω_k` within the distance `C_box M (t + 1)` of `𝔫` in the
  units of the scale `k`;
* the decay `e^{-c_att d_k(𝔫)/M}` in the distance `d_k(𝔫)` from `𝔫` to the large-field
  region `Z_k`, which is `0` if there is none;
* the marks `𝔪_k(𝔫) = Σ_Δ 𝔪̂_Δ e^{-c'_* dist(Δ, 𝔫)/M}` (`eq:marks`), the sum over the cubes of
  `π_k` in the collar of `2q` layers about `Λ_k^c = Z_k`, the complement included.

## Main definitions

* `CoreLean.WilsonLoop.boxConstant`: `C_box = 2916` ([WL] `app:constants`).
* `CoreLean.WilsonLoop.tailWeight`: `w_t`.
* `CoreLean.WilsonLoop.traversalSites`: the fine sites of a traversal of a step.
* `CoreLean.WilsonLoop.InsertionGroup.traversalsAt`: the traversals of a step which meet the
  intervals of a group (`𝔫 ∈ W`).
* `CoreLean.WilsonLoop.TraversalLiesIn`: a traversal lies in a traversal of a later step.
* `CoreLean.WilsonLoop.plaquettesMeeting`: the plaquettes of a set, those which meet it.
* `CoreLean.WilsonLoop.maxPlaqDev`, `CoreLean.WilsonLoop.nearPlaquettes`,
  `CoreLean.WilsonLoop.deviationQuantity`: `max_p |U(∂p) - 1|`, `𝒫_t(𝔫)` and `δ*_𝔫(U)`.
* `CoreLean.WilsonLoop.expDecay`, `CoreLean.WilsonLoop.setDist`: `e^{-r d}` at a distance in `ℕ∞`
  (`0` at `⊤`), and the fine `ℓ^∞`-distance between two sets of sites.
* `CoreLean.WilsonLoop.Ensemble.loopDist`: the least distance between two loops of an ensemble.
* `CoreLean.WilsonLoop.stepRange`, `CoreLean.WilsonLoop.cubeRange`: the range
  `𝗊 = ⌈(r_m + R_K + 1)/M⌉` of a step and its bound `⌊R/8⌋ + 1` by the cube size.
* `CoreLean.WilsonLoop.collarCubes`, `CoreLean.WilsonLoop.markSum`: the cubes of the collar and
  `𝔪_k(𝔫)`.

## Main statements

* `summable_tailWeight`, `deviationQuantity_nonneg`, `summable_deviationTerm`: the tail weights
  are summable for `η_w > 0`, so that `δ*` is a convergent sum of nonnegative terms.
* `stepRange_le_cubeRange`: `𝗊_j ≤ ⌊R_j/8⌋ + 1` ([WL] `lem:regions`(iii)).

## Implementation notes

* **Traversals.**  A traversal of the step `k` of the loop `c` is `(c, m)`: the fine bonds of the
  path `γ_c` at the positions `p` with `⌊p / L^k⌋ = m` (the loops of the ensembles are read from a
  vertex of every lattice they are carried through), as for `InsertionGroup.traversals`.
* **Distances** are fine `ℓ^∞`-distances (`dinf`), divided by `L^k` to be in the units of the
  scale `k`.  The plaquettes of a set are those which meet it ([WL] `app:conventions`: "the bonds
  and the plaquettes of a set are those which intersect it"), and a plaquette is within a distance
  of `𝔫` if one of its corners is (`nearPlaquettes`).
* **Norms.**  `|U(∂p) - 1|` is the Hilbert–Schmidt norm of the plaquette test (`plaqDev`).

## References

* [WL] `def:dressed-loop`(ii), `eq:deviation-quantity`, `eq:tail-weights`, `eq:marks`,
  `lem:regions`(iii), `app:constants`.
-/

@[expose] public section

open Finset CoreLean.Blocks

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The tail weights -/

/-- **The box constant** `C_box = 2916` ([WL] `app:constants`), the radius `R_t = C_box M (t + 1)`
of the boxes of the deviation, in the units of a scale. -/
def boxConstant : ℕ := 2916

/-- **The tail weight** `w_t = (t + 1)³ e^{-η t}` ([WL] `eq:tail-weights`). -/
def tailWeight (η : ℝ) (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ 3 * Real.exp (-(η * t))

theorem tailWeight_nonneg (η : ℝ) (t : ℕ) : 0 ≤ tailWeight η t := by
  unfold tailWeight; positivity

/-- **The tail weights are summable** for a positive rate. -/
theorem summable_tailWeight {η : ℝ} (hη : 0 < η) : Summable (tailWeight η) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 3 hη).mul_left (Real.exp η)
  rw [← summable_nat_add_iff 1] at h
  refine h.congr fun t ↦ ?_
  simp only [tailWeight, Nat.cast_add, Nat.cast_one]
  rw [mul_left_comm, ← Real.exp_add]
  ring_nf

/-! ### Traversals -/

variable {N n : ℕ}

/-- **The fine sites of a traversal** `𝔫 = (c, m)` of a step whose traversals have `s` fine bonds:
the ends of the bonds of `γ_c` at the positions `p` with `⌊p / s⌋ = m`. -/
def traversalSites {κ : Type*} (γ : κ → List (Bond n)) (s : ℕ) (𝔫 : κ × ℕ) : Finset (Site n) :=
  (univ.filter fun p : Fin (γ 𝔫.1).length ↦ p.1 / s = 𝔫.2).biUnion fun p ↦
    {((γ 𝔫.1).get p).site, ((γ 𝔫.1).get p).plus}

/-- **The traversals of a step which meet a group** (`𝔫 ∈ W` in [WL] `eq:insertion-bound`): the
traversals `(c, ⌊p / s⌋)` of the positions `p` of the intervals of `W`, for traversals of `s` fine
bonds.  `InsertionGroup.traversals M` is the case `s = side / M` of the step of the group. -/
def InsertionGroup.traversalsAt {g : CubeGrid n} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond n)} (W : InsertionGroup g γ) (s : ℕ) : Finset (κ × ℕ) :=
  W.places.image fun p ↦ (p.1, p.2 / s)

theorem InsertionGroup.traversals_eq_traversalsAt {g : CubeGrid n} {κ : Type*} [DecidableEq κ]
    {γ : κ → List (Bond n)} (W : InsertionGroup g γ) (M : ℕ) :
    W.traversals M = W.traversalsAt (g.side / M) :=
  rfl

/-- A traversal which contains a position of a loop has a site. -/
theorem traversalSites_nonempty {κ : Type*} {γ : κ → List (Bond n)} {s : ℕ} {c : κ}
    (p : Fin (γ c).length) : (traversalSites γ s (c, p.1 / s)).Nonempty :=
  ⟨((γ c).get p).site, mem_biUnion.2 ⟨p, by simp, by simp⟩⟩

/-- A traversal which meets a group has a site. -/
theorem InsertionGroup.traversalSites_nonempty_of_mem_traversalsAt {g : CubeGrid n} {κ : Type*}
    [DecidableEq κ] {γ : κ → List (Bond n)} {W : InsertionGroup g γ} {s : ℕ} {𝔫 : κ × ℕ}
    (h𝔫 : 𝔫 ∈ W.traversalsAt s) : (traversalSites γ s 𝔫).Nonempty := by
  obtain ⟨p, -, rfl⟩ := mem_image.1 h𝔫
  exact traversalSites_nonempty p.2

/-- **A traversal lies in a traversal of a later step** ([WL] `def:dressed-loop`(ii), "the
traversals of the step `j` contained in `𝔫`"): the traversal `𝔪 = (c, m)` of `s` fine bonds lies in
the traversal `𝔫 = (c', m')` of `s'` fine bonds if `c = c'` and `⌊m s / s'⌋ = m'`; for `s ∣ s'` its
bonds are then bonds of `𝔫` (`traversalSites_subset_of_liesIn`). -/
def TraversalLiesIn {κ : Type*} (s s' : ℕ) (𝔪 𝔫 : κ × ℕ) : Prop :=
  𝔪.1 = 𝔫.1 ∧ 𝔪.2 * s / s' = 𝔫.2

instance {κ : Type*} [DecidableEq κ] (s s' : ℕ) (𝔪 𝔫 : κ × ℕ) :
    Decidable (TraversalLiesIn s s' 𝔪 𝔫) :=
  inferInstanceAs (Decidable (_ ∧ _))

namespace TraversalLiesIn

variable {κ : Type*} {s s' s'' : ℕ} {𝔪 𝔫 𝔬 : κ × ℕ}

/-- A traversal lies in itself. -/
theorem refl (hs : 0 < s) (𝔪 : κ × ℕ) : TraversalLiesIn s s 𝔪 𝔪 :=
  ⟨rfl, Nat.mul_div_cancel _ hs⟩

/-- A traversal lies in the traversal of a later step which contains its positions. -/
theorem mk (hs : 0 < s) (hss' : s ∣ s') (c : κ) (p : ℕ) :
    TraversalLiesIn s s' (c, p / s) (c, p / s') := by
  obtain ⟨r, rfl⟩ := hss'
  refine ⟨rfl, ?_⟩
  simp only
  rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hs, Nat.div_div_eq_div_mul]

theorem trans (hs : 0 < s) (hss' : s ∣ s') (hs's'' : s' ∣ s'') (h : TraversalLiesIn s s' 𝔪 𝔫)
    (h' : TraversalLiesIn s' s'' 𝔫 𝔬) : TraversalLiesIn s s'' 𝔪 𝔬 := by
  obtain ⟨a, rfl⟩ := hss'
  obtain ⟨b, rfl⟩ := hs's''
  refine ⟨h.1.trans h'.1, ?_⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [← h'.2]
  rw [← h'.2, ← h.2]
  calc 𝔪.2 * s / (s * a * b) = 𝔪.2 / (a * b) := by
        rw [mul_comm 𝔪.2 s, mul_assoc, Nat.mul_div_mul_left _ _ hs]
    _ = 𝔪.2 / a / b := (Nat.div_div_eq_div_mul _ _ _).symm
    _ = 𝔪.2 * s / (s * a) * (s * a) / (s * a * b) := by
        rw [mul_comm 𝔪.2 s, Nat.mul_div_mul_left _ _ hs, mul_comm (𝔪.2 / a),
          Nat.mul_div_mul_left _ _ (Nat.mul_pos hs ha)]

/-- A traversal lies in one traversal of a later step: the one of `⌊m s / s'⌋`. -/
theorem eq_mk (h : TraversalLiesIn s s' 𝔪 𝔫) : 𝔫 = (𝔪.1, 𝔪.2 * s / s') :=
  Prod.ext h.1.symm h.2.symm

theorem eq_right (h : TraversalLiesIn s s' 𝔪 𝔫) (h' : TraversalLiesIn s s' 𝔪 𝔬) : 𝔫 = 𝔬 :=
  h.eq_mk.trans h'.eq_mk.symm

end TraversalLiesIn

/-- **A traversal which lies in another has its sites among those of the other**, for `s ∣ s'`. -/
theorem traversalSites_subset_of_liesIn {κ : Type*} (γ : κ → List (Bond n)) {s s' : ℕ}
    (hs : 0 < s) (hss' : s ∣ s') {𝔪 𝔫 : κ × ℕ} (h : TraversalLiesIn s s' 𝔪 𝔫) :
    traversalSites γ s 𝔪 ⊆ traversalSites γ s' 𝔫 := by
  obtain ⟨c, m⟩ := 𝔪
  obtain ⟨c', m'⟩ := 𝔫
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  subst h1 h2
  intro x hx
  simp only [traversalSites, mem_biUnion, mem_filter, mem_univ, true_and] at hx ⊢
  obtain ⟨p, hp, hx⟩ := hx
  refine ⟨p, ?_, hx⟩
  rw [← hp]
  exact ((TraversalLiesIn.mk hs hss' c p.1).2).symm

/-- **A traversal of a later step which meets a group contains a traversal of the step of the
group which meets it**: for `s ∣ s'`, if `𝔫` (of `s'` fine bonds) meets `W`, a traversal of `s`
fine bonds which meets `W` lies in `𝔫`. -/
theorem InsertionGroup.exists_mem_traversalsAt_liesIn {g : CubeGrid n} {κ : Type*}
    [DecidableEq κ] {γ : κ → List (Bond n)} (W : InsertionGroup g γ) {s s' : ℕ} (hs : 0 < s)
    (hss' : s ∣ s') {𝔫 : κ × ℕ} (h𝔫 : 𝔫 ∈ W.traversalsAt s') :
    ∃ 𝔪 ∈ W.traversalsAt s, TraversalLiesIn s s' 𝔪 𝔫 := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h𝔫
  exact ⟨(p.1, p.2 / s), mem_image.2 ⟨p, hp, rfl⟩, TraversalLiesIn.mk hs hss' p.1 p.2⟩

/-- **The traversal of a later step which contains a traversal of a group meets the group.** -/
theorem InsertionGroup.mem_traversalsAt_of_liesIn {g : CubeGrid n} {κ : Type*}
    [DecidableEq κ] {γ : κ → List (Bond n)} (W : InsertionGroup g γ) {s s' : ℕ} (hs : 0 < s)
    (hss' : s ∣ s') {𝔪 𝔫 : κ × ℕ} (h𝔪 : 𝔪 ∈ W.traversalsAt s) (h : TraversalLiesIn s s' 𝔪 𝔫) :
    𝔫 ∈ W.traversalsAt s' := by
  obtain ⟨p, hp, rfl⟩ := mem_image.1 h𝔪
  obtain ⟨h1, h2⟩ := h
  refine mem_image.2 ⟨p, hp, Prod.ext h1 ?_⟩
  rw [← h2]
  exact (TraversalLiesIn.mk hs hss' p.1 p.2).2.symm

/-! ### The deviation -/

variable {G : GaugeGroup N}

/-- **The largest plaquette deviation** `max{|U(∂p) - 1| : p ∈ P}` over a set of plaquettes, `0`
over the empty set ([WL] `eq:deviation-quantity`). -/
def maxPlaqDev (U : GField G n) (P : Finset (Site n × Fin 4 × Fin 4)) : ℝ :=
  ((P.sup (plaqDev U) : NNReal) : ℝ)

theorem maxPlaqDev_nonneg (U : GField G n) (P : Finset (Site n × Fin 4 × Fin 4)) :
    0 ≤ maxPlaqDev U P :=
  NNReal.coe_nonneg _

theorem maxPlaqDev_mono (U : GField G n) {P P' : Finset (Site n × Fin 4 × Fin 4)} (h : P ⊆ P') :
    maxPlaqDev U P ≤ maxPlaqDev U P' :=
  NNReal.coe_le_coe.2 (Finset.sup_mono h)

/-- **The plaquettes of a set** ([WL] `app:conventions`): the positive plaquettes `p_{μν}(x)`,
`μ < ν`, which meet the set `D`, that is, one of whose corners lies in `D`. -/
def plaquettesMeeting [NeZero n] (D : Finset (Site n)) : Finset (Site n × Fin 4 × Fin 4) :=
  univ.filter fun p ↦ p.2.1 < p.2.2 ∧ ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) D

variable [NeZero n]

theorem mem_plaquettesMeeting {D : Finset (Site n)} {p : Site n × Fin 4 × Fin 4} :
    p ∈ plaquettesMeeting D ↔ p.2.1 < p.2.2 ∧ ¬Disjoint (plaqCorners p.1 p.2.1 p.2.2) D := by
  simp [plaquettesMeeting]

/-- The plaquettes which meet a set are plaquettes of the lattice. -/
theorem plaquettesMeeting_subset_univ (D : Finset (Site n)) :
    plaquettesMeeting D ⊆ plaquettesIn univ := fun _ hp ↦
  mem_plaquettesIn.2 ⟨(mem_plaquettesMeeting.1 hp).1, subset_univ _⟩

/-- **The fine plaquettes of `Ω` near a set of sites** (`𝒫_t(𝔫)` of [WL]
`eq:deviation-quantity`): the plaquettes which meet `Ω` and have a corner within the fine
`ℓ^∞`-distance `R` of `S`. -/
def nearPlaquettes (Ω S : Finset (Site n)) (R : ℕ) : Finset (Site n × Fin 4 × Fin 4) :=
  plaquettesMeeting Ω ∩ plaquettesMeeting (siteNbhd S R)

theorem nearPlaquettes_subset (Ω S : Finset (Site n)) (R : ℕ) :
    nearPlaquettes Ω S R ⊆ plaquettesIn univ :=
  inter_subset_left.trans (plaquettesMeeting_subset_univ Ω)

/-- **The plaquettes meeting a set grow with the set.** -/
theorem plaquettesMeeting_mono {D D' : Finset (Site n)} (h : D ⊆ D') :
    plaquettesMeeting D ⊆ plaquettesMeeting D' := fun p hp ↦ by
  rw [mem_plaquettesMeeting] at hp ⊢
  exact ⟨hp.1, fun hd ↦ hp.2 (hd.mono_right h)⟩

/-- The plaquettes `𝒫_t(𝔫)` grow with the region `Ω`, the set `S` and the radius. -/
theorem nearPlaquettes_mono {Ω Ω' S S' : Finset (Site n)} {R R' : ℕ} (hΩ : Ω ⊆ Ω')
    (hS : S ⊆ S') (hR : R ≤ R') : nearPlaquettes Ω S R ⊆ nearPlaquettes Ω' S' R' :=
  inter_subset_inter (plaquettesMeeting_mono hΩ) (plaquettesMeeting_mono (siteNbhd_mono hS hR))

/-- **The deviation of the background near a traversal** ([WL] `eq:deviation-quantity`):
`δ*_𝔫(U) = L^{2k} Σ_{t ≥ 1} w_t max{|U(∂p) - 1| : p ∈ 𝒫_t(𝔫)}`, for the traversal with the fine
sites `S` of the step `k` (`s = L^k` fine bonds), the plaquettes `𝒫_t` of `Ω_k` within the fine
distance `R₀ (t + 1) s` of `S` (`R₀ = C_box M`), and the rate `η` of the tail weights.  The sum is
indexed from `0`: its term `t` is [WL]'s term `t + 1`, with the weight `w_{t+1}` and the radius
`R₀ (t + 2) s`. -/
def deviationQuantity (η : ℝ) (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) : ℝ :=
  (s : ℝ) ^ 2 *
    ∑' t : ℕ, tailWeight η (t + 1) * maxPlaqDev U (nearPlaquettes Ω S (R₀ * (t + 2) * s))

theorem deviationQuantity_nonneg (η : ℝ) (Ω S : Finset (Site n)) (s R₀ : ℕ) (U : GField G n) :
    0 ≤ deviationQuantity η Ω S s R₀ U :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦
    mul_nonneg (tailWeight_nonneg _ _) (maxPlaqDev_nonneg _ _))

/-- **The sum of the deviation converges** for a positive rate: its terms are at most `w_t` times
the largest deviation of a plaquette of `Ω`. -/
theorem summable_deviationTerm {η : ℝ} (hη : 0 < η) (Ω S : Finset (Site n)) (s R₀ : ℕ)
    (U : GField G n) :
    Summable fun t : ℕ ↦
      tailWeight η (t + 1) * maxPlaqDev U (nearPlaquettes Ω S (R₀ * (t + 2) * s)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (tailWeight_nonneg _ _)
    (maxPlaqDev_nonneg _ _)) (fun t ↦ mul_le_mul_of_nonneg_left
      (maxPlaqDev_mono U (nearPlaquettes_subset _ _ _)) (tailWeight_nonneg _ _)) ?_
  exact ((summable_nat_add_iff 1).2 (summable_tailWeight hη)).mul_right _

/-! ### Decay in a distance -/

/-- **The decay `e^{-r d}` at a distance `d ∈ ℕ∞`**, `0` at the distance `⊤` (from the empty
set): the factor `e^{-c d_k(𝔫)/M}` of [WL] `eq:insertion-bound` with no large-field region. -/
def expDecay (r : ℝ) (d : ℕ∞) : ℝ := if d = ⊤ then 0 else Real.exp (-(r * d.toNat))

theorem expDecay_nonneg (r : ℝ) (d : ℕ∞) : 0 ≤ expDecay r d := by
  unfold expDecay; split_ifs <;> positivity

@[simp]
theorem expDecay_top (r : ℝ) : expDecay r ⊤ = 0 := by simp [expDecay]

@[simp]
theorem expDecay_natCast (r : ℝ) (m : ℕ) : expDecay r m = Real.exp (-(r * m)) := by
  simp [expDecay]

/-- The decay `e^{-r d}` does not increase with the distance, for a rate `r ≥ 0`. -/
theorem expDecay_anti {r : ℝ} (hr : 0 ≤ r) : Antitone (expDecay r) := fun d d' h ↦ by
  rcases eq_or_ne d' ⊤ with rfl | hd'
  · simpa using expDecay_nonneg r d
  have hd : d ≠ ⊤ := ne_top_of_le_ne_top hd' h
  simp only [expDecay, hd, hd', ↓reduceIte]
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (ENat.toNat_le_toNat h hd')) hr))

/-- The distance decay factor is at most one, including at infinite distance. -/
theorem expDecay_le_one {r : ℝ} (hr : 0 ≤ r) (D : ℕ∞) : expDecay r D ≤ 1 := by
  simpa [expDecay] using expDecay_anti hr (bot_le : (0 : ℕ∞) ≤ D)

-- TODO(move): `setDist` belongs in `Core/LinfDist.lean` next to `infDinf`, with its API
-- (`setDist_comm`, `le_setDist_iff`, a bridge to `DistGE`); it is here to spare the rebuild of
-- the modules which import that file.
/-- **The fine `ℓ^∞`-distance between two sets of sites**, `⊤` if one of them is empty. -/
def setDist (S Z : Finset (Site n)) : ℕ∞ := S.inf fun x ↦ infDinf x Z

omit [NeZero n] in
@[simp]
theorem setDist_empty_right (S : Finset (Site n)) : setDist S ∅ = ⊤ := by
  simp [setDist, infDinf_empty]

/-- **Disjoint sets of sites are at distance at least `1`.** -/
theorem one_le_setDist {S Z : Finset (Site n)} (h : Disjoint S Z) : 1 ≤ setDist S Z :=
  Finset.le_inf fun x hx ↦ le_infDinf_iff.2 fun y hy ↦ by
    have hxy : x ≠ y := fun hxy ↦ Finset.disjoint_left.1 h hx (hxy ▸ hy)
    exact_mod_cast Nat.one_le_iff_ne_zero.2 fun h0 ↦ hxy (dinf_eq_zero.1 h0)

/-- **The least distance between two loops of an ensemble** ([WL] `eq:cross-bound`, `d_j` in the
units of the lattice of the loops): the least `ℓ^∞`-distance on the torus between the sites of
two distinct loops, `⊤` for a single loop.  (Between lattice loops without a common site the
least distance of their points is attained at sites.) -/
def Ensemble.loopDist {G : GaugeGroup N} (E : Ensemble n G) : ℕ∞ :=
  ⨅ (i : Fin E.loops.length) (i' : Fin E.loops.length) (_ : i ≠ i'),
    setDist E.loops[i].1.sites.toFinset E.loops[i'].1.sites.toFinset

/-- **Two loops of an ensemble are at distance at least `1`** (they have no site in common), so
that `d_j ≥ a_j` in the units of the scale `j` ([WL] `lem:stopping-index`). -/
theorem Ensemble.one_le_loopDist {G : GaugeGroup N} (E : Ensemble n G) : 1 ≤ E.loopDist := by
  have hdisj {p q : Loop n × Irrep G} (h : ∀ x ∈ p.1.sites, x ∉ q.1.sites) :
      Disjoint p.1.sites.toFinset q.1.sites.toFinset :=
    Finset.disjoint_left.2 fun x hx hx' ↦ h x (List.mem_toFinset.1 hx) (List.mem_toFinset.1 hx')
  exact le_iInf fun i ↦ le_iInf fun i' ↦ le_iInf fun hii' ↦
    one_le_setDist (hdisj (E.disjoint_getElem hii'))

omit [NeZero n] in
/-- **A single loop is at the distance `⊤`** from the others. -/
theorem Ensemble.loopDist_eq_top {G : GaugeGroup N} {E : Ensemble n G}
    (h : E.loops.length ≤ 1) : E.loopDist = ⊤ := by
  refine iInf₂_eq_top.2 fun i i' ↦ iInf_eq_top.2 fun hii' ↦ (hii' ?_).elim
  ext
  omega

/-! ### The marks -/

/-- **The range of a step** `𝗊 = ⌈(r_m + R_K + 1)/M⌉` ([WL] `lem:regions`(iii)), in cubes of the
block size `M`, for the range `r_m` of the mean of that step (`def:construction`, Core
`prop:inner-background`) and the number `R_K` of Core `lem:localised-mean`: the step reaches the
fields within `𝗊` cubes.  The collar of the marks and the set `𝒩_j` of the regular groups have
`2𝗊` layers.  The range `r_m` depends on the step, and grows as the coupling of the step tends to
`0`. -/
def stepRange (rm RK M : ℕ) : ℕ := (rm + RK + 1) ⌈/⌉ M

/-- `𝗊 ≤ w` if and only if `r_m + R_K + 1 ≤ M w`. -/
theorem stepRange_le_iff {rm RK M : ℕ} (hM : 0 < M) {w : ℕ} :
    stepRange rm RK M ≤ w ↔ rm + RK + 1 ≤ M * w :=
  ceilDiv_le_iff_le_mul hM

/-- **The bound of the range of a step by the cube size** `⌊R/8⌋ + 1` ([WL] `lem:regions`(iii)). -/
def cubeRange (R : ℕ) : ℕ := R / 8 + 1

/-- **[WL]'s bound of the range** ([WL] `lem:regions`(iii)): `𝗊_j ≤ ⌊R_j/8⌋ + 1` under the
condition `r_m + R_K + 1 ≤ M ⌊R_j/8⌋` on the range of the mean of the step (the proof of Core
`thm:step-density`, the remark after [WL] `def:construction`).  The collar of `2(⌊R_j/8⌋ + 1)`
layers therefore contains that of `2𝗊_j` layers. -/
theorem stepRange_le_cubeRange {rm RK M R : ℕ} (hM : 0 < M) (h : rm + RK + 1 ≤ M * (R / 8)) :
    stepRange rm RK M ≤ cubeRange R :=
  ((stepRange_le_iff hM).2 h).trans (Nat.le_succ _)

/-- **The cubes of the collar** of `w` layers about a set `Z` ([WL] `eq:marks`: "the cubes `Δ` of
`π_k` in the whole collar of `2q` layers about `Λ_k^c`, including the complement itself", with
`Z = Λ_k^c`): the cubes of the grid within the fine distance `w · side` of `Z`. -/
def collarCubes (g : CubeGrid n) (Z : Finset (Site n)) (w : ℕ) : Finset g.Idx :=
  g.meeting (siteNbhd Z (w * g.side))

@[simp]
theorem collarCubes_empty (g : CubeGrid n) (w : ℕ) : collarCubes g ∅ w = ∅ := by
  simp [collarCubes, siteNbhd, CubeGrid.meeting]

/-- **The collar grows with its width.** -/
theorem collarCubes_mono (g : CubeGrid n) (Z : Finset (Site n)) {w w' : ℕ} (h : w ≤ w') :
    collarCubes g Z w ⊆ collarCubes g Z w' :=
  g.meeting_mono (siteNbhd_mono le_rfl (Nat.mul_le_mul_right _ h))

/-- **The marks near a set of sites** ([WL] `eq:marks`): `𝔪(S) = Σ_Δ e^{-r dist(Δ, S)}`, the sum
over the cubes of the collar of `w` layers about `Z`, with the fine distance and the rate `r` per
fine bond (`r = c'_* / (M L^k)` for the units of the scale `k`). -/
def markSum (g : CubeGrid n) (Z : Finset (Site n)) (w : ℕ) (r : ℝ) (S : Finset (Site n)) : ℝ :=
  ∑ Δ ∈ collarCubes g Z w, expDecay r (setDist (g.sites Δ) S)

theorem markSum_nonneg (g : CubeGrid n) (Z : Finset (Site n)) (w : ℕ) (r : ℝ)
    (S : Finset (Site n)) : 0 ≤ markSum g Z w r S :=
  sum_nonneg fun _ _ ↦ expDecay_nonneg _ _

/-- **The marks grow with the width of the collar**: a wider collar, such as the collar of
`2(⌊R/8⌋ + 1)` layers of the run, gives larger marks than [WL]'s collar of `2𝗊` layers
(`stepRange_le_cubeRange`). -/
theorem markSum_mono (g : CubeGrid n) (Z : Finset (Site n)) {w w' : ℕ} (h : w ≤ w') (r : ℝ)
    (S : Finset (Site n)) : markSum g Z w r S ≤ markSum g Z w' r S :=
  sum_le_sum_of_subset_of_nonneg (collarCubes_mono g Z h) fun _ _ _ ↦ expDecay_nonneg _ _

@[simp]
theorem markSum_empty (g : CubeGrid n) (w : ℕ) (r : ℝ) (S : Finset (Site n)) :
    markSum g ∅ w r S = 0 := by
  simp [markSum]

end CoreLean.WilsonLoop
