module

public import CoreLean.WilsonLoop.Core.LabelComponentBonds
public import CoreLean.WilsonLoop.Core.ComponentForm
public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.PlaquetteActionOn
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The factor of a component of the region of large fields — `def:component-factor`

A failed test of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6) puts no
small factor into the measure of its component: the small factors are in the action of the
background on the plaquettes of the component, which depends on the fields outside it as well.
So the induction carries a lower bound of that action which depends on the fields of the component
alone (`def:component-factor`): the infimum `a_Z` of the action of the plaquettes of `Z` over the
set `𝒦_Z` of the minimal configurations, in the axial gauge, of the sequences of domains which agree
with the label near `Z`, for regular data which equal the data of the fields of `Z` there.

## Main definitions

* `CoreLean.WilsonLoop.regionAction`: the action `A(w χ_Q, U)` of a set `Q` of plaquettes with a
  coupling function `w`.
* `CoreLean.WilsonLoop.infRegionAction`: its infimum over a set of fields, in `[0, ∞]`.
* `CoreLean.WilsonLoop.DomainSeq.AgreeIn`: two sequences of domains agree in a set.
* `CoreLean.WilsonLoop.Label.componentNbhd`: `Z^{∼k}`, with the cubes of `𝗋_j`.
* `CoreLean.WilsonLoop.Label.IsComponentData`: data equal given data on the bonds of the fields
  of `Z`.
* `CoreLean.WilsonLoop.Label.componentConfigs`: the set `𝒦_Z`.
* `CoreLean.WilsonLoop.Label.componentFactorExponent`: the number `a_Z`.

## Main statements

* `CoreLean.WilsonLoop.regionAction_plaquettesIn`: the action of the plaquettes of a support is
  the action on the support, `plaquetteActionOn`.
* `CoreLean.WilsonLoop.sum_infRegionAction_add_le`: the infimum of the action of a set of
  plaquettes is at least the sum of the infima over larger sets of fields of the actions of
  disjoint parts, plus the infimum of the action of the rest: the inequality of
  `lem:component-factor-monotone`(ii) once the inclusions `𝒦_𝒳 ⊆ 𝒦_Z` are known.
* `CoreLean.WilsonLoop.Label.componentFactorExponent_le`: `a_Z ≤ A(g(·)⁻² χ_Z, U)` on `𝒦_Z`.
* `CoreLean.WilsonLoop.Label.componentFactorExponent_le_of_separated`:
  `lem:component-factor-monotone`(i).
* `CoreLean.WilsonLoop.Label.componentConfigs_step_subset`,
  `CoreLean.WilsonLoop.Label.sum_componentFactorExponent_add_le_step`:
  `lem:component-factor-monotone`(ii).  Part (iii) is in `Core/ComponentFactorStages.lean`.

## Implementation notes

* **`a_Z ∈ [0, ∞]`.**  The infimum over the empty set is `∞`, as in the Core, so that `e^{-a_Z}`
  is `0` when `𝒦_Z` is empty; a real infimum would give `0` there, a larger factor.
* **The plaquettes of `Z`** are the plaquettes of the fine lattice whose four corners lie in `Z`
  (`plaquettesIn`).
* **The fields of `Z`.**  `𝒦_Z` is defined for given data `V` (the data of the fields of the
  term), and depends on them only on the bonds of the fields of `Z` (`IsComponentData`): the bonds
  of the layers `Γ_k`, `k < j`, of the label with an end in `Z`, and the bonds of `T^{(j)}` of the
  component with an end in `Ω_j` (`Label.componentBonds`), which for a component `Z` are the bonds
  meeting a relic region `(Y, j)` with `Y ⊆ Z`; for `Y = Z` this is the exceptional case of
  `def:component-factor`, and every relic region of the scale `j` is a component of `Z_j` in the
  labels of the Core (after `def:label`), an invariant which `Label` does not carry.  The other
  bonds of `Γ_j` carry the field of the Haar factor, on which the data of `𝒦_Z` are free.
* **The block size of the sequences of `𝒦_Z`.**  The Core asks for "the separation of the labels"
  and names no block size.  The sequence of a label has the block size `M = L^{eM}`, that of the
  configuration `c^{(0)}_X` of `lem:component-factor-monotone`(iii), localised to `X`
  (`def:localised-sequence`), the smaller one `M_c = L^{eMc}`.  So the sequences of `𝒦_Z` have any
  block size `L^e` with `e ≥ eMc` and the separation `27` in its blocks.  The condition `e ≥ eMc` is
  that of `thm:minimiser`: `R₂ M₁ ≤ M_c ≤ L^e` (`DensityConstants.R₂_mul_M₁_le`).  The set `𝒦_Z` is
  larger than the one with the block size of the labels only, and `a_Z` smaller; a lower bound of
  `a_Z` has to hold for every such `e`.
* **The numbers** are those of the densities (`DensityConstants`): the log radius, the closure of
  `𝔤`, the numbers `a^v_0`, `M₁ = L^{eM₁}`, `R₂` of `thm:minimiser` (the supports), and the
  transport rule of the axial gauge; the constant `2a_⋆` of the regularity of the data is the
  argument `a`.

## References

* Core, `def:component-factor`, `lem:component-factor-monotone`, `def:density`(i), (iv),
  `def:support`, `def:axial-gauge`, `lem:action`(i).
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The action of a set of plaquettes -/

section RegionAction

variable {n : ℕ} [NeZero n]

/-- **The action of a set `Q` of plaquettes with a coupling function `w`** (Core,
`def:component-factor`: `A(g(·)⁻² χ_Z, U)`, `χ_Z` the indicator of the plaquettes of `Z`): the real
part of the action `A(ζ, U)` for the weight `ζ(p) = w(x_p)` on `Q` and `0` off `Q`, `x_p` the base
point of the plaquette `p`. -/
def regionAction (w : Site n → ℝ) (Q : Finset (Site n × Fin 4 × Fin 4)) (U : Config N n) : ℝ :=
  (plaquetteAction (fun p ↦ if p ∈ Q then w p.1 else 0) U).re

variable {w w' : Site n → ℝ} {Q Q' : Finset (Site n × Fin 4 × Fin 4)}
  {U V : Config N n}

@[simp]
theorem regionAction_empty (w : Site n → ℝ) (U : Config N n) : regionAction w ∅ U = 0 := by
  simp [regionAction, plaquetteAction]

/-- **The action of a set of plaquettes is nonnegative** (Core, `lem:action`(i)) for a coupling
function which is nonnegative at the base points of the plaquettes of the set. -/
theorem regionAction_nonneg [NeZero N] (hw : ∀ p ∈ Q, 0 ≤ w p.1) (hU : U.IsGaugeField) :
    0 ≤ regionAction w Q U :=
  re_plaquetteAction_nonneg (fun p ↦ by split_ifs with h; exacts [hw p h, le_rfl]) hU

/-- The action of a set of plaquettes reads the coupling function at their base points only. -/
theorem regionAction_congr (h : ∀ p ∈ Q, w p.1 = w' p.1) :
    regionAction w Q U = regionAction w' Q U := by
  unfold regionAction
  congr 2
  funext p
  split_ifs with hp
  exacts [h p hp, rfl]

/-- **The action of two disjoint sets of plaquettes is the sum of their actions.** -/
theorem regionAction_union (h : Disjoint Q Q') :
    regionAction w (Q ∪ Q') U = regionAction w Q U + regionAction w Q' U := by
  have : (fun p ↦ if p ∈ Q ∪ Q' then w p.1 else 0) =
      (fun p ↦ if p ∈ Q then w p.1 else 0) + fun p ↦ if p ∈ Q' then w p.1 else 0 := by
    funext p
    by_cases hp : p ∈ Q
    · simp [hp, disjoint_left.1 h hp]
    · simp [hp]
  rw [regionAction, this, plaquetteAction_add, Complex.add_re, regionAction, regionAction]

/-- The action of a set of plaquettes is that of a subset plus that of the rest. -/
theorem regionAction_eq_add_sdiff (h : Q' ⊆ Q) :
    regionAction w Q U = regionAction w Q' U + regionAction w (Q \ Q') U := by
  rw [← regionAction_union disjoint_sdiff, union_sdiff_of_subset h]

/-- **A larger set of plaquettes has a larger action** (Core, `lem:action`(i)), for a coupling
function which is nonnegative at the base points of the added plaquettes. -/
theorem regionAction_le_of_subset [NeZero N] (h : Q' ⊆ Q) (hw : ∀ p ∈ Q \ Q', 0 ≤ w p.1)
    (hU : U.IsGaugeField) : regionAction w Q' U ≤ regionAction w Q U := by
  rw [regionAction_eq_add_sdiff h]
  exact le_add_of_nonneg_right (regionAction_nonneg hw hU)

/-- **The action of a union of pairwise disjoint sets of plaquettes is the sum of their
actions.** -/
theorem regionAction_biUnion {ι : Type*} (s : Finset ι)
    (Q : ι → Finset (Site n × Fin 4 × Fin 4)) (h : (s : Set ι).PairwiseDisjoint Q) :
    regionAction w (s.biUnion Q) U = ∑ i ∈ s, regionAction w (Q i) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [coe_insert, Set.pairwiseDisjoint_insert_of_notMem (mem_coe.not.2 hi)] at h
    rw [biUnion_insert, regionAction_union ((disjoint_biUnion_right _ _ _).2 fun k hk ↦ h.2 k hk),
      ih h.1, sum_insert hi]

/-- **The action of the plaquettes of a support** is the real part of the action on the support
(`plaquetteActionOn`, Core `def:support`(iii)) with the weight `w(x_p)`. -/
theorem regionAction_plaquettesIn (w : Site n → ℝ) (W : Finset (Site n)) (U : Config N n) :
    regionAction w (plaquettesIn W) U = (plaquetteActionOn W (fun p ↦ w p.1) U).re := by
  rw [regionAction, plaquetteActionOn_eq_plaquetteAction_ite]
  refine congrArg Complex.re (sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦
    sum_congr rfl fun ν _ ↦ ?_)
  by_cases hμν : μ < ν <;> simp [hμν, mem_plaquettesIn]

/-- The action of the plaquettes in `W` reads the configuration on the bonds of `W` only. -/
theorem regionAction_plaquettesIn_congr {W : Finset (Site n)} (h : EqOnBondsIn W U V) :
    regionAction w (plaquettesIn W) U = regionAction w (plaquettesIn W) V := by
  rw [regionAction_plaquettesIn, regionAction_plaquettesIn,
    plaquetteActionOn_eq_of_eqOnBondsIn_gauge (V := V) (u := 1) (by simpa using h)]

/-- **The action of all the plaquettes** is the real part of the weighted action. -/
theorem regionAction_plaquettesIn_univ (w : Site n → ℝ) (U : Config N n) :
    regionAction w (plaquettesIn univ) U = (weightedAction w U).re := by
  rw [regionAction_plaquettesIn, weightedAction,
    plaquetteActionOn_eq_plaquetteAction fun _ hp ↦ (hp (subset_univ _)).elim]

end RegionAction

/-! ### The infimum of the action over a set of fields -/

section InfRegionAction

variable {n : ℕ} [NeZero n] {G : GaugeGroup N}

/-- **The infimum of the action of a set of plaquettes over a set of fields** (Core,
`def:component-factor`: `a_Z = inf_{U ∈ 𝒦_Z} A(g(·)⁻² χ_Z, U)`), in `[0, ∞]`: `∞` over the empty
set. -/
def infRegionAction (K : Set (GField G n)) (w : Site n → ℝ)
    (Q : Finset (Site n × Fin 4 × Fin 4)) : ℝ≥0∞ :=
  ⨅ U ∈ K, ENNReal.ofReal (regionAction w Q U.toConfig)

variable {K K' : Set (GField G n)} {w : Site n → ℝ} {Q : Finset (Site n × Fin 4 × Fin 4)}

/-- The infimum is at most the action at a field of the set. -/
theorem infRegionAction_le {U : GField G n} (hU : U ∈ K) :
    infRegionAction K w Q ≤ ENNReal.ofReal (regionAction w Q U.toConfig) :=
  iInf₂_le U hU

/-- The infimum over a larger set of fields is smaller. -/
theorem infRegionAction_anti (h : K ⊆ K') : infRegionAction K' w Q ≤ infRegionAction K w Q :=
  biInf_mono h

@[simp]
theorem infRegionAction_empty : infRegionAction (∅ : Set (GField G n)) w Q = ∞ := by
  simp [infRegionAction]

/-- **Superadditivity of the infimum of the action** (Core, `lem:component-factor-monotone`(ii)):
for pairwise disjoint sets `Q_i ⊆ Q` of plaquettes and sets `K_i ⊇ K` of fields, at coupling
functions `w_i` which agree with `w` on the plaquettes of `Q_i`, the infimum over `K` of the action
of `Q` is at least the sum of the infima over `K_i` of the actions of `Q_i` and of the infimum over
`K` of the action of the rest of `Q`.  The coupling function is nonnegative on `Q` (the actions of
the plaquettes are nonnegative, `lem:action`(i)). -/
theorem sum_infRegionAction_add_le [NeZero N] {ι : Type*} (s : Finset ι)
    (Ki : ι → Set (GField G n)) (wi : ι → Site n → ℝ) (Qi : ι → Finset (Site n × Fin 4 × Fin 4))
    (hK : ∀ i ∈ s, K ⊆ Ki i) (hQ : ∀ i ∈ s, Qi i ⊆ Q) (hdisj : (s : Set ι).PairwiseDisjoint Qi)
    (hw : ∀ i ∈ s, ∀ p ∈ Qi i, wi i p.1 = w p.1) (hw₀ : ∀ p ∈ Q, 0 ≤ w p.1) :
    ∑ i ∈ s, infRegionAction (Ki i) (wi i) (Qi i) + infRegionAction K w (Q \ s.biUnion Qi) ≤
      infRegionAction K w Q := by
  refine le_iInf₂ fun U hU ↦ ?_
  have hU' := (GField.isGField_toConfig U).gauge
  have h₀ : ∀ Q' ⊆ Q, 0 ≤ regionAction w Q' U.toConfig := fun Q' hQ' ↦
    regionAction_nonneg (fun p hp ↦ hw₀ p (hQ' hp)) hU'
  rw [regionAction_eq_add_sdiff (biUnion_subset.2 hQ), regionAction_biUnion s Qi hdisj,
    ENNReal.ofReal_add (sum_nonneg fun i hi ↦ h₀ _ (hQ i hi)) (h₀ _ sdiff_subset),
    ENNReal.ofReal_sum_of_nonneg fun i hi ↦ h₀ _ (hQ i hi)]
  gcongr with i hi
  · rw [← regionAction_congr (hw i hi)]
    exact infRegionAction_le (hK i hi hU)
  · exact infRegionAction_le hU

end InfRegionAction

/-! ### Agreement of sequences of domains -/

namespace DomainSeq

variable {S : Scales} {e e' e'' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he'' : e'' ≤ S.mT}
  {R R' R'' : ℕ} {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {D'' : DomainSeq S e'' he'' R''} {X Y : Finset (Site S.size)}

/-- **Two sequences of domains agree in a set `X`** (Core, `def:component-factor`: a sequence
"whose sets agree with those of the label on `Z^{∼1}`"): their domains have the same intersections
with `X`.  The block sizes and separations of the two sequences may differ. -/
def AgreeIn (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (X : Finset (Site S.size)) :
    Prop :=
  ∀ j, D.Ω j ∩ X = D'.Ω j ∩ X

theorem AgreeIn.refl (D : DomainSeq S e he R) (X : Finset (Site S.size)) : D.AgreeIn D X :=
  fun _ ↦ rfl

theorem AgreeIn.symm (h : D.AgreeIn D' X) : D'.AgreeIn D X :=
  fun j ↦ (h j).symm

theorem AgreeIn.trans (h : D.AgreeIn D' X) (h' : D'.AgreeIn D'' X) : D.AgreeIn D'' X :=
  fun j ↦ (h j).trans (h' j)

/-- Sequences which agree in a set agree in its subsets. -/
theorem AgreeIn.mono (h : D.AgreeIn D' X) (hYX : Y ⊆ X) : D.AgreeIn D' Y := fun j ↦ by
  rw [← inter_eq_right.2 hYX, ← inter_assoc, ← inter_assoc, h j]

end DomainSeq

/-! ### The coupling function -/

/-- **The coupling function is nonnegative** (Core, `def:density`(i)) for couplings with
`g_{j+1}⁻² ≤ g_j⁻²` and cut-off functions at most `1`: so is each term of its closed form
`g_m⁻² + ∑_j (g_j⁻² - g_{j+1}⁻²)(1 - φ_{j+1})` (`invCouplingSq_eq`). -/
theorem invCouplingSq_nonneg {n : ℕ} {g : ℕ → ℝ} {φ : ℕ → Site n → ℝ} {m : ℕ}
    (hg : ∀ j < m, (g (j + 1) ^ 2)⁻¹ ≤ (g j ^ 2)⁻¹) (hφ : ∀ j < m, ∀ x, φ (j + 1) x ≤ 1)
    (x : Site n) : 0 ≤ invCouplingSq g φ m x := by
  rw [invCouplingSq_eq]
  refine add_nonneg (by positivity) (sum_nonneg fun j hj ↦ mul_nonneg ?_ ?_) <;>
    rw [mem_range] at hj
  exacts [sub_nonneg.2 (hg j hj), sub_nonneg.2 (hφ j hj x)]

/-! ### The set `𝒦_Z` and the number `a_Z` -/

@[simp]
theorem Label.toDomainSeq_Ω {C : CubeSystem} {n : ℕ} (ℓ : Label C n) : ℓ.toDomainSeq.Ω = ℓ.Ω :=
  rfl

/-- `2 M R_j a_j ≤ 8 M R_{j+1} a_{j+1}`: twice the side of `𝗋_j` is at most the separation of the
domain `Ω_{j+1}` of a label from `Z_j` (`Label.Separated`, `eq:new-omega`). -/
theorem CubeSystem.two_mul_r_side_le {C : CubeSystem} {j : ℕ} (hj : j + 1 ≤ C.k) :
    2 * (C.r j (by omega)).side ≤ 8 * C.M * C.R (j + 1) * C.L ^ (j + 1) := by
  rw [CubeSystem.r_side]
  have := CubeSystem.M_mul_R_mul_pow_le (C := C) j.le_succ hj
  rw [Nat.succ_eq_add_one] at this
  calc 2 * (C.M * C.R j * C.L ^ j) ≤ 8 * (C.M * C.R (j + 1) * C.L ^ (j + 1)) := by omega
    _ = _ := by ring

namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} {j : ℕ} (ℓ : Label C j)
  (Z : Finset (C.pi j ℓ.ord_le).Idx)

/-- **The set `Z^{∼k}`** (Core, `def:component-factor` for `k = 1`; `def:wilson-part` for `k = 1`,
the inner part of a component, and `k = 2`, its body): the union `Z` of cubes of `π_j` enlarged by
`k` layers of cubes of `𝗋_j` (`CubeGrid.enlargeSites`). -/
def componentNbhd (k : ℕ) : Finset (Site C.size) :=
  (C.r j ℓ.ord_le).enlargeSites k ((C.pi j ℓ.ord_le).unionSites Z)

/-- `Z ⊆ Z^{∼k}`. -/
theorem unionSites_subset_componentNbhd {k : ℕ} :
    (C.pi j ℓ.ord_le).unionSites Z ⊆ ℓ.componentNbhd Z k :=
  CubeGrid.subset_enlargeSites _ _ _

/-- **Data equal given data on the bonds of the fields of `Z`** (Core, `def:component-factor`:
"data which ... equals the data of the fields of `Z` on the bonds of the layers with an end in
`Z`"): `V'` equals `V` on the bonds of the layers `Γ_k`, `k < j`, of the label with an end in `Z`,
and on the bonds of `T^{(j)}` of the component `Z` with an end in `Ω_j` (`componentBonds`), which
are the bonds meeting a relic region `(Y, j)` with `Y ⊆ Z`; for `Y = Z` this is the exceptional
case, in which the field `V_j` on these bonds is a field of `Z`.  On the other bonds of the layer
`Γ_j`, those of the Haar factor of the term, the data are free. -/
def IsComponentData (V V' : Data G C.toScales) : Prop :=
  (∀ k (hk : k < j), ∀ b ∈ ℓ.toDomainSeq.layerBonds k (hk.le.trans ℓ.ord_le) ∩
      C.bondsMeeting k (hk.le.trans ℓ.ord_le) ((C.pi j ℓ.ord_le).unionSites Z),
      V' k b.1 b.2 = V k b.1 b.2) ∧
    ∀ b ∈ ℓ.componentBonds Z ∩ ℓ.toDomainSeq.layerBonds j ℓ.ord_le, V' j b.1 b.2 = V j b.1 b.2

variable [NeZero N] [CompactSpace G.carrier] (c : DensityConstants C G)
  (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ)

/-- **The set `𝒦_Z`** (Core, `def:component-factor`): the gauge fields `U` which are minimal
configurations in the axial gauge, on a support `W' ⊇ Z^{∼1} ∩ W⁺`, of a sequence of domains with the
separation `27` of the labels, in blocks of any size `L^e ≥ M_c = L^{eMc}`, whose sets agree with
those of the label on `Z^{∼1}`, for data `V'` which are regular on `W'` with the constant `a` (the
Core's `2a_⋆`) and equal the data `V` of the fields of `Z` (`IsComponentData`).  `W⁺` is the set on
which the background of a term is formed (`supportPlus`); a set `Z^{∼1}` can leave it where `Z` meets
the complement of `Ω₁`.  The sets of the sequence of the indices above `j` do not meet `Z^{∼1}`: those
of the label are empty.  A configuration on `W'` is continued off `W'` by the datum `V'_0`, and also
there the data equal the prescribed fields.

The Core does not ask for the block size of the labels, and the sequences localised to a set have
the block size `M_c`; `e ≥ eMc` is the condition under which `thm:minimiser` applies. -/
def componentConfigs (V : Data G C.toScales) : Set (GField G C.size) :=
  {U | ∃ (e : ℕ) (he : e ≤ C.mT) (D : DomainSeq C.toScales e he 27)
    (W : D.Support c.minimiser.eM₁ heM₁ c.minimiser.R₂) (V' : Data G C.toScales)
    (U' : SupportField G W.sites),
    c.eMc ≤ e ∧ ℓ.componentNbhd Z 1 ∩ ℓ.supportPlus ⊆ W.sites ∧ D.AgreeIn ℓ.toDomainSeq (ℓ.componentNbhd Z 1) ∧
      IsRegularData c.hr D W.sites V' a ∧ ℓ.IsComponentData Z V V' ∧
      IsMinimal c.hr D W.sites c.hG c.a₀v V' U' ∧ D.IsAxialGaugeOn W.sites c.𝔱 c.hr V' U' ∧
      U'.extend V'.background = U}

/-- **The number `a_Z`** (Core, `def:component-factor`): the infimum over `𝒦_Z` of the action
`A(g(·)⁻² χ_Z, U)` of the plaquettes of `Z` with the coupling function `w = g(·)⁻²` of the term, in
`[0, ∞]`.  A lower bound of `a_Z` has to hold for the sequences of every block size `L^e ≥ M_c`. -/
def componentFactorExponent (w : Site C.size → ℝ) (V : Data G C.toScales) : ℝ≥0∞ :=
  infRegionAction (ℓ.componentConfigs Z c heM₁ a V) w
    (plaquettesIn ((C.pi j ℓ.ord_le).unionSites Z))

variable {ℓ Z c heM₁ a}

/-- `a_Z ≤ A(g(·)⁻² χ_Z, U)` for `U ∈ 𝒦_Z`. -/
theorem componentFactorExponent_le {w : Site C.size → ℝ} {V : Data G C.toScales}
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs Z c heM₁ a V) :
    ℓ.componentFactorExponent Z c heM₁ a w V ≤
      ENNReal.ofReal (regionAction w (plaquettesIn ((C.pi j ℓ.ord_le).unionSites Z)) U.toConfig) :=
  infRegionAction_le hU

/-- A configuration on a support `W ⊇ Z^{∼1} ∩ W⁺`, minimal and in the axial gauge for regular data
equal to `V` on the bonds of the fields of `Z`, for a sequence with blocks of a size `L^e ≥ M_c`
which agrees with the label on `Z^{∼1}`, continued by its datum `V'_0`, is a configuration of
`𝒦_Z`. -/
theorem mem_componentConfigs {e : ℕ} {he : e ≤ C.mT} {D : DomainSeq C.toScales e he 27}
    (hMc : c.eMc ≤ e) (W : D.Support c.minimiser.eM₁ heM₁ c.minimiser.R₂)
    (hW : ℓ.componentNbhd Z 1 ∩ ℓ.supportPlus ⊆ W.sites)
    (hD : D.AgreeIn ℓ.toDomainSeq (ℓ.componentNbhd Z 1)) {V V' : Data G C.toScales}
    (hV' : IsRegularData c.hr D W.sites V' a) (hVV' : ℓ.IsComponentData Z V V')
    {U : SupportField G W.sites} (hU : IsMinimal c.hr D W.sites c.hG c.a₀v V' U)
    (hax : D.IsAxialGaugeOn W.sites c.𝔱 c.hr V' U) :
    U.extend V'.background ∈ ℓ.componentConfigs Z c heM₁ a V :=
  ⟨e, he, D, W, V', U, hMc, hW, hD, hV', hVV', hU, hax, rfl⟩

/-- `a_Z ≤ A(w' χ_Z, U)` for `U ∈ 𝒦_Z` and a coupling function `w'` which agrees on `Z` with the
coupling function `w` of `a_Z`. -/
theorem componentFactorExponent_le_of_eqOn {w w' : Site C.size → ℝ}
    (hw : ∀ x ∈ (C.pi j ℓ.ord_le).unionSites Z, w x = w' x) {V : Data G C.toScales}
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs Z c heM₁ a V) :
    ℓ.componentFactorExponent Z c heM₁ a w V ≤
      ENNReal.ofReal
        (regionAction w' (plaquettesIn ((C.pi j ℓ.ord_le).unionSites Z)) U.toConfig) := by
  rw [← regionAction_congr fun p hp ↦
    hw p.1 ((mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self p.1 p.2.1 p.2.2))]
  exact componentFactorExponent_le hU

/-- **The sequence of a separated label which agrees with `ℓ` near `Z` agrees with that of `ℓ` on
`Z^{∼1}`** (Core, the proof of `lem:component-factor-monotone`(i)): for a separated label `ℓ'` of
an order `n` whose sets `Ω_k`, `Λ_k`, `k ≤ j`, agree with those of `ℓ` on `Z^{∼1}`, for a union
`Z ⊆ Z_j` of cubes, the domains `Ω_k` of `ℓ'` of the indices `k > j` lie in `Ω_{j+1}`, at the
distance `8 M R_{j+1} a_{j+1}` from `Z_j ⊇ Z` (`eq:new-omega`), and do not meet `Z^{∼1}`. -/
theorem agreeIn_componentNbhd_of_separated {n : ℕ} {ℓ' : Label C n} (hsep : ℓ'.Separated)
    (hagree : ∀ k ≤ j, ℓ'.Ω k ∩ ℓ.componentNbhd Z 1 = ℓ.Ω k ∩ ℓ.componentNbhd Z 1 ∧
      ℓ'.Λ k ∩ ℓ.componentNbhd Z 1 = ℓ.Λ k ∩ ℓ.componentNbhd Z 1)
    (hZ : (C.pi j ℓ.ord_le).unionSites Z ⊆ ℓ.Z j) :
    ℓ'.toDomainSeq.AgreeIn ℓ.toDomainSeq (ℓ.componentNbhd Z 1) := by
  intro k
  rcases le_or_gt k j with hk | hk
  · exact (hagree k hk).1
  change ℓ'.Ω k ∩ _ = ℓ.Ω k ∩ _
  rw [ℓ.Ω_of_lt k hk, empty_inter]
  rcases le_or_gt n j with hn | hn
  · rw [ℓ'.Ω_of_lt k (by omega), empty_inter]
  have hZ' : (C.pi j ℓ.ord_le).unionSites Z ⊆ ℓ'.Z j := fun x hx ↦ mem_compl.2 fun hx' ↦ by
    have h : x ∈ ℓ'.Λ j ∩ ℓ.componentNbhd Z 1 :=
      mem_inter.2 ⟨hx', ℓ.unionSites_subset_componentNbhd Z hx⟩
    rw [(hagree j le_rfl).2] at h
    exact mem_compl.1 (hZ hx) (mem_inter.1 h).1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [ℓ'.Z_zero, subset_empty] at hZ'
    rw [componentNbhd, hZ', CubeGrid.enlargeSites_empty, inter_empty]
  refine disjoint_iff_inter_eq_empty.1 (CubeGrid.disjoint_enlargeSites_of_distGE
    ((hsep j hj hn).mono le_rfl (ℓ'.toDomainSeq.Ω_anti hk) hZ') ?_)
  exact CubeSystem.two_mul_r_side_le (hn.trans_le ℓ'.ord_le)

/-- **`lem:component-factor-monotone`(i)** (Core): let `ℓ'` be a separated label of an order `n`
whose sets of the indices `k ≤ j` agree with those of `ℓ` on `Z^{∼1}` (the label of the order `n`
formed from `ℓ` by steps and operations which leave its sets in `Z^{∼1}` unchanged), `Z` a union of
cubes of `Z_j`, and `U` a minimal configuration in the axial gauge of the sequence of `ℓ'` on a
support `W ⊇ Z^{∼1} ∩ W⁺`, for data `V'` which are regular with the constant `a` and equal the data `V`
of the fields of `Z` on their bonds (fields with a history equal to the given ones in `Z`; the
regularity is `prop:history-regular`(i)).  Then `U ∈ 𝒦_Z`, and `A(w' χ_Z, U) ≥ a_Z` when the
coupling functions `w`, `w'` agree on `Z`. -/
theorem componentFactorExponent_le_of_separated {n : ℕ} {ℓ' : Label C n} (hsep : ℓ'.Separated)
    (hagree : ∀ k ≤ j, ℓ'.Ω k ∩ ℓ.componentNbhd Z 1 = ℓ.Ω k ∩ ℓ.componentNbhd Z 1 ∧
      ℓ'.Λ k ∩ ℓ.componentNbhd Z 1 = ℓ.Λ k ∩ ℓ.componentNbhd Z 1)
    (hZ : (C.pi j ℓ.ord_le).unionSites Z ⊆ ℓ.Z j)
    (W : ℓ'.toDomainSeq.Support c.minimiser.eM₁ heM₁ c.minimiser.R₂)
    (hW : ℓ.componentNbhd Z 1 ∩ ℓ.supportPlus ⊆ W.sites) {V V' : Data G C.toScales}
    (hV' : IsRegularData c.hr ℓ'.toDomainSeq W.sites V' a) (hVV' : ℓ.IsComponentData Z V V')
    {U : SupportField G W.sites} (hU : IsMinimal c.hr ℓ'.toDomainSeq W.sites c.hG c.a₀v V' U)
    (hax : ℓ'.toDomainSeq.IsAxialGaugeOn W.sites c.𝔱 c.hr V' U) {w w' : Site C.size → ℝ}
    (hw : ∀ x ∈ (C.pi j ℓ.ord_le).unionSites Z, w x = w' x) :
    U.extend V'.background ∈ ℓ.componentConfigs Z c heM₁ a V ∧
      ℓ.componentFactorExponent Z c heM₁ a w V ≤
        ENNReal.ofReal (regionAction w' (plaquettesIn ((C.pi j ℓ.ord_le).unionSites Z))
          (U.extend V'.background).toConfig) := by
  have hU' := mem_componentConfigs ((Nat.le_add_right _ 2).trans c.eMc_add_two_le) W hW
    (agreeIn_componentNbhd_of_separated hsep hagree hZ) hV' hVV' hU hax
  exact ⟨hU', componentFactorExponent_le_of_eqOn hw hU'⟩

end Label

/-! ### The factors after a step: `lem:component-factor-monotone`(ii) -/

namespace Label

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1)) {Z : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The new domain of a step does not meet `Z^{∼1}`** for a union `Z ⊆ Z_n` of cubes: it lies at
the distance `8 M R_{n+1} a_{n+1}` from `Z_n` (Core, `eq:new-omega`). -/
theorem disjoint_step_Ω_succ_componentNbhd (hZ : (C.pi n ℓ.ord_le).unionSites Z ⊆ ℓ.Z n) :
    Disjoint ((ℓ.step σ hLR).Ω (n + 1)) (ℓ.componentNbhd Z 1) := by
  have h := ℓ.distGE_Z_of_mem_newRegions σ.region.2
  rw [← step_Ω_succ σ hLR] at h
  exact CubeGrid.disjoint_enlargeSites_of_distGE (h.mono le_rfl Subset.rfl hZ)
    (CubeSystem.two_mul_r_side_le hk)

/-- **The sequence of the label of a step agrees with that of the old label on `Z^{∼1}`**, for a
union `Z ⊆ Z_n` of cubes: a step changes the domain of its new order only, and that does not meet
`Z^{∼1}`. -/
theorem step_agreeIn_componentNbhd (hZ : (C.pi n ℓ.ord_le).unionSites Z ⊆ ℓ.Z n) :
    (ℓ.step σ hLR).toDomainSeq.AgreeIn ℓ.toDomainSeq (ℓ.componentNbhd Z 1) := fun k ↦ by
  change (ℓ.step σ hLR).Ω k ∩ _ = ℓ.Ω k ∩ _
  rcases eq_or_ne k (n + 1) with rfl | hk'
  · rw [ℓ.Ω_of_lt _ n.lt_succ_self, empty_inter,
      disjoint_iff_inter_eq_empty.1 (disjoint_step_Ω_succ_componentNbhd σ hLR hZ)]
  · rw [step_Ω_of_ne σ hLR hk']

/-- **`Z^{∼1} ⊆ 𝒳^{∼1}`** for a union `Z` of cubes of `π_n` in a union `𝒳` of cubes of `π_{n+1}`:
the grid `𝗋_{n+1}` is coarser than `𝗋_n` (`CubeSystem.r_side_dvd_r_of_le`). -/
theorem componentNbhd_subset_step {𝒳 : Finset (C.pi (n + 1) hk).Idx}
    (hZX : (C.pi n ℓ.ord_le).unionSites Z ⊆ (C.pi (n + 1) hk).unionSites 𝒳) :
    ℓ.componentNbhd Z 1 ⊆ (ℓ.step σ hLR).componentNbhd 𝒳 1 :=
  (CubeGrid.enlargeSites_mono _ 1 hZX).trans
    (CubeGrid.enlargeSites_subset_of_dvd (C.r_side_dvd_r_of_le n.le_succ hk) le_rfl _)

variable {σ hLR} in
/-- **The fields of `𝒳` contain those of `Z`** (Core, the proof of
`lem:component-factor-monotone`(ii)): data equal to `V` on the bonds of the fields of a union `𝒳`
of cubes of the label of a step are equal to `V` on the bonds of the fields of a union `Z ⊆ 𝒳 ∩ Z_n`
of cubes of the old label.  The bonds of the layers `Γ_k`, `k < n`, are those of both labels; the
bonds of `T^{(n)}` with an end in `Z` have no end in the new domain `Ω_{n+1}`, and those with an
end in `Ω_n` are bonds of the layer `Γ_n` of the new label. -/
theorem IsComponentData.of_step {𝒳 : Finset (C.pi (n + 1) hk).Idx}
    (hZ : (C.pi n ℓ.ord_le).unionSites Z ⊆ ℓ.Z n)
    (hZX : (C.pi n ℓ.ord_le).unionSites Z ⊆ (C.pi (n + 1) hk).unionSites 𝒳)
    {V V' : Data G C.toScales} (h : (ℓ.step σ hLR).IsComponentData 𝒳 V V') :
    ℓ.IsComponentData Z V V' := by
  refine ⟨fun k hkn b hb ↦ h.1 k (by omega) b ?_, fun b hb ↦ h.1 n n.lt_succ_self b ?_⟩
  · obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    refine mem_inter.2 ⟨?_, Scales.bondsMeeting_mono hZX hb₂⟩
    rw [DomainSeq.layerBonds_eq_sdiff, toDomainSeq_Ω] at hb₁ ⊢
    rwa [step_Ω_of_ne σ hLR (by omega), step_Ω_of_ne σ hLR (by omega)]
  · obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    have hbZ := (mem_componentBonds.1 hb₁).1
    refine mem_inter.2 ⟨?_, Scales.bondsMeeting_mono hZX hbZ⟩
    rw [DomainSeq.layerBonds_eq_sdiff, toDomainSeq_Ω] at hb₂ ⊢
    refine mem_sdiff.2 ⟨?_, fun hb' ↦ ?_⟩
    · rw [step_Ω_of_ne σ hLR n.succ_ne_self.symm]
      exact (mem_sdiff.1 hb₂).1
    have hw := Scales.mem_bondsWithin_enlargeSites_of_mem_bondsMeeting
      (g := C.r n ℓ.ord_le) (Nat.le_of_dvd (C.r n ℓ.ord_le).side_pos (C.cells_side_dvd_r _)) hbZ
    rw [Scales.mem_bondsWithin] at hw
    have hd := disjoint_step_Ω_succ_componentNbhd σ hLR hZ
    rcases Scales.mem_bondsMeeting.1 hb' with h' | h'
    exacts [disjoint_left.1 hd h' hw.1, disjoint_left.1 hd h' hw.2]

variable [NeZero N] [CompactSpace G.carrier] {c : DensityConstants C G}
  {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k}
  {a : ℝ}

/-- **`𝒦_𝒳 ⊆ 𝒦_Z`** (Core, `lem:component-factor-monotone`(ii)): for a union `𝒳` of cubes of
the label of a step and a union `Z ⊆ 𝒳 ∩ Z_n` of cubes of the old label, at the same data of the
fields. -/
theorem componentConfigs_step_subset {𝒳 : Finset (C.pi (n + 1) hk).Idx}
    (hZ : (C.pi n ℓ.ord_le).unionSites Z ⊆ ℓ.Z n)
    (hZX : (C.pi n ℓ.ord_le).unionSites Z ⊆ (C.pi (n + 1) hk).unionSites 𝒳)
    (V : Data G C.toScales) :
    (ℓ.step σ hLR).componentConfigs 𝒳 c heM₁ a V ⊆ ℓ.componentConfigs Z c heM₁ a V := by
  rintro U ⟨e, he, D, W, V', U', hMc, hW, hD, hV', hVV', hU', hax, rfl⟩
  have hsub := componentNbhd_subset_step σ hLR hZX
  have hW' : ℓ.componentNbhd Z 1 ∩ ℓ.supportPlus ⊆ W.sites := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : (C.pi 0 ℓ.ord_le).unionSites Z = ∅ := by
        rwa [ℓ.Z_zero, subset_empty] at hZ
      rw [componentNbhd, h0, CubeGrid.enlargeSites_empty, empty_inter]
      exact empty_subset _
    · have hs : (ℓ.step σ hLR).supportPlus = ℓ.supportPlus := by
        rw [(ℓ.step σ hLR).supportPlus_of_one_le n.succ_pos, ℓ.supportPlus_of_one_le hn,
          step_Ω_of_ne σ hLR (by omega)]
      exact (inter_subset_inter hsub hs.ge).trans hW
  exact mem_componentConfigs hMc W hW'
    ((hD.mono hsub).trans (step_agreeIn_componentNbhd σ hLR hZ)) hV' (hVV'.of_step hZ hZX) hU' hax

/-- **The coupling functions of the orders `n` and `n + 1` agree on `Z_n`** (Core, the proof of
`lem:component-factor-monotone`(ii)): they differ by `(g_n^{-2} - g_{n+1}^{-2}) φ_{n+1}`, and the
cut-off function `φ_{n+1}` vanishes outside `Λ_{n+1} ⊆ Ω_{n+1} ⊆ Λ_n`. -/
theorem invCouplingSq_succ_eq_of_mem_Z {g : ℕ → ℝ} {φ : ℕ → Site C.size → ℝ}
    (hφ : (ℓ.step σ hLR).IsCutoff (n + 1) hk (φ (n + 1))) {x : Site C.size} (hx : x ∈ ℓ.Z n) :
    invCouplingSq g φ (n + 1) x = invCouplingSq g φ n x := by
  have hx' : x ∉ (ℓ.step σ hLR).Λ (n + 1) := fun h ↦ mem_compl.1 hx <| by
    have h' := (ℓ.step σ hLR).Ω_succ_subset_Λ n ((ℓ.step σ hLR).Λ_subset_Ω _ h)
    rwa [step_Λ_of_ne σ hLR n.succ_ne_self.symm] at h'
  rw [invCouplingSq_succ, hφ.eq_zero x hx', mul_zero, sub_zero]

/-- **`lem:component-factor-monotone`(ii)** (Core): for a component `𝒳` of `Z_{n+1}` of the label of
a step and components `Z` of `Z_n` in it, at coupling functions `w` of the order `n` and `w'` of the
order `n + 1` which agree on these components (`invCouplingSq_succ_eq_of_mem_Z`) and with `w' ≥ 0`
on `𝒳` (`invCouplingSq_nonneg`), `a_𝒳 ≥ ∑_Z a_Z + inf_{U ∈ 𝒦_𝒳} A(w' χ, U)`, `χ` the indicator
of the plaquettes of `𝒳` which are plaquettes of none of the `Z`.  The family of components is
any; the Core takes all the components of `Z_n` in `𝒳`. -/
theorem sum_componentFactorExponent_add_le_step (𝒳 : Finset (C.pi (n + 1) hk).Idx)
    (Zs : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (hZs : ∀ Z ∈ Zs, Z ∈ ℓ.largeComponents ∧
      (C.pi n ℓ.ord_le).unionSites Z ⊆ (C.pi (n + 1) hk).unionSites 𝒳)
    {w w' : Site C.size → ℝ}
    (hw : ∀ Z ∈ Zs, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites Z, w x = w' x)
    (hw₀ : ∀ x ∈ (C.pi (n + 1) hk).unionSites 𝒳, 0 ≤ w' x) (V : Data G C.toScales) :
    ∑ Z ∈ Zs, ℓ.componentFactorExponent Z c heM₁ a w V +
        infRegionAction ((ℓ.step σ hLR).componentConfigs 𝒳 c heM₁ a V) w'
          (plaquettesIn ((C.pi (n + 1) hk).unionSites 𝒳) \
            Zs.biUnion fun Z ↦ plaquettesIn ((C.pi n ℓ.ord_le).unionSites Z)) ≤
      (ℓ.step σ hLR).componentFactorExponent 𝒳 c heM₁ a w' V := by
  have hbase {Y : Finset (Site C.size)} {p} (hp : p ∈ plaquettesIn Y) : p.1 ∈ Y :=
    (mem_plaquettesIn.1 hp).2 (mem_plaqCorners_self p.1 p.2.1 p.2.2)
  refine sum_infRegionAction_add_le Zs _ (fun _ ↦ w) _
    (fun Z hZ ↦ componentConfigs_step_subset σ hLR
      (unionSites_subset_Z_of_mem_largeComponents (hZs Z hZ).1) (hZs Z hZ).2 V)
    (fun Z hZ ↦ plaquettesIn_mono (hZs Z hZ).2) ?_ (fun Z hZ p hp ↦ hw Z hZ p.1 (hbase hp))
    fun p hp ↦ hw₀ p.1 (hbase hp)
  intro Z hZ Z' hZ' hne
  exact disjoint_left.2 fun p hp hp' ↦ disjoint_left.1
    (disjoint_unionSites_of_mem_largeComponents (hZs Z hZ).1 (hZs Z' hZ').1 hne) (hbase hp)
    (hbase hp')

end Label

end WilsonLoop

end CoreLean
