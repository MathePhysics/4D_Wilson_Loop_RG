module

public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.PiFinsetUnion
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.Chain
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables

/-!
# Chains of changes of variables

A change of variables `φ` from `μ` restricted to a set `D` on which it is injective restricts to
every measurable part `D ∩ S` of `D`: it carries `μ` on `D ∩ S` to the target on the image
`φ '' (D ∩ S)` (`IsChangeOfVariables.restrict_image`).  With it changes of variables chain: if
`f m : X (m + 1) → X m`, `m < N`, carries `π (m + 1)` on `D m` with the density `d m` to `π m` on
`f m '' D m`, injectively on `D m`, then the composite `Φ m = f m ∘ ⋯ ∘ f (N - 1)` carries `π N`, on
the set of the points whose images pass through the domains `D k` (`chainDomain`), with the product
of the densities along the chain, to `π m` on the image of that set (`isChangeOfVariables_chain`).
This is the form in which the changes of variables of the stages of the operation `𝐑` on a
component are composed (Core, `lem:stage-coordinates`(iii), `thm:r-operation`(v)).

A step of such a chain on finitely many variables changes some of them and keeps the others, on
which it may depend: `piFinsetUnionSkew` replaces the variables of `I` by those of `O` and keeps
those of `P`, and it is a change of variables if it is one for almost every value of the variables
of `P` (`isChangeOfVariables_piFinsetUnionSkew`).

## Main definitions

* `MeasurableEquiv.piFinsetUnionSplit`: the variables indexed by `A = P ∪ I` as the pair of
  those of `P` and those of `I` (`Equiv.piFinsetUnionSplit`).

The maps of the chains (`Function.chainComp`, `Function.chainDomain`) and of the steps
(`Function.piFinsetUnionSkew`) are in `ForMathlib/Logic/Function/Chain.lean` and
`ForMathlib/Data/Finset/PiFinsetUnion.lean`.

## Main statements

* `MeasureTheory.Measure.IsChangeOfVariables.restrict_image`: the restriction to a part of a domain
  of injectivity.
* `MeasureTheory.Measure.isChangeOfVariables_restrict_iff_indicator`: a restriction of the source
  is the indicator in the density.
* `MeasureTheory.Measure.IsChangeOfVariables.congr_map_restrict`,
  `MeasureTheory.Measure.IsChangeOfVariables.congr_density_restrict`: on a restricted source the
  map and the density matter on the domain only.
* `MeasureTheory.Measure.IsChangeOfVariables.comp_measurePreserving`,
  `MeasureTheory.Measure.IsChangeOfVariables.transport`: a change of variables composed with
  measure-preserving embeddings of the source and the target, with
  `MeasurableEmbedding.map_withDensity_comp`; no measurability of the density is asked.
* `MeasureTheory.Measure.IsChangeOfVariables.piecewise`, `Measurable.piecewise_of_restrict`: a
  change of variables on `D` may be changed off `D`, and a map measurable on `D` continued
  measurably; so a map which is only measurable on its domain is a step of a chain.
* `MeasureTheory.Measure.isChangeOfVariables_chain`: a chain of changes of variables;
  `isChangeOfVariables_chain_of_standardBorel`: with the images measurable by Lusin–Souslin.
* `MeasureTheory.Measure.isChangeOfVariables_piFinsetUnionSkew`: a change of variables of some of
  finitely many variables, measurable in the others, which are its parameter;
  `isChangeOfVariables_piFinsetUnionSkew_of_standardBorel`: with the image measurable by
  Lusin–Souslin.
* `measurable_chain_uncurry`, `measurableSet_chainDomain_uncurry`,
  `measurable_piFinsetUnionSkew_uncurry`: measurability of measurable families of chains and steps,
  in the parameter and the point jointly; `measurableSet_image_chainDomain_uncurry`: the images of
  the domains of a family of injective chains are Borel jointly (Lusin–Souslin).
  `measurable_chain`, `measurableSet_chainDomain`, `measurable_piFinsetUnionSkew`: their cases
  without a parameter; `MeasureTheory.measurePreserving_piFinsetUnionSplit`.
* `MeasurableSet.of_setOf_mem_prod`: the members of a Borel family of sets are Borel;
  `MeasurableSet.setOf_mem_prod_comp`, `Measurable.uncurry_comp_left`: Borel families of sets and
  of maps along a measurable map of the parameter.
* `MeasurableSet.image_prodMk_of_injOn`: the image of a Borel set under `(p, x) ↦ (p, ψ p x)` with
  injective `ψ p` is Borel (Lusin–Souslin), the measurability which
  `isChangeOfVariables_piFinsetUnionSkew` asks for.

Mathlib candidate, next to `Mathlib/MeasureTheory/Measure/ChangeOfVariables.lean` (see
`ChangeOfVariables.lean` here).

## Implementation notes

`MeasurableEmbedding.map_withDensity_comp` belongs next to
`MeasureTheory.Measure.map_withDensity_comp` and `MeasureTheory.Measure.map_withDensity_comp₀`
(`WithDensityMap.lean`), and
`IsChangeOfVariables.comp_measurePreserving` and `IsChangeOfVariables.transport` are general API of
`ChangeOfVariables.lean`.  They are kept here because those two files have several hundred
dependent modules in this project, which a move would rebuild.
-/

@[expose] public section

open Function MeasureTheory Set

open scoped ENNReal

namespace MeasureTheory.Measure

section Restrict

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {φ : α → β} {μ : Measure α}
  {d : α → ℝ≥0∞} {ν : Measure β}

/-- **A restriction of the source is the indicator in the density.** -/
theorem isChangeOfVariables_restrict_iff_indicator {S : Set α} (hS : MeasurableSet S) :
    IsChangeOfVariables φ (μ.restrict S) d ν ↔ IsChangeOfVariables φ μ (S.indicator d) ν := by
  have e := withDensity_indicator (μ := μ) hS d
  exact ⟨fun h ↦ ⟨by rw [e]; exact h.aemeasurable, by rw [e]; exact h.map_withDensity⟩,
    fun h ↦ ⟨by rw [← e]; exact h.aemeasurable, by rw [← e]; exact h.map_withDensity⟩⟩

/-- **A change of variables restricts to a part of a domain of injectivity**: if `φ` carries `μ`
on `D` with the density `d` to `ν` and is injective on `D`, it carries `μ` on `D ∩ S` to `ν` on
`φ '' (D ∩ S)`. -/
theorem IsChangeOfVariables.restrict_image [SFinite μ] {D S : Set α}
    (h : IsChangeOfVariables φ (μ.restrict D) d ν) (hφ : Measurable φ) (hinj : InjOn φ D)
    (hS : MeasurableSet (φ '' (D ∩ S))) :
    IsChangeOfVariables φ (μ.restrict (D ∩ S)) d (ν.restrict (φ '' (D ∩ S))) := by
  have h' := h.restrict_preimage hS
  rwa [restrict_restrict (hφ hS), hinj.preimage_image_inter inter_subset_left] at h'

/-- **A change of variables on `D` and a map which agrees with it on `D`**: the map matters on the
domain only. -/
theorem IsChangeOfVariables.congr_map_restrict {D : Set α} (hD : MeasurableSet D)
    (h : IsChangeOfVariables φ (μ.restrict D) d ν) {φ' : α → β} (hφ : EqOn φ φ' D) :
    IsChangeOfVariables φ' (μ.restrict D) d ν :=
  h.congr_map <| (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_restrict_mem hD).mono fun _ hx ↦ hφ hx

/-- **A change of variables on `D` and a density which agrees with it on `D`**: the density matters
on the domain only. -/
theorem IsChangeOfVariables.congr_density_restrict {D : Set α} (hD : MeasurableSet D)
    (h : IsChangeOfVariables φ (μ.restrict D) d ν) {d' : α → ℝ≥0∞} (hd : EqOn d d' D) :
    IsChangeOfVariables φ (μ.restrict D) d' ν :=
  h.congr_density <| (ae_restrict_mem hD).mono fun _ hx ↦ hd hx

/-- **A change of variables on `D` does not see the map off `D`.** -/
theorem IsChangeOfVariables.piecewise {D : Set α} [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (h : IsChangeOfVariables φ (μ.restrict D) d ν) (g : α → β) :
    IsChangeOfVariables (D.piecewise φ g) (μ.restrict D) d ν :=
  h.congr_map_restrict hD fun _ hx ↦ (piecewise_eq_of_mem _ _ _ hx).symm

end Restrict

/-! ### Transport along measurable embeddings -/

section Transport

variable {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSpace δ] {φ : α → β} {μ : Measure α} {d : α → ℝ≥0∞} {ν : Measure β}

/-- **The image of a measure with a density which factors through a measurable embedding**:
`(κ.withDensity (d ∘ e)).map e = (κ.map e).withDensity d`, for any density `d`
(`MeasureTheory.Measure.map_withDensity_comp` asks it to be measurable, and `e` only measurable).
-/
theorem _root_.MeasurableEmbedding.map_withDensity_comp {e : γ → α} (he : MeasurableEmbedding e)
    (κ : Measure γ) (d : α → ℝ≥0∞) :
    (κ.withDensity (d ∘ e)).map e = (κ.map e).withDensity d := by
  ext s hs
  rw [he.map_apply, withDensity_apply _ (he.measurable hs), withDensity_apply _ hs,
    he.restrict_map, he.lintegral_map]
  rfl

/-- **A change of variables after a measure-preserving embedding**: if `φ` carries `d μ` to `ν` and
`e` carries `κ` to `μ`, then `φ ∘ e` carries `(d ∘ e) κ` to `ν`.  The density need not be
measurable. -/
theorem IsChangeOfVariables.comp_measurePreserving (h : IsChangeOfVariables φ μ d ν)
    {κ : Measure γ} {e : γ → α} (he : MeasurableEmbedding e) (hκ : MeasurePreserving e κ μ) :
    IsChangeOfVariables (φ ∘ e) κ (d ∘ e) ν := by
  have hmap : (κ.withDensity (d ∘ e)).map e = μ.withDensity d := by
    rw [he.map_withDensity_comp, hκ.map_eq]
  have hφ : AEMeasurable φ ((κ.withDensity (d ∘ e)).map e) := hmap ▸ h.aemeasurable
  exact ⟨hφ.comp_measurable he.measurable, by
    rw [← AEMeasurable.map_map_of_aemeasurable hφ he.measurable.aemeasurable, hmap,
      h.map_withDensity]⟩

/-- **A change of variables between restricted measures, transported along measure-preserving
embeddings of the source and of the target**: if `φ` carries `μ` on `S` with the density `d` to `ν`
on `T`, `e` carries `κ` to `μ` and `f` carries `ν` to `ρ`, then `f ∘ φ ∘ e` carries `κ` on
`e⁻¹(S)` with the density `d ∘ e` to `ρ` on `f(T)`.  No measurability of `S`, `T` or `d` is
asked. -/
theorem IsChangeOfVariables.transport {S : Set α} {T : Set β}
    (h : IsChangeOfVariables φ (μ.restrict S) d (ν.restrict T)) {κ : Measure γ} {e : γ → α}
    (he : MeasurableEmbedding e) (hκ : MeasurePreserving e κ μ) {ρ : Measure δ} {f : β → δ}
    (hf : MeasurableEmbedding f) (hρ : MeasurePreserving f ν ρ) :
    IsChangeOfVariables (f ∘ φ ∘ e) (κ.restrict (e ⁻¹' S)) (d ∘ e) (ρ.restrict (f '' T)) := by
  have h' := (h.comp_measurePreserving he (hκ.restrict_preimage_emb he S)).map
    hf.measurable.aemeasurable
  rwa [(hρ.restrict_image_emb hf T).map_eq] at h'

end Transport

end MeasureTheory.Measure

/-- **A map measurable on a measurable set, continued by a measurable map, is measurable.** -/
theorem Measurable.piecewise_of_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} {D : Set α} [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (hf : Measurable (D.domRestrict f)) (hg : Measurable g) : Measurable (D.piecewise f g) :=
  measurable_of_restrict_of_restrict_compl hD (by rwa [Set.domRestrict_piecewise])
    (by rw [Set.domRestrict_piecewise_compl]; exact hg.comp measurable_subtype_coe)

/-- **The members of a Borel family of sets are Borel**: if the pairs `(p, x)` with `x ∈ s p` form
a Borel set, each `s p` is Borel (`measurable_prodMk_left`). -/
theorem MeasurableSet.of_setOf_mem_prod {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {s : α → Set γ} (h : MeasurableSet {q : α × γ | q.2 ∈ s q.1}) (p : α) : MeasurableSet (s p) :=
  measurable_prodMk_left h

/-- **A Borel family of sets along a measurable map of the parameter** is a Borel family. -/
theorem MeasurableSet.setOf_mem_prod_comp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {s : β → Set γ} (h : MeasurableSet {q : β × γ | q.2 ∈ s q.1}) {g : α → β}
    (hg : Measurable g) : MeasurableSet {q : α × γ | q.2 ∈ s (g q.1)} :=
  h.preimage ((hg.comp measurable_fst).prodMk measurable_snd)

/-- **A jointly Borel family of maps along a measurable map of the parameter** is jointly
Borel. -/
theorem Measurable.uncurry_comp_left {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {F : β → γ → δ} (hF : Measurable (uncurry F))
    {g : α → β} (hg : Measurable g) : Measurable (uncurry fun p ↦ F (g p)) :=
  hF.comp ((hg.comp measurable_fst).prodMk measurable_snd)

/-- **The graph map of a family of injective maps has Borel images** (Lusin–Souslin): if
`(p, x) ↦ ψ p x` is Borel and each `ψ p` is injective on the section of a Borel set `D` at `p`, then
the image of `D` under `(p, x) ↦ (p, ψ p x)` is Borel, for a standard Borel source. -/
theorem MeasurableSet.image_prodMk_of_injOn {α γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [MeasurableSpace δ] [StandardBorelSpace (α × γ)]
    [MeasurableSpace.CountablySeparated (α × δ)] {ψ : α → γ → δ} {D : Set (α × γ)}
    (hD : MeasurableSet D) (hψ : Measurable (Function.uncurry ψ))
    (hinj : ∀ p, Set.InjOn (ψ p) (Prod.mk p ⁻¹' D)) :
    MeasurableSet ((fun q ↦ (q.1, ψ q.1 q.2)) '' D) :=
  hD.image_of_measurable_injOn (measurable_fst.prodMk hψ) fun q hq q' hq' h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨p, x⟩ := q
    obtain ⟨p', x'⟩ := q'
    dsimp only at h₁ h₂
    subst h₁
    rw [hinj p hq hq' h₂]

/-! ### Chains -/

section Chain

variable {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)] {N : ℕ} {π : ∀ m, Measure (X m)}
  {f : ∀ m, X (m + 1) → X m} {d : ∀ m, X (m + 1) → ℝ≥0∞} {D : ∀ m, Set (X (m + 1))}
  {Φ : ∀ m, X N → X m}

section Family

variable {γ : Type*} [MeasurableSpace γ] {F : γ → ∀ m, X (m + 1) → X m}
  {E : γ → ∀ m, Set (X (m + 1))} {Ψ : γ → ∀ m, X N → X m}

/-- **The composites of a measurable family of chains are measurable** in the parameter and the
point jointly. -/
theorem measurable_chain_uncurry (hΨN : ∀ p, Ψ p N = id)
    (hΨ : ∀ p, ∀ m < N, Ψ p m = F p m ∘ Ψ p (m + 1))
    (hF : ∀ m < N, Measurable (uncurry fun p ↦ F p m)) {m : ℕ} (hm : m ≤ N) :
    Measurable (uncurry fun p ↦ Ψ p m) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    rw [show (uncurry fun p ↦ Ψ p N) = Prod.snd from funext fun ⟨p, x⟩ ↦ by simp [hΨN]]
    exact measurable_snd
  | of_succ m hmN ih =>
    rw [show (uncurry fun p ↦ Ψ p m) =
        fun q ↦ uncurry (fun p ↦ F p m) (q.1, uncurry (fun p ↦ Ψ p (m + 1)) q) from
      funext fun ⟨p, x⟩ ↦ by simp [hΨ p m hmN]]
    exact (hF m hmN).comp (measurable_fst.prodMk ih)

/-- **The domains of a measurable family of chains are Borel** in the parameter and the point
jointly, if those of the steps are. -/
theorem measurableSet_chainDomain_uncurry (hΨN : ∀ p, Ψ p N = id)
    (hΨ : ∀ p, ∀ m < N, Ψ p m = F p m ∘ Ψ p (m + 1))
    (hF : ∀ m < N, Measurable (uncurry fun p ↦ F p m))
    (hE : ∀ m < N, MeasurableSet {q : γ × X (m + 1) | q.2 ∈ E q.1 m}) (m : ℕ) :
    MeasurableSet {q : γ × X N | q.2 ∈ chainDomain (Ψ q.1) (E q.1) m} := by
  rw [show {q : γ × X N | q.2 ∈ chainDomain (Ψ q.1) (E q.1) m} =
      ⋂ k ∈ Finset.Ico m N, (fun q ↦ (q.1, Ψ q.1 (k + 1) q.2)) ⁻¹' {q | q.2 ∈ E q.1 k} by
    ext q; simp [mem_chainDomain]]
  exact Finset.measurableSet_biInter _ fun k hk ↦ (hE k (Finset.mem_Ico.1 hk).2).preimage
    (measurable_fst.prodMk (measurable_chain_uncurry hΨN hΨ hF (Finset.mem_Ico.1 hk).2))

/-- **The images of the domains of a measurable family of injective chains are Borel** in the
parameter and the point jointly (Lusin–Souslin, `MeasurableSet.image_prodMk_of_injOn`), for a
standard Borel source. -/
theorem measurableSet_image_chainDomain_uncurry [StandardBorelSpace (γ × X N)] {m : ℕ}
    [MeasurableSpace.CountablySeparated (γ × X m)] (hΨN : ∀ p, Ψ p N = id)
    (hΨ : ∀ p, ∀ m < N, Ψ p m = F p m ∘ Ψ p (m + 1))
    (hF : ∀ m < N, Measurable (uncurry fun p ↦ F p m))
    (hE : ∀ m < N, MeasurableSet {q : γ × X (m + 1) | q.2 ∈ E q.1 m})
    (hinj : ∀ p, ∀ m < N, InjOn (F p m) (E p m)) (hm : m ≤ N) :
    MeasurableSet {q : γ × X m | q.2 ∈ Ψ q.1 m '' chainDomain (Ψ q.1) (E q.1) m} := by
  have h := (measurableSet_chainDomain_uncurry hΨN hΨ hF hE m).image_prodMk_of_injOn
    (measurable_chain_uncurry hΨN hΨ hF hm) fun p ↦ injOn_chain (hΨN p) (hΨ p) (hinj p) hm
  convert h using 1
  ext ⟨p, y⟩
  simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨p, x, hx, rfl, hy⟩, fun ⟨_, x, hx, rfl, hy⟩ ↦ ⟨x, hx, hy⟩⟩

end Family

/-- The composites of a chain of measurable maps are measurable (`measurable_chain_uncurry`). -/
theorem measurable_chain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hf : ∀ m < N, Measurable (f m)) {m : ℕ} (hm : m ≤ N) : Measurable (Φ m) :=
  (measurable_chain_uncurry (Ψ := fun _ : Unit ↦ Φ) (F := fun _ ↦ f) (fun _ ↦ hΦN) (fun _ ↦ hΦ)
    (fun m hm ↦ (hf m hm).comp measurable_snd) hm).comp (measurable_prodMk_left (x := ()))

/-- **The domain of a chain is Borel** (`measurableSet_chainDomain_uncurry`). -/
theorem measurableSet_chainDomain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hf : ∀ m < N, Measurable (f m)) (hD : ∀ m < N, MeasurableSet (D m)) (m : ℕ) :
    MeasurableSet (chainDomain Φ D m) :=
  (measurableSet_chainDomain_uncurry (Ψ := fun _ : Unit ↦ Φ) (F := fun _ ↦ f) (E := fun _ ↦ D)
    (fun _ ↦ hΦN) (fun _ ↦ hΦ) (fun m hm ↦ (hf m hm).comp measurable_snd)
    (fun m hm ↦ (hD m hm).preimage measurable_snd) m).preimage (measurable_prodMk_left (x := ()))

namespace MeasureTheory.Measure

/-- **A chain of changes of variables** (Core, `lem:stage-coordinates`(iii) at the successive
stages): let `f m : X (m + 1) → X m`, `m < N`, carry `π (m + 1)` on `D m` with the density `d m` to
`π m` on `f m '' D m`, injectively on `D m`, and let `Φ m : X N → X m` be the composites, `Φ N = id`
and `Φ m = f m ∘ Φ (m + 1)`.  Then `Φ m` carries `π N` on the domain of the chain from `m`
(`chainDomain`) with the density `∏_{m ≤ k < N} d k (Φ (k + 1) x)` to `π m` on the image of the
domain.  The images are asked to be measurable; for standard Borel spaces they are
(`isChangeOfVariables_chain_of_standardBorel`). -/
theorem isChangeOfVariables_chain [∀ m, SFinite (π m)] (hΦN : Φ N = id)
    (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1)) (hf : ∀ m < N, Measurable (f m))
    (hd : ∀ m < N, Measurable (d m)) (hD : ∀ m < N, MeasurableSet (D m))
    (hcov : ∀ m < N,
      IsChangeOfVariables (f m) ((π (m + 1)).restrict (D m)) (d m) ((π m).restrict (f m '' D m)))
    (hinj : ∀ m < N, InjOn (f m) (D m))
    (himg : ∀ m ≤ N, MeasurableSet (Φ m '' chainDomain Φ D m)) {m : ℕ} (hm : m ≤ N) :
    IsChangeOfVariables (Φ m) ((π N).restrict (chainDomain Φ D m))
      (fun x ↦ ∏ k ∈ Finset.Ico m N, d k (Φ (k + 1) x))
      ((π m).restrict (Φ m '' chainDomain Φ D m)) := by
  have hΦm {m : ℕ} (hm : m ≤ N) : Measurable (Φ m) := measurable_chain hΦN hΦ hf hm
  induction hm using Nat.decreasingInduction with
  | self =>
    simp only [chainDomain_self, restrict_univ, Finset.Ico_self, Finset.prod_empty, hΦN,
      image_univ, range_id]
    exact (MeasurePreserving.id _).isChangeOfVariables
  | of_succ m hmN ih =>
    set Dm := chainDomain Φ D (m + 1)
    have himg' : Φ m '' chainDomain Φ D m = f m '' (D m ∩ Φ (m + 1) '' Dm) := by
      rw [chainDomain_of_lt hmN, hΦ m hmN, image_comp, inter_comm, image_inter_preimage,
        inter_comm]
    -- the chain from `m + 1`, restricted to the preimage of `D m`
    have h1 := ih.restrict_preimage (hD m hmN)
    rw [restrict_restrict (hΦm hmN (hD m hmN)), restrict_restrict (hD m hmN),
      ← chainDomain_of_lt hmN] at h1
    -- the step `m`, restricted to the image of the chain from `m + 1`
    have h2 := (hcov m hmN).restrict_image (hf m hmN) (hinj m hmN) (S := Φ (m + 1) '' Dm)
      (himg' ▸ himg m hmN.le)
    rw [restrict_restrict_of_subset (image_mono inter_subset_left)] at h2
    have h3 := h2.comp h1 (Finset.measurable_prod _ fun k hk ↦
      (hd k (Finset.mem_Ico.1 hk).2).comp (hΦm (Finset.mem_Ico.1 hk).2)).aemeasurable
      (hd m hmN).aemeasurable
    rw [← hΦ m hmN, ← himg'] at h3
    refine h3.congr_density (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, comp_apply]
    rw [Finset.prod_eq_prod_Ico_succ_bot hmN, mul_comm]

/-- **A chain of changes of variables of standard Borel spaces** (`isChangeOfVariables_chain`): the
images of the domains are Borel by the Lusin–Souslin theorem, the chain being injective there
(`injOn_chain`). -/
theorem isChangeOfVariables_chain_of_standardBorel [∀ m, SFinite (π m)]
    [StandardBorelSpace (X N)] [∀ m, MeasurableSpace.CountablySeparated (X m)] (hΦN : Φ N = id)
    (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1)) (hf : ∀ m < N, Measurable (f m))
    (hd : ∀ m < N, Measurable (d m)) (hD : ∀ m < N, MeasurableSet (D m))
    (hcov : ∀ m < N,
      IsChangeOfVariables (f m) ((π (m + 1)).restrict (D m)) (d m) ((π m).restrict (f m '' D m)))
    (hinj : ∀ m < N, InjOn (f m) (D m)) {m : ℕ} (hm : m ≤ N) :
    IsChangeOfVariables (Φ m) ((π N).restrict (chainDomain Φ D m))
      (fun x ↦ ∏ k ∈ Finset.Ico m N, d k (Φ (k + 1) x))
      ((π m).restrict (Φ m '' chainDomain Φ D m)) :=
  isChangeOfVariables_chain hΦN hΦ hf hd hD hcov hinj (fun k hk ↦
    (measurableSet_chainDomain hΦN hΦ hf hD k).image_of_measurable_injOn
      (measurable_chain hΦN hΦ hf hk) (injOn_chain hΦN hΦ hinj hk)) hm

end MeasureTheory.Measure

end Chain

/-! ### A step on finitely many variables -/

section Step

open Equiv

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {A A' P I O : Finset ι}

/-- **A function on `A = P ∪ I` as the pair of its restrictions to `P` and to `I`**
(`Equiv.piFinsetUnionSplit`), as a measurable equivalence. -/
def MeasurableEquiv.piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ((i : ↥A) → α i) ≃ᵐ ((i : ↥P) → α i) × ((i : ↥I) → α i) where
  toEquiv := Equiv.piFinsetUnionSplit hA hPI
  measurable_toFun :=
    (Finset.measurable_restrict₂ _).prodMk (Finset.measurable_restrict₂ _)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases h : i.1 ∈ P
    · simp only [Equiv.piFinsetUnionSplit, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [Equiv.piFinsetUnionSplit, Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd

@[simp]
theorem MeasurableEquiv.coe_piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ⇑(MeasurableEquiv.piFinsetUnionSplit (α := α) hA hPI) = Equiv.piFinsetUnionSplit hA hPI :=
  rfl

@[simp]
theorem MeasurableEquiv.coe_piFinsetUnionSplit_symm (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ⇑(MeasurableEquiv.piFinsetUnionSplit (α := α) hA hPI).symm =
      (Equiv.piFinsetUnionSplit hA hPI).symm :=
  rfl

/-- **The split of the variables preserves the product measures.** -/
theorem MeasureTheory.measurePreserving_piFinsetUnionSplit (ν : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (ν i)] (hA : A = P ∪ I) (hPI : Disjoint P I) :
    MeasurePreserving (MeasurableEquiv.piFinsetUnionSplit hA hPI) (Measure.pi fun i : ↥A ↦ ν i)
      ((Measure.pi fun i : ↥P ↦ ν i).prod (Measure.pi fun i : ↥I ↦ ν i)) := by
  subst hA
  have h : (MeasurableEquiv.piFinsetUnionSplit rfl hPI : ((i : ↥(P ∪ I)) → α i) ≃ᵐ _) =
      (MeasurableEquiv.piFinsetUnion α hPI).symm :=
    MeasurableEquiv.ext (funext fun v ↦ (Equiv.piFinsetUnion_symm_apply α hPI v).symm)
  rw [h]
  exact (measurePreserving_piFinsetUnion hPI ν).symm _

variable {hA : A = P ∪ I} {hA' : A' = P ∪ O} {hPI : Disjoint P I} {hPO : Disjoint P O}
  {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}

/-- **A measurable family of steps on finitely many variables is measurable** in the parameter and
the variables jointly. -/
theorem measurable_piFinsetUnionSkew_uncurry {γ : Type*} [MeasurableSpace γ]
    {Ψ : γ → ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}
    (hΨ : Measurable (uncurry fun p ↦ uncurry (Ψ p))) :
    Measurable (uncurry fun p ↦ piFinsetUnionSkew hA hA' hPI hPO (Ψ p)) :=
  have he := (MeasurableEquiv.piFinsetUnionSplit hA hPI).measurable.comp measurable_snd
  (MeasurableEquiv.piFinsetUnionSplit hA' hPO).symm.measurable.comp
    ((measurable_fst.comp he).prodMk (hΨ.comp (measurable_fst.prodMk he)))

/-- **A step on finitely many variables is measurable** (`measurable_piFinsetUnionSkew_uncurry`). -/
theorem measurable_piFinsetUnionSkew (hψ : Measurable (uncurry ψ)) :
    Measurable (piFinsetUnionSkew hA hA' hPI hPO ψ) :=
  (measurable_piFinsetUnionSkew_uncurry (Ψ := fun _ : Unit ↦ ψ) (hψ.comp measurable_snd)).comp
    (measurable_prodMk_left (x := ()))

namespace MeasureTheory.Measure

/-- **A change of variables of some of finitely many variables, measurable in the others**: the
variables indexed by `A = P ∪ I` with the product measure of the `ν i`; `piFinsetUnionSkew` keeps
those of `P` and replaces those of `I` by those of `O`, `ψ p` of the variables of `I` at the values
`p` of those of `P`.  If, for almost every `p`, `ψ p` carries the product measure on the section of
`D` at `p` with the density `d p` to the product measure on its image, then the map carries the
product measure on `A` restricted to `D` with the density `d` to the product measure on
`A' = P ∪ O` restricted to the image.  The variables of `P` are the parameter
(`isChangeOfVariables_prodMk`). -/
theorem isChangeOfVariables_piFinsetUnionSkew (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]
    {d : ((i : ↥P) → α i) → ((i : ↥I) → α i) → ℝ≥0∞}
    {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))}
    (hψ : Measurable (uncurry ψ)) (hd : Measurable (uncurry d)) (hD : MeasurableSet D)
    (hT : MeasurableSet ((fun q ↦ (q.1, ψ q.1 q.2)) '' D))
    (hcov : ∀ᵐ p ∂(Measure.pi fun i : ↥P ↦ ν i), IsChangeOfVariables (ψ p)
      ((Measure.pi fun i : ↥I ↦ ν i).restrict (Prod.mk p ⁻¹' D)) (d p)
      ((Measure.pi fun i : ↥O ↦ ν i).restrict (ψ p '' (Prod.mk p ⁻¹' D)))) :
    IsChangeOfVariables (piFinsetUnionSkew hA hA' hPI hPO ψ)
      ((Measure.pi fun i : ↥A ↦ ν i).restrict (piFinsetUnionSplit hA hPI ⁻¹' D))
      (uncurry d ∘ piFinsetUnionSplit hA hPI)
      ((Measure.pi fun i : ↥A' ↦ ν i).restrict
        (piFinsetUnionSkew hA hA' hPI hPO ψ '' (piFinsetUnionSplit hA hPI ⁻¹' D))) := by
  simp only [← MeasurableEquiv.coe_piFinsetUnionSplit]
  set e := MeasurableEquiv.piFinsetUnionSplit (α := α) hA hPI
  set e' := MeasurableEquiv.piFinsetUnionSplit (α := α) hA' hPO
  set S : ((i : ↥P) → α i) × ((i : ↥I) → α i) → ((i : ↥P) → α i) × ((i : ↥O) → α i) :=
    fun q ↦ (q.1, ψ q.1 q.2)
  -- the skew map, with the parameter `p`
  have hS : IsChangeOfVariables S ((Measure.pi fun i : ↥P ↦ ν i).prod
      (Measure.pi fun i : ↥I ↦ ν i)) (D.indicator (uncurry d))
      (((Measure.pi fun i : ↥P ↦ ν i).prod (Measure.pi fun i : ↥O ↦ ν i)).restrict (S '' D)) := by
    refine (isChangeOfVariables_prodMk (κ := Measure.pi fun i : ↥P ↦ ν i)
      (μ := Measure.pi fun i : ↥I ↦ ν i) (ν := Measure.pi fun i : ↥O ↦ ν i) (φ := ψ)
      (d := fun p ↦ (Prod.mk p ⁻¹' D).indicator (d p)) hψ
      (by exact hd.indicator hD) hT (hcov.mono fun p hp ↦ ?_)).congr_density
      (ae_of_all _ fun q ↦ rfl)
    have hsec : Prod.mk p ⁻¹' (S '' D) = ψ p '' (Prod.mk p ⁻¹' D) := by
      ext y
      simp only [mem_preimage, mem_image, Prod.mk.injEq, S]
      exact ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨q.2, by rwa [← h1], h1 ▸ h2⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨(p, x), hx, rfl, h⟩⟩
    rw [hsec, ← isChangeOfVariables_restrict_iff_indicator (measurable_prodMk_left hD)]
    exact hp
  rw [← isChangeOfVariables_restrict_iff_indicator hD] at hS
  -- the equivalences of the variables
  have h1 := (measurePreserving_piFinsetUnionSplit ν hA hPI).restrict_preimage hD
  have h2 := (hS.comp h1.isChangeOfVariables (by fun_prop) (hd.comp_aemeasurable
    measurable_id.aemeasurable)).congr_density (ae_of_all _ fun v ↦ one_mul _)
  have himg : (e'.symm ∘ S ∘ e) '' (e ⁻¹' D) = e'.symm '' (S '' D) := by
    rw [image_comp, image_comp, image_preimage_eq D e.surjective]
  have h3 := ((measurePreserving_piFinsetUnionSplit ν hA' hPO).symm e').restrict_preimage
    (s := e'.symm '' (S '' D)) (e'.symm.measurableSet_image.2 hT)
  rw [e'.symm.preimage_image] at h3
  have hskew : piFinsetUnionSkew hA hA' hPI hPO ψ = e'.symm ∘ S ∘ e := rfl
  rw [hskew, himg]
  exact (h3.isChangeOfVariables.comp h2 (hd.comp e.measurable).aemeasurable
    aemeasurable_const).congr_density (ae_of_all _ fun v ↦ mul_one _)

/-- **A change of variables of some of finitely many variables of standard Borel spaces**
(`isChangeOfVariables_piFinsetUnionSkew`): the image of the domain under `(p, x) ↦ (p, ψ p x)` is
Borel by the Lusin–Souslin theorem (`MeasurableSet.image_prodMk_of_injOn`), the maps `ψ p` being
injective on the sections of the domain. -/
theorem isChangeOfVariables_piFinsetUnionSkew_of_standardBorel (ν : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (ν i)] [StandardBorelSpace (((i : ↥P) → α i) × ((i : ↥I) → α i))]
    [MeasurableSpace.CountablySeparated (((i : ↥P) → α i) × ((i : ↥O) → α i))]
    {d : ((i : ↥P) → α i) → ((i : ↥I) → α i) → ℝ≥0∞}
    {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))}
    (hψ : Measurable (uncurry ψ)) (hd : Measurable (uncurry d)) (hD : MeasurableSet D)
    (hinj : ∀ p, InjOn (ψ p) (Prod.mk p ⁻¹' D))
    (hcov : ∀ᵐ p ∂(Measure.pi fun i : ↥P ↦ ν i), IsChangeOfVariables (ψ p)
      ((Measure.pi fun i : ↥I ↦ ν i).restrict (Prod.mk p ⁻¹' D)) (d p)
      ((Measure.pi fun i : ↥O ↦ ν i).restrict (ψ p '' (Prod.mk p ⁻¹' D)))) :
    IsChangeOfVariables (piFinsetUnionSkew hA hA' hPI hPO ψ)
      ((Measure.pi fun i : ↥A ↦ ν i).restrict (piFinsetUnionSplit hA hPI ⁻¹' D))
      (uncurry d ∘ piFinsetUnionSplit hA hPI)
      ((Measure.pi fun i : ↥A' ↦ ν i).restrict
        (piFinsetUnionSkew hA hA' hPI hPO ψ '' (piFinsetUnionSplit hA hPI ⁻¹' D))) :=
  isChangeOfVariables_piFinsetUnionSkew ν hψ hd hD (hD.image_prodMk_of_injOn hψ hinj) hcov

end MeasureTheory.Measure

end Step
