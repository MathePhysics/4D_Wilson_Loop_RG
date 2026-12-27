module

public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.PiFinsetUnion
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

* `MeasureTheory.Measure.chainDomain`: the points whose images pass through the domains.
* `MeasureTheory.Measure.piFinsetUnionSplit`: the variables indexed by `A = P ∪ I` as the pair of
  those of `P` and those of `I`.
* `MeasureTheory.Measure.piFinsetUnionSkew`: the variables of `I` replaced by those of `O`, as a
  function of the variables of `P ∪ I`.

## Main statements

* `MeasureTheory.Measure.IsChangeOfVariables.restrict_image`: the restriction to a part of a domain
  of injectivity.
* `MeasureTheory.Measure.isChangeOfVariables_restrict_iff_indicator`: a restriction of the source
  is the indicator in the density.
* `MeasureTheory.Measure.IsChangeOfVariables.piecewise`, `Measurable.piecewise_of_restrict`: a
  change of variables on `D` may be changed off `D`, and a map measurable on `D` continued
  measurably; so a map which is only measurable on its domain is a step of a chain.
* `MeasureTheory.Measure.isChangeOfVariables_chain`: a chain of changes of variables;
  `isChangeOfVariables_chain_of_standardBorel`: with the images measurable by Lusin–Souslin.
* `MeasureTheory.Measure.isChangeOfVariables_piFinsetUnionSkew`, `Set.injOn_piFinsetUnionSkew`: a
  change of variables of some of finitely many variables, measurable in the others, which are its
  parameter.
* `MeasurableSet.image_prodMk_of_injOn`: the image of a Borel set under `(p, x) ↦ (p, ψ p x)` with
  injective `ψ p` is Borel (Lusin–Souslin), the measurability which
  `isChangeOfVariables_piFinsetUnionSkew` asks for.

Mathlib candidate, next to `Mathlib/MeasureTheory/Measure/ChangeOfVariables.lean` (see
`ChangeOfVariables.lean` here).
-/

@[expose] public section

open Function Set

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

/-- **A change of variables on `D` does not see the map off `D`.** -/
theorem IsChangeOfVariables.piecewise {D : Set α} [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (h : IsChangeOfVariables φ (μ.restrict D) d ν) (g : α → β) :
    IsChangeOfVariables (D.piecewise φ g) (μ.restrict D) d ν :=
  h.congr_map <| (withDensity_absolutelyContinuous _ _).ae_le <|
    (ae_restrict_mem hD).mono fun _ hx ↦ (piecewise_eq_of_mem _ _ _ hx).symm

end Restrict

/-! ### Chains -/

section Chain

variable {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)] {N : ℕ} {π : ∀ m, Measure (X m)}
  {f : ∀ m, X (m + 1) → X m} {d : ∀ m, X (m + 1) → ℝ≥0∞} {D : ∀ m, Set (X (m + 1))}
  {Φ : ∀ m, X N → X m}

omit [∀ m, MeasurableSpace (X m)] in
/-- **The domain of a chain from `m`**: the points `x` with `Φ (k + 1) x ∈ D k` for `m ≤ k < N`,
whose images pass through the domains of the steps `m, …, N - 1`. -/
def chainDomain (Φ : ∀ m, X N → X m) (D : ∀ m, Set (X (m + 1))) (m : ℕ) : Set (X N) :=
  {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k}

omit [∀ m, MeasurableSpace (X m)] in
@[simp]
theorem chainDomain_self : chainDomain Φ D N = univ := by
  simp [chainDomain]

omit [∀ m, MeasurableSpace (X m)] in
theorem chainDomain_of_lt {m : ℕ} (hm : m < N) :
    chainDomain Φ D m = Φ (m + 1) ⁻¹' D m ∩ chainDomain Φ D (m + 1) := by
  ext x
  simp only [chainDomain, mem_ofPred_eq, mem_inter_iff, mem_preimage, Finset.mem_Ico]
  refine ⟨fun h ↦ ⟨h m ⟨le_rfl, hm⟩, fun k hk ↦ h k ⟨by omega, hk.2⟩⟩, fun h k hk ↦ ?_⟩
  rcases hk.1.eq_or_lt with rfl | hlt
  · exact h.1
  · exact h.2 k ⟨hlt, hk.2⟩

/-- The composites of a chain of measurable maps are measurable. -/
theorem measurable_chain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hf : ∀ m < N, Measurable (f m)) {m : ℕ} (hm : m ≤ N) : Measurable (Φ m) := by
  induction hm using Nat.decreasingInduction with
  | self => rw [hΦN]; exact measurable_id
  | of_succ m hmN ih => rw [hΦ m hmN]; exact (hf m hmN).comp ih

/-- **The domain of a chain is Borel.** -/
theorem measurableSet_chainDomain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hf : ∀ m < N, Measurable (f m)) (hD : ∀ m < N, MeasurableSet (D m)) (m : ℕ) :
    MeasurableSet (chainDomain Φ D m) := by
  simp only [chainDomain, ofPred_forall]
  exact Finset.measurableSet_biInter _ fun k hk ↦
    measurable_chain hΦN hΦ hf (Finset.mem_Ico.1 hk).2 (hD k (Finset.mem_Ico.1 hk).2)

omit [∀ m, MeasurableSpace (X m)] in
/-- **A chain of injective maps is injective** on its domain. -/
theorem injOn_chain (hΦN : Φ N = id) (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1))
    (hinj : ∀ m < N, InjOn (f m) (D m)) {m : ℕ} (hm : m ≤ N) :
    InjOn (Φ m) (chainDomain Φ D m) := by
  induction hm using Nat.decreasingInduction with
  | self => rw [hΦN]; exact injective_id.injOn
  | of_succ m hmN ih =>
    rw [chainDomain_of_lt hmN, hΦ m hmN]
    intro x hx y hy h
    exact ih hx.2 hy.2 (hinj m hmN hx.1 hy.1 h)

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

end Chain

end MeasureTheory.Measure

/-- **A map measurable on a measurable set, continued by a measurable map, is measurable.** -/
theorem Measurable.piecewise_of_restrict {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → β} {D : Set α} [DecidablePred (· ∈ D)] (hD : MeasurableSet D)
    (hf : Measurable (D.domRestrict f)) (hg : Measurable g) : Measurable (D.piecewise f g) :=
  measurable_of_restrict_of_restrict_compl hD (by rwa [Set.domRestrict_piecewise])
    (by rw [Set.domRestrict_piecewise_compl]; exact hg.comp measurable_subtype_coe)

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

/-! ### A step on finitely many variables -/

namespace MeasureTheory.Measure

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {A A' P I O : Finset ι}

/-- **The variables indexed by `A = P ∪ I` as the pair of those of `P` and those of `I`**, for
disjoint `P` and `I`: `(MeasurableEquiv.piFinsetUnion α hPI).symm` along `A = P ∪ I`
(`piFinsetUnionSplit_eq`). -/
def piFinsetUnionSplit (hA : A = P ∪ I) (hPI : Disjoint P I) :
    ((i : ↥A) → α i) ≃ᵐ ((i : ↥P) → α i) × ((i : ↥I) → α i) where
  toFun v := (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
    Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v)
  invFun q i := if h : (i : ι) ∈ P then q.1 ⟨i.1, h⟩ else
    q.2 ⟨i.1, (Finset.mem_union.1 (hA.le i.2)).resolve_left h⟩
  left_inv v := by
    funext i
    by_cases h : i.1 ∈ P <;> simp [h, Finset.restrict₂]
  right_inv q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · simp [Finset.restrict₂, i.2]
    · simp [Finset.restrict₂, Finset.disjoint_right.1 hPI i.2]
  measurable_toFun :=
    (Finset.measurable_restrict₂ _).prodMk (Finset.measurable_restrict₂ _)
  measurable_invFun := by
    refine measurable_pi_iff.2 fun i ↦ ?_
    by_cases h : i.1 ∈ P
    · simp only [Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_fst
    · simp only [Equiv.coe_fn_symm_mk, h, ↓reduceDIte]
      exact (measurable_pi_apply _).comp measurable_snd

theorem piFinsetUnionSplit_apply (hA : A = P ∪ I) (hPI : Disjoint P I) (v : (i : ↥A) → α i) :
    piFinsetUnionSplit hA hPI v = (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
      Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) :=
  rfl

theorem piFinsetUnionSplit_symm_apply_of_mem_left (hA : A = P ∪ I) (hPI : Disjoint P I)
    (q : ((i : ↥P) → α i) × ((i : ↥I) → α i)) {i : ι} (hi : i ∈ P) (hiA : i ∈ A) :
    (piFinsetUnionSplit hA hPI).symm q ⟨i, hiA⟩ = q.1 ⟨i, hi⟩ :=
  dite_eq_left hi

theorem piFinsetUnionSplit_symm_apply_of_mem_right (hA : A = P ∪ I) (hPI : Disjoint P I)
    (q : ((i : ↥P) → α i) × ((i : ↥I) → α i)) {i : ι} (hi : i ∈ I) (hiA : i ∈ A) :
    (piFinsetUnionSplit hA hPI).symm q ⟨i, hiA⟩ = q.2 ⟨i, hi⟩ :=
  dite_eq_right (Finset.disjoint_right.1 hPI hi)

theorem piFinsetUnionSplit_eq (hPI : Disjoint P I) :
    (piFinsetUnionSplit rfl hPI : ((i : ↥(P ∪ I)) → α i) ≃ᵐ _) =
      (MeasurableEquiv.piFinsetUnion α hPI).symm := by
  refine MeasurableEquiv.ext (funext fun v ↦ ?_)
  exact (Equiv.piFinsetUnion_symm_apply α hPI v).symm

/-- **The split of the variables preserves the product measures.** -/
theorem measurePreserving_piFinsetUnionSplit (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]
    (hA : A = P ∪ I) (hPI : Disjoint P I) :
    MeasurePreserving (piFinsetUnionSplit hA hPI) (Measure.pi fun i : ↥A ↦ ν i)
      ((Measure.pi fun i : ↥P ↦ ν i).prod (Measure.pi fun i : ↥I ↦ ν i)) := by
  subst hA
  rw [piFinsetUnionSplit_eq]
  exact (measurePreserving_piFinsetUnion hPI ν).symm _

/-- **Some of finitely many variables replaced by others**: the variables indexed by `A = P ∪ I`
become those indexed by `A' = P ∪ O`; those of `P` are kept, and those of `O` are `ψ p x`, `p` and
`x` the values of those of `P` and of `I`.  It is the map of a step of a chain on finitely many
variables (`isChangeOfVariables_piFinsetUnionSkew`). -/
def piFinsetUnionSkew (hA : A = P ∪ I) (hA' : A' = P ∪ O) (hPI : Disjoint P I)
    (hPO : Disjoint P O) (ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i) :
    ((i : ↥A) → α i) → (i : ↥A') → α i :=
  (piFinsetUnionSplit hA' hPO).symm ∘ (fun q ↦ (q.1, ψ q.1 q.2)) ∘ piFinsetUnionSplit hA hPI

variable {hA : A = P ∪ I} {hA' : A' = P ∪ O} {hPI : Disjoint P I} {hPO : Disjoint P O}
  {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}

theorem piFinsetUnionSkew_apply_of_mem_left (v : (i : ↥A) → α i) {i : ι} (hi : i ∈ P)
    (hiA : i ∈ A) (hiA' : i ∈ A') :
    piFinsetUnionSkew hA hA' hPI hPO ψ v ⟨i, hiA'⟩ = v ⟨i, hiA⟩ :=
  piFinsetUnionSplit_symm_apply_of_mem_left _ _ _ hi _

theorem piFinsetUnionSkew_apply_of_mem_right (v : (i : ↥A) → α i) {i : ι} (hi : i ∈ O)
    (hiA' : i ∈ A') :
    piFinsetUnionSkew hA hA' hPI hPO ψ v ⟨i, hiA'⟩ =
      ψ (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v)
        (Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ⟨i, hi⟩ :=
  piFinsetUnionSplit_symm_apply_of_mem_right _ _ _ hi _

theorem measurable_piFinsetUnionSkew (hψ : Measurable (uncurry ψ)) :
    Measurable (piFinsetUnionSkew hA hA' hPI hPO ψ) :=
  (piFinsetUnionSplit hA' hPO).symm.measurable.comp
    ((measurable_fst.prodMk hψ).comp (piFinsetUnionSplit hA hPI).measurable)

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
  set e := piFinsetUnionSplit (α := α) hA hPI
  set e' := piFinsetUnionSplit (α := α) hA' hPO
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

end MeasureTheory.Measure

open MeasureTheory.Measure in
/-- **The map of `isChangeOfVariables_piFinsetUnionSkew` is injective on its domain** if the maps
`ψ p` are injective on the sections of the domain. -/
theorem Set.injOn_piFinsetUnionSkew {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] {A A' P I O : Finset ι} {hA : A = P ∪ I} {hA' : A' = P ∪ O}
    {hPI : Disjoint P I} {hPO : Disjoint P O}
    {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}
    {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))} (hinj : ∀ p, InjOn (ψ p) (Prod.mk p ⁻¹' D)) :
    InjOn (piFinsetUnionSkew hA hA' hPI hPO ψ) (piFinsetUnionSplit hA hPI ⁻¹' D) := by
  intro v hv w hw h
  have h' := congrArg (piFinsetUnionSplit hA' hPO) h
  simp only [piFinsetUnionSkew, Function.comp_apply, MeasurableEquiv.apply_symm_apply,
    Prod.mk.injEq] at h'
  refine (piFinsetUnionSplit hA hPI).injective (Prod.ext h'.1 ?_)
  have hv' : (piFinsetUnionSplit hA hPI v).2 ∈ Prod.mk (piFinsetUnionSplit hA hPI v).1 ⁻¹' D := hv
  have hw' : (piFinsetUnionSplit hA hPI w).2 ∈ Prod.mk (piFinsetUnionSplit hA hPI v).1 ⁻¹' D := by
    rw [mem_preimage, h'.1]; exact hw
  exact hinj _ hv' hw' (by rw [h'.2, h'.1])
