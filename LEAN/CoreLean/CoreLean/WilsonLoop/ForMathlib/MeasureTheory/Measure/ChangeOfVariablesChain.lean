module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables

/-!
# Chains of changes of variables

A change of variables `φ` from `μ` restricted to a set `D` on which it is injective restricts to
every measurable part `D ∩ S` of `D`: it carries `μ` on `D ∩ S` to the target on the image
`φ '' (D ∩ S)` (`IsChangeOfVariables.restrict_image`).  With it changes of variables chain: if
`f m : X (m + 1) → X m`, `m < N`, carries `π (m + 1)` on `D m` with the density `d m` to `π m` on
`f m '' D m`, injectively on `D m`, then the composite `Φ m = f m ∘ ⋯ ∘ f (N - 1)` carries `π N`, on
the set of the points whose images pass through the domains `D k`, with the product of the
densities along the chain, to `π m` on the image of that set (`isChangeOfVariables_chain`).  This is
the form in which the changes of variables of the stages of the operation `𝐑` on a component are
composed (Core, `lem:stage-coordinates`(iii), `thm:r-operation`(v)).

## Main statements

* `MeasureTheory.Measure.IsChangeOfVariables.restrict_image`: the restriction to a part of a domain
  of injectivity.
* `MeasureTheory.Measure.isChangeOfVariables_restrict_iff_indicator`: a restriction of the source
  is the indicator in the density.
* `MeasureTheory.Measure.isChangeOfVariables_chain`: a chain of changes of variables.
* `MeasureTheory.Measure.isChangeOfVariables_piFinset`, `MeasureTheory.Measure.injOn_piFinset`: a
  change of variables of some of finitely many variables, measurable in the others, which are its
  parameter; the form of one step of a chain on finitely many variables.
* `MeasurableSet.image_prodMk_of_injOn`: the image of a Borel set under `(p, x) ↦ (p, ψ p x)` with
  injective `ψ p` is Borel (Lusin–Souslin), the measurability which `isChangeOfVariables_piFinset`
  asks for.

Mathlib candidate, next to `Mathlib/MeasureTheory/Measure/ChangeOfVariables.lean` (see
`ChangeOfVariables.lean` here).
-/

@[expose] public section

open Function Set

open scoped ENNReal

namespace MeasureTheory.Measure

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

variable {X : ℕ → Type*} [∀ m, MeasurableSpace (X m)] {N : ℕ} {π : ∀ m, Measure (X m)}
  {f : ∀ m, X (m + 1) → X m} {d : ∀ m, X (m + 1) → ℝ≥0∞} {D : ∀ m, Set (X (m + 1))}
  {Φ : ∀ m, X N → X m}

/-- **A chain of changes of variables** (Core, `lem:stage-coordinates`(iii) at the successive
stages): let `f m : X (m + 1) → X m`, `m < N`, carry `π (m + 1)` on `D m` with the density `d m` to
`π m` on `f m '' D m`, injectively on `D m`, and let `Φ m : X N → X m` be the composites, `Φ N = id`
and `Φ m = f m ∘ Φ (m + 1)`.  Then `Φ m` carries `π N`, on the set of the `x` with
`Φ (k + 1) x ∈ D k` for `m ≤ k < N`, with the density `∏_{m ≤ k < N} d k (Φ (k + 1) x)`, to `π m`
on the image of that set.  The images are asked to be measurable; for an injective Borel map of a
standard Borel space they are (`MeasurableSet.image_of_measurable_injOn`). -/
theorem isChangeOfVariables_chain [∀ m, SFinite (π m)] (hΦN : Φ N = id)
    (hΦ : ∀ m < N, Φ m = f m ∘ Φ (m + 1)) (hΦm : ∀ m, Measurable (Φ m))
    (hf : ∀ m < N, Measurable (f m)) (hd : ∀ m < N, Measurable (d m))
    (hD : ∀ m < N, MeasurableSet (D m))
    (hcov : ∀ m < N,
      IsChangeOfVariables (f m) ((π (m + 1)).restrict (D m)) (d m) ((π m).restrict (f m '' D m)))
    (hinj : ∀ m < N, InjOn (f m) (D m))
    (himg : ∀ m ≤ N, MeasurableSet (Φ m '' {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k}))
    {m : ℕ} (hm : m ≤ N) :
    IsChangeOfVariables (Φ m) ((π N).restrict {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k})
      (fun x ↦ ∏ k ∈ Finset.Ico m N, d k (Φ (k + 1) x))
      ((π m).restrict (Φ m '' {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k})) := by
  induction hm using Nat.decreasingInduction with
  | self =>
    simp only [Finset.Ico_self, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
      ofPred_true, restrict_univ, Finset.prod_empty, hΦN, image_univ, range_id]
    exact (MeasurePreserving.id _).isChangeOfVariables
  | of_succ m hmN ih =>
    -- the domain and the density of the chain from `m` are those from `m + 1` and the step `m`
    have hdom : {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k} =
        Φ (m + 1) ⁻¹' D m ∩ {x | ∀ k ∈ Finset.Ico (m + 1) N, Φ (k + 1) x ∈ D k} := by
      ext x
      simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, Finset.mem_Ico]
      refine ⟨fun h ↦ ⟨h m ⟨le_rfl, hmN⟩, fun k hk ↦ h k ⟨by omega, hk.2⟩⟩,
        fun h k hk ↦ ?_⟩
      rcases hk.1.eq_or_lt with rfl | hlt
      · exact h.1
      · exact h.2 k ⟨hlt, hk.2⟩
    set Dm := {x | ∀ k ∈ Finset.Ico (m + 1) N, Φ (k + 1) x ∈ D k}
    have himg' : Φ m '' {x | ∀ k ∈ Finset.Ico m N, Φ (k + 1) x ∈ D k} =
        f m '' (D m ∩ Φ (m + 1) '' Dm) := by
      rw [hdom, hΦ m hmN, image_comp, inter_comm, image_inter_preimage, inter_comm]
    -- the chain from `m + 1`, restricted to the preimage of `D m`
    have h1 := ih.restrict_preimage (hD m hmN)
    rw [restrict_restrict (hΦm _ (hD m hmN)), restrict_restrict (hD m hmN), ← hdom] at h1
    -- the step `m`, restricted to the image of the chain from `m + 1`
    have h2 := (hcov m hmN).restrict_image (hf m hmN) (hinj m hmN) (S := Φ (m + 1) '' Dm)
      (himg' ▸ himg m hmN.le)
    rw [restrict_restrict_of_subset (image_mono inter_subset_left)] at h2
    have h3 := h2.comp h1 (Finset.measurable_prod _ fun k _ ↦ (hd k (by
      have := (Finset.mem_Ico.1 ‹_›).2; omega)).comp (hΦm _)).aemeasurable
      (hd m hmN).aemeasurable
    rw [← hΦ m hmN, ← himg'] at h3
    refine h3.congr_density (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.mul_apply, comp_apply]
    rw [Finset.prod_eq_prod_Ico_succ_bot hmN, mul_comm]

/-! ### A step on finitely many variables -/

/-- **The graph map of a family of injective maps has Borel images** (Lusin–Souslin): if
`(p, x) ↦ ψ p x` is Borel and each `ψ p` is injective on the section of a Borel set `D` at `p`, then
the image of `D` under `(p, x) ↦ (p, ψ p x)` is Borel, for a standard Borel source. -/
theorem _root_.MeasurableSet.image_prodMk_of_injOn {γ δ : Type*} [MeasurableSpace γ]
    [MeasurableSpace δ] [StandardBorelSpace (α × γ)] [MeasurableSpace.CountablySeparated (α × δ)]
    {ψ : α → γ → δ} {D : Set (α × γ)} (hD : MeasurableSet D) (hψ : Measurable (uncurry ψ))
    (hinj : ∀ p, InjOn (ψ p) (Prod.mk p ⁻¹' D)) :
    MeasurableSet ((fun q ↦ (q.1, ψ q.1 q.2)) '' D) :=
  hD.image_of_measurable_injOn (measurable_fst.prodMk hψ) fun q hq q' hq' h ↦ by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨p, x⟩ := q
    obtain ⟨p', x'⟩ := q'
    dsimp only at h₁ h₂
    subst h₁
    rw [hinj p hq hq' h₂]

section Pi

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]

omit [∀ i, MeasurableSpace (α i)] in
/-- The inverse of `Equiv.piFinsetUnion` is the pair of the restrictions. -/
theorem _root_.Equiv.piFinsetUnion_symm_apply {s t : Finset ι} (h : Disjoint s t)
    (v : (i : ↥(s ∪ t)) → α i) :
    (Equiv.piFinsetUnion α h).symm v =
      (Finset.restrict₂ Finset.subset_union_left v,
        Finset.restrict₂ Finset.subset_union_right v) := by
  rw [Equiv.symm_apply_eq]
  ext ⟨i, hi⟩
  rcases Finset.mem_union.1 hi with h' | h'
  · rw [Equiv.piFinsetUnion_left _ _ h']; rfl
  · rw [Equiv.piFinsetUnion_right _ _ h']; rfl

/-- **A change of variables of some of finitely many variables, measurable in the others**: the
variables indexed by `A = P ∪ I` with the product measure of the `ν i`; the map `f` keeps those of
`P` and replaces those of `I` by those of `O`, `ψ p` of the variables of `I` at the values `p` of
those of `P`.  If, for every `p`, `ψ p` carries the product measure on the section of `D` at `p`
with the density `d p` to the product measure on its image, then `f` carries the product measure on
`A` restricted to `D` with the density `d` to the product measure on `A' = P ∪ O` restricted to the
image.  The variables of `P` are the parameter (`isChangeOfVariables_prodMk`). -/
theorem isChangeOfVariables_piFinset {A A' P I O : Finset ι} (hA : A = P ∪ I) (hA' : A' = P ∪ O)
    (hPI : Disjoint P I) (hPO : Disjoint P O)
    {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}
    {d : ((i : ↥P) → α i) → ((i : ↥I) → α i) → ℝ≥0∞}
    {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))}
    {f : ((i : ↥A) → α i) → (i : ↥A') → α i}
    (hfP : ∀ v (i : ι) (_ : i ∈ P) (hiA : i ∈ A) (hiA' : i ∈ A'), f v ⟨i, hiA'⟩ = v ⟨i, hiA⟩)
    (hfO : ∀ v (i : ι) (hi : i ∈ O) (hiA' : i ∈ A'), f v ⟨i, hiA'⟩ =
      ψ (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v)
        (Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ⟨i, hi⟩)
    (hψ : Measurable (uncurry ψ)) (hd : Measurable (uncurry d)) (hD : MeasurableSet D)
    (hT : MeasurableSet ((fun q ↦ (q.1, ψ q.1 q.2)) '' D))
    (hcov : ∀ p, IsChangeOfVariables (ψ p)
      ((Measure.pi fun i : ↥I ↦ ν i).restrict (Prod.mk p ⁻¹' D)) (d p)
      ((Measure.pi fun i : ↥O ↦ ν i).restrict (ψ p '' (Prod.mk p ⁻¹' D)))) :
    IsChangeOfVariables f
      ((Measure.pi fun i : ↥A ↦ ν i).restrict
        {v | (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
          Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ∈ D})
      (fun v ↦ d (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v)
        (Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v))
      ((Measure.pi fun i : ↥A' ↦ ν i).restrict
        (f '' {v | (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
          Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ∈ D})) := by
  subst hA hA'
  set e := MeasurableEquiv.piFinsetUnion α hPI
  set e' := MeasurableEquiv.piFinsetUnion α hPO
  set S : ((i : ↥P) → α i) × ((i : ↥I) → α i) → ((i : ↥P) → α i) × ((i : ↥O) → α i) :=
    fun q ↦ (q.1, ψ q.1 q.2)
  have he (v : (i : ↥(P ∪ I)) → α i) : e.symm v = (Finset.restrict₂ Finset.subset_union_left v,
      Finset.restrict₂ Finset.subset_union_right v) :=
    Equiv.piFinsetUnion_symm_apply hPI v
  have hf : f = e' ∘ S ∘ e.symm := by
    funext v
    refine (Equiv.symm_apply_eq _).1 ?_
    change (Equiv.piFinsetUnion α hPO).symm (f v) = S (e.symm v)
    rw [Equiv.piFinsetUnion_symm_apply, he]
    ext ⟨i, hi⟩
    · exact hfP v i hi _ _
    · exact hfO v i hi _
  have hdom : {v : (i : ↥(P ∪ I)) → α i | (Finset.restrict₂ Finset.subset_union_left v,
      Finset.restrict₂ Finset.subset_union_right v) ∈ D} = e.symm ⁻¹' D := by
    ext v; simp [he]
  rw [hdom, hf]
  -- the skew map, with the parameter `p`
  have hS : IsChangeOfVariables S ((Measure.pi fun i : ↥P ↦ ν i).prod
      (Measure.pi fun i : ↥I ↦ ν i)) (D.indicator (uncurry d))
      (((Measure.pi fun i : ↥P ↦ ν i).prod (Measure.pi fun i : ↥O ↦ ν i)).restrict (S '' D)) := by
    have h := isChangeOfVariables_prodMk (κ := Measure.pi fun i : ↥P ↦ ν i)
      (μ := Measure.pi fun i : ↥I ↦ ν i) (ν := Measure.pi fun i : ↥O ↦ ν i) (φ := ψ)
      (d := fun p ↦ (Prod.mk p ⁻¹' D).indicator (d p)) hψ
      (by exact hd.indicator hD) hT (ae_of_all _ fun p ↦ ?_)
    · exact h.congr_density (ae_of_all _ fun q ↦ rfl)
    have hsec : Prod.mk p ⁻¹' (S '' D) = ψ p '' (Prod.mk p ⁻¹' D) := by
      ext y
      simp only [mem_preimage, mem_image, Prod.mk.injEq, S]
      exact ⟨fun ⟨q, hq, h1, h2⟩ ↦ ⟨q.2, by rwa [← h1], h1 ▸ h2⟩,
        fun ⟨x, hx, h⟩ ↦ ⟨(p, x), hx, rfl, h⟩⟩
    rw [hsec, ← isChangeOfVariables_restrict_iff_indicator (measurable_prodMk_left hD)]
    exact hcov p
  rw [← isChangeOfVariables_restrict_iff_indicator hD] at hS
  -- the equivalences of the variables
  have h1 := ((measurePreserving_piFinsetUnion hPI ν).symm e).restrict_preimage hD
  have h2 := (hS.comp h1.isChangeOfVariables (by fun_prop) (hd.comp_aemeasurable
    measurable_id.aemeasurable)).congr_density (ae_of_all _ fun v ↦ one_mul _)
  have himg : (e' ∘ S ∘ e.symm) '' (e.symm ⁻¹' D) = e' '' (S '' D) := by
    rw [image_comp, image_comp, image_preimage_eq D e.symm.surjective]
  have h3 := (measurePreserving_piFinsetUnion hPO ν).restrict_preimage
    (s := e' '' (S '' D)) (e'.measurableSet_image.2 hT)
  rw [e'.preimage_image] at h3
  rw [himg]
  refine (h3.isChangeOfVariables.comp h2 (hd.comp e.symm.measurable).aemeasurable
    aemeasurable_const).congr_density (ae_of_all _ fun v ↦ ?_)
  simp [he]

omit [∀ i, MeasurableSpace (α i)] [∀ i, SigmaFinite (ν i)] in
/-- **The map of `isChangeOfVariables_piFinset` is injective on its domain** if the maps `ψ p` are
injective on the sections of the domain. -/
theorem injOn_piFinset {A A' P I O : Finset ι} (hA : A = P ∪ I) (hA' : A' = P ∪ O)
    {ψ : ((i : ↥P) → α i) → ((i : ↥I) → α i) → (i : ↥O) → α i}
    {D : Set (((i : ↥P) → α i) × ((i : ↥I) → α i))}
    {f : ((i : ↥A) → α i) → (i : ↥A') → α i}
    (hfP : ∀ v (i : ι) (_ : i ∈ P) (hiA : i ∈ A) (hiA' : i ∈ A'), f v ⟨i, hiA'⟩ = v ⟨i, hiA⟩)
    (hfO : ∀ v (i : ι) (hi : i ∈ O) (hiA' : i ∈ A'), f v ⟨i, hiA'⟩ =
      ψ (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v)
        (Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ⟨i, hi⟩)
    (hinj : ∀ p, InjOn (ψ p) (Prod.mk p ⁻¹' D)) :
    InjOn f {v | (Finset.restrict₂ (Finset.subset_union_left.trans hA.ge) v,
      Finset.restrict₂ (Finset.subset_union_right.trans hA.ge) v) ∈ D} := by
  subst hA hA'
  intro v hv w hw h
  -- the variables of `P` agree, and then those of `I` by the injectivity of `ψ`
  have hP : Finset.restrict₂ Finset.subset_union_left v =
      Finset.restrict₂ (π := α) Finset.subset_union_left w := by
    ext ⟨i, hi⟩
    have := congrFun h ⟨i, Finset.mem_union_left _ hi⟩
    rwa [hfP v i hi (Finset.mem_union_left _ hi), hfP w i hi (Finset.mem_union_left _ hi)] at this
  have hI : Finset.restrict₂ Finset.subset_union_right v =
      Finset.restrict₂ (π := α) Finset.subset_union_right w := by
    refine hinj _ (show (_, _) ∈ D from hv) (show (_, _) ∈ D from hP ▸ hw) ?_
    ext ⟨i, hi⟩
    have := congrFun h ⟨i, Finset.mem_union_right _ hi⟩
    rwa [hfO v i hi, hfO w i hi, ← hP] at this
  ext ⟨i, hi⟩
  rcases Finset.mem_union.1 hi with h' | h'
  · exact congrFun hP ⟨i, h'⟩
  · exact congrFun hI ⟨i, h'⟩

end Pi

end MeasureTheory.Measure
