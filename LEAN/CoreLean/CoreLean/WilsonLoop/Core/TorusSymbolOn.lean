module

public import CoreLean.WilsonLoop.Core.TorusStep

/-!
# Symbols on the momenta, with a regular set and a set of pairs of labels

Supplement `S-sec:symbols` ("Symbols").  A symbol `M(p', p)` of a family `g_a(q', q)` of functions
on the pairs of labels of the tori `(ℤ/K_a)^ι` is periodic modulo `2πℤ^ι` in both momenta,
continuous on a set `R` of pairs of momenta, and eventually equal to `g_a(q', q)` at the momenta
of the pairs of labels in a set `L_a` of the torus `(ℤ/K_a)^ι` (`IsTorusSymbolOn l K R L g M`).
Two readings are used:

* the symbols of the one-loop integrands (`IsTorusSymbolAlong`), continuous off the singular points
  `p ≡ 0`, `p' ≡ -kp`, `k ∈ S`, and read at the labels `q ≠ 0`, `q' ∉ ℤq` (an abbreviation of
  `IsTorusSymbolOn`, `Core/TorusSymbol.lean`);
* the fibre symbols of the local operators of the levels and of their vertices
  (`IsTorusFibreSymbolAlong`), continuous everywhere and read at every pair of labels.

The calculus of the symbols (images, sums, products, composites along a shift of the internal
momentum, restrictions of the filter and of the readings) is proved here for every reading; the
two readings are abbreviations of `IsTorusSymbolOn` (`Core/TorusSymbol.lean`,
`Core/TorusFibreSymbol.lean`), whose rules are derived from it.

## Main definitions

* `IsTorusSymbolOn l K R L g M`: `M` is a symbol of `g`, continuous on `R` and read at the pairs of
  labels in `L_a`, eventually along `l`.
* `IsTorusReadingShift K k R L R' L'`: the reading `(R, L)` shifted by `k` lies in `(R', L')`.

## Main statements

* `IsTorusSymbolOn.mono`, `IsTorusSymbolOn.filter_mono`, `IsTorusSymbolOn.comap`,
  `IsTorusSymbolOn.of_comap`: restrictions of the readings and of the filter.
* `IsTorusSymbolOn.map`, `IsTorusSymbolOn.map₂`, `IsTorusSymbolOn.sum`, `IsTorusSymbolOn.pi`, …:
  continuous operations.
* `IsTorusSymbolOn.map₂_shift`, `IsTorusSymbolOn.shift`: composites along a shift `p' ↦ p' + kp`
  of the internal momentum.
* `IsTorusSymbolOn.diag`: the restriction to the diagonal `q' = q`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} {E : Type*} [TopologicalSpace E] {α : Type*} (l : Filter α) (K : α → ℕ)

/-- **`M` is a symbol of the family `g`, continuous on `R` and read at the pairs of labels in `L`**
(Supplement `S-sec:symbols`, "Symbols"): for tori `(ℤ/K_a)^ι` indexed by `a` along the filter
`l`, `M(p', p)` is periodic modulo `2πℤ^ι` in the internal momentum `p'` and in the external
momentum `p`, jointly continuous on `R`, and eventually along `l` it is `g_a(q', q)` at the
momenta `(p_{q'}, p_q)` (`torusMomentum`) of the pairs of labels `(q', q)` in `L_a`.

The symbols of the one-loop integrands (`IsTorusSymbolAlong`, an abbreviation) are those
continuous off their singular points and read at `q ≠ 0`, `q' ∉ ℤq`; the fibre symbols
(`IsTorusFibreSymbolAlong`) those continuous everywhere and read at every pair. -/
structure IsTorusSymbolOn (R : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop)
    (g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop where
  /-- `M` is periodic modulo `2π ℤ^ι` in the internal momentum. -/
  periodic_left : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M (p' + ℓ) p = M p' p
  /-- `M` is periodic modulo `2π ℤ^ι` in the external momentum. -/
  periodic_right : ∀ ℓ ∈ EuclideanSpace.cubicLattice ι π, ∀ p' p, M p' (p + ℓ) = M p' p
  /-- `M` is jointly continuous on `R`. -/
  continuousOn : ContinuousOn (uncurry M) R
  /-- Eventually along `l`, `M` is `g` at the momenta of the pairs of labels in `L_a`. -/
  eventually_apply_torusMomentum : ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), L a q' q →
    M (torusMomentum q') (torusMomentum q) = g a q' q

variable {l K} {R R' R'' : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
  {L L' L'' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop}
  {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

variable (K) in
/-- **The reading `(R, L)` shifted by `k` lies in the reading `(R', L')`**: the shift
`(p', p) ↦ (p' + kp, p)` maps `R` into `R'`, and `(q', q) ↦ (q' + kq, q)` maps the pairs of labels
in `L_a` into `L'_a`.  This is the condition under which a symbol on `(R', L')`, read at the
shifted internal momentum, is a symbol on `(R, L)` (`IsTorusSymbolOn.shift`,
`IsTorusSymbolOn.map₂_shift`): the factor of a composite which follows an operator shifting the
quasi-momenta by `kψ_q`.  The fibre symbols, read everywhere, need no condition
(`IsTorusReadingShift.univ`); for the symbols of the one-loop integrands it asks that the shifted
singular points be singular points (`IsTorusReadingShift.torusSymbolRegularSet`,
`Core/TorusSymbol.lean`). -/
structure IsTorusReadingShift (k : ℤ) (R : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (L : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop)
    (R' : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι))
    (L' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → Prop) : Prop where
  /-- The shift maps the regular set `R` into `R'`. -/
  regular : ∀ x ∈ R, (x.1 + k • x.2, x.2) ∈ R'
  /-- The shift maps the pairs of labels in `L_a` into `L'_a`. -/
  labels : ∀ a q' q, L a q' q → L' a (q' + k • q) q

/-- **Every reading shifts into the reading of the fibre symbols**, continuous everywhere and read
at every pair of labels. -/
theorem IsTorusReadingShift.univ (k : ℤ) :
    IsTorusReadingShift K k R L Set.univ fun _ _ _ ↦ True :=
  ⟨fun _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

namespace IsTorusSymbolOn

/-- **At fixed momenta, a family with a symbol is eventually the value of the symbol there**, at
the pairs of labels in `L` of these momenta. -/
theorem eventually_apply_eq (h : IsTorusSymbolOn l K R L g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), L a q' q → torusMomentum q = x → torusMomentum q' = y →
      g a q' q = M y x := by
  filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hL hx hy
  rw [← ha q q' hL, hx, hy]

/-- **A family with a symbol is eventually bounded at fixed momenta**, at the pairs of labels in
`L`, by the norm of the symbol there. -/
theorem eventually_norm_le [Norm E] (h : IsTorusSymbolOn l K R L g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), L a q' q → torusMomentum q = x → torusMomentum q' = y →
      ‖g a q' q‖ ≤ ‖M y x‖ := by
  filter_upwards [h.eventually_apply_eq x y] with a ha q q' hL hx hy
  rw [ha q q' hL hx hy]

/-- **A symbol is a symbol on a smaller set, read at fewer pairs of labels.** -/
theorem mono (h : IsTorusSymbolOn l K R L g M) (hR : R' ⊆ R)
    (hL : ∀ a q' q, L' a q' q → L a q' q) : IsTorusSymbolOn l K R' L' g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn.mono hR
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hq using ha q q' (hL a q' q hq)

/-- **A symbol along a filter is a symbol along every finer filter.** -/
theorem filter_mono (h : IsTorusSymbolOn l K R L g M) {l' : Filter α} (hl : l' ≤ l) :
    IsTorusSymbolOn l' K R L g M :=
  ⟨h.1, h.2, h.3, hl h.4⟩

/-- **A symbol along a filter is a symbol along its pullback** to any other indices of the
tori. -/
theorem comap {β : Type*} (h : IsTorusSymbolOn l K R L g M) (f : β → α) :
    IsTorusSymbolOn (l.comap f) (fun b ↦ K (f b)) R (fun b ↦ L (f b)) (fun b ↦ g (f b)) M :=
  ⟨h.1, h.2, h.3, h.4.comap f⟩

/-- **A symbol on the tori of a set of indices in the filter is a symbol along the filter**: if
the range of `f : β → α` is in `l`, a symbol of the family pulled back along `f` is a symbol of
the family along `l`. -/
theorem of_comap {β : Type*} {f : β → α} (hf : Set.range f ∈ l)
    (h : IsTorusSymbolOn (l.comap f) (fun b ↦ K (f b)) R (fun b ↦ L (f b)) (fun b ↦ g (f b)) M) :
    IsTorusSymbolOn l K R L g M where
  periodic_left := h.periodic_left
  periodic_right := h.periodic_right
  continuousOn := h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [Filter.eventually_comap.1 h.eventually_apply_torusMomentum, hf]
      with a ha ⟨b, hb⟩
    subst hb
    exact ha b rfl

/-- **A symbol of a family is a symbol of every family with eventually the same values** along
`l`, at the pairs of labels in `L`. -/
theorem congr' (h : IsTorusSymbolOn l K R L g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ᶠ a in l, ∀ q' q, L a q' q → g a q' q = g₁ a q' q)
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (hM : ∀ p' p, M p' p = M₁ p' p) :
    IsTorusSymbolOn l K R L g₁ M₁ := by
  obtain rfl : M = M₁ := funext fun p' ↦ funext (hM p')
  refine ⟨h.1, h.2, h.3, ?_⟩
  filter_upwards [h.eventually_apply_torusMomentum, hg] with a ha hga q q' hq
  rw [ha q q' hq, hga q' q hq]

/-- **A symbol of a family is a symbol of every family with the same values.** -/
theorem congr (h : IsTorusSymbolOn l K R L g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E} (hg : ∀ a q' q, g a q' q = g₁ a q' q)
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (hM : ∀ p' p, M p' p = M₁ p' p) :
    IsTorusSymbolOn l K R L g₁ M₁ :=
  h.congr' (.of_forall fun a q' q _ ↦ hg a q' q) hM

variable (l K R L) in
/-- **A constant is a symbol of the constant family.** -/
theorem const (x : E) :
    IsTorusSymbolOn l K R L (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x where
  periodic_left _ _ _ _ := rfl
  periodic_right _ _ _ _ := rfl
  continuousOn := continuousOn_const
  eventually_apply_torusMomentum := .of_forall fun _ _ _ _ ↦ rfl

/-- **The image of a symbol under a continuous map is a symbol of the image.** -/
theorem map (h : IsTorusSymbolOn l K R L g M) {φ : E → F} (hφ : Continuous φ) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ φ (g a q' q)) fun p' p ↦ φ (M p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn h.continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hq
    rw [ha q q' hq]

/-- **The image of two symbols under a continuous map of two variables is a symbol.** -/
theorem map₂ (h : IsTorusSymbolOn l K R L g M) (h' : IsTorusSymbolOn l K R L g' M')
    {φ : E → F → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ φ (g a q' q) (g' a q' q))
      fun p' p ↦ φ (M p' p) (M' p' p) where
  periodic_left ℓ hℓ p' p := by rw [h.periodic_left ℓ hℓ, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ]
  continuousOn := hφ.comp_continuousOn (h.continuousOn.prodMk h'.continuousOn)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a ha ha' q q' hq
    rw [ha q q' hq, ha' q q' hq]

/-- **Symbols compose along a shift of the internal momentum** (Supplement `S-sec:symbols`,
"Symbols": the internal lines of the one-loop integrand are at the quasi-momenta `p'` and
`p' + p`).  If `M` is a symbol of `g` on `(R, L)` and `M'` one of `g'` on a reading `(R', L')`
into which `(R, L)` shifts by `k` (`IsTorusReadingShift`), then `φ(M'(p' + kp, p), M(p', p))` is a
symbol of `φ(g'_a(q' + kq, q), g_a(q', q))` on `(R, L)`: the label `q' + kq` has the momentum
`p' + kp` modulo `2πℤ^ι` (`torusMomentum_add_zsmul_sub_mem_cubicLattice`). -/
theorem map₂_shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusSymbolOn l K R L g M)
    (h' : IsTorusSymbolOn l K R' L' g' M') (k : ℤ) {φ : F → E → G} (hφ : Continuous (uncurry φ))
    (hk : IsTorusReadingShift K k R L R' L') :
    IsTorusSymbolOn l K R L (fun a q' q ↦ φ (g' a (q' + k • q) q) (g a q' q))
      fun p' p ↦ φ (M' (p' + k • p) p) (M p' p) where
  periodic_left ℓ hℓ p' p := by
    rw [h.periodic_left ℓ hℓ, add_right_comm, h'.periodic_left ℓ hℓ]
  periodic_right ℓ hℓ p' p := by
    rw [h.periodic_right ℓ hℓ, h'.periodic_right ℓ hℓ, smul_add, ← add_assoc,
      h'.periodic_left _ (zsmul_mem hℓ k)]
  continuousOn := by
    have := Fintype.ofFinite ι
    have hM' : ContinuousOn (fun x ↦ M' (x.1 + k • x.2) x.2) R :=
      h'.continuousOn.comp
        (f := fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (x.1 + k • x.2, x.2))
        (by fun_prop) hk.regular
    exact hφ.comp_continuousOn (hM'.prodMk h.continuousOn)
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum, h'.eventually_apply_torusMomentum]
      with a ha ha' q q' hq
    have hℓ := torusMomentum_add_zsmul_sub_mem_cubicLattice q' q k
    rw [ha q q' hq, ← ha' q _ (hk.labels a q' q hq), ← h'.periodic_left _ hℓ, add_sub_cancel]

/-- **A symbol read at a shifted internal momentum**: if `M` is a symbol of `g` on `(R, L)`, then
`M(p' + kp, p)` is a symbol of `g_a(q' + kq, q)` on every reading `(R', L')` which shifts by `k`
into `(R, L)` (`map₂_shift` with a constant). -/
theorem shift [Finite ι] [∀ a, NeZero (K a)] (h : IsTorusSymbolOn l K R L g M) (k : ℤ)
    (hk : IsTorusReadingShift K k R' L' R L) :
    IsTorusSymbolOn l K R' L' (fun a q' q ↦ g a (q' + k • q) q) fun p' p ↦ M (p' + k • p) p :=
  (IsTorusSymbolOn.const l K R' L' ()).map₂_shift h k (φ := fun x (_ : Unit) ↦ x) continuous_fst
    hk

/-- **The restriction of a symbol to the diagonal** `q' = q`: `M(p, p)` is a symbol of
`g_a(q, q)`, as a function of the pairs `(q', q)`, on every `R'` whose points `(p', p)` have
`(p, p) ∈ R`, read at every pair `(q', q)` with `(q, q) ∈ L`. -/
theorem diag (h : IsTorusSymbolOn l K R L g M) (hR : ∀ x ∈ R', (x.2, x.2) ∈ R)
    (hL : ∀ a q' q, L' a q' q → L a q q) :
    IsTorusSymbolOn l K R' L' (fun a _ q ↦ g a q q) fun _ p ↦ M p p where
  periodic_left _ _ _ _ := rfl
  periodic_right ℓ hℓ _ p := by rw [h.periodic_left ℓ hℓ, h.periodic_right ℓ hℓ]
  continuousOn := h.continuousOn.comp
    (f := fun x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (x.2, x.2))
    (continuous_snd.prodMk continuous_snd).continuousOn hR
  eventually_apply_torusMomentum := by
    filter_upwards [h.eventually_apply_torusMomentum] with a ha q q' hq using ha q q (hL a q' q hq)

/-- **Symbols add**: `M + M₁` is a symbol of `g + g₁`. -/
theorem add [Add E] [ContinuousAdd E] (h : IsTorusSymbolOn l K R L g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h₁ : IsTorusSymbolOn l K R L g₁ M₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ g a q' q + g₁ a q' q) fun p' p ↦ M p' p + M₁ p' p :=
  h.map₂ h₁ continuous_add

/-- **Symbols subtract**: `M - M₁` is a symbol of `g - g₁`. -/
theorem sub [Sub E] [ContinuousSub E] (h : IsTorusSymbolOn l K R L g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E} (h₁ : IsTorusSymbolOn l K R L g₁ M₁) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ g a q' q - g₁ a q' q) fun p' p ↦ M p' p - M₁ p' p :=
  h.map₂ h₁ continuous_sub

/-- **Symbols negate**: `-M` is a symbol of `-g`. -/
theorem neg [Neg E] [ContinuousNeg E] (h : IsTorusSymbolOn l K R L g M) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ -g a q' q) fun p' p ↦ -M p' p :=
  h.map continuous_neg

/-- **Symbols scale**: `r • M` is a symbol of `r • g`. -/
theorem const_smul {S : Type*} [SMul S E] [ContinuousConstSMul S E]
    (h : IsTorusSymbolOn l K R L g M) (r : S) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ r • g a q' q) fun p' p ↦ r • M p' p :=
  h.map (continuous_const_smul r)

/-- **Finite sums of symbols are symbols.** -/
theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type*} (s : Finset J)
    {g : J → ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ s, IsTorusSymbolOn l K R L (g j) (M j)) :
    IsTorusSymbolOn l K R L (fun a q' q ↦ ∑ j ∈ s, g j a q' q) fun p' p ↦ ∑ j ∈ s, M j p' p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const l K R L (0 : E)
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **A function into a finite product has a symbol when its components have.** -/
theorem pi {J : Type*} [Finite J] {F : J → Type*} [∀ j, TopologicalSpace (F j)]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → ∀ j, F j}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ∀ j, F j}
    (h : ∀ j, IsTorusSymbolOn l K R L (fun a q' q ↦ g a q' q j) fun p' p ↦ M p' p j) :
    IsTorusSymbolOn l K R L g M where
  periodic_left ℓ hℓ p' p := funext fun j ↦ (h j).periodic_left ℓ hℓ p' p
  periodic_right ℓ hℓ p' p := funext fun j ↦ (h j).periodic_right ℓ hℓ p' p
  continuousOn := continuousOn_pi.2 fun j ↦ (h j).continuousOn
  eventually_apply_torusMomentum := by
    filter_upwards [eventually_all.2 fun j ↦ (h j).eventually_apply_torusMomentum]
      with a ha q q' hq
    exact funext fun j ↦ ha j q q' hq

end IsTorusSymbolOn

end CoreLean.WilsonLoop
