module

public import CoreLean.WilsonLoop.Core.TorusSymbolOn
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Subgroup.ZPowers

/-!
# Symbols on the momenta of functions on the tori

Supplement `S-sec:symbols`, "Symbols": the one-loop integrands of the quantities of that section
are given on each torus `(ℤ/K)^d`, as functions `g_K(q', q)` of the labels of the internal and
external momenta, and the source reads them as one function `𝓜(p', p)` of the momenta,
independent of `K` ("whose symbols do not depend on `K`"), to which `S-lem:infinite-volume`
applies.  This file names that reading: `M` is a symbol of the family `g` when it is periodic
modulo `2π ℤ^d` in both momenta, continuous off the singular points `p ≡ 0` and `p' ≡ -kp`,
`k ∈ S`, and equal to `g_K(q', q)` at the momenta `(p_{q'}, p_q)` of the labels, `q ≠ 0` and
`q' ∉ ℤq`, of the tori of large side (`IsTorusSymbolOf`).

The tori need not be all the tori `(ℤ/K)^d`, `K : ℕ+`: the quantities of the levels of the chain
of lattices of `S-prop:top-level` and `S-prop:current-terms` are given on the tori of the chain,
whose sides `K_m` grow along the chain.  So the symbol is defined for a family of tori
`(ℤ/K_a)^d` indexed along a filter (`IsTorusSymbolAlong l K`), and `IsTorusSymbolOf` is the family
of all the tori.

The momenta of the labels of the tori are dense, so the periodicity and the continuity determine
`M` off the singular points from these values, and the properties of `M` used by
`S-lem:infinite-volume` (`IsInfiniteVolumeIntegrand`) are properties of the family `g`: this
uniqueness is `IsTorusSymbolOf.eqOn`, with its consequence
`IsTorusSymbolOf.isInfiniteVolumeIntegrand_iff` (`Core/TorusSymbolUnique.lean`).

## Main definitions

* `IsTorusSymbolAlong l K S g M`: `M` is a symbol of the family `g` of functions on the labels of
  the tori `(ℤ/K_a)^d`, eventually along `l`, with singular points `p' ≡ -kp`, `k ∈ S`.
* `IsTorusSymbolOf S g M`: the same for all the tori `(ℤ/K)^d`, `K : ℕ+`.
* `torusSymbolRegularSet S`: the regular set `{(p', p) | p ≢ 0, p' ≢ -kp, k ∈ S}` of a symbol.

## Main statements

* `IsTorusSymbolAlong.map`, `IsTorusSymbolAlong.map₂`, `IsTorusSymbolAlong.add`,
  `IsTorusSymbolAlong.sum`, `IsTorusSymbolAlong.pi`, …: symbols are stable under continuous
  operations.
* `IsTorusSymbolAlong.eventually_apply_eq`, `IsTorusSymbolAlong.eventually_norm_le`: at fixed
  momenta off the singular points, the family is eventually the value of its symbol there, hence
  bounded.
* `IsTorusSymbolAlong.map₂_shift`: symbols compose along a shift `p' ↦ p' + kp` of the internal
  momentum, the singular points of the second moving by `-k`; `IsTorusSymbolAlong.shift`: a symbol
  read at a shifted internal momentum.
* `shift_mem_torusSymbolRegularSet`, `IsTorusReadingShift.torusSymbolRegularSet`: the regular sets
  and the pairs of labels move with the shifts.

The sums over the fibres of a family with a symbol are the means of the symbol over the momenta
of the tori: `IsTorusSymbolAlong.eventually_torusMean_eq` (`Core/BlochFibreIntegrand.lean`).

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Function
open scoped Real

namespace CoreLean.WilsonLoop

variable {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]

variable {α : Type*} (l : Filter α) (K : α → ℕ)

/-- **The regular set of a symbol with the singular points `S`**: the pairs of momenta `(p', p)`
with `p ≢ 0` and `p' ≢ -kp` for `k ∈ S`, modulo `2π`, where a symbol (`IsTorusSymbolAlong`) is
continuous.  It is `regularPairs S {p | p ≢ 0}` of `S-lem:infinite-volume`
(`Core/InfiniteVolumeIntegrand.lean`). -/
def torusSymbolRegularSet (S : Finset ℤ) : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) :=
  {x | 0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2)}

@[simp]
theorem mem_torusSymbolRegularSet {S : Finset ℤ} {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ torusSymbolRegularSet S ↔
      0 < momentumDist x.2 ∧ ∀ k ∈ S, 0 < momentumDist (x.1 + k • x.2) :=
  Iff.rfl

theorem torusSymbolRegularSet_anti {S S' : Finset ℤ} (hS : S ⊆ S') :
    (torusSymbolRegularSet S' : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) ⊆
      torusSymbolRegularSet S :=
  fun _ hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (hS hk)⟩

/-- **The regular set of the shifted singular points is the preimage under the shift**: `(p', p)`
is regular for the singular points `j + k`, `j ∈ S`, iff `(p' + kp, p)` is regular for `S`. -/
theorem mem_torusSymbolRegularSet_image_add_iff {S : Finset ℤ} {k : ℤ}
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} :
    x ∈ torusSymbolRegularSet (S.image (· + k)) ↔
      (x.1 + k • x.2, x.2) ∈ torusSymbolRegularSet S := by
  simp only [mem_torusSymbolRegularSet, Finset.forall_mem_image, add_smul, add_right_comm _ (k • _),
    add_assoc]

/-- **The shift of a regular pair is regular for the singular points it moves**: if the singular
points `j + k`, `j ∈ S`, lie in `T`, then `(p' + kp, p)` is regular for `S` when `(p', p)` is
regular for `T` (`mem_torusSymbolRegularSet_image_add_iff`). -/
theorem shift_mem_torusSymbolRegularSet {S T : Finset ℤ} {k : ℤ} (h : S.image (· + k) ⊆ T)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ torusSymbolRegularSet T) :
    (x.1 + k • x.2, x.2) ∈ torusSymbolRegularSet S :=
  mem_torusSymbolRegularSet_image_add_iff.1 (torusSymbolRegularSet_anti h hx)

/-- Where `0` is a singular point, the internal momentum of a regular pair is `≢ 0`. -/
theorem momentumDist_fst_pos_of_mem_torusSymbolRegularSet {S : Finset ℤ} (hS : 0 ∈ S)
    {x : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι} (hx : x ∈ torusSymbolRegularSet S) :
    0 < momentumDist x.1 := by
  simpa using hx.2 0 hS

/-- **The regular pairs of labels of a symbol with singular points**: the pairs of labels
`(q', q)` of the torus `(ℤ/K_a)^ι` with `q ≠ 0` and `q' ∉ ℤq`, at which a symbol continuous on
`torusSymbolRegularSet S` is read (`IsTorusSymbolAlong`).  It is reducible, so that its proofs are
the pairs of proofs of `q ≠ 0` and `q' ∉ ℤq`. -/
abbrev TorusSymbolRegularLabels (a : α) (q' q : ι → ZMod (K a)) : Prop :=
  q ≠ 0 ∧ q' ∉ AddSubgroup.zmultiples q

/-- **`M` is a symbol of the family `g` of functions on the labels of a family of tori**
(Supplement `S-sec:symbols`, "Symbols": the integrand `𝓜(p', p)` of a quantity given on each
torus, "whose symbols do not depend on `K`"): for tori `(ℤ/K_a)^ι` indexed by `a` along the filter
`l`, `M(p', p)` is periodic modulo `2π ℤ^ι` in the internal momentum `p'` and in the external
momentum `p`, continuous where `p ≢ 0` and `p' ≢ -kp` for `k ∈ S` modulo `2π`, and eventually
along `l` it is `g_a(q', q)` at the momenta `(p_{q'}, p_q)` (`torusMomentum`) of the labels `q ≠ 0`
and `q' ∉ ℤq` of the torus `(ℤ/K_a)^ι`.

This is `IsTorusSymbolOn` on the regular set `torusSymbolRegularSet S`, read at the pairs of
labels with `q ≠ 0` and `q' ∉ ℤq`, so the calculus of `IsTorusSymbolOn` applies to it.  The
family of all the tori, `K : ℕ+` along `atTop`, is `IsTorusSymbolOf`; the tori of a chain of
lattices, whose sides grow along the chain, are another.  The regular set is that of
`IsInfiniteVolumeIntegrand S`. -/
abbrev IsTorusSymbolAlong (S : Finset ℤ) (g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop :=
  IsTorusSymbolOn l K (torusSymbolRegularSet S) (TorusSymbolRegularLabels K) g M

/-- **`M` is a symbol of the family `g` of functions on the labels of the tori** `(ℤ/K)^ι`, on the
tori of large side (`IsTorusSymbolAlong` for the family of all the tori, `K : ℕ+` along `atTop`):
`M(p', p)` is periodic, continuous off its singular points, and on the tori of large side it is
`g_K(q', q)` at the momenta `(p_{q'}, p_q)` of the labels `q ≠ 0` and `q' ∉ ℤq`. -/
abbrev IsTorusSymbolOf (S : Finset ℤ) (g : ∀ K : ℕ+, (ι → ZMod K) → (ι → ZMod K) → E)
    (M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E) : Prop :=
  IsTorusSymbolAlong atTop (fun K : ℕ+ ↦ (K : ℕ)) S g M

variable {l K} in
/-- **The reading of the symbols of the one-loop integrands shifts by `k`** when the shifted
singular points `j + k`, `j ∈ S`, are singular points of `T`: the shifted regular pairs are
regular (`shift_mem_torusSymbolRegularSet`), and `q' + kq ∉ ℤq` when `q' ∉ ℤq`
(`AddSubgroup.add_zsmul_mem_zmultiples_iff`). -/
theorem IsTorusReadingShift.torusSymbolRegularSet {S T : Finset ℤ} {k : ℤ}
    (h : S.image (· + k) ⊆ T) :
    IsTorusReadingShift K k (torusSymbolRegularSet (ι := ι) T) (TorusSymbolRegularLabels K)
      (torusSymbolRegularSet S) (TorusSymbolRegularLabels K) :=
  ⟨fun _ ↦ shift_mem_torusSymbolRegularSet h, fun _ _ _ hq ↦
    ⟨hq.1, (AddSubgroup.add_zsmul_mem_zmultiples_iff _).not.2 hq.2⟩⟩

variable {l K} {S S' : Finset ℤ} {F G : Type*} [TopologicalSpace F] [TopologicalSpace G]
  {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
  {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
  {g' : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → F}
  {M' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → F}

namespace IsTorusSymbolAlong

/-- **At fixed momenta, a family with a symbol is eventually the value of the symbol there**
(Supplement `S-sec:symbols`, "Symbols": the integrands "whose symbols do not depend on `K`"): if
`M` is a symbol of `g` along `l`, then eventually `g_a(q', q) = M(y, x)` at all the labels `q ≠ 0`
and `q' ∉ ℤq` of momenta `x` and `y`. -/
theorem eventually_apply_eq (h : IsTorusSymbolAlong l K S g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), q ≠ 0 → q' ∉ AddSubgroup.zmultiples q →
      torusMomentum q = x → torusMomentum q' = y → g a q' q = M y x :=
  (IsTorusSymbolOn.eventually_apply_eq h x y).mono fun _ ha q q' hq hq' ↦ ha q q' ⟨hq, hq'⟩

/-- **A family with a symbol is eventually bounded at fixed momenta** off the singular points, by
the norm of the symbol there (`eventually_apply_eq`). -/
theorem eventually_norm_le [Norm E] (h : IsTorusSymbolAlong l K S g M) (x y : EuclideanSpace ℝ ι) :
    ∀ᶠ a in l, ∀ q q' : ι → ZMod (K a), q ≠ 0 → q' ∉ AddSubgroup.zmultiples q →
      torusMomentum q = x → torusMomentum q' = y → ‖g a q' q‖ ≤ ‖M y x‖ :=
  (IsTorusSymbolOn.eventually_norm_le h x y).mono fun _ ha q q' hq hq' ↦ ha q q' ⟨hq, hq'⟩

/-- **A symbol is a symbol with more singular points.** -/
theorem mono (h : IsTorusSymbolAlong l K S g M) (hS : S ⊆ S') : IsTorusSymbolAlong l K S' g M :=
  IsTorusSymbolOn.mono h (torusSymbolRegularSet_anti hS) fun _ _ _ ↦ id

/-- **A symbol of a family is a symbol of every family with the same values.** -/
theorem congr (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ a q' q, g a q' q = g₁ a q' q) {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusSymbolAlong l K S g₁ M₁ :=
  IsTorusSymbolOn.congr h hg hM

/-- **A symbol of a family is a symbol of every family with eventually the same values** along
`l`. -/
theorem congr' (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    (hg : ∀ᶠ a in l, ∀ q' q, g a q' q = g₁ a q' q)
    {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (hM : ∀ p' p, M p' p = M₁ p' p) : IsTorusSymbolAlong l K S g₁ M₁ :=
  IsTorusSymbolOn.congr' h (hg.mono fun _ ha q' q _ ↦ ha q' q) hM

/-- **A constant is a symbol of the constant family.** -/
theorem const (S : Finset ℤ) (x : E) :
    IsTorusSymbolAlong l K S (fun _ _ _ ↦ x) fun (_ _ : EuclideanSpace ℝ ι) ↦ x :=
  IsTorusSymbolOn.const l K _ _ x

end IsTorusSymbolAlong

/-- Each singular line in `S-eq:top-integral` gives a scalar symbol off its pole. -/
theorem isTorusSymbolAlong_rpow_momentumDist_add_zsmul {ι α : Type*} [Fintype ι]
    (l : Filter α) (K : α → ℕ) {S : Finset ℤ} {k : ℤ} (hk : k ∈ S) (s : ℝ) :
    IsTorusSymbolAlong (ι := ι) l K S
      (fun _ q' q ↦ momentumDist (torusMomentum q' + k • torusMomentum q) ^ s)
      fun q p ↦ momentumDist (q + k • p) ^ s where
  periodic_left ℓ hℓ q p := by rw [add_comm q, add_assoc, momentumDist_add_of_mem hℓ]
  periodic_right ℓ hℓ q p := by
    rw [smul_add, ← add_assoc, add_comm _ (k • ℓ),
      momentumDist_add_of_mem ((EuclideanSpace.cubicLattice ι π).zsmul_mem hℓ k)]
  continuousOn := (continuous_momentumDist.comp
    (continuous_fst.add (continuous_snd.const_smul k))).continuousOn.rpow_const fun x hx ↦
      Or.inl (hx.2 k hk).ne'
  eventually_apply_torusMomentum := .of_forall fun _ _ _ _ ↦ rfl

namespace IsTorusSymbolAlong

/-- **The image of a symbol under a continuous map is a symbol of the image.** -/
theorem map (h : IsTorusSymbolAlong l K S g M) {φ : E → F} (hφ : Continuous φ) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ φ (g a q' q)) fun p' p ↦ φ (M p' p) :=
  IsTorusSymbolOn.map h hφ

/-- **The image of two symbols under a continuous map of two variables is a symbol.** -/
theorem map₂ (h : IsTorusSymbolAlong l K S g M) (h' : IsTorusSymbolAlong l K S g' M')
    {φ : E → F → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ φ (g a q' q) (g' a q' q))
      fun p' p ↦ φ (M p' p) (M' p' p) :=
  IsTorusSymbolOn.map₂ h h' hφ

/-- **Symbols compose along a shift of the internal momentum** (Supplement `S-sec:symbols`,
"Symbols": the internal lines of the one-loop integrand are at the quasi-momenta `p'` and
`p' + p`).  If `M` is a symbol of `g` and `M'` one of `g'`, then `φ(M'(p' + kp, p), M(p', p))` is
a symbol of `φ(g'_a(q' + kq, q), g_a(q', q))`, singular where `M` is and where `M'` is at the
shifted momentum: `p' ≡ -(j + k)p`, `j ∈ S'`.  The label `q' + kq` has the momentum `p' + kp`
modulo `2πℤ^ι` (`torusMomentum_add_zsmul_sub_mem_cubicLattice`), and it is not in `ℤq` when `q'`
is not (`IsTorusReadingShift.torusSymbolRegularSet`, `IsTorusSymbolOn.map₂_shift`).  This is the
fibre of a composite of an operator which shifts the quasi-momenta by `kψ_q` with one that follows
it (`Representation.IsTwistedIntertwiningMap.blochFibre_comp`). -/
theorem map₂_shift [∀ a, NeZero (K a)] (h : IsTorusSymbolAlong l K S g M)
    (h' : IsTorusSymbolAlong l K S' g' M') (k : ℤ) {φ : F → E → G} (hφ : Continuous (uncurry φ)) :
    IsTorusSymbolAlong l K (S ∪ S'.image (· + k))
      (fun a q' q ↦ φ (g' a (q' + k • q) q) (g a q' q))
      fun p' p ↦ φ (M' (p' + k • p) p) (M p' p) :=
  IsTorusSymbolOn.map₂_shift (h.mono Finset.subset_union_left) h' k hφ
    (.torusSymbolRegularSet Finset.subset_union_right)

/-- **A symbol read at a shifted internal momentum**: if `M` is a symbol of `g`, then
`M(p' + kp, p)` is a symbol of `g_a(q' + kq, q)`, singular at the shifted singular points
(`IsTorusSymbolOn.shift`). -/
theorem shift [∀ a, NeZero (K a)] (h : IsTorusSymbolAlong l K S g M) (k : ℤ) :
    IsTorusSymbolAlong l K (S.image (· + k)) (fun a q' q ↦ g a (q' + k • q) q)
      fun p' p ↦ M (p' + k • p) p :=
  IsTorusSymbolOn.shift h k (.torusSymbolRegularSet subset_rfl)

/-- **Symbols add**: `M + M'` is a symbol of `g + g'`. -/
theorem add [Add E] [ContinuousAdd E] (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) →
    (ι → ZMod (K a)) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolAlong l K S g₁ M₁) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q + g₁ a q' q)
      (fun p' p ↦ M p' p + M₁ p' p) :=
  IsTorusSymbolOn.add h h₁

/-- **Symbols subtract**: `M - M'` is a symbol of `g - g'`. -/
theorem sub [Sub E] [ContinuousSub E] (h : IsTorusSymbolAlong l K S g M)
    {g₁ : ∀ a, (ι → ZMod (K a)) →
    (ι → ZMod (K a)) → E} {M₁ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h₁ : IsTorusSymbolAlong l K S g₁ M₁) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q - g₁ a q' q)
      (fun p' p ↦ M p' p - M₁ p' p) :=
  IsTorusSymbolOn.sub h h₁

/-- **Symbols negate**: `-M` is a symbol of `-g`. -/
theorem neg [Neg E] [ContinuousNeg E] (h : IsTorusSymbolAlong l K S g M) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ -g a q' q) (fun p' p ↦ -M p' p) :=
  IsTorusSymbolOn.neg h

/-- **Symbols scale**: `r • M` is a symbol of `r • g`. -/
theorem const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E]
    (h : IsTorusSymbolAlong l K S g M) (r : R) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ r • g a q' q) (fun p' p ↦ r • M p' p) :=
  IsTorusSymbolOn.const_smul h r

/-- **Finite sums of symbols are symbols.** -/
theorem sum [AddCommMonoid E] [ContinuousAdd E] {J : Type*} (s : Finset J)
    {g : J → ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → E}
    {M : J → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → E}
    (h : ∀ j ∈ s, IsTorusSymbolAlong l K S (g j) (M j)) :
    IsTorusSymbolAlong l K S (fun a q' q ↦ ∑ j ∈ s, g j a q' q)
      (fun p' p ↦ ∑ j ∈ s, M j p' p) :=
  IsTorusSymbolOn.sum s h

/-- **A function into a finite product has a symbol when its components have.** -/
theorem pi {J : Type*} [Finite J] {F : J → Type*} [∀ j, TopologicalSpace (F j)]
    {g : ∀ a, (ι → ZMod (K a)) → (ι → ZMod (K a)) → ∀ j, F j}
    {M : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι → ∀ j, F j}
    (h : ∀ j, IsTorusSymbolAlong l K S (fun a q' q ↦ g a q' q j) fun p' p ↦ M p' p j) :
    IsTorusSymbolAlong l K S g M :=
  IsTorusSymbolOn.pi h

end IsTorusSymbolAlong

end CoreLean.WilsonLoop
