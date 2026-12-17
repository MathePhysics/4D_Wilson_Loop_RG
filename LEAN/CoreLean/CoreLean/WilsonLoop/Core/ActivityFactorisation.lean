import CoreLean.WilsonLoop.Core.ActivityMarks
import CoreLean.WilsonLoop.Core.ActivityPairUnion
import CoreLean.WilsonLoop.Core.ConditionedDirectSum
import CoreLean.WilsonLoop.Core.FluctuationIdentity
import CoreLean.WilsonLoop.Core.ParameterCoefficientProd

/-!
# The activity of a union of linked classes — `lem:fluctuation-identity`(iii)

The Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`): "for every
nonempty union `Z` of cubes of `π_{n+1}`, `𝖧(Z) = 0` unless `D^# ⊂ Z` and every linked class of
`Z` meets `Λ`, and then `𝖧(Z) = ⊗_C 𝖧_{𝔊(C)}(C)`, the product over the linked classes `C` of `Z`
[…]; in particular `𝖧(Z) = 𝖧(Z¹)⋯𝖧(Zᵐ)` for the connected components `Zⁱ` of `Z` if `𝔊 = ∅`."

The factorisation is proved in a binary form: for a union `Z = Z₁ ∪ Z₂` of two parts which share no
cube and no wall, the marks being split between them, `𝖧(Z) = J(𝖧₁(Z₁), 𝖧₂(Z₂))` for the data with
the marked factors of each part and a continuous bilinear `J` with `𝒳 = J(𝒳₁, 𝒳₂)`.  The product
over all the classes follows by applying it repeatedly.  The vanishing is in
`Core/ActivityVanishing.lean`, the relabelling of the marks in `Core/ActivityMarks.lean`.

## Main definitions

* `IsClassLocal`: at parameters on the unit polydisc which vanish outside `σ₁ ∪ σ₂`, the operators
  of `Z₁ ∪ Z₂` are the direct sum of those of `Z₁` at the parameters on `σ₁` and of `Z₂` at the
  parameters on `σ₂` (`ConditioningOperators.IsDirectSum`) when `Z₁`, `Z₂` are separated in the
  geometry and `Z'₁ ∪ σ₁` and `Z'₂ ∪ σ₂` share no cube and no wall: the Core's first fact on
  components, owed by the walk operators.

## Main statements

* `paramIntegral_union_of_isClassLocal`: **`f(Z₀; s) = J(f₁(Z¹₀; s¹), f₂(Z²₀; s²))`** for any
  integrands, and `IsActivityTermConstants.paramTerm_union_of_isClassLocal` for `𝖥(Z₀; ·)` in the
  setting of `lem:activity-term`.
* `activityTerm_union_of_eqOn`: the coefficients factorise,
  `𝖧(Z, Z₀) = J(𝖧₁(Z₁, Z¹₀), 𝖧₂(Z₂, Z²₀))`.
* `IsActivityTermConstants.activity_union_of_separated`: **`lem:fluctuation-identity`(iii)**, the
  factorisation, binary form: `𝖧(Z₁ ∪ Z₂) = J(𝖧₁(Z₁), 𝖧₂(Z₂))`.
* `IsActivityTermConstants.activity_union_of_isEmpty`,
  `IsActivityTermConstants.activity_eq_prod_components`: **`lem:fluctuation-identity`(iii)**
  without marks: `𝖧(Z₁ ∪ Z₂) = 𝖧(Z₁) 𝖧(Z₂)`, and `𝖧(Z) = Π_C 𝖧(C)` over the connected
  components `C` of `Z`.

## Implementation notes

* **The linked classes enter through their separation only.**  A union of linked classes of `Z`
  shares no cube and no wall with the other classes, and no set `D_G` meets both
  (`Cubes.separated_of_mem_parts_linkedClasses`); the binary statement takes two parts `Z₁`, `Z₂`
  separated in the graph of the walls and a splitting `e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊` of the marks whose sets
  `D_G` lie in `Z₁` for `𝔊₁` and in `Z₂` for `𝔊₂`; these are exactly the splittings of `Z` into two
  unions of linked classes when `D^# ⊆ Z`.
* **The parts** have the setting of `lem:activity-term` of the whole, with the products `m₁`,
  `m₂` of their marked factors (`IsActivitySetting.exists_comapMarks`).
* **The operators** (`IsClassLocal`) are a named obligation of the walk families, like
  `IsComponentLocal`; the geometry is asked to be proper and connected
  (`FluctuationGeometry.IsConnected`: the Core's domains and bonds are connected), and the grids
  nested.
* **Without marks** the Core's activity is a number, its `𝒳 = 1`; the statement takes values in a
  complete normed commutative `ℂ`-algebra with `m = 1`.

## References

* Core, `lem:fluctuation-identity`(iii) and its proof, `def:fluctuation-activities`(iv),(v),
  `lem:activity-term`, `lem:parameter-expansion`.
-/

open MeasureTheory ContinuousLinearMap Finset Function SimpleGraph

noncomputable section

universe u

namespace CoreLean.WilsonLoop

/-! ### The operator obligation and the factorisation of `f(Z₀; s)` -/

section ClassLocal

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {T F W ι 𝔊 : Type*} [Fintype T] [DecidableEq T]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- **The operators of separated parts are a direct sum** (Core, the first fact on components and
the proof of `lem:fluctuation-identity`(iii): "at `s` vanishing outside `σ`, by the first fact,
`Γ₀(s)` has no entries between bonds of different sets `S₀(Zⁱ₀)`, so that `Q(s)` is the direct sum
of the corresponding operators […]; and the component of `v(s; X)` on `S₀(Zⁱ₀)` depends on `X`
only at the bonds whose first ends lie in the sets `X(ω)` of the terms in `Cⁱ`, which are disjoint
for different `i`.  The operators of the factor `i` are those of `Zⁱ₀`, with the centre `(Zⁱ₀)'`,
at the parameters `s` on the cubes of `σ ∩ Cⁱ` and `0` on the other cubes outside `(Zⁱ₀)'`"): for
parts `Z₁`, `Z₂` separated in the geometry (`FluctuationGeometry.IsSeparated`), at parameters `s`
of the closed unit polydisc which vanish outside `σ₁ ∪ σ₂`, if `Z'₁ ∪ σ₁` and `Z'₂ ∪ σ₂` share no
cube and no wall, the form `Q(s)` and the source of `Z₁ ∪ Z₂` are the direct
sums of those of `Z₁` at the parameters `s` on `σ₁` and `0` elsewhere and of `Z₂` at the parameters
`s` on `σ₂` and `0` elsewhere, the two sources reading the Gaussian variable on disjoint sets of
bonds (`ConditioningOperators.IsDirectSum`).

The walk terms of a component of `Z'₀ ∪ σ` lie in it (the first fact), so the walk families of a
step owe this, as they owe `IsComponentLocal`; the separated parts are the unions of linked
classes of the Core's proof. -/
def IsClassLocal (K : FluctuationGeometry T ι 𝔊 g.Idx) (c : FibrePairing F W)
    (O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) : Prop :=
  ∀ (Z₁ Z₂ : Finset g.Idx) (σ₁ σ₂ : Finset G.Idx) (s : G.Idx → ℂ), K.IsSeparated Z₁ Z₂ →
    (∀ Δ, ‖s Δ‖ ≤ 1) → (∀ Δ ∉ σ₁ ∪ σ₂, s Δ = 0) →
    (wallGraph (ZMod G.num)).Separated (↑(CubeGrid.activityCentre g G Z₁ ∪ σ₁) : Set G.Idx)
      ↑(CubeGrid.activityCentre g G Z₂ ∪ σ₂) →
    (O (Z₁ ∪ Z₂) s).IsDirectSum (O Z₁ (σ₁.piecewise s 0)) (O Z₂ (σ₂.piecewise s 0)) c
      (K.bondsIn (Z₁ ∪ Z₂)) (K.bondsIn Z₁) (K.bondsIn Z₂)

variable {g G} in
/-- The obligation does not read the marks: it holds for the geometry with relabelled marks. -/
theorem IsClassLocal.comapMarks {𝔊' : Type*} {K : FluctuationGeometry T ι 𝔊 g.Idx}
    {c : FibrePairing F W} {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W}
    (h : IsClassLocal g G K c O) (f : 𝔊' → 𝔊) : IsClassLocal g G (K.comapMarks f) c O :=
  fun Z₁ Z₂ σ₁ σ₂ s hZ ↦ h Z₁ Z₂ σ₁ σ₂ s ⟨hZ.disjoint, hZ.domainCubes_subset, hZ.endCubes_subset⟩

omit [Fintype T] [DecidableEq T] in
/-- The extension by zero of the restriction of a field to `S` agrees with the field on `S`. -/
theorem extendByZero_restrict_apply {S : Finset T} (A : T → F) {b : T} (hb : b ∈ S) :
    extendByZero ℝ F ((↑) : S → T) (S.restrict A) b = A b :=
  extendByZero_apply_apply Subtype.val_injective (S.restrict A) ⟨b, hb⟩

variable {g G} [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {E₁ E₂ E' : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E₁] [CompleteSpace E₂]
  [CompleteSpace E'] {K : FluctuationGeometry T ι 𝔊 g.Idx} {c : FibrePairing F W}
  {O : Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₁ Z₂ : Finset g.Idx}
  {σ₁ σ₂ : Finset G.Idx} {s : G.Idx → ℂ}

/-- **`f(Z₁ ∪ Z₂; s) = J(f₁(Z₁; s¹), f₂(Z₂; s²))`** (Core, the proof of
`lem:fluctuation-identity`(iii): "hence `f(Z₀; s) = ⊗ᵢ f(Zⁱ₀; sⁱ)`, with the restrictions `sⁱ` of
`s`"), for any integrands: for operators of separated parts which are a direct sum
(`IsClassLocal`), separated unions `Z₁`, `Z₂` of cubes of a proper geometry
(`FluctuationGeometry.IsSeparated`), parameters `s` of the unit polydisc vanishing outside
`σ₁ ∪ σ₂` with `Z'₁ ∪ σ₁` and `Z'₂ ∪ σ₂` separated, invertible forms of the parts, integrands
`Φ = J(Φ₁, Φ₂)` with `Φᵢ` a function of the field on the bonds of `Zᵢ` for which the integrals of
`fᵢ` converge, and any mean, `f(Z₁ ∪ Z₂; s) = J(f₁(Z₁; s¹), f₂(Z₂; s²))` with `sⁱ` the parameters
`s` on `σᵢ` and `0` elsewhere. -/
theorem paramIntegral_union_of_isClassLocal (hO : IsClassLocal g G K c O) (hK : K.IsProper)
    (hZ : K.IsSeparated Z₁ Z₂) (hs : ∀ Δ, ‖s Δ‖ ≤ 1) (hs₀ : ∀ Δ ∉ σ₁ ∪ σ₂, s Δ = 0)
    (hsep : (wallGraph (ZMod G.num)).Separated
      (↑(CubeGrid.activityCentre g G Z₁ ∪ σ₁) : Set G.Idx) ↑(CubeGrid.activityCentre g G Z₂ ∪ σ₂))
    (hQ₁ : ((O Z₁ (σ₁.piecewise s 0)).condForm c (K.bondsIn Z₁)).complexDualMap.IsInvertible)
    (hQ₂ : ((O Z₂ (σ₂.piecewise s 0)).condForm c (K.bondsIn Z₂)).complexDualMap.IsInvertible)
    (J : E₁ →L[ℂ] E₂ →L[ℂ] E') (a : (T → F) × (T → F)) {Φ : (T → F) → E'}
    {Φ₁ : (T → F) → E₁} {Φ₂ : (T → F) → E₂} (hΦ : ∀ A, Φ A = J (Φ₁ A) (Φ₂ A))
    (hΦ₁ : DependsOn Φ₁ ↑(K.bondsIn Z₁)) (hΦ₂ : DependsOn Φ₂ ↑(K.bondsIn Z₂))
    (h₁ : (O Z₁ (σ₁.piecewise s 0)).IsCondIntegrable c (K.bondsIn Z₁)
      (Prod.map (K.bondsIn Z₁).restrict (K.bondsIn Z₁).restrict a)
      fun A ↦ Φ₁ (extendByZero ℝ F (↑) A))
    (h₂ : (O Z₂ (σ₂.piecewise s 0)).IsCondIntegrable c (K.bondsIn Z₂)
      (Prod.map (K.bondsIn Z₂).restrict (K.bondsIn Z₂).restrict a)
      fun A ↦ Φ₂ (extendByZero ℝ F (↑) A)) :
    paramIntegral K c O a (Z₁ ∪ Z₂) Φ s =
      J (paramIntegral K c O a Z₁ Φ₁ (σ₁.piecewise s 0))
        (paramIntegral K c O a Z₂ Φ₂ (σ₂.piecewise s 0)) := by
  have hS := hZ.bondsIn_union
  have hS₁ : K.bondsIn Z₁ ⊆ K.bondsIn (Z₁ ∪ Z₂) := hS ▸ subset_union_left
  have hS₂ : K.bondsIn Z₂ ⊆ K.bondsIn (Z₁ ∪ Z₂) := hS ▸ subset_union_right
  rw [paramIntegral_def, paramIntegral_def, paramIntegral_def]
  refine (hO Z₁ Z₂ σ₁ σ₂ s hZ hs hs₀ hsep).condIntegral_eq hS (hK.disjoint_bondsIn hZ.disjoint) hQ₁
    hQ₂ J a (fun A ↦ ?_) h₁ h₂
  rw [hΦ, hΦ₁ fun b hb ↦ ?_, hΦ₂ fun b hb ↦ ?_]
  · rw [extendByZero_restrict_apply A (hS₂ hb), extendByZero_restrict_apply A hb]
  · rw [extendByZero_restrict_apply A (hS₁ hb), extendByZero_restrict_apply A hb]

end ClassLocal

/-! ### The coefficients of a union of separated parts -/

/-- Parameters of the closed unit polydisc lie in the domain of the bounds of the operators of
`lem:activity-term`, for `e^{κ₁+1} > 1`. -/
theorem CubeGrid.mk_mem_activityDomain_compl_of_norm_le_one {n : ℕ} [NeZero n]
    {g G : CubeGrid n} {P : Type*} {Z₀ : Finset g.Idx} {κ₁ : ℝ} {𝓛 : Set P}
    (hR : 1 < Real.exp (κ₁ + 1)) {s : G.Idx → ℂ} (hs : ∀ Δ, ‖s Δ‖ ≤ 1) {l : P} (hl : l ∈ 𝓛) :
    (s, l) ∈ CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 :=
  CubeGrid.mk_mem_activityDomain.2 ⟨CubeGrid.mem_activityPolydisc.2 fun Δ hΔ ↦
    ⟨fun _ ↦ (hs Δ).trans_lt hR, fun h ↦ absurd (mem_compl.2 hΔ) h⟩, hl⟩

/-- The points of the unit box at `0` lie in the closed unit polydisc. -/
theorem ParamExp.norm_le_one_of_mem_unitBox {ι : Type*} {σ : Finset ι} {p : ι → ℂ}
    (hp : p ∈ ParamExp.unitBox σ 0) (i : ι) : ‖p i‖ ≤ 1 := by
  by_cases hi : i ∈ σ
  · obtain ⟨t, ⟨ht₀, ht₁⟩, hpt⟩ := (ParamExp.mem_unitBox.1 hp).1 i hi
    rw [hpt, Complex.norm_real, Real.norm_of_nonneg ht₀]
    exact ht₁
  · rw [(ParamExp.mem_unitBox.1 hp).2 i hi, Pi.zero_apply, norm_zero]
    exact zero_le_one

section Coefficients

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Z₁ Z₂ : Finset G.Idx} {a b : Finset g.Idx}

/-- The parameters of a union of pairs of two disjoint parts are those of the parts:
`(Z₁ ∪ Z₂) \ (Z¹₀ ∪ Z²₀)' = (Z₁ \ (Z¹₀)') ∪ (Z₂ \ (Z²₀)')`. -/
theorem union_sdiff_activityCentre_union (hZ : Disjoint Z₁ Z₂)
    (ha : CubeGrid.activityCentre g G a ⊆ Z₁) (hb : CubeGrid.activityCentre g G b ⊆ Z₂) :
    (Z₁ ∪ Z₂) \ CubeGrid.activityCentre g G (a ∪ b) =
      (Z₁ \ CubeGrid.activityCentre g G a) ∪ (Z₂ \ CubeGrid.activityCentre g G b) := by
  rw [CubeGrid.activityCentre_union]
  ext Δ
  simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨hΔ | hΔ, h₁, h₂⟩
    exacts [Or.inl ⟨hΔ, h₁⟩, Or.inr ⟨hΔ, h₂⟩]
  · rintro (⟨hΔ, h₁⟩ | ⟨hΔ, h₂⟩)
    · exact ⟨Or.inl hΔ, h₁, fun h ↦ disjoint_left.1 hZ hΔ (hb h)⟩
    · exact ⟨Or.inr hΔ, fun h ↦ disjoint_left.1 hZ (ha h) hΔ, h₂⟩

variable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [CompleteSpace E₂] {f : Finset g.Idx → (G.Idx → ℂ) → E}
  {f₁ : Finset g.Idx → (G.Idx → ℂ) → E₁} {f₂ : Finset g.Idx → (G.Idx → ℂ) → E₂}

/-- **The coefficients of a union of separated parts factorise** (Core, the proof of
`lem:fluctuation-identity`(iii): "the derivatives in the parameters of `σ` factorise, and
`𝖧(Z, Z₀) = ⊗ᵢ 𝖧_{𝔊(Cⁱ)}(Cⁱ, Zⁱ₀)`"): for disjoint `Z₁`, `Z₂`, unions `a`, `b` of cubes with
centres in `Z₁` and in `Z₂`, functions analytic on the boxes of their parameters, and
`f(a ∪ b; p) = J(f₁(a; p¹), f₂(b; p²))` on the box, `pⁱ` the point `p` on the parameters of the
part `i` and `0` elsewhere, `𝖧(Z₁ ∪ Z₂, a ∪ b) = J(𝖧₁(Z₁, a), 𝖧₂(Z₂, b))`. -/
theorem activityTerm_union_of_eqOn (J : E₁ →L[ℂ] E₂ →L[ℂ] E) (hZ : Disjoint Z₁ Z₂)
    (ha : CubeGrid.activityCentre g G a ⊆ Z₁) (hb : CubeGrid.activityCentre g G b ⊆ Z₂)
    (hf : AnalyticOnNhd ℂ (f (a ∪ b))
      (ParamExp.unitBox ((Z₁ ∪ Z₂) \ CubeGrid.activityCentre g G (a ∪ b)) 0))
    (hf₁ : AnalyticOnNhd ℂ (f₁ a) (ParamExp.unitBox (Z₁ \ CubeGrid.activityCentre g G a) 0))
    (hf₂ : AnalyticOnNhd ℂ (f₂ b) (ParamExp.unitBox (Z₂ \ CubeGrid.activityCentre g G b) 0))
    (h : ∀ p ∈ ParamExp.unitBox ((Z₁ ∪ Z₂) \ CubeGrid.activityCentre g G (a ∪ b)) 0,
      f (a ∪ b) p = J (f₁ a ((Z₁ \ CubeGrid.activityCentre g G a).piecewise p 0))
        (f₂ b ((Z₂ \ CubeGrid.activityCentre g G b).piecewise p 0))) :
    activityTerm g G f (Z₁ ∪ Z₂) (a ∪ b) =
      J (activityTerm g G f₁ Z₁ a) (activityTerm g G f₂ Z₂ b) := by
  set σ₁ := Z₁ \ CubeGrid.activityCentre g G a
  set σ₂ := Z₂ \ CubeGrid.activityCentre g G b
  have hσ := union_sdiff_activityCentre_union hZ ha hb
  have hσ₁ : (σ₁ ∪ σ₂) ∩ σ₁ = σ₁ := union_inter_cancel_left
  have hσ₂ : (σ₁ ∪ σ₂) ∩ σ₂ = σ₂ := union_inter_cancel_right
  have hd : Disjoint σ₁ σ₂ := hZ.mono sdiff_subset sdiff_subset
  rw [hσ] at hf h
  have key := ParamExp.coeff_eq_bilin_of_eqOn J hd subset_rfl hf (hσ₁ ▸ hf₁) (hσ₂ ▸ hf₂)
    (by rw [hσ₁, hσ₂]; exact h)
  rw [hσ₁, hσ₂] at key
  rw [activityTerm_def, activityTerm_def, activityTerm_def, hσ]
  exact key

end Coefficients

/-! ### The factorisation in the setting of `lem:activity-term` -/

namespace FluctuationData

variable {T F P ι 𝔊 Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype 𝔊] [DecidableEq Q]
  [DecidableEq T] [Fintype ι] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {D : FluctuationData T F P ι 𝔊 E}
  {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'}

variable {𝔊₁ 𝔊₂ : Type*} [Fintype 𝔊₁] [Fintype 𝔊₂] {e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊} {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
  {m₁ : ContinuousMultilinearMap ℂ (fun i : 𝔊₁ ↦ E (e (.inl i))) E₁}
  {m₂ : ContinuousMultilinearMap ℂ (fun j : 𝔊₂ ↦ E (e (.inr j))) E₂} {J : E₁ →L[ℂ] E₂ →L[ℂ] E'}
  {Z₁ Z₂ : Finset Q}

/-- **`𝖥(Z₁ ∪ Z₂; A) = J(𝖥₁(Z₁; A), 𝖥₂(Z₂; A))` when no set `D_G` meets the other part**:
`resummedTerm_union`, where the sets `D_G` of `𝔊₁` need not lie in `Z₁` but only avoid `Z₂`, and
those of `𝔊₂` avoid `Z₁`; if a set `D_G` does not lie in `Z₁ ∪ Z₂`, both sides vanish. -/
theorem resummedTerm_union_of_disjoint (hK : K.IsProper) (hZ : K.IsSeparated Z₁ Z₂)
    (h₁ : ∀ i, Disjoint (K.markedCubes (e (.inl i))) Z₂)
    (h₂ : ∀ j, Disjoint (K.markedCubes (e (.inr j))) Z₁)
    (hm : ∀ x, m x = J (m₁ fun i ↦ x (e (.inl i))) (m₂ fun j ↦ x (e (.inr j)))) (l : P)
    (A : T → F) :
    D.resummedTerm K m l (Z₁ ∪ Z₂) A =
      J ((D.comapMarks (e ∘ Sum.inl)).resummedTerm (K.comapMarks (e ∘ Sum.inl)) m₁ l Z₁ A)
        ((D.comapMarks (e ∘ Sum.inr)).resummedTerm (K.comapMarks (e ∘ Sum.inr)) m₂ l Z₂ A) := by
  by_cases h : ∀ x, K.markedCubes x ⊆ Z₁ ∪ Z₂
  · exact resummedTerm_union hK hZ (fun i ↦ (h₁ i).left_le_of_le_sup_right (h _))
      (fun j ↦ (h₂ j).left_le_of_le_sup_left (h _)) hm l A
  simp only [not_forall] at h
  obtain ⟨x, hx⟩ := h
  have h0 : D.resummedTerm K m l (Z₁ ∪ Z₂) A = 0 :=
    D.resummedTerm_eq_zero_of_not_subset K m l (fun h ↦ hx
      ((K.markedCubes_subset_markedUnion (mem_univ x)).trans h)) A
  obtain ⟨i | j, rfl⟩ := e.surjective x
  · rw [h0, resummedTerm_eq_zero_of_not_subset (D.comapMarks (e ∘ Sum.inl)) _ _ _ (fun h ↦ hx
      (((K.comapMarks _).markedCubes_subset_markedUnion (mem_univ i)).trans
        (h.trans subset_union_left))), map_zero, zero_apply]
  · rw [h0, resummedTerm_eq_zero_of_not_subset (D.comapMarks (e ∘ Sum.inr)) _ _ _ (fun h ↦ hx
      (((K.comapMarks _).markedCubes_subset_markedUnion (mem_univ j)).trans
        (h.trans subset_union_right))), map_zero]

end FluctuationData

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {Z₀ : Finset g.Idx} {l : P}

omit [CompleteSpace E'] in
/-- `lem:activity-term`: the integrals of `f(Z₀; s)` converge on the polydisc. -/
theorem isCondIntegrable_resummedTerm (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hZ₀ : Z₀.Nonempty)
    {σ : Finset G.Idx} (hσ : Disjoint σ (CubeGrid.activityCentre g G Z₀))
    (hO : IsActivityOperators c K O Z₀ σ κ₁ 𝓛 γf (cA / M ^ 4) CB) {s : G.Idx → ℂ}
    (hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ σ κ₁ 𝓛) :
    (O l Z₀ s).IsCondIntegrable c (K.bondsIn Z₀) 0
      fun A ↦ D.resummedTerm K m l Z₀ (extendByZero ℝ F (↑) A) := by
  simp_rw [FluctuationData.resummedTerm, FluctuationGeometry.pairSum_def]
  refine ConditioningOperators.IsCondIntegrable.finsetSum _
    (FluctuationGeometry.forall_mem_pairsOf.2 fun 𝒟 B hB hZ ↦ ?_)
  subst hZ
  exact hc.isCondIntegrable_pairTerm hS hB hZ₀ hσ hO hp

/-- **`f(Z₀; ·)` is analytic on every box of parameters at `0`** (`lem:fluctuation-identity`(i)),
in the setting of `lem:activity-term`: the boxes lie in the polydisc of
`analyticOnNhd_paramTerm_activityPolydisc`. -/
theorem analyticOnNhd_paramTerm (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hZ₀ : Z₀.Nonempty)
    (hO : IsActivityOperators c K O Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 γf (cA / M ^ 4)
      CB)
    (hl : l ∈ 𝓛) (σ : Finset G.Idx) :
    AnalyticOnNhd ℂ (D.paramTerm K m c O l 0 Z₀) (ParamExp.unitBox σ 0) :=
  (hc.analyticOnNhd_paramTerm_activityPolydisc hS hZ₀ hO hl).mono
    (hS.unitBox_subset_activityPolydisc_compl Z₀ σ)

variable {𝔊₁ 𝔊₂ E₁ E₂ : Type u} [Fintype 𝔊₁] [Fintype 𝔊₂] {e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊}
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂] [CompleteSpace E₂]
  {m₁ : ContinuousMultilinearMap ℂ (fun i : 𝔊₁ ↦ E (e (.inl i))) E₁}
  {m₂ : ContinuousMultilinearMap ℂ (fun j : 𝔊₂ ↦ E (e (.inr j))) E₂} {J : E₁ →L[ℂ] E₂ →L[ℂ] E'}
  {a b : Finset g.Idx}

/-- **`f(Z¹₀ ∪ Z²₀; s) = J(f₁(Z¹₀; s¹), f₂(Z²₀; s²))`** (Core, the proof of
`lem:fluctuation-identity`(iii)), in the setting of `lem:activity-term` for the data with the marked
factors of each part: for separated nonempty unions `a`, `b` of cubes of a proper geometry, no set
`D_G` of a part meeting the other, `𝒳 = J(𝒳₁, 𝒳₂)`, operators with the bounds of the walk
expansions whose separated parts are a direct sum (`IsClassLocal`), and parameters `s` of the unit
polydisc which vanish outside `σ₁ ∪ σ₂` with `a' ∪ σ₁` and `b' ∪ σ₂` separated, `f(a ∪ b; s)` is
`J` of `f₁(a; ·)` at the parameters `s` on `σ₁` and of `f₂(b; ·)` at those on `σ₂`. -/
theorem paramTerm_union_of_isClassLocal (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hK : K.IsProper) (hab : K.IsSeparated a b) (ha : a.Nonempty) (hb : b.Nonempty)
    (hd₁ : ∀ i, Disjoint (K.markedCubes (e (.inl i))) b)
    (hd₂ : ∀ j, Disjoint (K.markedCubes (e (.inr j))) a)
    (hm : ∀ x, m x = J (m₁ fun i ↦ x (e (.inl i))) (m₂ fun j ↦ x (e (.inr j))))
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {σ₁ σ₂ : Finset G.Idx} {s : G.Idx → ℂ}
    (hs : ∀ Δ, ‖s Δ‖ ≤ 1) (hs₀ : ∀ Δ ∉ σ₁ ∪ σ₂, s Δ = 0)
    (hsep : (wallGraph (ZMod G.num)).Separated
      (↑(CubeGrid.activityCentre g G a ∪ σ₁) : Set G.Idx) ↑(CubeGrid.activityCentre g G b ∪ σ₂)) :
    D.paramTerm K m c O l 0 (a ∪ b) s =
      J ((D.comapMarks (e ∘ Sum.inl)).paramTerm (K.comapMarks (e ∘ Sum.inl)) m₁ c O l 0 a
          (σ₁.piecewise s 0))
        ((D.comapMarks (e ∘ Sum.inr)).paramTerm (K.comapMarks (e ∘ Sum.inr)) m₂ c O l 0 b
          (σ₂.piecewise s 0)) := by
  obtain ⟨_, hS₁⟩ := hS.exists_comapMarks (e ∘ Sum.inl) m₁
  obtain ⟨_, hS₂⟩ := hS.exists_comapMarks (e ∘ Sum.inr) m₂
  have hpw : ∀ σ : Finset G.Idx, ∀ Δ, ‖σ.piecewise s 0 Δ‖ ≤ 1 := fun σ Δ ↦ by
    by_cases hΔ : Δ ∈ σ <;> simp [hΔ, hs Δ]
  have hQ : ∀ {Z₀ : Finset g.Idx} {σ : Finset G.Idx}, Z₀.Nonempty →
      ((O l Z₀ (σ.piecewise s 0)).condForm c (K.bondsIn Z₀)).complexDualMap.IsInvertible :=
    fun {Z₀ σ} hZ₀ ↦ by
      obtain ⟨h₁, h₂⟩ := ProbabilityTheory.mem_complexGaussianForms.1
        ((hO Z₀ hZ₀).condForm_mem_complexGaussianForms hγ
          (CubeGrid.mk_mem_activityDomain_compl_of_norm_le_one hS.one_lt_exp (hpw σ) hl))
      exact isInvertible_complexDualMap h₁ h₂
  exact paramIntegral_union_of_isClassLocal hcl hK hab hs hs₀ hsep (hQ ha) (hQ hb) J 0
    (FluctuationData.resummedTerm_union_of_disjoint hK hab hd₁ hd₂ hm l)
    (fun A A' h ↦ hS₁.isData.isLocal.resummedTerm_congr m₁ hS₁.isMarkedOn l a h)
    (fun A A' h ↦ hS₂.isData.isLocal.resummedTerm_congr m₂ hS₂.isMarkedOn l b h)
    (hc.isCondIntegrable_resummedTerm hS₁ ha disjoint_compl_left (hO a ha)
      (CubeGrid.mk_mem_activityDomain_compl_of_norm_le_one hS₁.one_lt_exp (hpw σ₁) hl))
    (hc.isCondIntegrable_resummedTerm hS₂ hb disjoint_compl_left (hO b hb)
      (CubeGrid.mk_mem_activityDomain_compl_of_norm_le_one hS₂.one_lt_exp (hpw σ₂) hl))

/-- **`lem:fluctuation-identity`(iii), the factorisation (Core: "if `Z = C¹ ∪ ⋯ ∪ Cᵏ` with linked
classes `Cⁱ`, then `𝖧(Z) = ⊗ᵢ 𝖧_{𝔊(Cⁱ)}(Cⁱ)`")**, for two parts: for unions `Z₁`, `Z₂` of cubes of
`π_{n+1}` which share no cube and no wall, both nonempty, and a splitting `e : 𝔊₁ ⊕ 𝔊₂ ≃ 𝔊` of the
marks whose sets `D_G` lie in `Z₁` for `𝔊₁` and in `Z₂` for `𝔊₂`, with `𝒳 = J(𝒳₁, 𝒳₂)`, the
activity of `Z₁ ∪ Z₂` is `J` of the activities of the parts, those of the data and the geometry
with the marks of `𝔊₁` and of `𝔊₂`: `𝖧(Z₁ ∪ Z₂) = J(𝖧_{𝔊₁}(Z₁), 𝖧_{𝔊₂}(Z₂))`.

The hypotheses are those of `lem:activity-term` (the parts then have theirs,
`IsActivitySetting.exists_comapMarks`), a positive
`γ_f`, nested grids, a proper and connected geometry (the Core's domains and bonds are connected)
and the operator obligation `IsClassLocal`.  A union of linked classes of `Z` and the union of the
others are such parts when `D^# ⊆ Z` (`Cubes.separated_of_mem_parts_linkedClasses`); otherwise
`𝖧(Z) = 0` (`FluctuationData.activity_paramTerm_eq_zero_of_not_subset`).  The Core's proof:
`Z₀ ↦ (Z¹₀, Z²₀)` is a bijection of the pairs (`sum_activityPairs_union`), the integrand and the
operators of `Z¹₀ ∪ Z²₀` split (`paramTerm_union_of_isClassLocal`) at the parameters of
`σ = Z \ (Z¹₀ ∪ Z²₀)'`, and the coefficients factorise (`activityTerm_union_of_eqOn`). -/
theorem activity_union_of_separated (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) {Z₁ Z₂ : Finset G.Idx}
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂) (hZ₁ : Z₁.Nonempty)
    (hZ₂ : Z₂.Nonempty) (he₁ : ∀ i, K.markedCover g G (e (.inl i)) ⊆ Z₁)
    (he₂ : ∀ j, K.markedCover g G (e (.inr j)) ⊆ Z₂)
    (hm : ∀ x, m x = J (m₁ fun i ↦ x (e (.inl i))) (m₂ fun j ↦ x (e (.inr j))))
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) :
    activity g G (D.paramTerm K m c O l 0) (Z₁ ∪ Z₂) =
      J (activity g G
          ((D.comapMarks (e ∘ Sum.inl)).paramTerm (K.comapMarks (e ∘ Sum.inl)) m₁ c O l 0) Z₁)
        (activity g G
          ((D.comapMarks (e ∘ Sum.inr)).paramTerm (K.comapMarks (e ∘ Sum.inr)) m₂ c O l 0) Z₂) := by
  obtain ⟨_, hS₁⟩ := hS.exists_comapMarks (e ∘ Sum.inl) m₁
  obtain ⟨_, hS₂⟩ := hS.exists_comapMarks (e ∘ Sum.inr) m₂
  have hd := disjoint_coe.1 hZ.disjoint
  refine activity_union_of_activityTerm J hg hZ hZ₁ hZ₂ fun a b ha hb ↦ ?_
  have ha' := ha.activityCentre_subset
  have hb' := hb.activityCentre_subset
  refine activityTerm_union_of_eqOn J hd ha' hb'
    (hc.analyticOnNhd_paramTerm hS (ha.nonempty.mono subset_union_left)
      (hO _ (ha.nonempty.mono subset_union_left)) hl _)
    (hc.analyticOnNhd_paramTerm hS₁ ha.nonempty (hO a ha.nonempty) hl _)
    (hc.analyticOnNhd_paramTerm hS₂ hb.nonempty (hO b hb.nonempty) hl _) fun p hp ↦ ?_
  rw [union_sdiff_activityCentre_union hd ha' hb'] at hp
  refine hc.paramTerm_union_of_isClassLocal hγ hS hK (hKc.isSeparated hg hZ ha' hb') ha.nonempty
    hb.nonempty (fun i ↦ CubeGrid.disjoint_of_cover_subset_of_activityCentre_subset (he₁ i) hd hb')
    (fun j ↦ CubeGrid.disjoint_of_cover_subset_of_activityCentre_subset (he₂ j) hd.symm ha')
    hm hO hcl hl
    (ParamExp.norm_le_one_of_mem_unitBox hp) (ParamExp.mem_unitBox.1 hp).2 ?_
  rwa [union_sdiff_of_subset ha', union_sdiff_of_subset hb']

end IsActivityTermConstants

/-! ### Without marks: the product over the components -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P 𝔸 : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [IsEmpty 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P]
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)]
  [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)] [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  [CompleteSpace 𝔸] {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E 𝔸} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P}

/-- **`𝖧(Z₁ ∪ Z₂) = 𝖧(Z₁) 𝖧(Z₂)` without marks** (Core, `lem:fluctuation-identity`(iii) with
`𝔊 = ∅`, where `𝒳 = 1` and the activities are numbers): for unions `Z₁`, `Z₂` of cubes of
`π_{n+1}` which share no cube and no wall, both nonempty, with values in a complete normed
commutative `ℂ`-algebra (`ℂ` for the Core) and the empty product `m = 1`, under the hypotheses of
`activity_union_of_separated`. -/
theorem activity_union_of_isEmpty (hc : IsActivityTermConstants.{u} c γf CB cA CA) (hγ : 0 < γf)
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (hg : g.side ∣ G.side)
    (hK : K.IsProper) (hKc : K.IsConnected) {Z₁ Z₂ : Finset G.Idx}
    (hZ : (wallGraph (ZMod G.num)).Separated (Z₁ : Set G.Idx) Z₂) (hZ₁ : Z₁.Nonempty)
    (hZ₂ : Z₂.Nonempty) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) :
    activity g G (D.paramTerm K m c O l 0) (Z₁ ∪ Z₂) =
      activity g G (D.paramTerm K m c O l 0) Z₁ * activity g G (D.paramTerm K m c O l 0) Z₂ := by
  let e : 𝔊 ⊕ 𝔊 ≃ 𝔊 := Equiv.equivOfIsEmpty _ _
  have hm' : ∀ (f : 𝔊 → 𝔊) l A, (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun x ↦ E (f x))
      (1 : 𝔸) fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A := fun f l A ↦ by
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply, hm]
  have h := activity_union_of_separated (e := e)
    (m₁ := ContinuousMultilinearMap.constOfIsEmpty ℂ _ 1)
    (m₂ := ContinuousMultilinearMap.constOfIsEmpty ℂ _ 1) (J := ContinuousLinearMap.mul ℂ 𝔸) hc hγ
    hS hg hK hKc hZ hZ₁ hZ₂ isEmptyElim isEmptyElim (fun x ↦ by simp [hm]) hO hcl hl
  have h₁ : (D.comapMarks (e ∘ Sum.inl)).paramTerm (K.comapMarks (e ∘ Sum.inl))
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun i ↦ E (e (.inl i))) 1) c O l 0 =
      D.paramTerm K m c O l 0 :=
    FluctuationData.paramTerm_comapMarks (fun x ↦ isEmptyElim x) (hm' _) c O l 0
  have h₂ : (D.comapMarks (e ∘ Sum.inr)).paramTerm (K.comapMarks (e ∘ Sum.inr))
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun j ↦ E (e (.inr j))) 1) c O l 0 =
      D.paramTerm K m c O l 0 :=
    FluctuationData.paramTerm_comapMarks (fun x ↦ isEmptyElim x) (hm' _) c O l 0
  rwa [h₁, h₂, ContinuousLinearMap.mul_apply'] at h

/-- **`lem:fluctuation-identity`(iii) without marks** (Core: "if `Z = C¹ ∪ ⋯ ∪ Cᵏ` with linked
classes `Cⁱ`, then `𝖧(Z) = ⊗ᵢ 𝖧_{𝔊(Cⁱ)}(Cⁱ)`", with `𝔊 = ∅`, where the linked classes are the
components and the activities are numbers): the activity of a nonempty union `Z` of cubes of
`π_{n+1}` is the product of the activities of its components (`def:localisation`(iii)), with
values in a complete normed commutative `ℂ`-algebra and `m = 1`, under the hypotheses of
`activity_union_of_separated`. -/
theorem activity_eq_prod_components (hc : IsActivityTermConstants.{u} c γf CB cA CA)
    (hγ : 0 < γf) (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hg : g.side ∣ G.side) (hK : K.IsProper) (hKc : K.IsConnected) (hm : ∀ x, m x = 1)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hcl : IsClassLocal g G K c (O l)) (hl : l ∈ 𝓛) {Z : Finset G.Idx} (hZ : Z.Nonempty) :
    activity g G (D.paramTerm K m c O l 0) Z =
      ∏ C ∈ Cubes.components Z, activity g G (D.paramTerm K m c O l 0) C := by
  rw [Cubes.components_eq_parts_componentsIn]
  exact eq_prod_parts_componentsIn (fun _ _ htu ht hu ↦
    hc.activity_union_of_isEmpty hγ hS hg hK hKc htu ht hu hm hO hcl hl) hZ

end IsActivityTermConstants

end CoreLean.WilsonLoop
