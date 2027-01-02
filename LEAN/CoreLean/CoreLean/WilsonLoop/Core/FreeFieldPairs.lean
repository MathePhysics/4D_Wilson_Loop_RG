module

public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.RepExplicitConditions
public import CoreLean.WilsonLoop.Core.TrivialPairMembership

/-!
# Pairs with a free field

Supplement `lem:free-field-pairs`: a pair `(e^{ia𝐀}𝐔₀, 𝐉'')` over a pair `(𝐔₀, 𝐉₀)` of the kind (i)
of `𝔈°_j(X; θρ̄)` with the gauge field `U₀`, whose field has `a_j‖𝐀‖_∞, a_j²‖∇_{U₀}𝐀‖_∞ ≤ ρ̄₂` and
which with the real part `U₀` is a representative of `𝔘^c_j(X; α₀, α₁)`, is a pair with a free field
(Core `def:evaluation-pairs`(iv)) of `𝔈°_j(X; θρ̄)`, hence a pair of the pointwise class
`deepRepOver`, which contains `𝔓_j(X)`, for `α₀, α₁` as in Core `eq:pairs-machinery`. The
membership in `𝔓_j(X)` itself (`derivedOver`) is proved over the trivial pair, in
`Core/NearPairJoin.lean`. The family clause of the lemma is in `Core/FreeFieldFamilies.lean`
(coordinates) and `Core/FreeFieldFormations.lean` (along a formation).

## Main definitions

* `StepRadii.IsFreeFieldRadii`: the conditions on the numbers which the lemma uses.
* `deepRepOver`: a pointwise class containing the set `𝔓_m(X̂)` of Core `def:derived-terms`
  (`derivedOver`): the pairs which a pair of `𝔈°_m(X̂; ρ̄)` (`IsDeepPair`, with some forms)
  carries and which with its gauge field as the real part are representatives of
  `𝔘^c_m(X̂; α₀, α₁)`.

## Main statements

* `StepRadii.IsFreeFieldRadii.isExplicit_trivial`: the trivial pair on the whole torus satisfies
  the explicit conditions with the radii `θρ̄`, with the forms zero.
* `freeField_deepFormed`: the pair is formed as a pair with a free field over the root (kind (iv)).
* `freeField_explicitConditions`: the explicit conditions of the pair, with the forms of its
  representative (the verification of (E1), (E3), (E4) in the proof of the Supplement).
* `freeField_isDeepPair`: the pair, with the forms of its representative and the form of the base
  of the pair of the kind (i), belongs to `𝔈°_j(X; ρ̄)` (`IsDeepPair`).
* `freeField_mem_deepRepOver`: **Supplement `lem:free-field-pairs`**, the membership in the
  larger class `deepRepOver`; `freeField_mem_deepRepOver_deepFormed`: with the formation of the
  pair which carries it.
* `derivedOver_subset_deepRepOver`: the set `𝔓_m(X̂)` (`derivedOver`) lies in `deepRepOver`.

## Implementation notes

* The pair `(𝐔₀, 𝐉₀)` of the kind (i) of `𝔈°_j(X; θρ̄)` is the restriction `r.P.restrict j Ω X` of a
  root `r` of the supplied pool `𝓡₀` of roots of the first two forms (`DeepFormed.root`); the
  results hold relative to that pool, which they do not identify with the trivial or indicated
  minimiser roots of the source, and the stored point `r.R` of the root, the second argument of
  `DeepFormed`, is real only when the pool provides it (for `stepRoots`, by
  `exists_of_mem_stepRoots` and the regularity of the base); this is not proved here. The pair
  comes with the explicit conditions with the radii `θρ̄` (`PairSize.strict`), on an interior
  separated domain (the torus setting of the proof makes every domain interior; here interiority
  is a hypothesis), and with the form of its base and the regularity of its gauge field in the
  layers (`Root.HasBaseForm`, with the factors of the radii `ρ̄⁺`), which the free-field pair
  inherits: it has the same label, gauge field and root (`Root.HasBaseForm.of_label`). An
  arbitrary root of `𝓡₀` does not determine this form.
* Over the trivial gauge field the base is `1` with the form `0`
  (`StepRadii.IsFreeFieldRadii.hasBaseForm_one`); its regularity asks the constant `Kreg` of the
  radii to be at least `1` and the numbers `reg` to be nonnegative, conditions of the validity of
  the radii which `IsFreeFieldRadii` does not contain.
* The numbers: the Supplement takes `ρ̄`, `α₀`, `α₁` with the hypotheses of Core
  `prop:pairs-machinery`, whose `prop:far-terms-pairs` allows a constant `Cα ≥ r₀/r₁` in
  `eq:step-condition`. The statements take the conditions `StepRadii.IsFreeFieldRadii` which the
  proof uses, implied by the validity with every `Cα` (`StepRadii.IsValid.isFreeFieldRadii`), and so
  by that of `ρ.const r₀ r₁ c`, whose constant is `max 1 (r₀ / r₁)`.
* The scale `j` is at most the depth `S.k` of the sequence, as in the Supplement (`j ≤ n + 1`).
* The set `𝔓_m(X̂)` and the class `deepRepOver`. The pairs of `𝔈°` of the Core come with their
  formation: a holomorphic family on a connected open set meeting the real points, with the real
  gauge field fixed, its limits at a closed radius, and the conditions of `def:other-terms` on the
  whole formation ("Continuation along a formation"). In the maintainers' reading of Core
  `def:derived-terms` (MathePhysics/4D_Wilson_Loop_RG#114) the join to a real pair is part of
  the formation (`lem:real-point`; the proof of Supplement `lem:free-field-pairs` builds the
  formation and its limit), so the set `𝔓_m(X̂)` is `derivedOver`, which asks that the pair be
  joined to real pairs by a segment of analytic witnesses (`JoinedToReal`). `IsDeepPair` and
  `DeepFormed` record the formation pointwise, so `deepRepOver` is a larger class:
  `derivedOver ⊆ deepRepOver` (`derivedOver_subset_deepRepOver`), terms on `deepRepOver` restrict
  to `derivedOver`, and the membership in `deepRepOver` proved here is weaker than the lemma. The
  membership of the free-field pairs in `derivedOver` needs a join of their family, which for a
  root at complex data would move the root as well; over the trivial pair it is
  `freeField_mem_derivedOver_trivialRoot` (`Core/NearPairJoin.lean`).

## References

* Supplement `lem:free-field-pairs`.
* Core `def:evaluation-pairs`, `def:derived-terms`, `prop:pairs-machinery` (`eq:pairs-machinery`),
  `prop:far-terms-pairs` (`eq:step-condition`), `def:pair-space`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The numbers -/

/-- **The conditions on the numbers which `lem:free-field-pairs` uses**, for the radii
`ρ̄ = (r₀, r₁)`
with the numbers `θ`, `β`, `C_J` of `ρ`: `1/2 ≤ θ < 1`, `0 ≤ β ≤ 1/4`, `1 ≤ C_J`, and `r₀, r₁ ≥ 0`.
They are the conditions of `StepRadii.IsValid` which do not involve `Cα`, `c` or the size of the
radii and which the general proof uses; the trivial base asks in addition `1 ≤ Kreg` and `0 ≤ reg`
(`hasBaseForm_one`), also conditions of the validity. -/
structure StepRadii.IsFreeFieldRadii (ρ : StepRadii) (r₀ r₁ : ℝ) : Prop where
  half_le : 1 / 2 ≤ ρ.θ
  lt_one : ρ.θ < 1
  β_nonneg : 0 ≤ ρ.β
  β_le : ρ.β ≤ 1 / 4
  one_le_CJ : 1 ≤ ρ.CJ
  r₀_nonneg : 0 ≤ r₀
  r₁_nonneg : 0 ≤ r₁

omit [NeZero N] in
/-- **The hypotheses of Core `prop:far-terms-pairs` give the conditions**: the validity of the
constant radii with any constant `Cα` of `eq:step-condition` (for `Cα = max 1 (r₀ / r₁)` this is the
validity of `ρ.const r₀ r₁ c`). -/
theorem StepRadii.IsValid.isFreeFieldRadii {ρ : StepRadii} {r₀ r₁ c Cα : ℝ} {L : ℕ}
    (h : ({ ρ.const r₀ r₁ c with Cα := Cα } : StepRadii).IsValid N L) :
    ρ.IsFreeFieldRadii r₀ r₁ :=
  ⟨h.half_le, h.lt_one, h.β_nonneg, h.β_le, h.one_le_CJ, h.ρ₀_nonneg 0, h.ρ₁_nonneg 0⟩

namespace StepRadii.IsFreeFieldRadii

variable {ρ : StepRadii} {r₀ r₁ c : ℝ}

/-- The factors of the radii `θρ̄` are at most those of the radii `ρ̄⁺`. -/
theorem factor_strict_le_large (h : ρ.IsFreeFieldRadii r₀ r₁) (j i : ℕ) :
    (ρ.const r₀ r₁ c).factor .strict j i ≤ (ρ.const r₀ r₁ c).factor .large j i := by
  change ρ.θ * layerFactor ρ.β j i ≤ ρ.θ * layerFactor ρ.β j i +
    min (ρ.β * ρ.θ / 2) ((1 - ρ.θ) * (1 - ρ.β)) * 2⁻¹ ^ (j - i)
  refine le_add_of_nonneg_right (mul_nonneg (le_min ?_ ?_) (by positivity))
  · have := mul_nonneg h.β_nonneg (show 0 ≤ ρ.θ by linarith only [h.half_le])
    exact div_nonneg this zero_le_two
  · exact mul_nonneg (by linarith only [h.lt_one]) (by linarith only [h.β_le])

/-- **The conditions with the radii `θρ̄` imply those with the radii `ρ̄⁺`**, for the constant
radii. -/
theorem isExplicit_large {Q : PairSetting hG S} (h : ρ.IsFreeFieldRadii r₀ r₁) {P : PairData S N}
    (h0 : P.Ω 0 = Set.univ) (hanti : ∀ i < P.j, P.Ω (i + 1) ⊆ P.Ω i)
    (hE : P.IsExplicit Q (ρ.const r₀ r₁ c) .strict) : P.IsExplicit Q (ρ.const r₀ r₁ c) .large := by
  obtain ⟨hg, A', K, ψ, p, hq⟩ := hE
  have hCJ : 0 ≤ ρ.CJ := zero_le_one.trans h.one_le_CJ
  have hBr : 0 ≤ Q.Br := zero_le_one.trans Q.one_le_Br
  have hθr : ρ.θ * r₀ ≤ 1 * r₀ := mul_le_mul_of_nonneg_right h.lt_one.le h.r₀_nonneg
  have hr (B : CoverBox) (i : ℕ) : B.side * a0 S / sp S.L S.k i * Q.Br * (ρ.θ * r₀) ≤
      B.side * a0 S / sp S.L S.k i * Q.Br * (1 * r₀) := by
    have := Lattices.sp_pos (k := S.k) S.Lpos i
    exact mul_le_mul_of_nonneg_left hθr (by have := a0_pos S; positivity)
  exact ⟨⟨fun i hi B hB ↦ (hg.box_class i hi B hB).mono_const (hr B i),
    fun B hB hB' ↦ (hg.box_top B hB hB').mono_const (hr B P.j)⟩, A', K, ψ, p,
    hq.mono Q.βd_pos.le h0 hanti (fun i _ ↦ h.factor_strict_le_large P.j i) (fun _ ↦ h.r₀_nonneg)
      (fun _ ↦ h.r₁_nonneg) hCJ⟩

/-- At the scale of the pair the factors of the constant radii are at least `θ ≥ 1/2`. -/
theorem half_le_factor (h : ρ.IsFreeFieldRadii r₀ r₁) (s : PairSize) (j : ℕ) :
    1 / 2 ≤ (ρ.const r₀ r₁ c).factor s j j := by
  have hs : 1 / 2 ≤ (ρ.const r₀ r₁ c).factor .strict j j := by
    change 1 / 2 ≤ ρ.θ * layerFactor ρ.β j j
    rw [layerFactor_self, mul_one]
    exact h.half_le
  cases s
  · exact hs
  · exact hs.trans (h.factor_strict_le_large j j)

/-- A number `t ≥ 0` is at most twice its product with the factor at the scale of the pair. -/
theorem half_le_factor_mul (h : ρ.IsFreeFieldRadii r₀ r₁) (s : PairSize) (j : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : t / 2 ≤ (ρ.const r₀ r₁ c).factor s j j * t := by
  nlinarith only [h.half_le_factor (c := c) s j, ht]

/-- **The numbers of `eq:pairs-machinery` against the radii** (the proof of Supplement
`lem:free-field-pairs`): for `α₀ ≤ r̄₀/(2C_J)` and `α₁ ≤ r̄₁/2`, at the scale of the pair
`α₀ ≤ d r̄₀`, `α₁ ≤ d r̄₁` and `α₀ ≤ d r̄₀/C_J` with the factor `d ≥ 1/2` of the constant radii. -/
theorem le_factor_mul {α₀ α₁ : ℝ} (h : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hα₁ : α₁ ≤ r₁ / 2) (s : PairSize) (j : ℕ) :
    α₀ ≤ (ρ.const r₀ r₁ c).factor s j j * (ρ.const r₀ r₁ c).ρ₀ j ∧
      α₁ ≤ (ρ.const r₀ r₁ c).factor s j j * (ρ.const r₀ r₁ c).ρ₁ j ∧
      α₀ ≤ (ρ.const r₀ r₁ c).factor s j j * ((ρ.const r₀ r₁ c).ρ₀ j / (ρ.const r₀ r₁ c).CJ) := by
  have hCJ : 1 ≤ ρ.CJ := h.one_le_CJ
  have hJ : 0 ≤ r₀ / ρ.CJ := div_nonneg h.r₀_nonneg (zero_le_one.trans hCJ)
  have hα₀J : α₀ ≤ r₀ / ρ.CJ / 2 := hα₀.trans_eq (by rw [div_div, mul_comm ρ.CJ])
  have hα₀r : α₀ ≤ r₀ / 2 :=
    hα₀J.trans (div_le_div_of_nonneg_right (div_le_self h.r₀_nonneg hCJ) zero_le_two)
  exact ⟨hα₀r.trans (h.half_le_factor_mul s j h.r₀_nonneg),
    hα₁.trans (h.half_le_factor_mul s j h.r₁_nonneg), hα₀J.trans (h.half_le_factor_mul s j hJ)⟩

/-- The factors of the constant radii are nonnegative, at every layer. -/
theorem factor_nonneg (h : ρ.IsFreeFieldRadii r₀ r₁) (s : PairSize) (j i : ℕ) :
    0 ≤ (ρ.const r₀ r₁ c).factor s j i := by
  have hs : 0 ≤ (ρ.const r₀ r₁ c).factor .strict j i :=
    mul_nonneg (show 0 ≤ ρ.θ by linarith only [h.half_le])
      (layerFactor_nonneg (show ρ.β ≤ 1 by linarith only [h.β_le]) j i)
  cases s
  · exact hs
  · exact hs.trans (h.factor_strict_le_large j i)

/-- **The base of a root over the trivial gauge field** is the gauge field `1` with the form `0`:
for the constant radii the bounds of the form `0` hold, and the gauge field `1` is regular in the
layers, if the constant `Kreg` of the regularity is at least `1` and the numbers `reg` are
nonnegative (as the validity of the radii, with any `Cα`, asks: `StepRadii.IsValid.one_le_Kreg`,
`StepRadii.IsValid.reg_nonneg`). -/
theorem hasBaseForm_one (h : ρ.IsFreeFieldRadii r₀ r₁) (hK : 1 ≤ ρ.Kreg)
    (hreg : ∀ i, 0 ≤ ρ.reg i) {βd : ℝ} {s : PairSize} {r : Root S N}
    {p : PairData S N × BaseForms N S} (hW : r.W = p.1.U) (hU : p.1.U = 1) (hB : p.2.base = 0) :
    r.HasBaseForm βd (ρ.const r₀ r₁ c) s hG p :=
  ⟨hB ▸ IsBaseForm.zero hW fun i _ ↦ mul_nonneg (h.factor_nonneg s p.1.j i) h.r₁_nonneg,
    isLayerRegular_one hK (fun i ↦ mul_nonneg (h.factor_nonneg s p.1.j i) (hreg i)) hU⟩

/-- **The trivial pair satisfies the explicit conditions with the radii `θρ̄`** (Supplement
`lem:free-field-pairs`, the first paragraph of the proof): on every domain `X` at every scale `j`,
with the label of the whole torus, the gauge field `id`, the gauge transformation `id` and the
forms zero. -/
theorem isExplicit_trivial (hρ : ρ.IsFreeFieldRadii r₀ r₁) (Q : PairSetting hG S) (j : ℕ)
    (X : Set (Tor (ellT S.L S.mT))) :
    (⟨j, fun _ ↦ univ, X, 1, 0, 1⟩ : PairData S N).IsExplicit Q (ρ.const r₀ r₁ c) .strict := by
  have hθ : 0 ≤ ρ.θ := le_trans (by norm_num) hρ.half_le
  have hd (i : ℕ) : 0 ≤ (ρ.const r₀ r₁ c).factor .strict j i := hρ.factor_nonneg .strict j i
  have h₀ (i : ℕ) : 0 ≤ (ρ.const r₀ r₁ c).factor .strict j i * (ρ.const r₀ r₁ c).ρ₀ i :=
    mul_nonneg (hd i) hρ.r₀_nonneg
  have h₁ (i : ℕ) : 0 ≤ (ρ.const r₀ r₁ c).factor .strict j i * (ρ.const r₀ r₁ c).ρ₁ i :=
    mul_nonneg (hd i) hρ.r₁_nonneg
  have hJ (i : ℕ) : 0 ≤ (ρ.const r₀ r₁ c).factor .strict j i *
      ((ρ.const r₀ r₁ c).ρ₀ i / (ρ.const r₀ r₁ c).CJ) :=
    mul_nonneg (hd i) (div_nonneg hρ.r₀_nonneg (zero_le_one.trans hρ.one_le_CJ))
  have hz := G.lie_subset_lieC G.zero_mem_lie
  have hA (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W 0 = 0 := by simp [Ad]
  refine ⟨layerGauges_trivial (zero_le_one.trans Q.one_le_Br) fun _ ↦ mul_nonneg hθ hρ.r₀_nonneg,
    0, 0, 0, 0, ?_⟩
  exact
    { rep := fun _ _ _ ↦ by simp [expU_zero]
      real_mem := fun _ _ ↦ G.carrier.one_mem
      pair_mem := fun _ _ ↦ G.complexified.one_mem
      form_mem := fun _ _ _ ↦ hz
      plaq_real := fun i x _ μ ν _ _ ↦ plaq_one_le S μ ν x (h₀ i) i
      plaq_pair := fun i x _ μ ν _ _ ↦ plaq_one_le S μ ν x (h₀ i) i
      form_sup := fun i _ _ _ _ ↦ by simpa using h₁ i
      form_grad := fun i _ _ _ _ _ ↦ by simpa [Transports.gradU, Dfw, hA] using h₁ i
      K_mem := fun _ _ _ _ _ ↦ hz
      ψ_mem := fun _ _ ↦ hz
      p_mem := fun _ _ _ ↦ hz
      K_skew := fun _ _ _ _ _ ↦ neg_zero.symm
      second := fun _ _ _ ↦ by simp [Ds2, D0, Dfw, Dbw, hA]
      K_sup := fun i _ _ _ _ _ _ ↦ by simpa using hJ i
      K_holder := fun i _ _ _ _ _ _ _ _ _ _ _ ↦ by simpa [hA] using hJ i
      ψ_sup := fun i _ _ _ ↦ by simpa using hJ i
      ψ_holder := fun i _ _ _ _ _ _ _ _ ↦ by simpa [hA] using hJ i
      p_sup := fun i _ _ _ _ ↦ by simpa using hJ i }

end StepRadii.IsFreeFieldRadii

omit [NeZero N] in
/-- **The base of a pair passes to a pair with the same label, gauge field and base form**: the
bounds of `Root.HasBaseForm` read only these. -/
theorem Root.HasBaseForm.of_label {βd : ℝ} {ρ : StepRadii} {s : PairSize} {r : Root S N}
    {p p' : PairData S N × BaseForms N S} (h : r.HasBaseForm βd ρ s hG p) (hj : p'.1.j = p.1.j)
    (hΩ : p'.1.Ω = p.1.Ω) (hX : p'.1.X = p.1.X) (hU : p'.1.U = p.1.U)
    (hB : p'.2.base = p.2.base) : r.HasBaseForm βd ρ s hG p' :=
  ⟨by rw [hj, hΩ, hX, hU, hB]; exact h.form,
    h.regular.below hj.le (fun _ _ ↦ by rw [hΩ]) hX.subset hU fun _ _ ↦ by rw [hj]⟩

/-! ### The pair with a free field -/

section FreeField

variable {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)}
  {r : Root S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {Af J'' : Form1 N (SequenceAverages.N0 S)} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}

/-- **The field and the second entry of the pair are a free field** (Core
`def:evaluation-pairs`(iv))
at scale `j` on `X` over the gauge field `U₀`: the bounds `eq:free-field-pairs` are those of the
field, and by the condition (iii) of Core `def:pair-space` the second entry is of the size `α₀` at
scale `j` on `X` with respect to `U₀`, with `α₀ ≤ r̄₀/(2C_J) ≤ r̄₀/C_J`. -/
theorem freeField_isFreeField (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hk : j ≤ S.k) {U₀ Ub : Config N (SequenceAverages.N0 S)} (hAf : ∀ μ x, Af μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X U₀ Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X Ub J'')
      (restrictSupport S (fineSet S X) U₀) A') :
    IsFreeField Q (ρ.const r₀ r₁ c) j X U₀ Af J'' := by
  have hsj := Lattices.sp_pos (k := S.k) S.Lpos j
  have h := isOfSize_restrict S hG Q.βd_pos.le subset_rfl le_rfl hk
    (fun μ x hx ↦ (configValue_on S (restrictSupport S (fineSet S X) U₀) hx).symm) (J' := J'')
    (fun μ x hx ↦ by rw [formValue_on S _ hx]; rfl) hrep.second_size
  rw [div_self hsj.ne', one_pow, one_mul] at h
  refine ⟨hAf, hsup, hgrad, h.mono (hα₀.trans ?_)⟩
  have hCJ : 0 < ρ.CJ := zero_lt_one.trans_le hρ.one_le_CJ
  exact div_le_div_of_nonneg_left hρ.r₀_nonneg hCJ
    (show ρ.CJ ≤ 2 * ρ.CJ by linarith only [hCJ])

/-- **The pair is formed as a pair with a free field** (Supplement `lem:free-field-pairs`, the
second paragraph of the proof): over the restriction of a root `r ∈ 𝓡₀` to `X` at the scale `j`,
with the explicit conditions with the radii `θρ̄` on an interior domain, a pair `(e^{ia𝐀}𝐔₀, 𝐉'')`
whose field and second entry are a free field over `U₀` is of the kind (iv) (`DeepFormed.free`),
formed at the scale `j` on `X`, with the stored point `r.R` of the root restricted to `X`, with the
second entry zero. -/
theorem IsFreeField.deepFormed (hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X r.P.U Af J'')
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hr : r ∈ 𝓡₀) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) :
    DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false
      ⟨j, Ω, X, MovedPlaquette.move r.P.Ub Af (a0 S), J'', r.P.U⟩
      ((r.R.restrict j Ω X).withSecond 0) :=
  .free hr hb (hρ.isExplicit_large hb.zero hb.anti hE) hint
    ⟨le_rfl, hb.zero, hb.anti, fun _ _ ↦ subset_rfl, subset_rfl⟩ hfree

/-- **The pair is formed as a pair with a free field**, with the field and the second entry of
`freeField_isFreeField` (`IsFreeField.deepFormed`). -/
theorem freeField_deepFormed (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hk : j ≤ S.k) (hr : r ∈ 𝓡₀) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hAf : ∀ μ x, Af μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X r.P.U Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) r.P.U) A') :
    DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false
      ⟨j, Ω, X, MovedPlaquette.move r.P.Ub Af (a0 S), J'', r.P.U⟩
      ((r.R.restrict j Ω X).withSecond 0) :=
  (freeField_isFreeField hρ hα₀ hk hAf hsup hgrad hrep).deepFormed hρ hr hb hE hint

/-- **The explicit conditions of the pair with a free field** (Supplement `lem:free-field-pairs`,
the third paragraph of the proof), with the forms of its representative: on an interior domain the
conditions for the scale `j` with the radii `θρ̄` have the one factor `θ ≥ 1/2` and the unit `a_j`.
(E1) by the conditions (i) and (iii) of the representative, `α₀ ≤ r̄₀/(2C_J) ≤ θr̄₀`; (E3) by (ii),
`α₁ ≤ r̄₁/2 ≤ θr̄₁`; (E4) by (iii), `α₀ ≤ θr̄₀/C_J`. The gauge field `U₀` is that of the pair
of the kind (i); the complex configuration is moved, `e^{ia𝐀}𝐔₀`, and lies in `G^c` because the
field has values in `𝔤^c`. The
conclusion is stated with the factors of the radii `ρ̄⁺`, which are those of `𝔈°_j(X; ρ̄)`.

The verification is `PairData.exists_explicitConditions_of_rep` with the factor `θ ≥ 1/2`. -/
theorem freeField_explicitConditions (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2) (hk : j ≤ S.k) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hAf : ∀ μ x, Af μ x ∈ G.lieC)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) r.P.U) A') :
    ∃ K ψ p, ExplicitConditions S G Q.βd Ω j X ((ρ.const r₀ r₁ c).factor .large j)
      (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ
      (MovedPlaquette.move r.P.Ub Af (a0 S)) J'' r.P.U (formValue S X A') K ψ p := by
  obtain ⟨-, _, _, _, _, h⟩ := hE
  obtain ⟨h₀, h₁, h₂⟩ := hρ.le_factor_mul (c := c) hα₀ hα₁ .large j
  refine PairData.exists_explicitConditions_of_rep
    (P := ⟨j, Ω, X, MovedPlaquette.move r.P.Ub Af (a0 S), J'', r.P.U⟩) hk hb.anti hint
    h.real_mem ?_ rfl (fun _ _ ↦ rfl) hrep h₀ h₁ h₂
  rw [DirectAction.move_eq_expMul]
  exact expMul_mem_complexified hG h.pair_mem hAf

/-- **A pair with a free field and its explicit conditions belongs to `𝔈°_j(X; ρ̄)`**, with the
forms of the explicit conditions and the form of the base of the pair `r.P.restrict j Ω X` of the
kind (i) (the last step of the proof of Supplement `lem:free-field-pairs`). -/
theorem IsFreeField.isDeepPair (hfree : IsFreeField Q (ρ.const r₀ r₁ c) j X r.P.U Af J'')
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hr : r ∈ 𝓡₀) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hsep : (r.P.restrict j Ω X).IsSeparated)
    {F₀ : BaseForms N S}
    (hB : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG (r.P.restrict j Ω X, F₀))
    {A p : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)}
    (hq : ExplicitConditions S G Q.βd Ω j X ((ρ.const r₀ r₁ c).factor .large j)
      (ρ.const r₀ r₁ c).ρ₀ (ρ.const r₀ r₁ c).ρ₁ (ρ.const r₀ r₁ c).CJ
      (MovedPlaquette.move r.P.Ub Af (a0 S)) J'' r.P.U A K ψ p) :
    IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X
      (⟨j, Ω, X, MovedPlaquette.move r.P.Ub Af (a0 S), J'', r.P.U⟩,
        { A, K, ψ, p, base := F₀.base }) :=
  -- the form of the base is that of the pair of the kind (i): same root, label and gauge field
  ⟨⟨r, false, _, hfree.deepFormed hρ hr hb hE hint, hB.of_label rfl rfl rfl rfl rfl⟩,
    (hρ.isExplicit_large hb.zero hb.anti hE).1, hq, hint, ⟨hsep.zero, hsep.sep⟩, rfl, rfl⟩

/-- **The pair with a free field belongs to `𝔈°_j(X; ρ̄)`** (Supplement
`lem:free-field-pairs`): over
the pair `(𝐔₀, 𝐉₀) = r.P.restrict j Ω X` of the kind (i) of `𝔈°_j(X; θρ̄)`, a root `r ∈ 𝓡₀` with the
explicit conditions with the radii `θρ̄` on an interior separated domain and the form `F₀.base`
of its base, let `𝐀` be a `1`-form with values in `𝔤^c` with
`a_j‖𝐀‖_∞, a_j²‖∇_{U₀}𝐀‖_∞ ≤ ρ̄₂ = c r̄₀` on `X`
(`eq:free-field-pairs`), and let `(e^{ia𝐀}𝐔₀, 𝐉'')`, with the real part `U₀` and a form `A'`, be a
representative of `𝔘^c_j(X; α₀, α₁)`, `α₀ ≤ r̄₀/(2C_J)`, `α₁ ≤ r̄₁/2` (Core `eq:pairs-machinery`).
Then the pair, with the forms of its representative and the form of the base of `(𝐔₀, 𝐉₀)`, is a
pair with a free field of `𝔈°_j(X; ρ̄)`. -/
theorem freeField_isDeepPair (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2) (hk : j ≤ S.k) (hr : r ∈ 𝓡₀)
    (hb : IsBelow r.P j Ω X) (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hsep : (r.P.restrict j Ω X).IsSeparated)
    {F₀ : BaseForms N S}
    (hB : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG (r.P.restrict j Ω X, F₀))
    (hAf : ∀ μ x, Af μ x ∈ G.lieC) (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X r.P.U Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) r.P.U) A') :
    ∃ F : BaseForms N S, F.A = formValue S X A' ∧ F.base = F₀.base ∧
      IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ j X
        (⟨j, Ω, X, MovedPlaquette.move r.P.Ub Af (a0 S), J'', r.P.U⟩, F) := by
  obtain ⟨K, ψ, p, hq⟩ := freeField_explicitConditions hρ hα₀ hα₁ hk hb hE hint hAf hrep
  exact ⟨{ A := formValue S X A', K, ψ, p, base := F₀.base }, rfl, rfl,
    (freeField_isFreeField hρ hα₀ hk hAf hsup hgrad hrep).isDeepPair hρ hr hb hE hint hsep hB hq⟩

end FreeField

/-! ### A pointwise class containing the set `𝔓_m(X̂)` -/

variable {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)}

/-- **A pointwise class containing the set `𝔓_m(X̂)` of Core `def:derived-terms`**: the pairs on the
bonds of `X̂` which a pair of `𝔈°_m(X̂; ρ̄)` (`IsDeepPair`, with some forms) carries, with its
gauge field, and which with this gauge field as the real part are representatives of
`𝔘^c_m(X̂; α₀, α₁)`. As in `derivedOver`, the pairs are given with their gauge fields; the
configuration is that of the pair of `𝔈°` on the bonds of `X̂`, and the second entry is its
second entry at the interior bonds, at which the terms read it (Core `def:other-terms`), not on
every bond.

The membership in `𝔈°` is pointwise here: `IsDeepPair` and `DeepFormed` give the formation of the
one pair, not the holomorphic family of formations, with its limits at a closed radius, which the
Core's pairs carry ("Continuation along a formation"), and no join to real pairs. The set
`𝔓_m(X̂)` is `derivedOver`, whose pairs are joined to real pairs by analytic witnesses within
`𝔈°` (the join is part of the formation, MathePhysics/4D_Wilson_Loop_RG#114); it lies in this
larger class (`derivedOver_subset_deepRepOver`). -/
def deepRepOver (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ) (𝓡 𝓡₀ : Set (Root S N))
    (m : ℕ) (α₀ α₁ : ℝ) (X : Set (Tor (ellT S.L S.mT))) :
    Set (RetainedSmallField.PairOn (N := N) S X × SupportedConfig S (fineSet S X) N) :=
  {p | ∃ P F, IsDeepPair Q ρ r₀ r₁ c 𝓡 𝓡₀ m X (P, F) ∧
    p.1.1 = restrictSupport S (fineSet S X) P.Ub ∧
    (∀ b : XBonds S X, IsInteriorBond S (fineSet S X) b.val.1 b.val.2 →
      p.1.2 b = P.J b.val.1 b.val.2) ∧
    p.2 = restrictSupport S (fineSet S X) P.U ∧ ∃ A', PairSpaceRep Q m X α₀ α₁ α₀ p.1 p.2 A'}

/-- **The set `𝔓_m(X̂)` lies in the pointwise class**: `derivedOver` lies in `deepRepOver`, by
`JoinedToReal.mem`. So the terms on `deepRepOver` restrict to terms on `derivedOver`
(`TermsOn.mono`). -/
theorem derivedOver_subset_deepRepOver {m : ℕ} (X : Set (Tor (ellT S.L S.mT))) :
    derivedOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X ⊆ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ m α₀ α₁ X := by
  rintro p ⟨P, F, h, hrest⟩
  exact ⟨P, F, h.mem, hrest⟩

omit [NeZero N] in
/-- The configuration moved by a field, restricted to `X`, reads the field on the bonds of `X`
only: the field may be replaced by its extension by zero from `X`. -/
theorem restrictSupport_move_formValue_restrictForm (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (η : ℝ) :
    restrictSupport S (fineSet S X)
        (MovedPlaquette.move U (formValue S X (restrictForm S X A)) η) =
      restrictSupport S (fineSet S X) (MovedPlaquette.move U A η) := by
  funext b
  simp only [restrictSupport, MovedPlaquette.move, formValue_on S _ b.property, restrictForm]

omit [NeZero N] in
/-- The extension by zero from the bonds of `X` of a field with values in `𝔤^c` on the bonds of `X`
has values in `𝔤^c`. -/
theorem formValue_restrictForm_mem {X : Set (Tor (ellT S.L S.mT))}
    {Af : Form1 N (SequenceAverages.N0 S)}
    (hAf : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Af μ x ∈ G.lieC)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    formValue S X (restrictForm S X Af) μ x ∈ G.lieC := by
  by_cases hx : x ∈ bondsOf (fineSet S X) μ
  · rw [formValue_on S _ hx]; exact hAf μ x hx
  · have hx' : (μ, x) ∉ supportBondSet S (fineSet S X) := hx
    rw [formValue, dite_eq_right_of_eq_false (eq_false hx')]
    exact G.lie_subset_lieC G.zero_mem_lie

/-- **The field extended by zero from `X` is a free field** (`freeField_isFreeField`), for a field
given on the bonds of `X` only. -/
theorem freeField_isFreeField_extend {j : ℕ} {X : Set (Tor (ellT S.L S.mT))}
    {Af J'' : Form1 N (SequenceAverages.N0 S)} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hk : j ≤ S.k)
    {U₀ Ub : Config N (SequenceAverages.N0 S)}
    (hAf : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Af μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X U₀ Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀ (restrictPair S X (MovedPlaquette.move Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) U₀) A') :
    IsFreeField Q (ρ.const r₀ r₁ c) j X U₀ (formValue S X (restrictForm S X Af)) J'' := by
  have hon (μ x) (hx : x ∈ bondsOf (fineSet S X) μ) :
      formValue S X (restrictForm S X Af) μ x = Af μ x := formValue_on S _ hx
  refine freeField_isFreeField hρ hα₀ hk (α₁ := α₁) (A' := A')
    (Ub := MovedPlaquette.move Ub (formValue S X (restrictForm S X Af)) (a0 S))
    (formValue_restrictForm_mem hAf) (by rwa [sup1On_congr hon]) (by rwa [supGradOn_congr hon]) ?_
  rwa [restrictPair, restrictSupport_move_formValue_restrictForm]

/-- **Supplement `lem:free-field-pairs`, with the formation of the carrying pair**: in the setting
of `freeField_isDeepPair`, with a field `𝐀` given on the bonds of `X` (with values in `𝔤^c` there),
the pair `(e^{ia𝐀}𝐔₀, 𝐉'')` on the bonds of `X`, with the gauge field `U₀`, is a pair of the class
`deepRepOver` (which contains `𝔓_j(X)`), and the pair of `𝔈°_j(X; ρ̄)` which carries it, the pair
with the free field extended by zero from `X`, is formed as a pair with a free field over the root
`r`, with the stored point `r.R` of the root restricted to `X`, with the second entry zero
(`freeField_isDeepPair`, `freeField_deepFormed`); that point is real when the pool `𝓡₀` provides
it. -/
theorem freeField_mem_deepRepOver_deepFormed {r : Root S N} {j : ℕ}
    {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
    {Af J'' : Form1 N (SequenceAverages.N0 S)} {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) (hr : r ∈ 𝓡₀) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hsep : (r.P.restrict j Ω X).IsSeparated)
    {F₀ : BaseForms N S}
    (hB : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG (r.P.restrict j Ω X, F₀))
    (hAf : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Af μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X r.P.U Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) r.P.U) A') :
    (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'',
        restrictSupport S (fineSet S X) r.P.U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
      DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false
        ⟨j, Ω, X, MovedPlaquette.move r.P.Ub (formValue S X (restrictForm S X Af)) (a0 S), J'',
          r.P.U⟩
        ((r.R.restrict j Ω X).withSecond 0) := by
  -- the pair of `𝔈°_j(X; ρ̄)` with the field extended by zero from the bonds of `X`
  have hpair : restrictPair S X (MovedPlaquette.move r.P.Ub (formValue S X (restrictForm S X Af))
      (a0 S)) J'' = restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'' := by
    rw [restrictPair, restrictPair, restrictSupport_move_formValue_restrictForm]
  have h := freeField_isFreeField_extend hρ hα₀ hk hAf hsup hgrad hrep
  obtain ⟨F, -, -, hF⟩ := freeField_isDeepPair (𝓡 := 𝓡) hρ hα₀ hα₁ hk hr hb hE hint hsep hB
    h.form_mem h.form_sup h.form_grad (hpair ▸ hrep)
  exact ⟨⟨_, F, hF, (restrictSupport_move_formValue_restrictForm X _ _ _).symm, fun _ _ ↦ rfl, rfl,
    A', hrep⟩, freeField_deepFormed hρ hα₀ hk hr hb hE hint h.form_mem h.form_sup h.form_grad
    (hpair ▸ hrep)⟩

/-- **Supplement `lem:free-field-pairs`**: in the setting of `freeField_isDeepPair`, with a
field `𝐀` given on the bonds of `X` (with values in `𝔤^c` there), the pair `(e^{ia𝐀}𝐔₀, 𝐉'')` on
the bonds of `X`, with the gauge field `U₀`, is a pair of the class `deepRepOver`, which contains
`𝔓_j(X)` (`derivedOver_subset_deepRepOver`); this membership is weaker than the lemma, whose
conclusion is the membership in `𝔓_j(X)` (`derivedOver`), proved over the trivial pair by
`freeField_mem_derivedOver_trivialRoot`. The pair of `𝔈°_j(X; ρ̄)` which carries it is the pair
with the free field extended by zero from `X` (`freeField_mem_deepRepOver_deepFormed`). The family
clauses of the lemma are `freeField_family` (coordinates) and `IsKindOneFormation.freeField`
(along a formation). -/
theorem freeField_mem_deepRepOver {r : Root S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    {X : Set (Tor (ellT S.L S.mT))} {Af J'' : Form1 N (SequenceAverages.N0 S)}
    {A' : XBonds S X → Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsFreeFieldRadii r₀ r₁)
    (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2) (hk : j ≤ S.k) (hr : r ∈ 𝓡₀)
    (hb : IsBelow r.P j Ω X) (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hsep : (r.P.restrict j Ω X).IsSeparated)
    {F₀ : BaseForms N S}
    (hB : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG (r.P.restrict j Ω X, F₀))
    (hAf : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, Af μ x ∈ G.lieC)
    (hsup : sp S.L S.k j * sup1On S X Af ≤ c * r₀)
    (hgrad : sp S.L S.k j ^ 2 * supGradOn S X r.P.U Af ≤ c * r₀)
    (hrep : PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'')
      (restrictSupport S (fineSet S X) r.P.U) A') :
    (restrictPair S X (MovedPlaquette.move r.P.Ub Af (a0 S)) J'',
      restrictSupport S (fineSet S X) r.P.U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X :=
  (freeField_mem_deepRepOver_deepFormed hρ hα₀ hα₁ hk hr hb hE hint hsep hB hAf hsup hgrad
    hrep).1

end CoreLean.WilsonLoop
