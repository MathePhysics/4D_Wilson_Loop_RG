module

public import CoreLean.WilsonLoop.Core.PairFamilies
public import Mathlib.Analysis.Complex.Liouville

/-!
# Functions of pairs which read the second entry at the interior bonds only

A pair `(𝐔, 𝐉)` on the bonds of a set `X` of fine sites carries its second entry `𝐉` at every
bond of `X`, but the spaces of pairs of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:pair-space`, `def:local-divergence-form`) restrict it at the interior bonds of `X` only, and
the terms of an effective action do not read it elsewhere:

* for the regular terms this is a consequence of holomorphy and the bound (the remark after
  `def:regular-terms`: the pair stays in the space along every complex line which varies the
  second entry at the bonds which are not interior only, and by Liouville's theorem the term is
  constant on such a line);
* for the regular terms on the pairs of the constructions (`def:derived-terms`(i)), the terms of
  the operation and the boundary terms (`def:other-terms`, the clause after (iii)) it is required:
  "both membership in the domain and the value of the term depend on the second entry only at the
  interior bonds".

## Main definitions

* `CoreLean.WilsonLoop.PairOn.EqOnInterior q q'`: the pairs have the same configuration and the
  same second entry at the interior bonds of `X` (`innerBondsIn`, Core `def:support`(i)).
* `CoreLean.WilsonLoop.PairOn.InteriorSaturated G D`: membership in the set `D` of pairs depends
  on the second entry at the interior bonds only.
* `CoreLean.WilsonLoop.PairOn.InteriorLocalOn G D f`: at the pairs of `D` the function `f` depends
  on the second entry at the interior bonds only, and so it does on the saturation of `D`.
* `CoreLean.WilsonLoop.PairOn.secondLine q q' ζ`: the pair `(𝐔, 𝐉 + ζ(𝐉' - 𝐉))`.

## Main results

* `CoreLean.WilsonLoop.PairOn.interiorLocalOn_iff_exists_interiorSaturated`: a function is local
  at the pairs of `D` iff it is local on some saturated set which contains `D`.

* `CoreLean.WilsonLoop.HolomorphicOnSet.apply_eq_apply_of_bounded`: a function holomorphic and
  bounded on a set is constant along every entire line in the set (Liouville's theorem).
* `CoreLean.WilsonLoop.PairOn.HolomorphicOn.interiorLocalOn`: a function holomorphic and bounded
  on a saturated set of pairs reads the second entry at the interior bonds only (Core, the remark
  after `def:regular-terms`).

## Implementation notes

* The pairs of the Core are the pairs with values in `G^c` and `𝔤^c` (`PairOn.MemComplexified`).
  The saturation and the locality quantify over these pairs; the values of a total function
  `f : PairOn N X → F` at the other points of `PairOn N X` are not constrained.
* A term of the Core is defined on a domain which contains the set `D` at which its properties are
  required.  "Its domain and value depend on the second entry only at the interior bonds" holds
  for some such domain iff the value at every pair which agrees at the interior bonds with a pair
  of `D` is the value there (`PairOn.interiorLocalOn_iff_exists_interiorSaturated`, for a set `D`
  of pairs with values in `G^c` and `𝔤^c`); this is `InteriorLocalOn`, which therefore needs no
  domain.
-/

@[expose] public section

open Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Liouville's theorem along a line in a set -/

section General

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {e : P → E} {M D : Set P} {f : P → F}

/-- **A function which is holomorphic and bounded on `D` is constant along every entire line in
`D ∩ M`** (Liouville's theorem): for a map `ℓ : ℂ → P` whose composition with `e` is entire and
which takes its values in `D ∩ M`, `f (ℓ z) = f (ℓ w)`. -/
theorem HolomorphicOnSet.apply_eq_apply_of_bounded (hf : HolomorphicOnSet e M D f) {B : ℝ}
    (hB : ∀ q ∈ D, ‖f q‖ ≤ B) {ℓ : ℂ → P} (hℓ : Differentiable ℂ (e ∘ ℓ))
    (hℓD : ∀ ζ, ℓ ζ ∈ D ∩ M) (z w : ℂ) : f (ℓ z) = f (ℓ w) := by
  have hd : Differentiable ℂ (f ∘ ℓ) := differentiableOn_univ.1
    (hf.differentiableOn_comp hℓ.differentiableOn fun ζ _ ↦ hℓD ζ)
  exact hd.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.2 ⟨B, by rintro _ ⟨ζ, rfl⟩; exact hB _ (hℓD ζ).1⟩) z w

end General

namespace PairOn

variable {N n : ℕ} [NeZero n] {X Y : Finset (Site n)} {G : GaugeGroup N} {F : Type*}

/-! ### Agreement at the interior bonds -/

/-- **Two pairs agree at the interior bonds of `X`** (Core, `def:other-terms`, the clause after
(iii); `def:derived-terms`(i)): they have the same configuration, and the same second entry at the
interior bonds of `X` (`innerBondsIn`, Core `def:support`(i)). -/
def EqOnInterior (q q' : PairOn N X) : Prop :=
  q.U = q'.U ∧ ∀ b : bondsIn X, (b : Fin 4 × Site n) ∈ innerBondsIn X → q.J b = q'.J b

namespace EqOnInterior

@[refl]
theorem refl (q : PairOn N X) : q.EqOnInterior q := ⟨rfl, fun _ _ ↦ rfl⟩

@[symm]
theorem symm {q q' : PairOn N X} (h : q.EqOnInterior q') : q'.EqOnInterior q :=
  ⟨h.1.symm, fun b hb ↦ (h.2 b hb).symm⟩

theorem trans {q q' q'' : PairOn N X} (h : q.EqOnInterior q') (h' : q'.EqOnInterior q'') :
    q.EqOnInterior q'' :=
  ⟨h.1.trans h'.1, fun b hb ↦ (h.2 b hb).trans (h'.2 b hb)⟩

/-- Agreement at the interior bonds is an equivalence relation. -/
theorem equivalence : Equivalence (EqOnInterior (N := N) (X := X)) :=
  ⟨refl, symm, trans⟩

/-- **Agreement at the interior bonds is preserved by restriction** (Core, the clause after
`def:other-terms`(iii)): an interior bond of a subset is interior in the larger set. -/
theorem restrict {q q' : PairOn N X} (h : q.EqOnInterior q') (hY : Y ⊆ X) :
    (q.restrict hY).EqOnInterior (q'.restrict hY) :=
  ⟨funext fun _ ↦ congrFun h.1 _, fun _ hb ↦ h.2 _ (innerBondsIn_mono hY hb)⟩

/-- Agreement at the interior bonds is preserved by the gauge transformations. -/
theorem gauge {q q' : PairOn N X} (h : q.EqOnInterior q')
    (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) : (q.gauge u).EqOnInterior (q'.gauge u) :=
  ⟨funext fun _ ↦ by rw [gauge_U, gauge_U, h.1], fun b hb ↦ by rw [gauge_J, gauge_J, h.2 b hb]⟩

end EqOnInterior

/-! ### Saturated sets and local functions -/

variable (G) in
/-- **Membership in `D` depends on the second entry at the interior bonds of `X` only** (Core,
`def:other-terms`, the clause after (iii), for the domains of the terms; the spaces
`𝔘^c_j(X; α₀, α₁)` of `def:pair-space` have it, their conditions on the second entry being
`𝐉 ∈ 𝔤^c` and conditions at the interior bonds): every pair with values in `G^c` and `𝔤^c` which
agrees with a pair of `D` at the interior bonds lies in `D`. -/
def InteriorSaturated (D : Set (PairOn N X)) : Prop :=
  ∀ q ∈ D, ∀ q' : PairOn N X, q'.MemComplexified G → q.EqOnInterior q' → q' ∈ D

variable (G) in
/-- **At the pairs of `D` the function `f` reads the second entry at the interior bonds of `X`
only** (Core, `def:derived-terms`(i): "its domain and value depend on the second entry only at
interior bonds"; `def:other-terms`, the clause after (iii)): at every pair `q` of `D` with values in
`G^c` and `𝔤^c`, and every such pair `q'` which agrees with `q` at the interior bonds,
`f q' = f q`.  For a set `D` of pairs with values in `G^c` and `𝔤^c` this holds iff some set
which contains `D` is saturated (`InteriorSaturated`) and the function reads the second entry at
the interior bonds only on it (`interiorLocalOn_iff_exists_interiorSaturated`): the source's
condition on a domain of the term which contains `D`. -/
def InteriorLocalOn (D : Set (PairOn N X)) (f : PairOn N X → F) : Prop :=
  ∀ q ∈ D, q.MemComplexified G → ∀ q' : PairOn N X, q'.MemComplexified G → q.EqOnInterior q' →
    f q' = f q

theorem InteriorSaturated.mem_iff {D : Set (PairOn N X)} (hD : InteriorSaturated G D)
    {q q' : PairOn N X} (hq : q.MemComplexified G) (hq' : q'.MemComplexified G)
    (h : q.EqOnInterior q') : q ∈ D ↔ q' ∈ D :=
  ⟨fun hqD ↦ hD q hqD q' hq' h, fun hqD ↦ hD q' hqD q hq h.symm⟩

theorem InteriorLocalOn.mono {D D' : Set (PairOn N X)} {f : PairOn N X → F}
    (hf : InteriorLocalOn G D f) (h : D' ⊆ D) : InteriorLocalOn G D' f :=
  fun q hq ↦ hf q (h hq)

theorem interiorLocalOn_const (D : Set (PairOn N X)) (c : F) :
    InteriorLocalOn G D fun _ ↦ c :=
  fun _ _ _ _ _ _ ↦ rfl

/-- **Locality at the pairs of a set is locality on a saturated domain which contains it** (Core,
`def:derived-terms`(i), `def:other-terms`, the clause after (iii): "both membership in the domain
and the value of the term depend on the second entry only at the interior bonds"), for a set `D`
of pairs with values in `G^c` and `𝔤^c`.  The domain is the saturation of `D`. -/
theorem interiorLocalOn_iff_exists_interiorSaturated {D : Set (PairOn N X)} {f : PairOn N X → F}
    (hD : ∀ q ∈ D, q.MemComplexified G) :
    InteriorLocalOn G D f ↔
      ∃ D', D ⊆ D' ∧ InteriorSaturated G D' ∧ InteriorLocalOn G D' f := by
  refine ⟨fun hf ↦ ?_, fun ⟨D', hDD', _, hf⟩ ↦ hf.mono hDD'⟩
  refine ⟨{q' | q'.MemComplexified G ∧ ∃ q ∈ D, q.EqOnInterior q'},
    fun q hq ↦ ⟨hD q hq, q, hq, .refl q⟩, ?_, ?_⟩
  · rintro q₁ ⟨-, q, hq, h₁⟩ q₂ hq₂ h₂
    exact ⟨hq₂, q, hq, h₁.trans h₂⟩
  · rintro q₁ ⟨-, q, hq, h₁⟩ hq₁ q₂ hq₂ h₂
    rw [hf q hq (hD q hq) q₂ hq₂ (h₁.trans h₂), hf q hq (hD q hq) q₁ hq₁ h₁]

/-! ### The line through two pairs with the same configuration -/

/-- **The pair `(𝐔, 𝐉 + ζ(𝐉' - 𝐉))`** with the configuration of `q` and the second entry on the
complex line through those of `q` and `q'` (Core, the remark after `def:regular-terms`). -/
def secondLine (q q' : PairOn N X) (ζ : ℂ) : PairOn N X :=
  ⟨q.U, fun b ↦ q.J b + ζ • (q'.J b - q.J b)⟩

@[simp]
theorem secondLine_U (q q' : PairOn N X) (ζ : ℂ) : (secondLine q q' ζ).U = q.U := rfl

@[simp]
theorem secondLine_J (q q' : PairOn N X) (ζ : ℂ) (b : bondsIn X) :
    (secondLine q q' ζ).J b = q.J b + ζ • (q'.J b - q.J b) := rfl

@[simp]
theorem secondLine_zero (q q' : PairOn N X) : secondLine q q' 0 = q := by
  ext1
  · rfl
  · funext b; simp

theorem secondLine_one {q q' : PairOn N X} (h : q.U = q'.U) : secondLine q q' 1 = q' := by
  ext1
  · exact h
  · funext b; simp

/-- The line through two pairs which agree at the interior bonds agrees with them there. -/
theorem EqOnInterior.secondLine {q q' : PairOn N X} (h : q.EqOnInterior q') (ζ : ℂ) :
    q.EqOnInterior (secondLine q q' ζ) :=
  ⟨rfl, fun b hb ↦ by rw [secondLine_J, ← h.2 b hb, sub_self, smul_zero, add_zero]⟩

/-- The line through two pairs with values in `G^c` and `𝔤^c`, with the same configuration, has
its values there, `𝔤^c` being a complex subspace (`GaugeGroup.lieCSubmodule`). -/
theorem MemComplexified.secondLine (hG : G.LieInput) {q q' : PairOn N X}
    (hq : q.MemComplexified G) (hq' : q'.MemComplexified G) (ζ : ℂ) :
    (secondLine q q' ζ).MemComplexified G := fun b ↦
  ⟨(hq b).1, (G.lieCSubmodule hG).add_mem (hq b).2
    ((G.lieCSubmodule hG).smul_mem ζ ((G.lieCSubmodule hG).sub_mem (hq' b).2 (hq b).2))⟩

/-- The line is holomorphic in `ζ` in the ambient space. -/
theorem differentiable_toAmbient_secondLine (q q' : PairOn N X) :
    Differentiable ℂ fun ζ ↦ (secondLine q q' ζ).toAmbient := by
  have h : Differentiable ℂ fun ζ : ℂ ↦ fun b : bondsIn X ↦ q.J b + ζ • (q'.J b - q.J b) :=
    differentiable_pi.2 fun _ ↦ (differentiable_const _).add (differentiable_id.smul_const _)
  exact (differentiable_const q.toAmbient.1).prodMk h

/-! ### Holomorphic bounded functions on saturated sets -/

/-- **A function holomorphic and bounded on a saturated set of pairs reads the second entry at
the interior bonds only** (Core, the remark after `def:regular-terms`): with two pairs which agree
at the interior bonds the set contains the complex line through them (`secondLine`), and by
Liouville's theorem the function is constant on it. -/
theorem HolomorphicOn.interiorLocalOn [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hG : G.LieInput) {D : Set (PairOn N X)} {f : PairOn N X → F} (hf : HolomorphicOn G D f)
    (hD : InteriorSaturated G D) {B : ℝ}
    (hB : ∀ q ∈ D, ‖f q‖ ≤ B) : InteriorLocalOn G D f := by
  intro q hq hqc q' hq'c h
  have hℓ : ∀ ζ, secondLine q q' ζ ∈ D ∩ {p | p.MemComplexified G} := fun ζ ↦
    have hc := hqc.secondLine hG hq'c ζ
    ⟨hD q hq _ hc (h.secondLine ζ), hc⟩
  have := HolomorphicOnSet.apply_eq_apply_of_bounded hf hB
    (differentiable_toAmbient_secondLine q q') hℓ 1 0
  rwa [secondLine_one h.1, secondLine_zero] at this

end PairOn

end WilsonLoop

end CoreLean
