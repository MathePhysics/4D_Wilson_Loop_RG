module

public import CoreLean.WilsonLoop.Core.ComponentFactor
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.SiteNeighbourhood
public import CoreLean.WilsonLoop.Core.TermFibre
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Function.EssSup

/-!
# The factor of a component

The numbers `Ĉ` and `𝔗_n(Z)` of `def:component-factor` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  For a term of the order `n` and a component `Z` of its
region `Z_n` of large fields,

`𝔗_n(Z) = ∫ e^{-a_Z} dτ_Z`,

where `τ_Z` is the measure of the component, in which the exponential `e^𝖢` of the relic term `𝖢` of
every relic region in `Z` is replaced by `e^Ĉ`, and `Ĉ` is the supremum of `Re 𝖢` at the arguments
at which the constructions read it.  The number `a_Z` is in `Core/ComponentFactor.lean`.

## Main definitions

* `relicReadArgs`, `relicReadSup`: the arguments at which the constructions read a relic term, and
  the supremum of its real part there.
* `DensityTerm.ComponentForm.relicSup`: **the number `Ĉ`** at given fields of `Z`;
  `DensityTerm.ComponentForm.relicFactor`: the product of the `e^Ĉ` of the relic regions in `Z`.
* `DensityTerm.ComponentForm.componentExponent`: the infimum of `a_Z` over the fields with given
  fields of `Z`.
* `DensityTerm.ComponentForm.IsComponentWeight`: the weight of a term is a product over the
  components, the factor of `Z` reading the fields of `Z` and `V_n` near `Z`.
* `Label.Formation.relicBox`, `CoreTerm.relicOuterBonds`: the box of a relic region of the order
  `n`, and the bonds with an end in the region and no end in its box.
* `DensityTerm.ComponentForm.OuterSplitting`: the Haar measure of `V_n` on these bonds is a factor
  of the measure of the component.
* `DensityTerm.ComponentForm.OuterSplitting.componentFactor`: **the factor `𝔗_n(Z)`**.
* `DensityTerm.ComponentForm.KeepsRelicTerms`: the relic terms of a term in `Z₀` are relic terms of
  another one, with the same functions.

## Main statements

* `BoundaryFamily.IsRelicTerm.relicReadSup_le`: at fixed fluctuation fields and pending variables,
  the read supremum is at most the supremum at real arguments plus `B₀𝒩_X`.
* `DensityTerm.ComponentForm.le_relicSup`: `Re 𝖢 ≤ Ĉ` at the fields of the term.
* `CoreTerm.IsDensityTerm.exists_relicFactor_le`: the product of the `e^Ĉ` is bounded.
* `DensityTerm.ComponentForm.componentFactorExponent_eq_of_eq`: `a_Z` is a function of the fields
  of `Z` and of `V_n` near `Z`.
* `DensityTerm.ComponentForm.componentFactor_ofNotRelic`: without the exceptional case `𝔗_n(Z)` is
  the supremum over `V_n` of the integral over the fields of `Z`.
* `DensityTerm.ComponentForm.OuterSplitting.componentFactor_eq`: for an a.e. measurable integrand
  the factor is independent of the splitting.
* `DensityTerm.ComponentForm.OuterSplitting.componentFactor_le`, `componentFactor_pos`: `𝔗_n(Z)` is
  finite and positive under explicit conditions.
* `DensityTerm.ComponentForm.KeepsRelicTerms.relicSup_le`: `Ĉ` does not increase if the relic terms
  are kept.

## Implementation notes

* **The supremum `Ĉ` is in `EReal`**: it is `⊤` where `Re 𝖢` is not bounded, not a default value,
  and `⊥` if there is no argument, with `e^⊥ = 0`.  Under `def:other-terms`(iii) it is less than `⊤`
  (`exists_relicReadSup_le`).
* **The families of the constructions** are those of the class of `def:other-terms`(iii) in the
  library (`DensitySpaces.relicFamiliesIn`), along which a relic term changes by at most `B₀𝒩_X`
  (`BoundaryFamily.IsRelicTerm`).  This class is a parameter; the Core means the families of the
  pairs of `def:evaluation-pairs` in the domain of the term, together with holomorphic families of
  boundary fields.  The value of the parameter has to be checked against this.  The real point of a
  pair (`lem:real-point`) is the value of the family at the centre of its polydisc, which is real;
  the polydisc is convex, so that the two segments of the Core, from the centre to the real part of
  a parameter and from there to the parameter, lie in it.
* **The value of `V_n` in the ordinary case.**  The Core's `τ_Z` may depend on `V_n` within half a
  cube of `𝗋_n` of `Z` (the remark after `def:density`), and `def:component-factor` does not say at
  which value `𝔗_n(Z)` is formed.  Here it is the supremum over the values.  So a bound of `𝔗_n(Z)`
  (`prop:large-field-factors`) has to hold uniformly in `V_n` near `Z`.
* **The exceptional case.**  `(Z, n)` is a relic region of the label.  For each value on the Haar
  bonds we take the **essential supremum** for Haar measure over the outer field on the bonds
  with an end in `Z` and no end in its box.  The Core says "supremum".  The splitting gives a
  disintegration whose fibre integrals are determined only up to Haar-null sets.  Changing the
  coordinates of the other fields on a single null fibre can change a pointwise supremum.
  The a.e. bound suffices when integrating over the outer field.  The Core takes the supremum
  over the values at which the factors of the integrand which read this field do not vanish.  These
  factors are the factor of `Z` in the weight, where nothing has to be excluded, as the integral
  vanishes with it, and the tests of `χ_n` whose cubes read the bonds; only the latter are asked not
  to vanish (`OuterSplitting.IsOuterValue`).  The other tests of `χ_n` and the factors of the other
  components exclude nothing.
* The two cases are one definition: outside the exceptional case the set of these bonds is empty.
* **Measurability.**  That `a_Z` and `Ĉ` are measurable functions of the fields of `Z` is not shown,
  in the Core or here.  For a function which is not measurable the integral is the lower one, the
  supremum of the integrals of the measurable functions below it.

## References

* Core, `def:component-factor`, `def:density`(iv) and the remark after it, `def:other-terms`(iii),
  `def:evaluation-pairs`, `lem:real-point`, `thm:r-operation`(v), `def:history`,
  `prop:large-field-factors`, `prop:boundary-potentials`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The arguments at which a relic term is read -/

section ReadArgs

open BoundaryFamily (IsRealArg)

variable {n m : ℕ} [NeZero n] (G : GaugeGroup N) {S : Finset (Site n)}

/-- **A family of the constructions with its real point** (Core, `def:component-factor`): a
holomorphic family of triples `(q, 1, h)`, of a pair, the rotation `1` and a boundary field, in the
domain `D` of a relic term, on a polydisc with a real centre, whose value at the centre is a real
argument.  This value is the real point of the family, to which every value is joined within `D`. -/
structure IsReadFamily (D : Set (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n)))
    (F : ScaleForms N n) (φ : PolydiscFamily (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n))) :
    Prop where
  isHolomorphic : φ.IsHolomorphic fun t ↦ (t.1.toAmbient, fun x ↦ (t.2.1 x : Mat), t.2.2)
  mapsTo : Set.MapsTo φ.toFun φ.domain D
  rotation_eq : ∀ s ∈ φ.domain, (φ.toFun s).2.1 = 1
  centre_mem : φ.centre ∈ φ.domain
  centre_im : ∀ i, (φ.centre i).im = 0
  isRealArg : IsRealArg G (φ.toFun φ.centre).1 F 1 (φ.toFun φ.centre).2.2

/-- **The arguments at which the constructions read a relic term** with the domain `D` (Core,
`def:component-factor`), at the rotation `1` and the fluctuation fields `F`: the real arguments, and
the values of the families of the class `𝒜` with a real point in `D` (`IsReadFamily`). -/
def relicReadArgs (D : Set (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n)))
    (𝒜 : Set (PolydiscFamily (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n))))
    (F : ScaleForms N n) : Set (PairOn N S × (Fin m → Form1 N n)) :=
  {t | (t.1, 1, t.2) ∈ D ∧ IsRealArg G t.1 F 1 t.2} ∪
    {t | ∃ φ ∈ 𝒜, IsReadFamily G D F φ ∧ ∃ s ∈ φ.domain, φ.toFun s = (t.1, 1, t.2)}

/-- **The supremum of `Re v` over the arguments at which the constructions read a relic term** `v`
(Core, `def:component-factor`), in `[-∞, ∞]`. -/
def relicReadSup (D : Set (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n)))
    (𝒜 : Set (PolydiscFamily (PairOn N S × (Site n → GLN) × (Fin m → Form1 N n))))
    (F : ScaleForms N n) (v : PairOn N S → (Fin m → Form1 N n) → ℂ) : EReal :=
  ⨆ t ∈ relicReadArgs G D 𝒜 F, ((v t.1 t.2).re : EReal)

variable {G} {D : Set (PairOn N S × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin m → Form1 N n))}
  {𝒜 : Set (PolydiscFamily
    (PairOn N S × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin m → Form1 N n)))}
  {F : ScaleForms N n} {v : PairOn N S → (Fin m → Form1 N n) → ℂ}

theorem re_le_relicReadSup {q : PairOn N S} {h : Fin m → Form1 N n}
    (hq : (q, h) ∈ relicReadArgs G D 𝒜 F) : ((v q h).re : EReal) ≤ relicReadSup G D 𝒜 F v :=
  le_iSup₂_of_le (q, h) hq le_rfl

theorem mem_relicReadArgs_of_isRealArg {q : PairOn N S} {h : Fin m → Form1 N n}
    (hD : (q, 1, h) ∈ D) (hr : IsRealArg G q F 1 h) : (q, h) ∈ relicReadArgs G D 𝒜 F :=
  Or.inl ⟨hD, hr⟩

/-- **The supremum of a relic term which is kept does not increase**: if the domain, the real
arguments and the values of `v` on `S` are those of `v₀` on the same set `S₀`, and the class of
families on `S` is contained in that on `S₀`. -/
theorem relicReadSup_le_of_same {S₀ : Finset (Site n)} (hS : S₀ = S)
    {D₀ : Set (PairOn N S₀ × (Site n → GLN) × (Fin m → Form1 N n))}
    {𝒜₀ : Set (PolydiscFamily (PairOn N S₀ × (Site n → GLN) × (Fin m → Form1 N n)))}
    {F₀ : ScaleForms N n} {v₀ : PairOn N S₀ → (Fin m → Form1 N n) → ℂ}
    (hD : ∀ q r h, (q, r, h) ∈ D ↔ (q.restrict hS.subset, r, h) ∈ D₀)
    (hF : ∀ q (h : Fin m → Form1 N n), IsRealArg G q F 1 h →
      IsRealArg G (q.restrict hS.subset) F₀ 1 h)
    (h𝒜 : ∀ φ ∈ 𝒜, φ.map (Prod.map (PairOn.restrict hS.subset) id) ∈ 𝒜₀)
    (hv : ∀ q h, v q h = v₀ (q.restrict hS.subset) h) :
    relicReadSup G D 𝒜 F v ≤ relicReadSup G D₀ 𝒜₀ F₀ v₀ := by
  subst hS
  obtain rfl : D = D₀ := Set.ext fun t ↦ hD t.1 t.2.1 t.2.2
  refine iSup₂_le fun t ht ↦ ?_
  rw [hv]
  refine re_le_relicReadSup (v := v₀) (q := t.1) (h := t.2) ?_
  rcases ht with ⟨h₁, h₂⟩ | ⟨φ, hφ, h, s, hs, hst⟩
  · exact .inl ⟨h₁, hF _ _ h₂⟩
  · exact .inr ⟨φ, h𝒜 φ hφ, { h with isRealArg := hF _ _ h.isRealArg }, s, hs, hst⟩

end ReadArgs

namespace BoundaryFamily.IsRelicTerm

variable {n j : ℕ} [NeZero n] {G : GaugeGroup N}
    {π : CubeGrid n} {P : Type*} {B : BoundaryFamily N π j P} {cube : π.Idx}
    {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))} {Ω : ℕ → Finset (Site n)}
    {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {S : ℕ → Set (Fin 4 × Site n)}
    {𝒜 : Set (PolydiscFamily
      (PairOn N (B.support {cube}) × (Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N n)))}
    {B₀ 𝒩 : ℝ} {anchors : Finset (Site n)} {θa : ℝ}

/-- **The sharp bound on the read supremum** (Core, `def:component-factor`). At fixed `F` and `p`,
each read argument is real or belongs to a family centred at a real argument of the domain.
If there is no such real argument, both suprema are `⊥`. -/
theorem relicReadSup_le
    (h : B.IsRelicTerm G cube 𝔘 Ω ρ geo S 𝒜 B₀ 𝒩 anchors θa) (h𝒩 : 0 ≤ B₀ * 𝒩)
    (F : ScaleForms N n) (p : P) :
    relicReadSup G (B.domain {cube} F p) 𝒜 F (fun q b ↦ B {cube} q F p 1 b) ≤
      (⨆ t ∈ {t : PairOn N (B.support {cube}) × (Fin j → Form1 N n) |
          (t.1, 1, t.2) ∈ B.domain {cube} F p ∧ IsRealArg G t.1 F 1 t.2},
        ((B {cube} t.1 F p 1 t.2).re : EReal)) + (B₀ * 𝒩 : ℝ) := by
  refine iSup₂_le fun t ht ↦ ?_
  suffices ∃ u : PairOn N (B.support {cube}) × (Fin j → Form1 N n),
      ((u.1, 1, u.2) ∈ B.domain {cube} F p ∧ IsRealArg G u.1 F 1 u.2) ∧
      (B {cube} t.1 F p 1 t.2).re ≤ (B {cube} u.1 F p 1 u.2).re + B₀ * 𝒩 by
    obtain ⟨u, hu, hle⟩ := this
    refine (EReal.coe_le_coe_iff.2 hle).trans ?_
    rw [EReal.coe_add]
    exact add_le_add (le_iSup₂_of_le u hu le_rfl) le_rfl
  rcases ht with hr | ⟨φ, hφ, hr, s, hs, hst⟩
  · exact ⟨t, hr, le_add_of_nonneg_right h𝒩⟩
  · have hc := hr.rotation_eq _ hr.centre_mem
    have hD := hr.mapsTo hr.centre_mem
    rw [← Prod.eta (φ.toFun φ.centre), ← Prod.eta (φ.toFun φ.centre).2, hc] at hD
    refine ⟨(_, _), ⟨hD, hr.isRealArg⟩, ?_⟩
    have hd := (Complex.re_le_norm _).trans
      (h.dist_le F p φ hφ hr.isHolomorphic hr.mapsTo s hs _ hr.centre_mem)
    rw [hst, hc, Complex.sub_re] at hd
    exact sub_le_iff_le_add'.mp hd

/-- **`Ĉ` is at most the bound at the real arguments plus `B₀𝒩_X`** (Core, `def:component-factor`):
for a relic term (`def:other-terms`(iii)) there is one bound of the suprema at all fluctuation
fields and pending variables. -/
theorem exists_relicReadSup_le
    (h : B.IsRelicTerm G cube 𝔘 Ω ρ geo S 𝒜 B₀ 𝒩 anchors θa) (h𝒩 : 0 ≤ B₀ * 𝒩) :
    ∃ M : ℝ, ∀ F p, relicReadSup G (B.domain {cube} F p) 𝒜 F
      (fun q h ↦ B {cube} q F p 1 h) ≤ (M + B₀ * 𝒩 : ℝ) := by
  obtain ⟨M, hM⟩ := h.bddAbove
  refine ⟨M, fun F p ↦ (h.relicReadSup_le h𝒩 F p).trans ?_⟩
  rw [EReal.coe_add]
  exact add_le_add (iSup₂_le fun t ht ↦
    EReal.coe_le_coe_iff.2 (hM F p (t.1, 1, t.2) ht.1 ht.2)) le_rfl

end BoundaryFamily.IsRelicTerm

namespace DensitySpaces

/-- The families of a relic term read on the part of `Y` in the support `W` of a label depend on
`W` through `Y ∩ W` only. -/
theorem map_mem_relicFamiliesIn {C : CubeSystem} (S : DensitySpaces N C) {m : ℕ}
    {W W₀ Y Y₀ : Finset (Site C.size)} (hY : Y₀ = Y) (hW : Y ∩ W = Y ∩ W₀)
    {φ : PolydiscFamily (PairOn N Y × (Site C.size → GLN) × (Fin m → Form1 N C.size))}
    (hφ : φ ∈ S.relicFamiliesIn m W Y) :
    φ.map (Prod.map (PairOn.restrict hY.subset) id) ∈ S.relicFamiliesIn m W₀ Y₀ := by
  subst hY
  have key (A B : Finset (Site C.size)) (hA : A ⊆ Y₀) (hB : B ⊆ Y₀) (hAB : A = B)
      (h : φ.map (Prod.map (PairOn.restrict hA) id) ∈ S.relicFamilies m A) :
      φ.map (Prod.map (PairOn.restrict hB) id) ∈ S.relicFamilies m B := by
    subst hAB
    exact h
  exact key _ _ inter_subset_left inter_subset_left hW hφ

end DensitySpaces

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

/-! ### The number `Ĉ` at given fields of a component -/

namespace DensityTerm.ComponentForm

section RelicSup

variable {t : CoreTerm C G n} (f : t.ComponentForm) (S : DensitySpaces N C)
  (Z : t.label.largeComponents)

/-- **The number `Ĉ` of a relic region `r`** (Core, `def:component-factor`), as a function of the
fields `φ` of the component `Z`: the supremum of `Re 𝖢`, `𝖢` the relic term of `r`, over the fields
of the label which are `φ` in `Z` and over the arguments at which the constructions read `𝖢`
(`relicReadSup`), in `[-∞, ∞]`.

The Core also fixes the pending variables of the region. Here `CoreTerm.pending` takes values
in one type for the whole label. `ComponentForm` does not make the pending variables of `r`
functions of `φ`, and even `StateLocal` fixes them only when all component fields are fixed.
Taking all label fields with the given `φ` can thus give a larger supremum. -/
def relicSup (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics) (φ : f.Φ Z) : EReal :=
  ⨆ (x : t.Field) (_ : (f.split x).2 Z = φ),
    relicReadSup G ((t.relicTerm r hr).term.domain {(t.relicTerm r hr).cube} (t.fluct x)
        (t.pending x))
      (S.relicFamiliesIn r.1 t.label.support
        ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube})) (t.fluct x)
      fun q h ↦ (t.relicTerm r hr).term {(t.relicTerm r hr).cube} q (t.fluct x) (t.pending x) 1 h

/-- The relic regions of the label in the component `Z`. -/
def relicsIn : Finset (ℕ × Finset (Site C.size)) :=
  t.label.relics.filter fun r ↦ r.2 ⊆ (C.pi n t.label.ord_le).unionSites Z.1

/-- **The product of the factors `e^Ĉ` of the relic regions in `Z`** (Core, `def:component-factor`),
which replace the exponentials `e^𝖢` of the relic terms in the measure `τ_Z`. -/
def relicFactor (φ : f.Φ Z) : ℝ≥0∞ :=
  ∏ r ∈ (relicsIn Z).attach, (f.relicSup S Z r.1 (mem_filter.1 r.2).1 φ).exp

variable {f S Z}

/-- **`Re 𝖢 ≤ Ĉ` at the fields of a term**: at an argument at which the constructions read the relic
term of `r`, in particular at the real pair of the background, for every field `x` of the label. -/
theorem le_relicSup {r : ℕ × Finset (Site C.size)} (hr : r ∈ t.label.relics) (x : t.Field)
    {q : PairOn N ((t.relicTerm r hr).term.support {(t.relicTerm r hr).cube})}
    {h : Fin r.1 → Form1 N C.size}
    (hq : (q, 1, h) ∈ (t.relicTerm r hr).term.domain {(t.relicTerm r hr).cube} (t.fluct x)
      (t.pending x)) (hreal : BoundaryFamily.IsRealArg G q (t.fluct x) 1 h) :
    (((t.relicTerm r hr).term {(t.relicTerm r hr).cube} q (t.fluct x) (t.pending x) 1 h).re :
      EReal) ≤ f.relicSup S Z r hr ((f.split x).2 Z) :=
  le_iSup₂_of_le x rfl (re_le_relicReadSup (v := fun q h ↦
    (t.relicTerm r hr).term {(t.relicTerm r hr).cube} q (t.fluct x) (t.pending x) 1 h)
    (mem_relicReadArgs_of_isRealArg hq hreal))

/-- Without a relic region in `Z` there is no factor. -/
theorem relicFactor_eq_one (h : relicsIn Z = ∅) (φ : f.Φ Z) : f.relicFactor S Z φ = 1 := by
  rw [relicFactor]
  exact prod_eq_one fun r _ ↦ (notMem_empty r.1 (h.subset r.2)).elim

/-- **The product of the factors `e^Ĉ` is bounded** (Core, `def:component-factor`): for the terms of
a density, by one number for all the fields of `Z`. -/
theorem _root_.CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.exists_relicFactor_le [NeZero N]
    {c : DensityConstants C G} {D : DensityCouplings N C} (ht : t.IsDensityTerm c D S)
    (hB : ∀ r ∈ t.label.relics, 0 ≤ c.B₀ * S.relicNumber r) :
    ∃ K : ℝ≥0, ∀ φ : f.Φ Z, f.relicFactor S Z φ ≤ K := by
  have key (r : ℕ × Finset (Site C.size)) (hr : r ∈ t.label.relics) :
      ∃ M : ℝ, ∀ φ : f.Φ Z, f.relicSup S Z r hr φ ≤ M := by
    obtain ⟨_, hρ, -⟩ := ht.relic r hr
    obtain ⟨M, hM⟩ := hρ.exists_relicReadSup_le (hB r hr)
    exact ⟨_, fun φ ↦ iSup₂_le fun x _ ↦ hM _ _⟩
  choose! M hM using key
  refine ⟨∏ r ∈ (relicsIn Z).attach, (Real.exp (M r.1)).toNNReal, fun φ ↦ ?_⟩
  rw [relicFactor, ENNReal.ofNNReal_finsetProd]
  refine prod_le_prod fun r _ ↦ ?_
  exact (EReal.exp_monotone (hM r.1 (mem_filter.1 r.2).1 φ)).trans_eq (EReal.exp_coe _)

end RelicSup

/-! ### The number `a_Z` as a function of the fields of a component -/

section Exponent

variable [NeZero N] {t : CoreTerm C G n} (f : t.ComponentForm) (Z : t.label.largeComponents)
  (c : DensityConstants C G) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ)

/-- **The number `a_Z` at the fields `φ` of the component** (Core, `def:component-factor`), with
the coupling function of the term, for the couplings `g`: the infimum of
`Label.componentFactorExponent` over the fields of the label which are `φ` in `Z`.  It is at most the
value at each of them (`componentExponent_le`).  The value reads also the block field `V_n` near `Z`
(`componentFactorExponent_eq_of_eq`), so the infimum is over these values. -/
def componentExponent (φ : f.Φ Z) : ℝ≥0∞ :=
  ⨅ (x : t.Field) (_ : (f.split x).2 Z = φ),
    t.label.componentFactorExponent Z.1 c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data x)

variable {f Z c heM₁ a g}

theorem componentExponent_le (x : t.Field) :
    f.componentExponent Z c heM₁ a g ((f.split x).2 Z) ≤
      t.label.componentFactorExponent Z.1 c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data x) :=
  iInf₂_le_of_le x rfl le_rfl

omit [NeZero N] in
/-- The data of the fields of `Z` are functions of the fields of `Z` and of the block field near
`Z`: at two fields of the term with the same fields of `Z` and the same block field `V_n` on the
bonds of the layer `Γ_n` with an end in `Z`, the data agree on the bonds of
`Label.IsComponentData`. -/
theorem isComponentData_iff_of_eq (hf : f.ComponentLocal) (hs : f.StateLocal) {x y : t.Field}
    (hxy : (f.split x).2 Z = (f.split y).2 Z)
    (hV : ∀ b ∈ t.label.toDomainSeq.layerBonds n t.label.ord_le ∩
      C.bondsMeeting n t.label.ord_le ((C.pi n t.label.ord_le).unionSites Z.1),
      t.toBlock x b.1 b.2 = t.toBlock y b.1 b.2) (V' : Data G C.toScales) :
    t.label.IsComponentData Z.1 (t.data x) V' ↔ t.label.IsComponentData Z.1 (t.data y) V' := by
  have h₁ (k : ℕ) (hk : k < n) (b : Fin 4 × Site (C.cellNum k))
      (hb : b ∈ t.label.toDomainSeq.layerBonds k (hk.le.trans t.label.ord_le) ∩
        C.bondsMeeting k (hk.le.trans t.label.ord_le) ((C.pi n t.label.ord_le).unionSites Z.1)) :
      t.data x k b.1 b.2 = t.data y k b.1 b.2 := by
    obtain ⟨hbk, hbZ⟩ := mem_inter.1 hb
    refine hf.data_eq x y k hk b (Label.mk_mem_termDataBonds_of_mem_layerBonds hbk) fun X hX ↦ ?_
    rwa [Subtype.ext (Label.eq_of_mem_bondsMeeting_largeComponents hk.le X.2 Z.2 hX hbZ)]
  unfold Label.IsComponentData
  refine forall₄_congr fun k hk b hb ↦ ?_
  rcases hk.lt_or_eq with hk | rfl
  · rw [h₁ k hk b hb]
  · rw [hs.data_self, hs.data_self, hV b hb]

/-- **`a_Z` is a function of the fields of `Z` and of `V_n` near `Z`** (Core, `def:component-factor`,
with the data of `Label.IsComponentData`, which read the block field `V_n` on the bonds of `Γ_n`
with an end in `Z`), for a term whose state is local component by component.  So
`componentExponent`, the infimum over the fibre of the fields of `Z`, is at most the value at each
field (`componentExponent_le`), and equal to it when the block field near `Z` is the same on the
fibre. -/
theorem componentFactorExponent_eq_of_eq (hf : f.ComponentLocal) (hs : f.StateLocal)
    {x y : t.Field} (hxy : (f.split x).2 Z = (f.split y).2 Z)
    (hV : ∀ b ∈ t.label.toDomainSeq.layerBonds n t.label.ord_le ∩
      C.bondsMeeting n t.label.ord_le ((C.pi n t.label.ord_le).unionSites Z.1),
      t.toBlock x b.1 b.2 = t.toBlock y b.1 b.2) :
    t.label.componentFactorExponent Z.1 c heM₁ a (invCouplingSq g t.action.cutoff n) (t.data x) =
      t.label.componentFactorExponent Z.1 c heM₁ a (invCouplingSq g t.action.cutoff n)
        (t.data y) := by
  unfold Label.componentFactorExponent
  congr 1
  unfold Label.componentConfigs
  simp only [isComponentData_iff_of_eq hf hs hxy hV]

end Exponent

end DensityTerm.ComponentForm

/-! ### The weight of a component -/

/-- **The bonds of `T^{(n)}` near a component `Z`** (Core, the remark after `def:density`): those
with an end within half a cube of `𝗋_n` of `Z`. -/
def Label.nearComponentBonds (ℓ : Label C n) (Z : Finset (C.pi n ℓ.ord_le).Idx) :
    Finset (Fin 4 × Site (C.cellNum n)) :=
  C.bondsMeeting n ℓ.ord_le
    (siteNbhd ((C.pi n ℓ.ord_le).unionSites Z) ((C.r n ℓ.ord_le).side / 2))

/-- **The weight of a term is a product over its components** (Core, `def:density`(iv) and the
remark after it): `weight x = ∏_Z w_Z(φ_Z, V_n)`, where `w_Z` reads the fields `φ_Z` of the
component `Z` and the Haar distributed field `V_n` on the bonds near `Z`, those within half a cube
of `𝗋_n` of `Z`.  The measure `w_Z τ_Z`, with the reference measure `τ_Z` of the component form, is
the Core's measure of the component without the exponentials of the relic terms.  On the bonds near
`Z` which are not Haar distributed `V_n` is a function of `φ_Z` (`DensityTerm.ComponentForm.rest`).

In the library the weight of a term is one function of all its fields (`CoreTerm.weight`), and this
is a condition on the term. -/
structure DensityTerm.ComponentForm.IsComponentWeight {t : CoreTerm C G n} (f : t.ComponentForm)
    (w : (Z : t.label.largeComponents) → f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0) : Prop where
  weight_eq : ∀ x, t.weight x = ∏ Z : t.label.largeComponents, w Z ((f.split x).2 Z) (f.split x).1
  /-- The factor of `Z` reads `V_n` near `Z` only. -/
  congr : ∀ Z φ V V', (∀ b : t.haarBonds, b.1 ∈ t.label.nearComponentBonds Z.1 → V b = V' b) →
    w Z φ V = w Z φ V'
  measurable : ∀ Z : t.label.largeComponents,
    Measurable fun p : f.Φ Z × (t.haarBonds → G.carrier) ↦ w Z p.1 p.2

/-- **A term of weight `1` has the weight `1` in every component**, for instance the one of `ϱ₀`. -/
theorem DensityTerm.ComponentForm.isComponentWeight_one {t : CoreTerm C G n} (f : t.ComponentForm)
    (h : ∀ x, t.weight x = 1) : f.IsComponentWeight fun _ _ _ ↦ 1 :=
  ⟨by simp [h], fun _ _ _ _ _ ↦ rfl, fun _ ↦ measurable_const⟩

/-! ### The bonds of the exceptional case -/

/-- **The box of a relic region `(Y, n)` of the order of the label** (Core, `thm:r-operation`(v),
`def:history`(iii)): the box `Λ_Y` of `Y` as a small and old component of the label from which the
operation has formed the region, with the data `op n` of the operation.  It is empty for a set `Y`
which is no relic region of the order of the label. -/
def Label.Formation.relicBox (op : ℕ → ROperationParams) : {n : ℕ} → {ℓ : Label C n} →
    ℓ.Formation → Finset (C.pi n ℓ.ord_le).Idx → Finset (Site C.size)
  | _, _, .zero, _ => ∅
  | _, _, .step .., _ => ∅
  | n, _, .operation (ℓ := ℓ) f ρ _, Y =>
    if Y ∈ ρ.treated \ ρ.first then ℓ.treatedBox (op n).toOperationParams Y else f.relicBox op Y

section OuterBonds

variable [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G) (Z : t.label.largeComponents)

/-- `Z` is the set of a relic region `(Z, n)` of the order of the term: the exceptional case of
`def:component-factor` (Core). -/
def CoreTerm.IsRelicComponent : Prop :=
  (n, (C.pi n t.label.ord_le).unionSites Z.1) ∈ t.label.relics

open Classical in
/-- **The bonds of the exceptional case** (Core, `def:component-factor`, `thm:r-operation`(v)): if
`(Z, n)` is a relic region, the bonds of `T^{(n)}` with an end in `Z` and no end in its box; none
otherwise. -/
def CoreTerm.relicOuterBonds : Finset (Fin 4 × Site (C.cellNum n)) :=
  if t.IsRelicComponent Z then
    C.bondsMeeting n t.label.ord_le ((C.pi n t.label.ord_le).unionSites Z.1) \
      C.bondsMeeting n t.label.ord_le (t.formation.relicBox c.op Z.1)
  else ∅

variable {t c Z}

theorem CoreTerm.relicOuterBonds_eq_empty (h : ¬ t.IsRelicComponent Z) :
    t.relicOuterBonds c Z = ∅ :=
  ite_eq_right h

end OuterBonds

/-! ### The factor `𝔗_n(Z)` -/

namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The Haar measure of `V_n` outside the box is a factor of the measure of a relic component**
(Core, `def:component-factor`, `thm:r-operation`(v)): the fields of the component `Z` are pairs of
the field `V_n` on the bonds `CoreTerm.relicOuterBonds` and of other fields, and the measure of `Z`
is the product of the Haar measure of the former and of a measure `κ` of the latter.  Outside the
exceptional case there are no such bonds, and there is such a splitting
(`OuterSplitting.ofNotRelic`). -/
structure OuterSplitting [NeZero N] (c : DensityConstants C G) (Z : t.label.largeComponents) where
  /-- The other fields of the component. -/
  Ψ : Type
  [measurableSpace : MeasurableSpace Ψ]
  /-- The measure of the other fields. -/
  κ : Measure Ψ
  [sigmaFinite : SigmaFinite κ]
  /-- The splitting of the fields of the component. -/
  equiv : f.Φ Z ≃ᵐ (t.relicOuterBonds c Z → G.carrier) × Ψ
  measurePreserving : MeasurePreserving equiv (f.τ Z) ((Measure.pi fun _ ↦ haar G).prod κ)
  /-- The first component is the field `V_n` on the bonds. -/
  rest_eq : ∀ (φ : f.Fields) (b : t.relicOuterBonds c Z),
    f.rest φ b.1.1 b.1.2 = (equiv (φ Z)).1 b

attribute [instance] OuterSplitting.measurableSpace OuterSplitting.sigmaFinite

variable {f} [NeZero N] {c : DensityConstants C G} {Z : t.label.largeComponents}

/-- **The integrand of the factor `𝔗_n(Z)`** (Core, `def:component-factor`):
`e^{-a_Z(φ)} (∏ e^Ĉ(φ)) w_Z(φ, V)` at the fields `φ` of `Z` and the field `V` on the Haar bonds. -/
def factorIntegrand (f : t.ComponentForm) (S : DensitySpaces N C) (c : DensityConstants C G)
    (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ) (Z : t.label.largeComponents)
    (w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0) (V : t.haarBonds → G.carrier) (φ : f.Φ Z) :
    ℝ≥0∞ :=
  (-(f.componentExponent Z c heM₁ a g φ : EReal)).exp * f.relicFactor S Z φ * w φ V

namespace OuterSplitting

/-- **The values of the field over which the supremum in `𝔗_n(Z)` is taken** (Core,
`def:component-factor`: "the values of the field at which the factors of the integrand of the term
which read it do not vanish"): `Vo`, on the bonds of the exceptional case, and `V`, on the Haar
bonds, are values of `V_n` at a field of the label at which the tests of `χ_n` which read one of the
bonds of the exceptional case do not vanish. We read "do not vanish" existentially. One field of
the label with these values suffices, which can admit more values and make `𝔗_n(Z)` larger.
The outer field is read directly from `rest`, independently of the splitting (`rest_eq`).
A test reads the field on the bonds in `□^{∼4}` (`CubeTestParams.test_congr`). Outside the
exceptional case nothing is asked of the tests. -/
def IsOuterValue (f : t.ComponentForm) (Vo : t.relicOuterBonds c Z → G.carrier)
    (V : t.haarBonds → G.carrier) : Prop :=
  ∃ x : t.Field, (f.split x).1 = V ∧
    GField.restrict (t.relicOuterBonds c Z) (f.rest (f.split x).2) = Vo ∧
    ∀ d ∈ (C.s n t.label.ord_le).inner t.label.densityTestRegion,
      ¬ Disjoint (bondsIn (n := C.cellNum n)
        ((C.cells n t.label.ord_le).pointsIn (cubeSupport C n t.label.ord_le d 4)))
        (t.relicOuterBonds c Z) →
      softChi c.κs (c.cubeTest.test n t.label.ord_le d (t.toBlock x) / c.ε n) ≠ 0

/-- **The factor `𝔗_n(Z)` of a component** (Core, `def:component-factor`):
`∫ e^{-a_Z} (∏ e^Ĉ) w_Z dκ`, the integral over the fields of `Z`, and in the exceptional case over
those other than the outer field on the bonds with an end in `Z` and no end in its box. For every
field `V` on the Haar bonds take the essential supremum over admitted outer values (`IsOuterValue`),
then the pointwise supremum over `V`. The parameters are `a` (the Core's `2 a_⋆`), the couplings
`g` and the factor `w` of `Z` in the weight (`IsComponentWeight`).

The Core does not name the value of `V_n` near `Z` in the ordinary case, and calls `𝔗_n(Z)` a
number; we take the supremum.  So the bounds of `prop:large-field-factors` are bounds uniform in
`V_n` near `Z`.  See the implementation notes for the measurability of the integrand. -/
def componentFactor (T : f.OuterSplitting c Z) (S : DensitySpaces N C)
    (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ) (g : ℕ → ℝ)
    (w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0) : ℝ≥0∞ :=
  ⨆ V, essSup (fun Vo ↦ ⨆ _ : IsOuterValue f Vo V,
    ∫⁻ ψ, f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ)) ∂T.κ)
    (Measure.pi fun _ ↦ haar G)

variable {T : f.OuterSplitting c Z} {S : DensitySpaces N C}
  {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ}
  {w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0}

/-- **Uniqueness of the fibre integral** (Core, `def:component-factor`). Given a field of the
components, every value of the fields of `Z` occurs by replacing its coordinate. Thus both
splittings read the same outer field, and Tonelli gives the same integral over each outer set. -/
theorem lintegral_symm_ae_eq (T T' : f.OuterSplitting c Z) (φ₀ : f.Fields)
    {u : f.Φ Z → ℝ≥0∞} (hu : AEMeasurable u (f.τ Z)) :
    (fun Vo ↦ ∫⁻ ψ, u (T.equiv.symm (Vo, ψ)) ∂T.κ) =ᵐ[Measure.pi fun _ ↦ haar G]
      fun Vo ↦ ∫⁻ ψ, u (T'.equiv.symm (Vo, ψ)) ∂T'.κ := by
  classical
  have hfst (φ : f.Φ Z) : (T.equiv φ).1 = (T'.equiv φ).1 := by
    funext b
    simpa only [Function.update_self] using
      (T.rest_eq (Function.update φ₀ Z φ) b).symm.trans (T'.rest_eq (Function.update φ₀ Z φ) b)
  have hm (R : f.OuterSplitting c Z) :=
    hu.comp_quasiMeasurePreserving R.measurePreserving.symm.quasiMeasurePreserving
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀ (hm T).lintegral_prod_right'
    (hm T').lintegral_prod_right' fun s _ _ ↦ ?_
  have key (R : f.OuterSplitting c Z) :
      ∫⁻ Vo in s, ∫⁻ ψ, u (R.equiv.symm (Vo, ψ)) ∂R.κ ∂Measure.pi (fun _ ↦ haar G) =
        ∫⁻ φ in {φ | (R.equiv φ).1 ∈ s}, u φ ∂f.τ Z := by
    have he := R.measurePreserving.setLIntegral_comp_preimage_emb R.equiv.measurableEmbedding
      (u ∘ R.equiv.symm) (s ×ˢ Set.univ)
    rw [setLIntegral_prod _ (hm R).restrict, Measure.restrict_univ] at he
    simpa only [Set.preimage, Set.mem_prod, Set.mem_univ, and_true, Function.comp_apply,
      MeasurableEquiv.symm_apply_apply] using he.symm
  simp only [key, hfst]

/-- **The component factor is independent of the splitting** (Core, `def:component-factor`).
We assume a.e. measurability of the integrand at each `V`, which neither the Core nor the
library proves. No measurability of the admitted values is needed. -/
theorem componentFactor_eq (T T' : f.OuterSplitting c Z)
    (hm : ∀ V, AEMeasurable (f.factorIntegrand S c heM₁ a g Z w V) (f.τ Z)) :
    T.componentFactor S heM₁ a g w = T'.componentFactor S heM₁ a g w := by
  refine iSup_congr fun V ↦ essSup_congr_ae ?_
  by_cases h : ∃ Vo : t.relicOuterBonds c Z → G.carrier, IsOuterValue f Vo V
  · obtain ⟨_, x, _⟩ := h
    filter_upwards [T.lintegral_symm_ae_eq T' (f.split x).2 (hm V)] with Vo hVo
    exact iSup_congr fun _ ↦ hVo
  · exact ae_of_all _ fun Vo ↦ by simp [not_exists.mp h Vo]

/-- **The fibre integral is bounded by the factor** (Core, `def:component-factor`), for every
`V` and almost every admitted outer field. -/
theorem lintegral_le_componentFactor (V : t.haarBonds → G.carrier) :
    ∀ᵐ Vo ∂Measure.pi (fun _ ↦ haar G), IsOuterValue f Vo V →
      ∫⁻ ψ, f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ)) ∂T.κ ≤
        T.componentFactor S heM₁ a g w := by
  filter_upwards [ENNReal.ae_le_essSup (μ := Measure.pi fun _ ↦ haar G)
    (fun Vo ↦ ⨆ _ : IsOuterValue f Vo V,
      ∫⁻ ψ, f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ)) ∂T.κ)] with Vo hVo h
  exact le_iSup_of_le V ((le_iSup_of_le h le_rfl).trans hVo)

/-- **Integrating out the outer field** (Core, after `def:component-factor`). The integral
restricted to admitted values, taken as zero elsewhere, is bounded by the factor since the
outer Haar measure has mass one. -/
theorem lintegral_iSup_le_componentFactor (V : t.haarBonds → G.carrier) :
    (∫⁻ Vo, ⨆ _ : IsOuterValue f Vo V,
      ∫⁻ ψ, f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ)) ∂T.κ
        ∂Measure.pi (fun _ ↦ haar G)) ≤ T.componentFactor S heM₁ a g w := by
  refine le_trans (lintegral_mono_ae
    ((lintegral_le_componentFactor (T := T) (S := S) (heM₁ := heM₁) (a := a) (g := g)
      (w := w) V).mono fun _ h ↦ iSup_le h)) ?_
  simp

/-- **The factor is at most the mass bound times a bound of the `e^Ĉ`** (Core,
`def:component-factor`, `CoreTerm.IsDensityTerm.exists_relicFactor_le`), since `a_Z ≥ 0`.
For each `V`, the mass bound `m` need only hold at almost every admitted outer field. -/
theorem componentFactor_le (hw : Measurable fun p : f.Φ Z × (t.haarBonds → G.carrier) ↦ w p.1 p.2)
    {K : ℝ≥0} (hK : ∀ φ, f.relicFactor S Z φ ≤ K) {m : ℝ≥0∞}
    (hm : ∀ V, ∀ᵐ Vo ∂Measure.pi (fun _ ↦ haar G),
      IsOuterValue f Vo V → ∫⁻ ψ, w (T.equiv.symm (Vo, ψ)) V ∂T.κ ≤ m) :
    T.componentFactor S heM₁ a g w ≤ K * m := by
  refine iSup_le fun V ↦ essSup_le_of_ae_le _ ?_
  filter_upwards [hm V] with Vo hVo
  refine iSup_le fun h ↦ ?_
  have hw' : Measurable fun ψ ↦ (w (T.equiv.symm (Vo, ψ)) V : ℝ≥0∞) := by
    have : Measurable fun ψ ↦ (T.equiv.symm (Vo, ψ), V) :=
      (T.equiv.symm.measurable.comp measurable_prodMk_left).prodMk measurable_const
    exact (hw.comp this).coe_nnreal_ennreal
  calc _ ≤ ∫⁻ ψ, K * w (T.equiv.symm (Vo, ψ)) V ∂T.κ := by
        refine lintegral_mono fun ψ ↦ mul_le_mul_left ?_ _
        refine (mul_le_mul' (EReal.exp_le_one_iff.2 ?_) (hK _)).trans_eq (one_mul _)
        simpa using EReal.coe_ennreal_nonneg _
    _ = K * ∫⁻ ψ, w (T.equiv.symm (Vo, ψ)) V ∂T.κ := lintegral_const_mul _ hw'
    _ ≤ K * m := by gcongr; exact hVo h

/-- **The factor is positive** (Core, `def:component-factor`) if for some `V` the fibre integral
is positive on a set of admitted outer fields of positive Haar measure. -/
theorem componentFactor_pos {V : t.haarBonds → G.carrier}
    {u : Set (t.relicOuterBonds c Z → G.carrier)} (hu : (Measure.pi fun _ ↦ haar G) u ≠ 0)
    (h : ∀ Vo ∈ u, IsOuterValue f Vo V)
    (hpos : ∀ Vo ∈ u, 0 < ∫⁻ ψ, f.factorIntegrand S c heM₁ a g Z w V
      (T.equiv.symm (Vo, ψ)) ∂T.κ) :
    0 < T.componentFactor S heM₁ a g w := by
  obtain ⟨Vo, hVo, hle⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hu
    (ae_restrict_of_ae (lintegral_le_componentFactor (T := T) (S := S) (heM₁ := heM₁)
      (a := a) (g := g) (w := w) V))
  exact (hpos Vo hVo).trans_le (hle (h Vo hVo))

/-- **Positivity without outer bonds** (Core, `def:component-factor`). At the unique outer
value it suffices to bound the integrand below by `ε > 0` on a set of positive measure. -/
theorem componentFactor_pos_of_outerBonds_eq_empty (hB : t.relicOuterBonds c Z = ∅)
    {Vo : t.relicOuterBonds c Z → G.carrier} {V : t.haarBonds → G.carrier}
    (h : IsOuterValue f Vo V) {s : Set T.Ψ} (hs : MeasurableSet s)
    (hκ : T.κ s ≠ 0) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hle : ∀ ψ ∈ s, ε ≤ f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ))) :
    0 < T.componentFactor S heM₁ a g w := by
  have : IsEmpty (t.relicOuterBonds c Z) := ⟨fun b ↦ notMem_empty b.1 (hB.subset b.2)⟩
  refine componentFactor_pos (V := V) (u := Set.univ) (by simp)
    (fun Vo' _ ↦ Subsingleton.elim Vo Vo' ▸ h) fun Vo' _ ↦ ?_
  rw [Subsingleton.elim Vo' Vo]
  refine lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero hε hκ)) ?_
  calc ε * T.κ s = ∫⁻ _ in s, ε ∂T.κ := (setLIntegral_const s ε).symm
    _ ≤ ∫⁻ ψ in s, f.factorIntegrand S c heM₁ a g Z w V (T.equiv.symm (Vo, ψ)) ∂T.κ :=
        setLIntegral_mono' hs hle
    _ ≤ _ := setLIntegral_le_lintegral _ _

end OuterSplitting

/-- **The integrand of the factor does not vanish** where `𝒦_Z` is not empty, no `Ĉ` is `-∞` and the
weight does not vanish. -/
theorem factorIntegrand_ne_zero {S : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k}
    {a : ℝ} {g : ℕ → ℝ} {w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0}
    {V : t.haarBonds → G.carrier} {φ : f.Φ Z} {x : t.Field} (hx : (f.split x).2 Z = φ)
    (h𝒦 : (t.label.componentConfigs Z.1 c heM₁ a (t.data x)).Nonempty)
    (hĈ : ∀ r (hr : r ∈ relicsIn Z), f.relicSup S Z r (mem_filter.1 hr).1 φ ≠ ⊥)
    (hw : w φ V ≠ 0) : f.factorIntegrand S c heM₁ a g Z w V φ ≠ 0 := by
  subst hx
  obtain ⟨U, hU⟩ := h𝒦
  have ha : f.componentExponent Z c heM₁ a g ((f.split x).2 Z) ≠ ⊤ :=
    ((componentExponent_le x).trans (Label.componentFactorExponent_le hU)).trans_lt
      ENNReal.ofReal_lt_top |>.ne
  refine mul_ne_zero (mul_ne_zero ?_ (prod_ne_zero_iff.2 fun r _ ↦ ?_)) (by simpa using hw)
  · rw [Ne, EReal.exp_eq_zero_iff, EReal.neg_eq_bot_iff]
    simpa using ha
  · rw [Ne, EReal.exp_eq_zero_iff]
    exact hĈ r.1 r.2

/-- **The splitting outside the exceptional case**: there are no bonds of the exceptional case, and
all the fields of the component are the other fields. -/
def OuterSplitting.ofNotRelic (f : t.ComponentForm) (h : ¬ t.IsRelicComponent Z) :
    f.OuterSplitting c Z :=
  have : IsEmpty (t.relicOuterBonds c Z) :=
    ⟨fun b ↦ notMem_empty b.1 ((CoreTerm.relicOuterBonds_eq_empty h).subset b.2)⟩
  { Ψ := f.Φ Z
    κ := f.τ Z
    equiv := (MeasurableEquiv.punitProd.symm).trans
      ((MeasurableEquiv.ofUniqueOfUnique PUnit.{1} _).prodCongr (.refl _))
    measurePreserving := by
      refine ⟨MeasurableEquiv.measurable _, ?_⟩
      rw [Measure.pi_of_empty, Measure.dirac_prod]
      exact congrArg (Measure.map · (f.τ Z)) (funext fun φ ↦ Prod.ext (Subsingleton.elim _ _) rfl)
    rest_eq := fun _ b ↦ isEmptyElim b }

/-- **The factor of a component outside the exceptional case** (Core, `def:component-factor`):
`𝔗_n(Z) = sup_V ∫ e^{-a_Z} (∏ e^Ĉ) w_Z(·, V) dτ_Z`, the supremum over the Haar distributed field
`V_n`, which `w_Z` reads near `Z` only.  If `w_Z` does not read `V_n`, it is the integral. -/
theorem componentFactor_ofNotRelic [Nonempty f.Fields] (h : ¬ t.IsRelicComponent Z)
    {S : DensitySpaces N C} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ} {g : ℕ → ℝ}
    {w : f.Φ Z → (t.haarBonds → G.carrier) → ℝ≥0} :
    (OuterSplitting.ofNotRelic (c := c) f h).componentFactor S heM₁ a g w =
      ⨆ V, ∫⁻ φ, f.factorIntegrand S c heM₁ a g Z w V φ ∂f.τ Z := by
  have hB : t.relicOuterBonds c Z = ∅ := CoreTerm.relicOuterBonds_eq_empty h
  have : IsEmpty (t.relicOuterBonds c Z) := ⟨fun b ↦ notMem_empty b.1 (hB.subset b.2)⟩
  unfold OuterSplitting.componentFactor
  refine iSup_congr fun V ↦ ?_
  rw [Measure.pi_of_empty, essSup_dirac]
  refine (iSup_pos ?_).trans rfl
  obtain ⟨φ⟩ := ‹Nonempty f.Fields›
  exact ⟨f.fibrePoint φ V, by simp, Subsingleton.elim _ _, fun d _ hd ↦
    (hd (hB ▸ disjoint_empty_right _)).elim⟩

/-! ### The relic terms are kept -/

/-- **A term keeps the relic terms of another one in `Z₀`** (Core, `prop:boundary-potentials` and
the proof of `lem:old-region-factor`: the relic terms in `Z` are the same functions for the term of
the order `h` and for that of the order `n`): for a term `t₀`, a term `t` formed from it by steps
and operations, components `Z₀` and `Z` and a map `π` of the fields of `Z` to those of `Z₀`, every
relic region of `t₀` in `Z₀` is a relic region of `t` in `Z`, with the same marked cube and the same
support, which meets the supports of the two labels in the same set; and for every field `x` of `t`
there is a field `x₀` of `t₀`, whose fields in `Z₀` are the image of those of `x` in `Z`, at which
the two relic terms have the same domain, the same real arguments and the same values.

It is **a condition** on the two terms, which the steps and the operations have to be shown to
satisfy. -/
structure KeepsRelicTerms {n₀ : ℕ} {t₀ : CoreTerm C G n₀} (f₀ : t₀.ComponentForm)
    (f : t.ComponentForm) (Z₀ : t₀.label.largeComponents) (Z : t.label.largeComponents)
    (π : f.Φ Z → f₀.Φ Z₀) : Prop where
  mem_relicsIn : ∀ r ∈ relicsIn Z₀, r ∈ relicsIn Z
  cube_eq : ∀ r (hr₀ : r ∈ t₀.label.relics) (hr : r ∈ t.label.relics), r ∈ relicsIn Z₀ →
    (t₀.relicTerm r hr₀).cube = (t.relicTerm r hr).cube
  /-- The supports of the relic terms are the same, also within the supports of the labels. -/
  support_eq : ∀ r (hr₀ : r ∈ t₀.label.relics) (hr : r ∈ t.label.relics), r ∈ relicsIn Z₀ →
    (t₀.relicTerm r hr₀).term.support {(t₀.relicTerm r hr₀).cube} =
        (t.relicTerm r hr).term.support {(t.relicTerm r hr).cube} ∧
      (t.relicTerm r hr).term.support {(t.relicTerm r hr).cube} ∩ t.label.support =
        (t.relicTerm r hr).term.support {(t.relicTerm r hr).cube} ∩ t₀.label.support
  /-- The domains, the real arguments and the values are the same at corresponding fields. -/
  same : ∀ r (hr₀ : r ∈ t₀.label.relics) (hr : r ∈ t.label.relics) (h : r ∈ relicsIn Z₀)
    (x : t.Field), ∃ x₀ : t₀.Field, (f₀.split x₀).2 Z₀ = π ((f.split x).2 Z) ∧
      ∀ q u b,
        ((q, u, b) ∈ (t.relicTerm r hr).term.domain {(t.relicTerm r hr).cube} (t.fluct x)
            (t.pending x) ↔
          (q.restrict (support_eq r hr₀ hr h).1.subset, u, b) ∈ (t₀.relicTerm r hr₀).term.domain
            {(t₀.relicTerm r hr₀).cube} (t₀.fluct x₀) (t₀.pending x₀)) ∧
        (BoundaryFamily.IsRealArg G q (t.fluct x) u b ↔
          BoundaryFamily.IsRealArg G (q.restrict (support_eq r hr₀ hr h).1.subset)
            (t₀.fluct x₀) u b) ∧
        (t.relicTerm r hr).term {(t.relicTerm r hr).cube} q (t.fluct x) (t.pending x) u b =
          (t₀.relicTerm r hr₀).term {(t₀.relicTerm r hr₀).cube}
            (q.restrict (support_eq r hr₀ hr h).1.subset) (t₀.fluct x₀) (t₀.pending x₀) u b

omit [NeZero N] in
/-- A term keeps its own relic terms. -/
theorem KeepsRelicTerms.refl (f : t.ComponentForm) (Z : t.label.largeComponents) :
    KeepsRelicTerms f f Z Z id where
  mem_relicsIn _ h := h
  cube_eq _ _ _ _ := rfl
  support_eq _ _ _ _ := ⟨rfl, rfl⟩
  same _ _ _ _ x := ⟨x, rfl, fun _ _ _ ↦ ⟨Iff.rfl, Iff.rfl, rfl⟩⟩

omit [NeZero N] in
/-- **`Ĉ` does not increase if the relic terms are kept** (Core, the proof of
`lem:old-region-factor`): the number `Ĉ` of a relic region in `Z₀` for the term `t`, at fields `φ`
of `Z`, is at most that for the term `t₀` at the image of `φ`. -/
theorem KeepsRelicTerms.relicSup_le {n₀ : ℕ} {t₀ : CoreTerm C G n₀} {f₀ : t₀.ComponentForm}
    {Z₀ : t₀.label.largeComponents} {π : f.Φ Z → f₀.Φ Z₀} (h : KeepsRelicTerms f₀ f Z₀ Z π)
    (S : DensitySpaces N C) {r : ℕ × Finset (Site C.size)} (hr : r ∈ relicsIn Z₀) (φ : f.Φ Z) :
    f.relicSup S Z r (mem_filter.1 (h.mem_relicsIn r hr)).1 φ ≤
      f₀.relicSup S Z₀ r (mem_filter.1 hr).1 (π φ) := by
  refine iSup₂_le fun x hx ↦ ?_
  obtain ⟨x₀, hx₀, H⟩ := h.same r (mem_filter.1 hr).1 (mem_filter.1 (h.mem_relicsIn r hr)).1 hr x
  obtain ⟨hs, hW⟩ := h.support_eq r (mem_filter.1 hr).1 (mem_filter.1 (h.mem_relicsIn r hr)).1 hr
  refine le_trans (relicReadSup_le_of_same
    (v₀ := fun q b ↦ (t₀.relicTerm r _).term {(t₀.relicTerm r _).cube} q (t₀.fluct x₀)
      (t₀.pending x₀) 1 b) hs (fun q u b ↦ (H q u b).1)
    (fun q b ↦ (H q 1 b).2.1.1) (fun φ hφ ↦ S.map_mem_relicFamiliesIn hs hW hφ)
    fun q b ↦ (H q 1 b).2.2) ?_
  exact le_iSup₂_of_le x₀ (hx₀.trans (congrArg π hx)) le_rfl

end DensityTerm.ComponentForm

end CoreLean.WilsonLoop
