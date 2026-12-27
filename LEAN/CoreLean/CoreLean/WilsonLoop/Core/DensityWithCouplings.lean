module

public import CoreLean.WilsonLoop.Core.Density

/-!
# A density with other couplings — the shared data of a density

A density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`) is a family of
terms together with data shared by them: the couplings `g_j`, the coefficients `β_j`, `β^c_j` and
the two families `𝐄^{(j)}`, `𝐄^{(j)}_c` of regular terms (`DensityCouplings`).  The terms do not
read the shared data; the predicate `Density.IsDensity` does.  A step of the construction
(`thm:step-density`) keeps the terms of a density and adds the families and coefficients of the
new scale; this file provides the operations on the shared data which express that.

## Main definitions

* `Density.withCouplings`: the density `ϱ` with the shared data `D`.
* `DensityCouplings.EqUpTo`: two sets of shared data agree at the scales `≤ n` (and in the
  couplings at every scale).
* `DensityCouplings.couplingDefect`: the coefficient `c_{n+1} = g_n⁻² − g_{n+1}⁻² − β_{n+1} −
  β^c_{n+1}` of Core `eq:coupling-defect`.
* `DensityCouplings.IsRegularUpTo`: the families of the scales `1 ≤ j ≤ n` are in their classes
  and real at the real pairs (the first three clauses of `def:density`).

## Main statements

* `Density.isDensity_of_isEmpty`: a density without terms is a density as soon as its families
  are in their classes.
* `CoreTerm.IsDensityTerm.of_exponent_eq`: the shared data enter `IsDensityTerm` through the
  exponent and the couplings (the common radii of the boundary and relic terms) only;
  `CoreTerm.IsDensityTerm.of_exponent_eq_of_ord_zero`: at the order `0` through the exponent only;
  `CoreTerm.exponent_congr_of_ord_zero`: at the order `0` only through `g₀`.
* `CoreTerm.exponent_congr`, `Density.IsDensity.withCouplings_of_eqUpTo`: the exponent of a term
  of the order `n`, and the density predicate, read the shared data up to the scale `n` only.

## References

* Core `def:density`, `eq:coupling-defect`, `thm:step-density`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-! ### A density with other shared data -/

namespace Density

variable {n : ℕ} (ϱ : Density C G n) (D D' : DensityCouplings N C)

/-- **The density `ϱ` with the shared data `D`**: the terms of `ϱ`, and the couplings, families and
coefficients `D`.  The terms do not read the shared data; `Density.IsDensity` does. -/
def withCouplings : Density C G n where
  Index := ϱ.Index
  term := ϱ.term
  couplings := D

@[simp]
theorem index_withCouplings : (ϱ.withCouplings D).Index = ϱ.Index :=
  rfl

@[simp]
theorem term_withCouplings (i : ϱ.Index) : (ϱ.withCouplings D).term i = ϱ.term i :=
  rfl

@[simp]
theorem couplings_withCouplings : (ϱ.withCouplings D).couplings = D :=
  rfl

@[simp]
theorem withCouplings_self : ϱ.withCouplings ϱ.couplings = ϱ :=
  rfl

@[simp]
theorem withCouplings_withCouplings : (ϱ.withCouplings D).withCouplings D' = ϱ.withCouplings D' :=
  rfl

/-- The measure, the masses and the term expectations do not read the shared data. -/
@[simp]
theorem toDensityExpansion_withCouplings :
    (ϱ.withCouplings D).toDensityExpansion = ϱ.toDensityExpansion :=
  rfl

instance [IsEmpty ϱ.Index] : IsEmpty (ϱ.withCouplings D).Index :=
  ‹IsEmpty ϱ.Index›

end Density

/-! ### Shared data which agree up to a scale, and the coefficient of a step -/

namespace DensityCouplings

variable (D D' D'' : DensityCouplings N C)

/-- **Two sets of shared data agree up to the scale `n`**: they have the same couplings `g_j` at
every scale, and the same families of regular terms and coefficients at the scales `j ≤ n`. -/
structure EqUpTo (n : ℕ) : Prop where
  /-- The couplings agree at every scale. -/
  coupling_eq : D.coupling = D'.coupling
  /-- The first families agree at the scales `j ≤ n`. -/
  E_eq : ∀ j (hj : j ≤ C.k), j ≤ n → D.E j hj = D'.E j hj
  /-- The second families agree at the scales `j ≤ n`. -/
  Ec_eq : ∀ j (hj : j ≤ C.k), j ≤ n → D.Ec j hj = D'.Ec j hj
  /-- The first coefficients agree at the scales `j ≤ n`. -/
  β_eq : ∀ j ≤ n, D.β j = D'.β j
  /-- The second coefficients agree at the scales `j ≤ n`. -/
  βc_eq : ∀ j ≤ n, D.βc j = D'.βc j

namespace EqUpTo

variable {D D' D''} {n : ℕ}

theorem refl (n : ℕ) : D.EqUpTo D n :=
  ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

theorem symm (h : D.EqUpTo D' n) : D'.EqUpTo D n :=
  ⟨h.coupling_eq.symm, fun j hj hjn ↦ (h.E_eq j hj hjn).symm,
    fun j hj hjn ↦ (h.Ec_eq j hj hjn).symm, fun j hj ↦ (h.β_eq j hj).symm,
    fun j hj ↦ (h.βc_eq j hj).symm⟩

theorem trans (h : D.EqUpTo D' n) (h' : D'.EqUpTo D'' n) : D.EqUpTo D'' n :=
  ⟨h.coupling_eq.trans h'.coupling_eq,
    fun j hj hjn ↦ (h.E_eq j hj hjn).trans (h'.E_eq j hj hjn),
    fun j hj hjn ↦ (h.Ec_eq j hj hjn).trans (h'.Ec_eq j hj hjn),
    fun j hj ↦ (h.β_eq j hj).trans (h'.β_eq j hj),
    fun j hj ↦ (h.βc_eq j hj).trans (h'.βc_eq j hj)⟩

variable (N C) in
/-- Agreement up to a scale is an equivalence relation. -/
theorem equivalence (n : ℕ) : Equivalence fun D D' : DensityCouplings N C ↦ D.EqUpTo D' n :=
  ⟨fun _ ↦ refl n, symm, trans⟩

theorem mono {m : ℕ} (h : D.EqUpTo D' n) (hm : m ≤ n) : D.EqUpTo D' m :=
  ⟨h.coupling_eq, fun j hj hjm ↦ h.E_eq j hj (hjm.trans hm),
    fun j hj hjm ↦ h.Ec_eq j hj (hjm.trans hm), fun j hj ↦ h.β_eq j (hj.trans hm),
    fun j hj ↦ h.βc_eq j (hj.trans hm)⟩

end EqUpTo

/-- **The coefficient `c_{n+1}` of the factor of a step** (Core, `eq:coupling-defect`):
`g_n⁻² − g_{n+1}⁻² − β_{n+1} − β^c_{n+1}`. -/
def couplingDefect (n : ℕ) : ℝ :=
  D.coupling n ^ (-2 : ℤ) - D.coupling (n + 1) ^ (-2 : ℤ) - D.β (n + 1) - D.βc (n + 1)

/-- **The coefficient of the factor vanishes exactly when the couplings follow the coefficients**
(Core, `thm:step-density`: "if `g_n⁻² − β_{n+1} − β^c_{n+1} = g_{n+1}⁻²`, then `c_{n+1} = 0`"). -/
theorem couplingDefect_eq_zero_iff (n : ℕ) :
    D.couplingDefect n = 0 ↔
      D.coupling n ^ (-2 : ℤ) - D.β (n + 1) - D.βc (n + 1) = D.coupling (n + 1) ^ (-2 : ℤ) := by
  rw [couplingDefect]
  constructor <;> intro h <;> linarith

variable [CompactSpace G.carrier] [NeZero N]

/-- **The families of the scales `1 ≤ j ≤ n` are in their classes** (Core, `def:density`, its first
clauses): `𝐄^{(j)}` is a family of regular terms with the constants `(ᾱ₀, ᾱ₁, E₀, κ)`,
`𝐄^{(j)}_c` a family of regular terms on the pairs of the constructions with the bounds `E^c_j`,
and both are real at the real pairs. -/
structure IsRegularUpTo (c : DensityConstants C G) (S : DensitySpaces N C) (n : ℕ) : Prop where
  /-- The families `𝐄^{(j)}` are families of regular terms. -/
  regular : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ
  /-- The families `𝐄^{(j)}_c` are families of regular terms on the pairs of the constructions. -/
  regularC : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
    (D.Ec j hj).IsRegularAlong G (S.families j hj) (S.derived j hj) (c.Ec j) c.κ
  /-- The families are real at the real pairs. -/
  real : D.IsRealOnReal G (S.regularPairs c) S.derived n

variable {D D'}

omit [CompactSpace G.carrier] [NeZero N] in
/-- **The families of shared data are real up to the scale `n` with those of data which agree with
them up to `n`.** -/
theorem IsRealOnReal.of_eqUpTo {𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)} {n : ℕ}
    (h : D.IsRealOnReal G 𝔘 𝔓 n) (hD : D.EqUpTo D' n) : D'.IsRealOnReal G 𝔘 𝔓 n :=
  ⟨fun j hj h1 hjn ↦ hD.E_eq j hj hjn ▸ h.regular j hj h1 hjn,
    fun j hj h1 hjn ↦ hD.Ec_eq j hj hjn ▸ h.regularC j hj h1 hjn⟩

/-- **The families of shared data are in their classes up to the scale `n` with those of data which
agree with them up to `n`.** -/
theorem IsRegularUpTo.of_eqUpTo {c : DensityConstants C G} {S : DensitySpaces N C} {n : ℕ}
    (h : D.IsRegularUpTo c S n) (hD : D.EqUpTo D' n) : D'.IsRegularUpTo c S n :=
  ⟨fun j hj h1 hjn ↦ hD.E_eq j hj hjn ▸ h.regular j hj h1 hjn,
    fun j hj h1 hjn ↦ hD.Ec_eq j hj hjn ▸ h.regularC j hj h1 hjn, h.real.of_eqUpTo hD⟩

end DensityCouplings

namespace Density

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n}
  {c : DensityConstants C G} {S : DensitySpaces N C}

/-- The families of a density are in their classes. -/
theorem IsDensity.isRegularUpTo (h : ϱ.IsDensity c S) : ϱ.couplings.IsRegularUpTo c S n :=
  ⟨h.regular, h.regularC, h.real⟩

/-- **A density without terms is a density** as soon as its families of the scales `1 ≤ j ≤ n` are
in their classes. -/
theorem isDensity_of_isEmpty [IsEmpty ϱ.Index] (h : ϱ.couplings.IsRegularUpTo c S n) :
    ϱ.IsDensity c S :=
  ⟨h.regular, h.regularC, h.real, isEmptyElim⟩

end Density

/-! ### The shared data in the exponent of a term -/

namespace TermAction

variable {P : Type*} (T : TermAction N C P) {m : ℕ} (ℓ : Label C m) (a : ℂ) (hG : G.LieInput)
  {D D' : DensityCouplings N C}

/-- **The regular part of the order `m` reads the families and coefficients of the scales
`1 ≤ j ≤ m` only.** -/
theorem regularPart_congr (hD : D.EqUpTo D' m) (U : Config N C.size) :
    T.regularPart D ℓ a hG U = T.regularPart D' ℓ a hG U := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : (j : ℕ) + 1 ≤ m := j.isLt
  rw [hD.E_eq _ _ hj, hD.Ec_eq _ _ hj, hD.β_eq _ hj, hD.βc_eq _ hj]

/-- **The effective action of the order `m` reads the shared data up to the scale `m` only**: the
couplings, and the families and coefficients of the scales `1 ≤ j ≤ m`. -/
theorem eval_congr (hD : D.EqUpTo D' m) (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
    (h : ScaleForms N C.size) : T.eval D ℓ a hG U F p h = T.eval D' ℓ a hG U F p h := by
  rw [eval, eval, hD.coupling_eq, T.regularPart_congr ℓ a hG hD]

end TermAction

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n}
  {c : DensityConstants C G} {D D' : DensityCouplings N C} {S : DensitySpaces N C}

/-- **A term of a density is a term for other shared data with the same exponent and the same
couplings**: the shared data enter `IsDensityTerm` through the exponent and, through the common
radii of the boundary and relic terms (`DensityConstants.boundaryRadii`), the couplings only. -/
theorem IsDensityTerm.of_exponent_eq (h : t.IsDensityTerm c D S)
    (hexp : t.exponent c D = t.exponent c D') (hg : D.coupling = D'.coupling) :
    t.IsDensityTerm c D' S :=
  { h with
    integrand_eq := hexp ▸ h.integrand_eq
    boundary := hg ▸ h.boundary
    relic := hg ▸ h.relic }

/-- **A term of a density of the order `0` is a term for other shared data with the same
exponent**: it has no boundary terms, and no relic terms, so the couplings enter through the
exponent only. -/
theorem IsDensityTerm.of_exponent_eq_of_ord_zero {t : CoreTerm C G 0}
    (h : t.IsDensityTerm c D S) (hexp : t.exponent c D = t.exponent c D') :
    t.IsDensityTerm c D' S :=
  { h with
    integrand_eq := hexp ▸ h.integrand_eq
    boundary := fun j ↦ j.elim0
    relic := fun r hr ↦ absurd ((t.label.relic_scale r hr).1.trans (t.label.relic_scale r hr).2)
      (by norm_num) }

/-- **The exponent of a term of the order `n` reads the shared data up to the scale `n` only**
(`TermAction.eval_congr`). -/
theorem exponent_congr (t : CoreTerm C G n) (hD : D.EqUpTo D' n) :
    t.exponent c D = t.exponent c D' := by
  funext x
  simp only [exponent, TermAction.eval_congr _ _ _ _ hD]

/-- **At the order `0` the exponent reads the coupling `g₀` only**
(`TermAction.eval_of_ord_zero`). -/
theorem exponent_congr_of_ord_zero (t : CoreTerm C G 0) (hD : D.coupling 0 = D'.coupling 0) :
    t.exponent c D = t.exponent c D' := by
  funext x
  simp only [exponent, TermAction.eval_of_ord_zero, hD]

end CoreTerm

namespace Density

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n}
  {c : DensityConstants C G} {S : DensitySpaces N C} {D : DensityCouplings N C}

/-- **A density of the order `n` is a density with every shared data which agree with its own up to
the scale `n`**: the predicate reads the families and coefficients of the scales `j ≤ n` and the
couplings only (`CoreTerm.exponent_congr`, `DensityCouplings.IsRegularUpTo.of_eqUpTo`). -/
theorem IsDensity.withCouplings_of_eqUpTo (h : ϱ.IsDensity c S) (hD : ϱ.couplings.EqUpTo D n) :
    (ϱ.withCouplings D).IsDensity c S :=
  have hr := h.isRegularUpTo.of_eqUpTo hD
  ⟨hr.regular, hr.regularC, hr.real,
    fun i ↦ (h.term i).of_exponent_eq (CoreTerm.exponent_congr _ hD) hD.coupling_eq⟩

end Density

end WilsonLoop

end CoreLean
