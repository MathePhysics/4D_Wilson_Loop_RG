module

public import CoreLean.OpNorm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.OneParameterGroup
public import CoreLean.WilsonLoop.GaugeGroup
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryRep

/-!
# The differential of a representation and the constant `c_π`

`CoreLean.WilsonLoop.UnitaryRep.IsDifferential π A D` characterises `D = dπ(iA)` by
`π(e^{itA}) = e^{tD}` for all real `t`, and the size of a continuous unitary representation `π`
is measured by `c_π = sup { ‖dπ(X)‖ : X ∈ Lie G, ‖X‖ ≤ 1 }` ([WL] `eq:representation-constant`,
`CoreLean.WilsonLoop.UnitaryRep.repConst`).  [WL] uses the constant through the bound
`‖π(e^{iY}) - 1‖ ≤ ‖π_*(Y)‖ ≤ c_π ‖Y‖` for `Y ∈ 𝔤`, stated in the conventions after
`eq:average` in `sec:coarse-loop`, and through `|χ(W) - 1| ≤ ‖π(W) - 1‖`: the normalised trace
of a matrix is at most its operator norm (proof of `lem:flat-holonomy`).

[WL] states these for irreducible `π`; none of them uses irreducibility.  The predicate and the
constant of an irreducible `π` (`Irrep.IsDifferential`, `Irrep.repConst`, defined with the
statement of the theorem in `WilsonLoop/GaugeGroup.lean`) are those of `π.toUnitaryRep`
(`Irrep.isDifferential_toUnitaryRep`, `Irrep.repConst_toUnitaryRep`).

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential π A D`: `D = dπ(iA)`.
* `CoreLean.WilsonLoop.UnitaryRep.differential π hA`: the differential `dπ(iA)`.
* `CoreLean.WilsonLoop.UnitaryRep.repConst π`: the constant `c_π`.
* `CoreLean.WilsonLoop.UnitaryRep.toGL π`: `π` as a homomorphism to `GL(n, ℂ)`.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential.unique`: for `A ∈ 𝔤` there is at most one
  `dπ(iA)`.
* `CoreLean.WilsonLoop.UnitaryRep.isDifferential_zero`: `dπ(0) = 0`, so that the set whose
  supremum is `c_π` is not empty.
* `CoreLean.WilsonLoop.UnitaryRep.continuous_apply_expU`: `X ↦ π(e^X)` is continuous on the
  matrices `X` with `e^X ∈ G`.
* `CoreLean.WilsonLoop.UnitaryRep.isDifferential_iff`: `D = dπ(iA)` if and only if
  `π(e^{itA}) = e^{tD}` along the one-parameter subgroup `CoreLean.GaugeGroup.oneParam`.
* `CoreLean.WilsonLoop.UnitaryRep.exists_isDifferential`: the differential `dπ(iA)` exists for
  every `A ∈ 𝔤`; `CoreLean.WilsonLoop.UnitaryRep.differential` chooses it.
* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential.mem_skewAdjoint`: `dπ(iA)` is skew-adjoint.
* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential.Ad`: `dπ(i Ad_g A) = Ad_{π(g)} dπ(iA)`.
* `CoreLean.WilsonLoop.UnitaryRep.IsDifferential.norm_exp_sub_one_le`:
  `‖e^{dπ(iA)} - 1‖ ≤ ‖dπ(iA)‖`.
* `CoreLean.WilsonLoop.UnitaryRep.exists_pos_forall_norm_apply_expU_sub_one_lt`: the continuity
  of `π` at `1`, read through the exponential.
* `CoreLean.WilsonLoop.UnitaryRep.bddAbove_repConstSet`: the set whose supremum is `c_π` is
  bounded, so that `c_π` is the least upper bound of the `‖dπ(X)‖`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_le_repConst_mul`: `‖dπ(iA)‖ ≤ c_π ‖A‖`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_apply_expU_sub_one_le`,
  `Irrep.norm_toHom_expU_sub_one_le`: `‖π(e^{iA}) - 1‖ ≤ c_π ‖A‖` for `A ∈ 𝔤`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_apply`, `Irrep.norm_toHom`: `‖π(g)‖ = 1`.
* `CoreLean.WilsonLoop.UnitaryRep.norm_apply_conj_sub_one`, `Irrep.norm_toHom_conj_sub_one`:
  `‖π(gWg⁻¹) - 1‖ = ‖π(W) - 1‖`.
* `CoreLean.WilsonLoop.Irrep.norm_character_sub_one_le`: `|χ(W) - 1| ≤ ‖π(W) - 1‖`.

## Implementation notes

[WL] takes for granted that `c_π` is a finite number defined by the differential.  Two facts
of Lie theory are behind this.

* The differential exists: the continuous one-parameter subgroup `t ↦ π(e^{itA})` of
  `U(n)` is `t ↦ e^{tD}` (Hall, *Lie Groups, Lie Algebras, and Representations*,
  Theorem 2.14).  This is `exists_eq_exp_smul_of_continuous_of_map_add`, proved in
  `ForMathlib/Analysis/Normed/Algebra/OneParameterGroup.lean` for any Banach algebra.
  Upstream's `LieGroupExponential` library has it as the literature axiom
  `exists_isDifferential` (`Literature/ContinuousRepresentation.lean`, for orthogonal actions of
  closed subgroups of `GL(n, ℝ)`); that axiom is not used here.
* The differentials of the unit vectors of `𝔤` are bounded.  The usual argument is that
  `iA ↦ dπ(iA)` is linear on the finite-dimensional space `Lie G` (Hall, Theorem 3.28).  The
  proof here needs neither linearity nor compactness, only the continuity of `π` at `1`: if
  `‖π(g) - 1‖ < 2` for `g = e^X ∈ G` with `‖X‖ < δ`, then the skew-adjoint generator `D` of
  `t ↦ π(e^{itA}) = e^{tD}`, `‖A‖ ≤ 1`, satisfies `‖e^{tD} - 1‖ < 2` for `0 < t < δ`, hence
  `‖D‖ ≤ π/δ` (`norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt`): the spectrum of `tD`
  would otherwise reach `±iπ`, where `e^{tD}` has the eigenvalue `-1`.  Hence `c_π ≤ π/δ`, and
  the statements about `c_π` hold for every gauge group, compact or not.
* The linearity of `A ↦ dπ(iA)` itself is proved in `GaugeGroup/ComplexRepresentation.lean`
  (`UnitaryRep.IsDifferential.add`, by the Lie product formula; `UnitaryRep.differentialₗ` on
  `𝔤`).
-/

@[expose] public section

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace UnitaryRep

/-! ### The differential and the constant `c_π` -/

/-- `D` is the differential `dπ(iA)` of the representation `π` at `iA ∈ Lie G`, for `A ∈ 𝔤`:
`π(e^{itA}) = e^{tD}` for all real `t` ([WL] `eq:representation-constant`). -/
def IsDifferential (π : UnitaryRep G n) (A : Mat) (D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (t : ℝ) (h : expU ((I * t) • A) ∈ G.carrier),
    (π ⟨expU ((I * t) • A), h⟩ : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp (t • D)

/-- The set `{‖dπ(iA)‖ | A ∈ 𝔤, ‖A‖ ≤ 1}` of the norms whose supremum is `c_π`
([WL] `eq:representation-constant`). -/
def repConstSet (π : UnitaryRep G n) : Set ℝ :=
  {c | ∃ A ∈ G.lie, ‖A‖ ≤ 1 ∧ ∃ D, π.IsDifferential A D ∧ c = ‖D‖}

/-- The constant `c_π = sup { ‖dπ(X)‖ : X ∈ Lie G, ‖X‖ ≤ 1 }` of a representation, with the
operator norms ([WL] `eq:representation-constant`); here `X = iA` with `A ∈ 𝔤`. -/
def repConst (π : UnitaryRep G n) : ℝ :=
  sSup π.repConstSet

/-! ### The representation as a homomorphism to the invertible matrices -/

/-- The representation `g ↦ π(g)` as a homomorphism to the invertible matrices `GL(n, ℂ)`, so
that the conjugation `M ↦ π(g) M π(g)⁻¹` is the adjoint action `CoreLean.Ad (π.toGL g)`. -/
def toGL (π : UnitaryRep G n) : G.carrier →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Unitary.toUnits.comp π.toMonoidHom

@[simp]
theorem coe_toGL (π : UnitaryRep G n) (g : G.carrier) :
    (π.toGL g : Matrix (Fin n) (Fin n) ℂ) = π g :=
  rfl

/-- `Ad_{π(g)} M = π(g) M π(g⁻¹)`. -/
theorem Ad_toGL (π : UnitaryRep G n) (g : G.carrier) (M : Matrix (Fin n) (Fin n) ℂ) :
    Ad (π.toGL g) M =
      (π g : Matrix (Fin n) (Fin n) ℂ) * M * (π g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
  simp [Ad, ← map_inv]

/-! ### The differential -/

/-- The differential `dπ(iA)` at `A ∈ 𝔤` is unique. -/
theorem IsDifferential.unique {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D D' : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D)
    (h' : π.IsDifferential A D') : D = D' := by
  refine eq_of_forall_exp_smul_eq fun t ↦ ?_
  rw [← h t (hA.2 t), ← h' t (hA.2 t)]

/-- `dπ(0) = 0`. -/
theorem isDifferential_zero (π : UnitaryRep G n) : π.IsDifferential 0 0 := by
  intro t h
  have h1 : (⟨expU ((I * t) • (0 : Mat)), h⟩ : G.carrier) = 1 := Subtype.ext (by simp)
  rw [h1]
  simp

/-- `X ↦ π(e^X)` is continuous on the set of the matrices `X` with `e^X ∈ G`. -/
theorem continuous_apply_expU (π : UnitaryRep G n) :
    Continuous fun X : {X : Mat // expU X ∈ G.carrier} ↦
      (π ⟨expU X, X.2⟩ : Matrix (Fin n) (Fin n) ℂ) :=
  π.continuous_toMatrix.comp <| (continuous_expU.comp continuous_subtype_val).subtype_mk _

/-- `D = dπ(iA)` if and only if `π(e^{itA}) = e^{tD}` along the one-parameter subgroup
`GaugeGroup.oneParam` of `A`. -/
theorem isDifferential_iff {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin n) (Fin n) ℂ} :
    π.IsDifferential A D ↔
      ∀ t : ℝ, (π (G.oneParam hA t) : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp (t • D) :=
  ⟨fun h t ↦ h t (hA.2 t), fun h t _ ↦ h t⟩

/-- The differential `dπ(iA)` exists for every `A ∈ 𝔤`: the continuous one-parameter subgroup
`t ↦ π(e^{itA})` of the unitary group is `t ↦ e^{tD}` for a matrix `D` (Hall, Theorem 2.14,
here `exists_eq_exp_smul_of_continuous_of_map_add`).  [WL] takes it for granted in
`eq:representation-constant`. -/
theorem exists_isDifferential (π : UnitaryRep G n) {A : Mat} (hA : A ∈ G.lie) :
    ∃ D, π.IsDifferential A D := by
  obtain ⟨D, hD⟩ := exists_eq_exp_smul_of_continuous_of_map_add
    (φ := fun t ↦ (π (G.oneParam hA t) : Matrix (Fin n) (Fin n) ℂ))
    (π.continuous_toMatrix.comp (G.continuous_oneParam hA))
    (by simp only [GaugeGroup.oneParam_zero, map_one, OneMemClass.coe_one])
    (fun s t ↦ by simp only [GaugeGroup.oneParam_add, map_mul, MulMemClass.coe_mul])
  exact ⟨D, (isDifferential_iff hA).2 hD⟩

/-- The differential `dπ(iA)` of `π` at `iA ∈ Lie G`, `A ∈ 𝔤` ([WL] `eq:representation-constant`):
the unique matrix with `π(e^{itA}) = e^{t dπ(iA)}` for all real `t`. -/
def differential (π : UnitaryRep G n) {A : Mat} (hA : A ∈ G.lie) : Matrix (Fin n) (Fin n) ℂ :=
  (π.exists_isDifferential hA).choose

theorem isDifferential_differential (π : UnitaryRep G n) {A : Mat} (hA : A ∈ G.lie) :
    π.IsDifferential A (π.differential hA) :=
  (π.exists_isDifferential hA).choose_spec

/-- A differential is `UnitaryRep.differential`. -/
theorem IsDifferential.eq_differential {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D) : D = π.differential hA :=
  h.unique hA (π.isDifferential_differential hA)

/-- `dπ(i r A) = r dπ(iA)` for real `r`. -/
theorem IsDifferential.smul {π : UnitaryRep G n} {A : Mat} {D : Matrix (Fin n) (Fin n) ℂ}
    (h : π.IsDifferential A D) (r : ℝ) : π.IsDifferential ((r : ℂ) • A) (r • D) := by
  intro t ht
  have e : expU ((I * t) • ((r : ℂ) • A)) = expU ((I * ((t * r : ℝ) : ℂ)) • A) := by
    rw [smul_smul]
    congr 2
    push_cast
    ring
  have ht' : expU ((I * ((t * r : ℝ) : ℂ)) • A) ∈ G.carrier := e ▸ ht
  have he : (⟨_, ht⟩ : G.carrier) = ⟨_, ht'⟩ := Subtype.ext e
  rw [he, h _ ht', smul_smul]

/-- The values `π(e^{itA}) = e^{tD}` of a differential are unitary. -/
theorem IsDifferential.exp_mem_unitary {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D) (t : ℝ) :
    NormedSpace.exp (t • D) ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := by
  rw [← h t (hA.2 t)]
  exact (π _).2

/-- **`‖e^{dπ(iA)} - 1‖ ≤ ‖dπ(iA)‖`**: `e^{dπ(iA)} = π(e^{iA})` is the end point of the unitary
one-parameter group `t ↦ e^{t dπ(iA)}`, which moves at speed `‖dπ(iA)‖`. -/
theorem IsDifferential.norm_exp_sub_one_le {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D) :
    ‖NormedSpace.exp D - 1‖ ≤ ‖D‖ :=
  norm_exp_sub_one_le_of_forall_mem_unitary fun t _ ↦ h.exp_mem_unitary hA t

/-- **A differential is skew-adjoint**: `dπ(iA)`, the generator of the unitary one-parameter group
`t ↦ π(e^{itA}) = e^{t dπ(iA)}`, lies in the Lie algebra of the unitary group (the conventions of
[WL] `app:conventions`: `π_*(A) = -i dπ(iA)` is Hermitian). -/
theorem IsDifferential.mem_skewAdjoint {π : UnitaryRep G n} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin n) (Fin n) ℂ} (h : π.IsDifferential A D) :
    D ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℂ) :=
  mem_skewAdjoint_of_forall_exp_smul_mem_unitary (h.exp_mem_unitary hA)

/-- **The differential is equivariant**: if `D = dπ(iA)`, then `dπ(i Ad_g A) = Ad_{π(g)} D`, that
is `π(g) D π(g)⁻¹` (`UnitaryRep.Ad_toGL`), for `g ∈ G` ([WL] uses
`π_*(gXg⁻¹) = π(g)π_*(X)π(g)⁻¹` in the proofs of `lem:lasso` and of `eq:casimir-number`), since
`π(g e^{itA} g⁻¹) = π(g) e^{tD} π(g)⁻¹ = e^{t π(g) D π(g)⁻¹}`. -/
theorem IsDifferential.Ad {π : UnitaryRep G n} {A : Mat} {D : Matrix (Fin n) (Fin n) ℂ}
    (h : π.IsDifferential A D) (g : G.carrier) :
    π.IsDifferential (Ad g A) (Ad (π.toGL g) D) := by
  intro t ht
  have e : expU ((I * t) • CoreLean.Ad g A) = g * expU ((I * t) • A) * (g⁻¹ : G.carrier) := by
    rw [Subgroup.coe_inv, expU_conj, Ad_smul]
  have h₀ : expU ((I * t) • A) ∈ G.carrier := by
    simpa [e, mul_assoc] using G.carrier.mul_mem (G.carrier.mul_mem (g⁻¹).2 ht) g.2
  have he : (⟨_, ht⟩ : G.carrier) = g * ⟨_, h₀⟩ * g⁻¹ := Subtype.ext e
  have hs : t • CoreLean.Ad (π.toGL g) D = CoreLean.Ad (π.toGL g) (t • D) := by
    simpa only [Complex.coe_smul] using (Ad_smul (π.toGL g) (t : ℂ) D).symm
  rw [he, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, h t h₀, ← Ad_toGL, hs]
  exact (Matrix.exp_units_conj (π.toGL g) (t • D)).symm

/-! ### The constant `c_π` -/

variable (π : UnitaryRep G n)

/-- `c_π ≥ 0`. -/
theorem repConst_nonneg : 0 ≤ π.repConst :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, hc⟩ ↦ hc ▸ norm_nonneg _

/-- The continuity of `π` at `1`, read through the exponential: for `ε > 0` there is `δ > 0`
with `‖π(e^X) - 1‖ < ε` whenever `e^X ∈ G` and `‖X‖ < δ`. -/
theorem exists_pos_forall_norm_apply_expU_sub_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (X : Mat) (hX : expU X ∈ G.carrier), ‖X‖ < δ →
      ‖(π ⟨expU X, hX⟩ : Matrix (Fin n) (Fin n) ℂ) - 1‖ < ε := by
  obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 π.continuous_apply_expU ⟨0, by simp⟩ ε hε
  refine ⟨δ, hδ, fun X hX hXδ ↦ ?_⟩
  have h := hc ⟨X, hX⟩ (by rwa [Subtype.dist_eq, dist_zero_right])
  have h1 : (⟨expU (0 : Mat), by simp⟩ : G.carrier) = 1 := Subtype.ext expU_zero
  rwa [dist_eq_norm, h1, map_one, OneMemClass.coe_one] at h

/-- The set whose supremum is `c_π` is bounded ([WL] takes it for granted in
`eq:representation-constant`).  The usual argument (Hall, Theorem 3.28: `iA ↦ dπ(iA)` is linear
on the finite-dimensional `Lie G`) needs a closed group; the proof here uses only the continuity of
`π` at `1`.  If `‖π(e^X) - 1‖ < 2` for `e^X ∈ G` with `‖X‖ < δ`, then `‖dπ(iA)‖ ≤ π/δ` for
`‖A‖ ≤ 1`, by `norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt`. -/
theorem bddAbove_repConstSet : BddAbove π.repConstSet := by
  obtain ⟨δ, hδ, hc⟩ := π.exists_pos_forall_norm_apply_expU_sub_one_lt two_pos
  refine ⟨Real.pi / δ, ?_⟩
  rintro _ ⟨A, hA, hA1, D, hD, rfl⟩
  refine norm_le_pi_div_of_forall_norm_exp_smul_sub_one_lt (hD.mem_skewAdjoint hA) hδ
    fun t ht ↦ ?_
  rw [← hD t (hA.2 t)]
  refine hc _ (hA.2 t) ?_
  rw [norm_smul, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
  exact (mul_le_of_le_one_right ht.1.le hA1).trans_lt ht.2

variable {π}

/-- `‖dπ(iA)‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` ([WL] `eq:representation-constant`). -/
theorem norm_le_repConst_mul {A : Mat} (hA : A ∈ G.lie) {D : Matrix (Fin n) (Fin n) ℂ}
    (h : π.IsDifferential A D) : ‖D‖ ≤ π.repConst * ‖A‖ := by
  rcases eq_or_ne A 0 with rfl | hA0
  · rw [IsDifferential.unique hA h π.isDifferential_zero]
    simp
  have ha : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have h1 : ‖‖A‖⁻¹ • D‖ ≤ π.repConst := by
    refine le_csSup π.bddAbove_repConstSet
      ⟨((‖A‖⁻¹ : ℝ) : ℂ) • A, G.smul_mem_lie hA _, ?_, _, h.smul _, rfl⟩
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ ha.ne']
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm] at h1
  rwa [inv_mul_le_iff₀ ha, mul_comm] at h1

/-- `‖π(e^{iA}) - 1‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` (the conventions after `eq:average` in
`sec:coarse-loop` of [WL], from `eq:representation-constant`): `π(e^{iA}) = e^{dπ(iA)}`, and the
unitary one-parameter group `t ↦ e^{t dπ(iA)}` moves at speed `‖dπ(iA)‖`. -/
theorem norm_apply_expU_sub_one_le {A : Mat} (hA : A ∈ G.lie) :
    ‖(π ⟨expU (I • A), by simpa using hA.2 1⟩ : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
      π.repConst * ‖A‖ := by
  obtain ⟨D, hD⟩ := π.exists_isDifferential hA
  have e : (⟨expU (I • A), by simpa using hA.2 1⟩ : G.carrier) = ⟨_, hA.2 1⟩ :=
    Subtype.ext (by simp)
  rw [e, hD 1 (hA.2 1), one_smul]
  exact (hD.norm_exp_sub_one_le hA).trans (norm_le_repConst_mul hA hD)

/-! ### Norms -/

variable (π)

/-- **The matrices of a unitary representation have norm one** for the operator norm, in positive
dimension: the transports of [WL] `lem:word-norm` have norm one. -/
theorem norm_apply [NeZero n] (g : G.carrier) : ‖(π g : Matrix (Fin n) (Fin n) ℂ)‖ = 1 :=
  CStarRing.norm_coe_unitary (π g)

/-- `‖π(g W g⁻¹) - 1‖ = ‖π(W) - 1‖`: the operator norm is invariant under unitary
conjugation. -/
theorem norm_apply_conj_sub_one (g W : G.carrier) :
    ‖(π (g * W * g⁻¹) : Matrix (Fin n) (Fin n) ℂ) - 1‖ =
      ‖(π W : Matrix (Fin n) (Fin n) ℂ) - 1‖ := by
  set u := (π g : Matrix (Fin n) (Fin n) ℂ)
  have hu : u ∈ unitary _ := (π g).2
  have e : (π (g * W * g⁻¹) : Matrix (Fin n) (Fin n) ℂ) - 1 =
      u * ((π W : Matrix (Fin n) (Fin n) ℂ) - 1) * star u := by
    rw [map_mul, map_mul, map_inv, Submonoid.coe_mul, Submonoid.coe_mul, mul_sub, sub_mul,
      mul_one, Unitary.mul_star_self_of_mem hu, Matrix.UnitaryGroup.inv_val]
  rw [e, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

end UnitaryRep

/-! ### Irreducible representations -/

namespace Irrep

variable (π : Irrep G)

/-- The differentials of `π` are those of `π.toUnitaryRep`. -/
@[simp]
theorem isDifferential_toUnitaryRep {A : Mat} {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} :
    π.toUnitaryRep.IsDifferential A D ↔ π.IsDifferential A D :=
  Iff.rfl

@[simp]
theorem repConstSet_toUnitaryRep : π.toUnitaryRep.repConstSet = π.repConstSet :=
  rfl

/-- The constant `c_π` of [WL] `eq:representation-constant` is that of `π.toUnitaryRep`. -/
@[simp]
theorem repConst_toUnitaryRep : π.toUnitaryRep.repConst = π.repConst :=
  rfl

/-- The differential `dπ(iA)` at `A ∈ 𝔤` is unique (`UnitaryRep.IsDifferential.unique`). -/
theorem IsDifferential.unique {π : Irrep G} {A : Mat} (hA : A ∈ G.lie)
    {D D' : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D)
    (h' : π.IsDifferential A D') : D = D' :=
  UnitaryRep.IsDifferential.unique (π := π.toUnitaryRep) hA h h'

/-- `c_π ≥ 0`. -/
theorem repConst_nonneg : 0 ≤ π.repConst :=
  π.toUnitaryRep.repConst_nonneg

/-- The set whose supremum is `c_π` is bounded (`UnitaryRep.bddAbove_repConstSet`). -/
theorem bddAbove_repConstSet : BddAbove π.repConstSet :=
  π.toUnitaryRep.bddAbove_repConstSet

/-- `‖dπ(iA)‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` ([WL] `eq:representation-constant`;
`UnitaryRep.norm_le_repConst_mul`). -/
theorem norm_le_repConst_mul {π : Irrep G} {A : Mat} (hA : A ∈ G.lie)
    {D : Matrix (Fin π.dim) (Fin π.dim) ℂ} (h : π.IsDifferential A D) :
    ‖D‖ ≤ π.repConst * ‖A‖ :=
  UnitaryRep.norm_le_repConst_mul (π := π.toUnitaryRep) hA h

/-- `‖π(e^{iA}) - 1‖ ≤ c_π ‖A‖` for `A ∈ 𝔤` (`UnitaryRep.norm_apply_expU_sub_one_le`). -/
theorem norm_toHom_expU_sub_one_le {A : Mat} (hA : A ∈ G.lie) :
    ‖(π.toHom ⟨expU (I • A), by simpa using hA.2 1⟩ : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ ≤
      π.repConst * ‖A‖ :=
  π.toUnitaryRep.norm_apply_expU_sub_one_le hA

/-- **The matrices of a unitary representation have norm one** for the operator norm: the
transports of [WL] `lem:word-norm` have norm one. -/
theorem norm_toHom (g : G.carrier) : ‖(π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)‖ = 1 :=
  π.toUnitaryRep.norm_apply g

/-- `‖π(g W g⁻¹) - 1‖ = ‖π(W) - 1‖` (`UnitaryRep.norm_apply_conj_sub_one`). -/
theorem norm_toHom_conj_sub_one (g W : G.carrier) :
    ‖(π.toHom (g * W * g⁻¹) : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ =
      ‖(π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ :=
  π.toUnitaryRep.norm_apply_conj_sub_one g W

/-- `|χ(W) - 1| ≤ ‖π(W) - 1‖`: the normalised trace of a matrix is at most its operator norm
(proof of [WL] `lem:flat-holonomy`). -/
theorem norm_character_sub_one_le (W : G.carrier) :
    ‖π.character W - 1‖ ≤ ‖(π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1‖ := by
  have hd : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  have e : π.character W - 1 = ntr ((π.toHom W : Matrix (Fin π.dim) (Fin π.dim) ℂ) - 1) := by
    simp [character, ntr, Matrix.trace_sub, mul_sub, inv_mul_cancel₀ hd]
  rw [e]
  exact (norm_ntr_le_hs π.dim_pos _).trans (hs_le_opNorm π.dim_pos _)

end Irrep

end WilsonLoop

end CoreLean
