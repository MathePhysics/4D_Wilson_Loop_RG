module

public import CoreLean.WilsonLoop.Core.ConeAveragesCongr
public import CoreLean.WilsonLoop.Core.FaceSpread
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.RelativeAverageLevels
public import CoreLean.RetainedUnitPairs
public import CoreLean.UnitLatticeIVUnit

/-!
# The lift of a datum on one bond to the face between its blocks

Let `c = (y, y + L e_μ)`, `L = 2h + 1`, be a bond of a block lattice and `V` a configuration of
the fine lattice.  The construction of `I_c` in `def:chain-fields` (Core) lifts a matrix `Z`
given at `c` to the form `𝓛⁰Z` which is `L Ad_{V(y, x)}⁻¹ Z` on the bonds `(x, x + e_μ)` of the
face, those which join the blocks `B(c_-)` and `B(c_+)`, and `0` elsewhere, and corrects it by the
inverse of `Q^{pl}(V)𝓛⁰`, an endomorphism of the matrices near the identity:
`𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹`.

A form carried by the face has no bond inside a block, so that the linear parts `Λ(V)` of the site
factors at `c_-` and `c_+` vanish on it; hence `Q(V)` and `Q^{pl}(V)` agree on it
(`two_linear_parts`), and `Q(V)𝓛Z = Z`.

## Main definitions

* `CoreLean.RelativeAverage.CarriedByFace`: the forms which vanish off the bonds of the face.
* `CoreLean.RelativeAverage.faceLift₀`, `CoreLean.RelativeAverage.faceMean`,
  `CoreLean.RelativeAverage.faceLift`: the maps `𝓛⁰`, `Q^{pl}𝓛⁰` and `𝓛`.
* `CoreLean.RelativeAverage.IsTransCovariantAt`: the transports of a block are covariant under a
  gauge transformation, which may be complex.

## Main statements

* `CoreLean.RelativeAverage.Lam_eq_zero_of_forall_bm`: `Λ(V)(y)` reads a form on the bonds of the
  block of `y` only.
* `CoreLean.RelativeAverage.CarriedByFace.TsumL_eq`: the line sums of a form carried by the
  face: each of the `L⁴` lines crosses the face once.
* `CoreLean.RelativeAverage.faceMean_oneC`: `Q^{pl}(1)𝓛⁰ = 1`.
* `CoreLean.MultiscaleAverages.spreadStep_single`: at `V = 1` the map `𝓛⁰` is the spread step of
  `Core/FaceSpread.lean` on one bond.
* `CoreLean.RelativeAverage.Qlin_faceLift`: `Q(V)𝓛Z = Z` where `Q^{pl}(V)𝓛⁰` is invertible.
* `CoreLean.RelativeAverage.faceLift_gauge`: `𝓛` is covariant under the gauge transformations for
  which the transports are; `CoreLean.RelativeAverage.faceLift_gauge_of_meanDomainAt`: in
  particular under those with unitary values, on the domain of the mean.
* `CoreLean.RelativeAverage.isTransCovariantAt_of_norm_Ad_le`: the transports are covariant under
  the complex gauge transformations with `‖Ad_{u(y)} X‖ ≤ 2‖X‖`, at small relative exponents.
* `CoreLean.RelativeAverage.exists_norm_faceMean_sub_le`: `Q^{pl}(V)𝓛⁰` is within `1/2` of the
  identity for `V = e^{iA'}U` with `U` unitary, with small plaquettes on the two blocks, and `A'`
  a small form of matrices.
* `CoreLean.RelativeAverage.norm_inverse_faceMean_le_of_norm_sub_le`: then its inverse has norm at
  most `2`.
* `CoreLean.RelativeAverage.exists_Qlin_faceLift_eq`: **`Q(V)𝓛Z = Z`** for such a field.

## Implementation notes

* The inverse is `Ring.inverse` of the ring of endomorphisms, `0` where `Q^{pl}(V)𝓛⁰` is not
  invertible, so that `𝓛` is defined for all fields.
* Near the trivial field the estimate is upstream's (`RetainedUnit.LQt_lipschitz`); a field with
  small plaquettes is brought there by the axial gauge of the two blocks (`reduce_box_supp`), under
  which `Q^{pl}(V)𝓛⁰` is covariant (`faceMean_gauge_of_meanDomainAt`).
* The fields `e^{iA'}U` are those at which `prop:relative-average` forms the averages; `A' = 0` is
  the case of a unitary field.

## References

* Core, `def:chain-fields`, `def:relative-average`, `prop:relative-average`(i), (iii), (v).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace RelativeAverage

open LatticePaths BlockPaths AxialReference RegularAverages AverageHolo AxialRegular RetainedUnit

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero n] {y : Site n} {μ : Fin 4} {h : ℕ}

/-! ### Forms carried by the face between two blocks -/

/-- **The forms carried by the face** between the blocks of `c = (y, y + (2h + 1)e_μ)`: those which
vanish off the bonds `(x, x + e_μ)` with `x ∈ B(c_-)` and `x + e_μ ∈ B(c_+)`. -/
def CarriedByFace (y : Site n) (μ : Fin 4) (h : ℕ) (B : Form1 N n) : Prop :=
  ∀ ν z, B ν z ≠ 0 → ν = μ ∧ Bm y h z ∧ Bp y h μ (z + unit n μ)

/-- A form carried by the face vanishes on the bonds inside `B(c_-)`. -/
theorem CarriedByFace.eq_zero_of_bm {B : Form1 N n} (hB : CarriedByFace y μ h B) {ν : Fin 4}
    {z : Site n} (hz : Bm y h (z + unit n ν)) : B ν z = 0 := by
  by_contra h0
  obtain ⟨rfl, -, hp⟩ := hB ν z h0
  exact disj hz hp

/-- A form carried by the face vanishes on the bonds which start in `B(c_+)`. -/
theorem CarriedByFace.eq_zero_of_bp {B : Form1 N n} (hB : CarriedByFace y μ h B) {ν : Fin 4}
    {z : Site n} (hz : Bp y h μ z) : B ν z = 0 := by
  by_contra h0
  exact disj (hB ν z h0).2.1 hz

/-- **`Λ(V)(y)` reads a form on the bonds of the block of `y` only** (Core,
`prop:relative-average`(i), `eq:site-factor`): the
transports of `e^{itB}V` from `y` are those of `V` for a form `B` which vanishes there
(`trans_local`), so that the site factor is `1` along the line `tB`. -/
theorem Lam_eq_zero_of_forall_bm (hn : 4 * h + 2 ≤ n) (V : Config N n) {B : Form1 N n}
    (hB : ∀ ν z, Bm y h z → Bm y h (z + unit n ν) → B ν z = 0) : Lam V y h B = 0 := by
  set f : Form1 N n → Mat :=
    fun B ↦ (1 / Complex.I : ℂ) • LogM ((siteFactor V B y h : GLN) : Mat) with hf
  change fderiv ℂ f 0 B = 0
  by_cases hd : DifferentiableAt ℂ f 0
  · have hc : f ∘ (fun t : ℂ ↦ t • B) = fun _ ↦ f 0 := by
      funext t
      simp only [hf, Function.comp_apply]
      rw [siteFactor_local hn (V' := V) (B' := 0) fun ν z hz hz' ↦ ⟨rfl, by simp [hB ν z hz hz']⟩]
    have hl : HasDerivAt (fun t : ℂ ↦ t • B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const B
    have h1 := HasFDerivAt.comp_hasDerivAt (0 : ℂ) (f := fun t : ℂ ↦ t • B)
      (by simpa using hd.hasFDerivAt) hl
    rw [hc] at h1
    exact h1.unique (hasDerivAt_const _ _)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- The linear part of the site factor at `c_-` vanishes on the forms carried by the face. -/
theorem CarriedByFace.Lam_eq_zero (hn : 4 * h + 2 ≤ n) (V : Config N n) {B : Form1 N n}
    (hB : CarriedByFace y μ h B) : Lam V y h B = 0 :=
  Lam_eq_zero_of_forall_bm hn V fun _ _ _ hz' ↦ hB.eq_zero_of_bm hz'

/-- The linear part of the site factor at `c_+` vanishes on the forms carried by the face. -/
theorem CarriedByFace.Lam_cPlus_eq_zero (hn : 4 * h + 2 ≤ n) (V : Config N n) {B : Form1 N n}
    (hB : CarriedByFace y μ h B) : Lam V (cPlus y μ h) h B = 0 :=
  Lam_eq_zero_of_forall_bm hn V fun _ _ hz _ ↦ hB.eq_zero_of_bp (bp_of_bm_plus hn hz)

/-- **`Q = Q^{pl}` on the forms carried by the face** (Core, `prop:relative-average`(iii)). -/
theorem CarriedByFace.Qlin_eq_Qpl (hn : 4 * h + 2 ≤ n) {V : Config N n} (hg : GoodAt V y h)
    (hg' : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h) {B : Form1 N n}
    (hB : CarriedByFace y μ h B) : Qlin V y μ h B = Qpl V y μ h B := by
  rw [two_linear_parts hg hg' hl, _root_.sub_apply, _root_.smul_apply, _root_.sub_apply,
    ContinuousLinearMap.comp_apply, hB.Lam_eq_zero hn, hB.Lam_cPlus_eq_zero hn, map_zero,
    sub_zero, smul_zero, sub_zero]

/-! ### The line sums of a form carried by the face -/

/-- The last point of the block `B(c_-)` on the line through `x` in the direction `μ`. -/
def crossPt (μ : Fin 4) (x : Pts h) : Pts h :=
  Function.update x μ ⟨2 * h, by omega⟩

omit [NeZero n] in
theorem offP_crossPt (μ : Fin 4) (x : Pts h) :
    offP h (crossPt μ x) = Function.update (offP h x) μ h := by
  funext σ
  by_cases hσ : σ = μ
  · subst hσ
    simp only [offP, crossPt, Function.update_self]
    omega
  · simp [offP, crossPt, hσ]

/-- **Each line crosses the face once** (Core, `prop:relative-average`(v)): for a form `B` carried
by the face, `TsumL B` is the mean over the `L⁴` points `x` of the block of the values of `B` at the
bond where the line `[x, x + L e_μ]` crosses the face (`TsumL_eq_of_forall_eq_zero`). -/
theorem CarriedByFace.TsumL_eq (hn : 4 * h + 2 ≤ n) {B : Form1 N n} (hB : CarriedByFace y μ h B) :
    TsumL y μ h B =
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h, B μ (ofs y (offP h (crossPt μ x))) := by
  simp only [offP_crossPt]
  refine TsumL_eq_of_forall_eq_zero fun x i hi hne ↦ ?_
  have hx := (x μ).isLt
  have hin := offP_inM h x
  rw [← natCast_zsmul, ← ofs_add_single]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hB.eq_zero_of_bm ?_
    rw [← one_zsmul (unit n μ), ← ofs_add_single]
    refine bm_ofs hn fun σ ↦ ?_
    have := hin σ
    by_cases hσ : σ = μ
    · subst hσ
      simp only [offP, Pi.add_apply, Pi.single_eq_same] at this ⊢
      omega
    · simpa [Pi.single_eq_of_ne hσ] using this
  · refine hB.eq_zero_of_bp (bp_ofs hn fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩)
    · simpa [Pi.single_eq_of_ne hσ] using hin σ
    · subst hσ
      simp only [offP, Pi.add_apply, Pi.single_eq_same]
      omega

/-- **`L Q^{pl}(1)` is the line sum on the forms carried by the face** (Core,
`prop:relative-average`(v)). -/
theorem CarriedByFace.Qpl_oneC (hn : 4 * h + 2 ≤ n) {B : Form1 N n} (hB : CarriedByFace y μ h B) :
    ((2 * h + 1 : ℕ) : ℂ) • Qpl (oneC (N := N)) y μ h B = TsumL y μ h B := by
  rw [← hB.Qlin_eq_Qpl hn (goodAt_oneC _ _) (goodAt_oneC _ _) (loopsGood_oneC _ _ _),
    ← Qlin_oneC, _root_.smul_apply]

/-! ### The lift -/

/-- **The lift `𝓛⁰`** of a datum on the bond `c = (y, y + L e_μ)`, `L = 2h + 1` (Core,
`def:chain-fields`): `𝓛⁰Z` is `L Ad_{V(y, x)}⁻¹ Z` on the bonds `(x, x + e_μ)` of the face between
the two blocks of `c`, `x ∈ B(y)`, and `0` elsewhere. -/
def faceLift₀ (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →ₗ[ℂ] Form1 N n :=
  ∑ x : Pts h with offP h x μ = h, ((2 * h + 1 : ℕ) : ℂ) •
    (Form1.single (μ, ofs y (offP h x))).toLinearMap ∘ₗ (AdL (trans V y h x)⁻¹).toLinearMap

/-- **`Q^{pl}(V)𝓛⁰`** on one face, an endomorphism of the matrices. -/
def faceMean (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Module.End ℂ Mat :=
  (Qpl V y μ h).toLinearMap ∘ₗ faceLift₀ V y μ h

/-- **The lift `𝓛 = 𝓛⁰(Q^{pl}𝓛⁰)⁻¹`** of a datum on the bond `c = (y, y + L e_μ)` (Core,
`def:chain-fields`), with the inverse `0` where `Q^{pl}(V)𝓛⁰` is not invertible. -/
def faceLift (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) : Mat →ₗ[ℂ] Form1 N n :=
  faceLift₀ V y μ h ∘ₗ Ring.inverse (faceMean V y μ h)

omit [NeZero n] in
/-- The values of `𝓛⁰Z`: at most one term of the sum is not `0` (`faceLift₀_apply_ofs`). -/
theorem faceLift₀_apply (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (Z : Mat) (ν : Fin 4)
    (z : Site n) : faceLift₀ V y μ h Z ν z = ∑ x : Pts h with offP h x μ = h,
      if (ν, z) = (μ, ofs y (offP h x)) then
        ((2 * h + 1 : ℕ) : ℂ) • Ad (trans V y h x)⁻¹ Z else 0 := by
  simp only [faceLift₀, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, AdL_apply,
    Pi.smul_apply, Form1.single_apply]
  split_ifs <;> simp

/-- The points of a block of side `2h + 1 ≤ n` are determined by their sites. -/
theorem injective_ofs_offP (hn : 2 * h + 1 ≤ n) (y : Site n) :
    Function.Injective fun x : Pts h ↦ ofs y (offP h x) := fun x x' e ↦ by
  have e' := ofs_inj_lt y e fun σ ↦ by
    have h1 := offP_inM h x σ
    have h2 := offP_inM h x' σ
    rw [abs_lt]
    constructor <;> omega
  funext σ
  have := congrFun e' σ
  simp only [offP] at this
  ext
  omega

/-- The value of `𝓛⁰Z` at the bonds of the face. -/
theorem faceLift₀_apply_ofs (hn : 2 * h + 1 ≤ n) (V : Config N n) (y : Site n) (Z : Mat)
    {x : Pts h} (hx : offP h x μ = h) : faceLift₀ V y μ h Z μ (ofs y (offP h x)) =
      ((2 * h + 1 : ℕ) : ℂ) • Ad (trans V y h x)⁻¹ Z := by
  rw [faceLift₀_apply, Finset.sum_eq_single_of_mem x (by simpa using hx)]
  · simp
  · intro x' _ hne
    rw [ite_eq_right]
    exact fun e ↦ hne (injective_ofs_offP hn y (Prod.mk.inj e).2.symm)

omit [NeZero n] in
/-- `𝓛⁰Z` vanishes off the bonds `(x, x + e_μ)`, `x` in the last layer of the block. -/
theorem exists_of_faceLift₀_apply_ne_zero {V : Config N n} {Z : Mat} {ν : Fin 4} {z : Site n}
    (hz : faceLift₀ V y μ h Z ν z ≠ 0) :
    ∃ x : Pts h, offP h x μ = h ∧ ν = μ ∧ z = ofs y (offP h x) := by
  rw [faceLift₀_apply] at hz
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  exact ⟨x, by simpa using hx, Prod.mk.inj (by_contra fun e ↦ hne (ite_eq_right e))⟩

/-- `𝓛⁰Z` is carried by the face. -/
theorem carriedByFace_faceLift₀ (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4)
    (Z : Mat) : CarriedByFace y μ h (faceLift₀ V y μ h Z) := fun ν z hz ↦ by
  obtain ⟨x, hx, rfl, rfl⟩ := exists_of_faceLift₀_apply_ne_zero hz
  have hin := offP_inM h x
  refine ⟨rfl, bm_ofs hn hin, ?_⟩
  rw [← one_zsmul (unit n _), ← ofs_add_single]
  refine bp_ofs hn fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · simpa [Pi.single_eq_of_ne hσ] using hin σ
  · subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega

/-- `𝓛Z` is carried by the face. -/
theorem carriedByFace_faceLift (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4)
    (Z : Mat) : CarriedByFace y μ h (faceLift V y μ h Z) :=
  carriedByFace_faceLift₀ hn V y μ _

/-- The linear part of the site factor at `c_-` vanishes on the lift. -/
theorem Lam_faceLift (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4) (Z : Mat) :
    Lam V y h (faceLift V y μ h Z) = 0 :=
  (carriedByFace_faceLift hn V y μ Z).Lam_eq_zero hn V

/-- The linear part of the site factor at `c_+` vanishes on the lift. -/
theorem Lam_cPlus_faceLift (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4)
    (Z : Mat) : Lam V (cPlus y μ h) h (faceLift V y μ h Z) = 0 :=
  (carriedByFace_faceLift hn V y μ Z).Lam_cPlus_eq_zero hn V

/-- **`Q(V)𝓛Z = Z`** (Core, `def:chain-fields`), where `Q^{pl}(V)𝓛⁰` is invertible. -/
theorem Qlin_faceLift {V : Config N n} (hn : 4 * h + 2 ≤ n) (hg : GoodAt V y h)
    (hg' : GoodAt V (cPlus y μ h) h) (hl : LoopsGood V y μ h) (hu : IsUnit (faceMean V y μ h))
    (Z : Mat) : Qlin V y μ h (faceLift V y μ h Z) = Z := by
  rw [(carriedByFace_faceLift hn V y μ Z).Qlin_eq_Qpl hn hg hg' hl]
  change (faceMean V y μ h * Ring.inverse (faceMean V y μ h)) Z = Z
  rw [Ring.mul_inverse_cancel _ hu, one_apply_eq_self]

/-! ### Locality and covariance -/

/-- `Q^{pl}(V)𝓛⁰` reads `V` on the bonds of the two blocks only. -/
theorem faceMean_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) : faceMean V y μ h = faceMean V' y μ h := by
  have ht : trans V y h = trans V' y h :=
    funext (trans_local hn fun ν z hz hz' ↦ hVV ν z ⟨.inl hz, .inl hz'⟩)
  have hQ : Qpl V y μ h = Qpl V' y μ h := Qt_local hn hVV
  simp only [faceMean, faceLift₀, ht, hQ]

/-- `𝓛` reads `V` on the bonds of the two blocks only. -/
theorem faceLift_congr (hn : 4 * h + 2 ≤ n) {V V' : Config N n}
    (hVV : ∀ ν z, BoxBond y h μ ν z → V ν z = V' ν z) : faceLift V y μ h = faceLift V' y μ h := by
  have ht : trans V y h = trans V' y h :=
    funext (trans_local hn fun ν z hz hz' ↦ hVV ν z ⟨.inl hz, .inl hz'⟩)
  simp only [faceLift, faceMean_congr hn hVV, faceLift₀, ht]

section Gauge

/-- **The transports of the block of `y` are covariant** under the gauge transformation `u`:
`𝐕^u(y, x) = u(y) 𝐕(y, x) u(x)⁻¹` for every point `x` of the block.  The mean transports have this
where the relative exponents lie in the domain of the mean and `u(y)` is unitary
(`isTransCovariantAt_of_meanDomainAt`), and for `u(y)` near the unitary matrices at small exponents
(`isTransCovariantAt_of_norm_Ad_le`; Core, `prop:relative-average`(ii), `lem:group-mean`). -/
def IsTransCovariantAt (V : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (y : Site n)
    (h : ℕ) : Prop :=
  ∀ x, trans (V.gauge u) y h x = u y * trans V y h x * (u (ofs y (offP h x)))⁻¹

/-- The transports are covariant under the gauge transformations which are unitary at `y`, where
they lie in the domain of the mean (`trans_gauge_of_meanDomainAt`). -/
theorem isTransCovariantAt_of_meanDomainAt {V : Config N n}
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ρ : ℝ}
    (hu : ((u y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈
      unitaryGroup (Fin N) ℂ)
    (hρ : ρ ≤ 1 / 1024) (hV : ∀ x, MeanDomainAt V y h x ρ) : IsTransCovariantAt V u y h :=
  fun x ↦ trans_gauge_of_meanDomainAt hu hρ (hV x)

/-- **The transports are covariant under a complex gauge transformation** (Core,
`prop:relative-average`(ii)), if the relative exponents are small and `Ad_{u(y)}` at most doubles
the norm, as it does for `u(y)` near the unitary matrices (upstream's `trans_gauge`). -/
theorem isTransCovariantAt_of_norm_Ad_le {V : Config N n}
    {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ X : Mat, ‖Ad (u y) X‖ ≤ 2 * ‖X‖)
    (hV : ∀ x i, ‖expsG V y h x i‖ ≤ 1 / 1024) : IsTransCovariantAt V u y h :=
  fun x ↦ trans_gauge V u y h x hu (hV x)

section Covariant

variable {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  (hu : IsTransCovariantAt V u y h)
include hu

omit [NeZero n] in
/-- `𝓛⁰` is covariant under the gauge transformations for which the transports of the block are. -/
theorem faceLift₀_gauge (Z : Mat) :
    faceLift₀ (V.gauge u) y μ h (Ad (u y) Z) = AdF u (faceLift₀ V y μ h Z) := by
  funext ν z
  change _ = AdL (u z) _
  simp only [faceLift₀_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  split_ifs with hz
  · rw [(Prod.mk.inj hz).2, map_smul, AdL_apply, hu x, ← Ad_mul, ← Ad_mul,
      _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_right]
  · exact (map_zero (AdL (u z))).symm

/-- **`Q^{pl}(V)𝓛⁰` is covariant** under the gauge transformations for which the transports of the
block are. -/
theorem faceMean_gauge (hn : 4 * h + 2 ≤ n) (Z : Mat) :
    faceMean (V.gauge u) y μ h (Ad (u y) Z) = Ad (u y) (faceMean V y μ h Z) := by
  change Qpl (V.gauge u) y μ h _ = Ad (u y) (Qpl V y μ h _)
  rw [faceLift₀_gauge hu]
  exact Qt_gauge hn V u y μ _

/-- **The lift `𝓛` is covariant** under the gauge transformations for which the transports of the
block are (Core, `def:chain-fields`: "the construction commutes with gauge transformations"). -/
theorem faceLift_gauge (hn : 4 * h + 2 ≤ n) (Z : Mat) :
    faceLift (V.gauge u) y μ h (Ad (u y) Z) = AdF u (faceLift V y μ h Z) := by
  set e : Module.End ℂ Mat := (AdL (u y)).toLinearMap
  have he : IsUnit e := IsUnit.of_mul_eq_one (AdL (u y)⁻¹).toLinearMap
    (LinearMap.ext fun X ↦ by change Ad (u y) (Ad (u y)⁻¹ X) = X; rw [← Ad_mul]; simp)
  have h1 : faceMean (V.gauge u) y μ h * e = e * faceMean V y μ h :=
    LinearMap.ext fun X ↦ faceMean_gauge hu hn X
  have h2 := congrArg Ring.inverse h1
  rw [Ring.inverse_mul (.inr he), Ring.inverse_mul (.inl he)] at h2
  have h3 : Ring.inverse (faceMean (V.gauge u) y μ h) * e =
      e * Ring.inverse (faceMean V y μ h) := by
    rw [← Ring.mul_inverse_cancel_left e (Ring.inverse (faceMean (V.gauge u) y μ h) * e) he,
      ← mul_assoc (Ring.inverse e), h2, Ring.inverse_mul_cancel_right _ _ he]
  refine Eq.trans ?_ (faceLift₀_gauge hu _)
  exact congrArg _ (congrArg (fun T : Module.End ℂ Mat ↦ T Z) h3)

end Covariant

section MeanDomain

variable {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ρ : ℝ}
  (hu : ((u y : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
  (hρ : ρ ≤ 1 / 1024) (hV : ∀ x, MeanDomainAt V y h x ρ)
include hu hρ hV

/-- `faceMean_gauge` for a gauge transformation which is unitary at `y`, on the domain of the
mean. -/
theorem faceMean_gauge_of_meanDomainAt (hn : 4 * h + 2 ≤ n) (Z : Mat) :
    faceMean (V.gauge u) y μ h (Ad (u y) Z) = Ad (u y) (faceMean V y μ h Z) :=
  faceMean_gauge (isTransCovariantAt_of_meanDomainAt hu hρ hV) hn Z

/-- `faceLift_gauge` for a gauge transformation which is unitary at `y`, on the domain of the
mean. -/
theorem faceLift_gauge_of_meanDomainAt (hn : 4 * h + 2 ≤ n) (Z : Mat) :
    faceLift (V.gauge u) y μ h (Ad (u y) Z) = AdF u (faceLift V y μ h Z) :=
  faceLift_gauge (isTransCovariantAt_of_meanDomainAt hu hρ hV) hn Z

end MeanDomain

end Gauge

/-! ### Near the trivial field -/

/-- The transports of the trivial field act trivially. -/
theorem Ad_inv_trans_oneC (y : Site n) (x : Pts h) (Z : Mat) :
    Ad (trans (oneC (N := N)) y h x)⁻¹ Z = Z := by
  rw [trans_oneC, _root_.inv_one, Ad_one]

/-- `Q^{pl}(1)𝓛⁰(V)`: the mean over the lines of the transports to the points of the face. -/
theorem Qpl_oneC_faceLift₀ (hn : 4 * h + 2 ≤ n) (V : Config N n) (y : Site n) (μ : Fin 4)
    (Z : Mat) : Qpl oneC y μ h (faceLift₀ V y μ h Z) =
      (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x : Pts h, Ad (trans V y h (crossPt μ x))⁻¹ Z := by
  have hc : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hx (x : Pts h) : offP h (crossPt μ x) μ = h := by rw [offP_crossPt, Function.update_self]
  have hB := carriedByFace_faceLift₀ hn V y μ Z
  refine smul_right_injective Mat hc ((hB.Qpl_oneC hn).trans ?_)
  simp only [hB.TsumL_eq hn, faceLift₀_apply_ofs (by omega) V y Z (hx _), ← Finset.smul_sum]
  exact smul_comm _ _ _

/-- **`Q^{pl}(1)𝓛⁰ = 1`** (Core, `def:chain-fields`): at the trivial field `𝓛⁰` is a right inverse
of the average, the face spread of `Core/FaceSpread.lean`
(`MultiscaleAverages.spreadStep_single`). -/
theorem faceMean_oneC (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) :
    faceMean (oneC (N := N)) y μ h = 1 := by
  ext1 Z
  have hc : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine (Qpl_oneC_faceLift₀ hn oneC y μ Z).trans ?_
  simp only [Ad_inv_trans_oneC, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Fintype.card_fin, Finset.prod_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.cast_pow]
  rw [inv_mul_cancel₀ (pow_ne_zero _ hc), one_smul, one_apply_eq_self]

/-- **`Q^{pl}(V)𝓛⁰` near the trivial field**: it is within `1/2` of the identity for `V = e^{iX}`
with a form `X` of matrices with `‖X‖ ≤ (64(256L)²)⁻¹`.  At `V = 1` it is the identity
(`faceMean_oneC`); the transports of `e^{iX}` are within `1/100` of `1`, and `L Q^{pl}` is Lipschitz
in `X` (`RetainedUnit.LQt_lipschitz`). -/
theorem norm_faceMean_UX_sub_le (hn : 4 * h + 2 ≤ n) (y : Site n) (μ : Fin 4) {X : Form1 N n}
    (hX : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2)) (Z : Mat) :
    ‖faceMean (UX (N := N) X) y μ h Z - Z‖ ≤ 1 / 2 * ‖Z‖ := by
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hL := Lr_pos h
  have hLh : 4 * (h : ℝ) ≤ 2 * Lr h := by
    have : Lr h = 2 * h + 1 := by simp [Lr]
    linarith
  have hZ := norm_nonneg Z
  have hX0 := norm_nonneg X
  have hXL : ‖X‖ * (64 * (256 * Lr h) ^ 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 hX
  have hXL1 : ‖X‖ * Lr h * 4194304 ≤ 1 := by nlinarith [mul_nonneg hX0 hL.le]
  -- the transports of `e^{iX}` are near `1`
  have hW : (W2 X 0 : Config N n) = UX X := RelativeAverage.moveC_zero _
  have hT : ∀ x : Pts h, ‖Ad (trans (UX (N := N) X) y h x)⁻¹ Z - Z‖ ≤ 1 / 20 * ‖Z‖ := fun x ↦ by
    have hs : 4 * h * (‖X‖ + ‖(0 : Form1 N n)‖) ≤ 1 / 4096 := by
      rw [norm_zero, add_zero]
      nlinarith
    have h1 := trans_W2_near y h x X 0 hs
    rw [hW] at h1
    set T : GLN := trans (UX (N := N) X) y h x
    have hi := norm_inv_le T (by linarith)
    have hT1 : ‖(T : Mat)‖ ≤ 101 / 100 := by
      calc ‖(T : Mat)‖ = ‖((T : Mat) - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ 1 / 100 + 1 := (norm_add_le _ _).trans (add_le_add h1 opNorm_one_le)
        _ = 101 / 100 := by norm_num
    have hi1 : ‖((T⁻¹ : GLN) : Mat)‖ ≤ 100 / 99 := by
      nlinarith [norm_nonneg ((T⁻¹ : GLN) : Mat)]
    have hi2 : ‖((T⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 99 := by
      have e : ((T⁻¹ : GLN) : Mat) - 1 = -(((T⁻¹ : GLN) : Mat) * ((T : Mat) - 1)) := by
        rw [mul_sub, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, neg_sub]
      rw [e, norm_neg]
      calc _ ≤ ‖((T⁻¹ : GLN) : Mat)‖ * ‖(T : Mat) - 1‖ := norm_mul_le _ _
        _ ≤ 100 / 99 * (1 / 100) := by gcongr
        _ = 1 / 99 := by norm_num
    refine (norm_Ad_sub_le _ _).trans ?_
    rw [inv_inv]
    calc _ ≤ 2 * (1 / 99) * ‖Z‖ * (101 / 100) := by gcongr
      _ ≤ 1 / 20 * ‖Z‖ := by nlinarith
  set B := faceLift₀ (UX (N := N) X) y μ h Z with hBdef
  have hB : ‖B‖ ≤ 2 * Lr h * ‖Z‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z ↦ ?_
    by_cases hz : B ν z = 0
    · rw [hz, norm_zero]
      positivity
    obtain ⟨x, hx, rfl, rfl⟩ := exists_of_faceLift₀_apply_ne_zero hz
    rw [hBdef, faceLift₀_apply_ofs (by omega) _ y Z hx, norm_smul, Complex.norm_natCast,
      mul_right_comm, mul_comm _ (Lr h)]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    linarith [norm_le_norm_add_norm_sub' (Ad (trans (UX (N := N) X) y h x)⁻¹ Z) Z, hT x]
  have h1 := LQt_lipschitz y μ h X (by
    rw [le_div_iff₀ (by positivity)]; nlinarith) B
  have h2 : ‖((2 * h + 1 : ℕ) : ℂ) • Qt (oneC (N := N)) y μ h B - ((2 * h + 1 : ℕ) : ℂ) • Z‖ ≤
      Lr h * (1 / 20 * ‖Z‖) := by
    have e : Z = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ _x : Pts h, Z := by
      have := Qpl_oneC_faceLift₀ hn oneC y μ Z
      simp only [Ad_inv_trans_oneC] at this
      exact (congrArg (fun T : Module.End ℂ Mat ↦ T Z) (faceMean_oneC hn y μ)).symm.trans this
    rw [← smul_sub, norm_smul, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ hL.le
    change ‖Qpl oneC y μ h B - Z‖ ≤ _
    rw [Qpl_oneC_faceLift₀ hn]
    nth_rw 2 [e]
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_inv, norm_pow, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity)]
    exact (norm_sum_le_of_le _ fun x _ ↦ hT _).trans_eq (by simp [Pts])
  have h3 : ‖((2 * h + 1 : ℕ) : ℂ) • (faceMean (UX (N := N) X) y μ h Z - Z)‖ ≤
      Lr h * (1 / 2 * ‖Z‖) := by
    rw [smul_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans ?_)
    have h4 : 8 * (256 * Lr h) ^ 2 * ‖X‖ * ‖B‖ ≤ 1 / 8 * (2 * Lr h * ‖Z‖) :=
      mul_le_mul (by linarith) hB (norm_nonneg _) (by norm_num)
    nlinarith [mul_nonneg hL.le hZ]
  rwa [norm_smul, Complex.norm_natCast, mul_le_mul_iff_right₀ hL] at h3

/-! ### Fields with small plaquettes -/

/-- The sites of the box of a bond lie in one of its two blocks. -/
theorem bm_or_bp_of_mem_boxR (hn : 4 * h + 2 ≤ n) {z : Site n}
    (hz : z ∈ boxR y (loD h) (hiD h μ μ)) : Bm y h z ∨ Bp y h μ z := by
  obtain ⟨m, hm, rfl⟩ := hz
  have hm' : ∀ σ, -(h : ℤ) ≤ m σ ∧ m σ ≤ if σ = μ then 3 * (h : ℤ) + 1 else h := fun σ ↦ by
    simpa only [loD, hiD, or_self] using hm σ
  have hμ := hm' μ
  rw [ite_eq_left rfl] at hμ
  rcases le_or_gt (m μ) h with h1 | h1
  · refine .inl (bm_ofs hn fun σ ↦ ?_)
    by_cases hσ : σ = μ
    · exact hσ ▸ ⟨hμ.1, h1⟩
    · simpa only [hσ, ite_false] using hm' σ
  · refine .inr (bp_ofs hn fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ hσ ▸ ⟨h1, hμ.2⟩⟩)
    simpa only [hσ, ite_false] using hm' σ

/-- **A field on the two blocks of a bond, continued by `1`**: a field which has values in a set `p`
with `1 ∈ p`, and plaquettes at most `ε`, on the two blocks agrees there with a field with values in
`p` everywhere and the same bound. -/
theorem exists_config_eq_on_boxBond (hn : 4 * h + 2 ≤ n) {p : GLN → Prop} (hp : p 1)
    {V : Config N n} (hV : ∀ ν z, BoxBond y h μ ν z → p (V ν z)) {ε : ℝ}
    (hP : ∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
      hs ((plaq V μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε) :
    ∃ W : Config N n, (∀ ν z, BoxBond y h μ ν z → V ν z = W ν z) ∧ (∀ ν z, p (W ν z)) ∧
      ∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs ((plaq W μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε := by
  classical
  obtain ⟨W, hVW, hW1⟩ : ∃ W : Config N n, (∀ ν z, BoxBond y h μ ν z → V ν z = W ν z) ∧
      ∀ ν z, ¬ BoxBond y h μ ν z → W ν z = 1 :=
    ⟨fun ν z ↦ if BoxBond y h μ ν z then V ν z else 1, fun _ _ hz ↦ (ite_eq_left hz).symm,
      fun _ _ hz ↦ ite_eq_right hz⟩
  refine ⟨W, hVW, fun ν z ↦ ?_, fun μ' ν' z hz ↦ ?_⟩
  · by_cases hz : BoxBond y h μ ν z
    · exact hVW ν z hz ▸ hV ν z hz
    · rwa [hW1 ν z hz]
  · have h0 := bm_or_bp_of_mem_boxR hn hz.1
    have h1 := bm_or_bp_of_mem_boxR hn hz.2.1
    have h2 := bm_or_bp_of_mem_boxR hn hz.2.2.1
    have h3 := bm_or_bp_of_mem_boxR hn hz.2.2.2
    have h3' := h3
    rw [add_right_comm] at h3'
    have e : plaq V μ' ν' z = plaq W μ' ν' z := by
      rw [plaq_eq, plaq_eq, hVW _ _ ⟨h0, h1⟩, hVW _ _ ⟨h1, h3⟩, hVW _ _ ⟨h2, h3'⟩,
        hVW _ _ ⟨h0, h2⟩]
    exact e ▸ hP μ' ν' z hz

omit [NeZero n] in
/-- `𝐔_B` on a bond reads both fields on this bond. -/
theorem moveC_boxBond_congr {V W : Config N n} (hVW : ∀ ν z, BoxBond y h μ ν z → V ν z = W ν z)
    (A' : Form1 N n) (ν : Fin 4) (z : Site n) (hz : BoxBond y h μ ν z) :
    moveC V A' ν z = moveC W A' ν z := by
  simp only [moveC, hVW ν z hz]

/-- **`Q^{pl}(V)𝓛⁰` is near the identity for a field with small plaquettes** (Core,
`def:chain-fields`): `‖Q^{pl}(V)𝓛⁰Z - Z‖ ≤ ‖Z‖ / 2` for `V = e^{iA'}U`, where on the two blocks of
the bond `U` is unitary with plaquettes at most `ε`, and `A'` is a form of matrices, not only of
hermitian ones, of norm at most `ε`; `ε` depends on `N` and `h` only.

The bound `4h + 4 ≤ n` is that of upstream's axial gauge of the two blocks (`reduce_box_supp`): for
`n = 4h + 2` the two blocks wrap around the torus, and the holonomy around it is not bounded by the
plaquettes. -/
theorem exists_norm_faceMean_sub_le (N h : ℕ) : ∃ ε > 0, ∀ {n : ℕ} [NeZero n] (V : Config N n)
    (A' : Form1 N n), 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4),
      (∀ ν z, BoxBond y h μ ν z →
        (V ν z : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs ((plaq V μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε) →
      (∀ ν z, BoxBond y h μ ν z → ‖A' ν z‖ ≤ ε) →
      ∀ Z, ‖faceMean (moveC V A') y μ h Z - Z‖ ≤ 1 / 2 * ‖Z‖ := by
  have hL := Lr_pos h
  have hK := four_le_redK N h
  have hL1 : (1 : ℝ) ≤ Lr h := by exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  have hLh : 4 * (h : ℝ) ≤ 2 * Lr h := by
    have : Lr h = 2 * h + 1 := by simp [Lr]
    linarith
  choose c hc hgood using core_good (N := N) h
  set ε₀ := 1 / (redK N h * (64 * (256 * Lr h) ^ 2)) with hε₀
  set ε := min ε₀ (Finset.univ.inf' Finset.univ_nonempty c)
  have hpos : 0 < ε := lt_min (by positivity) ((Finset.lt_inf'_iff _).2 fun μ _ ↦ hc μ)
  refine ⟨ε, hpos, fun {n} _ V₀ A' hn y μ hV₀ hP₀ hA' Z ↦ ?_⟩
  classical
  have hε0 : 0 ≤ ε := hpos.le
  have hεc : ε ≤ c μ := (min_le_right ε₀ _).trans (Finset.inf'_le c (Finset.mem_univ μ))
  have hε8 : ε ≤ 1 / (8 * redK N h) := by
    refine (min_le_left _ _).trans ?_
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [mul_comm 8]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith
  have hn2 : 4 * h + 2 ≤ n := by omega
  obtain ⟨V, hVW, hV, hP⟩ := exists_config_eq_on_boxBond hn2
    (p := fun g ↦ (g : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (by rw [Units.val_one]; exact one_mem _) hV₀ hP₀
  rw [faceMean_congr hn2 (moveC_boxBond_congr hVW A')]
  -- the axial gauge of the two blocks
  obtain ⟨X, hX, -, hag, -, -⟩ := reduce_box_supp hV hn y μ hε0 hε0 le_rfl le_rfl hε8 hP A' hA'
  have hX' : ‖X‖ ≤ 1 / (64 * (256 * Lr h) ^ 2) := by
    refine hX.trans ((mul_le_mul_of_nonneg_left (min_le_left _ _) (by linarith)).trans_eq ?_)
    rw [hε₀]
    field_simp
  have hu := uG_base V hn y
  obtain ⟨hg, -, -, -⟩ := hgood μ V hV hn y ε ε hε0 hε0 hεc hεc hP A' hA'
  have e := faceMean_gauge_of_meanDomainAt (μ := μ) (u := uG V y h) (ρ := 1 / 1024)
    (by rw [hu, Units.val_one]; exact one_mem _) le_rfl (fun x i ↦ ⟨hg.1 x i,
      (norm_le_pi_norm _ i).trans ((hg.2 x).le.trans (by norm_num))⟩) hn2 Z
  rw [hu, Ad_one, Ad_one, faceMean_congr hn2 hag] at e
  rw [← e]
  exact norm_faceMean_UX_sub_le hn2 y μ hX' Z

omit [NeZero n] in
/-- `Q^{pl}(V)𝓛⁰` is invertible if it is within `1/2` of the identity. -/
theorem isUnit_faceMean_of_norm_sub_le {V : Config N n}
    (hV : ∀ Z, ‖faceMean V y μ h Z - Z‖ ≤ 1 / 2 * ‖Z‖) : IsUnit (faceMean V y μ h) := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  have h1 := hV Z
  rw [hZ, zero_sub, norm_neg] at h1
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg Z])

omit [NeZero n] in
/-- **`‖(Q^{pl}(V)𝓛⁰)⁻¹‖ ≤ 2`** if `Q^{pl}(V)𝓛⁰` is within `1/2` of the identity, as at the fields
of `exists_norm_faceMean_sub_le` (Core, `lem:cut-source-size`). -/
theorem norm_inverse_faceMean_le_of_norm_sub_le {V : Config N n}
    (hV : ∀ Z, ‖faceMean V y μ h Z - Z‖ ≤ 1 / 2 * ‖Z‖) (Z : Mat) :
    ‖Ring.inverse (faceMean V y μ h) Z‖ ≤ 2 * ‖Z‖ := by
  have h1 := hV (Ring.inverse (faceMean V y μ h) Z)
  rw [show faceMean V y μ h (Ring.inverse (faceMean V y μ h) Z) = Z from
    congrArg (fun T : Module.End ℂ Mat ↦ T Z)
      (Ring.mul_inverse_cancel _ (isUnit_faceMean_of_norm_sub_le hV))] at h1
  linarith [norm_le_norm_add_norm_sub Z (Ring.inverse (faceMean V y μ h) Z)]

/-- **`Q^{pl}(V)𝓛⁰` is invertible for a field with small plaquettes** (Core, `def:chain-fields`),
for the fields `V = e^{iA'}U` of `exists_norm_faceMean_sub_le`, whose bound `4h + 4 ≤ n` it has. -/
theorem exists_isUnit_faceMean (N h : ℕ) : ∃ ε > 0, ∀ {n : ℕ} [NeZero n] (V : Config N n)
    (A' : Form1 N n), 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4),
      (∀ ν z, BoxBond y h μ ν z →
        (V ν z : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs ((plaq V μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε) →
      (∀ ν z, BoxBond y h μ ν z → ‖A' ν z‖ ≤ ε) → IsUnit (faceMean (moveC V A') y μ h) := by
  obtain ⟨ε, hε, H⟩ := exists_norm_faceMean_sub_le N h
  exact ⟨ε, hε, fun V A' hn y μ hV hP hA' ↦
    isUnit_faceMean_of_norm_sub_le (H V A' hn y μ hV hP hA')⟩

/-- **`Q(V)𝓛Z = Z` for a field with small plaquettes** (Core, `def:chain-fields`), also for the
complex fields of `prop:relative-average`: for `V = e^{iA'}U`, where on the two blocks of the bond
`U` is unitary with plaquettes at most `ε`, and `A'` is a form of matrices of norm at most `ε`; `ε`
depends on `N` and `h` only.  Elsewhere the fields are arbitrary, as neither side reads them there.
The case `A' = 0` is the field `U` (`moveC_zero`).

The bound `4h + 4 ≤ n` is that of upstream's axial gauge (see `exists_norm_faceMean_sub_le`). -/
theorem exists_Qlin_faceLift_eq (N h : ℕ) : ∃ ε > 0, ∀ {n : ℕ} [NeZero n] (V : Config N n)
    (A' : Form1 N n), 4 * h + 4 ≤ n → ∀ (y : Site n) (μ : Fin 4),
      (∀ ν z, BoxBond y h μ ν z →
        (V ν z : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ) →
      (∀ μ' ν' z, PlaqIn (boxR y (loD h) (hiD h μ μ)) μ' ν' z →
        hs ((plaq V μ' ν' z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ ε) →
      (∀ ν z, BoxBond y h μ ν z → ‖A' ν z‖ ≤ ε) →
      ∀ Z, Qlin (moveC V A') y μ h (faceLift (moveC V A') y μ h Z) = Z := by
  obtain ⟨ε₀, hε₀, h₀⟩ := exists_isUnit_faceMean N h
  choose c hc hgood using core_good (N := N) h
  refine ⟨min ε₀ (Finset.univ.inf' Finset.univ_nonempty c),
    lt_min hε₀ ((Finset.lt_inf'_iff _).2 fun μ _ ↦ hc μ), fun {n} _ V A' hn y μ hV hP hA' Z ↦ ?_⟩
  have hn2 : 4 * h + 2 ≤ n := by omega
  have hεc := (min_le_right ε₀ _).trans (Finset.inf'_le c (Finset.mem_univ μ))
  have hu := h₀ V A' hn y μ hV (fun μ' ν' z hz ↦ (hP μ' ν' z hz).trans (min_le_left _ _))
    fun ν z hz ↦ (hA' ν z hz).trans (min_le_left _ _)
  obtain ⟨W, hVW, hW, hPW⟩ := exists_config_eq_on_boxBond hn2
    (p := fun g ↦ (g : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ)
    (by rw [Units.val_one]; exact one_mem _) hV hP
  have hm := moveC_boxBond_congr hVW A'
  obtain ⟨hg, hg', hl, -⟩ := hgood μ W hW hn y (c μ) (c μ) (hc μ).le (hc μ).le le_rfl le_rfl
    (fun μ' ν' z hz ↦ (hPW μ' ν' z hz).trans hεc) A' fun ν z hz ↦ (hA' ν z hz).trans hεc
  rw [faceMean_congr hn2 hm] at hu
  rw [Qlin_congr hn2 hm fun _ _ _ ↦ rfl, faceLift_congr hn2 hm]
  exact Qlin_faceLift hn2 hg hg' hl hu Z

end RelativeAverage

namespace MultiscaleAverages

open RelativeAverage LatticePaths BlockPaths

/-- **At the trivial field the lift `𝓛⁰` is the face spread**: the spread step of a form on one bond
of `T^{(j+1)}` is the lift of its value. -/
theorem spreadStep_single {N h m k j : ℕ} (hj : j < k) (μ : Fin 4) (y : Site (nn h m k (j + 1)))
    (Z : Matrix (Fin N) (Fin N) ℂ) : spreadStep h m k j (Form1.single (μ, y) Z) =
      faceLift₀ oneC (up h m k j y) μ h Z := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn : 2 * h + 1 ≤ nn h m k j := by
    rw [nn_succ h m k j hj]
    exact Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hf (p : Pts h) : faceSite h m k j μ y p = ofs (up h m k j y) (offP h (crossPt μ p)) := by
    rw [offP_crossPt, faceSite]
  have hc (p : Pts h) : offP h (crossPt μ p) μ = h := by rw [offP_crossPt, Function.update_self]
  funext ν z
  rw [spreadStep_apply, Pi.smul_apply, Pi.smul_apply]
  by_cases H : ∃ p, ν = μ ∧ z = faceSite h m k j μ y p
  · obtain ⟨p, rfl, rfl⟩ := H
    rw [faceSpread_apply_faceSite hj, hf, faceLift₀_apply_ofs hn _ _ _ (hc p),
      Ad_inv_trans_oneC, Form1.single_apply, ite_eq_left rfl, smul_smul]
    congr 1
    field_simp
  · have h1 : faceSpread h m k j (Form1.single (μ, y) Z) ν z = 0 := by
      by_contra h0
      obtain ⟨y', p, hz, hne⟩ := exists_faceSite_of_faceSpread_ne_zero h0
      rw [Form1.single_apply] at hne
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (by_contra fun e ↦ hne (ite_eq_right e))
      exact H ⟨p, rfl, hz⟩
    have h2 : faceLift₀ oneC (up h m k j y) μ h Z ν z = 0 := by
      by_contra h0
      obtain ⟨x, hx, rfl, rfl⟩ := exists_of_faceLift₀_apply_ne_zero h0
      refine H ⟨x, rfl, ?_⟩
      rw [faceSite, ← hx, Function.update_eq_self]
    rw [h1, h2, smul_zero]

end MultiscaleAverages

end CoreLean
