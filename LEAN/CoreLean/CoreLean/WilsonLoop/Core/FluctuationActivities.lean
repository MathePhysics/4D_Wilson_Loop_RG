module

public import CoreLean.FluctuationIdentityAlg
public import CoreLean.WilsonLoop.Core.FluctuationGeometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MayerExpansion

/-!
# The Mayer expansion of a fluctuation integral — `def:fluctuation-activities`(i),(ii)

The activities of the fluctuation integral of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`sec:cluster-expansion`) are formed in five operations, each of which is an identity
(`def:fluctuation-activities`).  This file formalises the first two, which act on the integrand
alone:

* (i) **the expansion of the exponential**: for a finite set `𝐃` of domains,
  `𝖬_𝐃(A) = ∫_{[0,1]^𝐃} exp(Σ_{Y ∈ 𝐃} t(Y) 𝐕(Y; A)) dt Π_{Y ∈ 𝐃} 𝐕(Y; A)` (`eq:mayer-term`);
* (ii) **the expansion of the restrictions of the field**: for a set `P` of bonds of
  `S = 𝖻^*(Λ)` with an end outside `Y₀(𝐃)`,
  `𝖥(Z₀; A) = Σ_{(𝐃, P) : Z₀(𝐃, P) = Z₀} (-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b Π_{b ∈ P} (1 - χ_b)
  𝖬_𝐃(A) 𝒳(A)` (`eq:mayer-resummed`), with the sets `Y₀(𝐃)` and `Z₀(𝐃, P)` of the cube geometry
  (`Core/FluctuationGeometry.lean`);

and proves the step "the integrand" of the proof of `lem:fluctuation-identity`:
`Π_b χ_b(A) 𝒳(A) exp(Σ_Y 𝐕(Y; A)) = Σ_{Z₀} 𝖥(Z₀; A)`, that each `𝖥(Z₀; ·)` is a bounded Borel
function of the field on `S₀(Z₀)`, and that the fluctuation integral is `𝖨 = Σ_{Z₀} ∫ 𝖥(Z₀) dμ_C`.

## Main definitions

* `FluctuationData.IsMarkedOn`: the bonds of the marked factors are the bonds of `S` in their
  sets `D_G`.
* `FluctuationData.IsLocal`: the potentials and the marked factors read the field on their bonds
  only (the locality clauses of `FluctuationData.IsData`, without its analytic clauses).
* `FluctuationData.mayerTerm`: `𝖬_𝐃(A)` (`eq:mayer-term`).
* `FluctuationData.cutoffFactor`: `(-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b Π_{b ∈ P} (1 - χ_b)`.
* `FluctuationData.pairTerm`, `FluctuationData.resummedTerm`: the term of a pair `(𝐃, P)` and
  `𝖥(Z₀; A)` (`eq:mayer-resummed`).

## Main statements

* `FluctuationData.mayerTerm_eq_prod`: `𝖬_𝐃 = Π_{Y ∈ 𝐃} (e^{𝐕(Y)} − 1)`.
* `FluctuationData.exp_sum_potential_eq_sum_mayerTerm`: `exp(Σ_Y 𝐕(Y)) = Σ_𝐃 𝖬_𝐃`.
* `FluctuationData.prod_cutoff_eq_sum_cutoffFactor`: `Π_b χ_b = Σ_P (-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b
  Π_{b ∈ P} (1 - χ_b)`.
* `FluctuationData.integrand_eq_sum_resummedTerm`: the Mayer step of `lem:fluctuation-identity`,
  `Π_b χ_b 𝒳 exp(Σ_Y 𝐕(Y)) = Σ_{Z₀} 𝖥(Z₀)`, at every field.
* `FluctuationData.resummedTerm_eq_zero_of_not_subset`: `𝖥(Z₀) = 0` unless `D^# ⊆ Z₀`;
  `FluctuationData.resummedTerm_empty`: `𝖥(∅) = 𝒳` without marked factors.
* `FluctuationData.IsLocal.resummedTerm_congr`: `𝖥(Z₀; A)` depends on the field on `S₀(Z₀)` only.
* `FluctuationData.IsData.stronglyMeasurable_resummedTerm`,
  `FluctuationData.IsData.exists_norm_resummedTerm_le`,
  `FluctuationData.IsData.integrable_resummedTerm`: `𝖥(Z₀; ·)` is Borel, bounded and integrable
  against every finite measure.
* `FluctuationData.IsData.integral_integrand_eq_sum`,
  `FluctuationData.IsData.integral_eq_sum_integral_resummedTerm`: `𝖨 = Σ_{Z₀} ∫ 𝖥(Z₀) dμ_Q`.

## Implementation notes

* **Total functions.**  The potentials and the marked factors are functions of all the fields
  (`Core/FluctuationIntegral.lean`), so the identity holds at every field, without the Core's case
  distinction on `Π_b χ_b(A) = 0`.
* **The marked factor** of `𝖥` is `𝒳 = m (𝒳_G)_G`, as in `FluctuationData.integrand`.
* **Notation.**  The Core's sets `𝐃` of domains are written `𝒟` in the code (a bold letter is not
  an identifier of Lean), and its sets `P` of bonds `B` (`P` is the type of the parameters).
* **The bound** of `𝖥(Z₀; ·)` is an existence statement: the Core's bounds of the activities
  (`lem:activity-term`) are not stated here.

## References

* Core, `def:fluctuation-data`, `def:fluctuation-activities`(i),(ii), `eq:mayer-term`,
  `eq:mayer-resummed`, `lem:fluctuation-identity` (the step "the integrand" of its proof).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The expansions of the integrand -/

namespace FluctuationData

variable {T F P ι 𝔊 Q : Type*} {E : 𝔊 → Type*} (D : FluctuationData T F P ι 𝔊 E)

/-- **The bonds of the marked factors are the bonds of `S` in their sets `D_G`** (Core,
`def:fluctuation-data`(iii): `𝒳_G` is a function "of the real functions `A` on the bonds of `S` in
`D_G`"), for a cube geometry `K`. -/
def IsMarkedOn [Fintype T] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q) : Prop :=
  ∀ G, D.markedBonds G = K.bondsIn (K.markedCubes G)

/-- **The locality of the data** (Core, `def:fluctuation-data`(ii),(iii)): the potential of a
domain reads the field on its bonds only, and a marked factor reads the field on its bonds only.
These are the locality clauses of `FluctuationData.IsData` (`FluctuationData.IsData.isLocal`). -/
structure IsLocal (Y : DomainGeometry T ι) : Prop where
  /-- The potential of `Y` reads the field on the bonds of `S` in `Y` only. -/
  potential_congr : ∀ y l (A A' : T → F), (∀ b ∈ Y.bonds y, A b = A' b) →
    D.potential y l A = D.potential y l A'
  /-- A marked factor reads the field on its bonds only. -/
  marked_congr : ∀ G l (A A' : T → F), (∀ b ∈ D.markedBonds G, A b = A' b) →
    D.marked G l A = D.marked G l A'

/-! #### (i) The expansion of the exponential -/

/-- **`𝖬_𝐃(A)`** (Core, `def:fluctuation-activities`(i), `eq:mayer-term`): for a finite set `𝐃`
of domains, `∫_{[0,1]^𝐃} exp(Σ_{Y ∈ 𝐃} t(Y) 𝐕(Y; λ, A)) dt Π_{Y ∈ 𝐃} 𝐕(Y; λ, A)`. -/
def mayerTerm (l : P) (𝒟 : Finset ι) (A : T → F) : ℂ :=
  (∫ t in Set.univ.pi fun _ : 𝒟 ↦ Set.Icc (0 : ℝ) 1,
      Complex.exp (∑ Y : 𝒟, t Y * D.potential Y l A)) * ∏ Y ∈ 𝒟, D.potential Y l A

/-- **`𝖬_𝐃 = Π_{Y ∈ 𝐃} (e^{𝐕(Y)} − 1)`**, the product of the Mayer factors of the domains of `𝐃`. -/
theorem mayerTerm_eq_prod (l : P) (𝒟 : Finset ι) (A : T → F) :
    D.mayerTerm l 𝒟 A = ∏ Y ∈ 𝒟, (Complex.exp (D.potential Y l A) - 1) := by
  rw [mayerTerm, ← prod_coe_sort 𝒟, ← prod_coe_sort 𝒟]
  exact Complex.setIntegral_pi_Icc_exp_sum_mul_prod fun Y : 𝒟 ↦ D.potential Y l A

@[simp]
theorem mayerTerm_empty (l : P) (A : T → F) : D.mayerTerm l ∅ A = 1 := by
  simp [mayerTerm_eq_prod]

/-- **The expansion of the exponential** (Core, the proof of `lem:fluctuation-identity`):
`exp(Σ_Y 𝐕(Y; A)) = Σ_𝐃 𝖬_𝐃(A)`, the sum over the sets `𝐃` of domains. -/
theorem exp_sum_potential_eq_sum_mayerTerm [Fintype ι] (l : P) (A : T → F) :
    Complex.exp (∑ y, D.potential y l A) = ∑ 𝒟 : Finset ι, D.mayerTerm l 𝒟 A := by
  simp_rw [Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one, powerset_univ, mayerTerm_eq_prod]

/-- `𝖬_𝐃(A)` depends on the potentials of the domains of `𝐃` only. -/
theorem mayerTerm_congr {l : P} {𝒟 : Finset ι} {A A' : T → F}
    (h : ∀ y ∈ 𝒟, D.potential y l A = D.potential y l A') :
    D.mayerTerm l 𝒟 A = D.mayerTerm l 𝒟 A' := by
  simp_rw [mayerTerm_eq_prod]
  exact prod_congr rfl fun y hy ↦ by rw [h y hy]

/-! #### The integrand with a factor -/

section Factor

variable [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')

/-- **The integrand with a factor `𝔠`** (Core, `lem:activity-term`): `𝔠(A) 𝖬_𝐃(A) 𝒳(A)`, with
`𝒳 = m (𝒳_G)_G` (`FluctuationData.integrand`).  The term of a pair `(𝐃, P)` in `eq:mayer-resummed`
is the case of the factor of its cut-offs (`pairTerm`). -/
def factorTerm (l : P) (𝔠 : (T → F) → ℂ) (𝒟 : Finset ι) (A : T → F) : E' :=
  (𝔠 A * D.mayerTerm l 𝒟 A) • m fun G ↦ D.marked G l A

/-- The integrand with a factor, unfolded. -/
theorem factorTerm_def (l : P) (𝔠 : (T → F) → ℂ) (𝒟 : Finset ι) (A : T → F) :
    D.factorTerm m l 𝔠 𝒟 A = (𝔠 A * D.mayerTerm l 𝒟 A) • m fun G ↦ D.marked G l A :=
  rfl

end Factor

/-! #### (ii) The expansion of the restrictions of the field -/

section Resummed

variable [Fintype T] [Fintype 𝔊] [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)

/-- **The cut-off factor of a pair `(𝐃, P)`** (Core, `eq:mayer-resummed`):
`(-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b Π_{b ∈ P} (1 - χ_b)`, the first product over the bonds of `S` with
both ends in `Y₀(𝐃)`. -/
def cutoffFactor (𝒟 : Finset ι) (B : Finset T) (A : T → F) : ℝ :=
  (-1) ^ #B * (∏ b ∈ K.bondsIn (K.baseUnion 𝒟), D.cutoff b (A b)) *
    ∏ b ∈ B, (1 - D.cutoff b (A b))

/-- **The expansion of the cut-offs** at a set `𝐃` of domains (Core, the proof of
`lem:fluctuation-identity`): `Π_b χ_b = Σ_P (-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b Π_{b ∈ P} (1 - χ_b)`, the
sum over the sets `P` of bonds of `S` with an end outside `Y₀(𝐃)`. -/
theorem prod_cutoff_eq_sum_cutoffFactor (𝒟 : Finset ι) (A : T → F) :
    ∏ b, D.cutoff b (A b) = ∑ B ∈ (K.outerBonds 𝒟).powerset, D.cutoffFactor K 𝒟 B A := by
  classical
  rw [FluctuationIdentityAlg.chi_split univ _ (subset_univ _), K.outerBonds_eq_sdiff_bondsIn,
    mul_sum]
  refine sum_congr rfl fun B _ ↦ ?_
  rw [cutoffFactor]
  simp_rw [← neg_sub (1 : ℝ), prod_neg]
  ring

/-- The cut-off factor vanishes where a cut-off of a bond in `Y₀(𝐃)` vanishes. -/
theorem cutoffFactor_eq_zero {𝒟 : Finset ι} {B : Finset T} {A : T → F} {b : T}
    (hb : b ∈ K.bondsIn (K.baseUnion 𝒟)) (h : D.cutoff b (A b) = 0) :
    D.cutoffFactor K 𝒟 B A = 0 := by
  rw [cutoffFactor, prod_eq_zero hb h, mul_zero, zero_mul]

variable [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')

/-- **The term of a pair `(𝐃, P)`** in `𝖥(Z₀; A)` (Core, `eq:mayer-resummed`):
`(-1)^{#P} Π_{b ⊂ Y₀(𝐃)} χ_b Π_{b ∈ P} (1 - χ_b) 𝖬_𝐃(A) 𝒳(A)`, with `𝒳 = m (𝒳_G)_G`
(`FluctuationData.integrand`). -/
def pairTerm (l : P) (𝒟 : Finset ι) (B : Finset T) : (T → F) → E' :=
  D.factorTerm m l (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟

/-- The term of a pair is the integrand with the factor of its cut-offs. -/
theorem pairTerm_eq_factorTerm (l : P) (𝒟 : Finset ι) (B : Finset T) :
    D.pairTerm K m l 𝒟 B = D.factorTerm m l (fun A ↦ (D.cutoffFactor K 𝒟 B A : ℂ)) 𝒟 :=
  rfl

theorem pairTerm_def (l : P) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    D.pairTerm K m l 𝒟 B A =
      ((D.cutoffFactor K 𝒟 B A : ℂ) * D.mayerTerm l 𝒟 A) • m fun G ↦ D.marked G l A :=
  rfl

variable [Fintype ι] [DecidableEq T]

/-- **`𝖥(Z₀; A)`** (Core, `def:fluctuation-activities`(ii), `eq:mayer-resummed`): the sum of the
terms of the pairs `(𝐃, P)` of a set `𝐃` of domains and a set `P` of bonds of `S` with an end
outside `Y₀(𝐃)` for which `Z₀(𝐃, P) = Z₀` (`FluctuationGeometry.pairSum`). -/
def resummedTerm (l : P) (Z₀ : Finset Q) (A : T → F) : E' :=
  K.pairSum (fun 𝒟 B ↦ D.pairTerm K m l 𝒟 B A) Z₀

/-- `𝖥(Z₀; ·)` is the sum of the terms of the pairs of `Z₀`, as functions of the field. -/
theorem resummedTerm_eq_pairSum (l : P) (Z₀ : Finset Q) :
    D.resummedTerm K m l Z₀ = K.pairSum (D.pairTerm K m l) Z₀ :=
  funext fun A ↦ (FluctuationGeometry.pairSum_apply _ _ A).symm

/-- **`𝖥(Z₀; A)` commutes with continuous linear maps of the product of the marked factors**
(`eq:mayer-resummed`; used in `lem:fluctuation-identity`(iii)): `𝖥` with `L ∘ m` is `L` of `𝖥` with
`m`. -/
theorem resummedTerm_compContinuousMultilinearMap {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℂ E''] (L : E' →L[ℂ] E'') (l : P) (Z₀ : Finset Q) (A : T → F) :
    D.resummedTerm K (L.compContinuousMultilinearMap m) l Z₀ A = L (D.resummedTerm K m l Z₀ A) := by
  simp only [resummedTerm, FluctuationGeometry.pairSum_def, map_sum, pairTerm_def, map_smul,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- **`𝖥(Z₀) = 0` unless `D^# ⊆ Z₀`**: every set `Z₀(𝐃, P)` contains `D^#`. -/
theorem resummedTerm_eq_zero_of_not_subset (l : P) {Z₀ : Finset Q}
    (hZ₀ : ¬K.markedUnion univ ⊆ Z₀) (A : T → F) : D.resummedTerm K m l Z₀ A = 0 :=
  FluctuationGeometry.pairSum_eq_zero fun 𝒟 B _ h ↦
    absurd (h ▸ K.markedUnion_subset_pairUnion 𝒟 B) hZ₀

/-- **The Mayer step of `lem:fluctuation-identity`** (Core, the step "the integrand" of its
proof): at every field, `Π_b χ_b(A) 𝒳(A) exp(Σ_Y 𝐕(Y; A)) = Σ_{Z₀} 𝖥(Z₀; A)`, the sum over the
unions `Z₀` of cubes. -/
theorem integrand_eq_sum_resummedTerm [Fintype Q] (l : P) (A : T → F) :
    D.integrand m l A = ∑ Z₀ : Finset Q, D.resummedTerm K m l Z₀ A := by
  simp only [resummedTerm]
  rw [FluctuationGeometry.sum_univ_pairSum,
    FluctuationGeometry.sum_pairs fun 𝒟 B ↦ D.pairTerm K m l 𝒟 B A, integrand_apply,
    exp_sum_potential_eq_sum_mayerTerm, mul_sum, sum_smul]
  refine sum_congr rfl fun 𝒟 _ ↦ ?_
  rw [D.prod_cutoff_eq_sum_cutoffFactor K 𝒟, Complex.ofReal_sum, sum_mul, sum_smul]
  simp only [pairTerm_def]

/-- **`𝖥(∅; A) = 𝒳(A)` without marked factors** (Core, `def:fluctuation-activities`(ii): "if
`𝔊 = ∅`, the pair `(∅, ∅)` has `Z₀ = ∅`, and `𝖥(∅; A) = 1`"), for a proper geometry: `(∅, ∅)` is
then the only pair with `Z₀(𝐃, P) = ∅`.  The Core's `𝒳_∅ = 1` is `m` at the empty family for `m`
the constant `1`. -/
theorem resummedTerm_empty [IsEmpty 𝔊] (hK : K.IsProper) (l : P) (A : T → F) :
    D.resummedTerm K m l ∅ A = m fun G ↦ D.marked G l A := by
  have hB : K.bondsIn ∅ = ∅ := by
    ext b
    simpa using (hK.endCubes_nonempty b).ne_empty
  rw [resummedTerm, FluctuationGeometry.pairSum_empty hK]
  simp [pairTerm_def, cutoffFactor, hB]

end Resummed

/-! #### The locality of `𝖥` -/

section Locality

variable [Fintype T] [Fintype 𝔊] [DecidableEq Q] {K : FluctuationGeometry T ι 𝔊 Q}
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E') {D}

/-- **The term of a pair `(𝐃, P)` depends on the field on the bonds of `S` in `Z₀(𝐃, P)` only**:
its cut-offs are those of bonds with both ends in `Y₀(𝐃)` or in `P`, its potentials those of the
domains in `Y₀(𝐃)`, and its marked factors read the field in `D^# ⊆ Y₀(𝐃)`. -/
theorem IsLocal.pairTerm_congr (hD : D.IsLocal K.toDomainGeometry) (hK : D.IsMarkedOn K) (l : P)
    (𝒟 : Finset ι) (B : Finset T) {A A' : T → F}
    (h : ∀ b ∈ K.bondsIn (K.pairUnion 𝒟 B), A b = A' b) :
    D.pairTerm K m l 𝒟 B A = D.pairTerm K m l 𝒟 B A' := by
  have hY : ∀ y ∈ 𝒟, D.potential y l A = D.potential y l A' := fun y hy ↦
    hD.potential_congr y l A A' fun b hb ↦ h b <| FluctuationGeometry.bondsIn_mono
      ((K.domainCubes_subset_baseUnion hy).trans (K.baseUnion_subset_pairUnion 𝒟 B)) hb
  have hX : (fun G ↦ D.marked G l A) = fun G ↦ D.marked G l A' := funext fun G ↦
    hD.marked_congr G l A A' fun b hb ↦ h b <| FluctuationGeometry.bondsIn_mono
      ((K.markedCubes_subset_markedUnion (mem_univ G)).trans
        (K.markedUnion_subset_pairUnion 𝒟 B)) (hK G ▸ hb)
  have h₁ : ∏ b ∈ K.bondsIn (K.baseUnion 𝒟), D.cutoff b (A b) =
      ∏ b ∈ K.bondsIn (K.baseUnion 𝒟), D.cutoff b (A' b) := prod_congr rfl fun b hb ↦ by
    rw [h b (K.bondsIn_baseUnion_subset_bondsIn_pairUnion 𝒟 B hb)]
  have h₂ : ∏ b ∈ B, (1 - D.cutoff b (A b)) = ∏ b ∈ B, (1 - D.cutoff b (A' b)) :=
    prod_congr rfl fun b hb ↦ by rw [h b (K.subset_bondsIn_pairUnion 𝒟 B hb)]
  rw [pairTerm_def, pairTerm_def, cutoffFactor, cutoffFactor, D.mayerTerm_congr hY, hX, h₁, h₂]

/-- **`𝖥(Z₀; A)` depends on the field on `S₀(Z₀) = S ∩ (Z₀)_b` only** (Core, the proof of
`lem:fluctuation-identity`: each `𝖥(Z₀; ·)` is a function of the values of `A` on `S₀(Z₀)`). -/
theorem IsLocal.resummedTerm_congr [Fintype ι] [DecidableEq T] (hD : D.IsLocal K.toDomainGeometry)
    (hK : D.IsMarkedOn K) (l : P) (Z₀ : Finset Q) {A A' : T → F}
    (h : ∀ b ∈ K.bondsIn Z₀, A b = A' b) :
    D.resummedTerm K m l Z₀ A = D.resummedTerm K m l Z₀ A' :=
  FluctuationGeometry.pairSum_congr fun 𝒟 B _ hZ₀ ↦ hD.pairTerm_congr m hK l 𝒟 B (hZ₀ ▸ h)

end Locality

/-! #### `𝖥(Z₀)` is bounded and Borel, and the integral -/

section Analysis

variable [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F]
  [∀ G, MeasurableSpace (E G)] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] {D}
  {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- Data of a fluctuation integral are local. -/
theorem IsData.isLocal (hD : D.IsData Y ν 𝓛 κ E₀ εV t) : D.IsLocal Y :=
  ⟨hD.potential_congr, hD.marked_congr⟩

variable [Fintype T] [Fintype 𝔊] [DecidableEq Q] {K : FluctuationGeometry T ι 𝔊 Q}

/-- The cut-off factor has an absolute value of at most `1`, the cut-offs taking values in
`[0, 1]`. -/
theorem IsData.abs_cutoffFactor_le_one (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (𝒟 : Finset ι)
    (B : Finset T) (A : T → F) : |D.cutoffFactor K 𝒟 B A| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := hD.prod_cutoff_mem_Icc (K.bondsIn (K.baseUnion 𝒟)) A
  obtain ⟨h₀', h₁'⟩ := hD.prod_one_sub_cutoff_mem_Icc B A
  rw [cutoffFactor, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg h₀, abs_of_nonneg h₀']
  exact (mul_le_of_le_one_left h₀' h₁).trans h₁'

/-- The cut-off factor of a pair vanishes where the field is above the threshold `t` on a bond of
`Y₀(𝐃)`. -/
theorem IsData.cutoffFactor_eq_zero_of_le (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {𝒟 : Finset ι}
    {B : Finset T} {A : T → F} {b : T} (hb : b ∈ K.bondsIn (K.baseUnion 𝒟)) (h : t ≤ ν (A b)) :
    D.cutoffFactor K 𝒟 B A = 0 :=
  cutoffFactor_eq_zero D K hb (hD.cutoff_eq_zero b _ h)

/-- The cut-off factor of a pair `(𝐃, P)` vanishes where the field is below `t/2` on a bond of
`P`. -/
theorem IsData.cutoffFactor_eq_zero_of_lt (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {𝒟 : Finset ι}
    {B : Finset T} {A : T → F} {b : T} (hb : b ∈ B) (h : ν (A b) < t / 2) :
    D.cutoffFactor K 𝒟 B A = 0 := by
  rw [cutoffFactor, prod_eq_zero hb (by rw [hD.cutoff_eq_one b _ h, sub_self]), mul_zero]

/-- The cut-off factor of a pair is Borel in the field. -/
theorem IsData.measurable_cutoffFactor (hD : D.IsData Y ν 𝓛 κ E₀ εV t) (𝒟 : Finset ι)
    (B : Finset T) : Measurable fun A : T → F ↦ D.cutoffFactor K 𝒟 B A :=
  (measurable_const.mul (Finset.measurable_prod _ fun b _ ↦
    (hD.measurable_cutoff b).comp (measurable_pi_apply b))).mul
    (Finset.measurable_prod _ fun b _ ↦
      measurable_const.sub ((hD.measurable_cutoff b).comp (measurable_pi_apply b)))

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  (m : ContinuousMultilinearMap ℂ E E')

/-- **The term of a pair is bounded**, uniformly in `λ ∈ 𝓛`: where a bond of `Y₀(𝐃)` is above
the threshold its cut-off vanishes, and below the thresholds on `Y₀(𝐃)` the potentials of the
domains of `𝐃` (`IsData.norm_potential_le`) and the product of the marked factors
(`IsData.exists_norm_map_marked_le`) are bounded. -/
theorem IsData.exists_norm_pairTerm_le (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t)
    (hK : D.IsMarkedOn K) (𝒟 : Finset ι) (B : Finset T) :
    ∃ C, ∀ l ∈ 𝓛, ∀ A, ‖D.pairTerm K m l 𝒟 B A‖ ≤ C := by
  obtain ⟨c, hc⟩ := hD.exists_norm_map_marked_le m
  have hV : ∀ y, ∃ M, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.toDomainGeometry.bonds y, ν (A b) < t) →
      ‖D.potential y l A‖ ≤ M := fun y ↦ ⟨_, fun _ hl _ hA ↦ hD.norm_potential_le y hl hA⟩
  choose M hM using hV
  refine ⟨(∏ y ∈ 𝒟, (Real.exp (M y) + 1)) * max c 0, fun l hl A ↦ ?_⟩
  by_cases hA : ∃ b ∈ K.bondsIn (K.baseUnion 𝒟), t ≤ ν (A b)
  · obtain ⟨b, hb, hbt⟩ := hA
    rw [pairTerm_def, cutoffFactor_eq_zero D K hb (hD.cutoff_eq_zero b _ hbt)]
    simp only [Complex.ofReal_zero, zero_mul, zero_smul, norm_zero]
    exact mul_nonneg (prod_nonneg fun y _ ↦ by positivity) (le_max_right c 0)
  push Not at hA
  have hMa : ‖D.mayerTerm l 𝒟 A‖ ≤ ∏ y ∈ 𝒟, (Real.exp (M y) + 1) := by
    rw [mayerTerm_eq_prod, norm_prod]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun y hy ↦ ?_
    have hy' := hM y l hl A fun b hb ↦ hA b (FluctuationGeometry.bondsIn_mono
      (K.domainCubes_subset_baseUnion hy) hb)
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_exp, norm_one]
    gcongr
    exact (Complex.re_le_norm _).trans hy'
  have hX : ‖m fun G ↦ D.marked G l A‖ ≤ max c 0 :=
    (hc l hl A fun G b hb ↦ hA b (FluctuationGeometry.bondsIn_mono
      ((K.markedCubes_subset_markedUnion (mem_univ G)).trans
        (K.markedUnion_subset_baseUnion 𝒟)) (hK G ▸ hb))).trans (le_max_left c 0)
  have hχ : ‖(D.cutoffFactor K 𝒟 B A : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hD.abs_cutoffFactor_le_one 𝒟 B A
  rw [pairTerm_def, norm_smul, norm_mul]
  calc ‖(D.cutoffFactor K 𝒟 B A : ℂ)‖ * ‖D.mayerTerm l 𝒟 A‖ * ‖m fun G ↦ D.marked G l A‖
      ≤ 1 * (∏ y ∈ 𝒟, (Real.exp (M y) + 1)) * max c 0 := by gcongr
    _ = _ := by ring

/-- **`𝖥(Z₀; ·)` is bounded** (Core, the proof of `lem:fluctuation-identity`), uniformly in
`λ ∈ 𝓛`. -/
theorem IsData.exists_norm_resummedTerm_le [Fintype ι] [DecidableEq T]
    (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t) (hK : D.IsMarkedOn K) (Z₀ : Finset Q) :
    ∃ C, ∀ l ∈ 𝓛, ∀ A, ‖D.resummedTerm K m l Z₀ A‖ ≤ C := by
  choose C hC using fun p : Finset ι × Finset T ↦ hD.exists_norm_pairTerm_le m hK p.1 p.2
  exact ⟨_, fun l hl A ↦ (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ hC p l hl A)⟩

variable [∀ G, FiniteDimensional ℂ (E G)] [∀ G, BorelSpace (E G)]

omit [Fintype T] [Fintype 𝔊] in
/-- **The integrand `𝔠 𝖬_𝐃 𝒳` with a Borel factor `𝔠` is strongly measurable** in the field, for
`λ ∈ 𝓛`. -/
theorem IsData.stronglyMeasurable_factorTerm [Finite 𝔊] (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P}
    (hl : l ∈ 𝓛) {𝔠 : (T → F) → ℂ} (h𝔠 : Measurable 𝔠) (𝒟 : Finset ι) :
    StronglyMeasurable (D.factorTerm m l 𝔠 𝒟) := by
  have hM : Measurable fun A : T → F ↦ D.mayerTerm l 𝒟 A := by
    simp_rw [mayerTerm_eq_prod]
    exact Finset.measurable_prod _ fun y _ ↦
      (Complex.measurable_exp.comp (hD.measurable_potential y l hl)).sub_const 1
  exact (h𝔠.mul hM).stronglyMeasurable.smul (hD.stronglyMeasurable_map_marked m hl)

/-- **The term of a pair is strongly measurable** in the field, for `λ ∈ 𝓛`. -/
theorem IsData.stronglyMeasurable_pairTerm (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P}
    (hl : l ∈ 𝓛) (𝒟 : Finset ι) (B : Finset T) :
    StronglyMeasurable (D.pairTerm K m l 𝒟 B) :=
  hD.stronglyMeasurable_factorTerm m hl
    (Complex.measurable_ofReal.comp (hD.measurable_cutoffFactor 𝒟 B)) 𝒟

/-- **`𝖥(Z₀; ·)` is strongly measurable** in the field (Core, the proof of
`lem:fluctuation-identity`), for `λ ∈ 𝓛`. -/
theorem IsData.stronglyMeasurable_resummedTerm [Fintype ι] [DecidableEq T]
    (hD : D.IsData Y ν 𝓛 κ E₀ εV t) {l : P}
    (hl : l ∈ 𝓛) (Z₀ : Finset Q) : StronglyMeasurable (D.resummedTerm K m l Z₀) := by
  rw [resummedTerm_eq_pairSum]
  exact FluctuationGeometry.pairSum_induction _ (fun _ _ ↦ StronglyMeasurable.add)
    stronglyMeasurable_zero fun 𝒟 B _ _ ↦ hD.stronglyMeasurable_pairTerm m hl 𝒟 B

/-- **`𝖥(Z₀; ·)` is integrable** against every finite measure on the fields, for `λ ∈ 𝓛`. -/
theorem IsData.integrable_resummedTerm [Fintype ι] [DecidableEq T]
    (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t)
    (hK : D.IsMarkedOn K) {l : P} (hl : l ∈ 𝓛) (Z₀ : Finset Q) (μ : Measure (T → F))
    [IsFiniteMeasure μ] : Integrable (D.resummedTerm K m l Z₀) μ := by
  obtain ⟨C, hC⟩ := hD.exists_norm_resummedTerm_le m hK Z₀
  exact Integrable.of_bound (hD.stronglyMeasurable_resummedTerm m hl Z₀).aestronglyMeasurable C
    (Filter.Eventually.of_forall (hC l hl))

/-- **The integral of the integrand is the sum of the integrals of the `𝖥(Z₀)`** (Core, the proof
of `lem:fluctuation-identity`(iv)), against every finite measure, for `λ ∈ 𝓛`. -/
theorem IsData.integral_integrand_eq_sum [Fintype ι] [DecidableEq T] [Fintype Q]
    (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t) (hK : D.IsMarkedOn K) {l : P} (hl : l ∈ 𝓛)
    (μ : Measure (T → F)) [IsFiniteMeasure μ] :
    ∫ A, D.integrand m l A ∂μ = ∑ Z₀ : Finset Q, ∫ A, D.resummedTerm K m l Z₀ A ∂μ := by
  simp_rw [D.integrand_eq_sum_resummedTerm K m l]
  exact integral_finsetSum _ fun Z₀ _ ↦ hD.integrable_resummedTerm m hK hl Z₀ μ

end Analysis

section Gaussian

variable [Fintype T] [Fintype ι] [Fintype 𝔊] [DecidableEq Q] [Fintype Q] [DecidableEq T]
  {K : FluctuationGeometry T ι 𝔊 Q} [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup P] [NormedSpace ℂ P] {D} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t : ℝ}

/-- **`𝖨 = Σ_{Z₀} ∫ 𝖥(Z₀) dμ_Q`** (Core, the proof of `lem:fluctuation-identity`(iv): "by the
second step, the finiteness of all the sums, and (i), `𝖨 = Σ_{Z₀} f(Z₀; (1, …, 1))`", with
`f(Z₀; (1, …, 1)) = ∫ 𝖥(Z₀) dμ_𝖢` by (i)): the fluctuation integral against the Gaussian measure
of a positive definite form is the sum over the unions `Z₀` of cubes of the integrals of the
`𝖥(Z₀)`, for `λ ∈ 𝓛`. -/
theorem IsData.integral_eq_sum_integral_resummedTerm
    (hD : D.IsData K.toDomainGeometry ν 𝓛 κ E₀ εV t) (hK : D.IsMarkedOn K) {l : P} (hl : l ∈ 𝓛)
    {q : QuadraticForm ℝ (T → F)} (hq : q.PosDef) :
    D.integral m q l = ∑ Z₀ : Finset Q, ∫ A, D.resummedTerm K m l Z₀ A ∂gaussianOfForm q :=
  have := isProbabilityMeasure_gaussianOfForm hq
  hD.integral_integrand_eq_sum m hK hl _

end Gaussian

end FluctuationData

end CoreLean.WilsonLoop
