module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Lattice.TraceRepresentative
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
import CoreLean.NC5a
import CoreLean.StepPartsReal
import CoreLean.WilsonLoop.Core.AverageDomain
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary

/-!
# The sources of the divergence error of the relative average

By the local relations of the divergence, `D*_W χQ(U)F = Q'(U)D*_U F + e(F)`. For a function `r`
which vanishes off the cut-off domain this file writes `⟨e(F), r⟩` as `⟨∇_U F, t⟩ + ⟨F, v⟩`, by
transposing in `F` the three parts of `e(F)`: the combination of first differences with the
coefficients `lineCoeff`, the remainder of `(χQ - 𝖥)F`, and `𝔢₀(F)`.

## Main definitions

* `transposeRep`: the transpose of a linear map from families of `0`-forms to functions on a finite
  set, for the pairings with the weights `a⁴` and `b⁴`, at one function.
* `MultiscaleAverages.lineCorrection`, `faceRemainder`, `divergenceRemainder`: the three parts of
  `e(F)`.

## Main statements

* `sum_pair0_transposeRep`, `norm_transposeRep_le`: the identity and the bound of a transpose.
* `MultiscaleAverages.pairForm0_divergence_sub_eq`: the pairing of `e(F)` as a sum of three parts.
* `MultiscaleAverages.IsCollarExtension.exists_pairForm0_divergence_sub_eq`: the sources `t`, `v`,
  with their bounds by `D_W r` and `r`.

## Implementation notes

The extension `V` of a field from the collar of the cut-off domain is used in the bounds only. The
sources are stated for the field `U` itself.

## References

Supplement `prop:form-defect` (“The gauge-fixing part: the sources”), `lem:divergence-relations`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages WalkLocal WilsonLoop
  LatticePaths Blocks BlockHolonomies RelativeAverage RegularAverages BlockPaths PairConcrete
  RetainedUnit Transports ConcretePairing SFBounds SmallFieldBlocks AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-! ### The transpose of a finite sum -/

section Transpose

variable {n : ℕ} [NeZero n] {κ J : Type*} [Fintype κ] [Fintype J]

/-- **The transpose at one function** `ρ` of a linear map `T` from families of `0`-forms to
functions on a finite set `J`, for the pairings with the weights `a⁴` and `b⁴`
(`sum_pair0_transposeRep`). The sources of Supplement `prop:form-defect` are of this form. -/
def transposeRep (a b : ℂ) (T : (κ → Form0 N n) →ₗ[ℂ] (J → Mat)) (ρ : J → Mat) : κ → Form0 N n :=
  pairRep a ((wpair fun _ : J ↦ b ^ 4).flip ρ ∘ₗ T)

/-- The defining identity of `transposeRep`. -/
theorem sum_pair0_transposeRep {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (T : (κ → Form0 N n) →ₗ[ℂ] (J → Mat)) (ρ : J → Mat) (G : κ → Form0 N n) :
    ∑ q, pair0 a (G q) (transposeRep a b T ρ q) = wpair (fun _ : J ↦ b ^ 4) (T G) ρ :=
  sum_pair0_pairRep ha _ G

/-- **The bound of a transpose at one point.** If the image under `T` of each family carried by the
point `(q, x)`, times `ρ`, is at most `K` on the finite set `P` and vanishes off `P`, the transpose
is at most `N (b/a)⁴ #P K` there. -/
theorem norm_transposeRep_le [DecidableEq κ] [DecidableEq J] {a b : ℂ} (ha : a ≠ 0)
    {T : (κ → Form0 N n) →ₗ[ℂ] (J → Mat)} {ρ : J → Mat} {q : κ} {x : Site n} {K : ℝ} (P : Finset J)
    (hT : ∀ (Y : Mat) (i : J), ‖T (Pi.single q (Pi.single x Y)) i‖ * ‖ρ i‖ ≤
      if i ∈ P then K * ‖Y‖ else 0) :
    ‖transposeRep a b T ρ q x‖ ≤ N * (‖b‖ ^ 4 * (#P * K)) / ‖a‖ ^ 4 := by
  refine norm_pairRep_le ha fun Y ↦ ?_
  change ‖∑ i, b ^ 4 * ntr (T (Pi.single q (Pi.single x Y)) i * ρ i)‖ ≤ _
  rw [← mul_sum, norm_mul, norm_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_sum_le_of_le _ fun i _ ↦
    (RetainedNear.norm_ntr_mul_op _ _).trans (hT Y i)).trans_eq ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_assoc]

end Transpose

namespace MultiscaleAverages

variable {h m k j : ℕ}

local notation "Fine" => nn h m k j
local notation "Coarse" => nn h m k (j + 1)
local notation "box" y:arg κ:arg => boxR (up h m k j y) (loD h) (hiD h κ κ)

/-! ### The geometry of the boxes -/

/-- The centres of the two blocks of a bond lie in its box (Supplement
`lem:divergence-relations`). -/
theorem up_mem_boxR (hj : j < k) (y : Site Coarse) (κ : Fin 4) :
    up h m k j y ∈ box y κ ∧ up h m k j (y + unit _ κ) ∈ box y κ := by
  have hself (x : Site Coarse) : up h m k j x ∈ RegB (up h m k j x) h :=
    ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  refine ⟨regB_subset_boxR _ κ (hself y), ?_⟩
  have ht := regB_cPlus_subset_boxR (h := h) (up h m k j y) κ
  rw [cPlus_up hj] at ht
  exact ht (hself _)

/-- The coarse bonds whose boxes can contain a fine site (Supplement
`lem:divergence-relations`). -/
def bondReaders (hj : j < k) (x : Site Fine) : Finset (Fin 4 × Site Coarse) :=
  univ.biUnion fun κ ↦ (readers hj x κ).image (Prod.mk κ)

/-- The ends of the coarse bonds whose boxes can contain a fine site (Supplement
`lem:divergence-relations`). -/
def endReaders (hj : j < k) (x : Site Fine) : Finset (Site Coarse) :=
  univ.biUnion fun κ ↦ (readers hj x κ).image (· + unit _ κ)

private theorem card_biUnion_readers_le {J : Type*} [DecidableEq J] (hj : j < k) (x : Site Fine)
    (f : Fin 4 → Site Coarse → J) : #(univ.biUnion fun κ ↦ (readers hj x κ).image (f κ)) ≤ 8 :=
  (card_biUnion_le_card_mul univ _ 2 fun κ _ ↦ card_image_le.trans card_le_two).trans_eq (by simp)

theorem card_bondReaders_le (hj : j < k) (x : Site Fine) : #(bondReaders hj x) ≤ 8 :=
  card_biUnion_readers_le hj x _

theorem card_endReaders_le (hj : j < k) (x : Site Fine) : #(endReaders hj x) ≤ 8 :=
  card_biUnion_readers_le hj x _

/-- If the box of a coarse bond contains a site, this bond is one of its readers (Supplement
`lem:divergence-relations`). -/
theorem mem_readers_of_mem_boxR (hj : j < k) {x : Site Fine} {y : Site Coarse} {κ : Fin 4}
    (hx : x ∈ box y κ) : y ∈ readers hj x κ := by
  rcases blockIndex_of_inBoxB hj (bm_or_bp_of_mem_boxR (four_mul_add_two_le_nn h m k j hj) hx)
    with e | e <;> simp [readers, e]

theorem mem_bondReaders (hj : j < k) {x : Site Fine} {y : Site Coarse} {κ : Fin 4}
    (hx : x ∈ box y κ) : (κ, y) ∈ bondReaders hj x :=
  mem_biUnion.2 ⟨κ, mem_univ _, mem_image_of_mem _ (mem_readers_of_mem_boxR hj hx)⟩

theorem mem_endReaders (hj : j < k) {x : Site Fine} {y : Site Coarse} {κ : Fin 4}
    (hx : x ∈ boxR (up h m k j (y - unit _ κ)) (loD h) (hiD h κ κ)) : y ∈ endReaders hj x :=
  mem_biUnion.2 ⟨κ, mem_univ _, mem_image.2 ⟨_, mem_readers_of_mem_boxR hj hx, sub_add_cancel _ _⟩⟩

/-! ### The three parts of the error of the divergence -/

section Parts

variable (a : ℂ) (V : Config N (nn h m k j)) (W : Config N (nn h m k (j + 1)))
  (D : Set (Site (nn h m k (j + 1))))

open scoped Classical in
/-- **The main part of `𝔢`** (Supplement `lem:divergence-relations`), read from the gradient field:
`Σ_s a w(c, s) Ad_{V(τ_s)} G_κκ(s)` at the bonds `c = (κ, y)` of `D`, with `w = lineCoeff`, and zero
at the other bonds. -/
def lineCorrection : (Fin 4 × Fin 4 → Form0 N Fine) →ₗ[ℂ] (Fin 4 × Site Coarse → Mat) where
  toFun G p := if p ∈ Form1.bondsIn (· ∈ D) then
    ∑ s, (a * lineCoeff p.1 p.2 s) • Ad (uG V (up h m k j p.2) h s) (G (p.1, p.1) s) else 0
  map_add' G G' := by
    funext p
    simp only [Pi.add_apply]
    split_ifs <;> simp [Ad_add, sum_add_distrib]
  map_smul' c G := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [Ad_smul, smul_sum, smul_comm c]

variable {D} in
theorem lineCorrection_apply_of_mem (G : Fin 4 × Fin 4 → Form0 N Fine) {p : Fin 4 × Site Coarse}
    (hp : p ∈ Form1.bondsIn (· ∈ D)) : lineCorrection a V D G p =
      ∑ s, (a * lineCoeff p.1 p.2 s) • Ad (uG V (up h m k j p.2) h s) (G (p.1, p.1) s) :=
  ite_eq_left hp

variable {D} in
theorem lineCorrection_apply_of_notMem (G : Fin 4 × Fin 4 → Form0 N Fine)
    {p : Fin 4 × Site Coarse} (hp : p ∉ Form1.bondsIn (· ∈ D)) : lineCorrection a V D G p = 0 :=
  ite_eq_right hp

/-- **The remainder of `(χQ - 𝖥)F`** (Supplement `lem:divergence-relations`, the term `𝔢₁`): at the
bonds of `D` it is small with the curvature, at the cut bonds it is `-𝖥F`. -/
def faceRemainder : Form1 N Fine →ₗ[ℂ] (Fin 4 × Site Coarse → Mat) :=
  (LinearEquiv.curry ℂ Mat (Fin 4) (Site Coarse)).symm.toLinearMap ∘ₗ
      ((Form1.restrictOn (· ∈ D)).toLinearMap ∘ₗ Qstep h m k j V - faceAverage h m k j V) -
    lineCorrection a V D ∘ₗ gradULinearMap a V

theorem faceRemainder_apply (F : Form1 N Fine) (p : Fin 4 × Site Coarse) :
    faceRemainder a V D F p =
      (Form1.restrictOn (· ∈ D) (Qstep h m k j V F) - faceAverage h m k j V F) p.1 p.2 -
        lineCorrection a V D (gradU a V F) p := rfl

/-- **The term `𝔢₀`** of Supplement `eq:divergence-relation`, as `D*_W 𝖥F - Q'D*_V F`. -/
def divergenceRemainder : Form1 N Fine →ₗ[ℂ] Form0 N Coarse :=
  Ds1L (a * (2 * h + 1 : ℕ)) W ∘ₗ faceAverage h m k j V - QpStep h m k j V ∘ₗ Ds1L a V

theorem divergenceRemainder_eq (F : Form1 N Fine) (y : Site Coarse) :
    divergenceRemainder a V W F y =
      Ds1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j V F) y - QpStep h m k j V (Ds1 a V F) y -
        Ds1 (a * (2 * h + 1 : ℕ)) W (Qstep h m k j V F - faceAverage h m k j V F) y := by
  have e := congrFun (map_sub (Ds1L (a * (2 * h + 1 : ℕ)) W) (Qstep h m k j V F)
    (faceAverage h m k j V F)) y
  simp only [Ds1L_apply, Pi.sub_apply] at e
  change Ds1 _ W (faceAverage h m k j V F) y - QpStep h m k j V (Ds1 a V F) y = _
  rw [e]
  abel

/-- **The error of the divergence, paired with `r`** (Supplement `eq:gauge-fixing-split-core`): the
divergence is moved to `r`. -/
theorem pairForm0_divergence_sub_eq (F : Form1 N Fine) (r : Form0 N Coarse) :
    pairForm0 (a * (2 * h + 1 : ℕ))
        (Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j V F)) -
          QpStep h m k j V (Ds1 a V F)) r =
      wpair (fun _ ↦ (a * (2 * h + 1 : ℕ)) ^ 4) (lineCorrection a V D (gradU a V F))
          (fun p : Fin 4 × Site Coarse ↦ D0 (a * (2 * h + 1 : ℕ)) W r p.1 p.2) +
        (wpair (fun _ ↦ (a * (2 * h + 1 : ℕ)) ^ 4) (faceRemainder a V D F)
          (fun p : Fin 4 × Site Coarse ↦ D0 (a * (2 * h + 1 : ℕ)) W r p.1 p.2) +
        wpair (fun _ ↦ (a * (2 * h + 1 : ℕ)) ^ 4) (divergenceRemainder a V W F) r) := by
  set b := a * ((2 * h + 1 : ℕ) : ℂ)
  let g := Form1.restrictOn (· ∈ D) (Qstep h m k j V F) - faceAverage h m k j V F
  have h₁ : Ds1 b W (Form1.restrictOn (· ∈ D) (Qstep h m k j V F)) - QpStep h m k j V (Ds1 a V F) =
      Ds1L b W g + divergenceRemainder a V W F := by
    change _ = Ds1L b W (_ - _) + (Ds1L b W (faceAverage h m k j V F) - _)
    rw [map_sub, sub_add_sub_cancel]
    rfl
  have h₂ : pairForm0 b (Ds1L b W g) r = wpair (fun _ ↦ b ^ 4)
      (fun p : Fin 4 × Site Coarse ↦ g p.1 p.2) (fun p ↦ D0 b W r p.1 p.2) := by
    rw [wpair_symm, ← D0L_transpose, pairForm1_symm, pairForm1_apply', wpair_apply,
      Fintype.sum_prod_type]
    rfl
  have h₃ : (fun p : Fin 4 × Site Coarse ↦ g p.1 p.2) =
      lineCorrection a V D (gradU a V F) + faceRemainder a V D F := by
    funext p
    rw [Pi.add_apply, faceRemainder_apply, add_sub_cancel]
  rw [h₁, map_add, LinearMap.add_apply, h₂, h₃, map_add, LinearMap.add_apply, add_assoc]

end Parts

/-! ### The parts at a form carried by one site -/

section Single

variable {a : ℂ} {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
  {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ}

/-- A family carried by one site is at most its value there, and vanishes on the sets which do not
contain the site. -/
private theorem norm_single_single_le {κ : Type*} [DecidableEq κ] {n : ℕ} (q : κ) (x : Site n)
    (X : Mat) (E : Set (Site n)) [Decidable (x ∈ E)] (q' : κ) {z : Site n} (hz : z ∈ E) :
    ‖(Pi.single q (Pi.single x X) : κ → Form0 N n) q' z‖ ≤ if x ∈ E then ‖X‖ else 0 := by
  by_cases hq : q' = q
  · subst hq
    rw [Pi.single_eq_same]
    by_cases hx : z = x
    · subst hx
      rw [Pi.single_eq_same, ite_eq_left hz]
    · rw [Pi.single_eq_of_ne hx, norm_zero]
      split_ifs <;> positivity
  · rw [Pi.single_eq_of_ne hq, Pi.zero_apply, norm_zero]
    split_ifs <;> positivity

/-- The main part of `𝔢` at a gradient field carried by one site (Supplement
`lem:divergence-relations`): at most two bonds read it, with coefficients of total size `|a| L`. -/
theorem norm_lineCorrection_single_mul_le (hj : j < k) (hV : V.IsGaugeField)
    {ρ : Fin 4 × Site Coarse → Mat} {P : ℝ} (hP : 0 ≤ P) {x : Site Fine}
    (hρ : ∀ κ, ∀ y ∈ D, x ∈ box y κ → ‖ρ (κ, y)‖ ≤ P) (q : Fin 4 × Fin 4) (X : Mat)
    (p : Fin 4 × Site Coarse) :
    ‖lineCorrection a V D (Pi.single q (Pi.single x X)) p‖ * ‖ρ p‖ ≤
      if p ∈ bondReaders hj x then ‖a‖ * (2 * h + 1 : ℕ) * P * ‖X‖ else 0 := by
  have h₀ : (0 : ℝ) ≤ if p ∈ bondReaders hj x then ‖a‖ * (2 * h + 1 : ℕ) * P * ‖X‖ else 0 := by
    split_ifs <;> positivity
  obtain ⟨κ, y⟩ := p
  by_cases hp : (κ, y) ∈ Form1.bondsIn (· ∈ D)
  swap
  · rwa [lineCorrection_apply_of_notMem a V _ hp, norm_zero, zero_mul]
  rw [lineCorrection_apply_of_mem a V _ hp, sum_eq_single x (fun z _ hz ↦ ?_) (by simp)]
  swap
  · have := norm_single_single_le q x X {z} (κ, κ) rfl
    rw [ite_eq_right (by simpa using Ne.symm hz)] at this
    rw [norm_le_zero_iff.1 this]
    simp [Ad]
  by_cases hc : lineCoeff κ y x = 0
  · rwa [hc, mul_zero, zero_smul, norm_zero, zero_mul]
  have hx : x ∈ box y κ := by
    obtain ⟨v, i, hi, rfl⟩ := exists_of_lineCoeff_ne_zero hc
    exact ofs_mem_boxR (offP_inM h v) (by omega)
  have hw : ‖lineCoeff κ y x‖ ≤ (2 * h + 1 : ℕ) :=
    (single_le_sum (f := fun s ↦ ‖lineCoeff κ y s‖) (fun _ _ ↦ norm_nonneg _)
      (mem_univ x)).trans (sum_norm_lineCoeff_le κ y)
  have hX := norm_single_single_le q x X Set.univ (κ, κ) (Set.mem_univ x)
  rw [ite_eq_left (Set.mem_univ x)] at hX
  have hu := SupportCont.opNorm_Ad_unitary (hol_unitary' V hV
    (stair (up h m k j y) (AxialReference.rep (up h m k j y) h x) [0, 1, 2, 3] 0))
    ((Pi.single q (Pi.single x X) : Fin 4 × Fin 4 → Form0 N Fine) (κ, κ) x)
  rw [ite_eq_left (mem_bondReaders hj hx), norm_smul, norm_mul, uG, hu]
  calc _ ≤ ‖a‖ * (2 * h + 1 : ℕ) * ‖X‖ * P := by
        gcongr
        exact hρ κ y hp.1 hx
    _ = _ := by ring

namespace IsCollarExtension

/-- The site `x` is near each end of a coarse bond whose box contains it. -/
private theorem dinf_up_le (hj : j < k) {x : Site Fine} {y : Site Coarse} {κ : Fin 4}
    (hx : x ∈ box y κ) : dinf x (up h m k j y) ≤ 4 * h + 1 ∧
      dinf x (up h m k j (y + unit _ κ)) ≤ 4 * h + 1 :=
  ⟨dinf_le_four_mul_add_one_of_mem_plaqBox hx (up_mem_boxR hj y κ).1,
    dinf_le_four_mul_add_one_of_mem_plaqBox hx (up_mem_boxR hj y κ).2⟩

/-- A bond with an end in `D` lies near a site of `D`. -/
private theorem exists_mem_near (hj : j < k) {y : Site Coarse} {κ : Fin 4}
    (hy : y ∈ D ∨ y + unit _ κ ∈ D) :
    ∃ y₀ ∈ D, dinf (up h m k j y) (up h m k j y₀) ≤ 8 * (2 * h + 1) := by
  rcases hy with hy | hy
  · exact ⟨y, hy, by simp⟩
  · exact ⟨_, hy, (dinf_up_le hj (up_mem_boxR hj y κ).1).2.trans (by omega)⟩

/-- The plaquettes in the box of a bond with an end in `D` are small. -/
theorem plaqBound_box_of_end (H : IsCollarExtension U V W D Y ω) (hj : j < k) {y : Site Coarse}
    {κ : Fin 4} (hy : y ∈ D ∨ y + unit _ κ ∈ D) : PlaqBoundHS V (box y κ) ω := by
  obtain ⟨y₀, hy₀, hd⟩ := exists_mem_near hj hy
  exact H.plaqBound_box hy₀ (x := up h m k j y₀) (by simp) hd κ κ

/-- The coarse field is the average of the extension at a bond with an end in `D`. -/
theorem average_of_end (H : IsCollarExtension U V W D Y ω) (hj : j < k) {y : Site Coarse}
    {κ : Fin 4} (hy : y ∈ D ∨ y + unit _ κ ∈ D) : W κ y = avgM V (up h m k j y) κ h := by
  obtain ⟨y₀, hy₀, hd⟩ := exists_mem_near hj hy
  exact H.average_near hy₀ (x := up h m k j y₀) (by simp) hd κ

/-- The coarse field is unitary at a bond with an end in `D`. -/
theorem isU_of_end (H : IsCollarExtension U V W D Y ω) (hj : j < k)
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) {y : Site Coarse} {κ : Fin 4}
    (hy : y ∈ D ∨ y + unit _ κ ∈ D) : IsU (W κ y) := by
  rw [H.average_of_end hj hy]
  exact avgM_mem_unitaryGroup H.isGaugeField (loopsGood_of_plaqBoundHS H.isGaugeField
    ((H.plaqBound_box_of_end hj hy).mono (Set.union_subset (regB_subset_boxR _ κ)
      (regB_cPlus_subset_boxR _ κ)) le_rfl) (by linarith))

/-- The first difference of a function which vanishes off `D`, at a bond whose box contains `x`, by
its values at the sites of `D` near `x`. -/
theorem norm_D0_le_of_mem_boxR (H : IsCollarExtension U V W D Y ω) (hj : j < k)
    (hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * ω ≤ 1) (b : ℂ) {r : Form0 N Coarse}
    (hr : ∀ y ∉ D, r y = 0) {R : ℝ} (hR : 0 ≤ R) {x : Site Fine}
    (hx : ∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 → ‖r y‖ ≤ R) {y : Site Coarse} {κ : Fin 4}
    (hy : y ∈ D ∨ y + unit _ κ ∈ D) (hxy : x ∈ box y κ) :
    ‖D0 b W r κ y‖ ≤ 2 * ‖b‖⁻¹ * R := by
  have hr' {y'} (hd : dinf x (up h m k j y') ≤ 4 * h + 1) : ‖r y'‖ ≤ R := by
    by_cases hy' : y' ∈ D
    · exact hx y' hy' hd
    · rwa [hr y' hy', norm_zero]
  rw [D0, Dfw, norm_smul, norm_inv]
  calc _ ≤ ‖b‖⁻¹ * (R + R) := by
        refine mul_le_mul_of_nonneg_left (norm_sub_le_of_le ?_ (hr' (dinf_up_le hj hxy).1))
          (by positivity)
        rw [SupportCont.opNorm_Ad_unitary (H.isU_of_end hj hω hy)]
        exact hr' (dinf_up_le hj hxy).2
    _ = _ := by ring

end IsCollarExtension

/-- **The remainder of `(χQ - 𝖥)F`** at a bond with an end in `D` (Supplement
`lem:divergence-relations`, the bound of `𝔢₁`): small with the curvature at the bonds of `D`, and
bounded at the cut bonds. -/
theorem IsCollarExtension.exists_norm_faceRemainder_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {F : Form1 N (nn h m k j)} {κ : Fin 4} {y : Site (nn h m k (j + 1))}
        {M q : ℝ}, 0 ≤ M → (y ∈ D ∨ y + unit _ κ ∈ D) → ω ≤ q →
      (∀ ρ, ∀ z ∈ boxR (up h m k j y) (loD h) (hiD h κ κ), ‖F ρ z‖ ≤ M) →
      ((κ, y) ∈ Form1.bondsIn (· ∈ D) ∨ M = 0 ∨ 1 ≤ q) →
      ‖faceRemainder a V D F (κ, y)‖ ≤ (C + 1) * q * M := by
  obtain ⟨c, C, hc, hC, hQ⟩ := exists_norm_Qstep_sub_faceAverage_sub_le N h
  obtain ⟨c', hc', hsmall⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c c', C, by positivity, hC, ?_⟩
  intro m k j hj hn U V W D Y ω H hω hωc a ha F κ y M q hM hy hq hF hs
  obtain ⟨hc₁, hc₂⟩ := le_min_iff.1 hωc
  have hp := H.plaqBound_box_of_end hj hy
  have hq₀ := hω.trans hq
  rw [faceRemainder_apply, Pi.sub_apply, Pi.sub_apply]
  by_cases hb : (κ, y) ∈ Form1.bondsIn (· ∈ D)
  · rw [Form1.restrictOn_apply_of_mem _ hb, lineCorrection_apply_of_mem a V _ hb]
    refine (hQ hj hn H.isGaugeField ha hω hc₁ hM hp fun ρ z hz _ ↦ hF ρ z hz).trans ?_
    gcongr
    linarith
  · rw [Form1.restrictOn_apply_of_notMem _ hb, lineCorrection_apply_of_notMem a V _ hb, sub_zero,
      zero_sub, norm_neg]
    refine (MultiscaleAverages.norm_faceAverage_le (trans_unitary (G := unitaryGauge) H.isGaugeField
      (goodAt_of_plaqBoundHS H.isGaugeField (hp.mono (regB_subset_boxR _ κ) le_rfl)
        (hsmall ω hω hc₂).2)) fun z hz ↦ hF κ z (regB_subset_boxR _ κ hz)).trans ?_
    rcases hs.resolve_left hb with rfl | hq₁
    · rw [mul_zero]
    · exact le_mul_of_one_le_left hM (by nlinarith)

/-- **The term `𝔢₀` at a form carried by one site** (Supplement `lem:divergence-relations`), times a
function which is at most `R` at the sites of `D` near this site and vanishes off `D`. -/
theorem IsCollarExtension.exists_norm_divergenceRemainder_single_mul_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ (a : ℂ) {r : Form0 N (nn h m k (j + 1))}, (∀ y ∉ D, r y = 0) →
      ∀ {x : Site (nn h m k j)} {R : ℝ}, 0 ≤ R →
      (∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 → ‖r y‖ ≤ R) →
      ∀ (μ : Fin 4) (X : Matrix (Fin N) (Fin N) ℂ) (y : Site (nn h m k (j + 1))),
      ‖divergenceRemainder a V W (Pi.single μ (Pi.single x X)) y‖ * ‖r y‖ ≤
        if y ∈ endReaders hj x then C * ω * ‖a‖⁻¹ * R * ‖X‖ else 0 := by
  classical
  obtain ⟨c, C, hc, hC, hD⟩ := exists_norm_Ds1_sub_le N h
  refine ⟨c, C, hc, hC, ?_⟩
  intro m k j hj hn U V W D Y ω H hω hωc a r hr x R hR hx μ X y
  have h₀ : (0 : ℝ) ≤ if y ∈ endReaders hj x then C * ω * ‖a‖⁻¹ * R * ‖X‖ else 0 := by
    split_ifs <;> positivity
  by_cases hy : y ∈ D
  swap
  · rwa [hr y hy, norm_zero, mul_zero]
  let E : Set (Site (nn h m k j)) :=
    {z | ∃ κ, z ∈ boxR (up h m k j (y - unit _ κ)) (loD h) (hiD h κ κ)}
  have hend (κ : Fin 4) : y - unit _ κ ∈ D ∨ y - unit _ κ + unit _ κ ∈ D :=
    .inr (by rwa [sub_add_cancel])
  have hT := hD hj hn H.isGaugeField (V' := W) (v := Pi.single μ (Pi.single x X)) (y := y) a hω hωc
    (M := if x ∈ E then ‖X‖ else 0) (by split_ifs <;> positivity)
    (fun κ ↦ H.plaqBound_box_of_end hj (hend κ)) (fun κ ↦ H.average_of_end hj (hend κ))
    fun κ z hz ↦ norm_single_single_le μ x X E κ ⟨κ, hz⟩
  rw [divergenceRemainder_eq]
  by_cases hxE : x ∈ E
  · obtain ⟨κ, hκ⟩ := hxE
    have hd := (dinf_up_le hj hκ).2
    rw [sub_add_cancel] at hd
    rw [ite_eq_left ⟨κ, hκ⟩] at hT
    rw [ite_eq_left (mem_endReaders hj hκ), mul_right_comm _ R]
    exact mul_le_mul hT (hx y hy hd) (norm_nonneg _) (by positivity)
  · rw [ite_eq_right hxE, mul_zero] at hT
    rwa [norm_le_zero_iff.1 hT, norm_zero, zero_mul]

/-- The constant of a transpose between the lattices of the spacings `a` and `La`. -/
private theorem transpose_const_le {a : ℂ} (ha : a ≠ 0) (N L : ℕ) {n : ℕ} (hn : n ≤ 8) {K : ℝ}
    (hK : 0 ≤ K) : N * (‖a * L‖ ^ 4 * (n * K)) / ‖a‖ ^ 4 ≤ 8 * N * (L : ℝ) ^ 4 * K := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  rw [norm_mul, Complex.norm_natCast, mul_pow, div_le_iff₀ (by positivity)]
  calc _ = (n : ℝ) * (N * L ^ 4 * K * ‖a‖ ^ 4) := by ring
    _ ≤ 8 * (N * L ^ 4 * K * ‖a‖ ^ 4) := by gcongr
    _ = _ := by ring

/-- The source of `∇_U F`: the transpose of `lineCorrection` at the first differences of `r`. -/
private theorem norm_transposeRep_lineCorrection_le (hj : j < k) (hV : V.IsGaugeField) (ha : a ≠ 0)
    {ρ : Fin 4 × Site Coarse → Mat} {x : Site Fine} {P : ℝ} (hP : 0 ≤ P)
    (hρ : ∀ κ, ∀ y ∈ D, x ∈ box y κ → ‖ρ (κ, y)‖ ≤ P) (q : Fin 4 × Fin 4) :
    ‖transposeRep a (a * (2 * h + 1 : ℕ)) (lineCorrection a V D) ρ q x‖ ≤
      8 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 * (‖a‖ * (2 * h + 1 : ℕ) * P) :=
  (norm_transposeRep_le ha (bondReaders hj x)
    (norm_lineCorrection_single_mul_le hj hV hP hρ q)).trans
    (transpose_const_le ha N _ (card_bondReaders_le hj x) (by positivity))

/-- The remainder of `(χQ - 𝖥)F` at a form carried by one site, times the first difference of `r`
(Supplement `prop:form-defect`): only the bonds whose boxes contain the site contribute. -/
private theorem IsCollarExtension.exists_norm_faceRemainder_single_mul_le (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {r : Form0 N (nn h m k (j + 1))}, (∀ y ∉ D, r y = 0) →
      ∀ {x : Site (nn h m k j)} {R q : ℝ}, 0 ≤ R → ω ≤ q →
      ((∀ y, dinf x (up h m k j y) ≤ 4 * h + 1 → y ∈ D) ∨ 1 ≤ q) →
      (∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 → ‖r y‖ ≤ R) →
      ∀ (μ : Fin 4) (X : Matrix (Fin N) (Fin N) ℂ) (p : Fin 4 × Site (nn h m k (j + 1))),
      ‖faceRemainder a V D (Pi.single μ (Pi.single x X)) p‖ *
          ‖D0 (a * (2 * h + 1 : ℕ)) W r p.1 p.2‖ ≤
        if p ∈ bondReaders hj x then C * q * (2 * ‖a‖⁻¹ * R) * ‖X‖ else 0 := by
  classical
  obtain ⟨c₁, C, hc₁, hC, hface⟩ := exists_norm_faceRemainder_le N h
  obtain ⟨c₂, hc₂, hsmall⟩ := exists_axialGauge_threshold N h one_pos
  refine ⟨min c₁ c₂, C + 1, by positivity, by positivity, ?_⟩
  rintro m k j hj hn U V W D Y ω H hω hωc a ha r hr x R q hR hq hs hx μ X ⟨κ, y⟩
  obtain ⟨hω₁, hω₂⟩ := le_min_iff.1 hωc
  have hq₀ := hω.trans hq
  have hb : ‖a * ((2 * h + 1 : ℕ) : ℂ)‖⁻¹ ≤ ‖a‖⁻¹ := by
    rw [norm_mul, Complex.norm_natCast]
    exact inv_anti₀ (norm_pos_iff.2 ha) (le_mul_of_one_le_right (norm_nonneg _)
      (by exact_mod_cast Nat.succ_pos (2 * h)))
  have h₀ : (0 : ℝ) ≤ if (κ, y) ∈ bondReaders hj x then
      (C + 1) * q * (2 * ‖a‖⁻¹ * R) * ‖X‖ else 0 := by split_ifs <;> positivity
  by_cases hy : y ∈ D ∨ y + unit _ κ ∈ D
  swap
  · obtain ⟨hy₁, hy₂⟩ := not_or.1 hy
    have : D0 (a * (2 * h + 1 : ℕ)) W r κ y = 0 := by simp [D0, Dfw, hr y hy₁, hr _ hy₂, Ad]
    rwa [this, norm_zero, mul_zero]
  by_cases hxE : x ∈ boxR (up h m k j y) (loD h) (hiD h κ κ)
  · have hF := hface hj hn H hω hω₁ ha (F := Pi.single μ (Pi.single x X)) (norm_nonneg X) hy hq
      (fun ν z hz ↦ (norm_single_single_le μ x X _ ν hz).trans_eq (ite_eq_left hxE))
      (hs.imp (fun hi ↦ ⟨hi _ (dinf_up_le hj hxE).1, hi _ (dinf_up_le hj hxE).2⟩) .inr)
    rw [ite_eq_left (mem_bondReaders hj hxE), mul_right_comm _ _ ‖X‖]
    refine mul_le_mul hF ((H.norm_D0_le_of_mem_boxR hj (hsmall ω hω hω₂).2 _ hr hR hx hy
      hxE).trans ?_) (norm_nonneg _) (by positivity)
    gcongr
  · have hF := hface hj hn H hω hω₁ ha (F := Pi.single μ (Pi.single x X)) le_rfl hy hq
      (fun ν z hz ↦ (norm_single_single_le μ x X _ ν hz).trans_eq (ite_eq_right hxE))
      (.inr (.inl rfl))
    rw [mul_zero] at hF
    rwa [norm_le_zero_iff.1 hF, norm_zero, zero_mul]

/-- The identity of the sources: transposing the three parts of `e(F)`. The gradient on the right is
that of `U`, which agrees with the extension `V` where `t` does not vanish. -/
private theorem IsCollarExtension.pairForm0_divergence_sub_eq_transposeRep
    (H : IsCollarExtension U V W D Y ω) (hn : 4 * h + 4 ≤ Fine) (ha : a ≠ 0) {r : Form0 N Coarse}
    (hr : ∀ y ∉ D, r y = 0)
    {ρ : Fin 4 × Site Coarse → Mat} (hρ : ρ = fun p ↦ D0 (a * (2 * h + 1 : ℕ)) W r p.1 p.2)
    {t : Fin 4 × Fin 4 → Form0 N Fine}
    (ht : t = transposeRep a (a * (2 * h + 1 : ℕ)) (lineCorrection a V D) ρ)
    (ht₀ : ∀ x, (∀ y ∈ D, ¬dinf x (up h m k j y) ≤ 4 * h + 1) → ∀ q, t q x = 0)
    (F : Form1 N Fine) :
    pairForm0 (a * (2 * h + 1 : ℕ))
        (Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U F)) -
          QpStep h m k j U (Ds1 a U F)) r =
      (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t (μ, ν))) +
        pairForm1 a F (transposeRep a (a * (2 * h + 1 : ℕ)) (faceRemainder a V D) ρ +
          transposeRep a (a * (2 * h + 1 : ℕ)) (divergenceRemainder a V W) r) := by
  have e₁ : pairForm0 (a * (2 * h + 1 : ℕ))
        (Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U F)) -
          QpStep h m k j U (Ds1 a U F)) r =
      pairForm0 (a * (2 * h + 1 : ℕ))
        (Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j V F)) -
          QpStep h m k j V (Ds1 a V F)) r := by
    rw [restrictOn_Qstep_congr (fun t ht x hx ↦ H.collar t ht x (hx.trans (by omega)))
      (by omega) H.eqOn]
    refine sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y ∈ D
    · rw [Pi.sub_apply, Pi.sub_apply, H.QpStep_Ds1_eq (by omega) hy]
    · rw [hr y hy, mul_zero, mul_zero]
  have e₂ : ∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t (μ, ν)) =
      ∑ q, pair0 a (gradU a V F q) (t q) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ ?_
    by_cases hx : ∃ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1
    · obtain ⟨y, hy, hxy⟩ := hx
      rw [H.gradU_eq hy (x := up h m k j y) (by simp) (hxy.trans (by omega))]
    · rw [ht₀ x (fun y hy hxy ↦ hx ⟨y, hy, hxy⟩), mul_zero, mul_zero]
  have e₃ (v₁ v₂ : Form1 N Fine) : pairForm1 a F (v₁ + v₂) =
      (∑ μ, pair0 a (F μ) (v₁ μ)) + ∑ μ, pair0 a (F μ) (v₂ μ) := by
    rw [map_add, pairForm1_apply, pairForm1_apply]
    rfl
  rw [e₁, e₂, e₃, ht, sum_pair0_transposeRep ha, sum_pair0_transposeRep ha,
    sum_pair0_transposeRep ha, hρ]
  exact pairForm0_divergence_sub_eq a V W D F r

/-- **The sources of `⟨e(F), r⟩`** (Supplement `prop:form-defect`, “The gauge-fixing part: the
sources”), with `e(F) = D*_W χQ(U)F - Q'(U)D*_U F` and a function `r` which vanishes off the
cut-off domain `D`. There are fields `t`, `v` with `⟨e(F), r⟩ = ⟨∇_U F, t⟩ + ⟨F, v⟩` for every
`F`. At a site `x`, `t` is at most `C |a| sup ‖D_W r‖`, and `v` is at most `C q |a|⁻¹ sup ‖r‖`, the
suprema over the sites of `D` near `x`; here `q = ω` is allowed if all sites near `x` belong to
`D`, and `q = max ω 1` in general. -/
theorem IsCollarExtension.exists_pairForm0_divergence_sub_eq (N h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {a : ℂ}, a ≠ 0 → ∀ {r : Form0 N (nn h m k (j + 1))}, (∀ y ∉ D, r y = 0) →
      ∃ (t : Form2 N (nn h m k j)) (v : Form1 N (nn h m k j)),
        (∀ F : Form1 N (nn h m k j),
          pairForm0 (a * (2 * h + 1 : ℕ))
              (Ds1 (a * (2 * h + 1 : ℕ)) W (Form1.restrictOn (· ∈ D) (Qstep h m k j U F)) -
                QpStep h m k j U (Ds1 a U F)) r =
            (∑ μ, ∑ ν, pair0 a (gradU a U F (μ, ν)) (t μ ν)) + pairForm1 a F v) ∧
        ∀ x : Site (nn h m k j),
          (∀ P : ℝ, 0 ≤ P → (∀ κ, ∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 →
              ‖D0 (a * (2 * h + 1 : ℕ)) W r κ y‖ ≤ P) → ∀ μ ν, ‖t μ ν x‖ ≤ C * ‖a‖ * P) ∧
          ∀ R q : ℝ, 0 ≤ R → ω ≤ q →
            ((∀ y, dinf x (up h m k j y) ≤ 4 * h + 1 → y ∈ D) ∨ 1 ≤ q) →
            (∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 → ‖r y‖ ≤ R) →
            ∀ μ, ‖v μ x‖ ≤ C * q * ‖a‖⁻¹ * R := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hface⟩ := exists_norm_faceRemainder_single_mul_le N h
  obtain ⟨c₂, C₂, hc₂, hC₂, hdiv⟩ := exists_norm_divergenceRemainder_single_mul_le N h
  set K : ℝ := 8 * N * ((2 * h + 1 : ℕ) : ℝ) ^ 4 with hK
  have hK₀ : 0 ≤ K := by positivity
  refine ⟨min c₁ c₂, K * (2 * h + 1 : ℕ) + K * (C₁ * 2 + C₂) + 1, by positivity, by positivity, ?_⟩
  intro m k j hj hn U V W D Y ω H hω hωc a ha r hr
  obtain ⟨hω₁, hω₂⟩ := le_min_iff.1 hωc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Fin 4 × Site (nn h m k (j + 1)) → Matrix (Fin N) (Fin N) ℂ,
    ρ = fun p ↦ D0 (a * (2 * h + 1 : ℕ)) W r p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = transposeRep a (a * (2 * h + 1 : ℕ)) (lineCorrection a V D) ρ :=
    ⟨_, rfl⟩
  have hτ (x) {P : ℝ} (hP : 0 ≤ P) (hx : ∀ κ, ∀ y ∈ D, dinf x (up h m k j y) ≤ 4 * h + 1 →
      ‖D0 (a * (2 * h + 1 : ℕ)) W r κ y‖ ≤ P) (q) : ‖t q x‖ ≤ K * (‖a‖ * (2 * h + 1 : ℕ) * P) := by
    rw [ht]
    refine norm_transposeRep_lineCorrection_le hj H.isGaugeField ha hP (fun κ y hy hxy ↦ ?_) q
    rw [hρ]
    exact hx κ y hy (dinf_up_le hj hxy).1
  refine ⟨fun μ ν ↦ t (μ, ν), _, fun F ↦ H.pairForm0_divergence_sub_eq_transposeRep hn ha hr hρ ht
    (fun x hx q ↦ ?_) F, fun x ↦ ⟨fun P hP hx μ ν ↦ (hτ x hP hx (μ, ν)).trans ?_,
      fun R q hR hq hs hx μ ↦ ?_⟩⟩
  · have h₀ := hτ x le_rfl (fun κ y hy hxy ↦ absurd hxy (hx y hy)) q
    rwa [mul_zero, mul_zero, norm_le_zero_iff] at h₀
  · have : 0 ≤ (K * (C₁ * 2 + C₂) + 1) * (‖a‖ * P) := by positivity
    linarith
  · have hq₀ := hω.trans hq
    have h₁ := (norm_transposeRep_le ha (bondReaders hj x) (T := faceRemainder a V D) (ρ := ρ)
      (q := μ) (x := x) fun X p ↦ by
        rw [hρ]; exact hface hj hn H hω hω₁ ha hr hR hq hs hx μ X p).trans
      (transpose_const_le ha N (2 * h + 1) (card_bondReaders_le hj x) (by positivity))
    have h₂ := (norm_transposeRep_le ha (endReaders hj x)
      (hdiv hj hn H hω hω₂ a hr hR hx μ)).trans
      (transpose_const_le ha N (2 * h + 1) (card_endReaders_le hj x) (by positivity))
    rw [← hK] at h₁ h₂
    have h₃ : C₂ * ω * ‖a‖⁻¹ * R ≤ C₂ * q * ‖a‖⁻¹ * R := by gcongr
    have h₄ : 0 ≤ (K * (2 * h + 1 : ℕ) + 1) * (q * ‖a‖⁻¹ * R) := by positivity
    refine (norm_add_le _ _).trans ?_
    linarith [add_le_add h₁ h₂, mul_le_mul_of_nonneg_left h₃ hK₀]

end Single

end MultiscaleAverages

end CoreLean
