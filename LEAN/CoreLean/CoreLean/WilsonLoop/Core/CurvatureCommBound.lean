module

public import CoreLean.CovariantDifferenceBounds
public import CoreLean.WilsonLoop.Core.CurvatureReader
import CoreLean.WilsonLoop.Core.StraightFaceLift

/-!
# The bound of the commutator sources

Supplement, `lem:curvature-term`, "The commutator terms": the sources `s'₁ = commSource1On` and
`s'₀ = commSource0On` of the commutator summand of the polarised Hessian are bounded at a fine
site `s` of the shell `ℓ` by `C α (L a ℓ / J²)(P + ℓ⁻¹ M)`, with `M`, `P` bounds of `B` and of
`∇_V B` near `s`.

## Main statements

* `imPartL`: the anti-Hermitian part divided by `i`, `Z ↦ (Z - Zᴴ)/(2i)`, as a real linear map
  (Mathlib's `imaginaryPart`, `imPartL_eq_imaginaryPart`). It maps `W - 1` to `imW W` for a
  unitary `W` and commutes with the transported mean `meanTransport`.
* `exists_norm_imW_plaq_sub_meanTransport_le`: the curvature remainder of
  `lem:average-curvature` before any projection to the Lie algebra.
* `norm_commSource1On_le`, `norm_commSource0On_le`: the sources at one site, by the values of
  their functionals on the forms carried by that site (`norm_pairRep_le`), from bounds of the
  readers in the boxes which contain it.
* `exists_commSourceOn_shell_bound`: the bound of `lem:curvature-term` for the commutator sources.

## Implementation notes

Every reader of a site lies in the box of a coarse plaquette which contains the site, and these
plaquettes are among the four `plaqReaders` of each plane. The value differences are split by
`valDiff_eq_valKernel_add_valRem`: the kernel has weight `4a₀` (`norm_valKernel_le`), the
remainder is `O(ω sup ‖·‖)` (`exists_norm_valRem_le`). The coarse values `Q(V)B` at a plaquette are
bounded through the same split. All reads lie within `2a₀` of the site.

## References

Supplement `eq:two-form-average`, `lem:divergence-relations`, `lem:average-curvature`,
`lem:curvature-term`; Core `prop:regular-averages`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix ComplexStarModule
open Finset

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths RegularAverages BlockHolonomies Transports WilsonLoop AverageHolo
  RelativeAverage RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The commutator form of Core `eq:hessian-form` paired with a matrix: each value enters at most
twelve times. -/
theorem norm_ntr_commPBil_mul_le {P Q : Fin 4 → Mat} {W : Mat} {p q : ℝ}
    (hP : ∀ i, ‖P i‖ ≤ p) (hQ : ∀ i, ‖Q i‖ ≤ q) :
    ‖ntr (commPBil P Q * W)‖ ≤ 12 * p * q * ‖W‖ := by
  refine (RetainedNear.norm_ntr_mul_op _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have hp : 0 ≤ p := (norm_nonneg _).trans (hP 0)
  refine (norm_commPBil_le hP).trans ?_
  have := add_le_add (add_le_add (add_le_add (hQ 0) (hQ 1)) (hQ 2)) (hQ 3)
  nlinarith

/-! ## The imaginary part -/

/-- **The anti-Hermitian part divided by `i`**, `Z ↦ (Z - Zᴴ)/(2i)`, as a real linear map: Mathlib's
`imaginaryPart` (`imPartL_eq_imaginaryPart`), with values in the matrices. -/
def imPartL : Mat →ₗ[ℝ] Mat where
  toFun Z := (1 / (2 * Complex.I) : ℂ) • (Z - Zᴴ)
  map_add' Z Z' := by rw [Matrix.conjTranspose_add, add_sub_add_comm, smul_add]
  map_smul' c Z := by
    rw [Matrix.conjTranspose_smul, star_trivial, ← smul_sub, smul_comm, RingHom.id_apply]

theorem imPartL_apply (Z : Mat) : imPartL Z = (1 / (2 * Complex.I) : ℂ) • (Z - Zᴴ) := rfl

theorem imPartL_eq_imaginaryPart (Z : Mat) : imPartL Z = (ℑ Z : Mat) := by
  rw [imaginaryPart_apply_coe, imPartL_apply, ← Complex.coe_smul, smul_smul,
    Matrix.star_eq_conjTranspose]
  congr 1
  rw [div_eq_iff (by simp)]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- `imW W` is the value of `imPartL` at `W - 1`, for a unitary `W`. -/
theorem imPartL_sub_one {W : GLN} (hW : (W : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    imPartL ((W : Mat) - 1) = imW W := by
  rw [imPartL_apply, imW, inv_coe_unitary hW, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    sub_sub_sub_cancel_right]

theorem norm_imPartL_le (Z : Mat) : ‖imPartL Z‖ ≤ ‖Z‖ := by
  rw [imPartL_eq_imaginaryPart]
  exact imaginaryPart.norm_le Z

/-- `imPartL` commutes with the adjoint action of a unitary matrix. -/
theorem imPartL_Ad {u : GLN} (hu : (u : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Z : Mat) :
    imPartL (Ad u Z) = Ad u (imPartL Z) := by
  have h : (Ad u Z)ᴴ = Ad u Zᴴ := by
    simp only [Ad, inv_coe_unitary hu, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [imPartL_apply, imPartL_apply, h, ← Ad_sub, Ad_smul]

/-- `imPartL` commutes with the transported mean of a gauge field. -/
theorem imPartL_meanTransport {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {U : Config N n}
    (hU : U.IsGaugeField) (y₀ : Site n) (μ ν : Fin 4) (h L : ℕ) (off : ι → Fin 4 → ℤ)
    (f : Site n → Mat) :
    imPartL (meanTransport U y₀ μ ν h L off f) =
      meanTransport U y₀ μ ν h L off fun z ↦ imPartL (f z) := by
  rw [meanTransport, map_inv_natCast_smul imPartL ℂ ℂ]
  simp only [map_sum, imPartL_Ad (hol_unitary' U hU _), meanTransport, uG]

/-- The values of a form at the four bonds of a plaquette, transported, are at most a bound of the
form on the bonds of a set which contains the corners. -/
theorem norm_pexp_le_of_plaqIn {n : ℕ} {U : Config N n} (hU : U.IsGaugeField) {A : Form1 N n}
    {R : Set (Site n)} {M : ℝ} (hA : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → ‖A ρ z‖ ≤ M)
    {μ ν : Fin 4} {x : Site n} (hx : PlaqIn R μ ν x) (i : Fin 4) : ‖pexp A U μ ν x i‖ ≤ M := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
  fin_cases i
  · simpa [pexp] using hA μ x h₀ h₁
  · simpa [pexp, SupportCont.opNorm_Ad_unitary (hU μ x)] using hA ν _ h₁ h₃
  · simpa [pexp, SupportCont.opNorm_Ad_unitary (hU ν x), Ad_neg] using
      hA μ _ h₂ (by rwa [add_right_comm])
  · simpa [pexp] using hA ν x h₀ h₂

/-- A form which vanishes on the bonds of a set which contains the corners of a plaquette has
vanishing values there. -/
theorem pexp_eq_zero_of_plaqIn {n : ℕ} {U : Config N n} {A : Form1 N n} {R : Set (Site n)}
    (hA : ∀ ρ z, z ∈ R → z + unit n ρ ∈ R → A ρ z = 0) {μ ν : Fin 4} {x : Site n}
    (hx : PlaqIn R μ ν x) : pexp A U μ ν x = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
  funext i
  fin_cases i
  · simp [pexp, hA μ x h₀ h₁]
  · simp [pexp, hA ν _ h₁ h₃, Ad]
  · simp [pexp, hA μ _ h₂ (by rwa [add_right_comm]), Ad]
  · simp [pexp, hA ν x h₀ h₂]

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-! ## Locality -/

/-- The coarse values at a plaquette do not see a form which vanishes on the bonds of its box. -/
theorem pexp_Qstep_eq_zero (hj : j < k) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) {A : Form1 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))}
    (hA : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → A ρ z = 0) :
    pexp (Qstep h m k j V A) V' μ ν y = 0 := by
  obtain ⟨hR₀, hRμ, hRν, hRμν⟩ := regB_corners_subset_boxR hj hμν y
  have hQ := fun κ z ↦ Qstep_apply_eq_zero_of_regB (κ := κ) (z := z) hj V hA
  funext i
  fin_cases i
  · simp [pexp, hQ μ y hR₀ hRμ]
  · simp [pexp, hQ ν _ hRμ hRμν, Ad]
  · simp [pexp, hQ μ _ hRν (by rwa [add_right_comm]), Ad]
  · simp [pexp, hQ ν y hR₀ hRν]

/-- The value differences at a reader do not see a form which vanishes on the bonds of the box. -/
theorem valDiff_eq_zero (hj : j < k) (V : Config N (nn h m k j))
    (V' : Config N (nn h m k (j + 1))) {A : Form1 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))}
    (hA : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → A ρ z = 0)
    (w : Pts h) {s t : ℕ} (hs : s < 2 * h + 1) (ht : t < 2 * h + 1) :
    valDiff V V' A μ ν y (readerSite y μ ν w s t) = 0 := by
  funext i
  rw [valDiff_apply, pexp_Qstep_eq_zero hj V V' hμν hA,
    pexp_eq_zero_of_plaqIn hA (plaqIn_readerSite hμν w hs ht)]
  simp [Ad]

/-! ## The sums over the readers -/

/-- A sum over the coarse plaquettes whose terms vanish off the four `plaqReaders` of each plane
is at most `64` times a bound of the terms. -/
theorem norm_sum_plaqReaders_le {E : Type*} [SeminormedAddCommGroup E] (hj : j < k)
    (s : Site (nn h m k j)) {f : Site (nn h m k (j + 1)) → Fin 4 → Fin 4 → E} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ y κ τ, ‖f y κ τ‖ ≤ if y ∈ plaqReaders hj s κ τ then b else 0) :
    ‖∑ y, ∑ κ, ∑ τ, f y κ τ‖ ≤ 64 * b := by
  have hplane (κ τ : Fin 4) : ∑ y, ‖f y κ τ‖ ≤ 4 * b := by
    refine (sum_le_sum fun y _ ↦ hf y κ τ).trans ?_
    rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_four) hb
  calc ‖∑ y, ∑ κ, ∑ τ, f y κ τ‖ ≤ ∑ y, ∑ κ, ∑ τ, ‖f y κ τ‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun y _ ↦ (norm_sum_le _ _).trans
          (sum_le_sum fun κ _ ↦ norm_sum_le _ _))
    _ = ∑ κ, ∑ τ, ∑ y, ‖f y κ τ‖ := by
        rw [sum_comm]
        exact sum_congr rfl fun κ _ ↦ sum_comm
    _ ≤ ∑ _κ : Fin 4, ∑ _τ : Fin 4, 4 * b :=
        sum_le_sum fun κ _ ↦ sum_le_sum fun τ _ ↦ hplane κ τ
    _ = 64 * b := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The mean over the readers of a coarse plaquette is at most `L²` times a bound of the terms. -/
theorem norm_mean_readers_le {F : Pts h → ℕ → ℕ → ℂ} {b : ℝ}
    (hF : ∀ w, ∀ s < 2 * h + 1, ∀ t < 2 * h + 1, ‖F w s t‖ ≤ b) :
    ‖(Fintype.card (Pts h) : ℂ)⁻¹ *
        ∑ w, ∑ s ∈ range (2 * h + 1), ∑ t ∈ range (2 * h + 1), F w s t‖ ≤
      (2 * h + 1 : ℕ) ^ 2 * b := by
  have hc : (0 : ℝ) < Fintype.card (Pts h) := by exact_mod_cast Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sum_le_of_le _ fun w _ ↦ norm_sum_le_of_le _ fun s hs ↦
    norm_sum_le_of_le _ fun t ht ↦ hF w s (mem_range.1 hs) t (mem_range.1 ht)).trans_eq ?_
  simp only [sum_const, card_univ, card_range, nsmul_eq_mul]
  push_cast
  ring

/-! ## The sources at one site -/

/-- The normalisation `‖i (a L)²‖ = ‖a‖² L²` of the commutator sources. -/
theorem norm_I_mul_sq (h : ℕ) (a : ℂ) :
    ‖Complex.I * (a * ((2 * h + 1 : ℕ) : ℂ)) ^ 2‖ = ‖a‖ ^ 2 * Lr h ^ 2 := by
  rw [norm_mul, Complex.norm_I, one_mul, norm_pow, norm_mul, Complex.norm_natCast, mul_pow]

/-- **The gradient source at one site** (Supplement `lem:curvature-term`, the transpose of the
first-order part). If at every coarse plaquette whose box contains `s` and lies in `Ω` the coarse
values of `B` are at most `K` and the curvatures `Im V(∂p)` of the fine plaquettes of the box are
at most `w`, then `|s'₁(s)| ≤ 3072 N L⁵ |a|⁻¹ K w`: the kernel `valKernel` has weight `4 L |a|` per
site (`norm_valKernel_single_le`). -/
theorem norm_commSource1On_le (hj : j < k) {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j)))
    {a : ℂ} (ha : a ≠ 0) {s : Site (nn h m k j)} {K w : ℝ} (hK : 0 ≤ K) (hw : 0 ≤ w)
    (H : ∀ κ τ y, κ < τ → s ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) →
      boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω →
      (∀ i, ‖pexp (Qstep h m k j V B) V' κ τ y i‖ ≤ K) ∧
      ∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h κ τ)) κ τ z → ‖imW (plaq V κ τ z)‖ ≤ w)
    (μ ν : Fin 4) :
    ‖commSource1On a V V' B Ω μ ν s‖ ≤ 3072 * N * Lr h ^ 5 * ‖a‖⁻¹ * K * w := by
  have hL := Lr_pos h
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [commSource1On_apply]
  refine (norm_pairRep_le ha (c := 64 * (48 * Lr h ^ 5 * ‖a‖ ^ 3 * K * w)) fun Y ↦ ?_).trans_eq
    (by field_simp; ring)
  rw [commGradFun]
  simp only [LinearMap.sum_apply]
  rw [show 64 * (48 * Lr h ^ 5 * ‖a‖ ^ 3 * K * w) * ‖Y‖ =
    64 * (‖Y‖ * (48 * Lr h ^ 5 * ‖a‖ ^ 3 * K * w)) by ring]
  refine norm_sum_plaqReaders_le hj s (by positivity) fun y κ τ ↦ ?_
  have hb : (0 : ℝ) ≤ ‖Y‖ * (48 * Lr h ^ 5 * ‖a‖ ^ 3 * K * w) := by positivity
  by_cases hg : κ < τ ∧ boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω
  swap
  · rw [ite_eq_right hg, LinearMap.zero_apply, norm_zero]
    split_ifs <;> positivity
  rw [ite_eq_left hg]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    commTraceL_apply]
  by_cases hs : s ∈ boxR (up h m k j y) (loD h) (hiD h κ τ)
  swap
  · have h0 (w' : Pts h) (s' t' : ℕ) (hs' : s' < 2 * h + 1) (ht' : t' < 2 * h + 1) :
        valKernel a V y κ τ w' s' t' (Pi.single (μ, ν) (Pi.single s Y)) = 0 := by
      have := norm_valKernel_single_le hj hV hg.1.ne a y w' hs' ht' (μ, ν) s Y
      rwa [ite_eq_right hs, norm_le_zero_iff] at this
    rw [sum_eq_zero fun w' _ ↦ sum_eq_zero fun s' hs' ↦ sum_eq_zero fun t' ht' ↦ by
      rw [h0 w' s' t' (mem_range.1 hs') (mem_range.1 ht'), commPBil_zero_left, zero_mul, ntr,
        Matrix.trace_zero, mul_zero], smul_zero, norm_zero]
    split_ifs <;> positivity
  rw [ite_eq_left (mem_plaqReaders hj hg.1.ne hs)]
  obtain ⟨hQ, hW⟩ := H κ τ y hg.1 hs hg.2
  rw [smul_eq_mul, mul_assoc, norm_mul, norm_I_mul_sq]
  refine (mul_le_mul_of_nonneg_left (norm_mean_readers_le (b := 12 * (4 * Lr h * (‖a‖ * ‖Y‖)) *
    K * w) fun w' s' hs' t' ht' ↦ ?_) (by positivity)).trans_eq (by ring)
  have hk (i : Fin 4) :
      ‖valKernel a V y κ τ w' s' t' (Pi.single (μ, ν) (Pi.single s Y)) i‖ ≤
        4 * Lr h * (‖a‖ * ‖Y‖) := by
    refine (norm_le_pi_norm _ i).trans ?_
    simpa only [ite_eq_left hs] using
      norm_valKernel_single_le hj hV hg.1.ne a y w' hs' ht' (μ, ν) s Y
  refine (norm_ntr_commPBil_mul_le hk hQ).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' V hV _)]
  exact hW _ (plaqIn_readerSite hg.1.ne w' hs' ht')

/-- **The remainder source at one bond** (Supplement `lem:curvature-term`, the transpose of the
three remainders of `commRestFun_apply`). Let `(s, ν)` be a bond whose boxes all lie in `Ω`. If at
every coarse plaquette whose box contains the bond the coarse values of `B` are at most `K`, those
of the forms `Y` carried by the bond at most `K' ‖Y‖`, the curvature remainder of
`lem:average-curvature` at most `E`, the curvatures of the fine plaquettes of the box at most `w`,
the linear remainders `valRem` of the forms carried by the bond at most `R ‖Y‖`, and the value
differences of `B` at most `D`, then `|s'₀(s)| ≤ 768 N L² |a|⁻² (K' K E + L² w (R K + D))`. -/
theorem norm_commSource0On_le (hj : j < k) {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    (V' : Config N (nn h m k (j + 1))) (B : Form1 N (nn h m k j)) (Ω : Set (Site (nn h m k j)))
    {a : ℂ} (ha : a ≠ 0) {ν : Fin 4} {s : Site (nn h m k j)} {K K' E w R D : ℝ}
    (hK : 0 ≤ K) (hK' : 0 ≤ K') (hE : 0 ≤ E) (hw : 0 ≤ w) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (H : ∀ κ τ y, κ < τ → s ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) →
      s + unit _ ν ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) →
      boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω →
      (∀ i, ‖pexp (Qstep h m k j V B) V' κ τ y i‖ ≤ K) ∧
      (∀ Y i, ‖pexp (Qstep h m k j V (single1 ν s Y)) V' κ τ y i‖ ≤ K' * ‖Y‖) ∧
      ‖imW (plaq V' κ τ y) - meanTransport V (up h m k j y) κ τ h (2 * h + 1) (offP h)
        (fun z ↦ imW (plaq V κ τ z))‖ ≤ E ∧
      (∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h κ τ)) κ τ z → ‖imW (plaq V κ τ z)‖ ≤ w) ∧
      (∀ Y w', ∀ s' < 2 * h + 1, ∀ t' < 2 * h + 1,
        ‖valRem a V V' y κ τ w' s' t' (single1 ν s Y)‖ ≤ R * ‖Y‖) ∧
      ∀ w', ∀ s' < 2 * h + 1, ∀ t' < 2 * h + 1,
        ‖valDiff V V' B κ τ y (readerSite y κ τ w' s' t')‖ ≤ D) :
    ‖commSource0On a V V' B Ω ν s‖ ≤
      768 * N * Lr h ^ 2 * (‖a‖ ^ 2)⁻¹ * (K' * K * E + Lr h ^ 2 * w * (R * K + D)) := by
  classical
  have hL := Lr_pos h
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  rw [commSource0On]
  split_ifs with hin
  swap
  · rw [norm_zero]
    positivity
  set b : ℝ := 12 * ‖a‖ ^ 2 * Lr h ^ 2 * (K' * K * E + Lr h ^ 2 * w * (R * K + D)) with hbd
  refine (norm_pairRep_le ha (c := 64 * b) fun Y ↦ ?_).trans_eq (by field_simp; ring)
  rw [show Pi.single ν (Pi.single s Y) = single1 ν s Y from rfl, commRestFun_apply hj,
    show 64 * b * ‖Y‖ = 64 * (‖Y‖ * b) by ring]
  refine norm_sum_plaqReaders_le hj s (by positivity) fun y κ τ ↦ ?_
  set T : Form1 N (nn h m k j) := single1 ν s Y
  by_cases hg : κ < τ
  swap
  · rw [ite_eq_right hg, norm_zero]
    split_ifs <;> positivity
  rw [ite_eq_left hg]
  set R₀ := boxR (up h m k j y) (loD h) (hiD h κ τ)
  by_cases hb : s ∈ R₀ ∧ s + unit _ ν ∈ R₀
  swap
  · -- the bond is not in the box: the summand vanishes
    have hT (ρ z) (hz : z ∈ R₀) (hz' : z + unit _ ρ ∈ R₀) : T ρ z = 0 := by
      by_contra hne
      obtain ⟨rfl, rfl⟩ : ρ = ν ∧ z = s := by
        by_contra h'
        refine hne ?_
        by_cases hρ : ρ = ν
        · subst hρ
          simp [T, single1, show z ≠ s from fun e ↦ h' ⟨rfl, e⟩]
        · simp [T, single1, hρ]
      exact hb ⟨hz, hz'⟩
    rw [pexp_Qstep_eq_zero hj V V' hg.ne hT, commPBil_zero_left, zero_mul]
    rw [sum_eq_zero fun w' _ ↦ sum_eq_zero fun s' hs' ↦ sum_eq_zero fun t' ht' ↦ ?_]
    · simp only [ntr, Matrix.trace_zero, mul_zero, zero_add, norm_zero]
      split_ifs <;> positivity
    have hs' := mem_range.1 hs'
    have ht' := mem_range.1 ht'
    rw [valDiff_eq_zero hj V V' hg.ne hT w' hs' ht',
      pexp_eq_zero_of_plaqIn hT (plaqIn_readerSite hg.ne w' hs' ht')]
    have hA : (fun i ↦ Ad (uG V (up h m k j y) h (readerSite y κ τ w' s' t'))
        ((0 : Fin 4 → Matrix (Fin N) (Fin N) ℂ) i)) = 0 := funext fun i ↦ by simp [Ad]
    rw [hA, commPBil_zero_left, add_zero]
    split_ifs <;> simp only [valKernel_gradU_eq_zero ha hg.ne hT w' hs' ht', sub_zero,
      commPBil_zero_left, zero_mul, ntr, Matrix.trace_zero, mul_zero]
  have hΩ := hin κ τ y hg.ne hb
  rw [ite_eq_left (mem_plaqReaders hj hg.ne hb.1)]
  obtain ⟨hQB, hQT, hEy, hW, hRT, hDB⟩ := H κ τ y hg hb.1 hb.2 hΩ
  rw [norm_mul, norm_I_mul_sq]
  refine (mul_le_mul_of_nonneg_left (norm_add_le_of_le
    (norm_ntr_commPBil_mul_le (hQT Y) hQB) (norm_mean_readers_le
      (b := 12 * (R * ‖Y‖) * K * w + 12 * ‖Y‖ * D * w) fun w' s' hs' t' ht' ↦ ?_))
    (by positivity)).trans ?_
  · have hTn (ρ z) (_ : z ∈ R₀) (_ : z + unit _ ρ ∈ R₀) : ‖T ρ z‖ ≤ ‖Y‖ :=
      norm_single1_apply_le ν s Y ρ z
    rw [ite_eq_left hΩ, ← valRem_apply, add_mul, ntr_add']
    have hWn : ‖Ad (uG V (up h m k j y) h (readerSite y κ τ w' s' t'))
        (imW (plaq V κ τ (readerSite y κ τ w' s' t')))‖ ≤ w := by
      rw [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' V hV _)]
      exact hW _ (plaqIn_readerSite hg.ne w' hs' ht')
    refine norm_add_le_of_le ((norm_ntr_commPBil_mul_le
      (fun i ↦ (norm_le_pi_norm _ i).trans (hRT Y w' s' hs' t' ht')) hQB).trans
        (mul_le_mul_of_nonneg_left hWn (by positivity))) ((norm_ntr_commPBil_mul_le
      (fun i ↦ by
        rw [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' V hV _)]
        exact norm_pexp_le_of_plaqIn hV hTn (plaqIn_readerSite hg.ne w' hs' ht') i)
      (fun i ↦ (norm_le_pi_norm _ i).trans (hDB w' s' hs' t' ht'))).trans
        (mul_le_mul_of_nonneg_left hWn (by positivity)))
  · rw [show ((2 * h + 1 : ℕ) : ℝ) = Lr h from rfl]
    calc _ ≤ ‖a‖ ^ 2 * Lr h ^ 2 * (12 * (K' * ‖Y‖) * K * E +
          Lr h ^ 2 * (12 * (R * ‖Y‖) * K * w + 12 * ‖Y‖ * D * w)) := by gcongr
      _ = ‖Y‖ * b := by rw [hbd]; ring

/-! ## The readers of one coarse plaquette -/

/-- The coarse values of a form at a plaquette are its value differences at a reader plus the
transported fine values there. -/
theorem norm_pexp_Qstep_le {V : Config N (nn h m k j)} (hV : V.IsGaugeField)
    {V' : Config N (nn h m k (j + 1))} {X : Form1 N (nn h m k j)} {μ ν : Fin 4} (hμν : μ ≠ ν)
    {y : Site (nn h m k (j + 1))} {M D : ℝ}
    (hX : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h μ ν) → ‖X ρ z‖ ≤ M) (w : Pts h)
    (hD : ‖valDiff V V' X μ ν y (readerSite y μ ν w 0 0)‖ ≤ D) (i : Fin 4) :
    ‖pexp (Qstep h m k j V X) V' μ ν y i‖ ≤ D + M := by
  have e : pexp (Qstep h m k j V X) V' μ ν y i =
      valDiff V V' X μ ν y (readerSite y μ ν w 0 0) i +
        Ad (uG V (up h m k j y) h (readerSite y μ ν w 0 0))
          (pexp X V μ ν (readerSite y μ ν w 0 0) i) := by
    rw [valDiff_apply]
    abel
  rw [e]
  refine norm_add_le_of_le ((norm_le_pi_norm _ i).trans hD) ?_
  rw [uG, SupportCont.opNorm_Ad_unitary (hol_unitary' V hV _)]
  exact norm_pexp_le_of_plaqIn hV hX (plaqIn_readerSite hμν w (by omega) (by omega)) i

/-- **The curvature remainder of `lem:average-curvature`, unprojected**: if the coarse plaquette is
the plaquette of the average and the plaquettes of `V` in its box are at most `ω ≤ c`, then
`‖Im V'(∂p') - L⁻⁴ Σ Ad Im V(∂p)‖ ≤ 2²⁴ N L⁴ ω²`. No Lie-algebra projection is taken: the
anti-Hermitian part commutes with the transported mean (`imPartL_meanTransport`). -/
theorem exists_norm_imW_plaq_sub_meanTransport_le (N h : ℕ) [NeZero N] :
    ∃ c : ℝ, 0 < c ∧ ∀ {m k j : ℕ}, 4 * h + 4 ≤ nn h m k j →
      ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))}, V.IsGaugeField →
      V'.IsGaugeField → ∀ {ω : ℝ} {μ ν : Fin 4} {y : Site (nn h m k (j + 1))}, μ ≠ ν → 0 ≤ ω →
      ω ≤ c → PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h μ ν)) ω →
      plaq V' μ ν y = plaqAvg RetainedUnit.unitaryGauge V (up h m k j y) μ ν (2 * h + 1)
        (offP h) (ordG h) →
      ‖imW (plaq V' μ ν y) - meanTransport V (up h m k j y) μ ν h (2 * h + 1) (offP h)
        (fun z ↦ imW (plaq V μ ν z))‖ ≤ 2 ^ 24 * N * Lr h ^ 4 * ω ^ 2 := by
  obtain ⟨c, hc, H⟩ := exists_norm_plaqAvg_sub_meanTransport_le RetainedUnit.unitaryGauge
    RetainedUnit.unitaryGauge_isClosed (NeZero.one_le (n := N))
  have hL := Lr_pos h
  refine ⟨c / Lr h ^ 2, by positivity, ?_⟩
  intro m k j hn V V' hV hV' ω μ ν y hμν hω hωc hP hp
  have h₁ := H V hV h hn (up h m k j y) μ ν hμν (offP h) (ordG h) Fintype.card_pos
    (fun _ ↦ card_ords_pos _) (offP_inM h) (ordG_perm h) ω hω
    ((le_div_iff₀ (by positivity)).1 hωc) hP
  rw [← hp] at h₁
  have e : (fun z ↦ imW (plaq V μ ν z)) =
      fun z ↦ imPartL (((plaq V μ ν z : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) - 1) :=
    funext fun z ↦ (imPartL_sub_one (plaq_mem_unitary hV μ ν z)).symm
  rw [e, ← imPartL_meanTransport hV, ← imPartL_sub_one (plaq_mem_unitary hV' μ ν y), ← map_sub]
  exact (norm_imPartL_le _).trans h₁

/-- **The reads at one coarse plaquette** (Supplement `lem:curvature-term`). If the plaquettes of
`V` are at most `ω ≤ c` on `Ω`, the coarse bonds are the averages where both blocks lie in `Ω`,
and the box of the coarse plaquette lies in `Ω`, then a form `B` bounded by `M` on the bonds of
the box with `∇_V B` bounded by `P` there has value differences at most `4 L a P + C₁ ω M` at
every reader and coarse values at most that plus `M`; the forms carried by one bond have coarse
values at most `(8 L + C₁ ω + 1)` times their size and linear remainders at most `C₁ ω` times it;
the curvature remainder of `lem:average-curvature` is at most `2²⁴ N L⁴ ω²` and the curvatures of
the fine plaquettes of the box at most `√N ω`. -/
theorem exists_plaqBox_reads_le (N h : ℕ) [NeZero N] :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a ω M P : ℝ} {Ω : Set (Site (nn h m k j))} {B : Form1 N (nn h m k j)} {κ τ : Fin 4}
      {y : Site (nn h m k (j + 1))}, 0 < a → 0 ≤ ω → ω ≤ c → 0 ≤ M → 0 ≤ P → κ ≠ τ →
    PlaqBoundHS V Ω ω →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω →
    (∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) →
      z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) → ‖B ρ z‖ ≤ M) →
    (∀ q z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) → ‖gradU a V B q z‖ ≤ P) →
    (∀ w, ∀ s < 2 * h + 1, ∀ t < 2 * h + 1,
      ‖valDiff V V' B κ τ y (readerSite y κ τ w s t)‖ ≤ 4 * Lr h * (a * P) + C₁ * ω * M) ∧
    (∀ i, ‖pexp (Qstep h m k j V B) V' κ τ y i‖ ≤ 4 * Lr h * (a * P) + C₁ * ω * M + M) ∧
    (∀ s ν (Y : Matrix (Fin N) (Fin N) ℂ) i,
      ‖pexp (Qstep h m k j V (single1 ν s Y)) V' κ τ y i‖ ≤ (8 * Lr h + C₁ * ω + 1) * ‖Y‖) ∧
    ‖imW (plaq V' κ τ y) - meanTransport V (up h m k j y) κ τ h (2 * h + 1) (offP h)
      (fun z ↦ imW (plaq V κ τ z))‖ ≤ 2 ^ 24 * N * Lr h ^ 4 * ω ^ 2 ∧
    (∀ z, PlaqIn (boxR (up h m k j y) (loD h) (hiD h κ τ)) κ τ z →
      ‖imW (plaq V κ τ z)‖ ≤ Real.sqrt N * ω) ∧
    ∀ s ν (Y : Matrix (Fin N) (Fin N) ℂ) w, ∀ s' < 2 * h + 1, ∀ t' < 2 * h + 1,
      ‖valRem a V V' y κ τ w s' t' (single1 ν s Y)‖ ≤ C₁ * ω * ‖Y‖ := by
  obtain ⟨c₁, C₁, hc₁, hC₁, HR⟩ := exists_norm_valRem_le N h
  obtain ⟨c₂, hc₂, HP⟩ := exists_plaq_eq_plaqAvg_of_Mcfg N h
  obtain ⟨c₃, hc₃, HE⟩ := exists_norm_imW_plaq_sub_meanTransport_le N h
  refine ⟨min (min c₁ c₂) c₃, C₁, by positivity, hC₁, ?_⟩
  intro m k j hj hn V V' hV hV' a ω M P Ω B κ τ y ha hω hωc hM hP hκτ hp he hΩ hB hG
  simp only [le_min_iff] at hωc
  obtain ⟨⟨hω₁, hω₂⟩, hω₃⟩ := hωc
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hPb : PlaqBoundHS V (boxR (up h m k j y) (loD h) (hiD h κ τ)) ω :=
    fun ρ σ z hz ↦ hp ρ σ z (hz.mono hΩ)
  obtain ⟨eκ, eτ, ep⟩ := HP hj hn hV hω hω₂ hp he κ τ y hκτ hΩ
  -- the value differences: kernel plus remainder
  have hdiff {X : Form1 N (nn h m k j)} {M' P' : ℝ} (hM' : 0 ≤ M') (hP' : 0 ≤ P')
      (hX : ∀ ρ z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) →
        z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) → ‖X ρ z‖ ≤ M')
      (hXg : ∀ q z, z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ) → ‖gradU a V X q z‖ ≤ P')
      (w : Pts h) (s : ℕ) (hs : s < 2 * h + 1) (t : ℕ) (ht : t < 2 * h + 1) :
      ‖valDiff V V' X κ τ y (readerSite y κ τ w s t)‖ ≤ 4 * Lr h * (a * P') + C₁ * ω * M' := by
    rw [valDiff_eq_valKernel_add_valRem (a : ℂ) X]
    have hk := norm_valKernel_le hj hV hκτ (a : ℂ) w hs ht hXg
    rw [hna] at hk
    exact norm_add_le_of_le hk (HR hj hn hV ha' hκτ hω hω₁ hPb eκ eτ hX w s hs t ht)
  -- the forms carried by one bond
  have hT (s ν) (Y : Matrix (Fin N) (Fin N) ℂ) (ρ z)
      (_ : z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ))
      (_ : z + unit _ ρ ∈ boxR (up h m k j y) (loD h) (hiD h κ τ)) :
      ‖single1 ν s Y ρ z‖ ≤ ‖Y‖ := norm_single1_apply_le ν s Y ρ z
  have hTg (s ν) (Y : Matrix (Fin N) (Fin N) ℂ) (q z)
      (_ : z ∈ boxR (up h m k j y) (loD h) (hiD h κ τ)) :
      ‖gradU a V (single1 ν s Y) q z‖ ≤ a⁻¹ * (2 * ‖Y‖) := by
    have h₁ := norm_Dfw_le_of_norm_Ad_le (a := (a : ℂ)) (C := 1)
      (fun Z ↦ ((SupportCont.opNorm_Ad_unitary (hV q.1 z) Z).trans (one_mul _).symm).le)
      (single1 ν s Y q.2) (x := z)
    rw [hna, one_mul] at h₁
    refine h₁.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [norm_single1_apply_le ν s Y q.2 (z + unit _ q.1),
      norm_single1_apply_le ν s Y q.2 z]
  refine ⟨hdiff hM hP hB hG, fun i ↦ ?_, fun s ν Y i ↦ ?_, HE hn hV hV' hκτ hω hω₃ hPb ep,
    fun z hz ↦ ?_, fun s ν Y w s' hs' t' ht' ↦
      HR hj hn hV ha' hκτ hω hω₁ hPb eκ eτ (hT s ν Y) w s' hs' t' ht'⟩
  · exact norm_pexp_Qstep_le hV hκτ hB (fun _ ↦ 0) (hdiff hM hP hB hG _ 0 (by omega) 0 (by omega)) i
  · refine (norm_pexp_Qstep_le hV hκτ (hT s ν Y) (fun _ ↦ 0) (hdiff (norm_nonneg Y)
      (by positivity) (hT s ν Y) (hTg s ν Y) _ 0 (by omega) 0 (by omega)) i).trans_eq ?_
    rw [mul_inv_cancel_left₀ ha.ne']
    ring
  · exact (SupportCont.opNorm_imW_le (plaq_mem_unitary hV κ τ z)).trans
      ((opNorm_le_sqrt_mul_hs _).trans
        (mul_le_mul_of_nonneg_left (hPb κ τ z hz) (Real.sqrt_nonneg _)))

/-! ## The bound at the shell spacing -/

/-- The arithmetic of the shell bound: with `ω = 6 α (a / J)²` and `a ≤ ℓ ≤ L J`, the bounds of
`norm_commSource1On_le` and `norm_commSource0On_le` for the reads of `exists_plaqBox_reads_le`
are at most `C α (L a ℓ / J²)(P + ℓ⁻¹ M)`. The shell spacing enters through `u = ω ℓ / a ≤ L`. -/
private theorem commSource_shell_arith {N r L C₁ a J ℓ α ω M P s₁ s₀ : ℝ} (hN : 0 ≤ N)
    (hr : 0 ≤ r) (hL : 1 ≤ L) (hC₁ : 0 ≤ C₁) (ha : 0 < a) (haJ : a ≤ J) (haℓ : a ≤ ℓ)
    (hℓJ : ℓ ≤ L * J) (hα : 0 ≤ α) (hα₁ : α ≤ 1 / 6) (hω : ω = 6 * α * (a / J) ^ 2)
    (hM : 0 ≤ M) (hP : 0 ≤ P)
    (h₁ : s₁ ≤ 3072 * N * L ^ 5 * a⁻¹ * (4 * L * (a * P) + C₁ * ω * M + M) * (r * ω))
    (h₀ : s₀ ≤ 768 * N * L ^ 2 * (a ^ 2)⁻¹ *
      ((8 * L + C₁ * ω + 1) * (4 * L * (a * P) + C₁ * ω * M + M) * (2 ^ 24 * N * L ^ 4 * ω ^ 2) +
        L ^ 2 * (r * ω) * (C₁ * ω * (4 * L * (a * P) + C₁ * ω * M + M) +
          (4 * L * (a * P) + C₁ * ω * M)))) :
    s₁ + ℓ * s₀ ≤ (18432 * N * r * L ^ 4 * (4 * L + C₁ + 1) + 4608 * N * L *
      ((8 * L + C₁ + 1) * (4 * L + C₁ + 1) * (2 ^ 24 * N * L ^ 5) +
        L ^ 3 * r * (C₁ * (4 * L + C₁ + 1) + 4 + C₁))) *
      (α * (L * a * ℓ / J ^ 2)) * (P + ℓ⁻¹ * M) := by
  have hJ := ha.trans_le haJ
  have hℓ := ha.trans_le haℓ
  have hL₀ : 0 < L := one_pos.trans_le hL
  obtain ⟨x, hx⟩ : ∃ x, x = α * (L * a * ℓ / J ^ 2) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = P + ℓ⁻¹ * M := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = ω * ℓ / a := ⟨_, rfl⟩
  rw [← hx, ← hG]
  have hω0 : 0 ≤ ω := by rw [hω]; positivity
  have hG0 : 0 ≤ G := by rw [hG]; positivity
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hω1 : ω ≤ 1 := by
    rw [hω]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (by linarith)
    exact pow_le_one₀ (by positivity) ((div_le_one hJ).2 haJ)
  have hux : u * L = 6 * x := by
    rw [hu, hx, hω]
    field_simp
  have huL : u ≤ L := by
    rw [hu, hω, div_le_iff₀ ha]
    calc 6 * α * (a / J) ^ 2 * ℓ = 6 * α * (a / J) * (ℓ / J) * a := by field_simp
      _ ≤ 6 * (1 / 6) * 1 * L * a := by
        gcongr
        · exact (div_le_one hJ).2 haJ
        · exact (div_le_iff₀ hJ).2 hℓJ
      _ = L * a := by ring
  have hωℓ : ω * ℓ = u * a := by rw [hu, div_mul_cancel₀ _ ha.ne']
  have haP : a * P ≤ ℓ * G := by
    rw [hG, mul_add, mul_inv_cancel_left₀ hℓ.ne']
    linarith [mul_le_mul_of_nonneg_right haℓ hP]
  have hMG : M ≤ ℓ * G := by
    rw [hG, mul_add, mul_inv_cancel_left₀ hℓ.ne']
    linarith [mul_nonneg hℓ.le hP]
  -- the reads in terms of the shell
  have hK : 4 * L * (a * P) + C₁ * ω * M + M ≤ (4 * L + C₁ + 1) * (ℓ * G) := by
    have : C₁ * ω * M ≤ C₁ * (ℓ * G) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left hM hω1).trans hMG) hC₁
    linarith [mul_le_mul_of_nonneg_left haP (by positivity : (0 : ℝ) ≤ 4 * L)]
  have hD : 4 * L * (a * P) + C₁ * ω * M ≤ (4 * L + C₁ * L) * a * G := by
    have h₁ : a * P ≤ a * G := mul_le_mul_of_nonneg_left
      (hG ▸ le_add_of_nonneg_right (by positivity)) ha.le
    have h₂ : ω * M ≤ L * a * G := calc
      ω * M ≤ ω * (ℓ * G) := mul_le_mul_of_nonneg_left hMG hω0
      _ = u * a * G := by rw [← hωℓ]; ring
      _ ≤ L * a * G := by gcongr
    linarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 4 * L),
      mul_le_mul_of_nonneg_left h₂ hC₁]
  have hK₁ : 8 * L + C₁ * ω + 1 ≤ 8 * L + C₁ + 1 := by
    linarith [mul_le_mul_of_nonneg_left hω1 hC₁]
  -- the gradient source
  have hs₁ : s₁ ≤ 18432 * N * r * L ^ 4 * (4 * L + C₁ + 1) * x * G := by
    refine h₁.trans ?_
    calc _ ≤ 3072 * N * L ^ 5 * a⁻¹ * ((4 * L + C₁ + 1) * (ℓ * G)) * (r * ω) := by gcongr
      _ = 3072 * N * r * L ^ 5 * (4 * L + C₁ + 1) * G * (a⁻¹ * (ω * ℓ)) := by ring
      _ = _ := by
        rw [hωℓ, mul_comm u, inv_mul_cancel_left₀ ha.ne']
        linear_combination (3072 * N * r * L ^ 4 * (4 * L + C₁ + 1) * G) * hux
  -- the remainder source
  have hu₁ : ℓ * (a ^ 2)⁻¹ * ω * a = u := by
    rw [hu]
    field_simp
  have hu₂ : ℓ * (a ^ 2)⁻¹ * ω ^ 2 * ℓ = u ^ 2 := by
    rw [hu]
    field_simp
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = 4 * L + C₁ + 1 := ⟨_, rfl⟩
  obtain ⟨K₁, hK₁₀⟩ : ∃ K₁, K₁ = 8 * L + C₁ + 1 := ⟨_, rfl⟩
  rw [← hK₀, ← hK₁₀]
  rw [← hK₀] at hK hs₁
  rw [← hK₁₀] at hK₁
  have hK₀0 : 0 ≤ K₀ := by rw [hK₀]; positivity
  have hK₁0 : 0 ≤ K₁ := by rw [hK₁₀]; positivity
  have hs₀ : ℓ * s₀ ≤ 4608 * N * L * (K₁ * K₀ * (2 ^ 24 * N * L ^ 5) +
      L ^ 3 * r * (C₁ * K₀ + 4 + C₁)) * x * G := by
    refine (mul_le_mul_of_nonneg_left h₀ hℓ.le).trans ?_
    calc _ ≤ ℓ * (768 * N * L ^ 2 * (a ^ 2)⁻¹ *
          (K₁ * (K₀ * (ℓ * G)) * (2 ^ 24 * N * L ^ 4 * ω ^ 2) +
          L ^ 2 * (r * ω) * (C₁ * ω * (K₀ * (ℓ * G)) + (4 * L + C₁ * L) * a * G))) := by
          gcongr
      _ = 768 * N * L ^ 2 * G * (u ^ 2 * (K₁ * K₀ * (2 ^ 24 * N * L ^ 4) + L ^ 2 * r * C₁ * K₀) +
          u * (L ^ 2 * r * (4 * L + C₁ * L))) := by
          linear_combination (768 * N * L ^ 2 * G * (K₁ * K₀ * (2 ^ 24 * N * L ^ 4) +
            L ^ 2 * r * C₁ * K₀)) * hu₂ +
            (768 * N * L ^ 2 * G * (L ^ 2 * r * (4 * L + C₁ * L))) * hu₁
      _ ≤ 768 * N * L ^ 2 * G * (u * L * (K₁ * K₀ * (2 ^ 24 * N * L ^ 4) + L ^ 2 * r * C₁ * K₀) +
          u * (L ^ 2 * r * (4 * L + C₁ * L))) := by
          gcongr
          rw [sq]
          exact mul_le_mul_of_nonneg_left huL hu0
      _ = _ := by linear_combination (768 * N * L * G * (K₁ * K₀ * (2 ^ 24 * N * L ^ 5) +
            L ^ 3 * r * (C₁ * K₀ + 4 + C₁))) * hux
  linear_combination hs₁ + hs₀

/-- **Supplement `lem:curvature-term`, the bound of the commutator sources.** In the setting of
`exists_realSourceOn_shell_bound` (plaquettes of `V` at most `ω = 6α(a/J)²` in the normalised
Hilbert–Schmidt norm on `Ω`, the coarse bonds equal to the average where both blocks lie in `Ω`,
`a ≤ ℓ ≤ L J`), the commutator sources at a fine site `s` are at most
`C α (L a ℓ / J²)(P + ℓ⁻¹ M)`, with `M`, `P` bounds of `B` and of `∇_V B` within `2L - 1` fine
steps of `s` (the source has `4a₀`);
`c`, `C` depend on `N` and `L` only.

The proof is that of the Supplement, through the values of the functionals on the forms carried
by one bond (`norm_commSource1On_le`, `norm_commSource0On_le`): the first source reads
`valKernel`, of weight `4a₀` per site, against `C[·, Q(V)B]` and the curvature `Im V(∂p)`; the
second is the sum of the curvature remainder of `lem:average-curvature`, of the remainder `valRem`
of `lem:divergence-relations`, of the order `ω sup ‖T‖`, and of the term `C[T, Δ_B]`
(`commRestFun_apply`); the reads of one coarse plaquette are bounded by `exists_plaqBox_reads_le`.
The bounds read `B` in the boxes of the coarse plaquettes which contain `s` only. -/
theorem exists_commSourceOn_shell_bound (N h : ℕ) [NeZero N] (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (_ : j < k), 2 ≤ m + (k - j) →
    ∀ {V : Config N (nn h m k j)} {V' : Config N (nn h m k (j + 1))},
    V.IsGaugeField → V'.IsGaugeField →
    ∀ {a J ℓ α M P : ℝ} {Ω : Set (Site (nn h m k j))} {s : Site (nn h m k j)}
      {B : Form1 N (nn h m k j)}, 0 < a → a ≤ J → a ≤ ℓ → ℓ ≤ (2 * h + 1 : ℕ) * J →
    0 ≤ α → α ≤ c → 0 ≤ M → 0 ≤ P →
    PlaqBoundHS V Ω (6 * α * (a / J) ^ 2) →
    (∀ ρ z, RegB (up h m k j z) h ⊆ Ω → RegB (up h m k j (z + unit _ ρ)) h ⊆ Ω →
      V' ρ z = Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM W.val) j V ρ z) →
    (∀ ρ z, Blocks.dinf z s ≤ 4 * h + 1 → ‖B ρ z‖ ≤ M) →
    (∀ q z, Blocks.dinf z s ≤ 4 * h + 1 → ‖gradU a V B q z‖ ≤ P) →
    ∀ μ ν, ‖commSource1On a V V' B Ω μ ν s‖ + ℓ * ‖commSource0On a V V' B Ω ν s‖ ≤
      C * (α * ((2 * h + 1 : ℕ) * a * ℓ / J ^ 2)) * (P + ℓ⁻¹ * M) := by
  obtain ⟨c₀, C₁, hc₀, hC₁, Hb⟩ := exists_plaqBox_reads_le N h
  have hL₁ := Lr_ge_one h
  have hr := Real.sqrt_nonneg (N : ℝ)
  refine ⟨min c₀ 1 / 6, 18432 * N * Real.sqrt N * Lr h ^ 4 * (4 * Lr h + C₁ + 1) +
    4608 * N * Lr h * ((8 * Lr h + C₁ + 1) * (4 * Lr h + C₁ + 1) * (2 ^ 24 * N * Lr h ^ 5) +
      Lr h ^ 3 * Real.sqrt N * (C₁ * (4 * Lr h + C₁ + 1) + 4 + C₁)),
    by positivity, by positivity, ?_⟩
  intro m k j hj hm V V' hV hV' a J ℓ α M P Ω s B ha haJ haℓ hℓJ hα hαc hM hP hp he hB hg μ ν
  have hn := four_mul_add_four_le_nn_of_two_le hh hm
  have hJ := ha.trans_le haJ
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hna : ‖(a : ℂ)‖ = a := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hα₆ : 6 * α ≤ min c₀ 1 := by linarith
  obtain ⟨ω, hωd⟩ : ∃ ω, ω = 6 * α * (a / J) ^ 2 := ⟨_, rfl⟩
  rw [← hωd] at hp
  have hω : 0 ≤ ω := by rw [hωd]; positivity
  have hωc : ω ≤ c₀ := by
    rw [hωd]
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity)
      ((div_le_one hJ).2 haJ))).trans (hα₆.trans (min_le_left _ _))
  have box (κ τ : Fin 4) (y : Site (nn h m k (j + 1))) (hκτ : κ ≠ τ)
      (hs : s ∈ boxR (up h m k j y) (loD h) (hiD h κ τ))
      (hΩ : boxR (up h m k j y) (loD h) (hiD h κ τ) ⊆ Ω) :=
    Hb hj hn hV hV' ha hω hωc hM hP hκτ hp he hΩ
      (fun ρ z hz _ ↦ hB ρ z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hs))
      (fun q z hz ↦ hg q z (dinf_le_four_mul_add_one_of_mem_plaqBox hz hs))
  have h₁ := norm_commSource1On_le hj hV V' B Ω ha'
    (K := 4 * Lr h * (a * P) + C₁ * ω * M + M) (w := Real.sqrt N * ω) (by positivity)
    (by positivity)
    (fun κ τ y hκτ hs hΩ ↦ ⟨(box κ τ y hκτ.ne hs hΩ).2.1, (box κ τ y hκτ.ne hs hΩ).2.2.2.2.1⟩) μ ν
  have h₀ := norm_commSource0On_le hj hV V' B Ω ha' (ν := ν) (s := s)
    (K := 4 * Lr h * (a * P) + C₁ * ω * M + M) (K' := 8 * Lr h + C₁ * ω + 1)
    (E := 2 ^ 24 * N * Lr h ^ 4 * ω ^ 2) (w := Real.sqrt N * ω) (R := C₁ * ω)
    (D := 4 * Lr h * (a * P) + C₁ * ω * M) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    fun κ τ y hκτ hs _ hΩ ↦ by
      obtain ⟨hD, hQ, hQT, hE, hW, hR⟩ := box κ τ y hκτ.ne hs hΩ
      exact ⟨hQ, hQT s ν, hE, hW, hR s ν, hD⟩
  rw [hna] at h₁ h₀
  exact commSource_shell_arith (Nat.cast_nonneg N) hr hL₁ hC₁ ha haJ haℓ hℓJ hα
    (by linarith [min_le_right c₀ 1]) hωd hM hP h₁ h₀

end MultiscaleAverages

end CoreLean
