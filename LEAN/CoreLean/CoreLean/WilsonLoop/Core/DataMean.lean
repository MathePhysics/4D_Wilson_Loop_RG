module

public import CoreLean.WilsonLoop.Core.ConditionedActivities

/-!
# Fluctuation integrals with a mean — `def:data-mean`, `lem:data-mean`(i),(ii)

The expectations of the step are fluctuation integrals around a complex mean `ã` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:data-mean`): the data are given on a larger set of
fields, `‖A(b)‖ < 5/3 t`, their cut-offs are `1` below the threshold `t`, and the mean has a real
part at most `t/3` and an imaginary part at most `η_m` at every bond.  The real part of the mean
is absorbed by shifting the data (`def:data-mean`(i)): the shifted data are data at the threshold
`4/3 t` (`lem:data-mean`(i)), and the activities with the mean are those of the shifted data with
a modified source (`lem:data-mean`(ii)).

## Main definitions

* `FluctuationData.shift`: the data shifted by a real function `μ` (`def:data-mean`(i)).
* `FluctuationData.IsMeanData`: the conditions of `def:data-mean` on the data: the conditions of
  `def:fluctuation-data` at the threshold `5/3 t`, with cut-offs equal to `1` where `‖X‖ < t` and
  to `0` where `‖X‖ ≥ t`.
* `FibrePairing.IsMean`: a mean for such data: a function of the parameters with the bounds
  `‖Re ã(b)‖ ≤ t/3`, `‖Im ã(b)‖ ≤ η_m`, holomorphic in `λ`.
* `FluctuationData.IsKernelBounded`: the potentials are `½⟨A, 𝒬A⟩ + 𝐕''` with the kernels of `𝒬`
  bounded with `ε_𝒬` and the remainders with `ε_V` (the hypothesis of the second statement of
  `lem:data-mean`(i)).

## Main statements

* `FluctuationData.resummedTerm_shift`, `integral_shift`: `𝖥(Z₀)` of the shifted data is `𝖥(Z₀)`
  at the shifted field, and the integral of the shifted data is the quotient of
  `eq:data-mean-integral`.
* `FluctuationData.IsMeanData.isData_shift`: **`lem:data-mean`(i)**, the first statement, with the
  cut-offs of `def:fluctuation-data`(i) equal to `1` where `ν X < t/2` (see below);
  `FluctuationData.IsMeanData.isData_shift_of_isKernelBounded`: the second statement,
  `ε'_V = ε_V + 2¹¹M⁸t²ε_𝒬`; `FluctuationData.IsKernelBounded.shift`: the shifted potentials keep
  their kernels.
* `FluctuationData.IsMeanData.exists_cutoff_shift_eq_zero`: the evidence that the Core's
  `lem:data-mean`(i) is false with its non-strict cut-offs.
* `FluctuationData.paramTerm_mean`, `paramTerm_mean_real`, `activity_paramTerm_mean`:
  **`lem:data-mean`(ii)** for the terms `f(Z₀; s)` and for the activities.

## Implementation notes

* **`lem:data-mean`(i) is false as the Core states it**: with `χ_b = 1_{‖X‖ < t}` and
  `‖μ(b)‖ = t/3`, the shifted cut-off vanishes at `‖X‖ = 2/3 t`, where the threshold `4/3 t` of
  `def:fluctuation-data`(i) asks it to be `1` (`IsMeanData.exists_cutoff_shift_eq_zero`); no other
  threshold repairs it.  The Core's proof reads "equals one where `‖X‖ < 2/3 t`": with the strict
  version of `def:fluctuation-data`(i), which `FluctuationData.IsData` takes, the lemma holds
  (`IsMeanData.isData_shift`).
* **The setting of `lem:data-mean`(i).**  The Core's proof uses `κ ≥ 1`, `E₀ ≥ 1`, `d_n(Y) ≥ 0`,
  the count `8M⁴#(Y)` of the bonds of a domain and the measurability of the translations of `𝔤`;
  the statement takes them as hypotheses (`NonnegSize`, `IsBondBounded`, `MeasurableSub`).
* **The kernels in `lem:data-mean`(i).**  `IsData` bounds the kernels and the remainders of the
  potentials with one constant `ε_V`; the second statement asks the kernels to be bounded with a
  separate `ε_𝒬`, the Prop `IsKernelBounded` (for `ε_𝒬 = ε_V` it is the clause of `IsData`,
  `IsData.isKernelBounded`).
* **Elsewhere:** `lem:data-mean`(iii) and the polymer sum of `lem:data-mean`(ii), which need
  `lem:activity-term` and `lem:fluctuation-identity`, are in `Core/MeanActivityTerm.lean`.

## References

* Core, `def:data-mean`, `lem:data-mean`, `def:fluctuation-data`, `eq:data-mean-integral`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The data shifted by a real function -/

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} (D : FluctuationData T F P ι 𝔊 E)

/-- **The data shifted by a real function `μ`** (Core, `def:data-mean`(i)): the cut-offs
`X ↦ χ_b(X - μ(b))`, the potentials `𝐕(Y; λ, A - μ)` and the marked factors `𝒳_G(λ, A - μ)`;
the bonds of the marked factors are unchanged. -/
@[simps]
def shift [AddGroup F] (μ : T → F) : FluctuationData T F P ι 𝔊 E where
  cutoff b X := D.cutoff b (X - μ b)
  potential y l A := D.potential y l (A - μ)
  markedBonds := D.markedBonds
  marked G l A := D.marked G l (A - μ)

variable [AddGroup F]

@[simp]
theorem shift_zero : D.shift 0 = D := by
  cases D
  simp [shift]

/-- **Shifting commutes with relabelling the marks**: the data with the marks `f G'` of the shifted
data are the shifted data with the marks `f G'`. -/
theorem comapMarks_shift {𝔊' : Type*} (μ : T → F) (f : 𝔊' → 𝔊) :
    (D.shift μ).comapMarks f = (D.comapMarks f).shift μ :=
  rfl

/-- Shifting twice is shifting by the sum. -/
theorem shift_shift (μ μ' : T → F) : (D.shift μ).shift μ' = D.shift (μ + μ') := by
  simp only [shift, sub_add_eq_sub_sub_swap, Pi.add_apply]

/-- The shifted data are local where the data are. -/
theorem IsLocal.shift {Y : DomainGeometry T ι} (hD : D.IsLocal Y) (μ : T → F) :
    (D.shift μ).IsLocal Y where
  potential_congr y l A A' h := hD.potential_congr y l _ _ fun b hb ↦ by simp [h b hb]
  marked_congr G l A A' h := hD.marked_congr G l _ _ fun b hb ↦ by simp [h b hb]

/-- `𝖬_𝐃` of the shifted data is `𝖬_𝐃` at the shifted field. -/
theorem mayerTerm_shift (μ : T → F) (l : P) (𝒟 : Finset ι) (A : T → F) :
    (D.shift μ).mayerTerm l 𝒟 A = D.mayerTerm l 𝒟 (A - μ) := by
  simp [mayerTerm_eq_prod]

/-- The shifted data have their marked factors on the same bonds. -/
@[simp]
theorem isMarkedOn_shift [Fintype T] {Q : Type*} [DecidableEq Q]
    (K : FluctuationGeometry T ι 𝔊 Q) (μ : T → F) :
    (D.shift μ).IsMarkedOn K ↔ D.IsMarkedOn K :=
  Iff.rfl

variable [Fintype T] [Fintype 𝔊] {Q : Type*} [DecidableEq Q] (K : FluctuationGeometry T ι 𝔊 Q)
  [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E')

omit [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] in
/-- The factor of the cut-offs of a pair of the shifted data is the factor at the shifted
field. -/
theorem cutoffFactor_shift (μ : T → F) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.shift μ).cutoffFactor K 𝒟 B A = D.cutoffFactor K 𝒟 B (A - μ) := by
  simp [cutoffFactor]

/-- The term of a pair of the shifted data is the term at the shifted field. -/
theorem pairTerm_shift (μ : T → F) (l : P) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.shift μ).pairTerm K m l 𝒟 B A = D.pairTerm K m l 𝒟 B (A - μ) := by
  simp [pairTerm_def, cutoffFactor_shift, mayerTerm_shift]

/-- **`𝖥(Z₀)` of the shifted data is `𝖥(Z₀)` at the shifted field.** -/
theorem resummedTerm_shift [Fintype ι] [DecidableEq T] (μ : T → F) (l : P) (Z₀ : Finset Q)
    (A : T → F) : (D.shift μ).resummedTerm K m l Z₀ A = D.resummedTerm K m l Z₀ (A - μ) := by
  simp only [resummedTerm, pairTerm_shift]

end FluctuationData

/-! ### The fluctuation integral of the shifted data -/

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [Fintype T] [Fintype ι] {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] (m : ContinuousMultilinearMap ℂ E E') [NormedAddCommGroup F]
  (D : FluctuationData T F P ι 𝔊 E)

/-- The integrand of the shifted data is the integrand at the shifted field. -/
theorem integrand_shift (μ : T → F) (l : P) (A : T → F) :
    (D.shift μ).integrand m l A = D.integrand m l (A - μ) := by
  simp [integrand_apply]

variable [NormedSpace ℝ F] [MeasureSpace F] [SigmaFinite (volume : Measure F)]
  [(volume : Measure F).IsAddRightInvariant] [MeasurableAdd F]

/-- **The fluctuation integral of the data shifted by `μ`** (Core, the proof of
`lem:data-mean`(ii), `eq:data-mean-integral`): against the Gaussian measure of a form `Γ` it is
`∫ Π_b χ_b(A) 𝒳(A) exp(Σ_Y 𝐕(Y; A)) e^{-½Γ(A + μ)} dA / ∫ e^{-½Γ(A)} dA`, by the translation
`A = A'' - μ`, which leaves the Lebesgue measure invariant. -/
theorem integral_shift (Γ : QuadraticForm ℝ (T → F)) (μ : T → F) (l : P) :
    (D.shift μ).integral m Γ l =
      (∫ A, Real.exp (-Γ A / 2))⁻¹ • ∫ A, Real.exp (-Γ (A + μ) / 2) • D.integrand m l A := by
  rw [integral_def, integral_gaussianOfForm, ← integral_smul]
  simp_rw [integrand_shift, div_eq_inv_mul, mul_smul]
  rw [← integral_add_right_eq_self _ μ]
  simp

end FluctuationData

/-- **The arithmetic of `lem:data-mean`(i)**: for a domain with at most `8M⁴k` bonds, `k` cubes and
the linear size `d ≥ 0`, and `κ ≥ 1`, `½ N² e^{-2κ(d + k)} ≤ 32 M⁸ e^{-4/5 κ d}`, by
`k² e^{-2κk} ≤ 1`. -/
private theorem half_card_sq_mul_exp_le {M κ d : ℝ} {N k : ℕ} (hN : (N : ℝ) ≤ 8 * M ^ 4 * k)
    (hd : 0 ≤ d) (hκ : 1 ≤ κ) :
    1 / 2 * (N : ℝ) ^ 2 * Real.exp (-(2 * κ * (d + k))) ≤
      32 * M ^ 8 * Real.exp (-(4 / 5 * κ * d)) := by
  have h1 : (N : ℝ) ^ 2 ≤ 64 * M ^ 8 * k ^ 2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg N) hN 2).trans_eq (by ring)
  have h2 : (k : ℝ) ^ 2 * Real.exp (-(2 * κ * k)) ≤ 1 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have he : (k : ℝ) ^ 2 ≤ Real.exp (2 * κ * k) := by
      calc (k : ℝ) ^ 2 ≤ (k + 1) ^ 2 := by nlinarith
        _ ≤ Real.exp k ^ 2 := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) 2
        _ = Real.exp (2 * k) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (2 * κ * k) := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact he
  have h3 : Real.exp (-(2 * κ * d)) ≤ Real.exp (-(4 / 5 * κ * d)) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hsplit :
      Real.exp (-(2 * κ * (d + k))) = Real.exp (-(2 * κ * d)) * Real.exp (-(2 * κ * k)) := by
    rw [← Real.exp_add]; ring_nf
  have ha := Real.exp_pos (-(2 * κ * d))
  have hb := Real.exp_pos (-(2 * κ * k))
  have hM : 0 ≤ M ^ 8 := by positivity
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos ha hb).le,
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hM ha.le), mul_le_mul_of_nonneg_left h3 hM]

/-! ### The kernels of the potentials -/

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [AddCommGroup F] [Module ℝ F]
  (D : FluctuationData T F P ι 𝔊 E)

/-- **The potentials with kernels bounded by `ε_𝒬`** (Core, `lem:data-mean`(i), the second
statement): below the threshold `t` every potential is `𝐕(Y; A) = ½⟨A, 𝒬(Y; A)A⟩ + 𝐕''(Y; A)`,
with the kernel of `𝒬` bounded as in `eq:data-potential-bounds` with `ε_𝒬` in the place of `ε_V`,
`|𝒦(b, b')(X, X')| ≤ ε_𝒬 e^{-2κ(d_n(Y) + #(Y))} ν(X) ν(X')`, and
`|𝐕''(Y; A)| ≤ E₀ ε_V e^{-4/5 κ d_n(Y)}`.  The kernel is existential, as in
`def:fluctuation-data`(ii); for `ε_𝒬 = ε_V` this is the decomposition of the conditions `IsData`
(`IsData.isKernelBounded`). -/
def IsKernelBounded (Y : DomainGeometry T ι) (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV εQ t : ℝ) :
    Prop :=
  ∀ y, ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ Y.bonds y, ν (A b) < t) →
    ∃ K : T → T → LinearMap.BilinMap ℝ F ℂ,
      (∀ b b' X X', ‖K b b' X X'‖ ≤
        εQ * Real.exp (-(2 * κ * (Y.size y + Y.numCubes y))) * ν X * ν X') ∧
      ‖D.potential y l A - (1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, K b b' (A b) (A b')‖ ≤
        E₀ * εV * Real.exp (-(4 / 5 * κ * Y.size y))

variable {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV εQ t : ℝ}

/-- **The data have kernels bounded by `ε_V`**: the decomposition of `def:fluctuation-data`(ii). -/
theorem IsData.isKernelBounded [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
    [NormedAddCommGroup P] [NormedSpace ℂ P] [MeasurableSpace F] [∀ G, MeasurableSpace (E G)]
    (hD : D.IsData Y ν 𝓛 κ E₀ εV t) : D.IsKernelBounded Y ν 𝓛 κ E₀ εV εV t :=
  hD.potential_decomposition

/-- The bounds of the kernels and of the remainders hold with larger constants. -/
theorem IsKernelBounded.mono (h : D.IsKernelBounded Y ν 𝓛 κ E₀ εV εQ t) {εV' εQ' : ℝ}
    (hE₀ : 0 ≤ E₀) (hεV : εV ≤ εV') (hεQ : εQ ≤ εQ') : D.IsKernelBounded Y ν 𝓛 κ E₀ εV' εQ' t :=
  fun y l hl A hA ↦ (h y l hl A hA).imp fun _ hK ↦
    ⟨fun b b' X X' ↦ (hK.1 b b' X X').trans <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hεQ (Real.exp_pos _).le)
        (apply_nonneg ν X)) (apply_nonneg ν X'),
      hK.2.trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεV hE₀)
        (Real.exp_pos _).le⟩

/-- **The bound of the shifted potentials** (the step of the proof of `lem:data-mean`(i)): for a
kernel `𝒦` with entries bounded by `ε e ν(X) ν(X')`, fields `ν(A(b)) ≤ 4/3 t` and a shift
`ν(μ(b)) ≤ t/3`, the quadratic forms at `A - μ` and at `A` differ by at most `½ N² ε e t²`, `N` the
number of bonds. -/
theorem norm_quadratic_sub_le {B : Finset T} (Kq : T → T → LinearMap.BilinMap ℝ F ℂ) {ε e : ℝ}
    (hKq : ∀ b b' X X', ‖Kq b b' X X'‖ ≤ ε * e * ν X * ν X') (hε : 0 ≤ ε * e) {A μ : T → F}
    (hA : ∀ b ∈ B, ν (A b) ≤ 4 / 3 * t) (hμ : ∀ b, ν (μ b) ≤ t / 3) :
    ‖(1 / 2 : ℂ) * ∑ b ∈ B, ∑ b' ∈ B, Kq b b' ((A - μ) b) ((A - μ) b') -
        (1 / 2 : ℂ) * ∑ b ∈ B, ∑ b' ∈ B, Kq b b' (A b) (A b')‖ ≤
      1 / 2 * (B.card : ℝ) ^ 2 * (ε * e * t ^ 2) := by
  have hterm : ∀ b ∈ B, ∀ b' ∈ B,
      ‖Kq b b' ((A - μ) b) ((A - μ) b') - Kq b b' (A b) (A b')‖ ≤ ε * e * t ^ 2 := by
    intro b hb b' hb'
    have e1 : Kq b b' ((A - μ) b) ((A - μ) b') - Kq b b' (A b) (A b') =
        Kq b b' (μ b) (μ b') - Kq b b' (A b) (μ b') - Kq b b' (μ b) (A b') := by
      simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply]
      ring
    have hAb := hA b hb
    have hAb' := hA b' hb'
    have hμb := hμ b
    have hμb' := hμ b'
    have n1 := apply_nonneg ν (μ b)
    have n2 := apply_nonneg ν (μ b')
    have n3 := apply_nonneg ν (A b)
    have n4 := apply_nonneg ν (A b')
    have hin : ν (μ b) * ν (μ b') + ν (A b) * ν (μ b') + ν (μ b) * ν (A b') ≤ t ^ 2 := by
      nlinarith [mul_le_mul hμb hμb' n2 (by linarith), mul_le_mul hAb hμb' n2 (by linarith),
        mul_le_mul hμb hAb' n4 (by linarith)]
    rw [e1]
    calc _ ≤ ‖Kq b b' (μ b) (μ b')‖ + ‖Kq b b' (A b) (μ b')‖ + ‖Kq b b' (μ b) (A b')‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
      _ ≤ ε * e * ν (μ b) * ν (μ b') + ε * e * ν (A b) * ν (μ b') +
            ε * e * ν (μ b) * ν (A b') := add_le_add_three (hKq _ _ _ _) (hKq _ _ _ _) (hKq _ _ _ _)
      _ = ε * e * (ν (μ b) * ν (μ b') + ν (A b) * ν (μ b') + ν (μ b) * ν (A b')) := by ring
      _ ≤ ε * e * t ^ 2 := mul_le_mul_of_nonneg_left hin hε
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul]
  simp_rw [← Finset.sum_sub_distrib]
  have hs : ‖∑ b ∈ B, ∑ b' ∈ B, (Kq b b' ((A - μ) b) ((A - μ) b') - Kq b b' (A b) (A b'))‖ ≤
      (B.card : ℝ) ^ 2 * (ε * e * t ^ 2) := by
    refine (norm_sum_le_of_le B fun b hb ↦ norm_sum_le_of_le B fun b' hb' ↦
      hterm b hb b' hb').trans_eq ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by norm_num)

/-- **The shifted potentials** (Core, the proof of `lem:data-mean`(i)): if the potentials have
kernels bounded by `ε_𝒬 ≥ 0` below the threshold `5/3 t`, then the potentials of the data shifted by
a real `μ` with `ν(μ(b)) ≤ t/3` have, below `4/3 t`, the same kernels, and remainders bounded with
`ε_V + 2¹¹M⁸t²ε_𝒬`: `𝐕(Y; A - μ) = ½⟨A, 𝒬(Y; A - μ)A⟩ + 𝐕‴(Y; A)`, the terms of `𝐕‴` with `μ`
being at most `2¹¹M⁸t²ε_𝒬 e^{-4/5 κ d_n(Y)}` (`norm_quadratic_sub_le`).  The setting is that of
`IsMeanData.isData_shift`: `d_n(Y) ≥ 0`, at most `8M⁴#(Y)` bonds in a domain, `κ ≥ 1`, `E₀ ≥ 1`. -/
theorem IsKernelBounded.shift (h : D.IsKernelBounded Y ν 𝓛 κ E₀ εV εQ (5 / 3 * t)) {M : ℝ}
    (hY : Y.IsBondBounded M) (hd : Y.NonnegSize) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀) (hεQ : 0 ≤ εQ)
    {μ : T → F} (hμ : ∀ b, ν (μ b) ≤ t / 3) :
    (D.shift μ).IsKernelBounded Y ν 𝓛 κ E₀ (εV + 2 ^ 11 * M ^ 8 * t ^ 2 * εQ) εQ (4 / 3 * t) := by
  intro y l hl A hA
  obtain ⟨Kq, hKq, hV⟩ := h y l hl (A - μ) fun b hb ↦ by
    simpa only [Pi.sub_apply] using (map_sub_le_add ν (A b) (μ b)).trans_lt
      (by linarith [hμ b, hA b hb])
  refine ⟨Kq, hKq, ?_⟩
  set e := Real.exp (-(2 * κ * (Y.size y + Y.numCubes y)))
  set e' := Real.exp (-(4 / 5 * κ * Y.size y))
  have hq := norm_quadratic_sub_le Kq hKq (mul_nonneg hεQ (Real.exp_pos _).le)
    (fun b hb ↦ (hA b hb).le) hμ
  have hfin : 1 / 2 * ((Y.bonds y).card : ℝ) ^ 2 * (εQ * e * t ^ 2) ≤
      32 * (M ^ 8 * t ^ 2 * εQ * e') := by
    have := mul_le_mul_of_nonneg_right (half_card_sq_mul_exp_le (hY y) (hd y) hκ)
      (mul_nonneg hεQ (sq_nonneg t))
    nlinarith
  have hX : 0 ≤ M ^ 8 * t ^ 2 * εQ * e' := by positivity
  have hdiff := norm_sub_le_norm_sub_add_norm_sub (D.potential y l (A - μ))
    ((1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, Kq b b' ((A - μ) b) ((A - μ) b'))
    ((1 / 2 : ℂ) * ∑ b ∈ Y.bonds y, ∑ b' ∈ Y.bonds y, Kq b b' (A b) (A b'))
  change ‖D.potential y l (A - μ) - _‖ ≤ _
  nlinarith

end FluctuationData

/-! ### Data with a mean -/

namespace FluctuationData

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P]
  [NormedSpace ℂ P] [MeasurableSpace F] [∀ G, MeasurableSpace (E G)]
  (D : FluctuationData T F P ι 𝔊 E)

/-- **Data for a fluctuation integral with a mean** (Core, `def:data-mean`): data whose
potentials and marked factors are defined, with the properties and bounds of
`def:fluctuation-data`, for the fields with `ν(A(b)) < 5/3 t` at their bonds (the conditions
`IsData` at the threshold `5/3 t`), and whose cut-offs equal `1` where `ν X < t` and vanish where
`ν X ≥ t`.  The cut-off clauses of `IsData` at `5/3 t` follow from these two. -/
structure IsMeanData (Y : DomainGeometry T ι) (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV t : ℝ) :
    Prop where
  /-- The conditions of `def:fluctuation-data` for the fields with `ν(A(b)) < 5/3 t`. -/
  isData_five_thirds : D.IsData Y ν 𝓛 κ E₀ εV (5 / 3 * t)
  /-- A cut-off is `1` where `ν X < t`. -/
  cutoff_eq_one_of_lt : ∀ b X, ν X < t → D.cutoff b X = 1
  /-- A cut-off is `0` where `ν X ≥ t`. -/
  cutoff_eq_zero : ∀ b X, t ≤ ν X → D.cutoff b X = 0

variable {D} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t : ℝ}

/-- **Data with a mean are data at the threshold `t`** (Core, `def:data-mean`): the potentials and
the marked factors have their properties below `5/3 t`, hence below `t`, and the cut-offs are `1`
where `ν X < t/2 ≤ t`. -/
theorem IsMeanData.isData (hD : D.IsMeanData Y ν 𝓛 κ E₀ εV t) : D.IsData Y ν 𝓛 κ E₀ εV t :=
  hD.isData_five_thirds.of_threshold (fun X hX ↦ by linarith [apply_nonneg ν X])
    (fun b X hX ↦ hD.cutoff_eq_one_of_lt b X (by linarith [apply_nonneg ν X])) hD.cutoff_eq_zero

/-- **The data shifted by `μ` are data with `ε'_V` once their potentials have the decomposition**
with `ε'_V` (Core, the proof of `lem:data-mean`(i)): for data with a mean and a real `μ` with
`ν(μ(b)) ≤ t/3`, the cut-offs, the potentials below `4/3 t` and the marked factors of the shifted
data have the properties of `def:fluctuation-data` at the threshold `4/3 t`, with the cut-offs of
`def:fluctuation-data`(i) equal to `1` where `ν X < 2/3 t` (see `IsMeanData.isData_shift`); the
bounds of the potentials are the hypothesis `IsKernelBounded`.  The measurability of the
translations (`MeasurableSub F`) holds in the Core's setting. -/
theorem IsMeanData.isData_shift_of_isKernelBounded_shift [MeasurableSub F]
    (hD : D.IsMeanData Y ν 𝓛 κ E₀ εV t) {μ : T → F}
    (hμ : ∀ b, ν (μ b) ≤ t / 3) {εV' : ℝ} (hεV' : 0 ≤ εV')
    (hK : (D.shift μ).IsKernelBounded Y ν 𝓛 κ E₀ εV' εV' (4 / 3 * t)) :
    (D.shift μ).IsData Y ν 𝓛 κ E₀ εV' (4 / 3 * t) := by
  have h := hD.isData_five_thirds
  have hlt : ∀ b X, ν X < 4 / 3 * t → ν (X - μ b) < 5 / 3 * t := fun b X hX ↦ by
    linarith [map_sub_le_add ν X (μ b), hμ b]
  have hmeas : Measurable fun A : T → F ↦ A - μ := measurable_id.sub_const μ
  exact
    { εV_nonneg := hεV'
      measurable_cutoff := fun b ↦ (h.measurable_cutoff b).comp (measurable_id.sub_const _)
      cutoff_mem_Icc := fun b X ↦ h.cutoff_mem_Icc b _
      cutoff_eq_one := fun b X hX ↦ hD.cutoff_eq_one_of_lt b _ (by
        linarith [map_sub_le_add ν X (μ b), hμ b])
      cutoff_eq_zero := fun b X hX ↦ hD.cutoff_eq_zero b _ (by
        have := map_add_le_add ν (X - μ b) (μ b)
        rw [sub_add_cancel] at this
        linarith [hμ b])
      measurable_potential := fun y l hl ↦ (h.measurable_potential y l hl).comp hmeas
      potential_congr := fun y l A A' hAA' ↦
        h.potential_congr y l _ _ fun b hb ↦ by simp [hAA' b hb]
      differentiableOn_potential := fun y A hA ↦
        h.differentiableOn_potential y (A - μ) fun b hb ↦ hlt b _ (hA b hb)
      potential_decomposition := hK
      measurable_marked := fun G l hl ↦ (h.measurable_marked G l hl).comp hmeas
      marked_congr := fun G l A A' hAA' ↦
        h.marked_congr G l _ _ fun b hb ↦ by simp [hAA' b hb]
      differentiableOn_marked := fun G A hA ↦
        h.differentiableOn_marked G (A - μ) fun b hb ↦ hlt b _ (hA b hb)
      bounded_marked := fun G ↦ (h.bounded_marked G).imp fun C hC l hl A hA ↦
        hC l hl (A - μ) fun b hb ↦ hlt b _ (hA b hb) }

/-- **`lem:data-mean`(i)**, the first statement (Core): the data shifted by a real `μ` with
`ν(μ(b)) ≤ t/3` are data of a fluctuation integral with the threshold `4/3 t` and the constants
`(κ, E₀, ε'_V)`, `ε'_V = (1 + 2¹¹M⁸t²) ε_V`.

* **The cut-offs of `def:fluctuation-data`(i) equal `1` where `ν X < t/2`** (`IsData`).  With the
  Core's `ν X ≤ t/2` the lemma is false: the shifted cut-off then has to be `1` where
  `ν X ≤ 2/3 t`, but `ν(X - μ(b))` can equal `t` there, where the cut-off of the data vanishes
  (`IsMeanData.exists_cutoff_shift_eq_zero`: `F = ℝ`, `t = 3`, `μ(b) = -1`, `X = 2`).  The Core's
  proof reads "`‖X‖ < 2/3 t`", the strict version.
* **The setting.**  The hypotheses `NonnegSize` (`d_n(Y) ≥ 0`), `IsBondBounded M` (a domain
  carries at most `8M⁴#(Y)` bonds), `1 ≤ κ`, `1 ≤ E₀` and the measurability of the translations
  (`MeasurableSub F`) hold in the Core's setting and its proof uses them; the abstract geometry
  `Y` and space `F` do not carry them.  Without `NonnegSize`, or without measurable
  translations, the statement fails. -/
theorem IsMeanData.isData_shift [MeasurableSub F] (hD : D.IsMeanData Y ν 𝓛 κ E₀ εV t) {M : ℝ}
    (hY : Y.IsBondBounded M) (hd : Y.NonnegSize) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀) {μ : T → F}
    (hμ : ∀ b, ν (μ b) ≤ t / 3) :
    (D.shift μ).IsData Y ν 𝓛 κ E₀ ((1 + 2 ^ 11 * M ^ 8 * t ^ 2) * εV) (4 / 3 * t) := by
  have hεV := hD.isData_five_thirds.εV_nonneg
  have hc : 0 ≤ 2 ^ 11 * M ^ 8 * t ^ 2 := by positivity
  refine hD.isData_shift_of_isKernelBounded_shift hμ (mul_nonneg (by linarith) hεV) ?_
  exact (hD.isData_five_thirds.isKernelBounded.shift hY hd hκ hE₀ hεV hμ).mono (by linarith)
    (le_of_eq (by ring)) (by nlinarith)

/-- **`lem:data-mean`(i)**, the second statement (Core): if the kernels of the potentials are
bounded with a number `0 ≤ ε_𝒬 ≤ ε_V` in the place of `ε_V` (`IsKernelBounded`, below the
threshold `5/3 t` of the data with a mean), the data shifted by a real `μ` with
`ν(μ(b)) ≤ t/3` are data with the threshold `4/3 t` and the constants `(κ, E₀, ε'_V)`,
`ε'_V = ε_V + 2¹¹M⁸t²ε_𝒬`.  As the Core's proof notes, the shifted potentials keep their kernels,
bounded with `ε_𝒬` (`IsKernelBounded.shift`).  The setting is that of `isData_shift`; the Core's
`ε_𝒬` is a positive number. -/
theorem IsMeanData.isData_shift_of_isKernelBounded [MeasurableSub F]
    (hD : D.IsMeanData Y ν 𝓛 κ E₀ εV t) {εQ : ℝ}
    (hQ : D.IsKernelBounded Y ν 𝓛 κ E₀ εV εQ (5 / 3 * t)) (hεQ : 0 ≤ εQ) (hεQV : εQ ≤ εV)
    {M : ℝ} (hY : Y.IsBondBounded M) (hd : Y.NonnegSize) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀)
    {μ : T → F} (hμ : ∀ b, ν (μ b) ≤ t / 3) :
    (D.shift μ).IsData Y ν 𝓛 κ E₀ (εV + 2 ^ 11 * M ^ 8 * t ^ 2 * εQ) (4 / 3 * t) := by
  have hc : 0 ≤ 2 ^ 11 * M ^ 8 * t ^ 2 * εQ := by positivity
  exact hD.isData_shift_of_isKernelBounded_shift hμ (by linarith)
    ((hQ.shift hY hd hκ hE₀ hεQ hμ).mono (by linarith) le_rfl (by linarith))

end FluctuationData

/-- **`lem:data-mean`(i) is false with the Core's non-strict cut-offs** (the evidence for the
strict `def:fluctuation-data`(i) of `FluctuationData.IsData`): there are data with a mean at the
threshold `t = 3` and the positive constants `κ = E₀ = ε_V = 1` (on `F = ℝ`, one bond, no domains
and no marked factors, `χ = 1_{|X| < 3}`), a
shift `μ` with `|μ| = t/3` and a field `X` with `|X| = 2/3 t = ½ · 4/3 t` at which the shifted
cut-off vanishes, where the Core's threshold `4/3 t` asks it to be `1`. -/
theorem FluctuationData.IsMeanData.exists_cutoff_shift_eq_zero :
    ∃ (D : FluctuationData Unit ℝ ℂ Empty Empty (fun _ ↦ ℂ)) (μ : Unit → ℝ) (X : ℝ),
      D.IsMeanData ⟨Empty.elim, Empty.elim, Empty.elim⟩ (normSeminorm ℝ ℝ) Set.univ 1 1 1 3 ∧
        ‖μ ()‖ = 3 / 3 ∧ ‖X‖ = 4 / 3 * 3 / 2 ∧ (D.shift μ).cutoff () X = 0 := by
  let D : FluctuationData Unit ℝ ℂ Empty Empty (fun _ ↦ ℂ) :=
    ⟨fun _ X ↦ if |X| < 3 then 1 else 0, Empty.elim, Empty.elim, Empty.elim⟩
  have h1 : ∀ X : ℝ, |X| < 3 → D.cutoff () X = 1 := fun X hX ↦ by simp [D, hX]
  have h0 : ∀ X : ℝ, 3 ≤ |X| → D.cutoff () X = 0 := fun X hX ↦ by simp [D, not_lt.2 hX]
  refine ⟨D, fun _ ↦ -1, 2, ⟨⟨zero_le_one, fun _ ↦ ?_, fun _ X ↦ ?_, fun _ X hX ↦ h1 X ?_,
    fun _ X hX ↦ h0 X ?_, fun y ↦ y.elim, fun y ↦ y.elim, fun y ↦ y.elim, fun y ↦ y.elim,
    fun G ↦ G.elim, fun G ↦ G.elim, fun G ↦ G.elim, fun G ↦ G.elim⟩, fun _ X hX ↦ h1 X hX,
    fun _ X hX ↦ h0 X hX⟩,
    by norm_num, by norm_num, h0 _ (by norm_num)⟩
  · exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const
      measurable_const
  · by_cases hX : |X| < 3
    · simp [D, hX]
    · simp [D, hX]
  · simp only [coe_normSeminorm, Real.norm_eq_abs] at hX
    linarith
  · simp only [coe_normSeminorm, Real.norm_eq_abs] at hX
    linarith

/-! ### The mean -/

namespace FibrePairing

variable {T F W P : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup W]
  [NormedSpace ℂ W] [NormedAddCommGroup P] [NormedSpace ℂ P] (c : FibrePairing F W)

/-- **A mean** for data with a mean (Core, `def:data-mean`): a function `ã = μ + iμ'` of the
parameters `λ` with values in the complex functions on the bonds, given by its real and imaginary
parts `(μ, μ')` (the parts of `𝔤^c = 𝔤 ⊕ i𝔤`, `ã(b) = incl μ(b) + i incl μ'(b)`), holomorphic in
`λ ∈ 𝓛`, with `‖Re ã(b)‖ ≤ t/3` and `‖Im ã(b)‖ ≤ η_m` at every bond, in the seminorm `ν` of `F`
in which the data are measured (`FluctuationData.IsData`). -/
structure IsMean (ν : Seminorm ℝ F) (𝓛 : Set P) (t ηm : ℝ) (a : P → (T → F) × (T → F)) :
    Prop where
  /-- `‖Re ã(b)‖ ≤ t/3`. -/
  re_le : ∀ l ∈ 𝓛, ∀ b, ν ((a l).1 b) ≤ t / 3
  /-- `‖Im ã(b)‖ ≤ η_m`. -/
  im_le : ∀ l ∈ 𝓛, ∀ b, ν ((a l).2 b) ≤ ηm
  /-- `ã` is holomorphic in `λ`. -/
  differentiableOn : DifferentiableOn ℂ
    (fun l ↦ c.fieldIncl (a l).1 + (I : ℂ) • c.fieldIncl (a l).2) 𝓛

/-- **A mean at parameters pulled back along a holomorphic map** `φ : P' → P` which maps `𝓛'` into
`𝓛`: `λ' ↦ ã(φ λ')` is a mean on `𝓛'`. -/
theorem IsMean.comp {c : FibrePairing F W} {ν : Seminorm ℝ F} {𝓛 : Set P} {t ηm : ℝ}
    {a : P → (T → F) × (T → F)} (h : c.IsMean ν 𝓛 t ηm a) {P' : Type*} [NormedAddCommGroup P']
    [NormedSpace ℂ P'] {𝓛' : Set P'} {φ : P' → P} (hφ : DifferentiableOn ℂ φ 𝓛')
    (hmaps : Set.MapsTo φ 𝓛' 𝓛) : c.IsMean ν 𝓛' t ηm fun l ↦ a (φ l) where
  re_le _ hl := h.re_le _ (hmaps hl)
  im_le _ hl := h.im_le _ (hmaps hl)
  differentiableOn := h.differentiableOn.comp hφ hmaps

end FibrePairing

/-! ### The activities with a mean -/

section ParamTerm

variable {T F W Q Q' : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {ι 𝔊 : Type*} [DecidableEq Q]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {P : Type*} {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [Fintype ι] [Fintype 𝔊] {D : FluctuationData T F P ι 𝔊 E} {K : FluctuationGeometry T ι 𝔊 Q}
  (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
  (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W)

namespace FluctuationData

/-- **`lem:data-mean`(ii), the first statement** (Core): where `Q(s) ∈ 𝒬`, the term `f(Z₀; s)`
with the mean `ã = μ + iμ'` is the term of the data shifted by `μ` (`FluctuationData.shift`),
formed with the source `v(s; X) + i Q(s) μ'₀` (the mean `i μ'`) in the place of `v(s; X)`.  The
data are local (`IsLocal`, `IsMarkedOn`): `𝖥(Z₀; ·)` reads the field on `S₀` only, where the
translation by `μ₀` is the shift by `μ`. -/
theorem paramTerm_mean (hD : D.IsLocal K.toDomainGeometry) (hK : D.IsMarkedOn K) (l : P)
    (μ μ' : T → F) (Z₀ : Finset Q) (s : Q' → ℂ)
    (hQ : (O l Z₀ s).condForm c (K.bondsIn Z₀) ∈ complexGaussianForms (K.bondsIn Z₀ → F)) :
    D.paramTerm K m c O l (μ, μ') Z₀ s = (D.shift μ).paramTerm K m c O l (0, μ') Z₀ s := by
  rw [paramTerm_def, paramTerm_def, paramIntegral_def, paramIntegral_def,
    ConditioningOperators.condIntegral_mean _ c _ hQ]
  refine congrArg₂ _ rfl (funext fun A ↦ ?_)
  rw [resummedTerm_shift]
  refine hD.resummedTerm_congr m hK l Z₀ fun b hb ↦ ?_
  simp [Prod.map, hb]

/-- **`lem:data-mean`(ii), real means** (Core): where `Q(s) ∈ 𝒬`, the term `f(Z₀; s)` with a real
mean `μ` is the term `f(Z₀; s)` of the data shifted by `μ`. -/
theorem paramTerm_mean_real (hD : D.IsLocal K.toDomainGeometry) (hK : D.IsMarkedOn K) (l : P)
    (μ : T → F) (Z₀ : Finset Q) (s : Q' → ℂ)
    (hQ : (O l Z₀ s).condForm c (K.bondsIn Z₀) ∈ complexGaussianForms (K.bondsIn Z₀ → F)) :
    D.paramTerm K m c O l (μ, 0) Z₀ s = (D.shift μ).paramTerm K m c O l 0 Z₀ s :=
  paramTerm_mean m c O hD hK l μ 0 Z₀ s hQ

end FluctuationData

end ParamTerm

section Activity

variable {n : ℕ} [NeZero n] (g G : CubeGrid n) {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E']
  {T F W ι 𝔊 P : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup W] [NormedSpace ℂ W] {E : 𝔊 → Type*} [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [Fintype ι] [Fintype 𝔊]
  {D : FluctuationData T F P ι 𝔊 E} {K : FluctuationGeometry T ι 𝔊 g.Idx}

/-- **`lem:data-mean`(ii) for the activities** (Core): the activities `𝖧(Z)` with the mean
`ã = μ + iμ'` are those of the data shifted by `μ`, formed with the source `v(s; X) + iQ(s)μ'₀`.
The terms `f(Z₀; ·)` agree where `Q(s) ∈ 𝒬` (`FluctuationData.paramTerm_mean`); here this holds,
for the nonempty `Z₀` (those of the pairs `(Z, Z₀)`), on an open set `U Z₀` of the parameters which
contains the box `[0, 1]^{cubes}` on which the coefficients `f_σ` are formed, and the terms with
the mean are holomorphic there (`lem:data-mean`(iii) and `lem:activity-term` give both on the
polydisc `|s(Δ)| < e^{κ₁+1}` of all the parameters outside the centre of `Z₀`). -/
theorem activity_paramTerm_mean (hD : D.IsLocal K.toDomainGeometry) (hK : D.IsMarkedOn K)
    (m : ContinuousMultilinearMap ℂ E E') (c : FibrePairing F W)
    (O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W) (l : P) (μ μ' : T → F)
    {U : Finset g.Idx → Set (G.Idx → ℂ)} (hU : ∀ Z₀, IsOpen (U Z₀))
    (hbox : ∀ Z₀, ParamExp.unitBox Finset.univ 0 ⊆ U Z₀)
    (hf : ∀ Z₀ : Finset g.Idx, Z₀.Nonempty →
      AnalyticOnNhd ℂ (D.paramTerm K m c O l (μ, μ') Z₀) (U Z₀))
    (hQ : ∀ Z₀ : Finset g.Idx, Z₀.Nonempty → ∀ s ∈ U Z₀,
      (O l Z₀ s).condForm c (K.bondsIn Z₀) ∈ complexGaussianForms (K.bondsIn Z₀ → F))
    (Z : Finset G.Idx) :
    activity g G (D.paramTerm K m c O l (μ, μ')) Z =
      activity g G ((D.shift μ).paramTerm K m c O l (0, μ')) Z :=
  activity_congr_of_eqOn_of_isOpen (fun Z₀ _ ↦ hU Z₀)
    (fun Z₀ _ ↦ (ParamExp.unitBox_zero_mono (Finset.subset_univ _)).trans (hbox Z₀))
    (fun Z₀ hZ₀ ↦ hf Z₀ hZ₀.nonempty) fun Z₀ hZ₀ s hs ↦
      FluctuationData.paramTerm_mean m c O hD hK l μ μ' Z₀ s (hQ Z₀ hZ₀.nonempty s hs)

end Activity

end CoreLean.WilsonLoop
