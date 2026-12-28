/-
Data with a mean at the step (`def:data-mean`, `lem:data-mean` of BALABAN_CORE.tex).

* `condI_translate`: the translation of the integration variable in `eq:conditioned-term`;
* `FluctData.ShiftBd`, `FluctData.shiftD`: the data shifted by a real function `μ`, with the threshold `(4/3)t`; the data `d`
  itself has its potentials and marked factors for `‖A(b)‖ < (5/3)t`, and `CutOne d t` says that its cut-offs equal one where
  `‖X‖ < t` and zero elsewhere; `shift_bd`: `lem:data-mean`(i);
* `IsMean`: a mean `ã = m + iν`; a function on `𝖻^*(Λ)` is extended by zero; `ActStep.actHm`: the activities with the mean;
* `actHm_eq`: `lem:data-mean`(ii), first statement; `actHm_real`: the case of a real mean;
* `actHm_analytic`, `actHm_le`, `actHm_mark_le`: `lem:data-mean`(iii) for the activities, with `θ = C_mη_m²M⁴`; these are
  `prop:mean-integral`(i), (v) and the last part of `lem:marked-activity`.
-/
module

public import CoreLean.ParamTermCongr
public import CoreLean.StepActMark

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace ComplexGauss

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The translation of the variable in the Gaussian integral with a source. -/
lemma srcI_translate {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) (u : ι → ℂ) (m : ι → ℝ) (Ψ : (ι → ℝ) → E) :
    srcI Q (u + Q *ᵥ cV m) Ψ = Complex.exp (1 / 2 * (cV m ⬝ᵥ (Q *ᵥ cV m)) + cV m ⬝ᵥ u) • srcI Q u fun x => Ψ (x - m) := by
  have hexp : ∀ x : ι → ℝ, -(1 / 2) * qf Q (x - m) - cV (x - m) ⬝ᵥ (u + Q *ᵥ cV m) =
      (1 / 2 * (cV m ⬝ᵥ (Q *ᵥ cV m)) + cV m ⬝ᵥ u) + (-(1 / 2) * qf Q x - cV x ⬝ᵥ u) := fun x => by
    have e : cV (x - m) = cV x - cV m := funext fun i => by simp [cV]
    have h : cV m ⬝ᵥ (Q *ᵥ cV x) = cV x ⬝ᵥ (Q *ᵥ cV m) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.1, dotProduct_comm]
    unfold qf
    rw [e, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, sub_dotProduct, dotProduct_add, dotProduct_add, h]
    ring
  unfold srcI
  rw [← integral_sub_right_eq_self (fun x : ι → ℝ =>
    Complex.exp (-(1 / 2) * qf Q x - cV x ⬝ᵥ (u + Q *ᵥ cV m)) • Ψ x) m, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show Complex.exp (-(1 / 2) * qf Q (x - m) - cV (x - m) ⬝ᵥ (u + Q *ᵥ cV m)) • Ψ (x - m) = _
  rw [hexp x, Complex.exp_add, mul_smul]

/-- **The translation `A = A'' - m`** in the conditioned integral with the source `u + Qm`. -/
theorem condI_translate [CompleteSpace E] {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) (u : ι → ℂ) (m : ι → ℝ) (Φ : (ι → ℝ) → E) :
    condI Q (u + Q *ᵥ cV m) Φ = condI Q u fun x => Φ (x - m) := by
  have hZ : ∀ v : ι → ℂ, Zv Q v = srcI Q v fun _ => (1 : ℂ) := fun v => by simp [Zv, srcI]
  rw [condI_eq hQ, condI_eq hQ, srcI_translate hQ u m Φ, hZ (u + Q *ᵥ cV m), srcI_translate hQ u m (fun _ => (1 : ℂ)), ← hZ u,
    smul_smul, smul_eq_mul, mul_inv]
  congr 1
  rw [mul_right_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]

omit [DecidableEq ι] in
lemma nsq_reV_imV (v : ι → ℂ) : nsq (reV v) + nsq (imV v) = ∑ i, ‖v i‖ ^ (2 : ℕ) := by
  unfold nsq reV imV
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- `Σ|Qz|² ≤ ‖Q‖²Σ|z|²`. -/
lemma sum_mulVec_le {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (Q : Matrix ι' ι ℂ) (z : ι → ℂ) :
    ∑ i, ‖(Q *ᵥ z) i‖ ^ (2 : ℕ) ≤ ‖Q‖ ^ (2 : ℕ) * ∑ i, ‖z i‖ ^ (2 : ℕ) := by
  have h1 := Matrix.l2_opNorm_mulVec Q (WithLp.toLp 2 z)
  have h3 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h3
  exact h3

lemma norm_symM_le (M : Matrix ι ι ℂ) : ‖symM M‖ ≤ ‖M‖ := by
  unfold symM
  refine (norm_smul_le _ _).trans ?_
  have h := norm_add_le M Mᵀ
  rw [norm_transposeM] at h
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
  linarith only [h]

end ComplexGauss

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

/-! ### The shifted data -/

section Shift

variable {G : GaugeGroup N} {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV εV' t : ℝ}

omit [NeZero N] in
lemma cut_sub (R : Set (Bd S n)) (B B' : Fd N S n) : cut R (B - B') = cut R B - cut R B' := by
  funext μ y
  show (if (μ, y) ∈ R then B μ y - B' μ y else 0) = (if (μ, y) ∈ R then B μ y else 0) - if (μ, y) ∈ R then B' μ y else 0
  split_ifs
  · rfl
  · rw [sub_zero]

omit [NeZero N] in
lemma cut_cut {R R' : Set (Bd S n)} (h : R ⊆ R') (B : Fd N S n) : cut R (cut R' B) = cut R B := by
  funext μ y
  show (if (μ, y) ∈ R then (if (μ, y) ∈ R' then B μ y else 0) else 0) = if (μ, y) ∈ R then B μ y else 0
  by_cases hb : (μ, y) ∈ R
  · rw [ite_eq_left hb, ite_eq_left hb, ite_eq_left (h hb)]
  · rw [ite_eq_right hb, ite_eq_right hb]

omit [NeZero N] in
/-- The translates by a function of the size `≤ ⅓t` of the functions below `(4/3)t` are below `(5/3)t`. -/
lemma shift_small (hG : G.LieInput) {R : Set (Bd S n)} {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (ht : 0 < t)
    (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) {A : Fd N S n} (hA : A ∈ SmallFd G R (4 / 3 * t)) :
    A - cut R μ ∈ SmallFd G R (5 / 3 * t) := by
  have h1 : ∀ κ y, (κ, y) ∈ R → cut R μ κ y = μ κ y := fun κ y hb => ite_eq_left hb
  have h2 : ∀ κ y, (κ, y) ∉ R → cut R μ κ y = 0 := fun κ y hb => ite_eq_right hb
  refine ⟨fun κ y => ?_, fun κ y hb => ?_, fun κ y => ?_⟩
  · show A κ y - cut R μ κ y ∈ G.lie
    refine (GaugeGroup.lieSubmodule hG).sub_mem (hA.1 κ y) ?_
    by_cases hb : (κ, y) ∈ R
    · rw [h1 κ y hb]; exact hμ κ y
    · rw [h2 κ y hb]; exact G.zero_mem_lie
  · show A κ y - cut R μ κ y = 0
    rw [h2 κ y hb, hA.2.1 κ y hb, sub_zero]
  · show ‖A κ y - cut R μ κ y‖ < _
    have h3 : ‖cut R μ κ y‖ ≤ 1 / 3 * t := by
      by_cases hb : (κ, y) ∈ R
      · rw [h1 κ y hb]; exact hμt κ y
      · rw [h2 κ y hb, norm_zero]; linarith only [ht]
    have h4 := norm_sub_le (A κ y) (cut R μ κ y)
    have h5 := hA.2.2 κ y
    linarith only [h3, h4, h5]

/-- The set of the small real functions is Borel. -/
lemma measurableSet_smallFd (hG : G.LieInput) (R : Set (Bd S n)) (t : ℝ) : MeasurableSet (SmallFd (N := N) G R t) := by
  have hcl : MeasurableSet G.lie :=
    (Submodule.closed_of_finiteDimensional (GaugeGroup.lieSubmodule hG)).measurableSet
  have hev : ∀ (κ : Fin 4) y, Measurable fun A : Fd N S n => A κ y := fun κ y =>
    (measurable_pi_apply y).comp (measurable_pi_apply κ)
  have e : SmallFd (N := N) G R t = (⋂ κ : Fin 4, ⋂ y, (fun A : Fd N S n => A κ y) ⁻¹' G.lie) ∩
      ((⋂ κ : Fin 4, ⋂ y, {A : Fd N S n | (κ, y) ∉ R → A κ y = 0}) ∩ ⋂ κ : Fin 4, ⋂ y, {A : Fd N S n | ‖A κ y‖ < t}) := by
    ext A; simp only [SmallFd, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
  rw [e]
  refine (MeasurableSet.iInter fun κ => MeasurableSet.iInter fun y => hev κ y hcl).inter
    ((MeasurableSet.iInter fun κ => MeasurableSet.iInter fun y => ?_).inter
      (MeasurableSet.iInter fun κ => MeasurableSet.iInter fun y => measurableSet_lt (hev κ y).norm measurable_const))
  by_cases hb : (κ, y) ∈ R
  · have : {A : Fd N S n | (κ, y) ∉ R → A κ y = 0} = univ := eq_univ_of_forall fun A h => absurd hb h
    rw [this]; exact MeasurableSet.univ
  · have : {A : Fd N S n | (κ, y) ∉ R → A κ y = 0} = (fun A : Fd N S n => A κ y) ⁻¹' {0} := by
      ext A; exact ⟨fun h => h hb, fun h _ => h⟩
    rw [this]; exact hev κ y (measurableSet_singleton 0)

/-- **The cut-offs of `def:data-mean`** for the threshold `t`. -/
def CutOne (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) : Prop :=
  ∀ b, ∀ X ∈ G.lie, d.χ b X = if ‖X‖ < t then 1 else 0

/-- **The constants `(κ, E₀, ε'_V)` of the potentials shifted by `μ`**, at the threshold `(4/3)t`. -/
def FluctData.ShiftBd (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (μ : Fd N S n) (εV' : ℝ) : Prop :=
  ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) (4 / 3 * t),
    ∃ (Qf : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
      d.V Y l (A - cut (S₀ S n Sb Y) μ) = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
      (∀ b b', ‖Qf b b'‖ ≤ εV' * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
      ‖V''‖ ≤ E₀ * εV' * Real.exp (-(4 / 5) * κ * dn Y)

/-- A strongly measurable function of the small functions, translated. -/
lemma shift_meas {E : Type*} [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [Zero E] (hG : G.LieInput) {R : Set (Bd S n)}
    {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (ht : 0 < t) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) {f : Fd N S n → E}
    (hf : StronglyMeasurable ((SmallFd G R (5 / 3 * t)).indicator f)) :
    StronglyMeasurable ((SmallFd G R (4 / 3 * t)).indicator fun A => f (A - cut R μ)) := by
  have hm : Measurable fun A : Fd N S n => A - cut R μ :=
    measurable_pi_iff.2 fun κ => measurable_pi_iff.2 fun y =>
      Measurable.sub_const (f := fun A : Fd N S n => A κ y) ((measurable_pi_apply y).comp (measurable_pi_apply κ)) _
  have e : ((SmallFd G R (4 / 3 * t)).indicator fun A => f (A - cut R μ)) =
      (SmallFd G R (4 / 3 * t)).indicator fun A => (SmallFd G R (5 / 3 * t)).indicator f (A - cut R μ) := by
    funext A
    by_cases hA : A ∈ SmallFd G R (4 / 3 * t)
    · rw [indicator_of_mem hA, indicator_of_mem hA, indicator_of_mem (shift_small hG hμ ht hμt hA)]
    · rw [indicator_of_notMem hA, indicator_of_notMem hA]
  rw [e]
  exact (hf.comp_measurable hm).indicator (measurableSet_smallFd hG R _)

/-- **The data shifted by `μ`** (`def:data-mean`(i)): data with the threshold `(4/3)t` (`lem:data-mean`(i)). -/
def FluctData.shiftD (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hG : G.LieInput) (ht : 0 < t) (hχ : CutOne d)
    {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) (hbd : d.ShiftBd μ εV') :
    FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV' (4 / 3 * t) where
  χ := fun b X => d.χ b (X - μ b.1 b.2)
  χ_meas := fun b => (d.χ_meas b).comp (measurable_id.sub_const _)
  χ_nonneg := fun b X => d.χ_nonneg b _
  χ_le := fun b X => d.χ_le b _
  χ_one := fun b X hX h => by
    have h1 : X - μ b.1 b.2 ∈ G.lie := (GaugeGroup.lieSubmodule hG).sub_mem hX (hμ _ _)
    rw [hχ b _ h1, ite_eq_left]
    have h2 := norm_sub_le X (μ b.1 b.2)
    have h3 := hμt b.1 b.2
    linarith only [h, h2, h3]
  χ_zero := fun b X hX h => by
    have h1 : X - μ b.1 b.2 ∈ G.lie := (GaugeGroup.lieSubmodule hG).sub_mem hX (hμ _ _)
    rw [hχ b _ h1, ite_eq_right]
    have h2 := norm_sub_norm_le X (μ b.1 b.2)
    have h3 := hμt b.1 b.2
    exact not_lt.2 (by linarith only [h, h2, h3])
  V := fun Y l A => d.V Y l (A - cut (S₀ S n Sb Y) μ)
  V_meas := fun Y hY l hl => (shift_meas hG hμ ht hμt (d.V_meas Y hY l hl).stronglyMeasurable).measurable
  V_holo := fun Y hY A hA => d.V_holo Y hY _ (shift_small hG hμ ht hμt hA)
  V_bd := hbd
  D := d.D
  D_ne := d.D_ne
  D_sub := d.D_sub
  X := fun g l A => d.X g l (A - cut (S₀ S n Sb (d.D g)) μ)
  X_meas := fun g l hl => shift_meas hG hμ ht hμt (d.X_meas g l hl)
  X_holo := fun g A hA => d.X_holo g _ (shift_small hG hμ ht hμt hA)
  Xs := d.Xs
  X_bd := fun g l hl A hA => d.X_bd g l hl _ (shift_small hG hμ ht hμt hA)

omit [NeZero N] in
/-- **`lem:data-mean`(i)**: the potentials shifted by `μ` have the constants `(κ, E₀, ε_V + 2¹¹M⁸t²ε_𝒬)`, if the operators
`𝒬(Y; A)` of the potentials are bounded with `ε_𝒬`. -/
theorem FluctData.shift_bd_op (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hn : n ≤ S.k)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀) (hG : G.LieInput) (ht : 0 < t) {μ : Fd N S n}
    (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) {εQ : ℝ} (hεQ : 0 ≤ εQ) (hQV : εQ ≤ εV)
    (hQ : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      ∃ (Qf : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
        d.V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
        (∀ b b', ‖Qf b b'‖ ≤ εQ * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
        ‖V''‖ ≤ E₀ * εV * Real.exp (-(4 / 5) * κ * dn Y)) :
    d.ShiftBd μ (εV + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ) := fun Y hY l hl A hA => by
  obtain ⟨Qf, V'', hV, hQf, hV''⟩ := hQ Y hY l hl _ (shift_small hG hμ ht hμt hA)
  have hcard := card_S₀_le S hn hM Sb Y
  obtain ⟨M, hMe⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hMe] at hM hcard ⊢
  have hM0 : 0 < M := by linarith only [hM]
  have hdn : 0 ≤ dn Y := Contracted.Grid.d_nonneg _ _
  obtain ⟨c, hc⟩ : ∃ c : Fd N S n, c = cut (S₀ S n Sb Y) μ := ⟨_, rfl⟩
  have hc1 : ∀ b : Bd S n, ‖c b.1 b.2‖ ≤ if b ∈ S₀ S n Sb Y then 1 / 3 * t else 0 := fun b => by
    rw [hc]
    show ‖if b ∈ S₀ S n Sb Y then μ b.1 b.2 else 0‖ ≤ _
    split_ifs
    · exact hμt _ _
    · rw [norm_zero]
  have hA1 : ∀ b : Bd S n, ‖A b.1 b.2‖ ≤ if b ∈ S₀ S n Sb Y then 4 / 3 * t else 0 := fun b => by
    split_ifs with h
    · exact (hA.2.2 _ _).le
    · rw [hA.2.1 b.1 b.2 h, norm_zero]
  rw [← hc] at hV ⊢
  generalize S₀ S n Sb Y = R at hcard hc1 hA1
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-2 * κ * (dn Y + Y.card)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact (Real.exp_pos _).le
  have hM8 : 0 ≤ 2 ^ 11 * M ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ := by positivity
  refine ⟨Qf, 1 / 2 * ∑ b, ∑ b', (Qf b b' (c b.1 b.2) (c b'.1 b'.2) - Qf b b' (c b.1 b.2) (A b'.1 b'.2) -
    Qf b b' (A b.1 b.2) (c b'.1 b'.2)) + V'', ?_, fun b b' => (hQf b b').trans
      (mul_le_mul_of_nonneg_right (by linarith only [hQV, hM8]) (Real.exp_pos _).le), ?_⟩
  · rw [hV, ← add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b' _ => ?_
    show Qf b b' (A b.1 b.2 - c b.1 b.2) (A b'.1 b'.2 - c b'.1 b'.2) = _
    rw [map_sub, map_sub, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
    ring
  · -- the terms with `μ`
    have h1 : ∀ b b' : Bd S n, ‖Qf b b' (c b.1 b.2) (c b'.1 b'.2) - Qf b b' (c b.1 b.2) (A b'.1 b'.2) -
        Qf b b' (A b.1 b.2) (c b'.1 b'.2)‖ ≤ εQ * q * t ^ (2 : ℕ) *
          ((if b ∈ R then 1 else 0) * if b' ∈ R then 1 else 0) := fun b b' => by
      have e1 := (Qf b b').le_opNorm₂ (c b.1 b.2) (c b'.1 b'.2)
      have e2 := (Qf b b').le_opNorm₂ (c b.1 b.2) (A b'.1 b'.2)
      have e3 := (Qf b b').le_opNorm₂ (A b.1 b.2) (c b'.1 b'.2)
      have e0 := hQf b b'
      rw [← hq] at e0
      have a1 := hc1 b
      have a2 := hc1 b'
      have a3 := hA1 b
      have a4 := hA1 b'
      have hle : ‖Qf b b' (c b.1 b.2) (c b'.1 b'.2) - Qf b b' (c b.1 b.2) (A b'.1 b'.2) - Qf b b' (A b.1 b.2) (c b'.1 b'.2)‖ ≤
          ‖Qf b b'‖ * (‖c b.1 b.2‖ * ‖c b'.1 b'.2‖ + ‖c b.1 b.2‖ * ‖A b'.1 b'.2‖ + ‖A b.1 b.2‖ * ‖c b'.1 b'.2‖) := by
        refine (norm_sub_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
        linarith only [e1, e2, e3]
      refine hle.trans ?_
      have hεq : 0 ≤ εQ * q := mul_nonneg hεQ hq0
      rw [mul_assoc (εQ * q)]
      refine mul_le_mul e0 ?_ (by positivity) hεq
      by_cases hb : b ∈ R
      · by_cases hb' : b' ∈ R
        · rw [ite_eq_left hb] at a1 a3
          rw [ite_eq_left hb'] at a2 a4
          rw [ite_eq_left hb, ite_eq_left hb', mul_one, mul_one]
          have g1 := mul_le_mul a1 a2 (norm_nonneg _) (by positivity)
          have g2 := mul_le_mul a1 a4 (norm_nonneg _) (by positivity)
          have g3 := mul_le_mul a3 a2 (norm_nonneg _) (by positivity)
          linarith only [g1, g2, g3]
        · rw [ite_eq_right hb'] at a2 a4
          have z2 := le_antisymm a2 (norm_nonneg _)
          have z4 := le_antisymm a4 (norm_nonneg _)
          rw [z2, z4, ite_eq_right hb']; simp only [mul_zero, add_zero, le_refl]
      · rw [ite_eq_right hb] at a1 a3
        have z2 := le_antisymm a1 (norm_nonneg _)
        have z4 := le_antisymm a3 (norm_nonneg _)
        rw [z2, z4, ite_eq_right hb]; simp only [zero_mul, mul_zero, add_zero, le_refl]
    have h2 : ‖∑ b, ∑ b', (Qf b b' (c b.1 b.2) (c b'.1 b'.2) - Qf b b' (c b.1 b.2) (A b'.1 b'.2) -
        Qf b b' (A b.1 b.2) (c b'.1 b'.2))‖ ≤ εQ * q * t ^ (2 : ℕ) * (8 * M ^ (4 : ℕ) * Y.card) ^ (2 : ℕ) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun b _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun b' _ => h1 b b')).trans ?_)
      have e : ∑ b : Bd S n, ∑ b' : Bd S n, εQ * q * t ^ (2 : ℕ) * ((if b ∈ R then (1 : ℝ) else 0) * if b' ∈ R then 1 else 0) =
          εQ * q * t ^ (2 : ℕ) * ((Finset.univ.filter fun b : Bd S n => b ∈ R).card : ℝ) ^ (2 : ℕ) := by
        simp only [← Finset.mul_sum]
        rw [← Finset.sum_mul, Finset.sum_boole, sq (Finset.card _ : ℝ)]
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2) (by positivity)
    -- the number of the cubes
    have h3 : q * (Y.card : ℝ) ^ (2 : ℕ) ≤ Real.exp (-(4 / 5) * κ * dn Y) := by
      have g1 : (Y.card : ℝ) ≤ Real.exp (κ * Y.card) := by
        have g2 := Real.add_one_le_exp (Y.card : ℝ)
        have g3 : Real.exp (Y.card : ℝ) ≤ Real.exp (κ * Y.card) :=
          Real.exp_le_exp.2 (le_mul_of_one_le_left (Nat.cast_nonneg _) hκ)
        linarith only [g2, g3]
      have g2 := pow_le_pow_left₀ (Nat.cast_nonneg _) g1 2
      refine (mul_le_mul_of_nonneg_left g2 hq0).trans ?_
      rw [hq, sq, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have g3 : 0 ≤ κ * dn Y := mul_nonneg (by linarith only [hκ]) hdn
      linarith only [g3]
    have h4 : ‖(1 / 2 : ℂ) * ∑ b, ∑ b', (Qf b b' (c b.1 b.2) (c b'.1 b'.2) - Qf b b' (c b.1 b.2) (A b'.1 b'.2) -
        Qf b b' (A b.1 b.2) (c b'.1 b'.2))‖ ≤ 2 ^ 11 * M ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ * Real.exp (-(4 / 5) * κ * dn Y) := by
      rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have g1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 32 * M ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ by positivity)
      have g2 : 0 ≤ M ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ * Real.exp (-(4 / 5) * κ * dn Y) := by positivity
      have g3 : 1 / 2 * (εQ * q * t ^ (2 : ℕ) * (8 * M ^ (4 : ℕ) * Y.card) ^ (2 : ℕ)) =
          32 * M ^ (8 : ℕ) * t ^ (2 : ℕ) * εQ * (q * (Y.card : ℝ) ^ (2 : ℕ)) := by ring
      refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
      rw [g3]
      refine g1.trans ?_
      linarith only [g2]
    refine (norm_add_le _ _).trans ((add_le_add h4 hV'').trans ?_)
    have h5 := mul_le_mul_of_nonneg_right hE₀ (mul_nonneg hM8 (Real.exp_pos (-(4 / 5) * κ * dn Y)).le)
    rw [one_mul] at h5
    linarith only [h5]

omit [NeZero N] in
/-- **`lem:data-mean`(i)**, the first statement: `ε'_V = (1 + 2¹¹M⁸t²)ε_V`. -/
theorem FluctData.shift_bd (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hn : n ≤ S.k)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hE₀ : 1 ≤ E₀) (hεV : 0 ≤ εV) (hG : G.LieInput) (ht : 0 < t) {μ : Fd N S n}
    (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) :
    d.ShiftBd μ ((1 + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ)) * εV) := by
  have h := d.shift_bd_op hn hM hκ hE₀ hG ht hμ hμt hεV le_rfl d.V_bd
  rwa [show εV + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ) * εV =
    (1 + 2 ^ 11 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ (2 : ℕ)) * εV by ring] at h

omit [NeZero N] in
/-- If the data shifted by every `μ` have the constant `ε'_V`, then the data itself has it at the threshold `(5/3)t`: the
function `A` is the translate of `⅘A` by `-⅕A`. -/
theorem FluctData.bd_of_shift (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hεV : 0 ≤ εV')
    (h : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV') :
    ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      ∃ (Qf : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
        d.V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
        (∀ b b', ‖Qf b b'‖ ≤ εV' * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
        ‖V''‖ ≤ E₀ * εV' * Real.exp (-(4 / 5) * κ * dn Y) := fun Y hY l hl A hA => by
  obtain ⟨μ, hμe⟩ : ∃ μ : Fd N S n, μ = fun κ y => ((-(1 / 5) : ℝ) : ℂ) • A κ y := ⟨_, rfl⟩
  obtain ⟨A', hA'e⟩ : ∃ A' : Fd N S n, A' = fun κ y => ((4 / 5 : ℝ) : ℂ) • A κ y := ⟨_, rfl⟩
  have hμ : ∀ κ y, μ κ y ∈ G.lie := fun κ y => by rw [hμe]; exact G.smul_mem_lie (hA.1 κ y) _
  have hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t := fun κ y => by
    have h1 := hA.2.2 κ y
    rw [hμe]
    show ‖((-(1 / 5) : ℝ) : ℂ) • A κ y‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, show |(-(1 / 5) : ℝ)| = 1 / 5 by norm_num]
    linarith only [h1]
  have hA' : A' ∈ SmallFd G (S₀ S n Sb Y) (4 / 3 * t) := by
    rw [hA'e]
    refine ⟨fun κ y => G.smul_mem_lie (hA.1 κ y) _, fun κ y hb => ?_, fun κ y => ?_⟩
    · show ((4 / 5 : ℝ) : ℂ) • A κ y = 0
      rw [hA.2.1 κ y hb, smul_zero]
    · have h1 := hA.2.2 κ y
      show ‖((4 / 5 : ℝ) : ℂ) • A κ y‖ < _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, show |(4 / 5 : ℝ)| = 4 / 5 by norm_num]
      linarith only [h1]
  obtain ⟨Qf, V'', hV, hQ, hV''⟩ := h μ hμ hμt Y hY l hl A' hA'
  have e : A' - cut (S₀ S n Sb Y) μ = A := by
    funext κ y
    show A' κ y - (if (κ, y) ∈ S₀ S n Sb Y then μ κ y else 0) = A κ y
    rw [hA'e, hμe]
    split_ifs with hb
    · show ((4 / 5 : ℝ) : ℂ) • A κ y - ((-(1 / 5) : ℝ) : ℂ) • A κ y = A κ y
      rw [← sub_smul, ← Complex.ofReal_sub, show (4 / 5 : ℝ) - -(1 / 5) = 1 by norm_num, Complex.ofReal_one, one_smul]
    · show ((4 / 5 : ℝ) : ℂ) • A κ y - 0 = A κ y
      rw [hA.2.1 κ y hb, smul_zero, sub_zero]
  rw [e] at hV
  refine ⟨fun b b' => ((16 / 25 : ℝ) : ℂ) • Qf b b', V'', ?_, fun b b' => ?_, hV''⟩
  · rw [hV, hA'e]
    congr 2
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    show Qf b b' (((4 / 5 : ℝ) : ℂ) • A b.1 b.2) (((4 / 5 : ℝ) : ℂ) • A b'.1 b'.2) =
      ((16 / 25 : ℝ) : ℂ) • Qf b b' (A b.1 b.2) (A b'.1 b'.2)
    rw [map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul,
      show (4 / 5 : ℝ) * (4 / 5) = 16 / 25 by norm_num]
  · refine le_trans ?_ (hQ b b')
    have h1 := ContinuousLinearMap.opNorm_smul_le ((16 / 25 : ℝ) : ℂ) (Qf b b')
    rw [Complex.norm_real, Real.norm_eq_abs, show |(16 / 25 : ℝ)| = 16 / 25 by norm_num] at h1
    have h2 := norm_nonneg (Qf b b')
    exact h1.trans (by linarith only [h2])

/-- The same data with another constant `ε_V`. -/
def FluctData.reconst (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t)
    (h : ∀ Y, Meets Λ Y → ∀ l ∈ 𝓛, ∀ A ∈ SmallFd G (S₀ S n Sb Y) t,
      ∃ (Qf : Bd S n → Bd S n → Mat →L[ℂ] Mat →L[ℂ] ℂ) (V'' : ℂ),
        d.V Y l A = 1 / 2 * ∑ b, ∑ b', Qf b b' (A b.1 b.2) (A b'.1 b'.2) + V'' ∧
        (∀ b b', ‖Qf b b'‖ ≤ εV' * Real.exp (-2 * κ * (dn Y + Y.card))) ∧
        ‖V''‖ ≤ E₀ * εV' * Real.exp (-(4 / 5) * κ * dn Y)) : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV' t where
  χ := d.χ
  χ_meas := d.χ_meas
  χ_nonneg := d.χ_nonneg
  χ_le := d.χ_le
  χ_one := d.χ_one
  χ_zero := d.χ_zero
  V := d.V
  V_meas := d.V_meas
  V_holo := d.V_holo
  V_bd := h
  D := d.D
  D_ne := d.D_ne
  D_sub := d.D_sub
  X := d.X
  X_meas := d.X_meas
  X_holo := d.X_holo
  Xs := d.Xs
  X_bd := d.X_bd

/-- **A mean** (`def:data-mean`): a function `ã = m + iν` with values in `𝔤^c`, holomorphic in `λ`, with `‖m(b)‖ ≤ ⅓t`,
`‖ν(b)‖ ≤ η_m`; a function on `𝖻^*(Λ)` is extended by zero. -/
structure IsMean (G : GaugeGroup N) (𝓛 : Set Pr) (t η : ℝ) (a m ν : Pr → Fd N S n) : Prop where
  eq : ∀ l ∈ 𝓛, a l = m l + Complex.I • ν l
  m_lie : ∀ l ∈ 𝓛, ∀ κ y, m l κ y ∈ G.lie
  ν_lie : ∀ l ∈ 𝓛, ∀ κ y, ν l κ y ∈ G.lie
  m_le : ∀ l ∈ 𝓛, ∀ κ y, ‖m l κ y‖ ≤ 1 / 3 * t
  ν_le : ∀ l ∈ 𝓛, ∀ κ y, ‖ν l κ y‖ ≤ η
  holo : ∀ κ y, AnalyticOnNhd ℂ (fun l => a l κ y) 𝓛

/-- **The terms at the translated field** are the terms of the shifted data. -/
theorem FluctData.actTerm_shift (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hn : n ≤ S.k) (hG : G.LieInput)
    (ht : 0 < t) (hχ : CutOne d) {μ : Fd N S n} (hμ : ∀ κ y, μ κ y ∈ G.lie) (hμt : ∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t)
    (hbd : d.ShiftBd μ εV') (𝔊' : Finset Gm) (l : Pr) (D : Finset (Finset (scaleGrid S n).Idx)) {P : Finset (Bd S n)}
    (hP : ∀ b ∈ P, b ∈ Sb) (B : Fd N S n) :
    d.actTerm 𝔊' l D (d.cutF 𝔊' D P) (B - cut (S₀ S n Sb (d.Z0 𝔊' D P)) μ) =
      (d.shiftD hG ht hχ hμ hμt hbd).actTerm 𝔊' l D ((d.shiftD hG ht hχ hμ hμt hbd).cutF 𝔊' D P) B := by
  have hsub : ∀ Y ∈ D, S₀ S n Sb Y ⊆ S₀ S n Sb (d.Z0 𝔊' D P) := fun Y hY => S₀_mono fun c hc =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩))
  have hsub' : ∀ g ∈ 𝔊', S₀ S n Sb (d.D g) ⊆ S₀ S n Sb (d.Z0 𝔊' D P) := fun g hg => S₀_mono fun c hc =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, hc⟩))
  have hY0 : S₀ S n Sb (d.Y0 𝔊' D) ⊆ S₀ S n Sb (d.Z0 𝔊' D P) := S₀_mono fun c hc => Finset.mem_union_left _ hc
  have hP' : ∀ b ∈ P, b ∈ S₀ S n Sb (d.Z0 𝔊' D P) := fun b hb => by
    refine ⟨hP b hb, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := cubesAt_nonempty S hn (levelPoint S n b.2)
      have hc' := (Finset.mem_filter.1 hc).2
      exact mem_iUnion₂.2 ⟨c, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inl hc'⟩), hc'⟩
    · obtain ⟨c, hc⟩ := cubesAt_nonempty S hn (levelPoint S n (b.2 + unit _ b.1))
      have hc' := (Finset.mem_filter.1 hc).2
      exact mem_iUnion₂.2 ⟨c, Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, Or.inr hc'⟩), hc'⟩
  generalize S₀ S n Sb (d.Z0 𝔊' D P) = R at hsub hsub' hY0 hP'
  have hv : ∀ b ∈ R, (B - cut R μ) b.1 b.2 = B b.1 b.2 - μ b.1 b.2 := fun b hb =>
    congrArg (fun X => B b.1 b.2 - X) (ite_eq_left hb)
  have e1 : d.cutF 𝔊' D P (B - cut R μ) = (d.shiftD hG ht hχ hμ hμt hbd).cutF 𝔊' D P B := by
    unfold FluctData.cutF
    refine congrArg (fun x : ℝ => (x : ℂ)) (congrArg₂ (· * ·) (Finset.prod_congr rfl fun b hb => ?_)
      (Finset.prod_congr rfl fun b hb => ?_))
    · exact congrArg (d.χ b) (hv b (hY0 (Finset.mem_filter.1 hb).2))
    · exact congrArg (fun X => 1 - d.χ b X) (hv b (hP' b hb))
  have e2 : d.mayer l D (B - cut R μ) = (d.shiftD hG ht hχ hμ hμt hbd).mayer l D B :=
    Finset.prod_congr rfl fun Y hY => by
      show Complex.exp (d.V Y l (cut _ (B - cut R μ))) - 1 = Complex.exp (d.V Y l (cut _ B - cut _ μ)) - 1
      rw [cut_sub, cut_cut (hsub Y hY)]
  have e3 : ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) (B - cut R μ)) =
      ∏ g ∈ 𝔊', d.X g l (cut (S₀ S n Sb (d.D g)) B - cut (S₀ S n Sb (d.D g)) μ) :=
    Finset.prod_congr rfl fun g hg => by rw [cut_sub, cut_cut (hsub' g hg)]
  unfold FluctData.actTerm
  rw [e1, e2, e3]
  rfl

end Shift

/-! ### The coordinates of the mean -/

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {Z₀ : Finset (scaleGrid S n).Idx}

/-- A function on the bonds of `T^{(n)}` as a function on the bonds of the layers. -/
def lif (_ : ActStep hG rM F hj hmw hC ΩD γ CD) (a : Fd N S n) : LBond (TT) → Mat := fun c =>
  ∑ b : Bd S n, if key S n b = c.1 then a b.1 b.2 else 0

lemma lif_of_key (a : Fd N S n) {b : Bd S n} {c : LBond (TT)} (h : key S n b = c.1) : A.lif a c = a b.1 b.2 := by
  unfold lif
  rw [Finset.sum_eq_single b (fun b' _ hb' => ite_eq_right fun h' =>
    hb' (key_injective (by omega) (h'.trans h.symm))) (fun h' => absurd (Finset.mem_univ b) h')]
  exact ite_eq_left h

lemma mem_u₀ {c : LBond (TT)} (hc : c ∈ A.u₀ Sb Z₀) : ∃ b ∈ S₀ S n Sb Z₀, key S n b = c.1 := hc

/-- **The coordinates of the restriction `ã₀` of a function to `S_0`**, a linear map. -/
def mcoL (Sb : Set (Bd S n)) (Z₀ : Finset (scaleGrid S n).Idx) : Fd N S n →ₗ[ℂ] (Cix hG (A.u₀ Sb Z₀) → ℂ) where
  toFun a := cco hG (A.u₀ Sb Z₀) (A.lif a)
  map_add' a a' := by
    have e : A.lif (a + a') = A.lif a + A.lif a' := funext fun c => by
      show ∑ b : Bd S n, (if key S n b = c.1 then a b.1 b.2 + a' b.1 b.2 else 0) = (∑ b : Bd S n, _) + ∑ b : Bd S n, _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by split_ifs; exacts [rfl, (add_zero _).symm]
    rw [e]; exact (ccoL hG (A.u₀ Sb Z₀)).map_add _ _
  map_smul' z a := by
    have e : A.lif (z • a) = z • A.lif a := funext fun c => by
      show ∑ b : Bd S n, (if key S n b = c.1 then z • a b.1 b.2 else 0) = z • ∑ b : Bd S n, _
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => by split_ifs; exacts [rfl, (smul_zero _).symm]
    rw [e]; exact (ccoL hG (A.u₀ Sb Z₀)).map_smul _ _

/-- The coordinates of a real function are real. -/
lemma mco_real {m : Fd N S n} (hm : ∀ κ y, m κ y ∈ G.lie) :
    cV (fun i => (A.mcoL Sb Z₀ m i).re) = A.mcoL Sb Z₀ m := funext fun i => by
  obtain ⟨b, -, hb⟩ := A.mem_u₀ i.1.2
  have e : A.mcoL Sb Z₀ m i = ntr (eb hG i.2 * m b.1 b.2) := congrArg (fun X => ntr (eb hG i.2 * X)) (A.lif_of_key m hb)
  show ((A.mcoL Sb Z₀ m i).re : ℂ) = _
  refine Complex.conj_eq_iff_re.1 ?_
  rw [e, ← ntr_conjTranspose, Matrix.conjTranspose_mul, (hm _ _).1, eb_herm, ntr_mul_comm]

lemma fld_sub (x x' : Cix hG (A.u₀ Sb Z₀) → ℝ) : A.fld Sb Z₀ (x - x') = A.fld Sb Z₀ x - A.fld Sb Z₀ x' := by
  have e : cV (x - x') = cV x - cV x' := funext fun i => by simp [cV]
  funext μ y
  show A.fld Sb Z₀ (x - x') μ y = A.fld Sb Z₀ x μ y - A.fld Sb Z₀ x' μ y
  unfold fld
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs
  · rw [e]; exact congrFun ((cvecL hG (A.u₀ Sb Z₀)).map_sub (cV x) (cV x')) c
  · rw [sub_zero]

/-- **The field with the coordinates of a real function** is the function on `S_0`. -/
lemma fld_mco (hSb : Sb ⊆ bStarO S n) {m : Fd N S n} (hm : ∀ κ y, m κ y ∈ G.lie) :
    A.fld Sb Z₀ (fun i => (A.mcoL Sb Z₀ m i).re) = cut (S₀ S n Sb Z₀) m := by
  have hlie : ∀ c ∈ A.u₀ Sb Z₀, A.lif m c ∈ G.lieC := fun c hc => by
    obtain ⟨b, -, hb⟩ := A.mem_u₀ hc
    rw [A.lif_of_key m hb]; exact (GaugeGroup.mem_lie_iff.1 (hm _ _)).1
  have hval : ∀ c : LBond (TT), cvec hG (A.u₀ Sb Z₀) (cV fun i => (A.mcoL Sb Z₀ m i).re) c =
      if c ∈ A.u₀ Sb Z₀ then A.lif m c else 0 := fun c => by
    rw [A.mco_real hm]
    exact (congrFun (cvec_cco hG hlie) c).trans (restr_apply _ _ _)
  funext μ y
  show _ = if (μ, y) ∈ S₀ S n Sb Z₀ then m μ y else 0
  by_cases hb : (μ, y) ∈ S₀ S n Sb Z₀
  · have hL : SequenceIndex.IsLayerBond (TT) (key S n (μ, y)) := isLayerBond_bO (by omega) (hSb hb.1).1
    obtain ⟨c, hk⟩ : ∃ c : LBond (TT), key S n (μ, y) = c.1 := ⟨⟨_, hL⟩, rfl⟩
    have hmem : c ∈ A.u₀ Sb Z₀ := ⟨(μ, y), hb, hk⟩
    rw [ite_eq_left hb, A.fld_of_eq _ (b := (μ, y)) hk, hval, ite_eq_left hmem]
    exact A.lif_of_key m hk
  · rw [ite_eq_right hb]
    by_cases h : ∃ c : LBond (TT), key S n (μ, y) = c.1
    · obtain ⟨c, hc⟩ := h
      rw [A.fld_of_eq _ (b := (μ, y)) hc, hval, ite_eq_right]
      intro hcu
      obtain ⟨b', hb', hk⟩ := A.mem_u₀ hcu
      exact hb ((key_injective (by omega) (hk.trans hc.symm)) ▸ hb')
    · exact A.fld_of_ne _ (b := (μ, y)) fun c hc => h ⟨c, hc⟩

/-- **`|ã₀|² ≤ 8M⁴#(Z_0)δ²`** for a function with values in `𝔤^c` of the size `δ`. -/
lemma sum_mco_le {a : Fd N S n} (ha : ∀ κ y, a κ y ∈ G.lieC) {δ : ℝ} (hδ : ∀ κ y, ‖a κ y‖ ≤ δ) :
    ∑ i, ‖A.mcoL Sb Z₀ a i‖ ^ (2 : ℕ) ≤ 8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Z₀.card * δ ^ (2 : ℕ) := by
  have hlie : ∀ c ∈ A.u₀ Sb Z₀, A.lif a c ∈ G.lieC := fun c hc => by
    obtain ⟨b, -, hb⟩ := A.mem_u₀ hc
    rw [A.lif_of_key a hb]; exact ha _ _
  have h1 : ∑ i, ‖A.mcoL Sb Z₀ a i‖ ^ (2 : ℕ) ≤ ∑ c : LBond (TT), if c ∈ A.u₀ Sb Z₀ then δ ^ (2 : ℕ) else 0 := by
    rw [← sum_hs2_cvec hG (A.mcoL Sb Z₀ a)]
    refine Finset.sum_le_sum fun c _ => ?_
    have e : cvec hG (A.u₀ Sb Z₀) (A.mcoL Sb Z₀ a) c = if c ∈ A.u₀ Sb Z₀ then A.lif a c else 0 :=
      (congrFun (cvec_cco hG hlie) c).trans (restr_apply _ _ _)
    rw [e]
    split_ifs with hc
    · obtain ⟨b, -, hb⟩ := A.mem_u₀ hc
      rw [A.lif_of_key a hb]
      exact (hs2_le_sq (NeZero.pos N) _).trans (pow_le_pow_left₀ (norm_nonneg _) (hδ _ _) 2)
    · exact hs2_zero0.le
  refine h1.trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (card_S₀_le S (by omega : n ≤ S.k) A.side_ge Sb Z₀)
  have h2 : (Finset.univ.filter fun c : LBond (TT) => c ∈ A.u₀ Sb Z₀).card ≤
      (Finset.univ.filter fun b : Bd S n => b ∈ S₀ S n Sb Z₀).card := by
    refine Finset.card_le_card_of_injOn (fun c => if h : c ∈ A.u₀ Sb Z₀ then (A.mem_u₀ h).choose else (0, 0)) ?_ ?_
    · intro c hc
      have hc' := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      simp only [dite_eq_left hc']
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, (A.mem_u₀ hc').choose_spec.1⟩)
    · intro c hc c' hc' h
      have k := (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
      have k' := (Finset.mem_filter.1 (Finset.mem_coe.1 hc')).2
      simp only [dite_eq_left k, dite_eq_left k'] at h
      refine Subtype.ext ?_
      rw [← (A.mem_u₀ k).choose_spec.2, ← (A.mem_u₀ k').choose_spec.2, h]
  exact_mod_cast h2

/-- **The source `Q(s)ã₀`** of `def:data-mean`(ii). -/
def mSrc (Sb : Set (Bd S n)) (Z₀ : Finset (scaleGrid S n).Idx) (s : (scaleGrid S (n + 1)).Idx → ℂ) (q : Quad (TT) N)
    (a : Fd N S n) : Cix hG (A.u₀ Sb Z₀) → ℂ := A.Qs Sb Z₀ s q *ᵥ A.mcoL Sb Z₀ a

variable {𝔸 : Type*} [NormedAddCommGroup 𝔸] [NormedSpace ℂ 𝔸] [CompleteSpace 𝔸]

/-- **The translation of the field by a real function** in `f(s)`. -/
theorem fI_translate (hSb : Sb ⊆ bStarO S n) {s : (scaleGrid S (n + 1)).Idx → ℂ} {q : Quad (TT) N}
    (hQ : A.Qs Sb Z₀ s q ∈ QSet) {m : Fd N S n} (hm : ∀ κ y, m κ y ∈ G.lie) (r : Cix hG (A.u₀ Sb Z₀) → ℂ)
    (Φ : Fd N S n → 𝔸) :
    A.fI Sb Z₀ s q (r + A.mSrc Sb Z₀ s q m) Φ = A.fI Sb Z₀ s q r fun B => Φ (B - cut (S₀ S n Sb Z₀) m) := by
  unfold fI mSrc
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  show condI _ (A.Bs Sb Z₀ s q *ᵥ cV X + (r + A.Qs Sb Z₀ s q *ᵥ A.mcoL Sb Z₀ m)) _ = condI _ _ _
  rw [← A.mco_real hm, ← add_assoc, condI_translate hQ]
  congr 1
  funext x
  rw [A.fld_sub, A.fld_mco hSb hm]

section Bound

variable {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {W : Finset (scaleGrid S (n + 1)).Idx} (hW : coarseSet S hj Z₀ ⊆ W) {κ : ℝ} (hκ : 0 ≤ κ)
  (hκM : 2 ^ 17 * κ ≤ F.δI * (S.L : ℝ) ^ S.mM)
  (hexp : CA * Real.exp (32 * κ) * Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
  {s : (scaleGrid S (n + 1)).Idx → ℂ} (hs0 : ∀ C, C ∉ W → s C = 0)
  (hs : ∀ C, C ∉ coarseSet S hj Z₀ → ‖s C‖ ≤ Real.exp κ) {w : QuadCoord hG (S := TT)} (hw : A.AdmT W CA U w)

include hc hW hκ hκM hexp hU hSb hs0 hs hw

/-- `Q(s)` is a form with a positive definite real part, and `‖Q(s)‖ ≤ C₀ + γ_f/8`. -/
theorem Qs_norm_le : A.Qs Sb Z₀ s (pt hG U w) ∈ QSet ∧ ‖A.Qs Sb Z₀ s (pt hG U w)‖ ≤ F.C₀ N + F.γf / 8 := by
  obtain ⟨η, b, b₂, τ, -, -, -, -, -, -, hall⟩ := A.forms hc hW hκ hκM hexp hU hSb
  refine ⟨(hall s hs0 hs w hw).1.mem, (norm_symM_le _).trans ?_⟩
  have hM6 := A.side_ge
  have hS0 : S₀ S n Sb Z₀ ⊆ bStarO S n := fun b hb => hSb hb.1
  have hZ : ∀ b ∈ S₀ S n Sb Z₀, levelPoint S n b.2 ∈ gset S n Z₀ := fun b hb => hb.2.1
  have hl : ∀ c ∈ A.u₀ Sb Z₀, c.1.1 = n := fun c hc => layer_ulpS hc
  obtain ⟨-, -, hCA2, -, hh⟩ := hc
  obtain ⟨-, hε, -⟩ := hh κ ((S.L : ℝ) ^ S.mM) (CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (A.epsA κ) hκ
    (by linarith only [hM6]) le_rfl hexp (A.epsA_nonneg κ) le_rfl
  have hΦ : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm W) (pt hG U w) := by
    have h := hw 1 (by
      rw [norm_one]
      have h4 : 1 ≤ ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hM6])
      have := mul_le_mul hCA2 h4 zero_le_one (by linarith only [hCA2])
      linarith only [this])
    rwa [mixW_one] at h
  have h1 := A.farΓ_norm hW hs0 hκ hκM hs hΦ hS0 (R := A.u₀ Sb Z₀) hl hl (fun c hc => ef_ulpS hZ hc)
  have h2 := A.opΓ_norm hW (s := fun _ => 0) (fun _ _ => rfl) le_rfl A.zero_par
    (fun _ _ => by rw [norm_zero]; exact (Real.exp_pos _).le) hΦ hS0 hl hl
  rw [mul_zero, Real.exp_zero, mul_one] at h2
  rw [A.splitΓ hW hs0 hκ hκM hs hΦ hS0, ← A.zeroΓ hW hΦ hS0, mop_add]
  exact (norm_add_le _ _).trans (add_le_add h2 (h1.trans hε))

/-- **The size of the source**: `|Q(s)ã₀|² ≤ (C₀ + γ_f/8)²·8M⁴#(Z_0)δ²`. -/
lemma mSrc_le {a : Fd N S n} (ha : ∀ κ y, a κ y ∈ G.lieC) {δ : ℝ} (hδ : ∀ κ y, ‖a κ y‖ ≤ δ) :
    ∑ i, ‖A.mSrc Sb Z₀ s (pt hG U w) a i‖ ^ (2 : ℕ) ≤
      (F.C₀ N + F.γf / 8) ^ (2 : ℕ) * (8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Z₀.card * δ ^ (2 : ℕ)) :=
  (sum_mulVec_le _ _).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _)
    (A.Qs_norm_le hc hW hκ hκM hexp hU hSb hs0 hs hw).2 2) (A.sum_mco_le ha hδ)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end Bound

end ActStep

/-! ### The activities with the mean -/

section Main

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸]
  {Gm : Type*} {κ E₀ εV εV' t : ℝ}

/-- **The activities with the mean `ã`** (`def:data-mean`(ii)): the source is `Q(s)ã₀`. -/
def ActStep.actHm (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t) (𝔊' : Finset Gm) (Z : Finset (scaleGrid S (n + 1)).Idx)
    (a : Pr → Fd N S n) (q : Quad (TT) N) (l : Pr) : 𝔸 :=
  A.actHc d 𝔊' Z (d.cutF 𝔊') (fun Z₀ s l' => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) q (a l')) q l

lemma polyO_ext0 {Z₀ : Finset (scaleGrid S n).Idx} {Z : Finset (scaleGrid S (n + 1)).Idx}
    {p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr} (hp : p ∈ polyO hj κ 𝓛 Z₀ Z) :
    (∀ C, C ∉ Z → A.ext0 Z₀ Z p.1 C = 0) ∧
      ∀ C, C ∉ coarseSet S hj Z₀ → ‖A.ext0 Z₀ Z p.1 C‖ ≤ Real.exp (4 * κ + 1) :=
  ⟨fun C hC => ite_eq_right fun h => hC h.1, fun C hC => by
    unfold ActStep.ext0
    split_ifs with h
    · exact (hp.1 C h.1 h.2).le
    · rw [norm_zero]; exact (Real.exp_pos _).le⟩

variable [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n) (h𝓛 : IsOpen 𝓛)
  {Z : Finset (scaleGrid S (n + 1)).Idx} {w : Pr → QuadCoord hG (S := TT)} (hw : AnalyticOnNhd ℂ w 𝓛)
  (hadm : ∀ l ∈ 𝓛, A.AdmT Z CA U (w l))

include hc hSb hw hadm in
/-- **The source is holomorphic in `(s, λ)`.** -/
theorem mSrc_analytic (hκ : 0 ≤ 4 * κ + 1) (hκM : 2 ^ 17 * (4 * κ + 1) ≤ F.δI * (S.L : ℝ) ^ S.mM)
    {Z₀ : Finset (scaleGrid S n).Idx} (hW : coarseSet S hj Z₀ ⊆ Z)
    {v : Pr → Fd N S n} (hv : ∀ κ y, AnalyticOnNhd ℂ (fun l => v l κ y) 𝓛) (i : Cix hG (A.u₀ Sb Z₀)) :
    AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
      A.mSrc Sb Z₀ (A.ext0 Z₀ Z p.1) (pt hG U (w p.2)) (v p.2) i) (polyO hj κ 𝓛 Z₀ Z) := fun p hp => by
  have hM6 := A.side_ge
  have hS0 : S₀ S n Sb Z₀ ⊆ bStarO S n := fun b hb => hSb hb.1
  have had1 : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm Z) (pt hG U (w p.2)) := by
    have h := hadm _ hp.2 1 (by
      rw [norm_one]
      have h4 : 1 ≤ ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) := one_le_pow₀ (by linarith only [hM6])
      have := mul_le_mul hc.2.2.1 h4 zero_le_one (by linarith only [hc.2.2.1])
      linarith only [this])
    rwa [mixW_one] at h
  have hg : AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => (p.1, w p.2)) p :=
    analyticAt_fst.prod (AnalyticAt.comp (g := w) (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => p.2)
      (hw _ hp.2) analyticAt_snd)
  have eΓ : ∀ (i k : Cix hG (A.u₀ Sb Z₀)), AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
      mop hG (A.u₀ Sb Z₀) (A.u₀ Sb Z₀) (A.opΓ (S₀ S n Sb Z₀) Z₀ (A.ext0 Z₀ Z p.1) (pt hG U (w p.2))) i k) p := fun i k =>
    AnalyticAt.comp (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × QuadCoord hG (S := TT) =>
      mop hG (A.u₀ Sb Z₀) (A.u₀ Sb Z₀) (A.opΓ (S₀ S n Sb Z₀) Z₀ (A.ext0 Z₀ Z p'.1) (pt hG U p'.2)) i k)
      (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => (p.1, w p.2))
      (A.holoΓ hW hκ hκM hp.1 had1 hS0 _ _ i k) hg
  have hva : AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => v p.2) p := by
    have h1 : AnalyticAt ℂ v p.2 := analyticAt_pi_iff.2 fun κ => analyticAt_pi_iff.2 fun y => hv κ y p.2 hp.2
    exact AnalyticAt.comp (g := v) (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => p.2) h1 analyticAt_snd
  have hco : ∀ k, AnalyticAt ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.mcoL Sb Z₀ (v p.2) k) p := fun k => by
    have h1 := ((LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp (A.mcoL Sb Z₀))).analyticAt (v p.2))
    exact AnalyticAt.comp (g := fun x : Fd N S n => LinearMap.toContinuousLinearMap ((LinearMap.proj k).comp (A.mcoL Sb Z₀)) x)
      (f := fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => v p.2) h1 hva
  exact Finset.analyticAt_fun_sum _ fun k _ => (analyticAt_const.mul ((eΓ i k).add (eΓ k i))).mul (hco k)

variable [NormOneClass 𝔸] [CompleteSpace 𝔸]

/-- The number `θ = C_mη_m²M⁴` of `lem:data-mean`(iii), `C_m = 8C_r(C₀ + ⅛γ_f)²`. -/
def thM (F : ActNums) (N : ℕ) (Cr M η : ℝ) : ℝ := Cr * ((F.C₀ N + F.γf / 8) ^ (2 : ℕ) * (8 * M ^ (4 : ℕ) * η ^ (2 : ℕ)))

section Mean

variable (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (hχ : CutOne d) (hcond : ActCond F S cA CA κ εV' (4 / 3 * t))
  (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV')
  {η : ℝ} {a m ν : Pr → Fd N S n} (hm : IsMean G 𝓛 t η a m ν)

include hc hU hSb hadm hcond in
omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The size of the source over the polydisc. -/
lemma mSrc_poly_le {Z₀ : Finset (scaleGrid S n).Idx} (hW : coarseSet S hj Z₀ ⊆ Z) {v : Fd N S n}
    (hv : ∀ κ y, v κ y ∈ G.lieC) {δ : ℝ} (hδ : ∀ κ y, ‖v κ y‖ ≤ δ) {p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr}
    (hp : p ∈ polyO hj κ 𝓛 Z₀ Z) :
    ∑ i, ‖A.mSrc Sb Z₀ (A.ext0 Z₀ Z p.1) (pt hG U (w p.2)) v i‖ ^ (2 : ℕ) ≤
      (F.C₀ N + F.γf / 8) ^ (2 : ℕ) * (8 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * Z₀.card * δ ^ (2 : ℕ)) :=
  A.mSrc_le hc hW (by linarith only [kap_ge hcond.κ10]) hcond.κM hcond.exp hU hSb (polyO_ext0 A hp).1
    (fun C hC => (polyO_ext0 A hp).2 C hC) (hadm _ hp.2) hv hδ

include hcond in
omit [NeZero N] [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma t_pos : 0 < t := by linarith only [hcond.t0]

/-- The source `Q(s)ã₀(λ)` at the quadruples `q(λ)`. -/
def ActStep.mR (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S (n + 1)).Idx) (U : Config N (SequenceAverages.N0 (TT)))
    (w : Pr → QuadCoord hG (S := TT)) (a : Pr → Fd N S n) :
    ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ :=
  fun Z₀ s l => A.mSrc Sb Z₀ (A.ext0 Z₀ Z s) (pt hG U (w l)) (a l)

omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] in
/-- The activities depend on the source at the parameter `λ` only. -/
lemma actHc_congr {t' : ℝ} (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t') (𝔊' : Finset Gm)
    (𝔠 : Finset (Finset (scaleGrid S n).Idx) → Finset (Bd S n) → Fd N S n → ℂ)
    {r r' : ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ}
    {q : Quad (TT) N} {l : Pr} (h : ∀ Z₀ s, r Z₀ s l = r' Z₀ s l) : A.actHc d 𝔊' Z 𝔠 r q l = A.actHc d 𝔊' Z 𝔠 r' q l := by
  have e : A.fPair d 𝔊' Z 𝔠 r q l = A.fPair d 𝔊' Z 𝔠 r' q l := by
    funext D P s; unfold ActStep.fPair; rw [h]
  unfold ActStep.actHc; rw [e]

omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] in
lemma actHm_mR {𝔊' : Finset Gm} (l : Pr) :
    A.actHm d 𝔊' Z a (pt hG U (w l)) l = A.actHc d 𝔊' Z (d.cutF 𝔊') (A.mR Sb Z U w a) (pt hG U (w l)) l :=
  actHc_congr A d 𝔊' (d.cutF 𝔊') fun _ _ => rfl

/-- **The data shifted by the real part of the mean at `l`.** -/
def IsMean.sh (hm : IsMean G 𝓛 t η a m ν) (hG : G.LieInput) (d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (5 / 3 * t)) (ht : 0 < t)
    (hχ : CutOne d) (hsh : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d.ShiftBd μ εV')
    {l : Pr} (hl : l ∈ 𝓛) : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV' (4 / 3 * t) :=
  d.shiftD hG ht hχ (hm.m_lie l hl) (hm.m_le l hl) (hsh _ (hm.m_lie l hl) (hm.m_le l hl))

include hm in
omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma mean_lieC : (∀ l ∈ 𝓛, ∀ κ y, a l κ y ∈ G.lieC) ∧ ∀ l ∈ 𝓛, ∀ κ y, ‖a l κ y‖ ≤ 1 / 3 * t + η := by
  constructor
  · intro l hl κ y
    exact ⟨_, hm.m_lie l hl κ y, _, hm.ν_lie l hl κ y, by rw [hm.eq l hl]; rfl⟩
  · intro l hl κ y
    rw [hm.eq l hl]
    show ‖m l κ y + Complex.I • ν l κ y‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add (hm.m_le l hl κ y) ?_)
    rw [norm_smul, Complex.norm_I, one_mul]
    exact hm.ν_le l hl κ y

include hc hcond hU hSb h𝓛 hw hadm hsh hm in
/-- **`lem:data-mean`(iii)**, the holomorphy: the terms of the activities with the mean are holomorphic in `(s, λ)`. -/
theorem actHm_term {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)}
    (hD : ∀ Y ∈ D, Meets Λ Y) (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) :
    AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
      A.fPair d 𝔊' Z (d.cutF 𝔊') (A.mR Sb Z U w a) (pt hG U (w p.2)) p.2 D P p.1) (polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z) := by
  have ht : 0 < t := t_pos hcond
  have hκ1 := kap_ge hcond.κ10
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hcond' : ActCond F S cA CA κ εV' (5 / 3 * t) := { hcond with t0 := by linarith only [ht] }
  obtain ⟨hal, han⟩ := mean_lieC hm
  exact (actHc_term A (d.reconst (d.bd_of_shift hcond.εV0.le hsh)) hc hcond' hU hSb h𝓛 hw hadm hD
    (𝔠 := d.cutF 𝔊') ((d.reconst (d.bd_of_shift hcond.εV0.le hsh)).cutF_factor hcond'.t0 hg₂ 𝔊' D P) hsub
    (r := A.mR Sb Z U w a)
    (fun p hp => (nsq_reV_imV _).le.trans (mSrc_poly_le A hc hU hSb hadm hcond hsub (hal _ hp.2) (han _ hp.2) hp))
    fun i => mSrc_analytic A hc hSb hw hadm (by linarith only [hκ1]) hcond.κM hsub hm.holo i).2

/-- The source `iQ(s)ν₀` with a function `ν` which does not depend on `λ`. -/
def ActStep.nR (Sb : Set (Bd S n)) (Z : Finset (scaleGrid S (n + 1)).Idx) (U : Config N (SequenceAverages.N0 (TT)))
    (w : Pr → QuadCoord hG (S := TT)) (v : Fd N S n) :
    ∀ Z₀ : Finset (scaleGrid S n).Idx, ((scaleGrid S (n + 1)).Idx → ℂ) → Pr → Cix hG (A.u₀ Sb Z₀) → ℂ :=
  fun Z₀ s l => Complex.I • A.mR Sb Z U w (fun _ => v) Z₀ s l

include hc hU hSb hadm hcond in
omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] [CompleteSpace 𝔸] in
/-- The source `iQ(s)ν₀` costs the factor `e^{θ#(Z_0)}`. -/
lemma src_theta {v : Fd N S n} (hv : ∀ κ y, v κ y ∈ G.lie) (hη : ∀ κ y, ‖v κ y‖ ≤ η) (Z₀ : Finset (scaleGrid S n).Idx)
    (hZ₀ : coarseSet S hj Z₀ ⊆ Z) : ∃ ϱ, Cr * ϱ ≤ thM F N Cr ((S.L : ℝ) ^ S.mM) η * Z₀.card ∧
      ∀ p ∈ polyO hj κ 𝓛 Z₀ Z, nsq (reV (A.nR Sb Z U w v Z₀ p.1 p.2)) + nsq (imV (A.nR Sb Z U w v Z₀ p.1 p.2)) ≤ ϱ :=
  ⟨_, le_of_eq (by unfold thM; ring), fun p hp => (nsq_reV_imV _).le.trans
    ((le_of_eq (Finset.sum_congr rfl fun i _ => by
      show ‖Complex.I * A.mR Sb Z U w (fun _ => v) Z₀ p.1 p.2 i‖ ^ (2 : ℕ) = ‖A.mR Sb Z U w (fun _ => v) Z₀ p.1 p.2 i‖ ^ (2 : ℕ)
      rw [norm_mul, Complex.norm_I, one_mul])).trans
        (mSrc_poly_le A hc hU hSb hadm hcond hZ₀ (fun κ y => (GaugeGroup.mem_lie_iff.1 (hv κ y)).1) hη hp))⟩

include hc hSb hw hadm hcond in
omit [NormOneClass 𝔸] [CompleteSpace 𝔸] in
lemma nR_analytic (v : Fd N S n) (Z₀ : Finset (scaleGrid S n).Idx) (hZ₀ : coarseSet S hj Z₀ ⊆ Z) (i : Cix hG (A.u₀ Sb Z₀)) :
    AnalyticOnNhd ℂ (fun p : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr => A.nR Sb Z U w v Z₀ p.1 p.2 i) (polyO hj κ 𝓛 Z₀ Z) :=
  analyticOnNhd_const.mul (mSrc_analytic A hc hSb hw hadm (by linarith only [kap_ge hcond.κ10]) hcond.κM hZ₀
    (v := fun _ => v) (fun _ _ => analyticOnNhd_const) i)

include hc hU hSb hadm hcond in
omit [FiniteDimensional ℂ Pr] [NormOneClass 𝔸] in
/-- **One term**: the translation by the real part of the mean. -/
lemma fPair_shift {𝔊' : Finset Gm} {l₀ : Pr} (hl₀ : l₀ ∈ 𝓛) {D : Finset (Finset (scaleGrid S n).Idx)} {P : Finset (Bd S n)}
    (hP : ∀ b ∈ P, b ∈ Sb) (hsub : coarseSet S hj (d.Z0 𝔊' D P) ⊆ Z) {s : (scaleGrid S (n + 1)).Idx → ℂ}
    (hs : (s, l₀) ∈ polyO hj κ 𝓛 (d.Z0 𝔊' D P) Z) :
    A.fPair d 𝔊' Z (d.cutF 𝔊') (A.mR Sb Z U w a) (pt hG U (w l₀)) l₀ D P s =
      A.fPair (hm.sh hG d (t_pos hcond) hχ hsh hl₀) 𝔊' Z ((hm.sh hG d (t_pos hcond) hχ hsh hl₀).cutF 𝔊') (A.nR Sb Z U w (ν l₀))
        (pt hG U (w l₀)) l₀ D P s := by
  have hQ := (A.Qs_norm_le hc hsub (by linarith only [kap_ge hcond.κ10]) hcond.κM hcond.exp hU hSb (polyO_ext0 A hs).1
    (fun C hC => (polyO_ext0 A hs).2 C hC) (hadm l₀ hl₀)).1
  have e : A.mR Sb Z U w a (d.Z0 𝔊' D P) s l₀ = A.nR Sb Z U w (ν l₀) (d.Z0 𝔊' D P) s l₀ +
      A.mSrc Sb (d.Z0 𝔊' D P) (A.ext0 (d.Z0 𝔊' D P) Z s) (pt hG U (w l₀)) (m l₀) := by
    unfold ActStep.nR ActStep.mR ActStep.mSrc
    rw [hm.eq l₀ hl₀, map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, add_comm]
  have e2 : (hm.sh hG d (t_pos hcond) hχ hsh hl₀).Z0 𝔊' D P = d.Z0 𝔊' D P := rfl
  unfold ActStep.fPair ActStep.fDP
  rw [e2, e, A.fI_translate hSb hQ (hm.m_lie l₀ hl₀)]
  exact congrArg (A.fI _ _ _ _ _) (funext fun B => d.actTerm_shift (by omega) hG (t_pos hcond) hχ (hm.m_lie l₀ hl₀)
    (hm.m_le l₀ hl₀) (hsh _ (hm.m_lie l₀ hl₀) (hm.m_le l₀ hl₀)) 𝔊' l₀ D hP B)

include hc hU hSb h𝓛 hw hadm in
/-- **`lem:data-mean`(ii)**: the activities with the mean `ã = m + iν` are those of the data shifted by `m`, formed with the
source `iQ(s)ν₀`. -/
theorem actHm_eq {𝔊' : Finset Gm} {l₀ : Pr} (hl₀ : l₀ ∈ 𝓛) :
    A.actHm d 𝔊' Z a (pt hG U (w l₀)) l₀ =
      A.actHc (hm.sh hG d (t_pos hcond) hχ hsh hl₀) 𝔊' Z ((hm.sh hG d (t_pos hcond) hχ hsh hl₀).cutF 𝔊')
        (A.nR Sb Z U w (ν l₀)) (pt hG U (w l₀)) l₀ := by
  have hκ1 := kap_ge hcond.κ10
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hfs := fun {D P} hP hsub {s} hs => fPair_shift A hc hU hSb hadm d hχ hcond hsh hm (𝔊' := 𝔊') hl₀ (D := D) (P := P) hP hsub (s := s) hs
  rw [actHm_mR]
  have hZ0 : (hm.sh hG d (t_pos hcond) hχ hsh hl₀).Z0 𝔊' = d.Z0 𝔊' := rfl
  have hpa : (hm.sh hG d (t_pos hcond) hχ hsh hl₀).pairs hj 𝔊' Z = d.pairs hj 𝔊' Z := rfl
  generalize hm.sh hG d (t_pos hcond) hχ hsh hl₀ = d' at hfs hZ0 hpa
  unfold ActStep.actHc FluctData.actSum
  rw [hpa, hZ0]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨-, hD, hP, hne, hcov⟩ := Finset.mem_filter.1 hp
  refine congrArg (fun x => (-1 : ℂ) ^ p.2.card • x) ?_
  have hin : ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      (s, l₀) ∈ polyO hj κ 𝓛 (d.Z0 𝔊' p.1 p.2) Z := fun s hs => ⟨fun C _ _ => hs C, hl₀⟩
  have hR : 1 < Real.exp (4 * κ + 1) := (Real.one_lt_exp_iff).2 (by linarith only [hκ1])
  have h2 := actHm_term A hc hU hSb h𝓛 hw hadm d hcond hsh hm (𝔊' := 𝔊') (P := p.2) hD hcov.1
  have hsub' : coarseSet S hj (d'.Z0 𝔊' p.1 p.2) ⊆ Z := by rw [hZ0]; exact hcov.1
  obtain ⟨ϱ, -, hϱ⟩ := src_theta A hc hU hSb hadm hcond (hm.ν_lie l₀ hl₀) (hm.ν_le l₀ hl₀) _ hsub'
  have h1 := (actHc_term A d' hc hcond hU hSb h𝓛 hw hadm hD (d'.cutF_factor hcond.t0 hg₂ 𝔊' p.1 p.2) hsub' hϱ
    (nR_analytic A hc hSb hw hadm hcond (ν l₀) _ hsub')).2
  rw [hZ0] at h1
  refine ParamExp.term_congr_on _ _ hR (fun s hs => ?_) (fun s hs => ?_) fun s hs _ =>
    hfs (fun b hb => (hP b hb).1) hcov.1 (hin s hs)
  · exact AnalyticAt.comp (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l₀))
      (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
        A.fPair d 𝔊' Z (d.cutF 𝔊') (A.mR Sb Z U w a) (pt hG U (w p'.2)) p'.2 p.1 p.2 p'.1)
      (h2 (s, l₀) (hin s hs)) (analyticAt_id.prod analyticAt_const)
  · exact AnalyticAt.comp (f := fun s : (scaleGrid S (n + 1)).Idx → ℂ => (s, l₀))
      (g := fun p' : ((scaleGrid S (n + 1)).Idx → ℂ) × Pr =>
        A.fPair d' 𝔊' Z (d'.cutF 𝔊') (A.nR Sb Z U w (ν l₀)) (pt hG U (w p'.2)) p'.2 p.1 p.2 p'.1)
      (h1 (s, l₀) (hin s hs)) (analyticAt_id.prod analyticAt_const)

include hc hU hSb h𝓛 hw hadm in
/-- **`lem:data-mean`(ii)** for a real mean: the activities are those of the shifted data. -/
theorem actHm_real {𝔊' : Finset Gm} {l₀ : Pr} (hl₀ : l₀ ∈ 𝓛) (h0 : ν l₀ = 0) :
    A.actHm d 𝔊' Z a (pt hG U (w l₀)) l₀ =
      A.actH (hm.sh hG d (t_pos hcond) hχ hsh hl₀) 𝔊' Z (pt hG U (w l₀)) l₀ := by
  rw [actHm_eq A hc hU hSb h𝓛 hw hadm d hχ hcond hsh hm hl₀, h0]
  refine actHc_congr A _ 𝔊' _ fun Z₀ s => ?_
  unfold ActStep.nR ActStep.mR ActStep.mSrc
  rw [map_zero, Matrix.mulVec_zero, smul_zero]

include hc hcond hU hSb h𝓛 hw hadm hsh hm in
/-- **The activities with the mean are holomorphic in `λ`.** -/
theorem actHm_analytic {𝔊' : Finset Gm} : AnalyticOnNhd ℂ (fun l => A.actHm d 𝔊' Z a (pt hG U (w l)) l) 𝓛 := by
  have ht : 0 < t := t_pos hcond
  have hκ1 := kap_ge hcond.κ10
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hcond' : ActCond F S cA CA κ εV' (5 / 3 * t) := { hcond with t0 := by linarith only [ht] }
  obtain ⟨hal, han⟩ := mean_lieC hm
  simp only [actHm_mR]
  exact actHc_analytic A (d.reconst (d.bd_of_shift hcond.εV0.le hsh)) hc hcond' hU hSb h𝓛 hw hadm
    (𝔠 := d.cutF 𝔊') (fun p _ => ⟨_, (d.reconst (d.bd_of_shift hcond.εV0.le hsh)).cutF_factor hcond'.t0 hg₂ 𝔊' p.1 p.2⟩)
    (r := A.mR Sb Z U w a)
    (fun Z₀ hZ₀ => ⟨_, fun p hp => (nsq_reV_imV _).le.trans
      (mSrc_poly_le A hc hU hSb hadm hcond hZ₀ (hal _ hp.2) (han _ hp.2) hp)⟩)
    fun Z₀ hZ₀ i => mSrc_analytic A hc hSb hw hadm (by linarith only [hκ1]) hcond.κM hZ₀ hm.holo i

/-- The number `w = e^{-(2/9)γ₂t²}` of `eq:mean-integral-constant`. -/
def wM (cA M t : ℝ) : ℝ := Real.exp (-(2 / 9) * gam2 cA M * t ^ (2 : ℕ))

/-- **`ε^m_H`** (`eq:mean-integral-constant`). -/
def epsHm (cA E₀ εV' κ L M t θ : ℝ) : ℝ := Real.exp (2 ^ 9 * θ) * epsH cA E₀ εV' κ L M (Real.exp (32 * θ) * wM cA M t)

omit [NeZero N] [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] in
lemma wM_pow (M : ℝ) (k : ℕ) : Real.exp (-(1 / 2) * gam2 cA M * (1 / 2 * (4 / 3 * t)) ^ (2 : ℕ) * k) = wM cA M t ^ k := by
  unfold wM
  rw [← Real.exp_nat_mul]; congr 1; ring

include hc hcond hU hSb h𝓛 hw hadm hsh hm hχ in
/-- **`prop:mean-integral`(i), (v)** (`eq:mean-integral-activity`) with the rate `5κ/4`. -/
theorem actHm_le (hZ : (scaleGrid S (n + 1)).Conn Z) (hCr : 0 ≤ Cr) (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1)
    (hsmall : 2 ^ 9 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) ≤ 1) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actHm d ∅ Z a (pt hG U (w l)) l‖ ≤ 2 ^ 11 * epsHm cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) t (thM F N Cr ((S.L : ℝ) ^ S.mM) η) *
      Real.exp (-(5 / 4 * κ * (scaleGrid S (n + 1)).d Z ∅)) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hκ1 := kap_ge hcond.κ10
  have hθ0 : 0 ≤ thM F N Cr ((S.L : ℝ) ^ S.mM) η := by unfold thM; positivity
  rw [actHm_eq A hc hU hSb h𝓛 hw hadm d hχ hcond hsh hm hl]
  generalize hm.sh hG d (t_pos hcond) hχ hsh hl = d'
  have h := actHc_le A d' hc hcond hU hSb h𝓛 hZ hw hadm (K := 1) (ω := wM cA ((S.L : ℝ) ^ S.mM) t) zero_le_one
    (Real.exp_pos _).le hθ0 hθ (𝔠 := d'.cutF ∅) (fun p _ => ?_) (r := A.nR Sb Z U w (ν l))
    (src_theta A hc hU hSb hadm hcond (hm.ν_lie l hl) (hm.ν_le l hl)) (nR_analytic A hc hSb hw hadm hcond (ν l)) hsmall hl
  · rw [mul_one] at h; exact h
  · have h1 := d'.cutF_factor hcond.t0 hg₂ ∅ p.1 p.2
    rw [wM_pow] at h1
    have h3 : (1 : ℝ) ≤ ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) :=
      Finset.one_le_prod₀ fun Y _ => by
        have := dn_nonneg Y
        exact le_add_of_nonneg_right (by positivity)
    have h4 : wM cA ((S.L : ℝ) ^ S.mM) t ^ p.2.card ≤ 1 * wM cA ((S.L : ℝ) ^ S.mM) t ^ p.2.card *
        ∏ Y ∈ p.1, (1 + 2 ^ 12 * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) * (1 + dn Y)) := by
      rw [one_mul]; exact le_mul_of_one_le_right (pow_nonneg (Real.exp_pos _).le _) h3
    exact ⟨h1.meas, h1.nonneg.trans h4, h1.zero, fun B hB => (h1.bd B hB).trans
      (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le)⟩

include hc hcond hU hSb h𝓛 hw hadm hsh hm hχ in
/-- **`lem:marked-activity` with a mean**, `θ ≤ 1`. -/
theorem actHm_mark_le {𝔊' : Finset Gm} (hZ : ∀ C ∈ comps Z, (coarseSet S hj (d.DS 𝔊') ∩ C).Nonempty) (hCr : 0 ≤ Cr)
    (hθ : thM F N Cr ((S.L : ℝ) ^ S.mM) η ≤ 1)
    (hsmall : 324 * epsM cA E₀ εV' κ S.L ((S.L : ℝ) ^ S.mM) (wM cA ((S.L : ℝ) ^ S.mM) t) 1 ≤ 1) {l : Pr} (hl : l ∈ 𝓛) :
    ‖A.actHm d 𝔊' Z a (pt hG U (w l)) l‖ ≤
      (∏ g ∈ 𝔊', d.Xs g) * Real.exp ((2 * (S.L : ℝ) ^ (4 : ℕ) + 1) * (coarseSet S hj (d.DS 𝔊')).card) *
        Real.exp (15 * κ * (comps (d.DS 𝔊')).card) * Real.exp (-(9 / 10 * κ * dRel Z (coarseSet S hj (d.DS 𝔊')))) := by
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hκ1 := kap_ge hcond.κ10
  rw [actHm_eq A hc hU hSb h𝓛 hw hadm d hχ hcond hsh hm hl]
  have hXs : (hm.sh hG d (t_pos hcond) hχ hsh hl).Xs = d.Xs := rfl
  have hDS : (hm.sh hG d (t_pos hcond) hχ hsh hl).DS 𝔊' = d.DS 𝔊' := rfl
  generalize hm.sh hG d (t_pos hcond) hχ hsh hl = d' at hXs hDS
  rw [← hXs, ← hDS]
  rw [← hDS] at hZ
  have h := actHc_mark_le A d' hc hcond hU hSb h𝓛 hZ hw hadm (K := 1) (ω := wM cA ((S.L : ℝ) ^ S.mM) t) (θ := 1) zero_le_one
    (Real.exp_pos _).le zero_le_one one_le_two (𝔠 := d'.cutF 𝔊') (fun p _ => ?_) (r := A.nR Sb Z U w (ν l))
    (fun Z₀ hZ₀ => ?_) (nR_analytic A hc hSb hw hadm hcond (ν l)) hsmall hl
  · rw [mul_one, one_add_one_eq_two] at h; exact h
  · have h1 := d'.cutF_factor hcond.t0 hg₂ 𝔊' p.1 p.2
    rw [wM_pow, ← one_mul (wM cA _ t ^ _)] at h1
    exact h1
  · obtain ⟨ϱ, h1, h2⟩ := src_theta A hc hU hSb hadm hcond (hm.ν_lie l hl) (hm.ν_le l hl) Z₀ hZ₀
    exact ⟨ϱ, h1.trans (mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg _)), h2⟩

end Mean

end Main

end WalkFamilies
end CoreLean

end
