module

public import CoreLean.RetainedDomainDifferenceDefect
public import CoreLean.WalkDomDiff3

@[expose] public section

/-! Sharp exponential summation for the three exterior resolvent terms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "spacing[" p "]" => (SequenceAverages.a0 S * aB S p)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- The common projection summation coefficient controls every row
that occurs in the exterior resolvent comparisons. -/
theorem retained_domain_difference_summation {δ η : ℝ} (hδ : 0 < δ)
    (hSep : S.toContSeq.r1 (1 / 4) (δ / 2 ^ (14 : ℕ)) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hη : δ / 128 ≤ η) (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(η * dB S y z))) ≤ projectionSummationConstant S δ := by
  refine (Finset.sum_le_sum fun z _ => ?_).trans (projection_summation_of_separation S hδ hSep y)
  exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη (S.dF_nonneg _ _)))

set_option maxHeartbeats 1900000 in
/-- A source that vanishes on the second enlargement contributes only
through the far blocks. The excess source rate supplies the large-block gain. -/
theorem retained_domain_difference_exterior_sum
    {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (p : Bp S) (hp : p.1 ∈ tcube S j c 1) (hps : S.toDomSeq.sc p.1 ≤ j + 1)
    {ρ ρ' A cSum : ℝ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hA : 0 ≤ A)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z))) ≤ cSum)
    (f : Form) (hZero : ∀ x ∈ tcube S j c 2, f x = 0)
    (hProfile : ∀ x, ‖f x‖ ≤ A * Real.exp (-(ρ' * S.dF (bc S.toDomSeq x) p.1)))
    (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(ρ * dB S y z)) * nrmB S f z) ≤
      A * Real.exp (-((ρ' - ρ) * (gap - 2))) * Real.exp (-(ρ / 2 * dB S y p)) * cSum := by
  classical
  let B := A * Real.exp (-((ρ' - ρ) * (gap - 2))) * Real.exp (-(ρ / 2 * dB S y p))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hz (z : Bp S) : Real.exp (-(ρ * dB S y z)) * nrmB S f z ≤
      B * Real.exp (-(ρ / 2 * dB S y z)) := by
    by_cases h : ∀ x ∈ blk[z], x ∈ tcube S j c 2
    · have h0 : nrmB S f z ≤ 0 := nrmB_le_of le_rfl fun x hx => by
        rw [hZero x (h x hx), norm_zero]
      rw [le_antisymm h0 (nrmB_nonneg f z), mul_zero]
      positivity
    · push Not at h
      obtain ⟨x, hx, hfar⟩ := h
      have hpx : dist (S.ef p.1) c ≤ 2 * sM S j := by
        change dist (S.ef p.1) c ≤ (((1 : ℕ) : ℝ) + 1) * sM S j at hp
        rw [Nat.cast_one] at hp
        convert hp using 1
        norm_num
      have hxf : 3 * sM S j < dist (S.ef x) c := by
        change ¬dist (S.ef x) c ≤ (((2 : ℕ) : ℝ) + 1) * sM S j at hfar
        rw [Nat.cast_ofNat] at hfar
        exact lt_of_not_ge (by convert hfar using 1; norm_num)
      have hDistance : gap - 2 ≤ dB S z p := dF_far_cube S.one_le_R hps hpx z.2 hx hxf
      have hterm : nrmB S f z ≤ A * Real.exp (-(ρ' * dB S z p)) :=
        nrmB_le_of (by positivity) fun t ht => by
          have hAt := hProfile t
          rw [bc_of_mem_blk S.toDomSeq z.2 ht] at hAt
          exact hAt
      have hChain := exp_chain_far hρ hρρ (S.dF_nonneg y.1 z.1) (S.dF_nonneg z.1 p.1)
        (S.dF_triangle y.1 z.1 p.1) hDistance
      calc
        _ ≤ Real.exp (-(ρ * dB S y z)) * (A * Real.exp (-(ρ' * dB S z p))) :=
          mul_le_mul_of_nonneg_left hterm (Real.exp_pos _).le
        _ = A * (Real.exp (-(ρ * dB S y z)) * Real.exp (-(ρ' * dB S z p))) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hChain hA).trans_eq (by
          dsimp only [B, dB]
          ring)
  calc
    _ ≤ ∑ z : Bp S, B * Real.exp (-(ρ / 2 * dB S y z)) := Finset.sum_le_sum fun z _ => hz z
    _ = B * ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hSum y) hB

/-- The larger original rate can be reduced before applying the exterior
sum, which gives the source-derivative and squared-resolvent rates. -/
theorem retained_domain_difference_exterior_kernel
    (F : Form → Form) {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (p : Bp S) (hp : p.1 ∈ tcube S j c 1) (hps : S.toDomSeq.sc p.1 ≤ j + 1)
    {ρ ρ' r A cSum : ℝ} (hρ : 0 ≤ ρ) (hρρ : ρ ≤ ρ') (hρr : ρ ≤ r) (hA : 0 ≤ A)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z))) ≤ cSum)
    (f : Form) (hZero : ∀ x ∈ tcube S j c 2, f x = 0)
    (hProfile : ∀ x, ‖f x‖ ≤ A * Real.exp (-(ρ' * S.dF (bc S.toDomSeq x) p.1)))
    (y : Bp S) {B : ℝ} (hB : 0 ≤ B)
    (hF : nrmB S (F f) y ≤ B * ∑ z : Bp S, Real.exp (-(r * dB S y z)) * nrmB S f z) :
    nrmB S (F f) y ≤ B *
      (A * Real.exp (-((ρ' - ρ) * (gap - 2))) * Real.exp (-(ρ / 2 * dB S y p)) * cSum) := by
  refine hF.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun z _ => ?_).trans
    (retained_domain_difference_exterior_sum p hp hps hρ hρρ hA hSum f hZero hProfile y)) hB)
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hρr (S.dF_nonneg _ _))))
    (nrmB_nonneg f z)

section Resolvent

variable [NeZero N] {G : GaugeGroup N}

/-- The value and signed output differences with the stronger rate
and gain that enter the composition for the squared operator. -/
theorem retained_domain_difference_value_output_exact
    {U : Config N (SequenceAverages.N0 S)} (F Fl Z : Op)
    {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (p : Bp S) (hp : p.1 ∈ tcube S j c 1) (hps : S.toDomSeq.sc p.1 ≤ j + 1)
    {δ Bsf Cn cSum : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf) (hCn : 0 ≤ Cn)
    (hGlobal : RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z))) ≤ cSum)
    (g : Form) (hEq : F g - Fl g = -F (Z (Fl g)))
    (hZero : ∀ x ∈ tcube S j c 2, Z (Fl g) x = 0)
    (hG : ∀ x, Z (Fl g) x ∈ G.lieC)
    (hProfile : ∀ x, ‖Z (Fl g) x‖ ≤ 32 * Real.exp (4 * δ) * (Bsf * ‖g‖) *
      Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1))) (y : Bp S) :
    let w := Real.exp (-(δ / 2 * gap)) * Real.exp (-(δ / 4 * dB S y p)) * ‖g‖
    let Ka := 32 * Real.exp (5 * δ) * cSum * (96 * Bsf) * Bsf
    let Ka' := 32 * Real.exp (5 * δ) * cSum * (2304 * Cn * Bsf) * Bsf
    nrmB S (F g - Fl g) y ≤ Ka * spacing[y]^2 * w ∧
    ∀ b μ, nrmB S (physicalScalarDifference S U b μ (F g - Fl g)) y ≤ Ka' * spacing[y] * w := by
  intro w Ka Ka'
  let f := Z (Fl g)
  let A := 32 * Real.exp (4 * δ) * (Bsf * ‖g‖)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hSpacing : 0 ≤ spacing[y] := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S y).le
  have hCut : δ / 2 / 2 = δ / 4 := by ring
  have hGain : Real.exp (4 * δ) * Real.exp (-((δ - δ / 2) * (gap - 2))) =
      Real.exp (5 * δ) * Real.exp (-(δ / 2 * gap)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hKernel (Aop : Form → Form) {B : ℝ} (hB₀ : 0 ≤ B)
      (h : nrmB S (Aop f) y ≤ B * ∑ z : Bp S, Real.exp (-(δ / 2 * dB S y z)) * nrmB S f z) :
      nrmB S (Aop f) y ≤ B * (32 * Real.exp (5 * δ) * cSum * Bsf) * w := by
    have hExt := retained_domain_difference_exterior_kernel Aop p hp hps
      (show 0 ≤ δ / 2 by positivity) (show δ / 2 ≤ δ by linarith only [hδ])
      le_rfl hA (by simpa only [hCut] using hSum) f hZero hProfile y hB₀ h
    refine hExt.trans_eq ?_
    calc
      _ = B * (32 * cSum * Bsf) *
          (Real.exp (4 * δ) * Real.exp (-((δ - δ / 2) * (gap - 2)))) *
          Real.exp (-(δ / 4 * dB S y p)) * ‖g‖ := by
        simp only [A, hCut]
        ring
      _ = _ := by rw [hGain]; dsimp only [w]; ring
  rw [hEq, nrmB_neg]
  refine ⟨(hKernel F (by positivity) (hGlobal f hG y).1).trans_eq ?_, ?_⟩
  · dsimp only [Ka]
    ring
  · intro b μ
    let D := physicalScalarDifference S U b μ
    rw [map_neg, nrmB_neg]
    refine (hKernel (D ∘ F) (by positivity) ((hGlobal f hG y).2 b μ).1).trans_eq ?_
    dsimp only [Ka']
    ring

omit [NeZero N] in
/-- The weakened original rate and the normalized local first derivative
give the source comparison with the manuscript's (K_{mathrm c}). -/
theorem retained_domain_difference_source_exact
    {U : Config N (SequenceAverages.N0 S)} (F Fl Z : Op)
    {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (p : Bp S) (hp : p.1 ∈ tcube S j c 1) (hps : S.toDomSeq.sc p.1 ≤ j + 1)
    {δ Bsf Cn cSum : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf)
    (hGlobal : RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(δ / 8 * dB S y z))) ≤ cSum)
    (g : Form) (b : Bool) (μ : Fin 4)
    (hEq : let D := physicalScalarDifference S U b μ
      F (D g) - Fl (D g) = -F (Z (Fl (D g))))
    (hZero : ∀ x ∈ tcube S j c 2, Z (Fl (physicalScalarDifference S U b μ g)) x = 0)
    (hG : ∀ x, Z (Fl (physicalScalarDifference S U b μ g)) x ∈ G.lieC)
    (hProfile : ∀ x, ‖Z (Fl (physicalScalarDifference S U b μ g)) x‖ ≤
      32 * Real.exp (2 * δ) * ((S.L : ℝ) * spacing[p]⁻¹ * Bsf * ‖g‖) *
        Real.exp (-(δ / 2 * S.dF (bc S.toDomSeq x) p.1)))
    (y : Bp S) (hScale : spacing[y] ≤ (S.L : ℝ)^2 * spacing[p]) :
    let w := Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
    let Kc := 32 * (S.L : ℝ)^3 * Real.exp (3 * δ) * cSum * (96 * Bsf) * Bsf
    nrmB S (F (physicalScalarDifference S U b μ g) - Fl (physicalScalarDifference S U b μ g)) y ≤
      Kc * spacing[y] * w := by
  intro w Kc
  let f := Z (Fl (physicalScalarDifference S U b μ g))
  let A := 32 * Real.exp (2 * δ) * ((S.L : ℝ) * spacing[p]⁻¹ * Bsf * ‖g‖)
  have hy : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hp' : 0 < spacing[p] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S p)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hSum₀ : 0 ≤ cSum :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hCut : δ / 4 / 2 = δ / 8 := by ring
  have hGain : Real.exp (2 * δ) * Real.exp (-((δ / 2 - δ / 4) * (gap - 2))) ≤
      Real.exp (3 * δ) * Real.exp (-(δ / 4 * gap)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hδ])
  have hScale' : spacing[y] * spacing[p]⁻¹ ≤ (S.L : ℝ)^2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp']
    exact hScale
  have hExt := retained_domain_difference_exterior_kernel F p hp hps
    (show 0 ≤ δ / 4 by positivity) (show δ / 4 ≤ δ / 2 by linarith only [hδ])
    (show δ / 4 ≤ δ / 2 by linarith only [hδ]) hA (by simpa only [hCut] using hSum)
    f hZero hProfile y (show 0 ≤ (96 * Bsf) * spacing[y]^2 by positivity) (hGlobal f hG y).1
  rw [hEq, nrmB_neg]
  refine hExt.trans ?_
  calc
    _ = (32 * (S.L : ℝ) * cSum * (96 * Bsf) * Bsf * spacing[y] *
        Real.exp (-(δ / 8 * dB S y p)) * ‖g‖) *
        (spacing[y] * spacing[p]⁻¹) *
        (Real.exp (2 * δ) * Real.exp (-((δ / 2 - δ / 4) * (gap - 2)))) := by
      simp only [A, hCut]
      ring
    _ ≤ _ := (mul_le_mul
      (mul_le_mul_of_nonneg_left hScale' (by positivity)) hGain (by positivity) (by positivity)).trans_eq
        (by dsimp only [Kc, w]; ring)

/-- Transfer two powers of the input spacing to the output in the square
comparison, preserving the rate `δ/8`. -/
theorem retained_domain_difference_square_chain
    {δ K cSum : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (hRatio : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 16)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(δ / 8 * dB S y z))) ≤ cSum)
    (p : Bp S) (f : Form)
    (hf : ∀ z : Bp S, nrmB S f z ≤ K * spacing[z]^2 * Real.exp (-(δ / 4 * dB S z p)))
    (y : Bp S) :
    (∑ z : Bp S, Real.exp (-(δ / 2 * dB S y z)) * nrmB S f z) ≤
      K * (S.L : ℝ)^2 * spacing[y]^2 * cSum * Real.exp (-(δ / 8 * dB S y p)) := by
  let B := K * (S.L : ℝ)^2 * spacing[y]^2 * Real.exp (-(δ / 8 * dB S y p))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hPoint (z : Bp S) : spacing[z]^2 ≤
      (S.L : ℝ)^2 * spacing[y]^2 * Real.exp (δ / 8 * dB S y z) := by
    have hv := (pow_sc_le_dF S y.1 z.1).1
    have h := hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hRatio (S.dF_nonneg _ _))) (by positivity))
    have hs : spacing[z] ≤ (S.L : ℝ) * spacing[y] * Real.exp (δ / 16 * dB S y z) := by
      calc
        _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) * (S.L : ℝ)^S.toDomSeq.sc y.1 *
              Real.exp (δ / 16 * dB S y z)) :=
          mul_le_mul_of_nonneg_left h (SequenceAverages.a0_pos S).le
        _ = _ := by dsimp only [aB]; ring
    have hz : 0 ≤ spacing[z] := mul_nonneg (SequenceAverages.a0_pos S).le (aB_pos S z).le
    refine (pow_le_pow_left₀ hz hs 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1
    congr 1
    push_cast
    ring
  have hTerm (z : Bp S) : Real.exp (-(δ / 2 * dB S y z)) * nrmB S f z ≤
      B * Real.exp (-(δ / 8 * dB S y z)) := by
    have hChain := exp_chain_far (ρ := δ / 4) (ρ' := δ / 4) (Mt := 0) (by positivity)
      le_rfl (S.dF_nonneg y.1 z.1) (S.dF_nonneg z.1 p.1) (S.dF_triangle y.1 z.1 p.1)
      (S.dF_nonneg z.1 p.1)
    have hA : Real.exp (-(δ / 2 * dB S y z)) * Real.exp (δ / 8 * dB S y z) ≤
        Real.exp (-(δ / 4 * dB S y z)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by
        have hnonneg : 0 ≤ δ * dB S y z := mul_nonneg hδ (S.dF_nonneg y.1 z.1)
        linarith only [hnonneg])
    have hChain' : Real.exp (-(δ / 4 * dB S y z)) * Real.exp (-(δ / 4 * dB S z p)) ≤
        Real.exp (-(δ / 8 * dB S y p)) * Real.exp (-(δ / 8 * dB S y z)) := by
      simpa only [dB, mul_zero, neg_zero, Real.exp_zero, one_mul,
        show δ / 4 / 2 = δ / 8 by ring] using hChain
    calc
      _ ≤ Real.exp (-(δ / 2 * dB S y z)) *
          (K * ((S.L : ℝ)^2 * spacing[y]^2 * Real.exp (δ / 8 * dB S y z)) *
            Real.exp (-(δ / 4 * dB S z p))) := by
        exact mul_le_mul_of_nonneg_left ((hf z).trans (by gcongr; exact hPoint z)) (Real.exp_pos _).le
      _ = (K * (S.L : ℝ)^2 * spacing[y]^2) *
          ((Real.exp (-(δ / 2 * dB S y z)) * Real.exp (δ / 8 * dB S y z)) *
            Real.exp (-(δ / 4 * dB S z p))) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans hChain') (by positivity)).trans_eq
          (by dsimp only [B]; ring)
  calc
    _ ≤ ∑ z : Bp S, B * Real.exp (-(δ / 8 * dB S y z)) := Finset.sum_le_sum fun z _ => hTerm z
    _ = B * ∑ z : Bp S, Real.exp (-(δ / 8 * dB S y z)) := by rw [Finset.mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hSum y) hB).trans_eq (by dsimp only [B]; ring)

set_option maxHeartbeats 3500000 in
/-- The two terms in the square difference, with the exact large-block
gain and the two summation coefficients in the manuscript. -/
theorem retained_domain_difference_square_exact
    {U : Config N (SequenceAverages.N0 S)} (F Fl Z : Op)
    {j : ℕ} {c : Tor (ellT S.L S.mT)}
    (p : Bp S) (hp : p.1 ∈ tcube S j c 1) (hps : S.toDomSeq.sc p.1 ≤ j + 1)
    {δ Bsf Cn cSum aj : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ Bsf)
    (hGlobal : RetainedDomainDifferenceGlobalBounds G U F δ Bsf Cn)
    (hRatio : Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ δ / 16)
    (hSum : ∀ y : Bp S, (∑ z : Bp S, Real.exp (-(δ / 8 * dB S y z))) ≤ cSum)
    (g : Form) (hEq : F (Fl g) - Fl (Fl g) = -F (Z (Fl (Fl g))))
    (hZero : ∀ x ∈ tcube S j c 2, Z (Fl (Fl g)) x = 0)
    (hG : ∀ x, Z (Fl (Fl g)) x ∈ G.lieC)
    (hDiffG : ∀ x, (F g - Fl g) x ∈ G.lieC)
    (hValue : ∀ z : Bp S,
      let w := Real.exp (-(δ / 2 * gap)) * Real.exp (-(δ / 4 * dB S z p)) * ‖g‖
      let Ka := 32 * Real.exp (5 * δ) * cSum * (96 * Bsf) * Bsf
      nrmB S (F g - Fl g) z ≤ Ka * spacing[z]^2 * w)
    (hProfile : ∀ x, ‖Z (Fl (Fl g)) x‖ ≤
      32 * Real.exp (2 * δ) * (cSum * (S.L : ℝ)^4 * Bsf^2 * aj^2 * ‖g‖) *
      Real.exp (-(δ / 2 * S.dF (bc S.toDomSeq x) p.1)))
    (y : Bp S) (haj : 0 ≤ aj) (hScale : aj ≤ S.L * spacing[y]) :
    let Ka := 32 * Real.exp (5 * δ) * cSum * (96 * Bsf) * Bsf
    let K₁ := (S.L : ℝ)^2 * cSum * (96 * Bsf) * Ka
    let K₂ := 32 * cSum^2 * (S.L : ℝ)^6 * Real.exp (3 * δ) * (96 * Bsf) * Bsf^2
    let w := Real.exp (-(δ / 4 * gap)) * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
    nrmB S (F (F g) - Fl (Fl g)) y ≤ (K₁ + K₂) * spacing[y]^4 * w := by
  intro Ka K₁ K₂ w
  let f := F g - Fl g
  let h := Z (Fl (Fl g))
  let A := 32 * Real.exp (2 * δ) * (cSum * (S.L : ℝ)^4 * Bsf^2 * aj^2 * ‖g‖)
  let K := Ka * Real.exp (-(δ / 4 * gap)) * ‖g‖
  have hSum₀ : 0 ≤ cSum := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 ≤ K := by dsimp only [K, Ka]; positivity
  have hGain₁ : Real.exp (-(δ / 2 * gap)) ≤ Real.exp (-(δ / 4 * gap)) :=
    Real.exp_le_exp.mpr (by linarith only [mul_nonneg hδ (by positivity : 0 ≤ gap)])
  have hf (z : Bp S) : nrmB S f z ≤
      K * spacing[z]^2 * Real.exp (-(δ / 4 * dB S z p)) := by
    have hKa : 0 ≤ Ka := by dsimp only [Ka]; positivity
    refine (hValue z).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hGain₁ (Real.exp_pos _).le)
        (norm_nonneg g)) (by positivity)).trans_eq ?_)
    dsimp only [K]
    ring
  have h₁ : nrmB S (F f) y ≤ K₁ * spacing[y]^4 * w := by
    have h := retained_domain_difference_square_chain hδ hK hRatio hSum p f hf y
    refine ((hGlobal f hDiffG y).1.trans (mul_le_mul_of_nonneg_left h (by positivity))).trans_eq ?_
    dsimp only [K₁, K, w]
    ring
  have h₂ : nrmB S (F h) y ≤ K₂ * spacing[y]^4 * w := by
    have hCut : δ / 4 / 2 = δ / 8 := by ring
    have hGain₂ : Real.exp (2 * δ) * Real.exp (-((δ / 2 - δ / 4) * (gap - 2))) ≤
        Real.exp (3 * δ) * Real.exp (-(δ / 4 * gap)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hδ])
    have hScale' := pow_le_pow_left₀ haj hScale 2
    have hExt := retained_domain_difference_exterior_kernel F p hp hps
      (show 0 ≤ δ / 4 by positivity) (show δ / 4 ≤ δ / 2 by linarith only [hδ])
      (show δ / 4 ≤ δ / 2 by linarith only [hδ]) hA (by simpa only [hCut] using hSum)
      h hZero hProfile y (show 0 ≤ (96 * Bsf) * spacing[y]^2 by positivity) (hGlobal h hG y).1
    refine hExt.trans ?_
    calc
      _ = (32 * cSum^2 * (S.L : ℝ)^4 * (96 * Bsf) * Bsf^2 *
            spacing[y]^2 * Real.exp (-(δ / 8 * dB S y p)) * ‖g‖) *
          aj^2 * (Real.exp (2 * δ) * Real.exp (-((δ / 2 - δ / 4) * (gap - 2)))) := by
        simp only [A, hCut]
        ring
      _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left hScale' (by positivity))
        hGain₂ (by positivity) (by positivity)).trans_eq (by dsimp only [K₂, w]; ring)
  have hSplit : F (F g) - Fl (Fl g) = F f + -F h := by
    dsimp only [f, h]
    rw [map_sub, ← hEq]
    abel
  rw [hSplit]
  refine (nrmB_add_le _ _ y).trans ?_
  rw [nrmB_neg]
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end Resolvent
end

end CoreLean.WalkLocal
