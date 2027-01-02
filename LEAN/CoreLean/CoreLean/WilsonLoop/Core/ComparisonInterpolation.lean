module

public import CoreLean.WilsonLoop.Core.BlockNormParts
public import CoreLean.WilsonLoop.Core.ComparisonMap
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps
public import CoreLean.WilsonLoop.Core.InterpolationSchwarz

/-!
# The form of a minimiser at interpolated data

Let `H(b)` be the form of the minimiser at the rows `b` of the data over one gauge field `V` (Core, `prop:comparison`(ii), (iii), `IsComparisonMap`). For rows `b` with `ρ‖b‖ ≤ s`, `ρ > 2`, and `0 ≤ t ≤ 1` the form
`H(tb)` differs from the straight interpolation `H(0) + t(H(b) - H(0))` by at most `4 C/ρ` times the moment of `b` at the site, together with its first differences, `D^*D`, and the Laplacian. The moment has the decay
of `eq:comparison`, so that the error is the part `1/ρ` of the bound of the form itself on every layer.

* `norm_linearMap_interpolation_le`: a linear operator applied to a holomorphic family of forms.
* `IsComparisonMap.comparisonFieldSize_interpolation_le`: **the form at interpolated data**.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex Lattices WalkFamilies _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A linear operator on a holomorphic family of forms against the linear interpolation of the family** (`norm_sub_smul_apply_one_le` for `z ↦ a T(F(z) - F(0))`). -/
theorem norm_linearMap_interpolation_le {n : ℕ} [NeZero n] {F : ℂ → Form1 N n} {ρ m a : ℝ} (hρ : 2 < ρ) (hF : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) ρ)) (T : Form1 N n →ₗ[ℂ] Mat) (ha : 0 ≤ a)
    (hM : ∀ z ∈ Metric.ball (0 : ℂ) ρ, a * ‖T (F z - F 0)‖ ≤ ρ * m) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    a * ‖T (F (t : ℂ) - (F 0 + (t : ℂ) • (F 1 - F 0)))‖ ≤ m / ρ := by
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  have hnorm (X : Mat) : ‖(a : ℂ) • X‖ = a * ‖X‖ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hTd : Differentiable ℂ T := (⟨T, hT⟩ : Form1 N n →L[ℂ] Mat).differentiable
  have hd : DifferentiableOn ℂ (fun z : ℂ ↦ (a : ℂ) • T (F z - F 0)) (Metric.ball (0 : ℂ) ρ) :=
    (hTd.comp_differentiableOn (hF.sub_const (F 0))).const_smul (a : ℂ)
  have h0 : (a : ℂ) • T (F 0 - F 0) = 0 := by rw [sub_self, map_zero, smul_zero]
  have h : ‖(a : ℂ) • T (F (t : ℂ) - F 0) - (t : ℂ) • ((a : ℂ) • T (F 1 - F 0))‖ ≤ 4 * (t * (1 - t)) * (ρ * m / ρ ^ 2) :=
    norm_sub_smul_apply_one_le (f := fun z : ℂ ↦ (a : ℂ) • T (F z - F 0)) (R := ρ) (M := ρ * m) hρ hd h0
      (fun z hz ↦ (hnorm (T (F z - F 0))).trans_le (hM z hz)) ht₀ ht₁
  have hm : 0 ≤ m := by
    have h₁ : a * ‖T (F 0 - F 0)‖ ≤ ρ * m := hM 0 (Metric.mem_ball_self hρ₀)
    rw [sub_self, map_zero, norm_zero, mul_zero] at h₁
    exact (mul_nonneg_iff_of_pos_left hρ₀).1 h₁
  have heq : (a : ℂ) • T (F (t : ℂ) - F 0) - (t : ℂ) • ((a : ℂ) • T (F 1 - F 0)) = (a : ℂ) • T (F (t : ℂ) - (F 0 + (t : ℂ) • (F 1 - F 0))) := by
    rw [← sub_sub, map_sub T (F (t : ℂ) - F 0) ((t : ℂ) • (F 1 - F 0)), map_smul, smul_sub, smul_comm (t : ℂ) (a : ℂ)]
  rw [heq, hnorm] at h
  have hq : ρ * m / ρ ^ 2 = m / ρ := by
    rw [pow_two, mul_div_mul_left m ρ hρ₀.ne']
  have ht : 4 * (t * (1 - t)) ≤ 1 := by
    have h₂ : 0 ≤ (2 * t - 1) * (2 * t - 1) := mul_self_nonneg (2 * t - 1)
    linarith only [h₂]
  rw [hq] at h
  exact h.trans (mul_le_of_le_one_left (div_nonneg hm hρ₀.le) ht)

/-- **The form at interpolated data** (Core, `prop:comparison`(ii), (iii)): over one gauge field the form of the minimiser at the rows `tb`, `0 ≤ t ≤ 1`, is the linear interpolation of the forms at `0` and `b` up to the part `4/ρ` of the
bound of `eq:comparison`, if `ρ b` is in the polydisc of the rows. -/
theorem IsComparisonMap.comparisonFieldSize_interpolation_le {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)} {V : GField G S.size} {δ C C' s : ℝ}
    {U : (LBond D.toSeqDom → Mat) → Config N S.size} {H : (LBond D.toSeqDom → Mat) → Form1 N S.size} {w : (LBond D.toSeqDom → Mat) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hmap : IsComparisonMap D W V δ C C' s U H w) (hG : G.LieInput) (hC : 0 ≤ C) {b : LBond D.toSeqDom → Mat} (hb : ∀ c, b c ∈ G.lieC) {ρ : ℝ} (hρ : 2 < ρ) (hbs : ρ * ‖b‖ ≤ s) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) (x : Site S.size) :
    comparisonFieldSize V (H ((t : ℂ) • b) - (H 0 + (t : ℂ) • (H b - H 0))) (S.spacing (D.toDomSeq.sc x)) x ≤
      4 * (C * retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)) / ρ) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = retainedComparisonMoment D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0)) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = S.spacing (D.toDomSeq.sc x) := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ := by linarith only [hρ]
  have ha₀ : 0 ≤ a := ha ▸ (S.spacing_pos (D.toDomSeq.sc x)).le
  have hs : 0 ≤ s := (mul_nonneg hρ₀.le (norm_nonneg b)).trans hbs
  have hm₀ : 0 ≤ m := hm ▸ retainedComparisonMoment_nonneg D.toSeqDom δ univ b (blockPoint (x.cast D.size_eq_N0))
  have h0 : (0 : LBond D.toSeqDom → Mat) ∈ rowPolydiscC G (LBond D.toSeqDom) s := zero_mem_rowPolydiscC (G := G) (ι := LBond D.toSeqDom) hs
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) ρ, z • b ∈ rowPolydiscC G (LBond D.toSeqDom) s := fun z hz ↦ by
    refine ⟨fun c ↦ (G.lieCSubmodule hG).smul_mem z (hb c), ?_⟩
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le (norm_nonneg b)).trans hbs
  -- the moment of `zb` in the disc
  have hmom : ∀ z ∈ Metric.ball (0 : ℂ) ρ, C * retainedComparisonMoment D.toSeqDom δ univ (z • b - 0) (blockPoint (x.cast D.size_eq_N0)) ≤ ρ * (C * m) := fun z hz ↦ by
    have h₁ : retainedComparisonMoment D.toSeqDom δ univ (z • b - 0) (blockPoint (x.cast D.size_eq_N0)) = ‖z‖ * m := by
      rw [hm, sub_zero, retainedComparisonMoment, retainedComparisonMoment, mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [Pi.smul_apply, norm_smul]
      ring
    rw [h₁]
    have h₂ : ‖z‖ * (C * m) ≤ ρ * (C * m) := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 hz).le (mul_nonneg hC hm₀)
    linarith only [h₂]
  -- the family of the forms along the line of `b`
  have hF : DifferentiableOn ℂ (fun z : ℂ ↦ H (z • b)) (Metric.ball (0 : ℂ) ρ) := fun z hz ↦ by
    refine DifferentiableAt.differentiableWithinAt (differentiableAt_pi.2 fun μ ↦ differentiableAt_pi.2 fun y ↦ ?_)
    have h₁ : DifferentiableAt ℂ (fun b' : LBond D.toSeqDom → Mat ↦ H b' μ y) (z • b) := (hmap.analyticAt_form (z • b) (hmem z hz) μ y).differentiableAt
    exact DifferentiableAt.comp (g := fun b' : LBond D.toSeqDom → Mat ↦ H b' μ y) (f := fun z' : ℂ ↦ z' • b) z h₁ (differentiableAt_id.smul_const b)
  obtain ⟨E, hE⟩ : ∃ E : Form1 N S.size, E = H ((t : ℂ) • b) - (H 0 + (t : ℂ) • (H b - H 0)) := ⟨_, rfl⟩
  -- one linear operator `f`
  have key (f : Form1 N S.size → Mat) (T : Form1 N S.size →ₗ[ℂ] Mat) (hTf : ∀ A : Form1 N S.size, T A = f A) {q : ℝ} (hq : 0 ≤ q)
      (hf : ∀ z ∈ Metric.ball (0 : ℂ) ρ, q * ‖f (H (z • b) - H 0)‖ ≤ C * retainedComparisonMoment D.toSeqDom δ univ (z • b - 0) (blockPoint (x.cast D.size_eq_N0))) :
      q * ‖f E‖ ≤ C * m / ρ := by
    have h₁ : q * ‖T (H ((t : ℂ) • b) - (H ((0 : ℂ) • b) + (t : ℂ) • (H ((1 : ℂ) • b) - H ((0 : ℂ) • b))))‖ ≤ C * m / ρ :=
      norm_linearMap_interpolation_le (F := fun z : ℂ ↦ H (z • b)) (ρ := ρ) (m := C * m) (a := q) hρ hF T hq
        (fun z hz ↦ by
          have h₂ : q * ‖T (H (z • b) - H ((0 : ℂ) • b))‖ ≤ ρ * (C * m) := by
            rw [zero_smul, hTf (H (z • b) - H 0)]
            exact (hf z hz).trans (hmom z hz)
          exact h₂) ht₀ ht₁
    rw [zero_smul, one_smul, ← hE, hTf E] at h₁
    exact h₁
  have hq₀ : 0 ≤ C * m / ρ := div_nonneg (mul_nonneg hC hm₀) hρ₀.le
  have hsup {ι : Type} [Fintype ι] {q : ℝ} (hq : 0 ≤ q) (f : ι → Mat) (hf : ∀ i, q * ‖f i‖ ≤ C * m / ρ) : q * ‖f‖ ≤ C * m / ρ := by
    rcases hq.eq_or_lt with h | h
    · rw [← h, zero_mul]; exact hq₀
    · rw [← le_div_iff₀' h]
      exact (pi_norm_le_iff_of_nonneg (div_nonneg hq₀ h.le)).2 fun i ↦ (le_div_iff₀' h).2 (hf i)
  have hsub (z : ℂ) (μ : Fin 4) : (H (z • b) - H 0) μ = H (z • b) μ - H 0 μ := rfl
  have hform (μ : Fin 4) : a * ‖E μ x‖ ≤ C * m / ρ := by
    refine key (f := fun A : Form1 N S.size ↦ A μ x) (T := LinearMap.proj x ∘ₗ LinearMap.proj μ) (hTf := fun A ↦ rfl) (q := a) ha₀ fun z hz ↦ ?_
    have h₁ := hmap.sub_le 0 h0 (z • b) (hmem z hz) μ μ x
    rw [← ha] at h₁
    beta_reduce
    rw [hsub, Pi.sub_apply]
    exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ha₀ 2) (norm_nonneg _))).trans h₁
  have hgrad (i : Fin 4 × Fin 4) : a ^ 2 * ‖Dfw (S.spacing 0 : ℂ) V.toConfig i.1 (E i.2) x‖ ≤ C * m / ρ := by
    refine key (f := fun A : Form1 N S.size ↦ Dfw (S.spacing 0 : ℂ) V.toConfig i.1 (A i.2) x)
      (T := LinearMap.proj x ∘ₗ DfwLinearMap (S.spacing 0 : ℂ) V.toConfig i.1 ∘ₗ LinearMap.proj i.2) (hTf := fun A ↦ rfl) (q := a ^ 2) (pow_nonneg ha₀ 2) fun z hz ↦ ?_
    have h₁ := hmap.sub_le 0 h0 (z • b) (hmem z hz) i.2 i.1 x
    rw [← ha] at h₁
    beta_reduce
    rw [hsub]
    exact (le_add_of_nonneg_left (mul_nonneg ha₀ (norm_nonneg _))).trans h₁
  have hcurl (μ : Fin 4) : a ^ 3 * ‖Ds2 (S.spacing 0 : ℂ) V.toConfig (D1 (S.spacing 0 : ℂ) V.toConfig E) μ x‖ ≤ C * m / ρ := by
    refine key (f := fun A : Form1 N S.size ↦ Ds2 (S.spacing 0 : ℂ) V.toConfig (D1 (S.spacing 0 : ℂ) V.toConfig A) μ x)
      (T := LinearMap.proj x ∘ₗ LinearMap.proj μ ∘ₗ Ds2LinearMap (S.spacing 0 : ℂ) V.toConfig ∘ₗ D1LinearMap (S.spacing 0 : ℂ) V.toConfig) (hTf := fun A ↦ rfl) (q := a ^ 3) (pow_nonneg ha₀ 3) fun z hz ↦ ?_
    have h₁ := hmap.sub_second_le 0 h0 (z • b) (hmem z hz) μ x
    rw [← ha] at h₁
    exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ha₀ 3) (norm_nonneg _))).trans h₁
  have hlap (μ : Fin 4) : a ^ 3 * ‖Lap (S.spacing 0 : ℂ) V.toConfig (E μ) x‖ ≤ C * m / ρ := by
    let L : Form0 N S.size →ₗ[ℂ] Form0 N S.size :=
      { toFun := Lap (S.spacing 0 : ℂ) V.toConfig
        map_add' := Lap_add (a := (S.spacing 0 : ℂ)) V.toConfig
        map_smul' := Lap_smul (a := (S.spacing 0 : ℂ)) V.toConfig }
    refine key (f := fun A : Form1 N S.size ↦ Lap (S.spacing 0 : ℂ) V.toConfig (A μ) x) (T := LinearMap.proj x ∘ₗ L ∘ₗ LinearMap.proj μ) (hTf := fun A ↦ rfl) (q := a ^ 3) (pow_nonneg ha₀ 3) fun z hz ↦ ?_
    have h₁ := hmap.sub_second_le 0 h0 (z • b) (hmem z hz) μ x
    rw [← ha] at h₁
    exact (le_add_of_nonneg_left (mul_nonneg (pow_nonneg ha₀ 3) (norm_nonneg _))).trans h₁
  rw [← hE, ← hm, ← ha, comparisonFieldSize]
  have h₁ := hsup ha₀ (fun i ↦ E i x) hform
  have h₂ := hsup (pow_nonneg ha₀ 2) (fun i : Fin 4 × Fin 4 ↦ Dfw (S.spacing 0 : ℂ) V.toConfig i.1 (E i.2) x) hgrad
  have h₃ := hsup (pow_nonneg ha₀ 3) (fun i ↦ Ds2 (S.spacing 0 : ℂ) V.toConfig (D1 (S.spacing 0 : ℂ) V.toConfig E) i x) hcurl
  have h₄ := hsup (pow_nonneg ha₀ 3) (fun i ↦ Lap (S.spacing 0 : ℂ) V.toConfig (E i) x) hlap
  linarith only [h₁, h₂, h₃, h₄]

end CoreLean.WilsonLoop
