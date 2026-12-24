module

public import CoreLean.NearSum
public import CoreLean.NearSecondDs
public import CoreLean.NearTaylor

@[expose] public section

/-! # `prop:near-pairs`, NP24: `eq:near-linear-quadratic`, the operator `D^*D`

Proof of `prop:near-pairs`, "The field at the data `τB(0)`", the terms of `D^*D`: for `ℓ = Dφ(0)ΠB` and the remainder
`𝐫_τ = φ(τΠB) − τDφ(0)ΠB`, at `x` in the block of `y`,
`a³‖(D^*Dℓ)(x)‖ ⩽ B₆Σ` (`near_ell_bound_ds`, as `near_ell_bound` with the second line of the chart's first-derivative
bounds), `a³‖(D^*DD²φ(B')[ΠB, ΠB])(x)‖ ⩽ (B₆/(C_dε − ‖B'‖))Σ²` (`near_second_sum_ds`, as `near_second_sum` with
`near_second_deriv_sym_ds`), and `a³‖(D^*D𝐫_τ)(x)‖ ⩽ (B₆/(C_dε − ‖B‖))Σ²τ²` (`near_remainder_bound_ds`, as
`near_remainder_bound`), `Σ = Σ_c e^{−(δ/2)d(y,c)}‖B(c)‖`.
* `near_ell_bound_ds`, `near_second_sum_ds`, `near_remainder_bound_ds`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`a³‖(D^*Dℓ)(x)‖ ⩽ B₆Σ`** for `ℓ = Dφ(0)ΠB` (as `near_ell_bound`). -/
theorem near_ell_bound_ds {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (y : Bp (nearT S Q n k j hj))
    (x : Site (SequenceAverages.N0 S)) (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  rw [← ha]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  have h0 := hAll 0 (fun _ => (G.lieCSubmodule hG).zero_mem)
    (by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans Q.P.one_le_C_d) (by
      unfold cubeEps; exact div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le))
  set Dφ := fderiv ℂ (nearφ c) 0 with hDφ
  set U0 := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj) with hU0
  let v : LBond (nearT S Q n k j hj) → (LBond (nearT S Q n k j hj) → Mat) := fun cb =>
    Pi.single cb (nearPi c B cb)
  have hdec : nearPi c B = ∑ cb, v cb := (Finset.univ_sum_single _).symm
  have hterm : ∀ cb, a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ ≤
      Q.P.B₆ * (Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) := fun cb => by
    have hvl : ∀ d, v cb d ∈ G.lieC := fun d => by
      by_cases hd : d = cb
      · subst hd; simp only [v, Pi.single_eq_same]; exact nearPi_mem c B hBl _
      · simp only [v, Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem
    have hvs : ∀ d ≠ cb, v cb d = 0 := fun d hd => by simp only [v, Pi.single_eq_of_ne hd]
    have hb := ((h0.2.2.2.2 cb (v cb) hvl hvs y).1 x hx).2
    have hnv : ‖v cb‖ ≤ ‖B cb‖ := by
      simp only [v, Pi.norm_single]; exact nearPi_le c B cb
    have hd0 := (nearT S Q n k j hj).dF_nonneg y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
    have hexp : Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) ≤
        Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) := by
      rw [Real.exp_le_exp]
      have hδ := Q.P.δ_pos
      change -Q.P.δ * (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
        ≤ _
      nlinarith only [hd0, hδ]
    have hb' : a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ ≤ Q.P.B₆ * Real.exp (-Q.P.δ *
        (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) * ‖v cb‖ := by
      rw [ha]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Lattices.sp_pos S.Lpos _).le 3)
        (norm_nonneg _))) hb
    refine hb'.trans ?_
    have hB6 := Q.P.B₆_nonneg
    calc Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) *
          ‖v cb‖ ≤ Q.P.B₆ * Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
            (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hB6) hnv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hD : Dφ (nearPi c B) = ∑ cb, Dφ (v cb) := by rw [hdec, map_sum]
  have hs : ‖dsX (aC S) U0 x (Dφ (nearPi c B))‖ ≤ ∑ cb, ‖dsX (aC S) U0 x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (dsX (aC S) U0 x) hD).trans (map_sum (dsX (aC S) U0 x) _ _)))).trans
      (norm_sum_le _ _)
  rw [Finset.mul_sum]
  calc a ^ 3 * ‖dsX (aC S) U0 x (Dφ (nearPi c B))‖ ≤ a ^ 3 * ∑ cb, ‖dsX (aC S) U0 x (Dφ (v cb))‖ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ∑ cb, a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ := by rw [Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun cb _ => hterm cb

open Classical in
/-- **`a³‖(D^*DD²φ(B')[ΠB, ΠB])(x)‖ ⩽ (B₆/(C_dε − ‖B'‖))Σ²`** (as `near_second_sum`). -/
theorem near_second_sum_ds {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B B₁ : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hB₁l : ∀ d, B₁ d ∈ G.lieC)
    (hR : ‖B₁‖ < Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B₁ (nearPi c B) (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 := by
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B₁‖ := by linarith only [hR]
  have hM0 : 0 ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) := div_nonneg Q.P.B₆_nonneg hR0.le
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  rw [← ha]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  set D2 := fderiv ℂ (fderiv ℂ (nearφ c)) B₁ with hD2
  set U0 := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj) with hU0
  let v : LBond (nearT S Q n k j hj) → (LBond (nearT S Q n k j hj) → Mat) := fun cb =>
    Pi.single cb (nearPi c B cb)
  let w : LBond (nearT S Q n k j hj) → ℝ := fun cb => Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖
  have hdec : nearPi c B = ∑ cb, v cb := (Finset.univ_sum_single _).symm
  have hvl : ∀ cb d, v cb d ∈ G.lieC := fun cb d => by
    by_cases hd : d = cb
    · subst hd; simp only [v, Pi.single_eq_same]; exact nearPi_mem c B hBl _
    · simp only [v, Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem
  have hvs : ∀ cb, ∀ d ≠ cb, v cb d = 0 := fun cb d hd => by simp only [v, Pi.single_eq_of_ne hd]
  have hpair : ∀ c₁ c₂, a ^ 3 * ‖dsX (aC S) U0 x (D2 (v c₁) (v c₂))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) := fun c₁ c₂ => by
    have h := near_second_deriv_sym_ds c B₁ (v c₁) (v c₂) hB₁l (hvl c₁) (hvl c₂) c₁ c₂ (hvs c₁) (hvs c₂) hR y x hx
    rw [← ha] at h
    have hn1 : ‖v c₁‖ ≤ ‖B c₁‖ := by simp only [v, Pi.norm_single]; exact nearPi_le c B c₁
    have hn2 : ‖v c₂‖ ≤ ‖B c₂‖ := by simp only [v, Pi.norm_single]; exact nearPi_le c B c₂
    set E₁ := Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c₁)) with hE₁
    set E₂ := Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c₂)) with hE₂
    have he : Real.exp (-Q.P.δ * (((nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
        (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) / 2)) = E₁ * E₂ := by
      rw [hE₁, hE₂, ← Real.exp_add]; congr 1
      change _ = -(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
        -(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)
      ring
    have e1 : 0 ≤ E₁ := (Real.exp_pos _).le
    have e2 : 0 ≤ E₂ := (Real.exp_pos _).le
    have hbound : Q.P.B₆ * ‖v c₁‖ * ‖v c₂‖ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (E₁ * E₂) ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) := by
      calc Q.P.B₆ * ‖v c₁‖ * ‖v c₂‖ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (E₁ * E₂)
          = Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * ((E₁ * ‖v c₁‖) * (E₂ * ‖v c₂‖)) := by ring
        _ ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * ((E₁ * ‖B c₁‖) * (E₂ * ‖B c₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn1 e1)
              (mul_le_mul_of_nonneg_left hn2 e2) (by positivity) (by positivity)) hM0
        _ = _ := rfl
    rw [he] at h
    exact h.trans hbound
  have hD : D2 (nearPi c B) (nearPi c B) = ∑ c₁, ∑ c₂, D2 (v c₁) (v c₂) := by
    rw [hdec]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_comm
  have hsq : (∑ cb, w cb) ^ 2 = ∑ c₁, ∑ c₂, w c₁ * w c₂ := by
    rw [sq, Finset.sum_mul_sum]
  have hs : ‖dsX (aC S) U0 x (D2 (nearPi c B) (nearPi c B))‖ ≤
      ∑ c₁, ∑ c₂, ‖dsX (aC S) U0 x (D2 (v c₁) (v c₂))‖ := by
    refine (le_of_eq (congrArg norm ((congrArg (dsX (aC S) U0 x) hD).trans
      (map_sum (dsX (aC S) U0 x) _ _)))).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c₁ _ => ?_))
    exact (le_of_eq (congrArg norm (map_sum (dsX (aC S) U0 x) _ _))).trans (norm_sum_le _ _)
  calc a ^ 3 * ‖dsX (aC S) U0 x (D2 (nearPi c B) (nearPi c B))‖ ≤
        a ^ 3 * ∑ c₁, ∑ c₂, ‖dsX (aC S) U0 x (D2 (v c₁) (v c₂))‖ :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = ∑ c₁, ∑ c₂, a ^ 3 * ‖dsX (aC S) U0 x (D2 (v c₁) (v c₂))‖ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ ≤ ∑ c₁, ∑ c₂, Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) :=
        Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => hpair c₁ c₂
    _ = _ := by rw [hsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

open Classical in
/-- **`a³‖(D^*D𝐫_τ)(x)‖ ⩽ (B₆/(C_dε − ‖B‖))Σ²τ²`** (as `near_remainder_bound`). -/
theorem near_remainder_bound_ds {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x
          (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 * τ ^ 2 := by
  obtain ⟨hφ0, hAll⟩ := c.inner
  have hapos := Lattices.sp_pos (k := S.k) S.Lpos ((nearT S Q n k j hj).toDomSeq.sc y.val)
  have hPil : ∀ d, nearPi c B d ∈ G.lieC := nearPi_mem c B hBl
  have hPin := norm_nearPi_le c B
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (∀ d, ((s : ℂ) • nearPi c B) d ∈ G.lieC) ∧
      ‖(s : ℂ) • nearPi c B‖ ≤ ‖B‖ := fun s hs0 hs1 => by
    refine ⟨fun d => (G.lieCSubmodule hG).smul_mem _ (hPil d), ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc s * ‖nearPi c B‖ ≤ 1 * ‖B‖ := mul_le_mul hs1 hPin (norm_nonneg _) zero_le_one
      _ = ‖B‖ := one_mul _
  have hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → AnalyticAt ℂ (nearφ c) ((s : ℂ) • nearPi c B) := fun s hs0 hs1 =>
    (hAll _ (hseg s hs0 hs1).1 ((hseg s hs0 hs1).2.trans hR.le)).1
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B‖ := by linarith only [hR]
  have hD2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
          ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) x
            (fderiv ℂ (fderiv ℂ (nearφ c)) ((s : ℂ) • nearPi c B) (nearPi c B) (nearPi c B))‖ ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 := fun s hs0 hs1 => by
    have hsR := (hseg s hs0 hs1).2
    have h := near_second_sum_ds c B ((s : ℂ) • nearPi c B) hBl (hseg s hs0 hs1).1 (lt_of_le_of_lt hsR hR) y x hx
    have hmono : Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖(s : ℂ) • nearPi c B‖) ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) :=
      div_le_div_of_nonneg_left Q.P.B₆_nonneg hR0 (by linarith only [hsR])
    have hSig := sq_nonneg (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖)
    exact h.trans (mul_le_mul_of_nonneg_right hmono hSig)
  have ha3 : 0 < sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 := by positivity
  have h := NearCauchy.first_order_remainder (nearφ c) (nearPi c B) hφ hφ0
    (dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) x)
    (M := Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) *
      (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) *
        ‖B cb‖) ^ 2 / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3)
    (fun s hs0 hs1 => by rw [le_div_iff₀ ha3, mul_comm]; exact hD2 s hs0 hs1) hτ0 hτ1
  erw [map_sub, map_smul]
  calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 * (Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) *
        (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 /
            sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 * τ ^ 2) :=
        mul_le_mul_of_nonneg_left h ha3.le
    _ = _ := by field_simp

end RetainedSmallField
end CoreLean

end
