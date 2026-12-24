module

public import CoreLean.NearStep7b

@[expose] public section

/-! # `prop:near-pairs`, NP27: the moved field

Proof of `prop:near-pairs`, "The moved field": "Let `𝐀₂ ≔ 𝓗 − 𝐡_τ`, the integral of the derivatives of `𝓗` along the
segment from `τB(0)` to `B''`. By the first two lines of `eq:background-derivative` and `eq:summation`, `a_j‖𝐀₂‖`,
`a_j²‖∇𝐀₂‖`, and `a_j³‖D^*D𝐀₂‖` are at most `16c₁(½, δ₂)B₆(Cα₂ + α₃)` on `□^{∼3}`."

* `diff_le_of_deriv`: the mean-value inequality along a segment, `‖L(φ(V₂)) − L(φ(V₁))‖ ⩽ M` when
  `‖L(Dφ(V₁ + s(V₂ − V₁))(V₂ − V₁))‖ ⩽ M` for `s ∈ [0, 1]` (`norm_image_sub_le_of_norm_deriv_le_segment'`).
* `near_first_bound`: the first derivative of `φ` at a point `V` of the polydisc in the direction `ΠΔ`, at `x` in the
  block of `y`: `a‖·(x)‖ + a²‖∇·(x)‖ ⩽ B₆Σ_c e^{−(δ/2)d(y,c)}‖Δ(c)‖` and `a³‖D^*D·(x)‖ ⩽ the same` (as
  `near_ell_bound`, `near_ell_bound_ds`, with the bounds of the chart at `V`).
* `compare_plaq_abstract`, `compare_current_abstract`: two moves of `id` compared through their expansions at `id`;
  `near_step8`: `e^{ia₀𝓗(B'')}` against `e^{ia₀𝓗(B₁)}` on `□^{∼2}`.
* `diff_le_of_deriv`, `near_first_bound`, `near_diff_bound`, `compare_plaq_abstract`, `compare_current_abstract`,
  `near_step8`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace NearCauchy

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The mean-value inequality along a segment** (see the module documentation). -/
theorem diff_le_of_deriv (φ : E → F) (V₁ V₂ : E)
    (hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → AnalyticAt ℂ φ (V₁ + (s : ℂ) • (V₂ - V₁))) (L : F →L[ℂ] H) {M : ℝ}
    (hM : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ‖L (fderiv ℂ φ (V₁ + (s : ℂ) • (V₂ - V₁)) (V₂ - V₁))‖ ≤ M) :
    ‖L (φ V₂) - L (φ V₁)‖ ≤ M := by
  let ψ : E → F := fun w => φ (V₁ + w)
  have hψ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → DifferentiableAt ℂ ψ ((s : ℂ) • (V₂ - V₁)) := fun s hs0 hs1 =>
    ((hφ s hs0 hs1).differentiableAt).comp _ (differentiableAt_id.const_add V₁)
  have hfd : ∀ s : ℝ, fderiv ℂ ψ ((s : ℂ) • (V₂ - V₁)) = fderiv ℂ φ (V₁ + (s : ℂ) • (V₂ - V₁)) := fun s =>
    fderiv_comp_add_left V₁
  let g : ℝ → H := fun s => L (ψ ((s : ℂ) • (V₂ - V₁)))
  have hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (L (fderiv ℂ φ (V₁ + (t : ℂ) • (V₂ - V₁)) (V₂ - V₁))) t :=
    fun t ht => by
      have h := hasDerivAt_line ψ (V₂ - V₁) t (hψ t ht.1 ht.2)
      rw [hfd t] at h
      exact (L.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t h
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := g)
    (fun t ht => (hg t ht).hasDerivWithinAt) (fun t ht => hM t ht.1 ht.2.le) 1 ⟨zero_le_one, le_rfl⟩
  have g1 : g 1 = L (φ V₂) := by
    simp only [g, ψ, Complex.ofReal_one, one_smul, add_sub_cancel]
  have g0 : g 0 = L (φ V₁) := by
    simp only [g, ψ, Complex.ofReal_zero, zero_smul, add_zero]
  rw [g1, g0, sub_zero, mul_one] at hmvt
  exact hmvt

end NearCauchy

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal StepCubes
  SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **The first derivative of `φ` at a point of the polydisc** (see the module documentation). -/
theorem near_first_bound {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (V Δ : LBond (nearT S Q n k j hj) → Mat) (hVl : ∀ d, V d ∈ G.lieC) (hVn : ‖V‖ ≤ Q.P.C_d * cubeEps S Q)
    (hΔl : ∀ d, Δ d ∈ G.lieC) (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) * ‖evalX x (fderiv ℂ (nearφ c) V (nearPi c Δ))‖ +
        sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
          ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) V (nearPi c Δ))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖ ∧
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) V (nearPi c Δ))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖ := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  rw [← ha]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  have h0 := hAll V hVl hVn
  set Dφ := fderiv ℂ (nearφ c) V with hDφ
  set U0 := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj) with hU0
  let v : LBond (nearT S Q n k j hj) → (LBond (nearT S Q n k j hj) → Mat) := fun cb =>
    Pi.single cb (nearPi c Δ cb)
  have hdec : nearPi c Δ = ∑ cb, v cb := (Finset.univ_sum_single _).symm
  have hvl : ∀ cb d, v cb d ∈ G.lieC := fun cb d => by
    by_cases hd : d = cb
    · subst hd; simp only [v, Pi.single_eq_same]; exact nearPi_mem c Δ hΔl _
    · simp only [v, Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem
  have hvs : ∀ cb, ∀ d ≠ cb, v cb d = 0 := fun cb d hd => by simp only [v, Pi.single_eq_of_ne hd]
  have hweight : ∀ cb, Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val
      (crd (nearT S Q n k j hj) 0 cb.val.2.1)) * ‖v cb‖ ≤ Q.P.B₆ * (Real.exp (-(Q.P.δ / 2) *
        (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) *
          ‖Δ cb‖) := fun cb => by
    have hnv : ‖v cb‖ ≤ ‖Δ cb‖ := by
      simp only [v, Pi.norm_single]; exact nearPi_le c Δ cb
    have hd0 := (nearT S Q n k j hj).dF_nonneg y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
    have hexp : Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) ≤
        Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) := by
      rw [Real.exp_le_exp]
      have hδ := Q.P.δ_pos
      change -Q.P.δ * (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
        ≤ _
      nlinarith only [hd0, hδ]
    have hB6 := Q.P.B₆_nonneg
    calc Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) *
          ‖v cb‖ ≤ Q.P.B₆ * Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
            (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hB6) hnv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hterm : ∀ cb, a * ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (v cb))‖ ≤
      Q.P.B₆ * (Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖) ∧
      a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ ≤
      Q.P.B₆ * (Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖Δ cb‖) := fun cb => by
    have hb := (h0.2.2.2.2 cb (v cb) (hvl cb) (hvs cb) y).1 x hx
    have hb1 : a * ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (v cb))‖ ≤
        Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) *
          ‖v cb‖ := by rw [ha]; exact hb.1
    have hb2 : a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ ≤
        Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) *
          ‖v cb‖ := by
      rw [ha]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (Lattices.sp_pos S.Lpos _).le 3)
        (norm_nonneg _))) hb.2
    exact ⟨hb1.trans (hweight cb), hb2.trans (hweight cb)⟩
  have hD : Dφ (nearPi c Δ) = ∑ cb, Dφ (v cb) := by rw [hdec, map_sum]
  have hs1 : ‖evalX x (Dφ (nearPi c Δ))‖ ≤ ∑ cb, ‖evalX x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (evalX x) hD).trans (map_sum (evalX x) _ _)))).trans (norm_sum_le _ _)
  have hs2 : ‖gradX (aC S) U0 x (Dφ (nearPi c Δ))‖ ≤ ∑ cb, ‖gradX (aC S) U0 x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (gradX (aC S) U0 x) hD).trans (map_sum (gradX (aC S) U0 x) _ _)))).trans
      (norm_sum_le _ _)
  have hs3 : ‖dsX (aC S) U0 x (Dφ (nearPi c Δ))‖ ≤ ∑ cb, ‖dsX (aC S) U0 x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (dsX (aC S) U0 x) hD).trans (map_sum (dsX (aC S) U0 x) _ _)))).trans
      (norm_sum_le _ _)
  rw [Finset.mul_sum]
  constructor
  · calc a * ‖evalX x (Dφ (nearPi c Δ))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (nearPi c Δ))‖
        ≤ a * ∑ cb, ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ∑ cb, ‖gradX (aC S) U0 x (Dφ (v cb))‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hs1 hapos.le)
            (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ = ∑ cb, (a * ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (v cb))‖) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum fun cb _ => (hterm cb).1
  · calc a ^ 3 * ‖dsX (aC S) U0 x (Dφ (nearPi c Δ))‖ ≤ a ^ 3 * ∑ cb, ‖dsX (aC S) U0 x (Dφ (v cb))‖ :=
          mul_le_mul_of_nonneg_left hs3 (by positivity)
      _ = ∑ cb, a ^ 3 * ‖dsX (aC S) U0 x (Dφ (v cb))‖ := by rw [Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum fun cb _ => (hterm cb).2

open Classical in
/-- **The difference of the inner solutions along a segment** (`prop:near-pairs`, "The moved field"): for `B₁`, `B₂` in
`𝔤^c` with `‖B₁‖, ‖B₂‖ ⩽ C_dε`, at `x` in the block of `y`, `a‖·(x)‖`, `a²‖∇·(x)‖`, `a³‖D^*D·(x)‖` of
`φ(ΠB₂) − φ(ΠB₁)` are at most `B₆Σ_c e^{−(δ/2)d(y,c)}‖(B₂ − B₁)(c)‖` (`diff_le_of_deriv`, `near_first_bound`). -/
theorem near_diff_bound {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B₁ B₂ : LBond (nearT S Q n k j hj) → Mat) (h1l : ∀ d, B₁ d ∈ G.lieC) (h2l : ∀ d, B₂ d ∈ G.lieC)
    (h1n : ‖B₁‖ ≤ Q.P.C_d * cubeEps S Q) (h2n : ‖B₂‖ ≤ Q.P.C_d * cubeEps S Q) (y : Bp (nearT S Q n k j hj))
    (x : Site (SequenceAverages.N0 S)) (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
        ‖evalX x (nearφ c (nearPi c B₂) - nearφ c (nearPi c B₁))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - B₁) cb‖ ∧
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (nearφ c (nearPi c B₂) - nearφ c (nearPi c B₁))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - B₁) cb‖ ∧
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
        ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (nearφ c (nearPi c B₂) - nearφ c (nearPi c B₁))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - B₁) cb‖ := by
  obtain ⟨-, hAll⟩ := c.inner
  have hapos := Lattices.sp_pos (k := S.k) S.Lpos ((nearT S Q n k j hj).toDomSeq.sc y.val)
  set M := Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - B₁) cb‖ with hMdef
  have hΔl : ∀ d, (B₂ - B₁) d ∈ G.lieC := fun d => (G.lieCSubmodule hG).sub_mem (h2l d) (h1l d)
  -- the points of the segment
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (∀ d, (B₁ + (s : ℂ) • (B₂ - B₁)) d ∈ G.lieC) ∧
      ‖B₁ + (s : ℂ) • (B₂ - B₁)‖ ≤ Q.P.C_d * cubeEps S Q := fun s hs0 hs1 => by
    refine ⟨fun d => (G.lieCSubmodule hG).add_mem (h1l d) ((G.lieCSubmodule hG).smul_mem _ (hΔl d)), ?_⟩
    have e : B₁ + (s : ℂ) • (B₂ - B₁) = ((1 - s : ℝ) : ℂ) • B₁ + (s : ℂ) • B₂ := by
      rw [smul_sub, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
    rw [e]
    calc ‖((1 - s : ℝ) : ℂ) • B₁ + (s : ℂ) • B₂‖ ≤ (1 - s) * ‖B₁‖ + s * ‖B₂‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * (Q.P.C_d * cubeEps S Q) + s * (Q.P.C_d * cubeEps S Q) := by
          have h1s : 0 ≤ 1 - s := by linarith
          exact add_le_add (mul_le_mul_of_nonneg_left h1n h1s) (mul_le_mul_of_nonneg_left h2n hs0)
      _ = _ := by ring
  have hPis : ∀ s : ℝ, nearPi c B₁ + (s : ℂ) • (nearPi c B₂ - nearPi c B₁) =
      nearPi c (B₁ + (s : ℂ) • (B₂ - B₁)) := fun s => by
    funext cb
    simp only [nearPi, retainedSupportExteriorData, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    split_ifs <;> simp
  have hPid : nearPi c B₂ - nearPi c B₁ = nearPi c (B₂ - B₁) := by
    funext cb
    simp only [nearPi, retainedSupportExteriorData, Pi.sub_apply]
    split_ifs <;> simp
  have hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      AnalyticAt ℂ (nearφ c) (nearPi c B₁ + (s : ℂ) • (nearPi c B₂ - nearPi c B₁)) := fun s hs0 hs1 => by
    rw [hPis s]
    have hl := (hseg s hs0 hs1).1
    exact (hAll _ (nearPi_mem c _ hl) ((norm_nearPi_le c _).trans (hseg s hs0 hs1).2)).1
  have hbound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
          ‖evalX x (fderiv ℂ (nearφ c) (nearPi c B₁ + (s : ℂ) • (nearPi c B₂ - nearPi c B₁))
            (nearPi c B₂ - nearPi c B₁))‖ +
        sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
          ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) (nearPi c B₁ + (s : ℂ) • (nearPi c B₂ - nearPi c B₁))
              (nearPi c B₂ - nearPi c B₁))‖ ≤ M ∧
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
          ‖dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) (nearPi c B₁ + (s : ℂ) • (nearPi c B₂ - nearPi c B₁))
              (nearPi c B₂ - nearPi c B₁))‖ ≤ M := fun s hs0 hs1 => by
    rw [hPis s, hPid]
    have hl := (hseg s hs0 hs1).1
    exact near_first_bound c _ (B₂ - B₁) (nearPi_mem c _ hl) ((norm_nearPi_le c _).trans (hseg s hs0 hs1).2) hΔl
      y x hx
  have e1 := NearCauchy.diff_le_of_deriv (nearφ c) (nearPi c B₁) (nearPi c B₂) hφ (evalX x)
    (M := M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val)) fun s hs0 hs1 => by
      rw [le_div_iff₀ hapos, mul_comm]
      exact le_trans (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hapos.le 2) (norm_nonneg _)))
        (hbound s hs0 hs1).1
  have e2 := NearCauchy.diff_le_of_deriv (nearφ c) (nearPi c B₁) (nearPi c B₂) hφ
    (gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) x)
    (M := M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2) fun s hs0 hs1 => by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact le_trans (le_add_of_nonneg_left (mul_nonneg hapos.le (norm_nonneg _))) (hbound s hs0 hs1).1
  have e3 := NearCauchy.diff_le_of_deriv (nearφ c) (nearPi c B₁) (nearPi c B₂) hφ
    (dsX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) x)
    (M := M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3) fun s hs0 hs1 => by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (hbound s hs0 hs1).2
  rw [← map_sub] at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩
  · calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
          (M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val)) := mul_le_mul_of_nonneg_left e1 hapos.le
      _ = M := by field_simp
  · calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
          (M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = M := by field_simp
  · calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3 *
          (M / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 3) :=
          mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = M := by field_simp

/-- **The plaquettes of two moves of `id`** compared through their expansions at `id` (`prop:near-pairs`, "The moved
field"): if `a_j‖𝐗‖ ⩽ M_X`, `a_j‖𝐘‖ ⩽ M_Y` and `a_j²‖∇_id(𝐗 − 𝐘)‖ ⩽ D` at the points of `R`, with `4a₀M_X, 4a₀M_Y ⩽ a_j`,
then at a plaquette with its corners in `R`
`|e^{ia₀𝐗}(∂p) − id| ⩽ |e^{ia₀𝐘}(∂p) − id| + 2(a₀/a_j)²D + (4a₀M_X/a_j)² + (4a₀M_Y/a_j)²`
(`plaq_move_one_expansion`, `norm_plaqLin_le_grad`). -/
theorem compare_plaq_abstract {m : ℕ} [NeZero m] {a₀ aj : ℝ} (ha₀ : 0 < a₀) (haj : 0 < aj) (X Y : Form1 N m)
    (R : Set (Site m)) {MX MY D : ℝ} (hX : ∀ z ∈ R, aj * ‖evalX z X‖ ≤ MX) (hY : ∀ z ∈ R, aj * ‖evalX z Y‖ ≤ MY)
    (hD : ∀ z ∈ R, aj ^ 2 * ‖gradX ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) z (X - Y)‖ ≤ D)
    (hsX : 4 * a₀ * MX ≤ aj) (hsY : 4 * a₀ * MY ≤ aj) (μ ν : Fin 4) (x : Site m) (hp : PlaqIn R μ ν x) :
    hs ((plaq (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • X)) μ ν x : Mat) - 1) ≤
      hs ((plaq (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • Y)) μ ν x : Mat) - 1) +
        2 * (a₀ / aj) ^ 2 * D + (4 * a₀ * MX / aj) ^ 2 + (4 * a₀ * MY / aj) ^ 2 := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set a : ℂ := ((a₀ : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hna : ‖a‖ = a₀ := by rw [hadef, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  obtain ⟨hx, hxμ, hxν, hxμν⟩ := hp
  -- the remainder of the expansion of a move whose values are bounded at the points of `R`
  have hexp : ∀ (Z : Form1 N m) (MZ : ℝ), (∀ z ∈ R, aj * ‖evalX z Z‖ ≤ MZ) → 4 * a₀ * MZ ≤ aj →
      ‖((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Z)) μ ν x : Mat) - 1) - plaqLin a Z μ ν x‖ ≤
        (4 * a₀ * MZ / aj) ^ 2 := fun Z MZ hZ hsZ => by
    have hv : ∀ κ z, z ∈ R → ‖Z κ z‖ ≤ MZ / aj := fun κ z hz => by
      rw [le_div_iff₀ haj, mul_comm]
      exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX z Z) κ) haj.le).trans (hZ z hz)
    have hsum : ‖a‖ * (‖Z μ x‖ + ‖Z ν (x + unit m μ)‖ + ‖Z μ (x + unit m ν)‖ + ‖Z ν x‖) ≤ 4 * a₀ * MZ / aj := by
      rw [hna]
      have := add_le_add (add_le_add (add_le_add (hv μ x hx) (hv ν _ hxμ)) (hv μ _ hxν)) (hv ν x hx)
      calc a₀ * (‖Z μ x‖ + ‖Z ν (x + unit m μ)‖ + ‖Z μ (x + unit m ν)‖ + ‖Z ν x‖)
          ≤ a₀ * (MZ / aj + MZ / aj + MZ / aj + MZ / aj) := mul_le_mul_of_nonneg_left this ha₀.le
        _ = 4 * a₀ * MZ / aj := by ring
    have hle1 : 4 * a₀ * MZ / aj ≤ 1 := by rw [div_le_one haj]; exact hsZ
    have h0 : 0 ≤ ‖a‖ * (‖Z μ x‖ + ‖Z ν (x + unit m μ)‖ + ‖Z μ (x + unit m ν)‖ + ‖Z ν x‖) := by positivity
    exact (plaq_move_one_expansion a Z μ ν x (hsum.trans hle1)).trans (pow_le_pow_left₀ h0 hsum 2)
  -- the linear part of the difference
  have hlin : plaqLin a X μ ν x = plaqLin a (X - Y) μ ν x + plaqLin a Y μ ν x := by
    have := plaqLin_add_smul a (X - Y) Y 1 μ ν x
    rw [one_smul, one_smul, sub_add_cancel] at this
    exact this
  have hLd : ‖plaqLin a (X - Y) μ ν x‖ ≤ 2 * (a₀ / aj) ^ 2 * D := by
    refine (norm_plaqLin_le_grad ha (X - Y) μ ν x).trans ?_
    rw [hna]
    have := hD x hx
    have e : 2 * (a₀ / aj) ^ 2 * D = 2 * a₀ ^ 2 * (D / aj ^ 2) := by field_simp
    rw [e]
    gcongr
    rw [le_div_iff₀ (by positivity), mul_comm]; exact this
  obtain ⟨EX, hEX⟩ : ∃ E, E = ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • X)) μ ν x : Mat) - 1) -
      plaqLin a X μ ν x := ⟨_, rfl⟩
  obtain ⟨EY, hEY⟩ : ∃ E, E = ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Y)) μ ν x : Mat) - 1) -
      plaqLin a Y μ ν x := ⟨_, rfl⟩
  have hdec : ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • X)) μ ν x : Mat) - 1) =
      (((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Y)) μ ν x : Mat) - 1) - EY) + plaqLin a (X - Y) μ ν x +
        EX := by
    rw [hEX, hEY, hlin]; abel
  have b1 : hs EX ≤ (4 * a₀ * MX / aj) ^ 2 := by rw [hEX]; exact (hs_le_opNorm hN _).trans (hexp X MX hX hsX)
  have b2 : hs EY ≤ (4 * a₀ * MY / aj) ^ 2 := by rw [hEY]; exact (hs_le_opNorm hN _).trans (hexp Y MY hY hsY)
  have b3 := (hs_le_opNorm hN (plaqLin a (X - Y) μ ν x)).trans hLd
  rw [hdec]
  have t1 := hs_add_le ((((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Y)) μ ν x : Mat) - 1) - EY) +
    plaqLin a (X - Y) μ ν x) EX
  have t2 := hs_add_le (((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Y)) μ ν x : Mat) - 1) - EY)
    (plaqLin a (X - Y) μ ν x)
  have t3 := RegularAverages.hs_sub_le' ((plaq (AverageHolo.moveC RelativeAverage.oneC (a • Y)) μ ν x : Mat) - 1) EY
  linarith only [t1, t2, t3, b1, b2, b3]

/-- **The currents of two moves of `id`** compared through `J(e^{ia₀𝐗}) = D^*D𝐗 + 𝐅(id, 𝐗)`
(`current_remainder` for `𝐗` and for `𝐘`): `a_j³‖J(e^{ia₀𝐗})(b)‖ ⩽ a_j³‖J(e^{ia₀𝐘})(b)‖ + D + 2a_j³𝐅₀` when
`a_j³‖(D^*D(𝐗 − 𝐘))(b)‖ ⩽ D` and `𝐅₀ = 512N((M₀ + a₀M₁)M₁ + M₀³)` bounds both remainders. -/
theorem compare_current_abstract {m : ℕ} [NeZero m] (hG : G.LieInput) {a₀ aj : ℝ} (ha₀ : 0 < a₀) (haj : 0 < aj)
    (X Y : Form1 N m) (μ : Fin 4) (x : Site m) {M₀ M₁ D : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hsm : a₀ * M₀ ≤ 1 / (48 * Real.sqrt N))
    (hlie : ∀ Z ∈ ({X, Y} : Set (Form1 N m)), ∀ κ z, Z κ z ∈ G.lieC)
    (hAm : ∀ Z ∈ ({X, Y} : Set (Form1 N m)), ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)),
      ‖Z ν y‖ ≤ M₀ ∧ ‖Z μ y‖ ≤ M₀ ∧ ‖Z μ (y + unit m ν)‖ ≤ M₀ ∧ ‖Z ν (y + unit m μ)‖ ≤ M₀)
    (hDm : ∀ Z ∈ ({X, Y} : Set (Form1 N m)), ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)),
      ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) ν (Z μ) y‖ ≤ M₁ ∧
        ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) μ (Z ν) y‖ ≤ M₁)
    (hDν : ∀ Z ∈ ({X, Y} : Set (Form1 N m)), ∀ ν, ν ≠ μ →
      ‖Dfw ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) ν (Z ν) (x - unit m ν)‖ ≤ M₁)
    (hds : aj ^ 3 * ‖Ds2 ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m)
      (D1 ((a₀ : ℝ) : ℂ) (RelativeAverage.oneC : Config N m) (X - Y)) μ x‖ ≤ D) :
    aj ^ 3 * ‖current ((a₀ : ℝ) : ℂ) hG (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • X)) μ x‖ ≤
      aj ^ 3 * ‖current ((a₀ : ℝ) : ℂ) hG (AverageHolo.moveC RelativeAverage.oneC (((a₀ : ℝ) : ℂ) • Y)) μ x‖ +
        D + 2 * (aj ^ 3 * (512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3))) := by
  set a : ℂ := ((a₀ : ℝ) : ℂ) with hadef
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr ha₀.ne'
  have hna : ‖a‖ = a₀ := by rw [hadef, Complex.norm_real, Real.norm_of_nonneg ha₀.le]
  set U1 : Config N m := RelativeAverage.oneC with hU1
  have hU1c : ∀ κ z, U1 κ z ∈ G.complexified := fun _ _ => G.complexified.one_mem
  have hplaq1 : ∀ ν y, plaq U1 ν μ y = 1 := fun ν y => LevelsBridge.plaq_oneC ν μ y
  have hJ1 : current a hG U1 μ x = 0 :=
    WilsonLoop.current_apply_eq_zero_of_six a hG fun ν _ => ⟨hplaq1 ν x, hplaq1 ν _⟩
  have hAd1 : ∀ Z : Mat, ‖Ad (1 : GLN) Z‖ ≤ 2 * ‖Z‖ := fun Z => by
    rw [Ad_one]; linarith [norm_nonneg Z]
  have hrem : ∀ Z ∈ ({X, Y} : Set (Form1 N m)),
      ‖current a hG (AverageHolo.moveC U1 (a • Z)) μ x - Ds2 a U1 (D1 a U1 Z) μ x‖ ≤
        512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := fun Z hZ => by
    have hP : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit m ν} : Finset (Site m)), hs (((plaq U1 ν μ y : GLN) : Mat) - 1) ≤ 0 :=
      fun ν _ y _ => by rw [hplaq1, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    have h0 : (0 : ℝ) ≤ 1 / (48 * Real.sqrt N) := by positivity
    have R := current_remainder a hG ha U1 hU1c Z (hlie Z hZ) μ x hM₀ hM₁ h0 (by rw [hna]; exact hsm)
      hP (hAm Z hZ) (fun ν _ y _ Z' => ⟨hAd1 Z', hAd1 Z'⟩) (fun ν _ Z' => by
        have e : U1.val ⟨x, ν, false⟩ = 1 := by simp [Config.val, hU1, RelativeAverage.oneC]
        rw [e]; exact hAd1 Z')
      (hDm Z hZ) (hDν Z hZ)
    rw [expMul_oneC, hJ1, sub_zero, hna, mul_zero, add_zero] at R
    exact R
  have hlin : Ds2 a U1 (D1 a U1 X) μ x = Ds2 a U1 (D1 a U1 (X - Y)) μ x + Ds2 a U1 (D1 a U1 Y) μ x := by
    have := congrFun (map_sub (dsX a U1 x) X Y) μ
    simp only [dsX_apply, Pi.sub_apply] at this
    rw [this]; abel
  obtain ⟨FX, hFX⟩ : ∃ F, F = current a hG (AverageHolo.moveC U1 (a • X)) μ x - Ds2 a U1 (D1 a U1 X) μ x :=
    ⟨_, rfl⟩
  obtain ⟨FY, hFY⟩ : ∃ F, F = current a hG (AverageHolo.moveC U1 (a • Y)) μ x - Ds2 a U1 (D1 a U1 Y) μ x :=
    ⟨_, rfl⟩
  have hdec : current a hG (AverageHolo.moveC U1 (a • X)) μ x =
      (current a hG (AverageHolo.moveC U1 (a • Y)) μ x - FY) + Ds2 a U1 (D1 a U1 (X - Y)) μ x + FX := by
    rw [hFX, hFY, hlin]; abel
  have b1 : ‖FX‖ ≤ 512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := by rw [hFX]; exact hrem X (by simp)
  have b2 : ‖FY‖ ≤ 512 * N * ((M₀ + a₀ * M₁) * M₁ + M₀ ^ 3) := by rw [hFY]; exact hrem Y (by simp)
  have ha3 : 0 < aj ^ 3 := by positivity
  have hn : ‖current a hG (AverageHolo.moveC U1 (a • X)) μ x‖ ≤
      ‖current a hG (AverageHolo.moveC U1 (a • Y)) μ x‖ + ‖FY‖ + ‖Ds2 a U1 (D1 a U1 (X - Y)) μ x‖ + ‖FX‖ := by
    rw [hdec]
    have t1 := norm_add_le ((current a hG (AverageHolo.moveC U1 (a • Y)) μ x - FY) +
      Ds2 a U1 (D1 a U1 (X - Y)) μ x) FX
    have t2 := norm_add_le (current a hG (AverageHolo.moveC U1 (a • Y)) μ x - FY) (Ds2 a U1 (D1 a U1 (X - Y)) μ x)
    have t3 := norm_sub_le (current a hG (AverageHolo.moveC U1 (a • Y)) μ x) FY
    linarith only [t1, t2, t3]
  have hm := mul_le_mul_of_nonneg_left hn ha3.le
  rw [mul_add, mul_add, mul_add] at hm
  have c1 := mul_le_mul_of_nonneg_left b1 ha3.le
  have c2 := mul_le_mul_of_nonneg_left b2 ha3.le
  linarith only [hm, c1, c2, hds]

/-- **Step 8: `e^{ia₀𝓗(B'')}` against `e^{ia₀𝓗(B₁)}` on `□^{∼2}`** (`prop:near-pairs`, "The moved field"): for `B₁`,
`B''` in `𝔤^c` in the polydisc, with `a_j‖φ(ΠB₁)‖ ⩽ M₁'` and `a_j²‖∇φ(ΠB₁)‖ ⩽ M₁'` at the points of `□^{∼2}`, and
`Σ_c e^{−(δ/2)d(y,c)}‖(B'' − B₁)(c)‖ ⩽ S_D` at the points `y` of `□^{∼3}`, with `D = B₆S_D`:
`|e^{ia₀𝓗(B'')}(∂p) − id| ⩽ |e^{ia₀𝓗(B₁)}(∂p) − id| + 2(a₀/a_j)²D + (4a₀(M₁' + D)/a_j)² + (4a₀M₁'/a_j)²` at the
plaquettes of `□^{∼2}`, and `a_j³‖J(e^{ia₀𝓗(B'')})‖ ⩽ a_j³‖J(e^{ia₀𝓗(B₁)})‖ + D + 2a_j³𝐅₀` at the bonds whose six
plaquettes lie in `□^{∼2}`, `𝐅₀` with `M₀ = (M₁' + D)/a_j`, `M₁ = (M₁' + D)/a_j²` (`compare_plaq_abstract`,
`compare_current_abstract`, `near_diff_bound`, `near_geom`, `nearE_eq_moveφ`). -/
theorem near_step8 {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR₁₂ : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k} (hjn : j ≤ n) (c : NearChart S Q n k j hj)
    (B₁ B₂ : LBond (nearT S Q n k j hj) → Mat) (h1l : ∀ d, B₁ d ∈ G.lieC) (h2l : ∀ d, B₂ d ∈ G.lieC)
    (h1n : ‖B₁‖ ≤ Q.P.C_d * cubeEps S Q) (h2n : ‖B₂‖ ≤ Q.P.C_d * cubeEps S Q) {M₁' SD : ℝ} (hM₁' : 0 ≤ M₁')
    (hSD : 0 ≤ SD)
    (hY : ∀ z, S.ef z ∈ cube2 S n k → sp S.L S.k j * ‖evalX z (nearφ c (nearPi c B₁))‖ ≤ M₁' ∧
      sp S.L S.k j ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z
        (nearφ c (nearPi c B₁))‖ ≤ M₁')
    (hSig : ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖(B₂ - B₁) cb‖ ≤ SD)
    (hsmall : 4 * a0 S * (M₁' + Q.P.B₆ * SD) ≤ sp S.L S.k j)
    (hsm2 : a0 S * ((M₁' + Q.P.B₆ * SD) / sp S.L S.k j) ≤ 1 / (48 * Real.sqrt N)) :
    (∀ μ ν x, PlaqIn (fineSet S (cube2 S n k)) μ ν x →
      hs ((plaq (nearE (S := S) c B₂) μ ν x : Mat) - 1) ≤ hs ((plaq (nearE (S := S) c B₁) μ ν x : Mat) - 1) +
        2 * (a0 S / sp S.L S.k j) ^ 2 * (Q.P.B₆ * SD) + (4 * a0 S * (M₁' + Q.P.B₆ * SD) / sp S.L S.k j) ^ 2 +
          (4 * a0 S * M₁' / sp S.L S.k j) ^ 2) ∧
    (∀ μ x, SupportCont.Six (PlaqIn (fineSet S (cube2 S n k))) μ x →
      sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₂) μ x‖ ≤
        sp S.L S.k j ^ 3 * ‖current (aC S) hG (nearE (S := S) c B₁) μ x‖ + Q.P.B₆ * SD +
          2 * (sp S.L S.k j ^ 3 * (512 * N * ((((M₁' + Q.P.B₆ * SD) / sp S.L S.k j) +
            a0 S * ((M₁' + Q.P.B₆ * SD) / sp S.L S.k j ^ 2)) * ((M₁' + Q.P.B₆ * SD) / sp S.L S.k j ^ 2) +
              ((M₁' + Q.P.B₆ * SD) / sp S.L S.k j) ^ 3)))) := by
  set aj := sp S.L S.k j with hajdef
  have haj : 0 < aj := Lattices.sp_pos S.Lpos j
  have ha0 := a0_pos S
  set D := Q.P.B₆ * SD with hDdef
  have hD0 : 0 ≤ D := mul_nonneg Q.P.B₆_nonneg hSD
  set X := nearφ c (nearPi c B₂) with hXdef
  set Y := nearφ c (nearPi c B₁) with hYdef
  set R := fineSet S (cube2 S n k) with hRdef
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  -- the bounds of `X − Y` at the points of `□^{∼2}` and of their neighbours
  have hdiff : ∀ z, z ∈ R → aj * ‖evalX z (X - Y)‖ ≤ D ∧
      aj ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z (X - Y)‖ ≤ D ∧
      aj ^ 3 * ‖dsX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z (X - Y)‖ ≤ D := fun z hz => by
    obtain ⟨hb3, -, hsc⟩ := near_geom S Q hn k hM hj hjn z z hz (by rw [dist_self]; positivity)
    let y : Bp (nearT S Q n k j hj) := ⟨bc (nearT S Q n k j hj).toDomSeq z, SFBounds.bc_mem_detB (nearT S Q n k j hj) z⟩
    have h := near_diff_bound c B₁ B₂ h1l h2l h1n h2n y z rfl
    have hscy : (nearT S Q n k j hj).toDomSeq.sc y.val = j := hsc
    rw [hscy, hone] at h
    have hS := mul_le_mul_of_nonneg_left (hSig y hb3) Q.P.B₆_nonneg
    exact ⟨h.1.trans hS, h.2.1.trans hS, h.2.2.trans hS⟩
  have hXv : ∀ z, z ∈ R → aj * ‖evalX z X‖ ≤ M₁' + D ∧
      aj ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z X‖ ≤ M₁' + D := fun z hz => by
    obtain ⟨d1, d2, -⟩ := hdiff z hz
    obtain ⟨y1, y2⟩ := hY z hz
    have eX : X = (X - Y) + Y := by abel
    constructor
    · calc aj * ‖evalX z X‖ = aj * ‖evalX z (X - Y) + evalX z Y‖ := by rw [← map_add, ← eX]
        _ ≤ aj * ‖evalX z (X - Y)‖ + aj * ‖evalX z Y‖ := by rw [← mul_add]; gcongr; exact norm_add_le _ _
        _ ≤ M₁' + D := by linarith only [d1, y1]
    · calc aj ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z X‖ =
            aj ^ 2 * ‖gradX (aC S) RelativeAverage.oneC z (X - Y) + gradX (aC S) RelativeAverage.oneC z Y‖ := by
            rw [← map_add, ← eX]
        _ ≤ aj ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z (X - Y)‖ +
            aj ^ 2 * ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z Y‖ := by
            rw [← mul_add]; gcongr; exact norm_add_le _ _
        _ ≤ M₁' + D := by linarith only [d2, y2]
  -- `e^{ia₀𝓗(B)} = e^{ia₀φ(ΠB)}` on the bonds of `□^{∼4}`
  have h24 : ∀ z, z ∈ R → S.ef z ∈ cube4 S n k := fun z hz =>
    tildeIter_mono S _ (stepCube S n k) (by norm_num : 2 ≤ 4) hz
  have hagree : ∀ (B : LBond (nearT S Q n k j hj) → Mat), ∀ κ z, z ∈ R → z + unit _ κ ∈ R →
      nearE (S := S) c B κ z = AverageHolo.moveC RelativeAverage.oneC ((aC S) • nearφ c (nearPi c B)) κ z :=
    fun B κ z hz hz' => nearE_eq_moveφ Q hM hR₁₂ hn k c B κ z (h24 z hz) (h24 _ hz')
  have hplaqE : ∀ (E E' : Config N (SequenceAverages.N0 S)) μ ν x, PlaqIn R μ ν x →
      (∀ κ z, z ∈ R → z + unit _ κ ∈ R → E κ z = E' κ z) → plaq E μ ν x = plaq E' μ ν x := by
    intro E E' μ ν x ⟨h0, h1, h2, h3⟩ hEE
    have h3' : x + unit _ ν + unit _ μ ∈ R := by rwa [add_right_comm]
    rw [plaq_eq, plaq_eq, hEE μ x h0 h1, hEE ν _ h1 h3, hEE μ _ h2 h3', hEE ν x h0 h2]
  refine ⟨fun μ ν x hp => ?_, fun μ x h6 => ?_⟩
  · rw [hplaqE _ _ μ ν x hp (hagree B₂), hplaqE _ _ μ ν x hp (hagree B₁)]
    exact compare_plaq_abstract ha0 haj X Y R (fun z hz => (hXv z hz).1) (fun z hz => (hY z hz).1)
      (fun z hz => (hdiff z hz).2.1) hsmall (le_trans (by nlinarith only [hD0, ha0]) hsmall) μ ν x hp
  · have hBA : ∀ (B : LBond (nearT S Q n k j hj) → Mat), SupportCont.Six (SupportCont.BondsAgree
        (nearE (S := S) c B) (AverageHolo.moveC RelativeAverage.oneC ((aC S) • nearφ c (nearPi c B)))) μ x :=
      fun B ν hν => by
        have hpq : ∀ y, PlaqIn R ν μ y → SupportCont.BondsAgree (nearE (S := S) c B)
            (AverageHolo.moveC RelativeAverage.oneC ((aC S) • nearφ c (nearPi c B))) ν μ y :=
          fun y ⟨h0, h1, h2, h3⟩ => by
            have h3' : y + unit _ μ + unit _ ν ∈ R := by rwa [add_right_comm]
            exact ⟨hagree B ν y h0 h1, hagree B μ _ h1 h3, hagree B ν _ h2 h3', hagree B μ y h0 h2⟩
        exact ⟨hpq x (h6 ν hν).1, hpq _ (h6 ν hν).2⟩
    rw [SupportCont.current_local (aC S) hG _ _ μ x (hBA B₂), SupportCont.current_local (aC S) hG _ _ μ x (hBA B₁)]
    have hmem : ∀ ν, ν ≠ μ → ∀ y ∈ ({x, x - unit _ ν} : Finset (Site (SequenceAverages.N0 S))),
        y ∈ R ∧ y + unit _ ν ∈ R ∧ y + unit _ μ ∈ R := fun ν hν y hy => by
      obtain ⟨⟨a1, a2, a3, -⟩, ⟨b1, b2, b3, -⟩⟩ := h6 ν hν
      rcases Finset.mem_insert.1 hy with rfl | hy'
      · exact ⟨a1, a2, a3⟩
      · rw [Finset.mem_singleton] at hy'
        subst hy'
        exact ⟨b1, b2, b3⟩
    -- the value and gradient bounds of `X` and `Y`
    have hval : ∀ Z ∈ ({X, Y} : Set (Form1 N (SequenceAverages.N0 S))), ∀ κ z, z ∈ R →
        ‖Z κ z‖ ≤ (M₁' + D) / aj := fun Z hZ κ z hz => by
      rw [le_div_iff₀ haj, mul_comm]
      rcases hZ with hZ | hZ
      · rw [hZ]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX z X) κ) haj.le).trans (hXv z hz).1
      · rw [Set.mem_singleton_iff] at hZ; rw [hZ]
        exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (evalX z Y) κ) haj.le).trans
          ((hY z hz).1.trans (by linarith only [hD0]))
    have hgrad : ∀ Z ∈ ({X, Y} : Set (Form1 N (SequenceAverages.N0 S))), ∀ z, z ∈ R → ∀ i ι,
        ‖Dfw (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) i (Z ι) z‖ ≤ (M₁' + D) / aj ^ 2 :=
      fun Z hZ z hz i ι => by
        rw [le_div_iff₀ (by positivity), mul_comm]
        have hc : ‖Dfw (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) i (Z ι) z‖ ≤
            ‖gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z Z‖ :=
          norm_le_pi_norm (gradX (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) z Z) (i, ι)
        rcases hZ with hZ | hZ
        · rw [hZ] at hc ⊢
          exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans (hXv z hz).2
        · rw [Set.mem_singleton_iff] at hZ; rw [hZ] at hc ⊢
          exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans ((hY z hz).2.trans (by linarith only [hD0]))
    have hlie : ∀ Z ∈ ({X, Y} : Set (Form1 N (SequenceAverages.N0 S))), ∀ κ z, Z κ z ∈ G.lieC := by
      obtain ⟨-, hAll⟩ := c.inner
      have hl : ∀ (B : LBond (nearT S Q n k j hj) → Mat), (∀ d, B d ∈ G.lieC) → ‖B‖ ≤ Q.P.C_d * cubeEps S Q →
          ∀ κ z, nearφ c (nearPi c B) κ z ∈ G.lieC := fun B hBl hBn κ z => by
        obtain ⟨-, hP, -⟩ := hAll _ (nearPi_mem c B hBl) ((norm_nearPi_le c B).trans hBn)
        have e := congrFun (congrFun hP κ) z
        have hm := QLieC.piF1_mem hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' nearΩ S Q n k j hj)
          (nearφ (S := S) c (nearPi c B)) κ z
        exact (congrArg (fun W => W ∈ G.lieC) e).mp hm
      intro Z hZ κ z
      rcases hZ with hZ | hZ
      · rw [hZ]; exact hl B₂ h2l h2n κ z
      · rw [Set.mem_singleton_iff] at hZ; rw [hZ]
        exact hl B₁ h1l h1n κ z
    obtain ⟨ν₀, hν₀⟩ : ∃ ν : Fin 4, ν ≠ μ := by
      by_cases h0 : μ = 0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, fun e => h0 e.symm⟩
    have hx : x ∈ R := (hmem ν₀ hν₀ x (by simp)).1
    have hds : aj ^ 3 * ‖Ds2 (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S))
        (D1 (aC S) (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) (X - Y)) μ x‖ ≤ D :=
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ μ) (by positivity)).trans (hdiff x hx).2.2
    have hM0 : 0 ≤ (M₁' + D) / aj := by positivity
    have hM1 : 0 ≤ (M₁' + D) / aj ^ 2 := by positivity
    exact compare_current_abstract hG ha0 haj X Y μ x hM0 hM1 hsm2 hlie
      (fun Z hZ ν hν y hy => by
        obtain ⟨hy0, hyν, hyμ⟩ := hmem ν hν y hy
        exact ⟨hval Z hZ ν y hy0, hval Z hZ μ y hy0, hval Z hZ μ _ hyν, hval Z hZ ν _ hyμ⟩)
      (fun Z hZ ν hν y hy => by
        obtain ⟨hy0, -, -⟩ := hmem ν hν y hy
        exact ⟨hgrad Z hZ y hy0 ν μ, hgrad Z hZ y hy0 μ ν⟩)
      (fun Z hZ ν hν => hgrad Z hZ _ (hmem ν hν _ (by simp)).1 ν ν) hds

end RetainedSmallField
end CoreLean

end
