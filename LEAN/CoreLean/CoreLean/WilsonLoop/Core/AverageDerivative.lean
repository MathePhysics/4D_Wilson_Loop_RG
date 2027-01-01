module

public import CoreLean.CauchyBanach
public import CoreLean.WilsonLoop.Core.GaugedMoveCovariance
public import CoreLean.WilsonLoop.Core.MovedAverageBond

/-!
# The derivative of the averages along a move

For a configuration `V` of the finest lattice and a form `H` let `m_V(H)(b)` be the derivative at
`σ = 0` of `(1/i) log (Mⁿ(e^{iσH}V)(b) Mⁿ(V)(b)⁻¹)` at a bond `b` of `T^{(n)}`.  Near a gauge field
with small plaquettes this is a linear map of `H` which is bounded by the supremum of `Lⁿ‖H‖` on the two
blocks of the bond, holomorphic in `V`, and Lipschitz continuous in `V` (Core,
`prop:relative-average-order`(i), (iii), (vi), `eq:linear-maps`).  The bounds of the derivatives follow
from the bound of the average of a moved configuration and Cauchy's estimate.

The forms contain the spacing `a₀` of the finest lattice.

## Main definitions

* `CoreLean.WilsonLoop.averageDeriv`: the map `m_V(H)(b)`.

## Main statements

* `CoreLean.WilsonLoop.averageDeriv_gauge`: the covariance.
* `CoreLean.WilsonLoop.exists_averageDeriv_bounds`: the bounds and the holomorphy.

## References

* Core `prop:relative-average-order`, `lem:collar-flow`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages RelativeAverage RetainedGauge RetainedUnit
  AverageHolo PairConcrete Filter Metric

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The derivative of the average along a move** (Core, `lem:collar-flow`): `m_V(H)(b)` at the bond
`b = (μ, y)` of `T^{(n)}`, with `∂_σMⁿ(e^{iσH}V)(b) = i m_V(H)(b) Mⁿ(V)(b)` at `σ = 0`. -/
def averageDeriv (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) (n : ℕ) (μ : Fin 4)
    (y : Site (nn (hS S) S.mT S.k n)) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  (-Complex.I) • (ContinuousLinearMap.mul ℂ (Matrix (Fin N) (Fin N) ℂ)).flip
      (((averaged S V n μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∘L
    fderiv ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
      (averaged S (moveC V H) n μ y : Matrix (Fin N) (Fin N) ℂ)) 0

theorem averageDeriv_apply (S : SeqDom) (V : Config N (SequenceAverages.N0 S)) (n : ℕ) (μ : Fin 4)
    (y : Site (nn (hS S) S.mT S.k n)) (H : Form1 N (SequenceAverages.N0 S)) :
    averageDeriv S V n μ y H = (-Complex.I) • (fderiv ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
      (averaged S (moveC V H) n μ y : Mat)) 0 H * (((averaged S V n μ y)⁻¹ : (Mat)ˣ) : Mat)) :=
  rfl

/-- **The derivative of the average along a curve of moves.** -/
theorem hasDerivAt_averaged_moveC {S : SeqDom} {V : Config N (SequenceAverages.N0 S)} {n : ℕ}
    {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)}
    (h : DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
      (averaged S (moveC V H) n μ y : Mat)) 0)
    {K : ℂ → Form1 N (SequenceAverages.N0 S)} {K' : Form1 N (SequenceAverages.N0 S)} (hK₀ : K 0 = 0)
    (hK : HasDerivAt K K' 0) :
    HasDerivAt (fun σ ↦ (averaged S (moveC V (K σ)) n μ y : Mat))
      ((Complex.I • averageDeriv S V n μ y K') * (averaged S V n μ y : Mat)) 0 := by
  refine (h.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hK hK₀.symm).congr_deriv ?_
  rw [averageDeriv_apply, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, mul_assoc,
    Units.inv_mul, mul_one]

/-- **The covariance of the derivative of the average** (Core, `prop:relative-average-order`(v)):
`m_{V^u}(Ad_uH)(b) = Ad_{u(b_-)} m_V(H)(b)` for every complex gauge transformation `u`. -/
theorem averageDeriv_gauge {S : SeqDom} {V : Config N (SequenceAverages.N0 S)} {n : ℕ} (hn : n ≤ S.k)
    {μ : Fin 4} {y : Site (nn (hS S) S.mT S.k n)}
    (h : DifferentiableAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
      (averaged S (moveC V H) n μ y : Mat)) 0) (u : Site (SequenceAverages.N0 S) → (Mat)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) :
    averageDeriv S (V.gauge u) n μ y (AdF1 u H) =
      Ad (u (SFCov.ups (hS S) S.mT S.k n y)) (averageDeriv S V n μ y H) := by
  obtain ⟨p, hp⟩ : ∃ p : (Mat)ˣ, p = u (SFCov.ups (hS S) S.mT S.k n y) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : (Mat)ˣ, q = u (SFCov.ups (hS S) S.mT S.k n (y + unit _ μ)) := ⟨_, rfl⟩
  have hav (W : Config N (SequenceAverages.N0 S)) :
      averaged S (W.gauge u) n μ y = p * averaged S W n μ y * q⁻¹ := by
    rw [hp, hq]
    exact congrFun (congrFun (SFCov.Mpow_gauge (hS S) S.mT S.k W u n hn) μ) y
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
      ∀ A, Λ A = AdF1 (fun y ↦ (u y)⁻¹) A :=
    ⟨LinearMap.toContinuousLinearMap (SFCov.AdL1 S fun y ↦ (u y)⁻¹), fun _ ↦ rfl⟩
  have hinv (A : Form1 N (SequenceAverages.N0 S)) : AdF1 u (Λ A) = A := by
    rw [hΛ]
    funext ν z
    simp only [AdF1]
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hinv' : Λ (AdF1 u H) = H := by
    rw [hΛ]
    funext ν z
    simp only [AdF1]
    rw [Ad_inv_Ad]
  have hmove (A : Form1 N (SequenceAverages.N0 S)) :
      (averaged S (moveC (V.gauge u) A) n μ y : Mat) =
        (p : Mat) * (averaged S (moveC V (Λ A)) n μ y : Mat) * ((q⁻¹ : (Mat)ˣ) : Mat) := by
    have h₁ := CoreLean.WilsonLoop.DomainSeq.moveC_gauge_smul_adF1 V u (1 : ℂ) (Λ A)
    rw [hinv, one_smul, one_smul] at h₁
    rw [h₁, hav, Units.val_mul, Units.val_mul]
  have hd : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦
      (averaged S (moveC (V.gauge u) A) n μ y : Mat))
      (((ContinuousLinearMap.mul ℂ Mat).flip ((q⁻¹ : (Mat)ˣ) : Mat) ∘L
        ContinuousLinearMap.mul ℂ Mat (p : Mat)) ∘L
          (fderiv ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦
            (averaged S (moveC V A) n μ y : Mat)) 0 ∘L Λ)) 0 := by
    have h₁ : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC V (Λ A)) n μ y : Mat))
        (fderiv ℂ (fun A : Form1 N (SequenceAverages.N0 S) ↦
          (averaged S (moveC V A) n μ y : Mat)) 0 ∘L Λ) 0 :=
      HasFDerivAt.comp (g := fun A : Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC V A) n μ y : Mat)) (f := Λ) 0
        (by rw [map_zero]; exact h.hasFDerivAt) Λ.hasFDerivAt
    refine (((ContinuousLinearMap.mul ℂ Mat).flip ((q⁻¹ : (Mat)ˣ) : Mat) ∘L
      ContinuousLinearMap.mul ℂ Mat (p : Mat)).hasFDerivAt.comp
        (0 : Form1 N (SequenceAverages.N0 S)) h₁).congr_of_eventuallyEq (.of_forall fun A ↦ ?_)
    exact hmove A
  rw [averageDeriv_apply, averageDeriv_apply, hd.fderiv, hav V, ← hp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply', hinv', Ad, mul_inv_rev, inv_inv, Units.val_mul]
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **The bounds and the holomorphy of the derivative of the averages** (Core,
`prop:relative-average-order`(i), (iii), (vi), `eq:linear-maps`).  There are numbers `c > 0` and `C > 0`,
which depend on the block size and `G` only, with the following property.  Let `U` be a gauge field with
`|U(∂p) - 1| ≤ c L^{-2n}` at the plaquettes with corners in a set `Q` which contains the two blocks of the
bond `b = (μ, y)` of `T^{(n)}`, and `V = e^{iA}U` with `Lⁿ‖A‖ ≤ c` on `Q`.  Then the average of `e^{iH}V`
at `b` is holomorphic in `(V, H)` at `H = 0`; `‖m_V(H)(b)‖ ≤ C t` if `Lⁿ‖H‖ ≤ t` on `Q`; and
`‖m_V(H)(b) - m_{V'}(H)(b)‖ ≤ C s t` for `V' = e^{iA'}U` with the same bound of `A'` and with
`Lⁿ‖A - A'‖ ≤ s` on `Q`. -/
theorem exists_averageDeriv_bounds [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ c * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q →
        blockN S n (y + unit _ μ) ⊆ Q →
      (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
          {A : E → Form1 N (SequenceAverages.N0 S)} {H : E → Form1 N (SequenceAverages.N0 S)} {q : E},
        (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A q ρ x‖ ≤ c) →
        AnalyticAt ℂ A q → AnalyticAt ℂ H q →
        AnalyticAt ℂ (fun e ↦ averageDeriv S (moveC U (A e)) n μ y (H e)) q) ∧
      ∀ A : Form1 N (SequenceAverages.N0 S),
        (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c) →
        AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
          (averaged S (moveC (moveC U A) H) n μ y : Matrix (Fin N) (Fin N) ℂ)) 0 ∧
        ∀ (H : Form1 N (SequenceAverages.N0 S)) (t : ℝ), 0 ≤ t →
          (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖H ρ x‖ ≤ t) →
          ‖averageDeriv S (moveC U A) n μ y H‖ ≤ C * t ∧
          ∀ (A' : Form1 N (SequenceAverages.N0 S)) (s : ℝ), 0 ≤ s →
            (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A' ρ x‖ ≤ c) →
            (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x - A' ρ x‖ ≤ s) →
            ‖averageDeriv S (moveC U A) n μ y H - averageDeriv S (moveC U A') n μ y H‖ ≤
              C * s * t := by
  obtain ⟨c₁, hc₁, hgood⟩ := exists_qgood_move (N := N) G hGc h hh
  obtain ⟨c₂, C₂, hc₂, hC₂, hmove⟩ := exists_averaged_move (N := N) G hGc h hh
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = min c₁ c₂ := ⟨_, rfl⟩
  have hc₀p : 0 < c₀ := by rw [hc₀]; positivity
  have h₁ : c₀ ≤ c₁ := hc₀ ▸ min_le_left _ _
  have h₂ : c₀ ≤ c₂ := hc₀ ▸ min_le_right _ _
  refine ⟨c₀ / 2, C₂ + 16 * C₂ / c₀, by positivity, by positivity, ?_⟩
  intro S hSh n hn Q U hU hP μ y hy hy'
  have hP₀ : ∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
      hs ((plaq U μ ν x : Mat) - 1) ≤ c₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ n := fun μ ν x k₁ k₂ k₃ k₄ ↦
    (hP μ ν x k₁ k₂ k₃ k₄).trans (mul_le_mul_of_nonneg_right (by linarith only [hc₀p])
      (by positivity))
  have hLn : 0 < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  -- the chart conditions at a move of size at most `c₀`
  have hQG (A : Form1 N (SequenceAverages.N0 S))
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c₀) :
      SFCov.QGood1 (hS S) S.mT S.k (moveC U A) n μ y :=
    hgood S hSh n hn Q U hU A c₀ c₀ hc₀p.le h₁ hc₀p.le h₁ hP₀ hA μ y hy hy'
  have hsize : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := fun l hl ↦ four_h_le_nn S hl
  -- the average is holomorphic in the two moves
  have hjoint {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {A : E → Form1 N (SequenceAverages.N0 S)} {q : E}
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A q ρ x‖ ≤ c₀)
      (hAan : AnalyticAt ℂ A q) :
      AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC (moveC U (A p.1)) p.2) n μ y : Mat)) (q, 0) := by
    refine SFAnalytic.Mpow_analyticAt_active (h := hS S) (m := S.mT) (k := S.k)
      (fun p : E × Form1 N (SequenceAverages.N0 S) ↦ moveC (moveC U (A p.1)) p.2) (p₀ := (q, 0))
      (fun ν z ↦ ?_) hsize n hn μ y ?_
    · have k₁ : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) ↦
          (moveC U (A p.1) ν z : Mat)) (q, 0) :=
        ((RelativeAverage.moveC_analyticAt U (A q) ν z).comp_of_eq hAan rfl).comp_of_eq
          analyticAt_fst rfl
      have k₂ : AnalyticAt ℂ (fun p : E × Form1 N (SequenceAverages.N0 S) ↦ p.2 ν z) (q, 0) :=
        (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) ↦ Mat) z).comp
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : Fin 4 ↦ Site (SequenceAverages.N0 S) → Mat) ν)).comp
          (ContinuousLinearMap.snd ℂ E (Form1 N (SequenceAverages.N0 S)))).analyticAt _
      simp only [moveC, Units.val_mul, expU_val] at k₁ ⊢
      exact ((NormedSpace.exp_analytic _).comp_of_eq (k₂.fun_const_smul (c := Complex.I))
        rfl).fun_mul k₁
    · simp only [RelativeAverage.moveC_zero]
      exact hQG (A q) hA
  have hsingle (A : Form1 N (SequenceAverages.N0 S))
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c₀) :
      AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC (moveC U A) H) n μ y : Mat)) 0 := by
    have k₁ := hjoint (E := ℂ) (A := fun _ ↦ A) (q := 0) hA analyticAt_const
    have k₂ : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) ↦ ((0 : ℂ), H)) 0 :=
      analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp_of_eq
      (g := fun p : ℂ × Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC (moveC U A) p.2) n μ y : Mat))
      (f := fun H : Form1 N (SequenceAverages.N0 S) ↦ ((0 : ℂ), H)) k₁ k₂ rfl
  -- the derivative is holomorphic in the move
  have hmap {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
      {A H : E → Form1 N (SequenceAverages.N0 S)} {q : E}
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A q ρ x‖ ≤ c₀)
      (hAan : AnalyticAt ℂ A q) (hH : AnalyticAt ℂ H q) :
      AnalyticAt ℂ (fun e ↦ averageDeriv S (moveC U (A e)) n μ y (H e)) q := by
    have k₁ := hjoint hA hAan
    have k₂ := SFAnalytic.analyticAt_partial_fderiv (x₀ := q)
      (fun p : E × Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (moveC (moveC U (A p.1)) p.2) n μ y : Mat)) k₁
    have k₃ : AnalyticAt ℂ (fun e ↦ (averaged S (moveC U (A e)) n μ y : Mat)) q := by
      have k₄ : AnalyticAt ℂ (fun e : E ↦ (e, (0 : Form1 N (SequenceAverages.N0 S)))) q :=
        analyticAt_id.prod analyticAt_const
      have k₅ := AnalyticAt.comp_of_eq
        (g := fun p : E × Form1 N (SequenceAverages.N0 S) ↦
          (averaged S (moveC (moveC U (A p.1)) p.2) n μ y : Mat))
        (f := fun e : E ↦ (e, (0 : Form1 N (SequenceAverages.N0 S)))) k₁ k₄ rfl
      simpa only [Function.comp_def, RelativeAverage.moveC_zero] using k₅
    simp only [averageDeriv_apply]
    exact ((k₂.clm_apply hH).fun_mul (RelativeAverage.inv_analyticAt k₃)).fun_const_smul
  -- the bound of the derivative
  have hbound (A : Form1 N (SequenceAverages.N0 S))
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c₀)
      (H : Form1 N (SequenceAverages.N0 S)) (t : ℝ) (ht : 0 ≤ t)
      (hH : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖H ρ x‖ ≤ t) :
      ‖averageDeriv S (moveC U A) n μ y H‖ ≤ C₂ * t := by
    have hline : HasDerivAt (fun σ : ℂ ↦ σ • H) H 0 :=
      ((hasDerivAt_id (0 : ℂ)).smul_const H).congr_deriv (one_smul ℂ H)
    have k₁ := (hasDerivAt_averaged_moveC (V := moveC U A) (hsingle A hA).differentiableAt
      (K := fun σ : ℂ ↦ σ • H) (zero_smul ℂ H) hline).mul_const
        (((averaged S (moveC U A) n μ y)⁻¹ : (Mat)ˣ) : Mat)
    rw [mul_assoc, Units.mul_inv, mul_one] at k₁
    have k₂ : ‖Complex.I • averageDeriv S (moveC U A) n μ y H‖ ≤ C₂ * t := by
      refine k₁.le_of_lip' (by positivity) ?_
      have k₃ : ∀ᶠ σ : ℂ in 𝓝 0, ‖σ‖ * t ≤ c₂ := by
        have k₄ : ContinuousAt (fun σ : ℂ ↦ ‖σ‖ * t) 0 :=
          continuous_norm.continuousAt.mul continuousAt_const
        refine (k₄.eventually (gt_mem_nhds ?_)).mono fun _ k₅ ↦ k₅.le
        show ‖(0 : ℂ)‖ * t < c₂
        rw [norm_zero, zero_mul]; exact hc₂
      filter_upwards [k₃] with σ hσ
      have k₅ := (hmove S hSh n hn Q U hU A (σ • H) c₀ c₀ (‖σ‖ * t) hc₀p.le h₂ hc₀p.le h₂
        (by positivity) hσ hP₀ hA (fun ρ x hx hx' ↦ by
          rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_left_comm]
          exact mul_le_mul_of_nonneg_left (hH ρ x hx hx') (norm_nonneg σ)) μ y hy hy').1
      simp only [zero_smul, RelativeAverage.moveC_zero, Units.mul_inv, sub_zero]
      rw [Units.val_mul] at k₅
      exact k₅.trans_eq (by ring)
    rwa [norm_smul, Complex.norm_I, one_mul] at k₂
  have hhalf {A : Form1 N (SequenceAverages.N0 S)}
      (hA : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c₀ / 2) :
      ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖A ρ x‖ ≤ c₀ := fun ρ x hx hx' ↦
    (hA ρ x hx hx').trans (by linarith only [hc₀p])
  refine ⟨fun hA hAan hH ↦ hmap (hhalf hA) hAan hH, fun A hA ↦ ⟨hsingle A (hhalf hA),
    fun H t ht hH ↦ ⟨(hbound A (hhalf hA) H t ht hH).trans ?_, fun A' s hs hA' hAA' ↦ ?_⟩⟩⟩
  · have : 0 ≤ 16 * C₂ / c₀ * t := by positivity
    linarith only [this]
  -- the difference: Cauchy's estimate on the disc of the radius `c₀ / (2 s)`
  have hCs : 16 * C₂ / c₀ * s * t ≤ (C₂ + 16 * C₂ / c₀) * s * t := by
    have : 0 ≤ C₂ * s * t := by positivity
    linarith only [this]
  refine le_trans ?_ hCs
  have key (s' : ℝ) (hs' : 0 < s') (hss' : s ≤ s') :
      ‖averageDeriv S (moveC U A) n μ y H - averageDeriv S (moveC U A') n μ y H‖ ≤
        16 * C₂ / c₀ * s' * t := by
    rcases le_or_gt (c₀ / 4) s' with hbig | hsmall
    · refine ((norm_sub_le _ _).trans (add_le_add (hbound A (hhalf hA) H t ht hH)
        (hbound A' (hhalf hA') H t ht hH))).trans ?_
      have k₁ : 4 ≤ 16 / c₀ * s' := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₀p]; linarith only [hbig]
      have k₂ := mul_le_mul_of_nonneg_right k₁ (mul_nonneg hC₂.le ht)
      have k₃ : 16 / c₀ * s' * (C₂ * t) = 16 * C₂ / c₀ * s' * t := by ring
      have k₄ := mul_nonneg hC₂.le ht
      linarith only [k₂, k₃, k₄]
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = c₀ / (2 * s') := ⟨_, rfl⟩
    have hR₂ : 2 ≤ R := by
      rw [hR, le_div_iff₀ (by positivity)]; linarith only [hsmall]
    have hRs : R * s' = c₀ / 2 := by rw [hR]; field_simp
    obtain ⟨F, hF⟩ : ∃ F : ℂ → Mat, F = fun z ↦
      averageDeriv S (moveC U (A' + z • (A - A'))) n μ y H := ⟨_, rfl⟩
    have hsz (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q →
        (S.L : ℝ) ^ n * ‖(A' + z • (A - A')) ρ x‖ ≤ c₀ := fun ρ x hx hx' ↦ by
      have k₁ : ‖(A' + z • (A - A')) ρ x‖ ≤ ‖A' ρ x‖ + ‖z‖ * ‖A ρ x - A' ρ x‖ := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
        exact (norm_add_le _ _).trans_eq (by rw [norm_smul])
      have k₂ : ‖z‖ * ((S.L : ℝ) ^ n * ‖A ρ x - A' ρ x‖) ≤ R * s' :=
        mul_le_mul (mem_ball_zero_iff.1 hz).le ((hAA' ρ x hx hx').trans hss')
          (by positivity) (by linarith only [hR₂])
      have k₃ := mul_le_mul_of_nonneg_left k₁ hLn.le
      have k₄ := hA' ρ x hx hx'
      linarith only [k₂, k₃, k₄, hRs]
    have hd : DifferentiableOn ℂ F (ball 0 R) := fun z hz ↦ by
      rw [hF]
      exact (hmap (A := fun z : ℂ ↦ A' + z • (A - A')) (H := fun _ ↦ H) (q := z) (hsz z hz)
        (analyticAt_const.fun_add (analyticAt_id.smul analyticAt_const))
        analyticAt_const).differentiableAt.differentiableWithinAt
    have hb : ∀ z ∈ ball (0 : ℂ) R, ‖F z‖ ≤ C₂ * t := fun z hz ↦ by
      rw [hF]; exact hbound _ (hsz z hz) H t ht hH
    have k := _root_.CoreLean.CauchyBanach.norm_sub_le_of_ball (R := R) (M := C₂ * t) (by linarith only [hR₂]) hd hb
      (A := (0 : ℂ)) (A' := (1 : ℂ)) (by rw [norm_zero]; linarith only [hR₂])
      (by rw [norm_one]; linarith only [hR₂])
    simp only [hF, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, norm_one, mul_one] at k
    refine k.trans (le_of_eq_of_le (b := 4 * (C₂ / c₀ * s' * t)) ?_ ?_)
    · rw [hR]; field_simp; ring
    · have k₁ : 0 ≤ C₂ / c₀ * s' * t := by positivity
      have k₂ : 16 * C₂ / c₀ * s' * t = 16 * (C₂ / c₀ * s' * t) := by ring
      linarith only [k₁, k₂]
  rcases hs.eq_or_lt with hs₀ | hs₀
  · -- equal moves on `Q`
    subst hs₀
    rw [mul_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hK : 0 ≤ 16 * C₂ / c₀ * t := by positivity
    have k₁ := key (ε / (16 * C₂ / c₀ * t + 1)) (by positivity) (by positivity)
    refine k₁.trans ?_
    have k₂ : 16 * C₂ / c₀ * (ε / (16 * C₂ / c₀ * t + 1)) * t =
        ε * (16 * C₂ / c₀ * t / (16 * C₂ / c₀ * t + 1)) := by ring
    have k₃ : 16 * C₂ / c₀ * t / (16 * C₂ / c₀ * t + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith only
    have k₄ := mul_le_mul_of_nonneg_left k₃ hε.le
    linarith only [k₂, k₄]
  · exact key s hs₀ le_rfl

end CoreLean.WilsonLoop
