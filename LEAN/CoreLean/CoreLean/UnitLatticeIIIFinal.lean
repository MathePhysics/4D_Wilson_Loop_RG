module

public import CoreLean.UnitLatticeIIIPos

@[expose] public section

/-! # `thm:unit-lattice`(iii), Analyticity

BALABAN_CORE.tex, l. 7868 and l. 7923–7927. The kernel `Γ(A', 𝐉)` of `C^*Δ^{(n)}C` on the functions on `𝖻^*(Λ)` at
the pairs of (iii), with `V^{(n)} = Mⁿ(e^{ia₀A'}U)`, has holomorphic entries (`pair_entry_analytic`), entries bounded
by `κ_Ce^{−θ|b_i − b_j|_∞}` (`pair_entry_bound`), and is coercive (`pair_coercive`); hence it is invertible with an
inverse of exponential decay (`GamO_inv_decay`, the argument of `covU_decay` with the complex coercivity), and the
inverse is holomorphic, its entries being those of `det⁻¹ adj` (`inv_entry_analyticAt`). This is
`UnitLatticeIIIStatement` (`unit_lattice_iii`). -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge AxialReference

variable {N : ℕ}

/-! ### The inverse of a matrix with holomorphic entries -/

section InverseHolo

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a matrix with holomorphic entries is holomorphic (the Leibniz formula). -/
lemma det_analyticAt {M : E → Matrix ι ι ℂ} {p : E} (hM : ∀ i j, AnalyticAt ℂ (fun q => M q i j) p) :
    AnalyticAt ℂ (fun q => (M q).det) p := by
  have h1 := Finset.analyticAt_sum (𝕜 := ℂ) (Finset.univ : Finset (Equiv.Perm ι))
    (f := fun σ q => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M q (σ i) i)
    (fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hM _ _))
  refine h1.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Finset.sum_apply]
  rw [Matrix.det_apply']

/-- **The entries of the inverse of an invertible matrix with holomorphic entries are holomorphic**: they are those
of `det⁻¹ adj`, the determinant being non-zero at the point and the adjugate a determinant of a matrix with
holomorphic or constant entries. -/
lemma inv_entry_analyticAt {M : E → Matrix ι ι ℂ} {p : E} (hM : ∀ i j, AnalyticAt ℂ (fun q => M q i j) p)
    (hU : IsUnit (M p)) (i j : ι) : AnalyticAt ℂ (fun q => (M q)⁻¹ i j) p := by
  have hdet : (M p).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 hU).ne_zero
  have hadj : AnalyticAt ℂ (fun q => (M q).adjugate i j) p := by
    have h := det_analyticAt (M := fun q => (M q).updateRow j (Pi.single i 1)) (p := p) (fun k l => by
      simp only [Matrix.updateRow_apply]
      split_ifs
      · exact analyticAt_const
      · exact hM k l)
    exact h.congr (Filter.Eventually.of_forall fun q => (Matrix.adjugate_apply (M q) i j).symm)
  have h := ((det_analyticAt hM).inv hdet).mul hadj
  refine h.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Pi.mul_apply, Pi.inv_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

end InverseHolo

/-! ### The decay of the inverse on the coordinates of the step -/

/-- **The decay of the inverse of a coercive matrix on `𝖻^*(Λ)` with decaying entries** (`covU_decay` for the
coordinates `IdxO` read from the step and a complex coercive matrix): the same application of
`matrix_inverse_decay_C`, with the count `sum_exp_IdxO_le`. -/
theorem GamO_inv_decay [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) (hn : n ≤ S.k)
    (Λ : Set (Tor (ellT S.L S.mT))) (Γ : Matrix (IdxO hG S n Λ) (IdxO hG S n Λ) ℂ)
    {γ κ θ : ℝ} (hγ : 0 < γ) (hκ : 0 < κ) (hθ : 0 < θ)
    (hcoer : ∀ μ : L2 (IdxO hG S n Λ) ℂ, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC Γ) μ)))
    (hent : ∀ i j, ‖Γ i j‖ ≤ κ * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2))) :
    IsUnit Γ ∧ ∀ i j, ‖Γ⁻¹ i j‖ ≤ 2 / γ * Real.exp (-(min (θ / 2) (γ * θ / (6 * κ *
      (4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1))) * Blocks.dinf i.1.1.2 j.1.1.2)) := by
  classical
  set a : ℝ := sp S.L S.k n with ha
  have ha0 : 0 < a := Lattices.sp_pos S.Lpos n
  set K : ℝ := 4 * Module.finrank ℝ (HS hG) * (2 / (1 - Real.exp (-(θ / 16)))) ^ 4 + 1 with hK
  have hθ16 : Real.exp (-(θ / 16)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(θ / 16) < 0 by linarith); rwa [Real.exp_zero] at this
  have hK0 : 0 < K := by
    rw [hK]
    have : 0 < 1 - Real.exp (-(θ / 16)) := by linarith
    positivity
  set fe : IdxO hG S n Λ → Tor (ellT S.L S.mT) := fun i => levelPoint S n i.1.1.2 with hfe
  have hdist : ∀ i j : IdxO hG S n Λ, dist (fe i) (fe j) = Blocks.dinf i.1.1.2 j.1.1.2 * a := fun i j =>
    dist_levelPoint S hn _ _
  have hδ : 0 < θ / a := div_pos hθ ha0
  have hKsum : ∀ i, ∑ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) ≤ K := by
    intro i
    have e : ∀ j, Real.exp (-(θ / a / 4) * dist (fe i) (fe j)) =
        Real.exp (-((θ / 4) * Blocks.dinf i.1.1.2 j.1.1.2)) := fun j => by
      rw [hdist]; congr 1; field_simp
    simp only [e]
    have h := sum_exp_IdxO_le hG S n Λ i.1.1.2 (t := θ / 4) (by positivity)
    have e2 : θ / 4 / 4 = θ / 16 := by ring
    rw [e2] at h
    rw [hK]; linarith
  have hent' : ∀ i j, ‖Γ i j‖ ≤ κ * Real.exp (-(θ / a) * dist (fe i) (fe j)) := by
    intro i j
    have e : -(θ / a) * dist (fe i) (fe j) = -(θ * Blocks.dinf i.1.1.2 j.1.1.2) := by
      rw [hdist]; field_simp
    rw [e]; exact hent i j
  obtain ⟨hU, hinv⟩ := matrix_inverse_decay_C fe hδ hκ hγ hK0 hKsum Γ hent' hcoer
  refine ⟨hU, fun i j => (hinv i j).trans (le_of_eq ?_)⟩
  congr 2
  rw [hdist]
  have e1 : θ / a / 2 = θ / 2 / a := by ring
  have e2 : γ * (θ / a) / (6 * κ * K) = γ * θ / (6 * κ * K) / a := by ring
  rw [e1, e2, ← min_assoc, min_self, min_div_div_right ha0.le]
  field_simp

/-! ### `thm:unit-lattice`(iii) -/

/-- **`thm:unit-lattice`(iii), Analyticity** (`UnitLatticeIIIStatement`). The constants are those of
`pair_entry_bound`, `pair_entry_analytic` and `pair_coercive`, with `a` the least of their sizes and `γ₀` the constant
of the coercivity at the pairs. At a pair `p` of `PairDomain` with `a`: the entries of `Γ` are holomorphic at `p`
(`pair_entry_analytic`), bounded as in (ii) (`pair_entry_bound`), `Γ(p)` is invertible with the decay of (ii)
(`GamO_inv_decay` with `pair_coercive`), and the entries of `Γ⁻¹` are holomorphic at `p` (`inv_entry_analyticAt`). -/
theorem unit_lattice_iii [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) :
    UnitLatticeIIIStatement hG := by
  intro R₀ _
  classical
  obtain ⟨M₁e, R₁e, ϱe, ae, κC, θ, hae, hκC, hθ, hPE⟩ := pair_entry_bound hG hGc hconn hN R₀
  obtain ⟨M₁h, R₁h, ϱh, ah, hah, hPH⟩ := pair_entry_analytic hG hGc hconn hN R₀
  obtain ⟨M₁c, R₁c, ϱc, γ, ac, hγ, hac, hPC⟩ := pair_coercive hG hGc hconn hN R₀
  refine ⟨max M₁e (max M₁h M₁c), max R₁e (max R₁h R₁c), max ϱe (max ϱh ϱc), γ, min ae (min ah ac), κC, θ,
    hγ, lt_min hae (lt_min hah hac), hκC, hθ, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα p hp Λ Γ
  have hMe : M₁e ≤ S.L ^ S.mM := (le_max_left _ _).trans hMM
  have hMh : M₁h ≤ S.L ^ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hMM
  have hMc : M₁c ≤ S.L ^ S.mM := ((le_max_right _ _).trans (le_max_right _ _)).trans hMM
  have hR6 : ∀ {R M : ℕ}, R ≤ max R₁e (max R₁h R₁c) → M ≤ max M₁e (max M₁h M₁c) →
      6 * S.L * R * M ≤ S.R * S.L ^ S.mM :=
    fun hR hM' => le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) hM') hRM6
  have hϱe : ϱe ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have hϱh : ϱh ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱc : ϱc ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hae' : min ae (min ah ac) ≤ ae := min_le_left _ _
  have hah' : min ae (min ah ac) ≤ ah := (min_le_right _ _).trans (min_le_left _ _)
  have hac' : min ae (min ah ac) ≤ ac := (min_le_right _ _).trans (min_le_right _ _)
  have hent : ∀ i j, ‖Γ p i j‖ ≤ κC * Real.exp (-(θ * Blocks.dinf i.1.1.2 j.1.1.2)) := fun i j =>
    hPE S n hSL hn hMe (hR6 (le_max_left _ _) (le_max_left _ _)) hϱe ΩD hW hcells U α₀ hα₀ hU hMα hae' p hp
      Λ i j
  have han : ∀ i j, AnalyticAt ℂ (fun q => Γ q i j) p := fun i j =>
    hPH S n hSL hn hMh (hR6 ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_left _ _).trans (le_max_right _ _))) hϱh ΩD hW hcells U α₀ hα₀ hU hMα hah' p hp Λ i j
  have hco : ∀ μ : L2 (IdxO hG S n Λ) ℂ, γ * ‖μ‖ ^ 2 ≤ RCLike.re (inner ℂ μ (kerApply (scalKerC (Γ p)) μ)) :=
    fun μ => hPC S n hSL hn hMc (hR6 ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))) hϱc hΩ2 ΩD hW hcells hΩD U α₀ hα₀ hU hMα hac' p hp Λ μ
  obtain ⟨hUn, hinv⟩ := GamO_inv_decay hG S n hn.le Λ (Γ p) hγ hκC hθ hco hent
  exact ⟨han, fun i j => inv_entry_analyticAt han hUn i j, hent, hUn, hinv⟩

end RetainedUnit
end CoreLean

end
