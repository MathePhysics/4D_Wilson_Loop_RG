module

public import CoreLean.UnitInverseIV10
public import CoreLean.GridU17
public import CoreLean.SRAsm
public import CoreLean.WilsonLoop.Core.StepWalks

/-!
# The inverse square root and the logarithm of `Γ_S` from their eigenvectors

`lem:square-root-walks` and `lem:logarithm-walks` are proved for the real form
`formB μ ν = Σ_c Re tr μ(c)^*ν(c)` on the real subspace `realOn hG (sBondSet S n Sb)` of the data on
`S` with values in `𝔤`.  `StepWalks.lean` states them with the bilinear form `ConcretePairing.wpair 1`
on `lieData ∩ fixedPoints 1_S`.  The two subspaces are the same (`mem_lieData_inter_iff`), and the two
forms agree on them, the elements of `𝔤` being Hermitian (`wpair_one_eq_formB`).

* `isInvSqrtOn_restrS`: an operator with the properties in the conclusion of
  `lem:square-root-walks` is `IsInvSqrtOn`.
* `isLogOn_restrS`: an operator which multiplies each eigenvector of `Γ_S` with the eigenvalue
  `l > 0` by `log(l/γ_r)` is `IsLogOn` for `Γ_S/γ_r`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages ContinuousLinearMap Function

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {n : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Dat" => LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ

/-- The data on `S` with values in `𝔤`, in the two forms. -/
theorem mem_lieData_inter_iff {μ : Dat} :
    μ ∈ lieData G (oldSeq S n) ∩ fixedPoints (restrS S n Sb) ↔ μ ∈ realOn hG (sBondSet S n Sb) := by
  rw [mem_realOn, ← restrS_eq]
  exact and_comm

omit [NeZero N] in
/-- **The two forms agree on the data with values in `𝔤`**, whose values are Hermitian. -/
theorem wpair_one_eq_formB {T : SeqDom} {μ ν : LBond T → Mat} (hμ : ∀ c, μ c ∈ G.lie)
    (hν : ∀ c, ν c ∈ G.lie) : ConcretePairing.wpair 1 μ ν = ((formB μ ν : ℝ) : ℂ) := by
  rw [ConcretePairing.wpair_apply, formB, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have h : starRingEnd ℂ (ntr (μ c * ν c)) = ntr (μ c * ν c) := by
    rw [← ntr_conjTranspose, Matrix.conjTranspose_mul, (hμ c).1, (hν c).1]
    unfold ntr
    rw [Matrix.trace_mul_comm]
  rw [Pi.one_apply, one_mul, (hμ c).1]
  exact (Complex.conj_eq_iff_re.1 h).symm

section RealForm

variable {Γ X : (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
  (LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ)}

/-- **A symmetric and positive definite operator, in the form of the main statements.** -/
theorem real_of_isSymmPosDefOn
    (h : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ) :
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, Γ μ c ∈ G.lie) ∧
    (∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ ν ∈ realOn hG (sBondSet S n Sb),
      formB (Γ μ) ν = formB μ (Γ ν)) ∧
    ∀ μ ∈ realOn hG (sBondSet S n Sb), μ ≠ 0 → 0 < formB (Γ μ) μ := by
  have h1 : ∀ μ ∈ realOn hG (sBondSet S n Sb), ∀ c, Γ μ c ∈ G.lie := fun μ hμ ↦
    (h.mapsTo ((mem_lieData_inter_iff hG).2 hμ)).1
  refine ⟨h1, fun μ hμ ν hν ↦ ?_, fun μ hμ hμ0 ↦ ?_⟩
  · have h2 := h.symm μ ((mem_lieData_inter_iff hG).2 hμ) ν ((mem_lieData_inter_iff hG).2 hν)
    rw [wpair_one_eq_formB hμ.2 (h1 ν hν), wpair_one_eq_formB (h1 μ hμ) hν.2] at h2
    exact (Complex.ofReal_inj.1 h2).symm
  · have h2 := h.pos μ ((mem_lieData_inter_iff hG).2 hμ) hμ0
    rw [wpair_one_eq_formB hμ.2 (h1 μ hμ)] at h2
    rw [formB_symm]
    exact h2

/-- **`Γ_S^{-1/2}`** (Core, `lem:square-root-walks`). -/
theorem isInvSqrtOn_restrS (hX : X = (restrS S n Sb).comp (X.comp (restrS S n Sb)))
    (h : ∀ μ ∈ realOn hG (sBondSet S n Sb), X μ ∈ realOn hG (sBondSet S n Sb) ∧ X (X (Γ μ)) = μ ∧
      (∀ ν ∈ realOn hG (sBondSet S n Sb), formB (X μ) ν = formB μ (X ν)) ∧
      (μ ≠ 0 → 0 < formB (X μ) μ)) :
    IsInvSqrtOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ X where
  eq_compress := hX
  isSymmPosDefOn :=
    { mapsTo := fun μ hμ ↦ (mem_lieData_inter_iff hG).2 (h μ ((mem_lieData_inter_iff hG).1 hμ)).1
      symm := fun μ hμ ν hν ↦ by
        rw [mem_lieData_inter_iff hG] at hμ hν
        rw [wpair_one_eq_formB hμ.2 (h ν hν).1.2, wpair_one_eq_formB (h μ hμ).1.2 hν.2,
          (h μ hμ).2.2.1 ν hν]
      pos := fun μ hμ hμ0 ↦ by
        rw [mem_lieData_inter_iff hG] at hμ
        rw [wpair_one_eq_formB hμ.2 (h μ hμ).1.2, formB_symm]
        exact (h μ hμ).2.2.2 hμ0 }
  sq_comp_apply := fun μ hμ ↦ (h μ ((mem_lieData_inter_iff hG).1 hμ)).2.1

/-- **`log(Γ_S/γ_r)`** (Core, `lem:logarithm-walks`): the eigenvectors of `Γ_S` span the data on `S`
with values in `𝔤`, and on them `X` is the multiplication by `log(l/γ_r)`. -/
theorem isLogOn_restrS {γr : ℝ} (hγr : 0 < γr)
    (hΓ : IsSymmPosDefOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1) Γ)
    (hX : X = (restrS S n Sb).comp (X.comp (restrS S n Sb)))
    (hV : ∀ μ ∈ realOn hG (sBondSet S n Sb), X μ ∈ realOn hG (sBondSet S n Sb))
    (h : ∀ v ∈ realOn hG (sBondSet S n Sb), ∀ l : ℝ, 0 < l → Γ v = (l : ℂ) • v →
      X v = ((Real.log (l / γr) : ℝ) : ℂ) • v) :
    IsLogOn (restrS S n Sb) (lieData G (oldSeq S n)) (ConcretePairing.wpair 1)
      ((γr⁻¹ : ℂ) • Γ) X := by
  obtain ⟨-, h2, h3⟩ := real_of_isSymmPosDefOn hG hΓ
  have hΓV : ∀ μ ∈ realOn hG (sBondSet S n Sb), Γ μ ∈ realOn hG (sBondSet S n Sb) := fun μ hμ ↦
    (mem_lieData_inter_iff hG).1 (hΓ.mapsTo ((mem_lieData_inter_iff hG).2 hμ))
  have smulE : ∀ (r : ℝ) (w : Dat), r • w = ((r : ℝ) : ℂ) • w := fun r w ↦
    RCLike.real_smul_eq_coe_smul (K := ℂ) r w
  obtain ⟨V, hVdef⟩ : ∃ V, V = realOn hG (sBondSet S n Sb) := ⟨_, rfl⟩
  rw [← hVdef] at h h2 h3 hΓV hV
  have hBs : ∀ u v : V, formBL V u v = formBL V v u := fun u v ↦ formB_symm _ _
  have hBp : ∀ v : V, v ≠ 0 → 0 < formBL V v v := fun v hv ↦
    formB_self_pos fun h ↦ hv (Subtype.ext h)
  obtain ⟨k, e, l, he, heB⟩ := SRSpec.exists_eigenbasis_of_form (formBL V) hBs hBp
    (restrictReal V Γ hΓV) fun u v ↦ h2 u u.2 v v.2
  have heΓ : ∀ i, Γ (e i : Dat) = (l i : ℂ) • (e i : Dat) := fun i ↦ by
    have h4 := congrArg Subtype.val (he i)
    rw [Submodule.coe_smul, smulE] at h4
    exact h4
  have hl : ∀ i, 0 < l i := fun i ↦ by
    have h4 := h3 (e i) (e i).2 fun h0 ↦ e.ne_zero i (Subtype.ext h0)
    have h5 : formBL V (restrictReal V Γ hΓV (e i)) (e i) = l i := by
      rw [he i, map_smul, LinearMap.smul_apply, heB i i, ite_eq_left rfl, smul_eq_mul, mul_one]
    exact h5 ▸ h4
  have heX : ∀ i, X (e i : Dat) = ((Real.log (l i / γr) : ℝ) : ℂ) • (e i : Dat) := fun i ↦
    h (e i) (e i).2 (l i) (hl i) (heΓ i)
  have heX' : ∀ i, restrictReal V X hV (e i) = Real.log (l i / γr) • e i := fun i ↦
    Subtype.ext ((heX i).trans (smulE _ _).symm)
  have hsymm : ∀ u v : V, formB (X u) (v : Dat) = formB (u : Dat) (X v) := by
    have h4 : (formBL V).comp (restrictReal V X hV) = (formBL V).compl₂ (restrictReal V X hV) :=
      LinearMap.ext_basis e e fun i j ↦ by
        simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, heX' i, heX' j, map_smul,
          LinearMap.smul_apply, smul_eq_mul, heB i j]
        split_ifs with h5
        · subst h5; rfl
        · simp
    exact fun u v ↦ congrArg (fun F : V →ₗ[ℝ] V →ₗ[ℝ] ℝ ↦ F u v) h4
  have hexp : ∀ v : V, NormedSpace.exp X (v : Dat) = ((γr⁻¹ : ℂ) • Γ) (v : Dat) := by
    have h4 : ((NormedSpace.exp X : Dat →L[ℂ] Dat).toLinearMap.restrictScalars ℝ).comp V.subtype =
        (((γr⁻¹ : ℂ) • Γ : Dat →L[ℂ] Dat).toLinearMap.restrictScalars ℝ).comp V.subtype :=
      e.ext fun i ↦ by
        change NormedSpace.exp X (e i : Dat) = (γr⁻¹ : ℂ) • Γ (e i : Dat)
        rw [exp_apply_of_apply_eq_smul (heX i), heΓ i, smul_smul, ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
          Real.exp_log (div_pos (hl i) hγr)]
        congr 1
        push_cast
        ring
    exact fun v ↦ congrArg (fun F : V →ₗ[ℝ] Dat ↦ F v) h4
  have hmem : ∀ {μ : Dat}, μ ∈ lieData G (oldSeq S n) ∩ fixedPoints (restrS S n Sb) → μ ∈ V :=
    fun hμ ↦ hVdef ▸ (mem_lieData_inter_iff hG).1 hμ
  have hlie : ∀ {μ : Dat}, μ ∈ V → ∀ c, μ c ∈ G.lie := fun hμ ↦ by
    rw [hVdef] at hμ; exact hμ.2
  exact
    { eq_compress := hX
      mapsTo := fun μ hμ ↦ (mem_lieData_inter_iff hG).2 (hVdef ▸ hV μ (hmem hμ))
      symm := fun μ hμ ν hν ↦ by
        rw [wpair_one_eq_formB (hlie (hmem hμ)) (hlie (hV ν (hmem hν))),
          wpair_one_eq_formB (hlie (hV μ (hmem hμ))) (hlie (hmem hν)),
          hsymm ⟨μ, hmem hμ⟩ ⟨ν, hmem hν⟩]
      exp_apply := fun μ hμ ↦ hexp ⟨μ, hmem hμ⟩ }

end RealForm

end CoreLean.WilsonLoop
