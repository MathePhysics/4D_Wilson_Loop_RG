module

public import CoreLean.ParamFieldH
public import CoreLean.WilsonLoop.Core.CubeAction
public import CoreLean.WilsonLoop.Core.SequenceBlockOperatorOne
public import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
public import CoreLean.WilsonLoop.Core.TwoRunFieldA
public import CoreLean.WilsonLoop.Core.TwoRunRemainderAbstract
public import CoreLean.WilsonLoop.Core.WalkParametersHolomorphy
import CoreLean.WilsonLoop.Core.ParameterFieldDecay
import CoreLean.WilsonLoop.Core.PhiBoxLayers

/-!
# The functions of the cubes of two runs at complex arguments

The functions `f_□(s; 𝔟)` of the cubes of the two runs are bounded by `C M⁴` and holomorphic in the
parameters and the data.  So a bound of their difference at real arguments continues to complex
arguments, with the power `θ_c`, by the lemma of the two constants on a product of two balls.

## Main definitions

* `scaledData`: the data on the rows of a set `Z` with values in `𝔤ᶜ`, from matrices in the units
  of the layers.

## Main statements

* `ParameterFamilies.IsDefinedAt.analyticAt_solution`,
  `ParameterFamilies.IsDefinedAt.analyticAt_cubeAction`: `𝓗(s; 𝔟)` and `f_□(s; 𝔟)` are holomorphic
  in the parameters and the data.
* `TwoRunStep.exists_norm_cubeAction_le`: `|f_□| ≤ C M⁴` for both runs, at complex arguments.
* `TwoRunStep.norm_cubeAction_sub_le_of_real`: the continuation from real to complex arguments.

## Implementation notes

* The continuation needs a complex vector space of data with a conjugation.  It is the space of all
  matrices on the rows of `Z(σ)`, which `scaledData` projects to `𝔤ᶜ`; the projection commutes with
  the conjugation, so Hermitian matrices give data in `𝔤`.  It costs the factor `√N` in the radius.
* The parameters have the closed polydisc of the radius `e^{κ₁}` in a step.  The functions are
  holomorphic beyond it, because the families are defined up to `κ' > κ₁`.

## References

* Supplement `prop:two-run-remainder`(iii), `lem:two-constants-real`, `def:two-run-step`.
* Core `prop:parameter-field`(iii), the proof of `lem:remainder-local`, `def:step-cubes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkBridge WalkLocal
  WalkFamilies LatticePaths StepCubes

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The holomorphy in the parameters and the data -/

section Holomorphy

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}
  {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {Φ : Quad T N}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {τ : W →L[ℂ] (σ → ℂ)} {χ : W →L[ℂ] (LBond T → Matrix (Fin N) (Fin N) ℂ)} {w₀ : W}

theorem extendParam_restrict_self (t : σ → ℂ) : (fun c : σ ↦ extendParam σ t c) = t :=
  funext fun c ↦ extendParam_of_mem t c.prop

/-- **The function `𝓗(s; 𝔟)` is holomorphic in the parameters and the data** (Core
`prop:parameter-field`(iii)), for parameters and data which are linear in a variable `w`, at a fixed
quadruple. -/
theorem ParameterFamilies.IsDefinedAt.analyticAt_solution
    (h : E.IsDefinedAt Yc σ (extendParam σ (τ w₀)) Φ) (h𝔟 : E.IsSmallData Yc σ 1 (χ w₀)) :
    AnalyticAt ℂ (fun w ↦ E.solution Yc σ (extendParam σ (τ w)) Φ (χ w)) w₀ := by
  have hc := E.pf Yc σ h.cells Φ.U (fun c ↦ extendParam σ (τ w₀) c) _ h.lie h.skew
  rw [Quad.move_zero_eq] at hc
  have key := (hc h.adm fun c ↦ h.norm_lt c c.prop).2.2.1 W τ 0 ((rowsOfL _).comp χ)
    (fun w ↦ by simpa using h.lie) (fun w ↦ by simpa using h.skew) (rowsOf _ (χ w₀))
    (fun c ↦ h𝔟.mem _ c.prop) (by simpa using h𝔟.le)
  have hsub : AnalyticAt ℂ (fun w ↦ w - w₀) w₀ := analyticAt_id.sub analyticAt_const
  have key' := AnalyticAt.comp_of_eq key hsub (sub_self w₀)
  refine key'.congr (Filter.Eventually.of_forall fun w ↦ ?_)
  have hτ : τ w₀ + τ (w - w₀) = τ w := by rw [← map_add, add_sub_cancel]
  have hχ : rowsOf (ZSigma E.hD m n Yc σ) (χ w₀) + (rowsOfL _).comp χ (w - w₀) =
      rowsOf (ZSigma E.hD m n Yc σ) (χ w) := by
    change rowsOfL _ (χ w₀) + rowsOfL _ (χ (w - w₀)) = rowsOfL _ (χ w)
    rw [← map_add, ← map_add, add_sub_cancel]
  simp only [Function.comp_apply, extendParam_restrict_self, hτ, hχ, zero_apply, add_zero,
    Quad.move_zero_eq]
  rw [ParameterFamilies.solution, ParameterFamilies.sourceSolution, extendParam_restrict_self,
    paramField_eq_src, ParameterFamilies.force, ParameterFamilies.operators,
    extendParam_restrict_self]
  rfl

/-- **The function `f_□(s; 𝔟)` of a cube is holomorphic in the parameters and the data** (Core, the
proof of `lem:remainder-local`). -/
theorem ParameterFamilies.IsDefinedAt.analyticAt_cubeAction
    (h : E.IsDefinedAt Yc σ (extendParam σ (τ w₀)) Φ) (h𝔟 : E.IsSmallData Yc σ 1 (χ w₀))
    {q : ℕ} (k : Fin 4 → Fin q) :
    AnalyticAt ℂ (fun w ↦ E.cubeAction Yc σ (extendParam σ (τ w)) Φ k (χ w)) w₀ :=
  (DirectAction.analyticAt_phiBox _ Φ.U (a0 T) _).comp
    (f := fun w ↦ (E.solution Yc σ (extendParam σ (τ w)) Φ (χ w)).val)
    (((retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ)).subtypeL.analyticAt _).comp
      (h.analyticAt_solution h𝔟))

omit [FiniteDimensional ℂ W] in
/-- The function `f_□(s; 𝔟)` reads the parameters on `σ` only. -/
theorem ParameterFamilies.cubeAction_extendParam (s : Tor (ellT T.L T.mT) → ℂ) {q : ℕ}
    (k : Fin 4 → Fin q) (𝔟 : LBond T → Mat) :
    E.cubeAction Yc σ (extendParam σ fun c ↦ s c) Φ k 𝔟 = E.cubeAction Yc σ s Φ k 𝔟 := by
  simp only [ParameterFamilies.cubeAction, ParameterFamilies.solution,
    ParameterFamilies.sourceSolution, ParameterFamilies.force, ParameterFamilies.operators,
    extendParam_restrict_self]

end Holomorphy

/-! ### The data in the units of the layers -/

section ScaledData

variable {G : GaugeGroup N} {S : SeqDom} {Z : Set (Tor (ellT S.L S.mT))}

variable (Z) in
/-- **The data with values in `𝔤ᶜ` from matrices in the units of the layers**: `a_c⁻¹ π(u_c)` at the
bonds `c` which begin in `Z`, and zero at the others, with the projection `π` onto `𝔤ᶜ`
(Core `def:group`(iii)). -/
def scaledData (hG : G.LieInput) :
    (retainedTripleSetRows (S := S) Z → Mat) →L[ℂ] (LBond S → Mat) :=
  LinearMap.toContinuousLinearMap (extRowsL Z ∘ₗ
    LinearMap.pi fun c ↦ ((c.val.ac : ℂ)⁻¹ • SequenceOperators.piProjL hG) ∘ₗ LinearMap.proj c)

variable {hG : G.LieInput} {u : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ}
  {c : LBond S}

theorem scaledData_apply (hc : c.1.2.1 ∈ Z) :
    scaledData Z hG u c = (c.ac : ℂ)⁻¹ • piProj hG (u ⟨c, hc⟩) :=
  dite_eq_left hc

theorem scaledData_mem_lieC (hc : c.1.2.1 ∈ Z) : scaledData Z hG u c ∈ G.lieC := by
  rw [scaledData_apply hc]
  exact (G.lieCSubmodule hG).smul_mem _ (proj_mem hG _)

/-- Self-adjoint matrices give data with values in `𝔤`. -/
theorem scaledData_mem_lie (hu : IsSelfAdjoint u) (hc : c.1.2.1 ∈ Z) :
    scaledData Z hG u c ∈ G.lie := by
  rw [scaledData_apply hc, ← Complex.ofReal_inv]
  exact G.smul_mem_lie (proj_mem_lie hG (congrFun hu ⟨c, hc⟩)) _

variable [NeZero N]

/-- The norm of the data is at most `√N` times that of the matrices. -/
theorem layerNorm_scaledData_le :
    retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z (scaledData Z hG u)) ≤
      Real.sqrt N * ‖u‖ := by
  refine ParameterFamilies.layerNorm_rowsOf_le Z (by positivity) fun c hc ↦ ?_
  rw [scaledData_apply hc, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg c.ac_pos.le,
    mul_inv_cancel_left₀ c.ac_pos.ne']
  exact (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm u _)
    (Real.sqrt_nonneg _))

/-- Data with values in `𝔤ᶜ` on `Z` come from matrices of the same norm. -/
theorem exists_scaledData_eq (hG : G.LieInput) {𝔟 : LBond S → Mat}
    (h𝔟 : ∀ c, c.1.2.1 ∈ Z → 𝔟 c ∈ G.lieC) :
    ∃ u : retainedTripleSetRows (S := S) Z → Mat,
      ‖u‖ ≤ retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) ∧
      ∀ c, c.1.2.1 ∈ Z → scaledData Z hG u c = 𝔟 c := by
  have h₀ : 0 ≤ retainedTripleSetLayerNorm Z (fun _ ↦ 1) (rowsOf Z 𝔟) :=
    retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _
  refine ⟨fun c ↦ (c.val.ac : ℂ) • 𝔟 c.val, (pi_norm_le_iff_of_nonneg h₀).2 fun c ↦ ?_,
    fun c hc ↦ ?_⟩
  · have h := (retainedTripleSetLayerNorm_le Z (fun _ ↦ 1) (rowsOf Z 𝔟) h₀).1 le_rfl c
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le]
    simpa [retainedAverageLayerWeight, rowsOf] using h
  · rw [scaledData_apply hc, proj_smul, RelativeAverage.piProj_self hG (h𝔟 c hc), smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 c.ac_pos.ne'), one_smul]

end ScaledData

/-! ### The functions of the cubes of the two runs -/

namespace TwoRunStep

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

section Plaquettes

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

/-- The plaquettes of run B which begin in the enlargement of `Z(σ)` are at most
`α (a_{-1}/a_n)²` (Supplement `def:two-run-step`(iv)). -/
theorem IsParameter.hs_plaq_quadB_le (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.shift.fine)}
    (hx : T.shift.fine.ef x ∈ retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ))
    (μ μ' : Fin 4) :
    CoreLean.hs (((plaq T.quadB.U μ μ' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
      T.α * (a0 T.shift.fine / T.spacing) ^ 2 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (mem_sitesB_of_mem_enlargement hx).1 μ μ'
  exact T.curvature μ μ' x ⟨hs.region_subset h₁, hs.region_subset h₂, hs.region_subset h₃,
    hs.region_subset h₄⟩

end Plaquettes

/-- The norm `‖·‖_{1,β}` of the form `0` is at most `0`. -/
theorem _root_.CoreLean.WilsonLoop.responseNorm_zero_le {S : SeqDom}
    (U : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (β : ℝ) :
    retainedTripleResponseNorm U w β (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 := by
  simpa using retainedTripleResponseNorm_smul_le U w β 0 0

variable (hG ν) in
/-- **The bound of the functions of the cubes of the two runs** (Supplement
`prop:two-run-remainder`(iii); Core, the proof of `lem:remainder-local`): for `α + γ ≤ c`,
parameters with `|s(Δ)| ≤ e^{κ₁}` and `𝔟` with values in `𝔤ᶜ` and `‖𝔟‖_{∞,(-1)} ≤ c`, the functions
`f^B_□(s; 𝔟)` and `f^A_□(s; 𝔟)` are at most `C M⁴`. -/
theorem exists_norm_cubeAction_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c →
      ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟‖ ≤ C * ((T.A.L : ℝ) ^ T.m) ^ 4 ∧
        ‖T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le_of_mem_lieC hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_normA_fieldA_le hG ν
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_norm_phiBox_sub_le hG ν hGc
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  refine ⟨min (min c₁ (min c₂ c₃)) (min (min c₃ (1 / 2048) / (2 * (C₁ + C₂ + 1)))
    (1 / (512 * Real.sqrt N))), by positivity, 4032 + C₃, by positivity, ?_⟩
  intro T hT Yc σ s 𝔟 hs h𝔟 hle q k
  obtain ⟨⟨hT₁, hT₂, hT₃⟩, hT₄, hT₅⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨⟨hle₁, hle₂, -⟩, hle₄, -⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hα := T.α_nonneg
  have hγ := T.γ_nonneg
  have hd := T.normData_nonneg Yc σ 𝔟
  have hsmall {D : ℝ} (hD : 0 ≤ D) (hDle : D ≤ C₁ + C₂) :
      D * (T.normData Yc σ 𝔟 + T.γ) ≤ min c₃ (1 / 2048) :=
    calc D * (T.normData Yc σ 𝔟 + T.γ)
        ≤ (C₁ + C₂ + 1) * (min c₃ (1 / 2048) / (2 * (C₁ + C₂ + 1)) +
          min c₃ (1 / 2048) / (2 * (C₁ + C₂ + 1))) := by gcongr <;> linarith
      _ = min c₃ (1 / 2048) := by field_simp; ring
  have hB := (H₁ T hT₁ Yc σ s 𝔟 hs h𝔟 hle₁).trans (hsmall hC₁ (by linarith))
  have hA := (H₂ T hT₂ Yc σ s 𝔟 hs h𝔟 hle₂).2.trans (hsmall hC₂ (by linarith))
  have hV : 0 ≤ ((T.A.L : ℝ) ^ T.m) ^ 4 := by positivity
  -- both bounds are the Lipschitz bound of the cube function at the form `0`
  constructor
  · have hsqrt : Real.sqrt N * T.α ≤ 1 / 512 :=
      calc Real.sqrt N * T.α ≤ Real.sqrt N * (1 / (512 * Real.sqrt N)) := by gcongr; linarith
        _ = 1 / 512 := by field_simp
    have key := norm_phiBox_cubeZeta_sub_le (S := T.shift.fine) (m := T.m) (n := T.n + 1)
      ((T.shift.fine_Ω_succ T.one_le_n).trans (T.Ω_eq _ le_rfl))
      ((T.shift.fine_Ω_succ T.n.succ_pos).trans T.Ω_succ_eq) k (U := T.quadB.U) (A₀ := 0)
      (Δ := T.fieldB Yc σ s 𝔟) (β := ν.β₀) hα hsqrt
      ((responseNorm_zero_le _ _ _).trans (by norm_num)) (hB.trans (min_le_right _ _)) ?_
    · rw [zero_add, DirectAction.phiBox_zero, sub_zero] at key
      refine key.trans ((mul_le_of_le_one_right (by positivity)
        (hB.trans ((min_le_right _ _).trans (by norm_num)))).trans ?_)
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃) hV
    rintro x ⟨κ, z, hz, hdist⟩ μ μ' -
    rw [show sp T.shift.fine.L T.shift.fine.k (T.n + 1) = T.spacing from T.A.sp_shift T.n]
    exact ⟨fun Z ↦ by rw [G.opNorm_Ad (T.gauge μ x)]; linarith [norm_nonneg Z],
      fun Z ↦ by rw [G.opNorm_Ad (T.gauge μ' x)]; linarith [norm_nonneg Z],
      hs.hs_plaq_quadB_le (near_mem_enlargement (space_ne_zero_mem _ hz)
        ((dist_comm _ _).trans_le hdist)) μ μ'⟩
  · have key := H₃ T hT₃ Yc σ s hs 0 (T.fieldA Yc σ s 𝔟)
      (fun _ _ hx ↦ T.fieldA_apply_eq_zero Yc σ s 𝔟 hx)
      ((responseNorm_zero_le _ _ _).trans hc₃.le) (hA.trans (min_le_left _ _)) k
    rw [zero_add, DirectAction.phiBox_zero, sub_zero] at key
    refine key.trans ((mul_le_of_le_one_right (by positivity)
      (hA.trans ((min_le_right _ _).trans (by norm_num)))).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) hV

section Continuation

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ}

/-- The data of run A have values in `𝔤ᶜ` on `Z(σ)`, if those of run B have. -/
theorem IsParameter.rowMap_mem_lieC (hs : T.IsParameter Yc σ s)
    (h𝔟 : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) (c : LBond T.A) (hc : c.1.2.1 ∈ T.zA Yc σ) :
    T.shift.rowMap T.E_eq 𝔟 c ∈ G.lieC :=
  h𝔟 (T.shift.layerBond T.E_eq c) (T.zA_subset_zB hs hc)

/-- **The continuation from real to complex arguments** (Supplement `prop:two-run-remainder`(iii),
by `lem:two-constants-real`).  Let the functions of a cube of the two runs be at most `M'` for the
parameters of the step and data with values in `𝔤ᶜ` and `‖𝔟‖ ≤ r`, and let their difference be at
most `δ` at real arguments there.  Then the difference is at most `δ^{θ_c} (2M')^{1-θ_c}` for
`|s(Δ)| ≤ ¼ e^{κ₁}` and `‖𝔟‖ ≤ ¼ r/√N`. -/
theorem norm_cubeAction_sub_le_of_real {q : ℕ} (k : Fin 4 → Fin q) {r M' δ : ℝ} (hr : 0 < r)
    (hr₁₂ : Real.exp (112 * ν.κfam) * r ≤ ν.c₁₂)
    (hM : ∀ s 𝔟, T.IsParameter Yc σ s → (∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC) →
      T.normData Yc σ 𝔟 ≤ r → ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟‖ ≤ M' ∧
        ‖T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤ M')
    (hδ : ∀ s 𝔟, T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ r →
      ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
        T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤ δ)
    (hs : T.IsParameter Yc σ s) (hs₄ : ∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4)
    (h𝔟 : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lieC)
    (hle : T.normData Yc σ 𝔟 ≤ r / Real.sqrt N / 4) :
    ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
      T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
      δ ^ Complex.twoConstantsExponent * (2 * M') ^ (1 - Complex.twoConstantsExponent) := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hκ := Real.exp_pos ν.κ
  let W := (σ → ℂ) × (retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
  let χ : W →L[ℂ] (LBond T.shift.fine → Mat) :=
    (scaledData (T.zB Yc σ) hG).comp (ContinuousLinearMap.snd ℂ _ _)
  let ρA : (LBond T.shift.fine → Mat) →L[ℂ] (LBond T.A → Mat) :=
    ContinuousLinearMap.pi fun c ↦ ContinuousLinearMap.proj (T.shift.layerBond T.E_eq c)
  let τ : W →L[ℂ] (σ → ℂ) := ContinuousLinearMap.fst ℂ _ _
  -- the arguments of the step for the points of the product of the two balls
  have hpar {z : W} (hz : ‖z.1‖ ≤ Real.exp ν.κ) : T.IsParameter Yc σ (extendParam σ (τ z)) :=
    ⟨hs.centre, hs.cells, fun c hc ↦ by
      rw [extendParam_of_mem _ hc]; exact (norm_le_pi_norm z.1 _).trans hz, hs.region_subset⟩
  have hlie (z : W) (c) (hc : c.1.2.1 ∈ T.zB Yc σ) : χ z c ∈ G.lieC := scaledData_mem_lieC hc
  have hdata {z : W} (hz : ‖z.2‖ ≤ r / Real.sqrt N) : T.normData Yc σ (χ z) ≤ r :=
    layerNorm_scaledData_le.trans ((mul_le_mul_of_nonneg_left hz hN.le).trans_eq (by field_simp))
  have hball {z : W} (hz : z ∈ Metric.ball (0 : σ → ℂ) (Real.exp ν.κ) ×ˢ
      Metric.ball (0 : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat)
        (r / Real.sqrt N)) : ‖z.1‖ ≤ Real.exp ν.κ ∧ ‖z.2‖ ≤ r / Real.sqrt N :=
    ⟨(mem_ball_zero_iff.1 hz.1).le, (mem_ball_zero_iff.1 hz.2).le⟩
  have hE := (Real.exp_pos (112 * ν.κfam)).le
  have hsmallB {z : W} (hz : ‖z.2‖ ≤ r / Real.sqrt N) : T.famB.IsSmallData Yc σ 1 (χ z) :=
    ⟨hlie z, by
      rw [one_mul, T.numB.c₁₂_eq]
      exact (mul_le_mul_of_nonneg_left (hdata hz) hE).trans hr₁₂⟩
  have hsmallA {z : W} (hz : ‖z.1‖ ≤ Real.exp ν.κ ∧ ‖z.2‖ ≤ r / Real.sqrt N) :
      T.famA.IsSmallData Yc σ 1 ((ρA.comp χ) z) :=
    ⟨(hpar hz.1).rowMap_mem_lieC (hlie z), by
      rw [one_mul, T.numA.c₁₂_eq]
      exact (mul_le_mul_of_nonneg_left
        (((hpar hz.1).layerNorm_rowMap_le (χ z)).trans (hdata hz.2)) hE).trans hr₁₂⟩
  -- the argument `(s, 𝔟)` as a point of the product
  obtain ⟨u, hu, hu𝔟⟩ := exists_scaledData_eq (S := T.shift.fine) hG h𝔟
  have key := norm_sub_le_rpow_mul_rpow_of_prod_ball (F := ℂ) hκ (div_pos hr hN)
    (f := fun z : W ↦ T.famB.cubeAction Yc σ (extendParam σ (τ z)) T.quadB k (χ z))
    (g := fun z : W ↦ T.famA.cubeAction Yc σ (extendParam σ (τ z)) T.quadA k ((ρA.comp χ) z))
    (M := M') (m := δ)
    (fun z hz ↦ ((hpar (hball hz).1).isDefinedAtB.analyticAt_cubeAction
      (hsmallB (hball hz).2) k).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ((hpar (hball hz).1).isDefinedAtA.analyticAt_cubeAction
      (hsmallA (hball hz)) k).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ hM _ _ (hpar (hball hz).1) (hlie z) (hdata (hball hz).2))
    (fun z hz hsa ↦ by
      have h₁ := (mem_closedBall_zero_iff.1 hz.1).trans (half_le_self hκ.le)
      have h₂ := (mem_closedBall_zero_iff.1 hz.2).trans (half_le_self (div_pos hr hN).le)
      refine hδ _ _ ⟨hpar h₁, fun c hc ↦ ?_, fun c hc ↦ ?_⟩ (hdata h₂)
      · refine (congrArg Complex.im (extendParam_of_mem (τ z) hc)).trans ?_
        exact Complex.conj_eq_iff_im.1 (congrFun (congrArg Prod.fst hsa) ⟨c, hc⟩)
      · exact scaledData_mem_lie (congrArg Prod.snd hsa) hc)
    (z := (fun c ↦ s c, u))
    ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
      hs₄ c c.prop), mem_closedBall_zero_iff.2 (hu.trans hle)⟩
  have hB : T.famB.cubeAction Yc σ s T.quadB k (scaledData (T.zB Yc σ) hG u) =
      T.famB.cubeAction Yc σ s T.quadB k 𝔟 := by
    rw [ParameterFamilies.cubeAction, ParameterFamilies.cubeAction,
      ParameterFamilies.solution_eq_of_eqOn_zSigma hu𝔟]
  have hA : T.famA.cubeAction Yc σ s T.quadA k
      (T.shift.rowMap T.E_eq (scaledData (T.zB Yc σ) hG u)) =
      T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟) := by
    rw [ParameterFamilies.cubeAction, ParameterFamilies.cubeAction,
      ParameterFamilies.solution_eq_of_eqOn_zSigma
        (𝔟 := T.shift.rowMap T.E_eq (scaledData (T.zB Yc σ) hG u))
        (𝔟' := T.shift.rowMap T.E_eq 𝔟) fun c hc ↦ hu𝔟 _ (T.zA_subset_zB hs hc)]
  rw [← hB, ← hA, ← T.famB.cubeAction_extendParam s, ← T.famA.cubeAction_extendParam s]
  exact key

end Continuation

end TwoRunStep

end CoreLean.WilsonLoop
