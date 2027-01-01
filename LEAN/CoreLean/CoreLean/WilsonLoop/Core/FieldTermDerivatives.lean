module

public import CoreLean.WilsonLoop.Core.FamilyNearBounds
public import CoreLean.WilsonLoop.Core.WardLogChart
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.JetBoundsDeriv

/-!
# Derivatives of a term at the zero fine field

## Main statements

* `HasRealFieldBounds.fderiv_fieldTerm_zero` and
  `HasRealFieldBounds.iteratedFDeriv_two_fieldTerm_gradient` give the Ward identities
  at orders one and two for an individual term.
* `HasRealFieldBounds.norm_iteratedFDeriv_two_fieldTerm_le` bounds the second derivative
  in the two local field seminorms.

## Implementation notes

The graph has the fine sites as vertices and the positive fine bonds as edges.
The unit field in `lem:ward` is `a₀ A`. We multiply the gauge parameter by the same
factor when applying the identity on gradients.

## References

Core `lem:cell-energy`, "The fine field", and `lem:cell-smooth`, "The third order"
and "The quadratic part".
-/

@[expose] public section

open Set Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

open RetainedSmallField Lattices SequenceAverages MultiscaleAverages SequenceIndex RetainedGauge
  PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput} {j : ℕ}
  {Q : PairSetting hG S} {hj : j ≤ S.k} {E : TermFamily (N := N) S} {ρ E₀ κ : ℝ}

namespace HasRealFieldBounds

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- Gauge invariance of the term as a function of the fine field, by covariance of the
current (Core `def:regular-terms`(ii), `eq:current-covariance`). -/
private theorem fieldTerm_eq_of_gauge (h : HasRealFieldBounds Q hj E ρ E₀ κ)
    (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y))
    {A B : Fin 4 → Fine → G.lieCSubmodule hG} (hAl : ∀ μ x, (A μ x : Mat) ∈ G.lie)
    (hA : xNorm hG X j Q.βd A ≤ ρ)
    (hB : xNorm hG X j Q.βd B ≤ ρ) {w : Fine → Matˣ} (hw : ∀ x, w x ∈ G.carrier)
    (hg : expMul (aC S) (liftForm hG B) (fun _ _ ↦ 1) =
      (expMul (aC S) (liftForm hG A) (fun _ _ ↦ 1)).gauge w) :
    fieldTerm hG E X (levelPoint S j y) B = fieldTerm hG E X (levelPoint S j y) A := by
  refine h.gauge_eq y X hX A B hAl hA hB w hw ?_
  unfold fieldPair
  rw [hg, current_gauge_of_mem_carrier _ _ _ hw]
  exact restrictPair_gauge_eq (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- The Ward forms on the fine bonds are the derivatives in unit fields
(Core `lem:cell-energy`, "The fine field", by `lem:ward`). -/
private theorem exists_wardData_fieldTerm (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y)) :
    ∃ W : Ward.WardData Mat (Fin 4 × Fine) Fine,
      W.mn = Prod.snd ∧ W.pl = (fun b ↦ b.2 + unit _ b.1) ∧
      W.gc = G.lieCSubmodule hG ∧ W.Perfect ∧
      ∀ (n : ℕ) (v : Fin n → Fin 4 → Fine → G.lieCSubmodule hG),
        W.D n (fun i b ↦ aC S • (v i b.1 b.2 : Mat)) =
          iteratedFDeriv ℂ n (fieldTerm hG E X (levelPoint S j y)) 0 v := by
  -- Project the unit fields onto 𝔤^c, restore the two indices and divide by a₀.
  let P : (Fin 4 × Fine → Mat) →L[ℂ] (Fin 4 → Fine → G.lieCSubmodule hG) :=
    (aC S)⁻¹ • ContinuousLinearMap.pi fun μ : Fin 4 ↦
      ContinuousLinearMap.pi fun x : Fine ↦
        (lieCProj hG).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 × Fine ↦ Mat) (μ, x))
  have hP (B : Fin 4 × Fine → Mat) (hB : ∀ b, B b ∈ G.lieC) (μ : Fin 4) (x : Fine) :
      aC S • (P B μ x : Mat) = B (μ, x) := by
    change aC S • (aC S)⁻¹ • (lieCProj hG (B (μ, x)) : Mat) = _
    rw [smul_inv_smul₀ (aC_ne S), lieCProj_coe hG (hB _)]
  have hexp (B : Fin 4 × Fine → Mat) (hB : ∀ b, B b ∈ G.lieC) (μ : Fin 4) (x : Fine) :
      (expMul (aC S) (liftForm hG (P B)) (fun _ _ ↦ 1) μ x : Mat) = Ward.expI B (μ, x) := by
    rw [RetainedSmallField.expMul_one_apply, mul_smul, liftForm, hP B hB]
    rfl
  have hPl (B : Fin 4 × Fine → Mat) (hB : ∀ b, B b ∈ G.lie) (μ : Fin 4) (x : Fine) :
      (P B μ x : Mat) ∈ G.lie := by
    change (aC S)⁻¹ • (lieCProj hG (B (μ, x)) : Mat) ∈ G.lie
    rw [lieCProj_coe hG (G.lie_subset_lieC (hB _)), aC, ← Complex.ofReal_inv]
    exact G.smul_mem_lie (hB _) _
  have h₀ := (xNorm_isSupOf hG X j Q.βd).zero_le.trans_lt hρ
  have hfP : AnalyticAt ℂ (fieldTerm hG E X (levelPoint S j y)) (P 0) := by
    rw [map_zero]
    exact h.analyticAt y X hX 0 h₀.le
  obtain ⟨W, hm, hp, hc, hd⟩ := exists_wardData_of_real_gauge hG
    (Prod.snd : Fin 4 × Fine → Fine) (fun b ↦ b.2 + unit _ b.1)
    (hfP.comp (P.analyticAt 0)) (by
      have ht : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous.tendsto 0
      have hev := ht.eventually (eventually_xNorm_lt Q.βd_pos.le Q.βd_lt_one.le h₀)
      filter_upwards [hev.prod_nhds hev] with p hsmall hA hB l hl he
      let w := fun x ↦ expU (Complex.I • l x)
      have hw : ∀ x, w x ∈ G.carrier := fun x ↦ by simpa [w] using (hl x).2 1
      refine h.fieldTerm_eq_of_gauge y hX (hPl _ hA) hsmall.1.le hsmall.2.le hw ?_
      funext μ x
      apply Units.ext
      rw [Config.gauge, Units.val_mul, Units.val_mul,
        hexp _ fun b ↦ G.lie_subset_lieC (hA b), hexp _ hB, he]
      simp only [w, expU_inv, expU_val, Ward.gauge])
  refine ⟨W, hm, hp, hc, W.perfect_of_simple (hc.symm ▸ hsimple.1) ?_, ?_⟩
  · rw [hc]
    exact hsimple.2
  · -- Pull the forms back along the inclusion A ↦ a₀ A.
    intro n v
    rw [hd, P.iteratedFDeriv_comp_right_of_contDiffAt (hfP.contDiffAt (n := n)) le_rfl,
      map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext i μ x
    change (aC S)⁻¹ • lieCProj hG (aC S • (v i μ x : Mat)) = v i μ x
    rw [map_smul, inv_smul_smul₀ (aC_ne S)]
    exact Subtype.ext (lieCProj_coe hG (v i μ x).property)

/-- **The first derivative of a term at the zero field is zero** by adjoint invariance
and simplicity of `𝔤` (Core `lem:cell-energy`, "The fine field", and `lem:cell-smooth`,
"The third order"). -/
theorem fderiv_fieldTerm_zero (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y)) :
    fderiv ℂ (fieldTerm hG E X (levelPoint S j y)) 0 = 0 := by
  obtain ⟨W, -, -, hc, hp, hd⟩ := h.exists_wardData_fieldTerm hρ hsimple y hX
  ext A
  have h₁ := hd 1 (fun _ ↦ A)
  rw [iteratedFDeriv_one_apply] at h₁
  rw [← h₁]
  exact W.D1_eq_zero hp _ fun b ↦ by
    rw [hc]
    exact (G.lieCSubmodule hG).smul_mem _ (A b.1 b.2).property

/-- **The second derivative of a term at the zero field vanishes on gradients** by gauge
invariance (Core `lem:cell-energy`, "The fine field", `H_{X,z}[(∂λ, 0), ·] = 0`, and
`lem:cell-smooth`, "The quadratic part"). -/
theorem iteratedFDeriv_two_fieldTerm_gradient (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y))
    (lam : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0
      ![fun μ x ↦ lam (x + unit _ μ) - lam x, A] = 0 := by
  obtain ⟨W, hm, hp, hc, hperf, hd⟩ := h.exists_wardData_fieldTerm hρ hsimple y hX
  let l : Fine → Mat := fun x ↦ aC S • (lam x : Mat)
  let B : Fin 4 × Fine → Mat := fun b ↦ aC S • (A b.1 b.2 : Mat)
  have hl : ∀ x, l x ∈ W.gc := by
    rw [hc]
    exact fun x ↦ (G.lieCSubmodule hG).smul_mem _ (lam x).property
  have hB : ∀ b, B b ∈ W.gc := by
    rw [hc]
    exact fun b ↦ (G.lieCSubmodule hG).smul_mem _ (A b.1 b.2).property
  rw [← hd, ← W.ward_ii hperf l hl B hB]
  congr 1
  funext i b
  fin_cases i
  · change aC S • ((lam (b.2 + unit _ b.1) - lam b.2 : G.lieCSubmodule hG) : Mat) = W.dl l b
    rw [Ward.WardData.dl, hm, hp, Submodule.coe_sub, smul_sub]
  · rfl

/-- **Cauchy's estimate of the second derivative of a term at the zero field** (Core
`lem:cell-smooth`, the proof, "The third order"), in the numbers `‖·‖_X` of the two fields. -/
theorem norm_iteratedFDeriv_two_fieldTerm_le (h : HasRealFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y))
    (A B : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    ‖iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![A, B]‖ ≤
      4 * (E₀ * Real.exp (-κ * linearSize S j X)) / ρ ^ 2 *
        (xNorm hG X j Q.βd A * xNorm hG X j Q.βd B) := by
  let M := E₀ * Real.exp (-κ * linearSize S j X)
  let p := xNorm hG X j Q.βd
  have hp := xNorm_isSupOf hG X j Q.βd
  have hp₀ : ∀ v, 0 ≤ p v := fun v ↦ xNormF_nonneg S X j Q.βd (liftFormL hG v)
  have hq : IsSupOf (fun _ : Unit ↦ ContinuousLinearMap.id ℂ ℂ) (fun z : ℂ ↦ ‖z‖) :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ _ hle ↦ hle ()⟩
  -- Let the common radius tend to ρ / 2 from below.
  have hhalf : 0 < ρ / 2 := by positivity
  have hlim : Tendsto (fun r : ℝ ↦ M / r ^ 2 * (p A * p B)) (𝓝[<] (ρ / 2))
      (𝓝 (4 * M / ρ ^ 2 * (p A * p B))) := by
    rw [show 4 * M / ρ ^ 2 = M / (ρ / 2) ^ 2 by ring]
    exact ((continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero _ hhalf.ne')).mul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hhalf] with r hr
  have hr' : p 0 + (2 : ℕ) * r < ρ := by
    unfold p
    push_cast
    linarith only [hp.zero_le, hr.2]
  have hD := cauchy_iter_prod _ (fieldTerm hG E X (levelPoint S j y)) p
    (hp.add_smul_le hp₀) hp.zero_le hp₀ hq hr.1
    (fun v hv ↦ h.analyticAt y X hX v hv.le) (fun v hv ↦ h.norm_le y X hX v hv.le)
    2 0 hr' ![A, B] ()
  rw [Fin.prod_univ_two] at hD
  exact hD

end HasRealFieldBounds

/-! ### The fields with values in `𝔤ᶜ` -/

namespace HasFieldBounds

/-- Special case of `HasRealFieldBounds.fderiv_fieldTerm_zero`. -/
theorem fderiv_fieldTerm_zero (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y)) :
    fderiv ℂ (fieldTerm hG E X (levelPoint S j y)) 0 = 0 :=
  h.hasRealFieldBounds.fderiv_fieldTerm_zero hρ hsimple y hX

/-- Special case of `HasRealFieldBounds.iteratedFDeriv_two_fieldTerm_gradient`. -/
theorem iteratedFDeriv_two_fieldTerm_gradient (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (hsimple : SimpleLie hG) (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y))
    (lam : Site (SequenceAverages.N0 S) → G.lieCSubmodule hG)
    (A : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0
      ![fun μ x ↦ lam (x + unit _ μ) - lam x, A] = 0 :=
  h.hasRealFieldBounds.iteratedFDeriv_two_fieldTerm_gradient hρ hsimple y hX lam A

/-- Special case of `HasRealFieldBounds.norm_iteratedFDeriv_two_fieldTerm_le`. -/
theorem norm_iteratedFDeriv_two_fieldTerm_le (h : HasFieldBounds Q hj E ρ E₀ κ) (hρ : 0 < ρ)
    (y : Site (nn (hS S) S.mT S.k j)) {X : Set (Tor (ellT S.L S.mT))}
    (hX : X ∈ polDomains S hj (levelPoint S j y))
    (A B : Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) :
    ‖iteratedFDeriv ℂ 2 (fieldTerm hG E X (levelPoint S j y)) 0 ![A, B]‖ ≤
      4 * (E₀ * Real.exp (-κ * linearSize S j X)) / ρ ^ 2 *
        (xNorm hG X j Q.βd A * xNorm hG X j Q.βd B) :=
  h.hasRealFieldBounds.norm_iteratedFDeriv_two_fieldTerm_le hρ y hX A B

end HasFieldBounds

end WilsonLoop

end CoreLean
