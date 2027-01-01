module

public import CoreLean.CurrentExpansion
public import CoreLean.WilsonLoop.Core.ConstraintFieldAverage

/-!
# The datum of the collar flow

Let `Γ` and `W` be complex configurations whose averages on the bonds of the layers satisfy
`V_W(c) = θ(c₋)e^{isE(c)}V_Γ(c)θ(c₊)⁻¹`, for a transformation `θ` at the points of the determining set
and a function `E` on these bonds.  In the proof of `lem:collar-flow` the data at the parameter `s + σ`
are `e^{i(s+σ)E}` times the averages of `e^{iσa₀𝒜}Γ`, transformed by `θ`; here they are in addition
transformed by `e^{-iσν}`.  For `ν = -κ_W(K)`, where `1 + iσκ_W(K) + O(σ²)` is the transformation of the gauged
move of `W` by a form `K`, the constraint field of these data against `V_W` has the derivative

`𝔡 = Q(W)K + 𝔏_W(E) + 𝔏_W(R)`

at `σ = 0`, with an explicit remainder `R`.  The form `K` is `𝒜`, or `𝒜` transformed by an
interpolation of `θ`.

## Main definitions

* `CoreLean.WilsonLoop.flowCurve`: the data at the parameter `s + σ`.
* `CoreLean.WilsonLoop.flowRemainder`: the remainder `R`.

## Main statements

* `CoreLean.WilsonLoop.hasDerivAt_flowCurve`, `CoreLean.WilsonLoop.hasDerivAt_constraintField_flowCurve`:
  the derivatives of the data and of their constraint field.
* `CoreLean.WilsonLoop.exists_norm_flowRemainder_le`: the bound of `R` for `K = 𝒜`.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:flow-remainder`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete RetainedGauge
  RetainedVariational RetainedUnit BlockPaths Filter
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The point of the finest lattice at the first end of a bond of a layer. -/
def bondStart (c : LBond S) : Site (SequenceAverages.N0 S) := crd S 0 c.val.2.1

/-- The point of the finest lattice at the second end of a bond of a layer. -/
def bondEnd (c : LBond S) : Site (SequenceAverages.N0 S) :=
  crd S 0 (S.bend c.scale c.val.2.1 c.val.2.2)

/-- **The data of the flow at the parameter `s + σ`** (Core, `lem:collar-flow`), transformed by
`e^{-iσν}θ`: `e^{-iσν(c₋)}θ(c₋) e^{i(s+σ)E(c)} M(e^{iσa₀𝒜}Γ)(c) (e^{-iσν(c₊)}θ(c₊))⁻¹`. -/
def flowCurve (S : SeqDom) (Γ : Config N (SequenceAverages.N0 S))
    (θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (ν : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (A : Form1 N (SequenceAverages.N0 S)) (E : LBond S → Matrix (Fin N) (Fin N) ℂ) (s σ : ℂ)
    (c : LBond S) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  expU (σ • (-Complex.I) • ν (bondStart c)) * θ (bondStart c) *
    (expU ((s + σ) • Complex.I • E c) * layerData S (AverageHolo.moveC Γ (aC S • (σ • A))) c) *
    (expU (σ • (-Complex.I) • ν (bondEnd c)) * θ (bondEnd c))⁻¹

/-- **The remainder of the datum** (Core, `eq:flow-datum`), for a form `K` in the place of `𝒜^♮`:
`R(c) = (Ad_{θ(c₋)}E(c) - E(c)) + (Ad_{θ(c₋)}Ad_{e^{isE(c)}}m_Γ(a₀𝒜)(c) - m_W(a₀K)(c))`. -/
def flowRemainder (S : SeqDom) (Γ W : Config N (SequenceAverages.N0 S))
    (θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A K : Form1 N (SequenceAverages.N0 S)) (E : LBond S → Matrix (Fin N) (Fin N) ℂ) (s : ℂ)
    (c : LBond S) : Matrix (Fin N) (Fin N) ℂ :=
  (Ad (θ (bondStart c)) (E c) - E c) +
    (Ad (θ (bondStart c)) (Ad (expU (s • Complex.I • E c))
        (averageDeriv S Γ c.scale c.val.2.2 (crd S c.scale c.val.2.1) (aC S • A))) -
      averageDeriv S W c.scale c.val.2.2 (crd S c.scale c.val.2.1) (aC S • K))

variable [NeZero N]

omit [NeZero N] in
/-- The derivative of `e^{σX}` at `σ = 0`. -/
theorem hasDerivAt_expU_smul (X : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun σ : ℂ ↦ (expU (σ • X) : Matrix (Fin N) (Fin N) ℂ)) X 0 := by
  have h₁ : HasDerivAt (fun σ : ℂ ↦ σ • X) X 0 := by
    have h₂ := (hasDerivAt_id (0 : ℂ)).smul_const X
    rw [one_smul] at h₂
    exact h₂
  exact HasFDerivAt.comp_hasDerivAt_of_eq (l := (NormedSpace.exp : Mat → Mat))
    (l' := (1 : Mat →L[ℂ] Mat)) (f := fun σ : ℂ ↦ σ • X) (0 : ℂ)
    (hasFDerivAt_exp_zero (𝕂 := ℂ) (𝔸 := Mat)) h₁ (zero_smul ℂ X).symm

/-- **The derivative of the data of the flow** (Core, `lem:collar-flow`, the datum): with `ν = -κ_W(K)` it
is `i(E + R + Y_W(K))V_W`, where `Y_W(K)` is the logarithmic derivative of the averages of the gauged
move of `W` by `K`. -/
theorem hasDerivAt_flowCurve {Γ W : Config N (SequenceAverages.N0 S)}
    {θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A K : Form1 N (SequenceAverages.N0 S)} {E : LBond S → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}
    {c : LBond S}
    (hΓ : SFCov.QGood1 (hS S) S.mT S.k Γ c.scale c.val.2.2 (crd S c.scale c.val.2.1))
    (hW : layerData S W c = θ (bondStart c) * (expU (s • Complex.I • E c) * layerData S Γ c) *
      (θ (bondEnd c))⁻¹) :
    HasDerivAt (fun σ : ℂ ↦ (flowCurve S Γ θ (fun x ↦ -moveGaugeDeriv S W K x) A E s σ c :
        Matrix (Fin N) (Fin N) ℂ))
      ((Complex.I • (E c + flowRemainder S Γ W θ A K E s c + gaugedAverageDeriv S W K c)) *
        (layerData S W c : Matrix (Fin N) (Fin N) ℂ)) 0 := by
  have hsize (j : ℕ) (hj : j < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j :=
    RetainedUnit.four_h_le_nn S hj
  obtain ⟨p, hp⟩ : ∃ p : Mat, p = moveGaugeDeriv S W K (bondStart c) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Mat, q = moveGaugeDeriv S W K (bondEnd c) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : (Mat)ˣ, a = θ (bondStart c) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : (Mat)ˣ, b = θ (bondEnd c) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : (Mat)ˣ, e = expU (s • Complex.I • E c) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : (Mat)ˣ, M = layerData S Γ c := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m : Mat, m =
    averageDeriv S Γ c.scale c.val.2.2 (crd S c.scale c.val.2.1) (aC S • A) := ⟨_, rfl⟩
  -- the average of the move of `Γ`
  have hav : HasDerivAt (fun σ : ℂ ↦ (layerData S (AverageHolo.moveC Γ (aC S • (σ • A))) c : Mat))
      ((Complex.I • m) * (M : Mat)) 0 := by
    have h₁ : AnalyticAt ℂ (fun X : Form1 N (SequenceAverages.N0 S) ↦
        (averaged S (AverageHolo.moveC Γ X) c.scale c.val.2.2 (crd S c.scale c.val.2.1) : Mat)) 0 :=
      SFAnalytic.Mpow_analyticAt_active (h := hS S) (m := S.mT) (k := S.k)
        (fun X : Form1 N (SequenceAverages.N0 S) ↦ AverageHolo.moveC Γ X) (p₀ := 0)
        (fun μ z ↦ RelativeAverage.moveC_analyticAt Γ 0 μ z) hsize c.scale c.property.1 c.val.2.2
        (crd S c.scale c.val.2.1) (by rw [RelativeAverage.moveC_zero]; exact hΓ)
    have hline : HasDerivAt (fun σ : ℂ ↦ aC S • (σ • A)) (aC S • A) 0 := by
      have h₂ := ((hasDerivAt_id (0 : ℂ)).smul_const A).fun_const_smul (aC S)
      rw [one_smul] at h₂
      exact h₂
    rw [hm, hM]
    exact hasDerivAt_averaged_moveC (S := S) (V := Γ) h₁.differentiableAt
      (K := fun σ : ℂ ↦ aC S • (σ • A)) (K' := aC S • A) (by rw [zero_smul, smul_zero]) hline
  have hfun (σ : ℂ) : (flowCurve S Γ θ (fun x ↦ -moveGaugeDeriv S W K x) A E s σ c : Mat) =
      (expU (σ • Complex.I • p) : Mat) * (a : Mat) *
        ((expU (σ • Complex.I • E c) : Mat) * (e : Mat) *
          (layerData S (AverageHolo.moveC Γ (aC S • (σ • A))) c : Mat)) *
        (((b⁻¹ : (Mat)ˣ) : Mat) * (expU (σ • (-(Complex.I • q))) : Mat)) := by
    have h₁ : (expU ((s + σ) • Complex.I • E c) : (Mat)ˣ) = expU (σ • Complex.I • E c) * e := by
      rw [he, add_smul, add_comm]
      refine Units.ext ?_
      rw [Units.val_mul, expU_val, expU_val, expU_val]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl (Complex.I • E c)).smul_left σ).smul_right s)
    have h₂ : (expU (σ • (-Complex.I) • (-q)) : (Mat)ˣ)⁻¹ = expU (σ • (-(Complex.I • q))) := by
      rw [BlockHolonomies.expU_inv']
      congr 1
      rw [neg_smul_neg, smul_neg]
    rw [flowCurve, ← hp, ← hq, ← ha, ← hb, h₁, mul_inv_rev, h₂, neg_smul_neg]
    simp only [Units.val_mul]
  have hprod := (((hasDerivAt_expU_smul (Complex.I • p)).mul_const (a : Mat)).mul
    (((hasDerivAt_expU_smul (Complex.I • E c)).mul_const (e : Mat)).mul hav)).mul
      ((hasDerivAt_expU_smul (-(Complex.I • q))).const_mul (((b⁻¹ : (Mat)ˣ) : Mat)))
  refine (hprod.congr_of_eventuallyEq (.of_forall hfun)).congr_deriv ?_
  simp only [Pi.mul_apply, zero_smul, smul_zero, RelativeAverage.moveC_zero, expU_zero, Units.val_one,
    one_mul, mul_one]
  rw [hW, flowRemainder, gaugedAverageDeriv, hW]
  simp only [← hM, ← ha, ← hb, ← he, ← hm]
  change _ = (Complex.I • (E c + _ + (_ + moveGaugeDeriv S W K (bondStart c) -
    Ad _ (moveGaugeDeriv S W K (bondEnd c))))) * _
  rw [← hp, ← hq]
  simp only [Ad, mul_inv_rev, inv_inv, Units.val_mul, smul_add, smul_sub, add_mul, sub_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, mul_neg, mul_assoc, Units.inv_mul_cancel_left, Units.mul_inv, mul_one]
  abel

/-- **The datum of the flow** (Core, `eq:flow-datum`): the constraint field of the data at the parameter
`s + σ`, transformed by `e^{-iσν}θ` with `ν = -κ_W(K)`, against data `V` which are the averages of `W` on
the bonds read at `c`, has the derivative `Q(W)K + 𝔏_V(E + R)` at `σ = 0`. -/
theorem hasDerivAt_constraintField_flowCurve {Γ W : Config N (SequenceAverages.N0 S)}
    {θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A K : Form1 N (SequenceAverages.N0 S)} {E : LBond S → Matrix (Fin N) (Fin N) ℂ} {s : ℂ}
    {c : LBond S} {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hpair : AnalyticAt ℂ (constraintPair V) (0, 0))
    (hV : ∀ b, criticalRegularConstraintUses S c b → V b = layerData S W b)
    (hQ : dataDeriv V (gaugedAverageDeriv S W K) 0 c =
      Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) W K c)
    (hΓ : ∀ b, criticalRegularConstraintUses S c b →
      SFCov.QGood1 (hS S) S.mT S.k Γ b.scale b.val.2.2 (crd S b.scale b.val.2.1))
    (hW : ∀ b, criticalRegularConstraintUses S c b →
      layerData S W b = θ (bondStart b) * (expU (s • Complex.I • E b) * layerData S Γ b) *
        (θ (bondEnd b))⁻¹) :
    HasDerivAt (fun σ : ℂ ↦ constraintField S .mean
        (flowCurve S Γ θ (fun x ↦ -moveGaugeDeriv S W K x) A E s σ) V c)
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) W K c +
        dataDeriv V (fun b ↦ E b + flowRemainder S Γ W θ A K E s b) 0 c) 0 := by
  have h₁ := hasDerivAt_constraintField_curve (V₀ := V) hpair (c := c)
    (V := flowCurve S Γ θ (fun x ↦ -moveGaugeDeriv S W K x) A E s)
    (Y := fun b ↦ E b + flowRemainder S Γ W θ A K E s b + gaugedAverageDeriv S W K b)
    (fun b hb ↦ by
      rw [hV b hb, hW b hb, flowCurve]
      simp only [zero_smul, smul_zero, RelativeAverage.moveC_zero, expU_zero, add_zero, one_mul])
    (fun b hb ↦ by rw [hV b hb]; exact hasDerivAt_flowCurve (hΓ b hb) (hW b hb))
  refine h₁.congr_deriv ?_
  have h₂ : ((fun b ↦ E b + flowRemainder S Γ W θ A K E s b + gaugedAverageDeriv S W K b,
      (0 : LBond S → Mat)) : (LBond S → Mat) × (LBond S → Mat)) =
      (fun b ↦ E b + flowRemainder S Γ W θ A K E s b, 0) + (gaugedAverageDeriv S W K, 0) := by
    rw [Prod.mk_add_mk, add_zero]; rfl
  rw [← hQ]
  simp only [dataDeriv]
  rw [h₂, map_add, Pi.add_apply, add_comm]

/-- **The bound of the remainder with `K = 𝒜`** (Core, `eq:flow-remainder`, in the form which clause (i) of
`lem:collar-flow` needs).  There are numbers `c > 0` and `C > 0`, which depend on the block size and `G` only, with
the following property.  Let `U` be a gauge field with `|U(∂p) - 1| ≤ c L^{-2j}` on a set `Q` which contains the two
blocks of a bond of the layer `j`, and let `W = e^{ia₀A₁}U` and `Γ = e^{ia₀A₂}U` with `b‖A₁‖, b‖A₂‖ ≤ c` on `Q`, for the
spacing `b` of the layer.  If `‖θ - 1‖ ≤ ℓ ≤ 1/2` at the first end of the bond, `‖E‖ ≤ ε ≤ 1/4`, `|s| ≤ 1`, and
`b‖𝒜‖ ≤ t`, `b‖A₁ - A₂‖ ≤ u` on `Q`, then `‖R‖ ≤ C(ℓε + (ℓ + ε + u)t)`. -/
theorem exists_norm_flowRemainder_le (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ)
    (hh : 1 ≤ h) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U : Config N (SequenceAverages.N0 S)),
      LatticeKappa.IsGField G U → ∀ c : LBond S,
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ c₀ * (((S.L : ℝ) ^ 2)⁻¹) ^ c.scale) →
      blockN S c.scale (crd S c.scale c.val.2.1) ⊆ Q →
      blockN S c.scale (crd S c.scale c.val.2.1 + unit _ c.val.2.2) ⊆ Q →
      ∀ A₁ A₂ : Form1 N (SequenceAverages.N0 S),
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₁ ρ x‖ ≤ c₀) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₂ ρ x‖ ≤ c₀) →
      ∀ (θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
        (A : Form1 N (SequenceAverages.N0 S)) (E : LBond S → Matrix (Fin N) (Fin N) ℂ) (s : ℂ)
        (ℓ ε t u : ℝ), 0 ≤ ℓ → ℓ ≤ 1 / 2 → 0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ t → 0 ≤ u → ‖s‖ ≤ 1 →
      ‖(θ (bondStart c) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ℓ → ‖E c‖ ≤ ε →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A ρ x‖ ≤ t) →
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → sp S.L S.k c.scale * ‖A₁ ρ x - A₂ ρ x‖ ≤ u) →
      ‖flowRemainder S (AverageHolo.moveC U (aC S • A₂)) (AverageHolo.moveC U (aC S • A₁)) θ A A E s c‖ ≤
        C * (ℓ * ε + (ℓ + ε + u) * t) := by
  obtain ⟨c₀, C, hc₀, hC, hbd⟩ := exists_averageDeriv_bounds (N := N) G hGc h hh
  refine ⟨c₀, 4 + 20 * C, hc₀, by positivity, ?_⟩
  intro S hSh Q U hU c hP hy hy' A₁ A₂ hA₁ hA₂ θ A E s ℓ ε t u hℓ hℓ' hε hε' ht hu hs hθ hE hA hA₁₂
  have hsc (X : Mat) : (S.L : ℝ) ^ c.scale * ‖aC S • X‖ = sp S.L S.k c.scale * ‖X‖ := by
    rw [norm_aC_smul, ← mul_assoc]; rfl
  have hb := (hbd S hSh c.scale c.property.1 Q U hU hP c.val.2.2 (crd S c.scale c.val.2.1) hy hy').2
    (aC S • A₂) (fun ρ x hx hx' ↦ (hsc (A₂ ρ x)).trans_le (hA₂ ρ x hx hx'))
  obtain ⟨hm, hlip⟩ := hb.2 (aC S • A) t ht (fun ρ x hx hx' ↦ (hsc (A ρ x)).trans_le (hA ρ x hx hx'))
  have hmm := hlip (aC S • A₁) u hu (fun ρ x hx hx' ↦ (hsc (A₁ ρ x)).trans_le (hA₁ ρ x hx hx'))
    (fun ρ x hx hx' ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, ← smul_sub, hsc, norm_sub_rev]
      exact hA₁₂ ρ x hx hx')
  obtain ⟨m, hmd⟩ : ∃ m : Mat, m = averageDeriv S (AverageHolo.moveC U (aC S • A₂)) c.scale c.val.2.2
    (crd S c.scale c.val.2.1) (aC S • A) := ⟨_, rfl⟩
  obtain ⟨m', hmd'⟩ : ∃ m' : Mat, m' = averageDeriv S (AverageHolo.moveC U (aC S • A₁)) c.scale c.val.2.2
    (crd S c.scale c.val.2.1) (aC S • A) := ⟨_, rfl⟩
  rw [← hmd] at hm hmm
  rw [← hmd'] at hmm
  -- conjugations by matrices near `1`
  have hAd {V : (Mat)ˣ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hV : ‖(V : Mat) - 1‖ ≤ δ) (X : Mat) :
      ‖Ad V X - X‖ ≤ 4 * δ * ‖X‖ := by
    have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans hV
    have h₁ := Units.norm_inv_sub_one_le_two_mul V hV hδ
    have h₂ : ‖((V⁻¹ : (Mat)ˣ) : Mat)‖ ≤ 2 := by
      have h₃ := norm_add_le (((V⁻¹ : (Mat)ˣ) : Mat) - 1) (1 : Mat)
      rw [sub_add_cancel, norm_one] at h₃
      linarith only [h₁, h₃, hδ]
    refine (norm_Ad_sub_le V X).trans ?_
    have h₃ : 2 * ‖(V : Mat) - 1‖ * ‖X‖ ≤ 2 * δ * ‖X‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV zero_le_two) (norm_nonneg X)
    refine (mul_le_mul h₃ h₂ (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hexp : ‖((expU (s • Complex.I • E c) : (Mat)ˣ) : Mat) - 1‖ ≤ 2 * ε := by
    have h₁ : ‖s • Complex.I • E c‖ ≤ ε := by
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul]
      exact (mul_le_mul hs hE (norm_nonneg _) zero_le_one).trans_eq (one_mul ε)
    exact (RetainedSmallField.norm_exp_sub_one_le_two (h₁.trans (by linarith only [hε']))).trans
      (mul_le_mul_of_nonneg_left h₁ zero_le_two)
  have k₁ : ‖Ad (θ (bondStart c)) (E c) - E c‖ ≤ 4 * (ℓ * ε) := by
    refine (hAd hℓ' hθ (E c)).trans ?_
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 4 * ℓ)
    linarith only [this]
  have k₂ := hAd (by linarith only [hε'] : 2 * ε ≤ 1 / 2) hexp m
  have hCt : 0 ≤ C * t := by positivity
  have k₃ : ‖Ad (expU (s • Complex.I • E c)) m - m‖ ≤ 8 * (ε * (C * t)) := by
    refine k₂.trans ?_
    have := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4 * (2 * ε))
    linarith only [this]
  have k₄ : ‖Ad (expU (s • Complex.I • E c)) m‖ ≤ 3 * (C * t) := by
    have h₁ := norm_add_le (Ad (expU (s • Complex.I • E c)) m - m) m
    rw [sub_add_cancel] at h₁
    have h₂ := mul_le_mul_of_nonneg_right hε' hCt
    linarith only [h₁, h₂, k₃, hm]
  have k₅ : ‖Ad (θ (bondStart c)) (Ad (expU (s • Complex.I • E c)) m) -
      Ad (expU (s • Complex.I • E c)) m‖ ≤ 12 * (ℓ * (C * t)) := by
    refine (hAd hℓ' hθ _).trans ?_
    have := mul_le_mul_of_nonneg_left k₄ (by positivity : 0 ≤ 4 * ℓ)
    linarith only [this]
  have hsum : flowRemainder S (AverageHolo.moveC U (aC S • A₂)) (AverageHolo.moveC U (aC S • A₁)) θ A A E s c =
      (Ad (θ (bondStart c)) (E c) - E c) +
        ((Ad (θ (bondStart c)) (Ad (expU (s • Complex.I • E c)) m) - Ad (expU (s • Complex.I • E c)) m) +
          ((Ad (expU (s • Complex.I • E c)) m - m) + (m - m'))) := by
    rw [flowRemainder, ← hmd, ← hmd']
    congr 1
    rw [sub_add_sub_cancel, sub_add_sub_cancel]
  rw [hsum]
  have k₆ := (norm_add_le _ _).trans (add_le_add k₁ ((norm_add_le _ _).trans (add_le_add k₅
    ((norm_add_le _ _).trans (add_le_add k₃ hmm)))))
  refine k₆.trans ?_
  have h₁ : 0 ≤ C * (ℓ * ε) := by positivity
  have h₂ : 0 ≤ ℓ * (C * t) := by positivity
  have h₃ : 0 ≤ ε * (C * t) := by positivity
  have h₄ : 0 ≤ u * (C * t) := by positivity
  have h₅ : 0 ≤ (ℓ + ε + u) * t := by positivity
  have h₆ : (4 + 20 * C) * (ℓ * ε + (ℓ + ε + u) * t) = 4 * (ℓ * ε) + 20 * (C * (ℓ * ε)) +
      4 * ((ℓ + ε + u) * t) + 20 * (ℓ * (C * t)) + 20 * (ε * (C * t)) + 20 * (u * (C * t)) := by ring
  rw [h₆]
  linarith only [h₁, h₂, h₃, h₄, h₅]

end CoreLean.WilsonLoop
