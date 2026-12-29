module

public import CoreLean.WilsonLoop.Core.LayerMove
public import CoreLean.WilsonLoop.Core.UnitBound

/-!
# The form of the second configuration in a box next to the surface

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the step of the proof of
`prop:third-configuration` on the second configuration, which `lem:second-pair-frame`(i) quotes.

In a box with the gauge `v` and the form `A` (`U^v = e^{ia₀A}`) let `W₃ = e^{ia₀Y}e^{ia₀B}U` be the
first configuration, `W₃^v = e^{ia₀𝔞₃}`, and let the second link have the field
`e^{ia₀D} = e^{ia₀𝒜°}e^{ia₀Y}`, `𝒜° = -θ Ad_v⁻¹𝔞₃`, of its move and the field `y`.  The form `𝔞''`
of the frame of the second pair is given by `e^{ia₀𝔞''} = e^{ia₀Ad_v y}e^{ia₀Ad_v B}e^{ia₀φA}`.

**The four factors.**  Read directly, this product bounds `𝔞''` in the unit `a_h` by the form `B` of
the base, whose constant `τ₀` in the units of the refinement does not contain the factor `a_h/a_n`.
But

`e^{ia₀𝔞''} = e^{ia₀Ad_v y}e^{-ia₀Ad_v D}e^{ia₀(1 - θ)𝔞₃}e^{-ia₀(1 - φ)A}`,

where the first two factors are fields of the second link, and the last two are, up to a function
in the unit `a_h`, fields of the unit `a_n`, which are smaller by the factor `a_h/a_n` in the unit
`a_h`.  Moreover the four factors cancel where `θ = φ = 1` and `y = D`.

## Main statements

* `expU_frameForm_scaleForm`: the identity of the four factors.
* `frameForm_scaleForm_eq_zero`: `𝔞'' = 0` where `θ = φ = 1` and `y = D`.
* `IsBoxFrame.isUnitBoundAt_frameForm_scaleForm`: the bound of `𝔞''` with its first differences and
  their modulus, for the background field `U' = e^{-ia₀φA}U^v`.

## References

* Core, `lem:second-pair-frame`(i), the proof of `prop:third-configuration`, `lem:product`,
  `eq:second-objects`, `eq:box-frame-field`, `eq:box-frame-holder`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa LatticePaths Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### One box -/

section Box

variable {S : Scales} {G : GaugeGroup N} {n h : ℕ} {β β' t q s s' : ℝ}
  {Λ : Finset (Site S.size)} {U : Config N S.size} {θ φ : Site S.size → ℝ}
  {v : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A Y B y D : Form1 N S.size} {x : Site S.size}

/-- The last two factors of the box form are small enough for a second use of
`lem:product` in `lem:second-pair-frame`(i). -/
private theorem mul_norm_movedForm_AdF1_le (hv : v x ∈ G.carrier) {μ : Fin 4}
    (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024) (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024) :
    S.spacing 0 * ‖movedForm (S.spacing 0) (AdF1 v B) A μ x‖ ≤ 1 / 256 := by
  have nB : S.spacing 0 * ‖AdF1 v B μ x‖ ≤ 1 / 1024 := by rwa [AdF1, G.opNorm_Ad hv]
  exact (mul_norm_movedForm_le le_rfl nB sA (by norm_num) (by norm_num)).trans (by norm_num)

/-- The exponential of the box form is the product of its three factors at a small bond
(Core, `lem:second-pair-frame`(i)). -/
theorem expU_frameForm_eq (hv : v x ∈ G.carrier) {μ : Fin 4}
    (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 1024) (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024)
    (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A μ x) =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v Y μ x) *
          (expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v B μ x) *
            expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) := by
  have nY : S.spacing 0 * ‖AdF1 v Y μ x‖ ≤ 1 / 1024 := by rwa [AdF1, G.opNorm_Ad hv]
  have nB : S.spacing 0 * ‖AdF1 v B μ x‖ ≤ 1 / 1024 := by rwa [AdF1, G.opNorm_Ad hv]
  have k := mul_norm_movedForm_AdF1_le hv sB sA
  rw [frameForm, expU_movedForm (nY.trans_lt (by norm_num)) (k.trans_lt (by norm_num)),
    expU_movedForm (nB.trans_lt (by norm_num)) (sA.trans_lt (by norm_num))]

/-- The box form lies in the range of injectivity used in `lem:second-pair-frame`(i). -/
theorem mul_norm_frameForm_le (hv : v x ∈ G.carrier) {μ : Fin 4}
    (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 1024) (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024)
    (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024) :
    S.spacing 0 * ‖frameForm S v Y B A μ x‖ ≤ 5 / 512 := by
  have nY : S.spacing 0 * ‖AdF1 v Y μ x‖ ≤ 1 / 1024 := by rwa [AdF1, G.opNorm_Ad hv]
  have k := mul_norm_movedForm_AdF1_le hv sB sA
  exact (mul_norm_movedForm_le le_rfl nY k (by norm_num) le_rfl).trans (by norm_num)

/-- The identity and bound together at one bond (`lem:second-pair-frame`(i)). -/
theorem expU_frameForm (hv : v x ∈ G.carrier) {μ : Fin 4}
    (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 1024) (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024)
    (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A μ x) =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v Y μ x) *
          (expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v B μ x) *
            expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x)) ∧
      S.spacing 0 * ‖frameForm S v Y B A μ x‖ ≤ 5 / 512 :=
  ⟨expU_frameForm_eq hv sY sB sA, mul_norm_frameForm_le hv sY sB sA⟩

/-- **The four factors of the second configuration next to the surface** (Core, the step of the
proof of `prop:third-configuration` on the second configuration, and `lem:second-pair-frame`(i)), at
a bond of a box.  Here `𝔞₃ = frameForm S v Y B A` is the form of the first configuration,
`W₃^v = e^{ia₀𝔞₃}`, the field `D` of the move of the second link is `e^{ia₀D} = e^{ia₀𝒜°}e^{ia₀Y}`
with `𝒜° = -θ Ad_v⁻¹𝔞₃`, and `y` is the field of this link.  Then
`e^{ia₀Ad_v y}e^{ia₀Ad_v B}e^{ia₀φA}` is
`e^{ia₀Ad_v y}e^{-ia₀Ad_v D}e^{ia₀(1 - θ)𝔞₃}e^{-ia₀(1 - φ)A}`: the form `B` of the base, which is
small in the unit `a_h` only with the factor `a_h/a_n`, enters by `𝔞₃`, a field of the unit
`a_n`. -/
theorem expU_frameForm_scaleForm (hv : v x ∈ G.carrier) {μ : Fin 4}
    (hφ : φ x ∈ Set.Icc 0 1) (sy : S.spacing 0 * ‖y μ x‖ ≤ 1 / 1024)
    (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 1024) (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024)
    (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024)
    (hD : expU ((Complex.I * (S.spacing 0 : ℂ)) • D μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • innerForm θ v (frameForm S v Y B A) μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • Y μ x)) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) •
        frameForm S v y B (scaleForm (fun z ↦ (φ z : ℂ)) A) μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v y μ x) *
        (expU ((Complex.I * (S.spacing 0 : ℂ)) • (-AdF1 v D) μ x) *
          (expU ((Complex.I * (S.spacing 0 : ℂ)) •
            scaleForm (fun z ↦ ((1 - θ z : ℝ) : ℂ)) (frameForm S v Y B A) μ x) *
              expU ((Complex.I * (S.spacing 0 : ℂ)) •
                (-scaleForm (fun z ↦ ((1 - φ z : ℝ) : ℂ)) A) μ x))) := by
  have sφ : S.spacing 0 * ‖scaleForm (fun z ↦ (φ z : ℂ)) A μ x‖ ≤ 1 / 1024 := by
    rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hφ.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hφ.2)
      (S.spacing_pos 0).le).trans sA
  rw [expU_frameForm_eq (G := G) hv sy sB sφ]
  -- the exponentials of multiples of one matrix
  have two (M : Mat) (r r' : ℝ) :
      expU ((Complex.I * (S.spacing 0 : ℂ)) • ((r + r' : ℝ) : ℂ) • M) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • (r : ℂ) • M) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • (r' : ℂ) • M) := by
    rw [← expU_add_of_commute]
    · congr 1
      push_cast
      module
    · exact (((Commute.refl M).smul_left _).smul_left _).smul_right _ |>.smul_right _
  have conj (M : Mat) : expU ((Complex.I * (S.spacing 0 : ℂ)) • Ad (v x) M) =
      v x * expU ((Complex.I * (S.spacing 0 : ℂ)) • M) * (v x)⁻¹ := by rw [← Ad_smul, ← expU_conj]
  -- the field of the move in the gauge `v`
  have hD' : expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v D μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • ((-θ x : ℝ) : ℂ) • frameForm S v Y B A μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • AdF1 v Y μ x) := by
    have e : ((-θ x : ℝ) : ℂ) • frameForm S v Y B A μ x =
        Ad (v x) (innerForm θ v (frameForm S v Y B A) μ x) := by
      have := congrFun (congrFun (AdF1_innerForm (θ := θ) (v := v) (𝔞 := frameForm S v Y B A)) μ) x
      simp only [AdF1, Pi.neg_apply, scaleForm_apply] at this
      rw [this, Complex.ofReal_neg, neg_smul]
    rw [e, AdF1, AdF1, conj, conj, conj, hD]
    group
  have e₁ : expU ((Complex.I * (S.spacing 0 : ℂ)) •
      scaleForm (fun z ↦ ((1 - θ z : ℝ) : ℂ)) (frameForm S v Y B A) μ x) =
        expU ((Complex.I * (S.spacing 0 : ℂ)) • ((-θ x : ℝ) : ℂ) • frameForm S v Y B A μ x) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • frameForm S v Y B A μ x) := by
    have := two (frameForm S v Y B A μ x) (-θ x) 1
    rw [scaleForm_apply, show (1 - θ x : ℝ) = -θ x + 1 by ring, this]
    simp
  have e₂ : expU ((Complex.I * (S.spacing 0 : ℂ)) •
      scaleForm (fun z ↦ ((1 - φ z : ℝ) : ℂ)) A μ x) =
        (expU ((Complex.I * (S.spacing 0 : ℂ)) • scaleForm (fun z ↦ (φ z : ℂ)) A μ x))⁻¹ *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • A μ x) := by
    have := two (A μ x) (φ x) (1 - φ x)
    rw [add_sub_cancel, Complex.ofReal_one, one_smul] at this
    rw [this, scaleForm_apply, scaleForm_apply]
    group
  rw [Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, smul_neg, smul_neg,
    RetainedSmallField.expU_neg, RetainedSmallField.expU_neg, hD', e₁, e₂,
    expU_frameForm_eq (G := G) hv sY sB sA]
  group

/-- **The form of the second configuration next to the surface as the form of a product** of four
exponentials (`expU_frameForm_scaleForm`). -/
theorem frameForm_scaleForm_eq_movedForm (hv : v x ∈ G.carrier) {μ : Fin 4}
    (hθ : θ x ∈ Set.Icc 0 1) (hφ : φ x ∈ Set.Icc 0 1) (sy : S.spacing 0 * ‖y μ x‖ ≤ 1 / 4096)
    (sD : S.spacing 0 * ‖D μ x‖ ≤ 1 / 4096) (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 4096)
    (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 4096) (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 4096)
    (s𝔞 : S.spacing 0 * ‖frameForm S v Y B A μ x‖ ≤ 1 / 4096)
    (hD : expU ((Complex.I * (S.spacing 0 : ℂ)) • D μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • innerForm θ v (frameForm S v Y B A) μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • Y μ x)) :
    frameForm S v y B (scaleForm (fun z ↦ (φ z : ℂ)) A) μ x =
      movedForm (S.spacing 0) (AdF1 v y) (movedForm (S.spacing 0) (-AdF1 v D)
        (movedForm (S.spacing 0)
          (scaleForm (fun z ↦ ((1 - θ z : ℝ) : ℂ)) (frameForm S v Y B A))
          (-scaleForm (fun z ↦ ((1 - φ z : ℝ) : ℂ)) A))) μ x := by
  have h₀ := S.spacing_pos 0
  have scale {ψ : Site S.size → ℝ} (hψ : ψ x ∈ Set.Icc 0 1) {c : Form1 N S.size}
      (hc : S.spacing 0 * ‖c μ x‖ ≤ 1 / 4096) :
      S.spacing 0 * ‖scaleForm (fun z ↦ (ψ z : ℂ)) c μ x‖ ≤ 1 / 4096 := by
    rw [scaleForm_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hψ.1]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hψ.2) h₀.le).trans hc
  have one {ψ : Site S.size → ℝ} (hψ : ψ x ∈ Set.Icc 0 1) : 1 - ψ x ∈ Set.Icc 0 1 :=
    ⟨sub_nonneg.2 hψ.2, sub_le_self _ hψ.1⟩
  have k₁ : S.spacing 0 * ‖AdF1 v y μ x‖ ≤ 1 / 4096 := by rwa [AdF1, G.opNorm_Ad hv]
  have k₂ : S.spacing 0 * ‖(-AdF1 v D) μ x‖ ≤ 1 / 4096 := by
    rwa [Pi.neg_apply, Pi.neg_apply, norm_neg, AdF1, G.opNorm_Ad hv]
  have k₃ := scale (ψ := fun z ↦ 1 - θ z) (one hθ) s𝔞
  have k₄ : S.spacing 0 * ‖(-scaleForm (fun z ↦ ((1 - φ z : ℝ) : ℂ)) A) μ x‖ ≤ 1 / 4096 := by
    rw [Pi.neg_apply, Pi.neg_apply, norm_neg]
    exact scale (ψ := fun z ↦ 1 - φ z) (one hφ) sA
  have k₅ := mul_norm_movedForm_le le_rfl k₃ k₄ (by norm_num) (by norm_num)
  have k₆ := mul_norm_movedForm_le le_rfl k₂ k₅ (by norm_num) (by norm_num)
  have k₇ := mul_norm_movedForm_le le_rfl k₁ k₆ (by norm_num) (by norm_num)
  refine eq_of_expU_I_smul_eq h₀
    ((mul_norm_frameForm_le (G := G) hv (sy.trans (by norm_num)) (sB.trans (by norm_num))
      ((scale hφ sA).trans (by norm_num))).trans (by norm_num))
      (k₇.trans (by norm_num)) ?_
  rw [expU_frameForm_scaleForm (G := G) hv hφ (sy.trans (by norm_num)) (sY.trans (by norm_num))
      (sB.trans (by norm_num)) (sA.trans (by norm_num)) hD,
    expU_movedForm (k₁.trans_lt (by norm_num)) (k₆.trans_lt (by norm_num)),
    expU_movedForm (k₂.trans_lt (by norm_num)) (k₅.trans_lt (by norm_num)),
    expU_movedForm (k₃.trans_lt (by norm_num)) (k₄.trans_lt (by norm_num))]

/-- **The form of the second configuration vanishes at the surface**, at a bond of a box where the
cut-off functions are `1` and `y = D`: the four factors of `expU_frameForm_scaleForm` cancel. -/
theorem frameForm_scaleForm_eq_zero (hv : v x ∈ G.carrier) {μ : Fin 4} (hθ : θ x = 1)
    (hφ : φ x = 1) (sy : S.spacing 0 * ‖y μ x‖ ≤ 1 / 1024)
    (sY : S.spacing 0 * ‖Y μ x‖ ≤ 1 / 1024) (sB : S.spacing 0 * ‖B μ x‖ ≤ 1 / 1024)
    (sA : S.spacing 0 * ‖A μ x‖ ≤ 1 / 1024) (hyD : y μ x = D μ x)
    (hD : expU ((Complex.I * (S.spacing 0 : ℂ)) • D μ x) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • innerForm θ v (frameForm S v Y B A) μ x) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • Y μ x)) :
    frameForm S v y B (scaleForm (fun z ↦ (φ z : ℂ)) A) μ x = 0 := by
  have sφ : S.spacing 0 * ‖scaleForm (fun z ↦ (φ z : ℂ)) A μ x‖ ≤ 1 / 1024 := by
    simpa only [scaleForm_apply, hφ, Complex.ofReal_one, one_smul] using sA
  refine eq_of_expU_I_smul_eq (S.spacing_pos 0)
    ((mul_norm_frameForm_le (G := G) hv sy sB sφ).trans (by norm_num)) (by simp) ?_
  rw [expU_frameForm_scaleForm (G := G) hv (by simp [hφ]) sy sY sB sA hD]
  simp only [Pi.neg_apply, scaleForm_apply, hθ, hφ, sub_self, Complex.ofReal_zero, zero_smul,
    neg_zero, smul_zero, expU_zero, mul_one, AdF1, hyD, smul_neg,
    RetainedSmallField.expU_neg, mul_inv_cancel]

/-- The bounds of the form of the product of the four factors. -/
private theorem isUnitBoundAt_movedForm_four {V : Config N S.size} {r : ℕ} {Q : ℝ}
    {c₁ c₂ c₃ c₄ : Form1 N S.size} (hV : IsGField G V) (hr : r ≤ S.L ^ h)
    (hβ₁ : β ≤ 1) (i₁ : IsUnitBoundAt S V c₁ h r β x (5 * s') s')
    (i₂ : IsUnitBoundAt S V c₂ h r β x (5 * s) s)
    (i₃ : IsUnitBoundAt S V c₃ h r β x (16 * Q) (1224 * Q))
    (i₄ : IsUnitBoundAt S V c₄ h r β x (6 * Q) (14 * Q)) (hsmall : s' + s + Q ≤ 1 / 50000) :
    IsUnitBoundAt S V (movedForm (S.spacing 0) c₁ (movedForm (S.spacing 0) c₂
      (movedForm (S.spacing 0) c₃ c₄))) h r β x (10 * s' + 20 * s + 176 * Q)
        (95 * s' + 2050 * s + 10050520 * Q) := by
  have hs' : 0 ≤ s' := by linarith [i₁.nonneg]
  have hs : 0 ≤ s := by linarith [i₂.nonneg]
  have hQ : 0 ≤ Q := by linarith [i₃.nonneg]
  exact (i₁.movedForm hV hr hβ₁ (i₂.movedForm hV hr hβ₁ (i₃.movedForm hV hr hβ₁ i₄
    (by linarith)) (by linarith)) (by linarith)).mono (by linarith) (by linarith)

/-- `frameForm_scaleForm_eq_movedForm` at the bonds which the bounds near a site `x` read. -/
private theorem frameForm_scaleForm_eq_movedForm_near {r : ℕ} (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hθ : IsUnitCutoff S h 1 θ) (hφ : IsUnitCutoff S h 2 φ)
    (hx : ∀ p, d1 x p ≤ r → IsInnerSite Λ p)
    (hD : ∀ b ∈ bondsIn Λ, expU ((Complex.I * (S.spacing 0 : ℂ)) • D b.1 b.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • innerForm θ v (frameForm S v Y B A) b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • Y b.1 b.2))
    {m M M₁ M₂ M₃ M₄ : ℝ} (hm : m ≤ 1 / 4096) (hA : ∀ b ∈ bondsIn Λ, S.spacing n * ‖A b.1 b.2‖ ≤ m)
    (iy : IsUnitBoundAt S U y h r β x m M) (iD : IsUnitBoundAt S U D h r β x m M₁)
    (iY : IsUnitBoundAt S U Y n r β' x m M₂) (iB : IsUnitBoundAt S U B n r β' x m M₃)
    (i𝔞 : IsUnitBoundAt S (U.gauge v) (frameForm S v Y B A) n r β' x m M₄) (p : Site S.size)
    (hp : d1 x p ≤ r) (ν : Fin 4) :
    let F := movedForm (S.spacing 0) (AdF1 v y) (movedForm (S.spacing 0) (-AdF1 v D)
      (movedForm (S.spacing 0) (scaleForm (fun z ↦ ((1 - θ z : ℝ) : ℂ)) (frameForm S v Y B A))
        (-scaleForm (fun z ↦ ((1 - φ z : ℝ) : ℂ)) A)))
    let E := frameForm S v y B (scaleForm (fun z ↦ (φ z : ℂ)) A)
    F ν p = E ν p ∧ ∀ μ, F ν (p + unit _ μ) = E ν (p + unit _ μ) := by
  have small (j : ℕ) {M : Mat} (hM : S.spacing j * ‖M‖ ≤ m) : S.spacing 0 * ‖M‖ ≤ 1 / 4096 :=
    ((mul_le_mul_of_nonneg_right (S.spacing_monotone j.zero_le) (norm_nonneg _)).trans hM).trans hm
  have key (z : Site S.size) := frameForm_scaleForm_eq_movedForm (G := G) (y := y) (D := D)
    (Y := Y) (B := B) (A := A) (μ := ν) (hv z) (hθ.mem_Icc z) (hφ.mem_Icc z)
  obtain ⟨b₁, b₂⟩ := hx p hp ν
  obtain ⟨y₁, y₂⟩ := iy.mul_norm_le hU hp ν
  obtain ⟨D₁, D₂⟩ := iD.mul_norm_le hU hp ν
  obtain ⟨Y₁, Y₂⟩ := iY.mul_norm_le hU hp ν
  obtain ⟨B₁, B₂⟩ := iB.mul_norm_le hU hp ν
  obtain ⟨a₁, a₂⟩ := i𝔞.mul_norm_le (Config.gauge_mem hU hv) hp ν
  have a₁' := small n (hA (ν, p) b₁)
  have a₂' (μ) := small n (hA (ν, p + unit _ μ) (b₂ μ))
  exact ⟨(key p (small h y₁) (small h D₁) (small n Y₁) (small n B₁) a₁' (small n a₁)
    (hD (ν, p) b₁)).symm, fun μ ↦ (key _ (small h (y₂ μ)) (small h (D₂ μ)) (small n (Y₂ μ))
      (small n (B₂ μ)) (a₂' μ) (small n (a₂ μ)) (hD (ν, p + unit _ μ) (b₂ μ))).symm⟩

/-- **The bound of the field next to the surface in a box** (Core, `lem:second-pair-frame`(i), and
the step of the proof of `prop:third-configuration` on the second configuration).  Near `x` the
fields `y` and `D` of the second link have the bounds `s'` and `s` in the unit `a_h`, and the forms
`Y` and `B` of the first configuration and the form `A` of the box have the bounds `q` and `t` in
the unit `a_n`.  Then the form `𝔞''` with `e^{ia₀𝔞''} = e^{ia₀Ad_v y}e^{ia₀Ad_v B}e^{ia₀φA}` is at
most a multiple of `s' + s + (q + t) a_h/a_n` near `x` in the unit `a_h`, with the modulus of its
first differences, for the background field `e^{-ia₀φA}U^v`. -/
theorem IsBoxFrame.isUnitBoundAt_frameForm_scaleForm [NeZero N]
    (hF : IsBoxFrame S G n β' t Λ U v A) (hU : IsGField G U)
    (hv : ∀ x, v x ∈ G.carrier) (hθ : IsUnitCutoff S h 1 θ) (hφ : IsUnitCutoff S h 2 φ)
    (hh : h ≤ n) (hβ₀ : 0 ≤ β) (hβ : β ≤ β') (hβ' : β' ≤ 1) (ht : 0 ≤ t)
    (hx : ∀ p, d1 x p ≤ S.L ^ h → IsInnerSite Λ p)
    (hD : ∀ b ∈ bondsIn Λ, expU ((Complex.I * (S.spacing 0 : ℂ)) • D b.1 b.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • innerForm θ v (frameForm S v Y B A) b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • Y b.1 b.2))
    (iy : IsUnitBoundAt S U y h (S.L ^ h) β x (5 * s') s')
    (iD : IsUnitBoundAt S U D h (S.L ^ h) β x (5 * s) s)
    (iY : IsUnitBoundAt S U Y n (S.L ^ h) β' x q q)
    (iB : IsUnitBoundAt S U B n (S.L ^ h) β' x q q) (hsmall : s' + s + (q + t) ≤ 1 / 50000) :
    IsUnitBoundAt S
      (expMul (S.spacing 0 : ℂ) (-scaleForm (fun z ↦ (φ z : ℂ)) A) (U.gauge v))
      (frameForm S v y B (scaleForm (fun z ↦ (φ z : ℂ)) A)) h (S.L ^ h) β x
      (11000000 * (s' + s + (q + t) * (S.spacing h / S.spacing n)))
      (11000000 * (s' + s + (q + t) * (S.spacing h / S.spacing n))) := by
  have hn := S.spacing_pos n
  have hV := Config.gauge_mem hU hv
  have hβ₁ := hβ.trans hβ'
  have hhn : S.L ^ h ≤ S.L ^ n := Nat.pow_le_pow_right S.L_pos hh
  have hs' : 0 ≤ s' := by linarith [iy.nonneg]
  have hs : 0 ≤ s := by linarith [iD.nonneg]
  have hq := iY.nonneg
  have i𝔞 := hF.isUnitBoundAt_frameForm hU hv hhn hβ' hx iY iB (by linarith)
  have iA := hF.isUnitBoundAt_form hU hv hhn hβ' hx (by linarith)
  have i₃ := i𝔞.scaleForm hV hθ.one_sub hh le_rfl hβ₀ hβ hβ₁ (by positivity)
  have i₄ := (iA.scaleForm hV hφ.one_sub hh le_rfl hβ₀ hβ hβ₁ (by positivity)).neg
  have i₈ := (iA.scaleForm hV hφ hh le_rfl hβ₀ hβ hβ₁ (by positivity)).neg
  have hσ₀ : 0 ≤ S.spacing h / S.spacing n := (div_pos (S.spacing_pos h) hn).le
  have hσ₁ : S.spacing h / S.spacing n ≤ 1 := (div_le_one hn).2 (S.spacing_monotone hh)
  have hQ₁ : (q + t) * (S.spacing h / S.spacing n) ≤ q + t :=
    mul_le_of_le_one_right (by positivity) hσ₁
  have hqσ : 0 ≤ q * (S.spacing h / S.spacing n) := by positivity
  have htσ : 0 ≤ t * (S.spacing h / S.spacing n) := by positivity
  have key := isUnitBoundAt_movedForm_four (Q := (q + t) * (S.spacing h / S.spacing n)) hV le_rfl
    hβ₁ ((IsUnitBoundAt.gauge_iff hv).2 iy) ((IsUnitBoundAt.gauge_iff hv).2 iD).neg
    (i₃.mono (by linarith) (by linarith)) (i₄.mono (by linarith) (by linarith)) (by linarith)
  have heq := frameForm_scaleForm_eq_movedForm_near (m := 1 / 4096) hU hv hθ hφ hx hD le_rfl
    (fun b hb ↦ (hF.norm_le b hb).trans (by linarith)) (iy.mono (by linarith) le_rfl)
    (iD.mono (by linarith) le_rfl) (iY.mono (by linarith) le_rfl) (iB.mono (by linarith) le_rfl)
    (i𝔞.mono (by linarith) le_rfl)
  exact ((key.congr_form heq).expMul hV le_rfl hβ₁ le_rfl
    fun p hp ↦ (i₈.unitNorm_le p hp).trans (by linarith)).mono (by linarith) (by linarith)

end Box

end CoreLean.WilsonLoop

end
