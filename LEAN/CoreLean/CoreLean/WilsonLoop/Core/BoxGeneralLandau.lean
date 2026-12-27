module

public import CoreLean.WilsonLoop.Core.BoxLandauGauge
public import CoreLean.WilsonLoop.Core.ReducedRegions

/-!
# The Landau gauge of the background of the box — `prop:box-general`(iii)

The third part of `prop:box-general` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the
components of a label: when `U^r_0` is taken in the axial gauge, its averages on the bonds in `Λ_X`
are near `1`, and a gauge transformation `u_0` of the points of the fine lattice in `Λ_X` takes it
to `e^{ia₀𝔸_0}` there, with the bounds `eq:box-landau` of `𝔸_0` on `Z''_n`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxLandauConstants`: the numbers `c₁₀`, `C₁₄` of
  `prop:box-general` for its part (iii).

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isBoxLandauConstants`:
  **`prop:box-general`(iii)**, with the numbers `c₁₀`, `C₁₄` for which the part (i) holds.

## Implementation notes

* **The numbers.**  The numbers of the part (i) (`MinimiserConstants.IsBoxGeneralConstants`) remain
  such when `c₁₀` is made smaller and `C₁₄` larger (`IsBoxGeneralConstants.mono`), so that one pair
  serves both parts, as in the Core.
* **The background field on a support** enters as `HasSupportMovedMinimiser`
  (`lem:support-moved-minimiser`) at the given numbers, which needs no numbers of
  `thm:propagators`.  It is proved for the numbers of `thm:minimiser` beyond thresholds
  (`MinimiserConstants.eventually_hasSupportMovedMinimiser` in `SupportMovedMinimiserExists`).
* **The continuation.**  `U^r_0` is a field on `X`.  The statement is about every field of the torus
  which continues it: the averages on the bonds in `Λ_X`, the gauge transformation and `𝔸_0` read
  `U^r_0` in `Λ_X` only.

## References

* Core, `prop:box-general`(iii), `eq:box-landau`, `eq:box-general-smallness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Z''_n` is at the distance `M a_n` from the complement of `Λ_X`** (Core, the proof of
`prop:box-general`(iii)): `Z''_n = W_{n₀}^{∼3}` and `Λ_X = W_{n₀}^{∼4}`. -/
theorem Label.IsSmallOld.distGE_reducedRegion_self {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld Q X) :
    DistGE (C.M * C.L ^ n) (ℓ.reducedRegion Q X n) (ℓ.treatedBox Q X)ᶜ := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rw [hX.reducedRegion_self]
  refine (distGE_oldNbhd (ℓ := ℓ) (X := X) (j := Q.baseOrder C n) (by omega) 3 1).mono ?_
    Subset.rfl Subset.rfl
  have h := hX.isActive.r_side_baseOrder ℓ.ord_le
  rw [CubeSystem.r_side, CubeSystem.pi_side] at h
  rw [one_mul, h]

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The conclusion of `prop:box-general`(i) with larger bounds. -/
theorem CubeTestParams.BoxBackgroundProperty.mono {C : CubeSystem} {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
    {V : GField G (C.cellNum n)} {εp εb εb' α : ℝ}
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α) (h : εb ≤ εb') :
    P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb' α where
  __ := H
  norm_sub_one_le σ η b hb := (H.norm_sub_one_le σ η b hb).trans h

variable [NeZero N] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

variable (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

variable {K hr hG} in
/-- **The numbers of `prop:box-general`(i) may be changed** (Core): `c₁₀` to a smaller positive
number and `C₁₄` to a larger one. -/
theorem IsBoxGeneralConstants.mono {eMc : ℕ} {c₉ B₈ c₁₀ c₁₀' C₁₄ C₁₄' : ℝ}
    (h : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₀ : 0 < c₁₀') (hc : c₁₀' ≤ c₁₀)
    (hC : C₁₄ ≤ C₁₄') : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀' C₁₄' where
  pos := hc₀
  property C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε h16 h5 V hV :=
    (h.property C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith))
      V hV).mono (by gcongr)

variable {K hr hG} in
/-- **The bounds of `prop:box-general`(i) are small** (Core, "the number `c₁₀` is taken so small"):
for every `c > 0` there are a number `0 < c₁₀' ≤ c₁₀` and a number `D`, such that for `ε` small with
`c₁₀'` the part (i) holds with bounds `ε_p ≤ c` of the plaquettes of `V^r_Λ`, `ε_b` of `V^r_Λ - 1`
and `α` of `U^r_0`, where `α + ε_b ≤ D M⁷ ε ≤ c`. -/
theorem IsBoxGeneralConstants.exists_small {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (h : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hB₈ : 1 ≤ B₈) {c : ℝ} (hc : 0 < c) :
    ∃ c₁₀' D : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧
      ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
      ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (ℓ : Label C n) (Q : OperationParams)
        (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∃ εp εb α : ℝ, (K.cubeTestParams hr hG C eMc heMc).BoxBackgroundProperty 𝔱 n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) V εp εb α ∧
        εp ≤ c ∧ 0 ≤ εb ∧ 0 ≤ α ∧ α + εb ≤ D * ((C.M : ℝ) ^ 7 * ε) ∧
        D * ((C.M : ℝ) ^ 7 * ε) ≤ c := by
  have hB₃ := K.one_le_B₃
  have hc₁₀ := h.pos
  set C₀ := max C₁₄ 0 with hC₀
  have hC₀' : 0 ≤ C₀ := le_max_right _ _
  have hB : 1 ≤ K.B₃ * B₈ := one_le_mul_of_one_le_of_one_le hB₃ hB₈
  set D := K.B₃ * B₈ + C₀ / 5 with hD
  have hBD : B₈ ≤ D := by nlinarith
  have hD₁ : 0 < D := by linarith
  refine ⟨min c₁₀ (c / (5 * D)), D, by positivity, min_le_left _ _, ?_⟩
  intro C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε h16 h5 V hV
  have hle₁ : min c₁₀ (c / (5 * D)) ≤ c₁₀ := min_le_left _ _
  have hle₂ : min c₁₀ (c / (5 * D)) * (5 * D) ≤ c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h7 : (C.M : ℝ) ^ 7 * ε ≤ 5 * min c₁₀ (c / (5 * D)) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ (C.M : ℝ) ^ 7 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  have hx : 0 ≤ (C.M : ℝ) ^ 6 * ε := by positivity
  have hDx : D * ((C.M : ℝ) ^ 7 * ε) ≤ c := by nlinarith
  refine ⟨_, C₀ * (C.M : ℝ) ^ 7 * ε / 5, _, (h.property C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε
    (h16.trans (by linarith)) (h5.trans (by linarith)) V hV).mono
      (by gcongr; exact le_max_left _ _), ?_, by positivity, by positivity, ?_, hDx⟩
  · rw [mul_assoc]
    exact (mul_le_mul hBD h6 hx hD₁.le).trans hDx
  · have := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hB)
    rw [hD]
    linarith

/-- **The numbers `c₁₀`, `C₁₄` of `prop:box-general` for its part (iii)** (Core), at the numbers `K`
of `thm:minimiser` and `Kd` of `thm:background-field`, the block size `M_c = L^{eMc}` of the minimal
sequences and the number `c₉` of `prop:free-data`: for every small and old component `X` of a label
of the order `n`, every `ε > 0` with `M^{16} ε ≤ 5 c₁₀` and `M^5 R_n ε ≤ 5 c₁₀`, every field `V` of
`T^{(n)}` whose plaquettes in `X` are at most `ε`, every isometry `r` (a signed permutation of the
coordinates) and `U^r_0` in the axial gauge of the transports `ax` or `m`, the conclusion of
`prop:box-general`(iii) (`CubeTestParams.BoxLandauProperty`) holds with the bound `C₁₄ M⁷ ε / 5`,
for every continuation `F` of `U^r_0`, the bounds `eq:box-landau` on `Z''_n`. -/
def IsBoxLandauConstants (Kd : BackgroundFieldNumbers) (eMc : ℕ) (c₉ c₁₀ C₁₄ : ℝ) : Prop :=
  ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (ℓ : Label C n) (Q : OperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (σ : Equiv.Perm (Fin 4)) (η : Fin 4 → Bool) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        (K.cubeTestParams hr hG C eMc heMc).boxMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (LatticeSymm.signedPerm σ η) V →
      (K.cubeTestParams hr hG C eMc heMc).BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox Q X)
        (ℓ.reducedRegion Q X n) F (Kd.trivialRadius K.a₁v) Kd.B₆ (C₁₄ * (C.M : ℝ) ^ 7 * ε / 5)

end MinimiserConstants

/-- **`prop:box-general`(iii)** (Core, the background of the box at a regular outer field).  Let `K`
be numbers of `thm:minimiser` at which its conclusion holds, `Kd` numbers at which
`lem:support-moved-minimiser` holds, `M_c ≥ L R₂ M₁` a block size of the minimal sequences,
and `c₁₀`, `C₁₄` numbers of `prop:box-general`(i).  Then there are a smaller `c₁₀' > 0` and a larger
`C₁₄'` with which both (i) and (iii) hold.  The hypothesis `1 ≤ B₈` is harmless: (i) holds
with every larger `B₈`, which is a factor of upper bounds there, so that `B₈` can be taken at least
`1`.

The Core's proof: `α = B₃B₈M⁶ε` is the constant of the regularity of `U^r_0`, and
`ϑ = C_sα + C₁₄M⁷ε/5` bounds the averages (`cor:axial-straight`); the restriction of `U^r_0` to
`Λ_X` is minimal for its averages, and so is the transform of `e^{ia₀𝔸_0}`; the three quantities
are at most `2B₆ϑ`. -/
theorem HasSupportMovedMinimiser.exists_isBoxLandauConstants {hr : G.IsLogRadius r}
    {hG : G.LieInput} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ} (hB₈ : 1 ≤ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' C₁₄' : ℝ, c₁₀' ≤ c₁₀ ∧ C₁₄ ≤ C₁₄' ∧
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀' C₁₄' ∧
      K.IsBoxLandauConstants hr hG Kd eMc c₉ c₁₀' C₁₄' := by
  obtain ⟨C', hC', c, hc, H⟩ := hS.exists_boxLandauProperty hL28 hK
  obtain ⟨c', D, hc'₀, hle, hsmall⟩ := hb.exists_small hB₈ (lt_min hc K.a₁v_pos)
  refine ⟨c', max C₁₄ (5 * (C' * D)), hle, le_max_left _ _, hb.mono hc'₀ hle (le_max_left _ _), ?_⟩
  intro C hL heMc hM₂ t n ℓ Q X hX ε hε h16 h5 V hV σ η F hF
  obtain ⟨εp, εb, α, hprop, hεp, hεb, hα, hsum, hD⟩ := hsmall C hL heMc hM₂
    (TransportRule.ofRetained C.toScales hr hG t) n ℓ Q X hX ε hε h16 h5 V hV
  refine (H C hL eMc heMc hM₂ hMc t n ℓ.ord_le _ _ hX.isFreeDataRegion _ V _ _ _ hprop
    (hεp.trans (min_le_right _ _)) hεb hα ((hsum.trans hD).trans (min_le_left _ _)) σ η F hF _
      hX.distGE_reducedRegion_self).mono ?_
  refine (mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hC')).trans ?_
  have hx : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have := mul_le_mul_of_nonneg_right (le_max_right C₁₄ (5 * (C' * D))) hx
  linarith

end CoreLean.WilsonLoop
