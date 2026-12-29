module

public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxExpansionNumbers
public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.BoxSecondOrder
public import CoreLean.WilsonLoop.Core.SupportNumbersHessian

/-!
# The expansion of the exponent of the box exists

Core `prop:box-denominator`, "The exponent": about the background `V^r_Λ` the increment of the
action with the weight `ζ_X` is `Φ - Φ_{1-ζ}`, with a small linear term, a form `H₂` of the second
order between `(8ℓ⁵)⁻¹` and `C_H`, and a cubic remainder.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_box_expansion`: the expansion exists in
  the regime of the proposition, with numbers chosen before `M`.
* `CoreLean.WilsonLoop.AdmissibleConstants.exists_box_expansion_bound`: the threshold of the
  couplings.

## References

* Core, `prop:box-denominator` ("The exponent"), `lem:data-action`, `prop:free-data`,
  `lem:free-hessian`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The threshold of the couplings for the expansion at the box** (Core `prop:box-denominator`,
"The exponent", with `lem:last-tests-conditions`): for small reference couplings a given multiple of
`ε_n` and a given multiple of the factor `e^{-3δ₂ M R_n}` are as small as desired at every order. -/
theorem AdmissibleConstants.exists_box_expansion_bound (a : AdmissibleConstants) (L : ℕ) {M : ℕ}
    (hM : 0 < M) {δ₂ c q e₁ e₂ : ℝ} (hδ : 0 < δ₂) (hc : 0 ≤ c) (hq : 0 ≤ q) (he₁ : 0 < e₁)
    (he₂ : 0 < e₂) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      S.κs ≤ 1 / 4 → ĝ S.k ≤ γ₀ → ∀ n ≤ S.k,
        c * S.ε n ≤ e₁ ∧ q * Real.exp (-(3 * δ₂ * (S.M * S.R n))) ≤ e₂ := by
  let τ := min (e₁ / (c + 1)) (e₂ / (q + 1))
  have hτ : 0 < τ := by positivity
  obtain ⟨γ₁, hγ₁, H₁⟩ := a.exists_box_chart_radius one_pos hτ
  obtain ⟨γ₂, hγ₂, H₂⟩ := a.exists_box_background_conditions (L := L) (M := M) one_pos 1
    (δ := 3 * δ₂ * M) (by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ h hL hSM hκ hg n hn ↦ ?_⟩
  have hε : S.ε n ≤ τ := by
    refine le_trans ?_ (H₁ h hκ (hg.trans (min_le_left _ _)) n hn)
    nlinarith [S.ε_pos n hn, S.κs_pos]
  have hexp : Real.exp (-(3 * δ₂ * (S.M * S.R n))) ≤ τ := by
    refine le_trans (le_of_eq ?_) ((H₂ h hL hSM (hg.trans (min_le_right _ _)) n hn).2.trans hε)
    rw [one_mul, hSM, mul_assoc (3 * δ₂)]
  have key {c x e : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (h : x ≤ e / (c + 1)) : c * x ≤ e := by
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  exact ⟨key hc (S.ε_pos n hn).le (hε.trans (min_le_left _ _)),
    key hq (Real.exp_pos _).le (hexp.trans (min_le_right _ _))⟩

/-- **The expansion of the exponent of the box** (Core `prop:box-denominator`, "The exponent"), in
the regime of the proposition.  Let `K` be numbers of `thm:minimiser` beyond some thresholds, `M_c`
large in terms of `K`, and `c₉`, `B₈` numbers of `prop:free-data`.  There are numbers `E`, chosen
before `M`, `M₀` and the couplings, such that the increment of the action with the weight `ζ_X`
about `V^r_Λ` has an expansion (`Label.IsBoxExpansion`) on the polydisc of radius `E.r`, with the
size `α = E.A M⁶ ε_n` of the base, the factor `κ = e^{-3δ₂ M R_n}` of the gradient of `Φ_{1-ζ}`, and
`(8ℓ⁵)⁻¹ ‖δ‖₂² ≤ H₂(δ, δ) ≤ C_H ‖δ‖₂²`, `ℓ = 1600 M`.  There is no lower bound of `M` or `M₀ A₀`.

The numbers are chosen in the order: the bound `M₀` of the block size of the inner domain, the
support `s` of `thm:support`, `K`, the numbers of `lem:free-hessian`, `M_c`.  `Φ` is the function of
`prop:free-data` on the free bonds and `Φ_{1-ζ}` that of `exists_isBoxBoundaryAction`.  The lower
bound of `H₂` is `3 (16ℓ⁵)⁻¹` for `𝖰` (`exists_box_hessian`) less `(16ℓ⁵)⁻¹` for `D²Φ_{1-ζ}(0)`. -/
theorem MinimiserConstants.eventually_exists_box_expansion {r : ℝ} [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop, ∀ c₉ B₈ : ℝ,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → ∃ E : BoxExpansionNumbers,
        K.HoldsInDenominatorRegime hr hG eMc 0 0 fun S 𝔫 n ℓ P X V R ↦
          ∃ Φ Ψ : (↥(ℓ.boxFreeBonds P X R) → G.lieCSubmodule hG) → ℂ,
            ℓ.IsBoxExpansion P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V E.r
              (E.A * (S.M : ℝ) ^ 6 * S.ε n) E.C_G E.C₀
              (Real.exp (-(3 * E.δ₂ * (S.M * S.R n)))) (8 * (1600 * (S.M : ℝ)) ^ 5)⁻¹ E.C_H
              Φ Ψ := by
  -- The numbers: `M₀`, then the support `s`, then `K` and `c`, then `M_c`.
  obtain ⟨M₀, CQ, hCQ, Hq⟩ := exists_box_hessian (hr := hr) (hG := hG) hL
  obtain ⟨s, hsM, Hs⟩ := SupportNumbers.exists_forall_isHessianComparisonNumbers hL hr hG M₀
  filter_upwards [eventually_isMinimalOrbit, eventually_holds s.thresholds] with K hK hs
  obtain ⟨c, hc⟩ := Hs K hK hs
  obtain ⟨ε₁, r₁, Cg, ϱ₁, hε₁, hr₁, hCg, HΦ⟩ := s.exists_isFreeDataAction hL hK hs
  have hR₂ : 4 * L ≤ s.R₂ := by
    have := s.collar_le_R₂
    have := Nat.mul_le_mul_left L (show 4 ≤ 20 + 5 * s.R₁ by omega)
    omega
  obtain ⟨ε₂, r₂, δ₂, Cb, ϱ₂, hε₂, hr₂, hδ₂, hCb, HΨ⟩ := hK.exists_isBoxBoundaryAction hL
    s.variationalProblem hs.e₀_le hR₂ hs.R₀_le hs.a₀v_le s.aV1_pos s.B₃_pos
  filter_upwards [Hq s.m₁ s.R₁ (one_le_two.trans s.two_le_m₁) hsM K hK c (hc.mono fun _ h ↦ h.1),
    K.eventually_le_blockSize (L * K.R₂ * K.M₁), K.eventually_le_blockSize ⌈max ϱ₁ ϱ₂⌉₊]
    with eMc hq hMc hϱ c₉ B₈ hd
  have hϱ' : max ϱ₁ ϱ₂ ≤ ((27 * L ^ eMc : ℕ) : ℝ) :=
    (Nat.ceil_le.1 hϱ).trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by norm_num))
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hd.one_le
  have hB₃ : 0 < max s.B₃ K.B₃ := lt_max_of_lt_left s.B₃_pos
  let ρ := min (min r₁ r₂) (1 / 2)
  have hρ : 0 < ρ := lt_min (lt_min hr₁ hr₂) one_half_pos
  let A := 5 * max s.B₃ K.B₃ * B₈
  have hA : 0 < A := by positivity
  refine ⟨⟨ρ, A, max Cg Cb, Cb, δ₂, CQ + 1, hρ, min_le_right _ _, hA.le, hCb, le_max_right _ _,
    hδ₂⟩, ?_⟩
  obtain ⟨c₁₀, C₁₄, hb⟩ := box_general hr hG K hK eMc hMc' hd
  intro M _ M₀' hM₀' a ha
  obtain rfl | hM := M.eq_zero_or_pos
  · exact ⟨1, one_pos, fun S _ _ _ _ _ _ _ hSM ↦ absurd hSM (pow_pos S.L_pos _).ne'⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  -- The numbers `e = (16 ℓ⁵)⁻¹`, `ℓ = 1600 M`, and `q`, with `|D²Φ_{1-ζ}(0)[δ, δ]| ≤ q κ ‖δ‖₂²`.
  let e : ℝ := (16 * (1600 * (M : ℝ)) ^ 5)⁻¹
  have he : 0 < e := by positivity
  let q : ℝ := Cb * (5 * (1600 * M) ^ 4) / ρ * N
  obtain ⟨γ₁, hγ₁, H₁⟩ := hq c₉ B₈ hd M (Nat.zero_le _) M₀' hM₀' a ha
  obtain ⟨γ₂, hγ₂, H₂⟩ := a.exists_box_expansion_bound L hM (c := A * (M : ℝ) ^ 6) (q := q)
    hδ₂ (by positivity) (by positivity) (lt_min (lt_min hε₁ hε₂) one_half_pos) he
  refine ⟨min (min γ₁ γ₂) (a.boxCouplingBound L M c₁₀),
    lt_min (lt_min hγ₁ hγ₂) (a.boxCouplingBound_pos L M _), ?_⟩
  intro S ĝ 𝔫 n ℓ P X V hSM hP h R
  obtain ⟨hup, hlow⟩ := H₁ S ĝ 𝔫 n ℓ P X V hSM hP
    (h.mono ((min_le_left _ _).trans (min_le_left _ _))) R
  have hS := h.minimiserSetting
  have hSL : S.L = L := hS.L_eq
  obtain ⟨hAε, hκe⟩ := H₂ h.isAdmissible hSL hSM h.κs_le
    (h.ref_le.trans ((min_le_left _ _).trans (min_le_right _ _))) n ℓ.ord_le
  have hsmall := h.isBoxSmall hb (by rw [hSL, hSM]; exact min_le_right _ _)
  have hbg := h.hasBoxBackground_of_isBoxSmall hb hsmall R
  have hp := (h.boxBackgroundProperty_of_isBoxSmall hb hsmall).plaqSmallOn R.perm
    fun μ ↦ decide (R.sign μ = 1)
  subst hSM hSL
  have hε := S.ε_pos n ℓ.ord_le
  -- The size `α = A M⁶ ε_n` bounds the plaquettes `5 B₈ M⁶ ε_n` of the background, times `B₃`.
  have hsize {B : ℝ} (hB : B ≤ max s.B₃ K.B₃) :
      B * (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n) ≤ A * (S.M : ℝ) ^ 6 * S.ε n := by
    calc _ ≤ max s.B₃ K.B₃ * (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n) := by gcongr
      _ = _ := by simp only [A]; ring
  have hp₁ : 5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n ≤ min ε₁ ε₂ := by
    simpa only [one_mul] using
      (hsize (s.one_le_B₃.trans (le_max_left _ _))).trans (hAε.trans (min_le_left _ _))
  obtain ⟨Φ, hΦ⟩ := HΦ S.toCubeSystem rfl eMc hS.eMc_le_mT hMc ((le_max_left _ _).trans hϱ')
    hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le h.isSmallOld.one_le _ _ h.isSmallOld.isFreeDataRegion _ _ hp
    (hp₁.trans (min_le_left _ _))
  rw [← hS.cubeTest_eq] at hΦ
  obtain ⟨Ψ, hΨ⟩ := HΨ eMc hMc ((le_max_right _ _).trans hϱ') S.toCubeSystem n ℓ P X 𝔫 R _ V hS
    h.isSmallOld hbg _ (by positivity) (hp₁.trans (min_le_right _ _)) hp
  have hcard : (#(ℓ.boxFreeBonds P X R) : ℝ) ≤ 5 * (1600 * S.M) ^ 4 := by
    exact_mod_cast h.isSmallOld.card_boxFreeBonds_le R
  refine ⟨_, Ψ, hΨ.isBoxExpansion hbg hΦ hρ
    ((min_le_left _ _).trans (min_le_right _ _)) ((min_le_left _ _).trans (min_le_left _ _))
    (by positivity) (hsize (le_max_right _ _)) (hsize (le_max_left _ _)) hCb (Real.exp_pos _).le
    (zero_le_one.trans hCg) (le_max_left _ _) hup (e := e)
    (fun δ hδ ↦ le_trans (le_of_eq ?_) (hlow δ hδ)) ?_ ?_⟩
  · congr 1
    simp only [e]
    field_simp
    norm_num
  · refine le_trans ?_ hκe
    have h₁ : A * (S.M : ℝ) ^ 6 * S.ε n + ρ ≤ 1 := by
      linarith [min_le_right (min r₁ r₂) (1 / 2), hAε.trans (min_le_right _ _)]
    calc _ ≤ Cb * 1 * Real.exp (-(3 * δ₂ * (S.M * S.R n))) * (5 * (1600 * S.M) ^ 4) / ρ * N := by
          gcongr
      _ = _ := by simp only [q]; ring
  · refine add_le_add_right (inv_le_one_of_one_le₀ ?_) _
    have : (1 : ℝ) ≤ S.M := by exact_mod_cast hM
    nlinarith [one_le_pow₀ (n := 5) (by linarith : (1 : ℝ) ≤ 1600 * S.M)]

end CoreLean.WilsonLoop
