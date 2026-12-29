module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.Core.LastTests

/-!
# The conditions of the last tests at small couplings — `lem:last-tests-conditions`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) proves in `lem:last-tests-conditions` that the
conditions of `prop:last-tests` hold for every admissible system of parameters whose couplings are
small, at every order at which a component can be small and old.  With `x = log ĝ_n⁻²`, the depth
`N` is at most a logarithm of `x`, so that the thresholds `ε_i`, `h ≤ i ≤ n`, are at least
`(2 N)^{-1/2} ε_n`, and `L^{N₀-1} = R_{n₀+1} ≥ x^r` for the start depth `N₀`.

## Main statements

* `AdmissibleConstants.exists_isLastTestsCouplings`: the conditions for small couplings, at every block size `M`.
* `AdmissibleConstants.exists_isLastTestsSmall`: `lem:last-tests-conditions`.
* `MinimiserConstants.IsLastTestsConstants.exists_cascadeFunction_eq_one`: `prop:last-tests` at
  small couplings.

## References

* Core, `lem:last-tests-conditions`, `prop:last-tests`, `def:admissible`, `def:treated-components`.
-/

@[expose] public section

open Filter

open scoped Topology

namespace CoreLean.WilsonLoop

namespace ParameterSystem.IsAdmissible

variable {a : AdmissibleConstants} {S : ParameterSystem} {ĝ : ℕ → ℝ} (h : S.IsAdmissible a ĝ)
include h

/-- **`ε_n ≤ (2 (n - i))^{1/2} ε_i`** for `i < n ≤ k`, for `p₀ ≥ 0` and `log ĝ_n⁻² ≥ 0` (Core, the
proof of `lem:last-tests-conditions`). -/
theorem ε_le_sqrt_mul (hp₀ : 0 ≤ a.p₀) {i n : ℕ} (hin : i < n) (hn : n ≤ S.k)
    (hx : 0 ≤ Real.log (ĝ n ^ (-2 : ℤ))) : S.ε n ≤ √(2 * (n - i : ℕ)) * S.ε i := by
  rw [h.ε_eq n hn, h.ε_eq i (hin.le.trans hn)]
  refine (h.isCouplingSequence_ref.couplingThreshold_le_mul_sqrt a.β₀_pos.le a.A₀_pos.le hp₀ hin hn
    (h.ref_pos (hin.le.trans hn)) (h.ref_mono hin.le hn) hx).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (couplingThreshold_nonneg a.A₀_pos.le
    (h.ref_pos (hin.le.trans hn)).le (hx.trans (h.log_ref_anti hin.le hn)))
  rw [Real.sqrt_mul zero_le_two, Nat.cast_sub hin.le]
  gcongr
  linarith [a.β₀_le]

end ParameterSystem.IsAdmissible

namespace AdmissibleConstants

variable (a : AdmissibleConstants)

/-- **The conditions for small couplings** (Core, `lem:last-tests-conditions`): for constants `a` of `def:admissible` with `p₀ ≥ 0`, the numbers `L`, `M`, `a_⋆` and the constants `A`, `δ`, `c` of `IsLastTestsCouplings` there is `γ₀ > 0` such that the conditions
hold for every admissible system with `ĝ_k ≤ γ₀`, at every order `n` at which some component can be small and old, for the operation with the thresholds `δ'_n` and the depth of `def:admissible`. -/
theorem exists_isLastTestsCouplings (ha : 0 ≤ a.p₀) {L M : ℕ} (hL : 1 < L) {A δ c aStar : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (haStar : 0 < aStar) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.IsActive S.toCubeSystem n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
          S.IsLastTestsCouplings P A δ c n := by
  have hr : 1 < a.r := one_lt_two.trans_le a.two_le_r
  have hr0 : 0 < a.r := one_pos.trans hr
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hp : 0 < a.p₀ - a.p₁ := sub_pos.2 a.p₁_lt_p₀
  have hp2 : 0 < (a.p₀ - a.p₁) / 2 := half_pos hp
  -- the exponent of the lower bound of `4^{N₀-1}`
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (A * (M : ℝ) ^ 6) (by norm_num : (1 : ℝ) < 4)
  obtain ⟨γ₁, hγ₁, hbox⟩ := a.exists_box_smallness L M hc
  have hK1 : 0 < min aStar c := lt_min haStar hc
  have hthr (p A' : ℝ) : ∀ᶠ g in 𝓝[>] (0 : ℝ),
      A * (A' * couplingThreshold 1 p g) ≤ min aStar c / 2 := by
    have := (((tendsto_couplingThreshold 1 p).const_mul A').const_mul A)
    rw [mul_zero, mul_zero] at this
    exact this.eventually (ge_mem_nhds (half_pos hK1))
  obtain ⟨γ₂, hγ₂, hγ⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_mul_depth_le_rpow hL 2 hp).and ((a.eventually_mul_depth_le_rpow hL 2 two_pos).and
      ((a.eventually_forall_ref ((hthr a.p₀ ((M : ℝ) ^ 7 * a.A₀)).and (hthr a.p₁ a.A₁))).and
        ((a.eventually_forall_ref
          (eventually_mul_exp_le_couplingThreshold (A * aStar) a.p₀ a.A₀_pos hδ hr)).and
          (a.eventually_forall_log_ref ((eventually_ge_atTop 1).and
            (((tendsto_rpow_atTop hp2).eventually_ge_atTop (2 * A * (a.A₁ / a.A₀))).and
              ((eventually_ge_atTop (2 * A * (M : ℝ) ^ 7)).and
                ((tendsto_rpow_atTop hr0).eventually_ge_atTop ((L : ℝ) ^ T)))))))))))
    |>.exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ h hSL hSM hg P hPa n hn hact hN hδ'
  obtain ⟨hN₁, hN₂, hK, hexp, hlog⟩ := hγ
  have hg₂ := hg.trans (min_le_right _ _)
  replace hN₁ := hN₁ h hg₂ hSL n hn
  replace hN₂ := hN₂ h hg₂ hSL n hn
  obtain ⟨hKε, hKδ⟩ := hK h hg₂ n hn
  obtain ⟨hx, hx₁, hx₂, hx₃⟩ := hlog h hg₂ n hn
  replace hexp := fun i (hi : i ≤ S.k) ↦ hexp h hg₂ i hi
  clear hlog hK hγ₁ hγ₂
  rw [← hN] at hN₁ hN₂
  subst hSL hSM hPa
  set x := Real.log (ĝ n ^ (-2 : ℤ)) with hxdef
  have hx0 : 0 < x := one_pos.trans_le hx
  have hM1 : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hM₂1 : (1 : ℝ) ≤ S.M₂ := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hεn := S.ε_pos n hn
  have hδn := P.δ'_pos n
  have hdep : (1 : ℝ) ≤ P.depth := by exact_mod_cast P.one_le_depth
  have hold : n - P.oldOrder n = P.depth := by
    have := hact.depth_lt
    rw [OperationParams.oldOrder]
    omega
  -- `ε_n ≤ (2 N)^{1/2} ε_i`
  have hεi (i : ℕ) (hi : P.oldOrder n ≤ i) (hin : i ≤ n) : S.ε n ≤ √(2 * P.depth) * S.ε i := by
    rcases hin.eq_or_lt with rfl | hlt
    · exact le_mul_of_one_le_left hεn.le (Real.one_le_sqrt.2 (by linarith))
    · refine (h.ε_le_sqrt_mul ha hlt hn hx0.le).trans ?_
      have := (S.ε_pos i (hin.trans hn)).le
      gcongr
      omega
  -- the exponential bounds
  have hexp' (i : ℕ) (hi : i ≤ S.k) {ρ : ℝ} (hρ : (S.R i : ℝ) ≤ ρ) :
      A * P.aStar * Real.exp (-(δ * ρ)) ≤ S.ε i := by
    rw [h.ε_eq i hi]
    exact hexp i hi ρ ((h.log_rpow_le_R hi).trans hρ)
  have hstart := hact.isStartDepth
  have hbase : x ^ a.r ≤ (S.L : ℝ) ^ (P.startDepth S.toCubeSystem n - 1) := by
    have hi : n - P.startDepth S.toCubeSystem n + 1 ≤ n := by
      have := hstart.1
      have := hstart.2.1
      have := hact.depth_lt
      omega
    have := h.log_rpow_le_R (hi.trans hn)
    rw [← hstart.2.2, Nat.cast_pow] at this
    exact (Real.rpow_le_rpow hx0.le (h.log_ref_anti hi hn) hr0.le).trans this
  exact
    { isBoxSmall := hbox h rfl rfl (hg.trans (min_le_left _ _)) n hn
      exp_R_le := by
        rw [mul_assoc δ]
        exact hexp' n hn (le_mul_of_one_le_left (Nat.cast_nonneg _) hM₂1)
      K1 := by
        have h₁ : couplingThreshold 1 a.p₀ (ĝ n) * a.A₀ = S.ε n := by
          rw [h.ε_eq n hn, mul_comm, mul_couplingThreshold, mul_one]
        have h₂ : a.A₁ * couplingThreshold 1 a.p₁ (ĝ n) = P.δ' n := by
          rw [hδ', opThreshold, mul_couplingThreshold, mul_one]
        rw [h₂] at hKδ
        rw [mul_assoc, mul_comm a.A₀, h₁] at hKε
        rw [mul_add]
        linarith
      K2 := fun i hi hin ↦ by
        have hεi' := (S.ε_pos i (hin.trans hn)).le
        have hw₁ : √(2 * (P.depth : ℝ)) ≤ x ^ ((a.p₀ - a.p₁) / 2) := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, hN₁.trans_eq ?_⟩
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          norm_num
        have hw₂ : √(2 * (P.depth : ℝ)) ≤ x :=
          Real.sqrt_le_iff.2 ⟨hx0.le, by simpa using hN₂⟩
        have hδε : P.δ' n = a.A₁ / a.A₀ * (x ^ (a.p₀ - a.p₁))⁻¹ * S.ε n := by
          rw [hδ', opThreshold, h.ε_eq n hn, couplingThreshold, couplingThreshold, ← hxdef,
            Real.rpow_sub hx0]
          have := a.A₀_pos.ne'
          field_simp
        have h₁ : A * P.δ' n ≤ 1 / 2 * S.ε i := by
          have hsplit : x ^ (a.p₀ - a.p₁) =
              x ^ ((a.p₀ - a.p₁) / 2) * x ^ ((a.p₀ - a.p₁) / 2) := by
            rw [← Real.rpow_add hx0, add_halves]
          have hy : 0 < x ^ ((a.p₀ - a.p₁) / 2) := by positivity
          set y := x ^ ((a.p₀ - a.p₁) / 2)
          have hA₁ := a.A₁_pos
          have hA₀ := a.A₀_pos
          calc A * P.δ' n = A * (a.A₁ / a.A₀) * (y * y)⁻¹ * S.ε n := by rw [hδε, hsplit]; ring
            _ ≤ A * (a.A₁ / a.A₀) * (y * y)⁻¹ * (y * S.ε i) := by
                gcongr
                exact (hεi i hi hin).trans (by gcongr)
            _ = A * (a.A₁ / a.A₀) / y * S.ε i := by field_simp
            _ ≤ 1 / 2 * S.ε i := by
                refine mul_le_mul_of_nonneg_right ?_ hεi'
                rw [div_le_iff₀ hy]
                linarith
        have h₂ : A * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n) ≤ 1 / 2 * S.ε i := by
          have hLN : x * x ≤ (S.L : ℝ) ^ P.depth := by
            calc x * x = x ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
              _ ≤ x ^ a.r := Real.rpow_le_rpow_of_exponent_le hx a.two_le_r
              _ ≤ _ := hbase.trans (pow_le_pow_right₀ hL'.le (by have := hstart.2.1; omega))
          calc A * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n)
              ≤ A * ((S.M : ℝ) ^ 7 * (x * x)⁻¹ * (x * S.ε i)) := by
                gcongr
                exact (hεi i hi hin).trans (by gcongr)
            _ = A * (S.M : ℝ) ^ 7 / x * S.ε i := by field_simp
            _ ≤ 1 / 2 * S.ε i := by
                refine mul_le_mul_of_nonneg_right ?_ hεi'
                rw [div_le_iff₀ hx0]
                linarith
        rw [mul_add]
        linarith
      K3 := fun i hi hin ↦ by
        rw [mul_assoc δ]
        refine hexp' i (hin.trans hn) ?_
        calc (S.R i : ℝ) ≤ S.R (P.oldOrder n) := by
              exact_mod_cast S.toCubeSystem.R_anti hi (hin.trans hn)
          _ ≤ _ := le_mul_of_one_le_left (Nat.cast_nonneg _) hM1
      K4 := fun i _ hin ↦ by
        refine (h.ε_le_sqrt_mul ha hin hn hx0.le).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (S.ε_pos i (hin.le.trans hn)).le
        have h2 : (2 : ℝ) ≤ S.L := by exact_mod_cast hL
        refine le_trans ?_ (pow_le_pow_left₀ zero_le_two h2 _)
        generalize n - i = m
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        have h4 := one_add_mul_le_pow (a := (3 : ℝ)) (by norm_num) m
        rw [show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 m, pow_mul] at h4
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      K5_startDepth := by
        refine hT.le.trans (pow_le_pow_right₀ (by norm_num) ?_)
        exact (pow_le_pow_iff_right₀ hL').1 (hx₃.trans hbase) }

/-- **The conditions of the last tests at small couplings** (Core, `lem:last-tests-conditions`): for
constants `a` of `def:admissible` with `p₀ ≥ 0`, the numbers `L`, `M`, `a_⋆` and the constants `A`,
`δ`, `c` of `IsLastTestsSmall` with `A M⁶ e^{-δM} ≤ 1` there is `γ₀ > 0` such that the conditions
hold for every admissible system with `ĝ_k ≤ γ₀`, at every order `n` at which some component can be
small and old, for the operation with the thresholds `δ'_n` and the depth of `def:admissible`. -/
theorem exists_isLastTestsSmall (ha : 0 ≤ a.p₀) {L M : ℕ} (hL : 1 < L) {A δ c aStar : ℝ}
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (haStar : 0 < aStar)
    (hM : A * (M : ℝ) ^ 6 * Real.exp (-(δ * M)) ≤ 1) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
        P.IsActive S.toCubeSystem n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n →
          S.IsLastTestsSmall P A δ c n := by
  obtain ⟨γ₀, hγ₀, H⟩ := a.exists_isLastTestsCouplings ha (L := L) (M := M) hL hA hδ hc haStar
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hγ P hPa n hn hact hN hδ' ↦ ⟨H hS hSL hSM hγ P hPa n hn hact hN hδ', ?_⟩⟩
  rwa [hSM]

end AdmissibleConstants

/-- **The last tests at small couplings** (Core, `prop:last-tests` with
`lem:last-tests-conditions`): for constants at which `prop:last-tests` holds
(`IsLastTestsConstants`), constants `a` of `def:admissible` with `p₀ ≥ 0` and a block size `M` with
`A M⁶ e^{-δM} ≤ 1` there is `γ₀ > 0` such that for every admissible system with `ĝ_k ≤ γ₀` and
`κ_s ≤ ¼`, the operation with the threshold `δ'_n` and the depth of `def:admissible`, and `X` small
and old, `U^{(N)}_{n,X}` is defined and `χ^{(N)}_X = 1` at all data at which `χ_{n,Λ} χ' χ_{h,1/2}`
and the test function `χ_n` of the label on the cubes of `X ∩ Ω_n^{∼4}` do not vanish. -/
theorem MinimiserConstants.IsLastTestsConstants.exists_cascadeFunction_eq_one {N : ℕ}
    {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
    {c₉ aStar A δ c : ℝ} (h : K.IsLastTestsConstants hr hG eMc c₉ aStar A δ c) (hL : 1 < L)
    (hA : 0 ≤ A) (hδ : 0 < δ) (hc : 0 < c) (haStar : 0 < aStar) (a : AdmissibleConstants)
    (ha : 0 ≤ a.p₀) {M : ℕ} (hM : A * (M : ℝ) ^ 6 * Real.exp (-(δ * M)) ≤ 1) :
    ∃ γ₀ > (0 : ℝ), ∀ (S : ParameterSystem) (ĝ : ℕ → ℝ), S.IsAdmissible a ĝ → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ (hL : 28 ≤ S.L) (𝔫 : StageNumbers S.toCubeSystem G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ (n : ℕ) (ℓ : Label S.toCubeSystem n) (P : ROperationParams)
      (X : Finset (S.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X),
      𝔫.HasSystemNumbers n → S.κs ≤ 1 / 4 → P.aStar = aStar → P.depth = S.depth a ĝ n →
      P.δ' n = a.opThreshold ĝ n →
    ∀ (R : SignedPerm (Fin 4)) (W : Data G S.toScales),
      hX.boxFactor hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) W ≠ 0 → ℓ.IsBoxTested P X 𝔫 (W n) →
      hX.IsStageRegular hL 𝔫 P.depth W ∧ hX.cascadeFunction hL 𝔫 P.depth W = 1 := by
  obtain ⟨γ₀, hγ₀, hsmall⟩ := a.exists_isLastTestsSmall ha hL hA hδ hc haStar hM
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa hN hδ' ↦ ?_⟩
  exact h S hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa
    (hsmall hS h𝔫.L_eq hSM hg P hPa n ℓ.ord_le hX.isActive hN hδ')

end CoreLean.WilsonLoop
