module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.LastTestsConditions
public import CoreLean.WilsonLoop.Core.WilsonPartMoves

/-!
# `lem:wilson-configurations` for `γ` small

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:wilson-configurations`: "there is a number
`C_m`, which depends on `L` and `G` only, such that for `γ` small …".  `Core/WilsonPartMoves.lean`
has the lemma under the conditions `IsWilsonPartMoveSmall` on the numbers.  Here these hold at every
order `n` of every admissible system with a small last coupling, for `r_⋄ = ĝ_n^{1/2}` as in the
Core, also in the place of `ε`.

With `x = log ĝ_n⁻²` one has `r_⋄ = e^{-x/4}`.  The number of the stages is small against `x`, so
that `K_⋄^{N+1} ≤ K_⋄e^{x/8}` and `b₀` is at most a multiple of `e^{-x/8}`; and `R_n ≥ x²`, so that
the outer bonds of `c₁` contribute less than every power of `ĝ_n`.

**The order of the constants.**  First the numbers of `thm:minimiser` and `thm:background-field`,
the block size `M_c` and the numbers of the box, all of which depend on `L` and `G`; with them
`K_⋄`, `C_m` and `c₀`; then `a_⋆ ≤ c₀/2` and the bound `c_f` of the fields; then the constants of
the admissible system and the block size `M`; and `γ₀` last.

**The bounds of the pairs.**  (E1) and (E3) of `def:evaluation-pairs` bound the plaquettes and the
form in the layer `i` by `d_iρ_{0,i}` and `d_iρ_{1,i}`.  For `𝔈_n(Y; θρ)` the factor is
`d_i = θc_{n,i} ≤ 1` (`EvaluationRadii.scaledBounds`, `layerFactor_le_one`), and
`prop:chain-membership` has the radii `ρ_{0,i} = α_{0,i}/f` and `ρ_{1,i} = α_{1,i}/f` with `f ≥ 1`.
So the bounds are at most the radii `α_{0,i}` and `α_{1,i}` of the system, which
`def:admissible`(iv) gives as `ĝ_i` times powers of `log ĝ_i⁻²`.  They are at most their values at
`n`, for `γ` small.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsWilsonMoveConstants`: `lem:wilson-configurations` holds
  with given numbers, for `γ` small.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_isWilsonPartMoveSmall`: the smallness of the
  numbers.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isWilsonMoveConstants`: the lemma, for the
  numbers of `thm:minimiser`, of `thm:background-field` and of the box.

`Proof/WilsonConfigurationNumbers.lean` shows that all these numbers exist.

## Implementation notes

* **The plaquettes of the centres.**  The lemma compares the configurations at `P₀` and `P` through
  their centre, which is formed at the gauge field `U` and the fields `f`, and which is real.  The
  Core takes the configuration at `P₀` for it.  So a bound of the change of an action, as in
  `lem:wilson-tail-complex`, reads the plaquettes of the centre.  Their bound `t_X` in the units is
  that of `lem:label-data-real` at the centre: the centre of `c^{(0)}_X` is the minimiser at the
  real data `𝖵^{(0)}_X` which are formed with the averages of `U`, with `f` and with
  `ε = r_⋄ = ĝ_n^{1/2}` (`Label.AreSmallOld.IsLabelCentreAt`), so that
  `HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_le` bounds its plaquettes near the old
  region, from bounds of `U` and `f` and from this `ε`.  With `ε = r_⋄` the bound has terms
  `M⁷L^{-N}r_⋄` of the size `ĝ_n^{1/2}`, which are at most a multiple of `b₀`.  So it does not
  replace the bound with `ε = 2ρ_{0,n}` of `lem:component-hypotheses`(i) where the change of an
  action has the factor `g_n^{-2}` and no exponentially small factor, as in
  `prop:wilson-local-complex`.

## References

* Core, `lem:wilson-configurations`, `def:admissible`, `def:evaluation-pairs`,
  `prop:chain-membership`, `lem:label-data-real`, `lem:label-data-complex`,
  `lem:last-tests-conditions`.
-/

@[expose] public section

open Filter Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **`√t = e^{-x/4}`** for `x = log t⁻²`. -/
theorem sqrt_eq_exp_log_zpow {t : ℝ} (ht : 0 < t) :
    √t = Real.exp (-(1 / 4) * Real.log (t ^ (-2 : ℤ))) := by
  rw [Real.log_zpow, Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]
  push_cast
  ring_nf

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The size `b₀` is at most `K_⋄(1 + C₂₄M⁷) e^{-x/8}`**, `x = log ĝ_n⁻²`, for `γ` small (Core,
`lem:label-data-complex`, `def:admissible`), at every order `n` of every admissible system, with
`r_⋄ = ĝ_n^{1/2}` and the depth of `def:admissible`: the factor `K_⋄^{N+1}` is smaller than every
negative power of the coupling. -/
theorem eventually_labelMoveSize_le (hL : 1 < L) {Kc C₂₄ : ℝ}
    (hKc : 1 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, ∀ P : OperationParams, P.depth = S.depth a ĝ n →
        labelMoveSize S.toCubeSystem P Kc C₂₄ √(ĝ n) ≤ Kc * (1 + C₂₄ * (S.M : ℝ) ^ 7) *
          Real.exp (-(1 / 8) * Real.log (ĝ n ^ (-2 : ℤ))) := by
  filter_upwards [a.eventually_mul_depth_le_rpow hL (8 * Real.log Kc) one_pos]
    with γ hN S ĝ hS hg hSL n hn P hdep
  have hN := hN hS hg hSL n hn
  have hKN : Kc ^ P.depth * √(ĝ n) ≤ Real.exp (-(1 / 8) * Real.log (ĝ n ^ (-2 : ℤ))) := by
    rw [Real.rpow_one, ← hdep] at hN
    rw [← Real.exp_log (zero_lt_one.trans_le hKc), ← Real.exp_nat_mul,
      sqrt_eq_exp_log_zpow (hS.ref_pos hn), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  exact le_of_eq_of_le (by rw [labelMoveSize]; ring)
    (mul_le_mul_of_nonneg_left hKN (by positivity : 0 ≤ Kc * (1 + C₂₄ * (S.M : ℝ) ^ 7)))

/-- **The numbers of `lem:wilson-configurations` for `γ` small** (Core): for the constants `a` of an
admissible system, the blocking factor `L`, the block size `M`, and numbers `c₁₀, c, δ > 0`,
`K_⋄ ≥ 1`, `C₂₄, C_d ≥ 0`, `c₀`, `C_τ`, `A`, `p`, `A'` and `p'` there is `γ₀ > 0` such that the
conditions `IsWilsonPartMoveSmall` hold with `r_⋄ = ε = ĝ_n^{1/2}` at every order `n` of every
admissible system with `ĝ_k ≤ γ₀`, for the operation with the depth of `def:admissible`, for every
`0 ≤ ε_⋆ ≤ c₀` and for the bounds `α ≤ A ĝ_n(log ĝ_n⁻²)^p` and `τ ≤ A' ĝ_n(log ĝ_n⁻²)^{p'}` of the
plaquettes and of the form of a pair.  A pair of `𝔈_n(Y; θρ)` has these by (E1) and (E3) of
`def:evaluation-pairs`, with the radii of `def:admissible`(iv) (see the module docstring). -/
theorem exists_isWilsonPartMoveSmall (hL : 1 < L) (M : ℕ) {c₁₀ c Kc C₂₄ δ Cd : ℝ} (h₁₀ : 0 < c₁₀)
    (hc : 0 < c) (hKc : 1 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) (hδ : 0 < δ) (hCd : 0 ≤ Cd) (c₀ Cτ A p A' p' : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ (P : OperationParams), ∀ n ≤ S.k, P.depth = S.depth a ĝ n →
      ∀ {εs α τ : ℝ}, 0 ≤ εs → εs ≤ c₀ → 0 ≤ α → α ≤ couplingThreshold A p (ĝ n) →
        0 ≤ τ → τ ≤ couplingThreshold A' p' (ĝ n) →
        IsWilsonPartMoveSmall S.toCubeSystem n P c₁₀ c c₀ Kc C₂₄ Cτ δ Cd √(ĝ n) εs √(ĝ n) α τ := by
  -- a power of `x` times `e^{-bx}` is small
  have hexp (B q : ℝ) {b d : ℝ} (hb : 0 < b) (hd : 0 < d) :
      ∀ᶠ x : ℝ in atTop, B * (x ^ q * Real.exp (-b * x)) ≤ d := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero q b hb).const_mul B
    rw [mul_zero] at h
    exact h.eventually (ge_mem_nhds hd)
  have hr := a.two_le_r
  obtain ⟨γ₀, hγ₀, hm, hx, htail⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_labelMoveSize_le hL hKc hC₂₄).and
      ((a.eventually_forall_log_ref ((eventually_ge_atTop (1 : ℝ)).and
        (((hexp ((M : ℝ) ^ 16) 0 (by norm_num : (0 : ℝ) < 1 / 4) (by positivity : 0 < 5 * c₁₀)).and
          (hexp ((M : ℝ) ^ 5 * L) a.r (by norm_num : (0 : ℝ) < 1 / 4)
            (by positivity : 0 < 5 * c₁₀))).and
          (((hexp (C₂₄ * (M : ℝ) ^ 7) 0 (by norm_num : (0 : ℝ) < 1 / 4) hc).and
            (hexp (Kc * (1 + C₂₄ * (M : ℝ) ^ 7)) 0 (by norm_num : (0 : ℝ) < 1 / 8) hc)).and
          ((hexp (2 * (L : ℝ) ^ 2 * A) p (by norm_num : (0 : ℝ) < 1 / 4) one_pos).and
            (hexp (|Cτ| * A') p' (by norm_num : (0 : ℝ) < 1 / 4) one_pos)))))).and
      (a.eventually_forall_ref (eventually_mul_exp_le_couplingThreshold (Cd * c₀) 0 one_pos
        (by positivity : 0 < δ / 16) (one_lt_two.trans_le hr)))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P n hn hdep εs α τ hεs hεs₀ hα hαA hτ hτA ↦ ?_⟩
  obtain ⟨hx₁, ⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅, h₆⟩ := hx hS hg n hn
  have hm := hm hS hg hSL n hn P hdep
  have htail := htail hS hg n hn
  have ht := hS.ref_pos hn
  have hR := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx₁ (by linarith))
  have hRl := hS.log_rpow_le_R hn
  set x := Real.log (ĝ n ^ (-2 : ℤ)) with hxdef
  -- the coupling in terms of `x`
  have hlog : Real.log (ĝ n) = -(x / 2) := by rw [hxdef, Real.log_zpow]; push_cast; ring
  have ht' : ĝ n = Real.exp (-(1 / 4) * x) * Real.exp (-(1 / 4) * x) := by
    rw [← Real.exp_add, ← Real.exp_log ht, hlog]; ring_nf
  have hs : √(ĝ n) = Real.exp (-(1 / 4) * x) := sqrt_eq_exp_log_zpow ht
  set s := Real.exp (-(1 / 4) * x) with hsdef
  have hs₀ : 0 < s := Real.exp_pos _
  have hs₁ : s ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast (pow_pos S.L_pos _ : 0 < S.M)
  simp only [Real.rpow_zero, one_mul] at h₁ h₃ h₄
  -- the bounds of the pair
  have hthr (A p : ℝ) : couplingThreshold A p (ĝ n) = A * (x ^ p * s) * s := by
    rw [couplingThreshold, ← hxdef, ht']; ring
  rw [hthr] at hαA hτA
  -- the size `b₀`
  have hb : labelMoveSize S.toCubeSystem P Kc C₂₄ s ≤ c := by
    rw [hs, hSM] at hm
    exact hm.trans h₄
  rw [hs]
  exact {
    rc_pos := hs₀
    rc_le := le_rfl
    pow_mul_le := by rw [hSM]; exact h₁
    pow_mul_R_le := by
      rw [hSM]
      calc (M : ℝ) ^ 5 * S.R n * s ≤ (M : ℝ) ^ 5 * (L * x ^ a.r) * s := by
            rw [← hSL]; gcongr
        _ = (M : ℝ) ^ 5 * L * (x ^ a.r * s) := by ring
        _ ≤ _ := h₂
    box_le := by rw [hSM]; exact h₃
    labelMoveSize_le := hb
    plaq_nonneg := hα
    plaq_le := by
      rw [hSL]
      calc 2 * ((L : ℝ) ^ 2 * α) ≤ 2 * ((L : ℝ) ^ 2 * (A * (x ^ p * s) * s)) := by gcongr
        _ = 2 * (L : ℝ) ^ 2 * A * (x ^ p * s) * s := by ring
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    form_nonneg := hτ
    form_le := by
      calc Cτ * τ ≤ |Cτ| * τ := by gcongr; exact le_abs_self _
        _ ≤ |Cτ| * (A' * (x ^ p' * s) * s) := by gcongr
        _ = |Cτ| * A' * (x ^ p' * s) * s := by ring
        _ ≤ 1 * s := by gcongr
        _ = s := one_mul s
    star_nonneg := hεs
    star_le := hεs₀
    tail_le := by
      have h := htail _ (hRl.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hM))
      rw [couplingThreshold, Real.rpow_zero, one_mul, mul_one, ht'] at h
      calc Cd * εs * Real.exp (-(δ * (S.M * S.R n) / 16))
          ≤ Cd * c₀ * Real.exp (-(δ / 16 * (S.M * S.R n))) := by
            rw [show δ * (S.M * S.R n) / 16 = δ / 16 * (S.M * S.R n) by ring]
            gcongr
        _ ≤ s * s := h
        _ ≤ 1 * s := by gcongr
        _ ≤ (1 + C₂₄ * (S.M : ℝ) ^ 7) * s := by
            gcongr
            linarith [mul_nonneg hC₂₄ (pow_nonneg (zero_le_one.trans hM) 7)]
        _ ≤ _ := le_labelMoveSize hKc hC₂₄ hs₀.le }

/-- **A radius of a layer is at most its value at the order `n`** (Core, `def:admissible`(iv), the
proof of `lem:cascade-factor`(i)), at every order of every admissible system with a small last
coupling, for the bounds of the form `A ĝ_i(log ĝ_i⁻²)^p` with `A ≥ 0`. -/
theorem eventually_couplingThreshold_le_of_le {A : ℝ} (hA : 0 ≤ A) (p : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ i ≤ n,
        couplingThreshold A p (ĝ i) ≤ couplingThreshold A p (ĝ n) := by
  have h : ∀ᶠ g in 𝓝[>] (0 : ℝ), g < 1 ∧ g ≤ Real.exp (-p) :=
    nhdsWithin_le_nhds ((eventually_lt_nhds one_pos).and (eventually_le_nhds (Real.exp_pos _)))
  filter_upwards [a.eventually_forall_ref h] with γ hγ S ĝ hS hg n hn i hi
  obtain ⟨h₁, h₂⟩ := hγ hS hg n hn
  exact couplingThreshold_le_couplingThreshold hA (hS.ref_pos (hi.trans hn)) (hS.ref_mono hi hn)
    h₁ h₂

/-- **The radii of the layers are at most those of the order `n`** (Core, `def:admissible`(iv)), for
`γ` small: `α_{0,i} ≤ α_{0,n}` and `α_{1,i} ≤ α_{1,n}` for `i ≤ n`, by
`ParameterSystem.IsAdmissible.α₀_eq` and `ParameterSystem.IsAdmissible.α₁_eq`. -/
theorem eventually_α₀_le_and_α₁_le :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → ∀ n ≤ S.k, ∀ i ≤ n, S.α₀ i ≤ S.α₀ n ∧ S.α₁ i ≤ S.α₁ n := by
  filter_upwards [a.eventually_couplingThreshold_le_of_le a.Cα₀_pos.le a.q₀,
    a.eventually_couplingThreshold_le_of_le a.Cα₁_pos.le a.q₁] with γ h₀ h₁ S ĝ hS hg n hn i hi
  rw [hS.α₀_eq i (hi.trans hn), hS.α₀_eq n hn, hS.α₁_eq i (hi.trans hn), hS.α₁_eq n hn]
  exact ⟨h₀ hS hg n hn i hi, h₁ hS hg n hn i hi⟩

end AdmissibleConstants

section Main

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **The configurations of the Wilson part at two pairs, for `γ` small** (Core,
`lem:wilson-configurations`), as a property of the numbers `K` of `thm:minimiser`, `Kd` of
`thm:background-field`, `M_c = L^{eMc}`, `c₉`, `B₈` of `prop:free-data`, `C₂₄` of `prop:box-pair`,
`K_⋄` of `lem:label-data-complex`, and `C_m`, `c₀`.

For every `a_⋆ ≤ c₀/2` there is a bound `c_f > 0` of the fields, and for all constants `a` of an
admissible system and every `M` there is `γ₀ > 0`, with the following property at every order `n` of
every admissible system with `ĝ_k ≤ γ₀`, for the operation with the constant `a_⋆` and the depth of
`def:admissible`.  Let `P₀ = (𝐔₀, 𝐉₀)` and `P = (𝐔, 𝐉)` be pairs on `Y ⊇ 𝖻_X^{∼2}`, whose bases have
the same gauge field `U`, with the explicit conditions of `def:evaluation-pairs` for the new
sequence and with bounds in (E1) and (E3) of at most the radii `α_{0,i}` and `α_{1,i}` of the
layers.
Let the centres of the body be formed with `ε = r_⋄ = ĝ_n^{1/2}` at `U` and at real fields `f` of
`X` of size at most `c_f`, with data of `c₁` which are regular with a constant `ε_⋆ ≤ c₀`, for
example `ε_⋆ = 2a_⋆`, and let `c₁` be defined at both pairs.  Then each of the five configurations
at `P` is a move of its value at `P₀` of the size `C_m b₀` within `(7/4)MR_na_n` of `X`, with `b₀`
formed with `r_⋄`. -/
def MinimiserConstants.IsWilsonMoveConstants (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ) (c₉ B₈ C₂₄ Kc Cm c₀ : ℝ) : Prop :=
  ∀ aStar : ℝ, 0 < aStar → 2 * aStar ≤ c₀ → ∃ cf : ℝ, 0 < cf ∧
    ∀ (a : AdmissibleConstants) (M : ℕ), ∃ γ₀ > (0 : ℝ),
    ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ}, S.IsAdmissible a ĝ → S.M = M → ĝ S.k ≤ γ₀ →
    ∀ {hL : 28 ≤ S.L} {𝔫 : StageNumbers S.toCubeSystem G}, 𝔫.MinimiserSetting K hr hG eMc →
      𝔫.UsesAxialOrMeanTransports →
    ∀ {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams}
      {𝒳 : Finset (Finset (S.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
      {X : Finset (S.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      P.depth = S.depth a ĝ n →
    ∀ {Y : Finset (Site S.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U : SupportField G Y}
      {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {f : Finset (S.pi n ℓ.ord_le).Idx →
        Label.ComponentFields S.toCubeSystem n P.toOperationParams G}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG} {εs : ℝ}, 0 ≤ εs → εs ≤ c₀ →
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ √(ĝ n) εs (U.extend 1) →
    (∀ i (hi : i ≤ S.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ cf) →
    (∀ m hm, ‖(f X).starForms ℓ X m hm‖ ≤ cf) →
    ∀ {βd Br : ℝ} {bd : LayerBounds} {q₀ : PairOn N Y} {A₀ : Form1 N S.size}
      {F₀ : SecondEntryForms N S.size},
    IsLayerPairRep S.toCubeSystem G βd Br (h𝒳.chainNewSeq hL).Ω n bd q₀ U A₀ F₀ →
    (∀ i ≤ n, bd.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd.form i ≤ S.α₁ i) →
    ∀ {βd' Br' : ℝ} {bd' : LayerBounds} {q : PairOn N Y} {A' : Form1 N S.size}
      {F : SecondEntryForms N S.size},
    IsLayerPairRep S.toCubeSystem G βd' Br' (h𝒳.chainNewSeq hL).Ω n bd' q U A' F →
    (∀ i ≤ n, bd'.plaq i ≤ S.α₀ i) → (∀ i ≤ n, bd'.form i ≤ S.α₁ i) →
    ∀ {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N S.size},
    h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q₀.toConfig H₁ H₂ H₃ →
    h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) X 𝒵 f q.toConfig H₁' H₂' H₃' →
    h𝒳.AreWilsonPartMoves hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) hX 𝒵 f
      (Cm * labelMoveSize S.toCubeSystem P.toOperationParams Kc C₂₄ √(ĝ n)) q₀.toConfig q.toConfig
        H₁ H₂ H₃ H₁' H₂' H₃'

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers}

/-- **`lem:wilson-configurations` for `γ` small** (Core), for given numbers of `thm:minimiser`, of
`lem:support-moved-minimiser` and of the box: for `M_c` large there are `K_⋄, C_m ≥ 1` and `c₀ > 0`
with which the lemma holds. -/
theorem HasSupportMovedMinimiser.exists_isWilsonMoveConstants [ConnectedSpace G.carrier]
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL28 : 28 ≤ L) :
    ∃ ϱ : ℝ, ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc →
      ∀ {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc Cm c₀ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cm ∧ 0 < c₀ ∧
        K.IsWilsonMoveConstants hr hG Kd eMc c₉ B₈ C₂₄ Kc Cm c₀ := by
  obtain ⟨δ, ϱ, hδ, H⟩ := hS.exists_areWilsonPartMoves hK hL28
  refine ⟨ϱ, fun {eMc} hMc hϱ {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄} hc hb hc₁₀' hc₁₄ hC₂₄ hbox ↦ ?_⟩
  obtain ⟨Kc, Cm, Cτ, c₀, hKc, hCm, -, hc₀, H⟩ := H hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  refine ⟨Kc, Cm, c₀, hKc, hCm, hc₀, fun aStar ha ha₀ ↦ ?_⟩
  obtain ⟨c₁₀'', c, h₁₀, -, -, hc', H⟩ := H aStar ha ha₀
  refine ⟨c, hc', fun a M ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, hsm⟩ := a.exists_isWilsonPartMoveSmall (L := L) (by omega) M h₁₀ hc' hKc
    (zero_le_one.trans hC₂₄) hδ (zero_le_one.trans Kd.one_le_Cd) c₀ Cτ a.Cα₀ a.q₀ a.Cα₁ a.q₁
  obtain ⟨γ₂, hγ₂, hα⟩ := (eventually_mem_nhdsWithin.and a.eventually_α₀_le_and_α₁_le).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro S ĝ hS' hSM hg hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa hdep Y hY U R f 𝒵 εs hεs hεs₀ h𝒵 hB hA βd Br
    bd q₀ A₀ F₀ hq₀ hbα hbτ βd' Br' bd' q A' F hq hbα' hbτ' H₁ H₂ H₃ H₁' H₂' H₃' hdef₀ hdef
  obtain ⟨hg₁, hg₂⟩ := le_min_iff.1 hg
  have hn := ℓ.ord_le
  replace hα := hα hS' hg₂ n hn
  exact H h𝔫 h𝔱 hPa (hsm hS' h𝔫.L_eq hSM hg₁ P.toOperationParams n hn hdep hεs hεs₀
    (S.α₀_pos n hn).le (hS'.α₀_eq n hn).le (S.α₁_pos n hn).le (hS'.α₁_eq n hn).le) hY h𝒵 hB hA hq₀
    (fun i hi ↦ (hbα i hi).trans (hα i hi).1) (fun i hi ↦ (hbτ i hi).trans (hα i hi).2) hq
    (fun i hi ↦ (hbα' i hi).trans (hα i hi).1) (fun i hi ↦ (hbτ' i hi).trans (hα i hi).2)
    hdef₀ hdef

end Main

end CoreLean.WilsonLoop
