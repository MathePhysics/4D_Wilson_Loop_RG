module

public import CoreLean.WilsonLoop.Core.BoxFreeBonds
public import CoreLean.WilsonLoop.Core.FreeDataAction
public import CoreLean.WilsonLoop.Core.FreeDataPropertyAt
public import CoreLean.WilsonLoop.Core.FreeHessian

/-!
# The constants of `prop:free-data`

The conclusions of Core `prop:free-data` at one outer field
(`CubeTestParams.IsFreeDataAction.freeDataProperty`) need inequalities between the numbers of
`lem:data-action`, `lem:free-hessian` and `thm:minimiser`, the size `M` of the box, the bound `ε` of
the plaquettes and the smallness `s = c₉ M⁻¹⁰`. With `ℓ = 100 M` the radius of the ball is a
multiple of `ℓ⁻⁶` and the critical field is at most a multiple of `ℓ⁶ ε`, so that they hold for a
fixed `B₈` and every small `c₉`, uniformly in the cube system.

## Main statements

* `CubeTestParams.IsFreeDataAction.exists_eventually_freeDataProperty`: the conclusions at one
  outer field for every small `c₉`, uniformly.
* `MinimiserConstants.IsFreeHessianNumbers.eventually_le_re`: the smallness conditions of
  `lem:free-hessian` follow from those of `prop:free-data`.
* `SupportNumbers.eventually_isFreeDataConstants`: the numbers `c₉`, `B₈` of the proposition, with
  closed critical small fields.

## References

Core, `prop:free-data`, "The gradient", "The contraction", "The orbit"; `lem:free-hessian`,
`eq:free-hessian-smallness`.
-/

@[expose] public section

open Filter Topology Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {r : ℝ}

/-- A multiple of a small positive number is below a positive bound. -/
private theorem eventually_mul_le (X : ℝ) {Y : ℝ} (hY : 0 < Y) : ∀ᶠ c : ℝ in 𝓝[>] 0, c * X ≤ Y := by
  have h : Tendsto (fun c : ℝ ↦ c * X) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun c : ℝ ↦ c * X := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact h.eventually (Iic_mem_nhds hY)

/-- **`prop:free-data` at one outer field, with uniform constants** (Core): for the numbers `r₀`,
`Cg`, `b` of the least action (`α ≤ b ε`) and the lower bound `(8 ℓ⁴)⁻¹` of `lem:free-hessian`,
`ℓ = 100 M`, there is `B₈` such that for every small `c₉` the conclusions hold at every cube system,
region and outer field with `B₈ M¹⁶ ε ≤ c₉`. -/
theorem CubeTestParams.IsFreeDataAction.exists_eventually_freeDataProperty {r₀ Cg b a₁ : ℝ}
    (hr₀ : 0 < r₀) (hCg : 1 ≤ Cg) (hb : 1 ≤ b) (hr : 0 < r) (ha₁ : 0 < a₁) :
    ∃ B₈ : ℝ, 1 ≤ B₈ ∧ ∀ᶠ c₉ : ℝ in 𝓝[>] 0, ∀ {C : CubeSystem} {P : CubeTestParams C G}
      {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
      {m R₁ : ℕ} {V V₀ : GField G (C.cellNum n)} {ε B₃ : ℝ}
      {Φ : (Fin 4 × Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ) → ℂ},
      P.r = r → P.a₁v = a₁ → P.IsFreeDataAction 𝔱 n hn Z Λ m R₁ V (b * ε) r₀ Cg Φ →
      C.IsFreeDataRegion n hn Z Λ →
      (P.freeSeq n hn Z).MinimiserUniquenessHyp P.hr Z P.hG P.a₀v P.a₁v B₃ →
      V ∈ GField.extensions (C.bondsMeeting n hn Λ) V₀ → C.PlaqSmallOn n hn Z ε V →
      (∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace P.hG,
        (∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ) → (∀ b ∈ C.entryBonds n hn Λ, δ b = 0) →
        (8 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
          (P.freeHessian 𝔱 n hn Z m R₁ V δ).re) →
      B₈ * (C.M : ℝ) ^ 16 * ε ≤ c₉ →
      P.FreeDataProperty 𝔱 n hn Z Λ V₀ V ε (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₈ := by
  let q := Real.sqrt (2 * N)
  let w := Real.sqrt N
  have hq : 1 ≤ q := Real.one_le_sqrt.2 (by
    have : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
    linarith)
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  have hq₀ : 0 < q := one_pos.trans_le hq
  -- the radius of the polydisc, the bound of the gradient, the radius of the ball
  let ρ := min r₀ (1 / 20) / q
  have hρ : 0 < ρ := div_pos (lt_min hr₀ (by norm_num)) hq₀
  have hqρ : q * ρ = min r₀ (1 / 20) := mul_div_cancel₀ _ hq₀.ne'
  let Γ₀ := 3 * Cg * (b + q * ρ) * q
  have hΓ₀ : 0 < Γ₀ := by positivity
  let a₀ := min (ρ / 4) (ρ ^ 2 / (144 * Γ₀))
  have ha₀ : 0 < a₀ := lt_min (by positivity) (by positivity)
  let A := 48 * Cg * (b + q) * q
  have hA : 1 ≤ A := by
    have h₁ : 1 ≤ Cg * (b + q) := one_le_mul_of_one_le_of_one_le hCg (by linarith)
    have h₂ : 1 ≤ Cg * (b + q) * q := one_le_mul_of_one_le_of_one_le h₁ hq
    have : A = 48 * (Cg * (b + q) * q) := by simp only [A]; ring
    linarith
  let B₈ := 2 * (1 + 4 * (q * A)) * 100 ^ 6
  have hB₈ : 1 ≤ B₈ := by
    have : 0 ≤ q * A := by positivity
    simp only [B₈]
    nlinarith
  refine ⟨B₈, hB₈, ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_mul_le 1 one_pos, eventually_mul_le 1 ha₁,
    eventually_mul_le (4 * 100 ^ 2 * w) hr, eventually_mul_le (A * 100 ^ 12) ha₀,
    eventually_mul_le (24 * w * 100 ^ 10) ha₀] with c hc hc₁ hca hcr hcA hcw
  intro C P 𝔱 n hn Z Λ m R₁ V V₀ ε B₃ Φ hPr hPa h hR H hV hVε hκ hBε
  have hc₀ : 0 < c := hc
  have hε₀ : 0 ≤ ε := hR.plaqSmallOn_nonneg hVε
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hM₀ : (0 : ℝ) < C.M := one_pos.trans_le hM
  set M : ℝ := (C.M : ℝ)
  let ℓ := 100 * M
  have hℓ : 1 ≤ ℓ := by simp only [ℓ]; linarith
  have hℓ₀ : 0 < ℓ := one_pos.trans_le hℓ
  have hcast : ((100 * C.M : ℕ) : ℝ) = ℓ := by simp only [ℓ, M]; push_cast; ring
  -- the powers of `M` in front of `ε`
  have hMε : M ^ 16 * ε ≤ c :=
    (le_mul_of_one_le_left (by positivity) hB₈).trans ((mul_assoc _ _ _).symm.trans_le hBε)
  have hpow {k : ℕ} (hk : k ≤ 16) : M ^ k * ε ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) hε₀).trans hMε
  have hε₁ : ε ≤ 1 := by
    have := hpow (Nat.zero_le 16)
    linarith
  -- the smallness of the extensions
  let s := c * M⁻¹ ^ 10
  have hsM : s * M ^ 10 = c := by
    simp only [s]
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hM₀.ne', one_pow, mul_one]
  have hs₀ : 0 < s := by positivity
  have hs (k : ℕ) (hk : k ≤ 10) : M ^ k * s ≤ c := by
    rw [← hsM, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hk) hs₀.le
  have hcard : Real.sqrt #(C.bondsMeeting n hn Λ) ≤ 3 * ℓ ^ 2 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    calc (#(C.bondsMeeting n hn Λ) : ℝ) ≤ ((8 * (100 * C.M) ^ 4 : ℕ) : ℝ) := by
          exact_mod_cast hR.card_bondsMeeting_le
      _ = 8 * ℓ ^ 4 := by simp only [ℓ, M]; push_cast; ring
      _ ≤ (3 * ℓ ^ 2) ^ 2 := by nlinarith [pow_pos hℓ₀ 4]
  have hcoer := h.isCoerciveHolomorphic (zero_le_one.trans hCg) (by positivity) hρ.le
    (hqρ.le.trans (min_le_left _ _)) hκ
  let a := a₀ / ℓ ^ 6
  let σ := A * ℓ ^ 6 * ε
  have hσε : ε ≤ σ := by
    refine le_mul_of_one_le_left hε₀ (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hℓ))
  have hσa : σ ≤ a := by
    refine (le_div_iff₀ (by positivity)).2 ?_
    calc σ * ℓ ^ 6 = A * 100 ^ 12 * (M ^ 12 * ε) := by simp only [σ, ℓ]; ring
      _ ≤ A * 100 ^ 12 * c := by gcongr; exact hpow (by norm_num)
      _ ≤ a₀ := by linarith
  have hσB : ε + 4 * (q * σ) ≤ B₈ / 2 * M ^ 6 * ε := by
    have h₁ : ε ≤ ℓ ^ 6 * ε := le_mul_of_one_le_left hε₀ (one_le_pow₀ hℓ)
    calc ε + 4 * (q * σ) ≤ ℓ ^ 6 * ε + 4 * (q * σ) := by gcongr
      _ = B₈ / 2 * M ^ 6 * ε := by simp only [σ, B₈, ℓ]; ring
  have hBs : B₈ * M ^ 6 * ε ≤ s := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hM₀ 10)
    rw [hsM]
    exact le_trans (le_of_eq (by ring)) hBε
  have haρ : 3 * a < ρ := by
    have h₁ : a ≤ a₀ := div_le_self ha₀.le (one_le_pow₀ hℓ)
    have h₂ : a₀ ≤ ρ / 4 := min_le_left _ _
    linarith
  refine h.freeDataProperty (a := a) (σ := σ) hR H hV hVε hcoer (by positivity) haρ ?_
    (hqρ.le.trans (min_le_left _ _)) (hqρ.le.trans (min_le_right _ _)) hσε hσa ?_ ?_ ?_ ?_ ?_ ?_
  · -- the gradient on the ball
    have h₁ : Cg * (b * ε + q * ρ) * (Real.sqrt #(C.bondsMeeting n hn Λ) * q) ≤ Γ₀ * ℓ ^ 2 := by
      calc _ ≤ Cg * (b * 1 + q * ρ) * (3 * ℓ ^ 2 * q) := by gcongr
        _ = Γ₀ * ℓ ^ 2 := by simp only [Γ₀]; ring
    have h₂ : a₀ * (144 * Γ₀) ≤ ρ ^ 2 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    calc _ ≤ 18 * (Γ₀ * ℓ ^ 2) * a := by gcongr
      _ = (8 * ℓ ^ 4)⁻¹ * (a₀ * (144 * Γ₀)) := by simp only [a]; field_simp; ring
      _ ≤ _ := by gcongr
  · -- the gradient at the fields which vanish on the box
    intro y hy
    have hp : ‖((0 : (bondForm P.hG (C.freeBonds n hn Λ)).WithInner), y)‖ ≤ ε :=
      max_le (norm_zero.trans_le hε₀) hy
    have hεa : ε ≤ ρ := (hσε.trans hσa).trans (by linarith [(by positivity : 0 ≤ a)])
    refine (h.norm_partialDual_le (zero_le_one.trans hCg) (by positivity)
      ((mul_le_mul_of_nonneg_left (hp.trans hεa) hq₀.le).trans
        (hqρ.le.trans (min_le_left _ _)))).trans ?_
    calc _ ≤ Cg * (b * ε + q * ε) * (3 * ℓ ^ 2 * q) := by gcongr
      _ = (8 * ℓ ^ 4)⁻¹ * σ / 2 := by simp only [σ, A]; field_simp; ring
  · rw [hPa]
    have := hs 0 (by norm_num)
    linarith
  · rw [hPr, hcast]
    calc w * (4 * ℓ ^ 2 * s) = 4 * 100 ^ 2 * w * (M ^ 2 * s) := by simp only [ℓ]; ring
      _ ≤ 4 * 100 ^ 2 * w * c := by gcongr; exact hs 2 (by norm_num)
      _ ≤ r := by linarith
  · rw [hcast]
    refine (le_div_iff₀ (by positivity)).2 ?_
    calc _ ≤ 3 * ℓ ^ 2 * (2 * (w * (4 * ℓ ^ 2 * s))) * ℓ ^ 6 := by
          gcongr
          linarith [Real.pi_le_four]
      _ = 24 * w * 100 ^ 10 * (s * M ^ 10) := by simp only [ℓ]; ring
      _ ≤ a₀ := by rw [hsM]; linarith
  · refine lt_of_le_of_lt (hσB.trans ?_) (half_lt_self hs₀)
    linarith
  · refine hσB.trans ?_
    have : 0 ≤ B₈ * M ^ 6 * ε := by positivity
    linarith

variable {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **The conditions `eq:free-hessian-smallness` follow from those of `prop:free-data`** for every
small `c₉` (Core, `prop:free-data`): at an outer field `V` with plaquettes at most `ε`, where
`M¹⁶ ε ≤ c₉` and `M⁵ R_n ε ≤ c₉`. -/
theorem MinimiserConstants.IsFreeHessianNumbers.eventually_le_re {eMc m R₁ : ℕ}
    {c : FreeHessianNumbers} (h : K.IsFreeHessianNumbers hr hG eMc m R₁ c) (hr₀ : 0 < r) :
    ∀ᶠ c₉ : ℝ in 𝓝[>] 0, ∀ C : CubeSystem, C.L = L → ∀ heMc : eMc ≤ C.mT, eMc ≤ C.eM₂ →
      ∀ (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k), 1 ≤ n →
      ∀ Z Λ : Finset (Site C.size), C.IsFreeDataRegion n hn Z Λ →
      ∀ (V : GField G (C.cellNum n)) (ε : ℝ), C.PlaqSmallOn n hn Z ε V →
      (C.M : ℝ) ^ 16 * ε ≤ c₉ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₉ →
      ∀ δ : Fin 4 × Site (C.cellNum n) → LieSpace hG,
        (∀ b, δ b ≠ 0 → b ∈ C.bondsMeeting n hn Λ) → (∀ b ∈ C.entryBonds n hn Λ, δ b = 0) →
        (8 * (100 * (C.M : ℝ)) ^ 4)⁻¹ * ∑ b, ‖δ b‖ ^ 2 ≤
          ((K.cubeTestParams hr hG C eMc heMc).freeHessian 𝔱 n hn Z m R₁ V δ).re := by
  let w := Real.sqrt N
  let S := summationC1 L (1 / 2) c.δ₁
  have hw : 0 ≤ w := Real.sqrt_nonneg _
  filter_upwards [self_mem_nhdsWithin,
    eventually_mul_le (500 * w) (lt_min (mul_pos (one_pos.trans_le c.one_le_Cd) c.εs_pos) hr₀),
    eventually_mul_le (|16 * (8 * w * c.B₁ * S)| * (500 * w * c.B₆ + K.B₃) * 100 ^ 4) c.a₂_pos,
    eventually_mul_le 1 c.εs_pos] with c₉ hc h₁ h₂ h₃
  intro C hCL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR V ε hV hε hεR
  have hε₀ := hR.plaqSmallOn_nonneg hV
  have hB := K.B₃_pos.le
  have hB₆ := c.B₆_nonneg
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
  have hpow {k : ℕ} (hk : k ≤ 16) : (C.M : ℝ) ^ k * ε ≤ c₉ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) hε₀).trans hε
  have hMR : (C.M : ℝ) * C.R n * ε ≤ c₉ := by
    refine le_trans ?_ hεR
    gcongr
    exact le_self_pow₀ hM (by norm_num)
  refine h.le_re_freeHessian C hCL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR V ε hV ?_ ?_ ?_
  · calc _ = 500 * w * (C.M * C.R n * ε) := by simp only [w]; ring
      _ ≤ 500 * w * c₉ := by gcongr
      _ ≤ _ := by linarith
  · calc _ ≤ |16 * (8 * w * c.B₁ * S)| * (500 * w * c.B₆ * C.M * C.R n + K.B₃) *
          (100 * (C.M : ℝ)) ^ 4 * ε := by gcongr; exact le_abs_self _
      _ = |16 * (8 * w * c.B₁ * S)| * (500 * w * c.B₆ * ((C.M : ℝ) ^ 5 * C.R n * ε) +
          K.B₃ * ((C.M : ℝ) ^ 4 * ε)) * 100 ^ 4 := by ring
      _ ≤ |16 * (8 * w * c.B₁ * S)| * (500 * w * c.B₆ * c₉ + K.B₃ * c₉) * 100 ^ 4 := by
          gcongr
          exact hpow (by norm_num)
      _ ≤ _ := by linarith
  · have := hpow (Nat.zero_le 16)
    linarith

/-- **The numbers `c₉`, `B₈` of `prop:free-data`, with closed critical small fields** (Core): for
the numbers `s` of `thm:support` and `K` of `thm:minimiser` beyond their thresholds, and every large
block size `M_c` at which `lem:free-hessian` holds, there is `B₈` which serves every small `c₉`. -/
theorem SupportNumbers.eventually_isFreeDataConstants [ConnectedSpace G.carrier]
    (s : SupportNumbers hG L) (hL : 28 ≤ L)
    (hk : K.IsMinimalOrbit hr hG) (hs : s.thresholds.Holds K) {c : FreeHessianNumbers}
    (hc : ∀ᶠ eMc in atTop, K.IsFreeHessianNumbers hr hG eMc s.m₁ s.R₁ c) :
    ∀ᶠ eMc in atTop, ∃ B₈ : ℝ, ∀ᶠ c₉ : ℝ in 𝓝[>] 0,
      K.IsFreeDataConstants hr hG eMc c₉ B₈ ∧ K.IsCriticalClosedConstants hr hG eMc c₉ := by
  obtain ⟨ε₀, r₀, Cg, ϱ, hε₀, hr₀, hCg, HΦ⟩ := s.exists_isFreeDataAction hL hk hs
  obtain ⟨B₈, hB₈, HB⟩ := CubeTestParams.IsFreeDataAction.exists_eventually_freeDataProperty
    (G := G) hr₀ hCg s.one_le_B₃ hr.pos K.a₁v_pos
  filter_upwards [hc, K.eventually_le_blockSize (max (L * K.R₂ * K.M₁) ⌈ϱ⌉₊)] with eMc hH hMc
  obtain ⟨hMc, hϱ⟩ := max_le_iff.1 hMc
  have hϱ' : ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) :=
    (Nat.le_ceil ϱ).trans (by exact_mod_cast hϱ.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  refine ⟨B₈, ?_⟩
  filter_upwards [self_mem_nhdsWithin, HB, hH.eventually_le_re hr.pos, eventually_mul_le 1 hε₀]
    with c₉ hc₉ HB hκ hc₀
  have hpos : 0 < c₉ := hc₉
  rw [mul_one] at hc₀
  constructor
  · refine ⟨hpos, hB₈, fun C hCL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR V Ve ε hVe hVε hε hεR ↦ ?_⟩
    have hε₁ := hR.plaqSmallOn_nonneg hVε
    have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
    have hMε : (C.M : ℝ) ^ 16 * ε ≤ c₉ :=
      (le_mul_of_one_le_left (by positivity) hB₈).trans ((mul_assoc _ _ _).symm.trans_le hε)
    have hεε : ε ≤ ε₀ :=
      ((le_mul_of_one_le_left hε₁ (one_le_pow₀ hM)).trans hMε).trans hc₀
    obtain ⟨Φ, hΦ⟩ := HΦ C hCL eMc heMc hMc hϱ' hM₂ 𝔱 n hn hn₁ Z Λ hR Ve ε hVε hεε
    have hMK : K.R₂ * K.M₁ ≤ C.L ^ eMc := by
      rw [hCL]
      exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc
    have H := (hk.minimiserHyp_freeSeq hCL heMc hMK hM₂ hn
      (hR.isUnion.of_dvd (C.pi_side_dvd_r hn))).toMinimiserUniquenessHyp
    exact HB rfl rfl hΦ hR H hVe hVε
      (hκ C hCL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR Ve ε hVε hMε hεR) hε
  · refine ⟨fun C hCL heMc hM₂ 𝔱 n hn hn₁ Z Λ hR σ hσ hσc ↦ ?_⟩
    have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M)
    have hσ₀ : σ ≤ ε₀ := by
      refine (hσc.trans (mul_le_of_le_one_right hpos.le ?_)).trans hc₀
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hM)
    exact CubeTestParams.isClosed_criticalSmallSet hr₀ fun V hV ↦
      HΦ C hCL eMc heMc hMc hϱ' hM₂ 𝔱 n hn hn₁ Z Λ hR V σ hV hσ₀

end CoreLean.WilsonLoop
