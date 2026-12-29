module

public import CoreLean.LAA2StepIII
public import CoreLean.DPA1

/-!
# The covariant differences of the real part along one path

The estimate of the proof of `lem:step-field-pairs` (Core, `BALABAN_CORE.tex`), "The Hölder bound for
near sites", at one unit `a`: for `𝐔 = e^{iηA'}U` with a gauge field `U`, if the transported
covariant differences `∇_𝐔 H` vary along a path `γ` from `x` by at most `h (η d/a)^β`, `d` the number
of the bonds passed, then those of `U` vary along `γ` by at most `10 h (η |γ|/a)^β`.

* `norm_Ad_moved_hol_le`: the transports of `𝐔` along the paths of at most `a/η` bonds.
* `path_cov_sum_moved`: the sum of the transported covariant differences of `𝐔` along a path.
* `norm_gradU_sub_le_of_moved`: the estimate.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticePaths Transports

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transports of `𝐔 = e^{iηA'}U` along the paths of a set `X` with at most `a/η` bonds change the
norm by at most the factor `2`, if `a ‖A'‖ ≤ 1/32` at the bonds of `X`. -/
theorem norm_Ad_moved_hol_le {U V : Config N n} (hU : U.IsGaugeField) (A' : Form1 N n)
    {X : Set (Site n)} {η a α₁ : ℝ}
    (hV : ∀ μ y, y ∈ X → y + unit n μ ∈ X → V μ y = expU (Complex.I • ((η : ℂ) • A' μ y)) * U μ y)
    (hη : 0 < η) (ha : 0 < a) (hα₀ : 0 ≤ α₁) (hα₁ : α₁ ≤ 1 / 32)
    (hA1 : ∀ μ y, y ∈ X → y + unit n μ ∈ X → a * ‖A' μ y‖ ≤ α₁) {γ : List (Bond n)}
    (hγ : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) (hlen : η * γ.length ≤ a) (Z : Mat) :
    ‖Ad (V.hol γ) Z‖ ≤ 2 * ‖Z‖ := by
  have hhol : V.hol γ = (AverageHolo.moveC U ((η : ℂ) • A')).hol γ := by
    unfold Config.hol
    refine congrArg List.prod (List.map_congr_left fun b hb ↦ ?_)
    obtain ⟨h1, h2⟩ := hγ b hb
    unfold Bond.plus at h2
    unfold Config.val
    split_ifs with hp
    · rw [ite_eq_left hp] at h2; exact hV _ _ h1 h2
    · rw [ite_eq_right hp] at h2; exact congrArg _ (hV _ _ h2 (by rwa [sub_add_cancel]))
  rw [hhol]
  have hδ : ∀ b ∈ γ, ‖((η : ℂ) • A') b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤
      η * α₁ / a := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := hγ b hb
    have h3 : a * ‖A' b.dir (if b.pos then b.site else b.site - unit n b.dir)‖ ≤ α₁ := by
      unfold Bond.plus at h2
      split_ifs with hp
      · rw [ite_eq_left hp] at h2; exact hA1 _ _ h1 h2
      · rw [ite_eq_right hp] at h2; exact hA1 _ _ h2 (by rwa [sub_add_cancel])
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
      le_div_iff₀ ha]
    linarith only [mul_le_mul_of_nonneg_left h3 hη.le]
  refine (WalkLocal.norm_Ad_hol_moved_le U hU _ γ hδ Z).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : 2 * (η * α₁ / a) * γ.length ≤ 1 / 16 := by
    have h2 : η * α₁ / a * γ.length = η * γ.length * α₁ / a := by ring
    have h3 : η * γ.length * α₁ / a ≤ α₁ := by
      rw [div_le_iff₀ ha, mul_comm α₁]
      exact mul_le_mul_of_nonneg_right hlen hα₀
    linarith only [h2, h3, hα₁]
  calc Real.exp (2 * (η * α₁ / a) * γ.length) ≤ Real.exp 1 ^ (1 / 16 : ℝ) := by
        rw [← Real.exp_mul]; exact Real.exp_le_exp.2 (by linarith only [h1])
    _ ≤ (2 ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
        refine Real.rpow_le_rpow (Real.exp_pos _).le ?_ (by norm_num)
        have := Real.exp_one_lt_d9
        have h16 : (2 : ℝ) ^ (16 : ℝ) = 65536 := by
          rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [h16]; linarith only [this]
    _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num

/-- **The sum of the transported covariant differences along a path** for a configuration `V` whose
transports along the initial parts of the path have norms of at most `2`: if the covariant differences
of `φ` at the bonds of `γ` are at most `c`, `‖Ad_{V(γ)}φ(x') - φ(x)‖ ≤ 2 |γ| c`. -/
theorem path_cov_sum_moved (V : Config N n) (φ : Site n → Mat) {c : ℝ}
    {γ : List (Bond n)} {x : Site n} (hP : IsPath x γ)
    (hstep : ∀ b ∈ γ, ‖Ad (V b.dir (if b.pos then b.site else b.plus))
      (φ (if b.pos then b.plus else b.site)) - φ (if b.pos then b.site else b.plus)‖ ≤ c)
    (hT : ∀ k ≤ γ.length, ∀ Z : Mat, ‖Ad (V.hol (γ.take k)) Z‖ ≤ 2 * ‖Z‖) :
    ‖Ad (V.hol γ) (φ (pend x γ)) - φ x‖ ≤ γ.length * (2 * c) := by
  induction γ using List.reverseRecOn with
  | nil => simp [Config.hol, pend, Ad]
  | append_singleton γ b ih =>
    obtain ⟨hP1, hP2⟩ := isPath_append.1 hP
    have hb : b.site = pend x γ := hP2.1
    have ih' := ih hP1 (fun b' hb' ↦ hstep b' (List.mem_append_left _ hb')) fun k hk Z ↦ by
      have := hT k (by simp; omega) Z
      rwa [List.take_append_of_le_length hk] at this
    have hlast : pend x (γ ++ [b]) = b.plus := by rw [pend_append]; rfl
    have hhol : V.hol (γ ++ [b]) = V.hol γ * V.val b := by
      rw [LatticePaths.hol_append]; simp [Config.hol]
    have hT0 := hT γ.length (by simp)
    rw [List.take_left] at hT0
    have hT1 := hT (γ ++ [b]).length le_rfl
    rw [List.take_length] at hT1
    have hsb := hstep b (by simp)
    -- the step along the last bond
    have hs : ‖Ad (V.hol (γ ++ [b])) (φ b.plus) - Ad (V.hol γ) (φ b.site)‖ ≤ 2 * c := by
      by_cases hp : b.pos
      · simp only [hp, ite_true] at hsb
        have e : Ad (V.hol (γ ++ [b])) (φ b.plus) - Ad (V.hol γ) (φ b.site) =
            Ad (V.hol γ) (Ad (V b.dir b.site) (φ b.plus) - φ b.site) := by
          rw [hhol, Ad_mul, Ad_sub]
          simp [Config.val, hp]
        rw [e]
        exact (hT0 _).trans (by linarith only [hsb])
      · simp only [hp, ite_false, Bool.false_eq_true] at hsb
        have hv : V.val b = (V b.dir b.plus)⁻¹ := by simp [Config.val, Bond.plus, hp]
        have e : Ad (V.hol (γ ++ [b])) (φ b.plus) - Ad (V.hol γ) (φ b.site) =
            -Ad (V.hol (γ ++ [b])) (Ad (V b.dir b.plus) (φ b.site) - φ b.plus) := by
          rw [Ad_sub, neg_sub, ← Ad_mul, hhol, hv, inv_mul_cancel_right]
        rw [e, norm_neg]
        exact (hT1 _).trans (by linarith only [hsb])
    rw [hlast]
    have e : Ad (V.hol (γ ++ [b])) (φ b.plus) - φ x =
        (Ad (V.hol (γ ++ [b])) (φ b.plus) - Ad (V.hol γ) (φ b.site)) +
          (Ad (V.hol γ) (φ (pend x γ)) - φ x) := by rw [hb]; abel
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add hs ih').trans_eq ?_)
    simp only [List.length_append, List.length_singleton]
    push_cast; ring

/-- **The covariant difference of `U` from that of `𝐔 = e^{iηA'}U`**, through the transported value
`m(y) = H_ν(y) + η (D_{𝐔,μ}H_ν)(y)`: `D_U H - D_𝐔 H = η⁻¹ (Ad_{e^{-iηA'}} m - m)`. -/
theorem dfw_sub_dfw_moved {U V : Config N n} (A' H : Form1 N n) {η : ℝ} (hη : 0 < η) (μ ν : Fin 4)
    (y : Site n) (hV : V μ y = expU (Complex.I • ((η : ℂ) • A' μ y)) * U μ y) :
    Dfw (η : ℂ) U μ (H ν) y - Dfw (η : ℂ) V μ (H ν) y =
      ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • (-A' μ y))))
        (H ν y + (η : ℂ) • Dfw (η : ℂ) V μ (H ν) y) -
          (H ν y + (η : ℂ) • Dfw (η : ℂ) V μ (H ν) y)) := by
  have hη' : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hη.ne'
  have hm : H ν y + (η : ℂ) • Dfw (η : ℂ) V μ (H ν) y =
      Ad (V μ y) (H ν (y + unit n μ)) := by
    simp only [Dfw, smul_smul, mul_inv_cancel₀ hη', one_smul]; abel
  have hinv : expU (Complex.I • ((η : ℂ) • (-A' μ y))) *
      V μ y = U μ y := by
    have h1 : expU (Complex.I • ((η : ℂ) • (-A' μ y))) = (expU (Complex.I • ((η : ℂ) • A' μ y)))⁻¹ := by
      rw [expU_inv, smul_neg, smul_neg]
    rw [h1, hV]
    exact inv_mul_cancel_left _ _
  rw [hm, ← Ad_mul, hinv]
  simp only [Dfw]
  rw [← smul_sub]
  congr 1
  abel

/-- **The covariant differences of the real part along a path** (Core, the proof of
`lem:step-field-pairs`, "The Hölder bound for near sites", at one unit `a`): let `𝐔 = e^{iηA'}U` on
the bonds of `X` with a gauge field `U`, `a ‖A'‖ ≤ α₁ ≤ 1/100` and `a² ‖∇_U A'‖ ≤ α₂ ≤ 1/50` on `X`, and let `γ` be a path from
`x` to `x'` in `X` with `2 η |γ| ≤ a`.  If `a ‖H(x)‖, a² ‖∇_𝐔 H(x)‖ ≤ h` and
`a² ‖Ad_{𝐔(γ_k)} ∇_𝐔 H(z_k) - ∇_𝐔 H(x)‖ ≤ h (ηk/a)^β` for the initial parts `γ_k` of `γ`, ending at
`z_k`, then `a² ‖Ad_{U(γ)} ∇_U H(x') - ∇_U H(x)‖ ≤ 10 h (η|γ|/a)^β`. -/
theorem norm_gradU_sub_le_of_moved {U V : Config N n} (hU : U.IsGaugeField) (A' H : Form1 N n)
    {X : Set (Site n)} {η a h α₁ α₂ β : ℝ}
    (hV : ∀ μ y, y ∈ X → y + unit n μ ∈ X → V μ y = expU (Complex.I • ((η : ℂ) • A' μ y)) * U μ y)
    (hη : 0 < η) (ha : η ≤ a) (hh : 0 ≤ h) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hα₁0 : 0 ≤ α₁) (hα₁ : α₁ ≤ 1 / 100) (hα₂0 : 0 ≤ α₂) (hα₂ : α₂ ≤ 1 / 50)
    (hA1 : ∀ μ y, y ∈ X → y + unit n μ ∈ X → a * ‖A' μ y‖ ≤ α₁)
    (hA2 : ∀ μ κ y, y ∈ X → y + unit n κ ∈ X → y + unit n μ ∈ X → y + unit n κ + unit n μ ∈ X →
      a ^ 2 * ‖Dfw (η : ℂ) U κ (A' μ) y‖ ≤ α₂) {μ ν : Fin 4} {x : Site n} {γ : List (Bond n)}
    (hP : IsPath x γ) (hne : γ ≠ []) (hlen : 2 * (η * γ.length) ≤ a) (hx : x ∈ X)
    (hxe : x + unit n μ ∈ X)
    (hγX : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X ∧ b.site + unit n μ ∈ X ∧ b.plus + unit n μ ∈ X)
    (hH : ∀ ν, a * ‖H ν x‖ ≤ h)
    (hD : ∀ κ ν, a ^ 2 * ‖Dfw (η : ℂ) V κ (H ν) x‖ ≤ h)
    (hHol : ∀ κ ν, ∀ k ≤ γ.length,
      a ^ 2 * ‖Ad (V.hol (γ.take k))
        (Dfw (η : ℂ) V κ (H ν) (pend x (γ.take k))) -
          Dfw (η : ℂ) V κ (H ν) x‖ ≤ h * (η * k / a) ^ β) :
    a ^ 2 * ‖Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) (pend x γ)) - Dfw (η : ℂ) U μ (H ν) x‖ ≤
      10 * h * (η * γ.length / a) ^ β := by
  have ha0 : 0 < a := hη.trans_le ha
  set d := γ.length with hd
  set f : Fin 4 → Fin 4 → Site n → Mat := fun κ ν y ↦ Dfw (η : ℂ) V κ (H ν) y with hf
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast List.length_pos_iff.2 hne
  set T : ℝ := η * d / a with hTdef
  have hT0 : 0 < T := by positivity
  have hT2 : T ≤ 1 / 2 := by rw [hTdef, div_le_iff₀ ha0]; linarith only [hlen]
  have hTβ : T ≤ T ^ β := by
    calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
      _ ≤ T ^ β := Real.rpow_le_rpow_of_exponent_ge hT0 (hT2.trans (by norm_num)) hβ1
  have hγX' : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X := fun b hb ↦ ⟨(hγX b hb).1, (hγX b hb).2.1⟩
  have hηd : η * d ≤ a := by
    have : 0 ≤ η * (d : ℝ) := by positivity
    linarith only [this, hlen]
  -- the transports along parts of `γ` and along their inverses
  have hpart : ∀ γ' : List (Bond n), (∀ b ∈ γ', b.site ∈ X ∧ b.plus ∈ X) → γ'.length ≤ d →
      ∀ Z : Mat, ‖Ad (V.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' h1 h2 Z ↦
    norm_Ad_moved_hol_le hU A' hV hη ha0 hα₁0 (hα₁.trans (by norm_num)) hA1 h1
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast h2) hη.le).trans hηd) Z
  have htake : ∀ k, ∀ b ∈ γ.take k, b.site ∈ X ∧ b.plus ∈ X := fun k b hb ↦
    hγX' b (List.mem_of_mem_take hb)
  have hTk : ∀ k, ∀ Z : Mat, ‖Ad (V.hol (γ.take k)) Z‖ ≤ 2 * ‖Z‖ := fun k ↦
    hpart _ (htake k) (by rw [List.length_take]; exact min_le_right _ _)
  have hTinv : ∀ k, ∀ Z : Mat, ‖Z‖ ≤ 2 * ‖Ad (V.hol (γ.take k)) Z‖ := fun k Z ↦ by
    have h1 := hpart ((γ.take k).map Bond.rev).reverse (fun b hb ↦ by
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hb)
      rw [Bond.rev_plus, Bond.rev_site]
      exact (htake k b' hb').symm)
      (by rw [List.length_reverse, List.length_map, List.length_take]; exact min_le_right _ _)
      (Ad (V.hol (γ.take k)) Z)
    rwa [hol_rev, ← Ad_mul, inv_mul_cancel, Ad_one] at h1
  -- `a² ‖f(z)‖ ≤ 4h` at the points `z` of `γ`
  have hfz : ∀ κ ν k, k ≤ d → a ^ 2 * ‖f κ ν (pend x (γ.take k))‖ ≤ 4 * h := fun κ ν k hk ↦ by
    have h1 := hHol κ ν k hk
    have h2 : (η * k / a) ^ β ≤ 1 := Real.rpow_le_one (by positivity) (by
      rw [div_le_one ha0]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hη.le).trans hηd) hβ0
    have h3 := hTinv k (f κ ν (pend x (γ.take k)))
    have h4 := norm_le_norm_add_norm_sub' (Ad (V.hol (γ.take k)) (f κ ν (pend x (γ.take k)))) (f κ ν x)
    have h5 : a ^ 2 * ‖f κ ν x‖ ≤ h := hD κ ν
    have h6 : h * (η * k / a) ^ β ≤ h := mul_le_of_le_one_right hh h2
    have h7 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 two_pos.le))
      (sq_nonneg a)
    linarith only [h1, h5, h6, h7]
  -- the bonds of `γ` start or end at the points `z`
  have hbond : ∀ b ∈ γ, ∃ k ≤ d, pend x (γ.take k) = if b.pos then b.site else b.plus := fun b hb ↦ by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
    have hsite := (isPath_append.1 hP).2.1
    split_ifs
    · refine ⟨l₁.length, by simp [hd], ?_⟩
      rw [List.take_left, hsite]
    · refine ⟨l₁.length + 1, by simp [hd], ?_⟩
      rw [List.take_append, List.take_of_length_le (by omega), pend_append]
      simp [pend]
  -- the sum of the covariant differences of `H` along the initial parts
  have hsumH : ∀ ν k, k ≤ d →
      a * ‖Ad (V.hol (γ.take k)) (H ν (pend x (γ.take k))) - H ν x‖ ≤ 8 * h * T := fun ν k hk ↦ by
    have hPk : IsPath x (γ.take k) := by
      have := hP
      rw [← List.take_append_drop k γ, isPath_append] at this
      exact this.1
    have hs := path_cov_sum_moved V (H ν) (c := η * (4 * h / a ^ 2)) hPk (fun b hb ↦ by
      obtain ⟨k', hk', hz⟩ := hbond b (List.mem_of_mem_take hb)
      have h1 := hfz b.dir ν k' hk'
      rw [hz] at h1
      have hend : (if b.pos then b.plus else b.site) =
          (if b.pos then b.site else b.plus) + unit n b.dir := by
        by_cases hp : b.pos <;> simp [Bond.plus, hp]
      have e : Ad (V b.dir (if b.pos then b.site else b.plus))
          (H ν (if b.pos then b.plus else b.site)) - H ν (if b.pos then b.site else b.plus) =
          (η : ℂ) • f b.dir ν (if b.pos then b.site else b.plus) := by
        simp only [hf, Dfw, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη.ne'), one_smul]
        rw [hend]
      rw [e, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      refine mul_le_mul_of_nonneg_left ?_ hη.le
      rw [le_div_iff₀ (by positivity)]
      linarith only [h1]) fun j hj Z ↦ by rw [List.take_take]; exact hTk _ Z
    have hlk : ((γ.take k).length : ℝ) ≤ d := by
      rw [List.length_take]; exact_mod_cast min_le_right _ _
    calc a * ‖_‖ ≤ a * ((γ.take k).length * (2 * (η * (4 * h / a ^ 2)))) :=
          mul_le_mul_of_nonneg_left hs ha0.le
      _ ≤ a * (d * (2 * (η * (4 * h / a ^ 2)))) := by gcongr
      _ = 8 * h * T := by rw [hTdef]; field_simp; ring
  have hHz : ∀ ν k, k ≤ d → a * ‖H ν (pend x (γ.take k))‖ ≤ 10 * h := fun ν k hk ↦ by
    have h1 := hsumH ν k hk
    have h2 := hTinv k (H ν (pend x (γ.take k)))
    have h3 := norm_le_norm_add_norm_sub' (Ad (V.hol (γ.take k)) (H ν (pend x (γ.take k)))) (H ν x)
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 two_pos.le)) ha0.le
    have h5 := hH ν
    have h6 : 8 * h * T ≤ 4 * h := by
      have := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 8 * h by positivity)
      linarith only [this]
    linarith only [h1, h4, h5, h6]
  -- the end `x'` of `γ`
  set x' := pend x γ with hx'def
  have hxd : pend x (γ.take d) = x' := by rw [hd, List.take_length]
  have hxX : x' ∈ X ∧ x' + unit n μ ∈ X := by
    have h1 : γ = γ.dropLast ++ [γ.getLast hne] := (List.dropLast_append_getLast hne).symm
    have h2 : x' = (γ.getLast hne).plus := by
      rw [hx'def]
      conv_lhs => rw [h1]
      rw [pend_append]; rfl
    have h3 := hγX _ (List.getLast_mem hne)
    exact h2 ▸ ⟨h3.2.1, h3.2.2.2⟩
  have hunit : ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ = ‖Z‖ := fun Z ↦
    SupportCont.opNorm_Ad_unitary (hol_isU hU γ) Z
  have hfx' := hfz μ ν d le_rfl
  have hHx' := hHz ν d le_rfl
  have hP1 := hHol μ ν d le_rfl
  have hS := hsumH ν d le_rfl
  rw [hxd] at hfx' hHx' hP1 hS
  rw [hd, List.take_length] at hP1 hS
  rw [← hd, ← hTdef] at hP1
  replace hP1 : a ^ 2 * ‖Ad (V.hol γ) (f μ ν x') - f μ ν x‖ ≤ h * T ^ β := hP1
  -- the transports of `𝐔` against those of `U`
  have htr : ∀ Y : Mat, ‖Ad (U.hol γ) Y - Ad (V.hol γ) Y‖ ≤ 12 * α₁ * T * ‖Y‖ := fun Y ↦ by
    have hc : η * α₁ / a ≤ 1 / 32 := by
      rw [div_le_iff₀ ha0]
      have := mul_le_mul ha hα₁ hα₁0 ha0.le
      linarith only [this, ha0]
    have h1 := path_transport_diff hU A' hη.le (c := η * α₁ / a) (by positivity) hc
      hV (fun μ y h1 h2 ↦ by
        rw [le_div_iff₀ ha0]
        linarith only [mul_le_mul_of_nonneg_left (hA1 μ y h1 h2) hη.le]) γ hP hγX' hpart Y
    rw [norm_sub_rev]
    refine h1.trans_eq ?_
    rw [hTdef]; ring
  have hα₁T : 12 * α₁ * T ≤ 12 / 100 * T :=
    mul_le_mul_of_nonneg_right (by linarith only [hα₁]) hT0.le
  have hP2 : a ^ 2 * ‖Ad (U.hol γ) (f μ ν x') - Ad (V.hol γ) (f μ ν x')‖ ≤ 48 / 100 * h * T := by
    calc _ ≤ a ^ 2 * (12 / 100 * T * ‖f μ ν x'‖) := mul_le_mul_of_nonneg_left
          ((htr _).trans (mul_le_mul_of_nonneg_right hα₁T (norm_nonneg _))) (by positivity)
      _ = 12 / 100 * T * (a ^ 2 * ‖f μ ν x'‖) := by ring
      _ ≤ 12 / 100 * T * (4 * h) := mul_le_mul_of_nonneg_left hfx' (by positivity)
      _ = 48 / 100 * h * T := by ring
  -- the transported values `m`
  set W2 : Mat := H ν x + (η : ℂ) • f μ ν x with hW2
  set W1 : Mat := Ad (U.hol γ) (H ν x' + (η : ℂ) • f μ ν x') with hW1
  have hnη : ∀ Z : Mat, ‖(η : ℂ) • Z‖ = η * ‖Z‖ := fun Z ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
  have haη : ∀ Z : Mat, a * ‖(η : ℂ) • Z‖ ≤ a ^ 2 * ‖Z‖ := fun Z ↦ by
    rw [hnη, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) ha0.le
  have hW2n : a * ‖W2‖ ≤ 2 * h := by
    have h1 := mul_le_mul_of_nonneg_left (norm_add_le (H ν x) ((η : ℂ) • f μ ν x)) ha0.le
    have h2 := haη (f μ ν x)
    have h3 : a ^ 2 * ‖f μ ν x‖ ≤ h := hD μ ν
    linarith only [h1, h2, h3, hH ν]
  have hW12 : a * ‖W1 - W2‖ ≤ 11 * h * T ^ β := by
    have e : W1 - W2 = (Ad (U.hol γ) (H ν x') - Ad (V.hol γ) (H ν x')) +
        (Ad (V.hol γ) (H ν x') - H ν x) + (η : ℂ) • ((Ad (U.hol γ) (f μ ν x') -
          Ad (V.hol γ) (f μ ν x')) + (Ad (V.hol γ) (f μ ν x') - f μ ν x)) := by
      rw [hW1, hW2, Ad_add, Ad_smul, sub_add_sub_cancel, sub_add_sub_cancel, smul_sub]; abel
    have h1 := mul_le_mul_of_nonneg_left (norm_add₃_le (a := Ad (U.hol γ) (H ν x') -
      Ad (V.hol γ) (H ν x')) (b := Ad (V.hol γ) (H ν x') - H ν x)
      (c := (η : ℂ) • ((Ad (U.hol γ) (f μ ν x') - Ad (V.hol γ) (f μ ν x')) +
        (Ad (V.hol γ) (f μ ν x') - f μ ν x)))) ha0.le
    rw [← e] at h1
    have h2 : a * ‖Ad (U.hol γ) (H ν x') - Ad (V.hol γ) (H ν x')‖ ≤ 12 / 10 * h * T := by
      calc _ ≤ a * (12 / 100 * T * ‖H ν x'‖) := mul_le_mul_of_nonneg_left
            ((htr _).trans (mul_le_mul_of_nonneg_right hα₁T (norm_nonneg _))) ha0.le
        _ = 12 / 100 * T * (a * ‖H ν x'‖) := by ring
        _ ≤ 12 / 100 * T * (10 * h) := mul_le_mul_of_nonneg_left hHx' (by positivity)
        _ = 12 / 10 * h * T := by ring
    have h3 := (haη _).trans (mul_le_mul_of_nonneg_left (norm_add_le (Ad (U.hol γ) (f μ ν x') -
      Ad (V.hol γ) (f μ ν x')) (Ad (V.hol γ) (f μ ν x') - f μ ν x)) (sq_nonneg a))
    have h4 := mul_le_mul_of_nonneg_left hTβ hh
    linarith only [h1, h2, h3, h4, hS, hP1, hP2, mul_nonneg hh hT0.le]
  -- the two exponents
  set Z1 : Mat := Ad (U.hol γ) (-A' μ x') with hZ1
  set Z2 : Mat := -A' μ x with hZ2
  have hZ1n : a * ‖Z1‖ ≤ α₁ := by rw [hZ1, hunit, norm_neg]; exact hA1 μ x' hxX.1 hxX.2
  have hZ2n : a * ‖Z2‖ ≤ α₁ := by rw [hZ2, norm_neg]; exact hA1 μ x hx hxe
  have hηZ : ∀ Z : Mat, a * ‖Z‖ ≤ α₁ → η * ‖Z‖ ≤ 1 / 32 := fun Z hZ ↦
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hZ.trans (hα₁.trans (by norm_num)))
  have hZ12 : a ^ 2 * ‖Z1 - Z2‖ ≤ α₂ * (a * T) := by
    have h1 := path_cov_sum hU (A' μ) (X := {y | y ∈ X ∧ y + unit n μ ∈ X}) (c := η * α₂ / a ^ 2)
      (fun κ y hy hy' ↦ by
        have e : Ad (U κ y) (A' μ (y + unit n κ)) - A' μ y = (η : ℂ) • Dfw (η : ℂ) U κ (A' μ) y := by
          simp only [Dfw, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη.ne'), one_smul]
        rw [e, hnη, le_div_iff₀ (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left (hA2 μ κ y hy.1 hy'.1 hy.2 hy'.2) hη.le]) hP
      (fun b hb ↦ ⟨⟨(hγX b hb).1, (hγX b hb).2.2.1⟩, ⟨(hγX b hb).2.1, (hγX b hb).2.2.2⟩⟩)
    have e : Z1 - Z2 = -(Ad (U.hol γ) (A' μ x') - A' μ x) := by
      rw [hZ1, hZ2, Ad_neg]; abel
    rw [e, norm_neg]
    calc _ ≤ a ^ 2 * (d * (η * α₂ / a ^ 2)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = α₂ * (a * T) := by rw [hTdef]; field_simp
  have hP3 : a ^ 2 * ‖Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x' - f μ ν x') -
      (Dfw (η : ℂ) U μ (H ν) x - f μ ν x)‖ ≤ 66 / 100 * h * T ^ β + 32 / 100 * h * T := by
    have e : Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x' - f μ ν x') -
        (Dfw (η : ℂ) U μ (H ν) x - f μ ν x) =
        ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) (W1 - W2) - (W1 - W2)) +
        ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W2 -
          Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2) := by
      have e1 : Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x' - f μ ν x') =
          ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W1 - W1) :=
        (congrArg (Ad (U.hol γ)) (dfw_sub_dfw_moved A' H hη μ ν x' (hV μ x' hxX.1 hxX.2))).trans (Ad_E _ _ _ _)
      have e2 : Dfw (η : ℂ) U μ (H ν) x - f μ ν x =
          ((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2 - W2) :=
        dfw_sub_dfw_moved A' H hη μ ν x (hV μ x hx hxe)
      rw [e1, e2, Ad_sub, ← smul_add, ← smul_sub]
      congr 1; abel
    have h1 := norm_E_le hη Z1 (W1 - W2) (hηZ _ hZ1n)
    have h2 := norm_Ad_exp_sub_Ad_exp_le (X := (η : ℂ) • Z2) (X' := (η : ℂ) • Z1)
      (by rw [hnη]; exact hηZ _ hZ2n) (by rw [hnη]; exact hηZ _ hZ1n) W2
    have h3 : ‖((η : ℂ)⁻¹) • (Ad (expU (Complex.I • ((η : ℂ) • Z1))) W2 -
        Ad (expU (Complex.I • ((η : ℂ) • Z2))) W2)‖ ≤ 8 * ‖Z1 - Z2‖ * ‖W2‖ := by
      rw [← smul_sub, hnη] at h2
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη,
        inv_mul_le_iff₀ hη]
      exact h2.trans_eq (by ring)
    rw [e]
    calc a ^ 2 * ‖_‖ ≤ a ^ 2 * (6 * ‖Z1‖ * ‖W1 - W2‖ + 8 * ‖Z1 - Z2‖ * ‖W2‖) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h3)) (by positivity)
      _ = 6 * ((a * ‖Z1‖) * (a * ‖W1 - W2‖)) + 8 * ((a ^ 2 * ‖Z1 - Z2‖) * ‖W2‖) := by ring
      _ ≤ 6 * (1 / 100 * (11 * h * T ^ β)) + 8 * ((1 / 50 * (a * T)) * ‖W2‖) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (hZ1n.trans hα₁) hW12
            (by positivity) (by norm_num)) (by norm_num)) (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hZ12.trans (mul_le_mul_of_nonneg_right hα₂
                (by positivity))) (norm_nonneg _)) (by norm_num))
      _ = 66 / 100 * h * T ^ β + 16 / 100 * T * (a * ‖W2‖) := by ring
      _ ≤ 66 / 100 * h * T ^ β + 16 / 100 * T * (2 * h) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hW2n (by positivity))
      _ = _ := by ring
  -- the sum
  have e : Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x') - Dfw (η : ℂ) U μ (H ν) x =
      (Ad (V.hol γ) (f μ ν x') - f μ ν x) + (Ad (U.hol γ) (f μ ν x') - Ad (V.hol γ) (f μ ν x')) +
        (Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x' - f μ ν x') -
          (Dfw (η : ℂ) U μ (H ν) x - f μ ν x)) := by rw [Ad_sub]; abel
  rw [e]
  have h1 := mul_le_mul_of_nonneg_left (norm_add₃_le (a := Ad (V.hol γ) (f μ ν x') - f μ ν x)
    (b := Ad (U.hol γ) (f μ ν x') - Ad (V.hol γ) (f μ ν x'))
    (c := Ad (U.hol γ) (Dfw (η : ℂ) U μ (H ν) x' - f μ ν x') -
      (Dfw (η : ℂ) U μ (H ν) x - f μ ν x))) (sq_nonneg a)
  have h4 := mul_le_mul_of_nonneg_left hTβ hh
  have h5 : 0 ≤ h * T := by positivity
  linarith only [h1, h4, h5, hP1, hP2, hP3]

end CoreLean.WilsonLoop

end
