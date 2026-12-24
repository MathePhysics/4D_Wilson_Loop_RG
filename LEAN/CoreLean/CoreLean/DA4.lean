module

public import CoreLean.DA3
public import CoreLean.CubicGradient

@[expose] public section

/-! # `lem:direct-action`, DA4: vanishing, invariance, holomorphy, and the statement

* Vanishing (`Da_eq_zero`): if `ζ = 0` at the sites of `X'`, the summands of the plaquettes based in the support of
  `h^{(j)}_z`, whose bonds start at sites of `X'`, do not depend on `τ`.
* Invariance (`Da_gauge`): `e^{ia₀Ad_u𝐀}𝐔^u = (e^{ia₀𝐀}𝐔)^u` and the weighted action is invariant.
* Holomorphy (`analyticOnNhd_Da`): for families `s ↦ 𝐔(s)`, `𝓗(s)`, `t(s)` which are holomorphic on an open set (the
  entries of `𝐔(s)` and of `𝐔(s)⁻¹` at every bond), `s ↦ D^a(t(s))` is holomorphic there: it is the partial
  derivative `∂_𝐀G(s, t𝓗)(ζ𝓗)` of the holomorphic function `G(s, 𝐀) = A(wh^{(j)}_z, e^{ia₀𝐀}𝐔(s))`.
* `direct_action`: the statement of `lem:direct-action`, `C_da = 28800√N`.
* `analyticAt_actionTerm_family`, `Da_eq_zero`, `Da_gauge`, `Da_eq_fderiv`, `analyticOnNhd_Da`, `direct_action`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace DirectAction

open MovedPlaquette LatticePaths RegularAverages

variable {N n : ℕ} [NeZero N] [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Vanishing -/


/-- **`D^a(t) = 0` if `ζ` vanishes on `X'`.** -/
theorem Da_eq_zero {L j : ℕ} (hL : 0 < L) (z : Site n) (w : Site n → ℝ) (U : Config N n) (H : Form1 N n)
    (ζ : Site n → ℝ) (hζ : ∀ y ∈ cubeX L j z, ζ y = 0) (η : ℝ) (t : ℂ) :
    Da η (fun x => w x * hBase L j z x) U H ζ t = 0 := by
  classical
  unfold Da
  rw [(hasDerivAt_actionW_term (fun x => w x * hBase L j z x) U H ζ t η).deriv]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => ?_
  split_ifs with hμν
  · by_cases hx : hBase L j z x = 0
    · simp [hx]
    · have hX : ∀ d : Site n, (∀ κ, Blocks.cd (d κ) ≤ 2) → x + d ∈ cubeX L j z :=
        fun d hd => corner_mem_cubeX hL hx hd
      have h0 : x ∈ cubeX L j z := by simpa using hX 0 (fun κ => by simp [Blocks.cd])
      have hμ : x + unit n μ ∈ cubeX L j z := hX _ fun κ => (cd_unit_le' μ κ).trans (by norm_num)
      have hν : x + unit n ν ∈ cubeX L j z := hX _ fun κ => (cd_unit_le' ν κ).trans (by norm_num)
      have hconst : (fun τ : ℂ => actionTerm (expMul (η : ℂ) (zform t τ ζ H) U) μ ν x) =
          fun _ => actionTerm (expMul (η : ℂ) (zform t 0 ζ H) U) μ ν x := by
        funext τ
        have e : ∀ ρ y, ζ y = 0 → zform t τ ζ H ρ y = zform t 0 ζ H ρ y := fun ρ y hy => by
          simp [zform, hy]
        simp only [actionTerm, plaq_eq, expMul, e μ x (hζ x h0), e ν _ (hζ _ hμ), e μ _ (hζ _ hν),
          e ν x (hζ x h0)]
      rw [hconst, deriv_const, mul_zero]
  · rfl

/-! ### Invariance -/

omit [NeZero N] [NeZero n] in
lemma expMul_gauge' (a : ℂ) (V : Config N n) (A : Form1 N n) (u : Site n → GLN) :
    expMul a (AdF1 u A) (V.gauge u) = (expMul a A V).gauge u := by
  funext μ x
  simp only [expMul, Config.gauge, AdF1]
  rw [← Ad_smul, ← expU_conj]
  group

omit [NeZero N] [NeZero n] in
lemma zform_AdF1 (t τ : ℂ) (ζ : Site n → ℝ) (H : Form1 N n) (u : Site n → GLN) :
    zform t τ ζ (AdF1 u H) = AdF1 u (zform t τ ζ H) := by
  funext μ y
  simp only [zform, AdF1, Ad_smul]


omit [NeZero N] in
/-- **`D^a` is invariant under the gauge transformations.** -/
theorem Da_gauge (η : ℝ) (wt : Site n → ℝ) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t : ℂ)
    (u : Site n → GLN) : Da η wt (U.gauge u) (AdF1 u H) ζ t = Da η wt U H ζ t := by
  unfold Da
  have e : (fun τ : ℂ => actionW wt (expMul (η : ℂ) (zform t τ ζ (AdF1 u H)) (U.gauge u))) =
      fun τ : ℂ => actionW wt (expMul (η : ℂ) (zform t τ ζ H) U) :=
    funext fun τ => by rw [zform_AdF1, expMul_gauge', actionW_gauge]
  rw [e]

/-! ### Holomorphy -/

omit [NeZero N] in
/-- **The summand of a plaquette is holomorphic along holomorphic families** of configurations and forms. -/
theorem analyticAt_actionTerm_family {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (a : ℂ)
    (V : E → Config N n) (A : E → Form1 N n) (s₀ : E)
    (hV : ∀ μ y, AnalyticAt ℂ (fun s => ((V s μ y : GLN) : Mat)) s₀)
    (hVi : ∀ μ y, AnalyticAt ℂ (fun s => (((V s μ y)⁻¹ : GLN) : Mat)) s₀) (hA : AnalyticAt ℂ A s₀)
    (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun s => actionTerm (expMul a (A s) (V s)) μ ν x) s₀ := by
  have hc : ∀ μ' y, AnalyticAt ℂ (fun s => A s μ' y) s₀ := fun μ' y =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ')).analyticAt _).comp hA
  have hb : ∀ μ' y, AnalyticAt ℂ (fun s => ((expMul a (A s) (V s) μ' y : GLN) : Mat)) s₀ := fun μ' y => by
    have e : (fun s => ((expMul a (A s) (V s) μ' y : GLN) : Mat)) =
        fun s => NormedSpace.exp ((I * a) • A s μ' y) * ((V s μ' y : GLN) : Mat) := funext fun s => by
      rw [show expMul a (A s) (V s) μ' y = expU ((I * a) • A s μ' y) * V s μ' y from rfl, Units.val_mul,
        expU_val]
    rw [e]
    exact ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hc μ' y).const_smul (c := I * a))).mul (hV μ' y)
  have hbi : ∀ μ' y, AnalyticAt ℂ (fun s => (((expMul a (A s) (V s) μ' y)⁻¹ : GLN) : Mat)) s₀ := fun μ' y => by
    have e : (fun s => (((expMul a (A s) (V s) μ' y)⁻¹ : GLN) : Mat)) =
        fun s => (((V s μ' y)⁻¹ : GLN) : Mat) * NormedSpace.exp (-((I * a) • A s μ' y)) := funext fun s => by
      rw [show expMul a (A s) (V s) μ' y = expU ((I * a) • A s μ' y) * V s μ' y from rfl, mul_inv_rev,
        Units.val_mul, BlockHolonomies.expU_inv', expU_val]
    rw [e]
    exact (hVi μ' y).mul ((NormedSpace.exp_analytic (𝕂 := ℂ) _).comp ((hc μ' y).const_smul (c := I * a)).neg)
  have hP : AnalyticAt ℂ (fun s => ((plaq (expMul a (A s) (V s)) μ ν x : GLN) : Mat)) s₀ := by
    simp only [plaq_eq, Units.val_mul]
    exact (((hb μ x).mul (hb ν _)).mul (hbi μ _)).mul (hbi ν x)
  have hinv4 : ∀ p q r w : GLN, (p * q * r⁻¹ * w⁻¹)⁻¹ = w * r * q⁻¹ * p⁻¹ := fun p q r w => by group
  have hPi : AnalyticAt ℂ (fun s => (((plaq (expMul a (A s) (V s)) μ ν x)⁻¹ : GLN) : Mat)) s₀ := by
    have e : (fun s => (((plaq (expMul a (A s) (V s)) μ ν x)⁻¹ : GLN) : Mat)) = fun s =>
        ((expMul a (A s) (V s) ν x : GLN) : Mat) * ((expMul a (A s) (V s) μ (x + unit n ν) : GLN) : Mat) *
          (((expMul a (A s) (V s) ν (x + unit n μ))⁻¹ : GLN) : Mat) * (((expMul a (A s) (V s) μ x)⁻¹ : GLN) : Mat) :=
      funext fun s => by rw [plaq_eq, hinv4, Units.val_mul, Units.val_mul, Units.val_mul]
    rw [e]
    exact (((hb ν x).mul (hb μ _)).mul (hbi ν _)).mul (hbi μ x)
  unfold actionTerm reW
  have hntr : ∀ {f : E → Mat}, AnalyticAt ℂ f s₀ → AnalyticAt ℂ (fun s => ntr (f s)) s₀ :=
    fun hf => (ntrL.analyticAt _).comp hf
  exact analyticAt_const.sub (hntr ((hP.add hPi).const_smul (c := (1 / 2 : ℂ))))

omit [NeZero N] in
/-- **`D^a(t) = ∂_𝐀G(t𝓗)(ζ𝓗)`**, `G(𝐀) = A(w, e^{ia₀𝐀}𝐔)`. -/
lemma Da_eq_fderiv (η : ℝ) (wt : Site n → ℝ) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ) (t : ℂ) :
    Da η wt U H ζ t = fderiv ℂ (fun A : Form1 N n => actionW wt (expMul (η : ℂ) A U)) (zform t 0 ζ H)
      (fun μ y => (ζ y : ℂ) • H μ y) := by
  have hG := (analyticAt_actionW_expMul (η : ℂ) wt U (zform t 0 ζ H)).differentiableAt.hasFDerivAt
  have hγ : HasDerivAt (fun τ : ℂ => zform t 0 ζ H + τ • (fun μ y => (ζ y : ℂ) • H μ y))
      (fun μ y => (ζ y : ℂ) • H μ y) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (fun μ y => (ζ y : ℂ) • H μ y)).const_add (zform t 0 ζ H)
  have hcomp := hG.comp_hasDerivAt_of_eq (0 : ℂ) hγ (by simp)
  unfold Da
  have e : (fun τ : ℂ => actionW wt (expMul (η : ℂ) (zform t τ ζ H) U)) =
      (fun A : Form1 N n => actionW wt (expMul (η : ℂ) A U)) ∘
        (fun τ : ℂ => zform t 0 ζ H + τ • (fun μ y => (ζ y : ℂ) • H μ y)) := by
    funext τ; simp only [Function.comp, ← zform_eq]
  rw [e, hcomp.deriv]


omit [NeZero N] in
/-- **`D^a` is holomorphic** in the configuration, in `𝓗`, and in `t` (see the module documentation). -/
theorem analyticOnNhd_Da {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (O : Set E) (hO : IsOpen O) (η : ℝ)
    (wt : Site n → ℝ) (ζ : Site n → ℝ) (V : E → Config N n) (H : E → Form1 N n) (t : E → ℂ)
    (hV : ∀ μ y, AnalyticOnNhd ℂ (fun s => ((V s μ y : GLN) : Mat)) O)
    (hVi : ∀ μ y, AnalyticOnNhd ℂ (fun s => (((V s μ y)⁻¹ : GLN) : Mat)) O)
    (hH : AnalyticOnNhd ℂ H O) (ht : AnalyticOnNhd ℂ t O) :
    AnalyticOnNhd ℂ (fun s => Da η wt (V s) (H s) ζ (t s)) O := by
  -- `G(s, 𝐀) = A(w, e^{ia₀𝐀}𝐔(s))` is holomorphic on `O × Ω¹`
  set G : E × Form1 N n → ℂ := fun p => actionW wt (expMul (η : ℂ) p.2 (V p.1)) with hGdef
  have hG : AnalyticOnNhd ℂ G (O ×ˢ Set.univ) := by
    intro p hp
    unfold G actionW
    refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
      Finset.analyticAt_fun_sum _ fun ν _ => ?_
    split_ifs
    · exact analyticAt_const.mul (analyticAt_actionTerm_family (η : ℂ) (fun q : E × Form1 N n => V q.1)
        (fun q => q.2) p (fun μ' y => (hV μ' y p.1 hp.1).comp analyticAt_fst)
        (fun μ' y => (hVi μ' y p.1 hp.1).comp analyticAt_fst) analyticAt_snd μ ν x)
    · exact analyticAt_const
  have hdG := hG.fderiv
  intro s hs
  have hrep : ∀ s' ∈ O, Da η wt (V s') (H s') ζ (t s') =
      fderiv ℂ G (s', t s' • H s') ((0 : E), fun μ y => (ζ y : ℂ) • H s' μ y) := fun s' hs' => by
    have hz : zform (t s') 0 ζ (H s') = t s' • H s' := by funext μ y; simp [zform]
    rw [Da_eq_fderiv, hz]
    have hGd : HasFDerivAt G (fderiv ℂ G (s', t s' • H s')) (s', t s' • H s') :=
      (hG _ ⟨hs', Set.mem_univ _⟩).differentiableAt.hasFDerivAt
    have hin : HasFDerivAt (fun A : Form1 N n => ((s', A) : E × Form1 N n))
        (ContinuousLinearMap.inr ℂ E (Form1 N n)) (t s' • H s') := hasFDerivAt_prodMk_right s' _
    have hc := hGd.comp (t s' • H s') hin
    have e : (fun A : Form1 N n => actionW wt (expMul (η : ℂ) A (V s'))) =
        G ∘ (fun A : Form1 N n => ((s', A) : E × Form1 N n)) := rfl
    rw [e, hc.fderiv]
    rfl
  -- the representation is holomorphic
  have hk : AnalyticAt ℂ (fun s' => ((s', t s' • H s') : E × Form1 N n)) s :=
    analyticAt_id.prod ((ht s hs).smul (hH s hs))
  have hL : AnalyticAt ℂ (fun s' => fderiv ℂ G (s', t s' • H s')) s :=
    (hdG _ ⟨hs, Set.mem_univ _⟩).comp hk
  have hζH : AnalyticAt ℂ (fun s' => (fun μ y => (ζ y : ℂ) • H s' μ y : Form1 N n)) s := by
    refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun y => ?_
    exact ((((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Matrix (Fin N) (Fin N) ℂ) y).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Matrix (Fin N) (Fin N) ℂ) μ)).analyticAt
        _).comp (hH s hs)).const_smul (c := (ζ y : ℂ))
  have hv : AnalyticAt ℂ (fun s' => (((0 : E), fun μ y => (ζ y : ℂ) • H s' μ y) : E × Form1 N n)) s :=
    analyticAt_const.prod hζH
  have hap : AnalyticAt ℂ (fun s' => (fderiv ℂ G (s', t s' • H s'))
      (((0 : E), fun μ y => (ζ y : ℂ) • H s' μ y) : E × Form1 N n)) s := by
    have h1 := (ContinuousLinearMap.apply ℂ ℂ : (E × Form1 N n) →L[ℂ] ((E × Form1 N n) →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt_bilinear
      ((((0 : E), fun μ y => (ζ y : ℂ) • H s μ y) : E × Form1 N n), fderiv ℂ G (s, t s • H s))
    exact h1.comp (f := fun s' => ((((0 : E), fun μ y => (ζ y : ℂ) • H s' μ y) : E × Form1 N n),
      fderiv ℂ G (s', t s' • H s'))) (hv.prod hL)
  refine hap.congr ?_
  filter_upwards [hO.mem_nhds hs] with s' hs'
  rw [hrep s' hs']

/-! ### The statement -/

/-- **`lem:direct-action`**: with `C_da = 28800√N`, under the hypotheses on `X'`, `|D^a(t)| ≤ C_da(2 + c_ζ)(α +
(2 + c_ζ)h)h` for `|t| ≤ 1`; `D^a(t) = 0` if `ζ` vanishes on `X'`; `D^a` is invariant under the gauge transformations;
and it is a holomorphic function of `t`, of the configuration, and of `𝓗` (along holomorphic families on open sets). -/
theorem direct_action (hN : 1 ≤ N) {L j : ℕ} (hL : 0 < L) (z : Site n) (w : Site n → ℝ)
    (hw : ∀ y ∈ cubeX L j z, 0 ≤ w y ∧ w y ≤ 1) (U : Config N n) (H : Form1 N n) (ζ : Site n → ℝ)
    {η h c α : ℝ} (hη : 0 < η) (hh : 0 ≤ h) (hc : 0 ≤ c) (hα : 0 ≤ α) (hsm : Real.sqrt N * α ≤ 1 / 512)
    (hρ : (2 + c) * h ≤ 1 / 512)
    (hAd : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z → ∀ Z : Mat, ‖Ad (U μ y) Z‖ ≤ 2 * ‖Z‖)
    (hP : ∀ μ ν y, μ ≠ ν → PlaqIn (cubeX L j z) μ ν y →
      hs (((plaq U μ ν y : GLN) : Mat) - 1) ≤ α * (η / ((L : ℝ) ^ j * η)) ^ 2)
    (hH : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z → (L : ℝ) ^ j * η * ‖H μ y‖ ≤ h)
    (hD : ∀ μ ν y, PlaqIn (cubeX L j z) μ ν y → ((L : ℝ) ^ j * η) ^ 2 * ‖Dcov U H η μ ν y‖ ≤ h)
    (hζ : ∀ y ∈ cubeX L j z, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (hdζ : ∀ μ y, y ∈ cubeX L j z → y + unit n μ ∈ cubeX L j z →
      |ζ (y + unit n μ) - ζ y| ≤ c * η / ((L : ℝ) ^ j * η)) :
    (∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖Da η (fun x => w x * hBase L j z x) U H ζ t‖ ≤ 28800 * Real.sqrt N * (2 + c) * (α + (2 + c) * h) * h) ∧
    ((∀ y ∈ cubeX L j z, ζ y = 0) → ∀ t : ℂ, Da η (fun x => w x * hBase L j z x) U H ζ t = 0) ∧
    (∀ (u : Site n → GLN) (t : ℂ),
      Da η (fun x => w x * hBase L j z x) (U.gauge u) (AdF1 u H) ζ t = Da η (fun x => w x * hBase L j z x) U H ζ t) ∧
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (O : Set E), IsOpen O →
      ∀ (V : E → Config N n) (H' : E → Form1 N n) (t' : E → ℂ),
      (∀ μ y, AnalyticOnNhd ℂ (fun s => ((V s μ y : GLN) : Mat)) O) →
      (∀ μ y, AnalyticOnNhd ℂ (fun s => (((V s μ y)⁻¹ : GLN) : Mat)) O) →
      AnalyticOnNhd ℂ H' O → AnalyticOnNhd ℂ t' O →
      AnalyticOnNhd ℂ (fun s => Da η (fun x => w x * hBase L j z x) (V s) (H' s) ζ (t' s)) O) :=
  ⟨fun _ ht => direct_action_bound hN hL z w hw U H ζ hη hh hc hα hsm hρ hAd hP hH hD hζ hdζ ht,
    fun h0 t => Da_eq_zero hL z w U H ζ h0 η t,
    fun u t => Da_gauge η _ U H ζ t u,
    fun O hO V H' t' hV hVi hH' ht' => analyticOnNhd_Da O hO η _ ζ V H' t' hV hVi hH' ht'⟩

end DirectAction
end CoreLean
