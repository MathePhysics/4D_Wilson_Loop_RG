module

public import CoreLean.WilsonLoop.Core.FinerNumbers

@[expose] public section

/-!
# The second order of a term of a finer scale

`prop:finer-second-order` (Core, `BALABAN_CORE.tex`) for a family of pairs. The data depend holomorphically on parameters
`w` in an open convex set `Ω ⊂ ℂ^ι` which contains with a point its complex conjugate, and they are real at the real points
of `Ω`. The value of the term at a pair of the family and its value at the pair of the quintuple `P₁` are holomorphic in
`w`, and they are equal at the real points, where the two pairs are transforms of each other by a gauge transformation with
values in `G`; so they are equal on `Ω`, and the second order at the trivial pair applies to `P₁`.

* `eq_zero_of_real_points`: the uniqueness.
* `Quint.InLie.fin`, `AnQuint.fin`: the quintuple `P₁` has values in `𝔤^c` and is analytic in the parameters.
* `TrivTerm.family_norm_sub_le`: `eq:finer-second-order`.
-/

open Set Filter NormedSpace
open scoped Matrix.Norms.L2Operator NNReal Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational PairConcrete
  LatticePaths GaugeGroup RelativeAverage

/-! ### The uniqueness -/

/-- **A holomorphic function on an open convex set `Ω ⊂ ℂ^ι`, invariant under the complex conjugation, which vanishes at
the real points of `Ω` vanishes on `Ω`.** -/
theorem eq_zero_of_real_points {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hs : ∀ w ∈ Ω, star w ∈ Ω) {F : (ι → ℂ) → ℂ} (hF : AnalyticOnNhd ℂ F Ω) (h0 : ∀ w ∈ Ω, star w = w → F w = 0)
    {w : ι → ℂ} (hw : w ∈ Ω) : F w = 0 := by
  set R : ι → ℂ := fun i => ((w i).re : ℂ) with hR
  set I' : ι → ℂ := fun i => ((w i).im : ℂ) with hI
  set γ : ℂ → ι → ℂ := fun z => R + z • I' with hγ
  have hγa : ∀ z, AnalyticAt ℂ γ z := fun z => analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγc : Continuous γ := by fun_prop
  have h1 : γ Complex.I = w := by
    funext i
    show ((w i).re : ℂ) + Complex.I * ((w i).im : ℂ) = w i
    rw [mul_comm]; exact Complex.re_add_im (w i)
  have hR0 : γ 0 ∈ Ω := by
    have h2 := hc hw (hs w hw) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have e : γ 0 = (1 / 2 : ℝ) • w + (1 / 2 : ℝ) • star w := by
      funext i
      show ((w i).re : ℂ) + 0 * ((w i).im : ℂ) = (1 / 2 : ℝ) • w i + (1 / 2 : ℝ) • star (w i)
      rw [← smul_add, show star (w i) = (starRingEnd ℂ) (w i) from rfl, Complex.add_conj, Complex.real_smul]
      push_cast; ring
    rwa [e]
  have hconv : Convex ℝ (γ ⁻¹' Ω) := fun z hz z' hz' a b ha hb hab => by
    have h2 := hc hz hz' ha hb hab
    have e : γ (a • z + b • z') = a • γ z + b • γ z' := by
      funext i
      show R i + (a • z + b • z') * I' i = a • (R i + z * I' i) + b • (R i + z' * I' i)
      simp only [Complex.real_smul]
      have : (a : ℂ) + b = 1 := by exact_mod_cast hab
      linear_combination (-(R i)) * this
    show γ _ ∈ Ω
    rwa [e]
  have hreal : ∀ t : ℝ, star (γ (t : ℂ)) = γ (t : ℂ) := fun t => by
    funext i
    show (starRingEnd ℂ) (((w i).re : ℂ) + (t : ℂ) * ((w i).im : ℂ)) = _
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
    rfl
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), F (γ z) = 0 := by
    have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact Complex.ofReal_ne_zero.2 ht
    refine ht.frequently (Eventually.frequently ?_)
    have h3 : ∀ᶠ t : ℝ in 𝓝 0, γ (t : ℂ) ∈ Ω :=
      ((hγc.comp Complex.continuous_ofReal).tendsto 0).eventually
        (ho.mem_nhds (by simpa only [Function.comp, Complex.ofReal_zero] using hR0))
    filter_upwards [nhdsWithin_le_nhds h3] with t ht
    exact h0 _ ht (hreal t)
  have hG : AnalyticOnNhd ℂ (fun z => F (γ z)) (γ ⁻¹' Ω) := fun z hz => (hF _ hz).comp (hγa z)
  have h4 := hG.eqOn_zero_of_preconnected_of_frequently_eq_zero hconv.isPreconnected hR0 hfreq
    (show Complex.I ∈ γ ⁻¹' Ω by show γ _ ∈ Ω; rwa [h1])
  rw [← h1]; exact h4

/-! ### Analyticity and values -/

section Maps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem analyticAt_psi_comp {f g : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) (hg : AnalyticAt ℂ g e)
    (h : ‖f e‖ + ‖g e‖ ≤ 1 / 8) : AnalyticAt ℂ (fun e => psi (f e) (g e)) e := by
  have key : ∀ Φ : Mat × Mat → Mat, AnalyticAt ℂ Φ (f e, g e) → AnalyticAt ℂ (fun e => Φ (f e, g e)) e :=
    fun Φ hΦ => AnalyticAt.comp hΦ (hf.prod hg)
  exact key (fun w => psi w.1 w.2) (analyticOnNhd_psi (f e, g e) (h.trans_lt log_two_gt_eighth))

theorem analyticAt_upsilon {y c β : E → Mat} {e : E} (hy' : AnalyticAt ℂ y e) (hc' : AnalyticAt ℂ c e)
    (hβ' : AnalyticAt ℂ β e) (hy : ‖y e‖ ≤ 1 / 64) (hc : ‖c e‖ ≤ 1 / 64) (hβ : ‖β e‖ ≤ 1 / 64) :
    AnalyticAt ℂ (fun e => upsilon (y e) (c e) (β e)) e := by
  obtain ⟨h1, h2⟩ := upsilon_args hy hc hβ
  unfold upsilon
  exact analyticAt_psi_comp hy' (analyticAt_psi_comp (hc'.add hβ') (hy'.add hc').neg (h1.trans (by norm_num)))
    (h2.trans (by norm_num))

theorem analyticAt_omega {α β c : E → Mat} {e : E} (hα' : AnalyticAt ℂ α e) (hβ' : AnalyticAt ℂ β e)
    (hc' : AnalyticAt ℂ c e) {r : ℝ} (hr : r ≤ 1 / 1024) (hα : ‖α e‖ ≤ r) (hβ : ‖β e‖ ≤ r) (hc : ‖c e‖ ≤ r) :
    AnalyticAt ℂ (fun e => omega (α e) (β e) (c e)) e := by
  have n1 : ‖-(β e + c e)‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ, hc])
  have nu := norm_inner_le hr hβ hc
  unfold omega
  have b1 : ‖β e‖ + ‖-(β e + c e)‖ ≤ 1 / 8 := by linarith only [n1, hβ, hr]
  have b2 : ‖α e‖ + ‖psi (β e) (-(β e + c e))‖ ≤ 1 / 8 := by linarith only [nu, hα, hr]
  exact (analyticAt_psi_comp hα' (analyticAt_psi_comp hβ' (hβ'.add hc').neg b1) b2).sub (hα'.sub hc')

theorem upsilon_mem (hG : G.LieInput) {y c β : Mat} (hy' : y ∈ G.lieC) (hc' : c ∈ G.lieC) (hβ' : β ∈ G.lieC)
    (hy : ‖y‖ ≤ 1 / 128) (hc : ‖c‖ ≤ 1 / 128) (hβ : ‖β‖ ≤ 1 / 128) : upsilon y c β ∈ G.lieC := by
  have a1 := norm_add_le c β
  have a2 : ‖-(y + c)‖ ≤ ‖y‖ + ‖c‖ := by rw [norm_neg]; exact norm_add_le y c
  have h1 : ‖c + β‖ + ‖-(y + c)‖ ≤ 1 / 32 := by linarith only [a1, a2, hy, hc, hβ]
  have h2 := norm_psi_le_mul (h1.trans (by norm_num))
  have hadd : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y + Z ∈ G.lieC := (G.lieCSubmodule hG).add_mem
  have hneg : ∀ {Y : Mat}, Y ∈ G.lieC → -Y ∈ G.lieC := (G.lieCSubmodule hG).neg_mem
  exact psi_mem hG hy' (psi_mem hG (hadd hc' hβ') (hneg (hadd hy' hc')) (h1.trans_lt (by norm_num)))
    (by linarith only [h1, h2, hy])

theorem omega_mem (hG : G.LieInput) {α β c : Mat} (hα' : α ∈ G.lieC) (hβ' : β ∈ G.lieC) (hc' : c ∈ G.lieC) {r : ℝ}
    (hr : r ≤ 1 / 1024) (hα : ‖α‖ ≤ r) (hβ : ‖β‖ ≤ r) (hc : ‖c‖ ≤ r) : omega α β c ∈ G.lieC := by
  have n1 : ‖-(β + c)‖ ≤ 2 * r := by rw [norm_neg]; exact (norm_add_le _ _).trans (by linarith only [hβ, hc])
  have nu := norm_inner_le hr hβ hc
  have hadd : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y + Z ∈ G.lieC := (G.lieCSubmodule hG).add_mem
  have hneg : ∀ {Y : Mat}, Y ∈ G.lieC → -Y ∈ G.lieC := (G.lieCSubmodule hG).neg_mem
  exact (G.lieCSubmodule hG).sub_mem (psi_mem hG hα' (psi_mem hG hβ' (hneg (hadd hβ' hc'))
    (by linarith only [n1, hβ, hr])) (by linarith only [nu, hα, hr])) ((G.lieCSubmodule hG).sub_mem hα' hc')

theorem analyticAt_expU {f : E → Mat} {e : E} (hf : AnalyticAt ℂ f e) (c : ℂ) :
    AnalyticAt ℂ (fun e => ((expU (c • f e) : GLN) : Mat)) e := by
  have h : AnalyticAt ℂ (fun e => c • f e) e := hf.fun_const_smul
  have key : ∀ g : E → Mat, AnalyticAt ℂ g e → AnalyticAt ℂ (fun e => exp (g e)) e := fun g hg =>
    (NormedSpace.exp_analytic (g e)).comp hg
  exact key _ h

theorem analyticAt_expMul {n : ℕ} [NeZero n] {a : ℂ} {A : E → Form1 N n} {U : E → Config N n} {e : E} {ν : Fin 4}
    {x : Site n} (hA : AnalyticAt ℂ (fun e => A e ν x) e) (hU : AnalyticAt ℂ (fun e => (U e ν x : Mat)) e) :
    AnalyticAt ℂ (fun e => (expMul a (A e) (U e) ν x : Mat)) e := (analyticAt_expU hA (Complex.I * a)).fun_mul hU

omit [NeZero N] in
theorem analyticAt_Ds2 {n : ℕ} [NeZero n] {a : ℂ} {U : E → Config N n} {K : E → Form2 N n} {e : E}
    (hU : ∀ μ x, AnalyticAt ℂ (fun e => (U e μ x : Mat)) e) (hK : ∀ μ ν x, AnalyticAt ℂ (fun e => K e μ ν x) e)
    (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun e => Ds2 a (U e) (K e) μ x) e := by
  simp only [Ds2]
  refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
  by_cases hν : ν ≠ μ
  · simp only [hν, ne_eq, not_false_eq_true, ↓reduceIte, Dbw]
    have hb : AnalyticAt ℂ (fun e => (((U e).val ⟨x, ν, false⟩ : GLN) : Mat)) e :=
      RelativeAverage.inv_analyticAt (hU ν (x - unit n ν))
    exact ((SFBounds.Ad_analyticAt hb (hK _ _ _)).sub (hK _ _ _)).fun_const_smul
  · simp only [hν, ↓reduceIte]
    exact analyticAt_const

omit [NeZero N] in
theorem analyticAt_D0 {n : ℕ} [NeZero n] {a : ℂ} {U : E → Config N n} {ψ : E → Form0 N n} {e : E} {μ : Fin 4}
    {x : Site n} (hU : AnalyticAt ℂ (fun e => (U e μ x : Mat)) e) (hψ : ∀ x, AnalyticAt ℂ (fun e => ψ e x) e) :
    AnalyticAt ℂ (fun e => D0 a (U e) (ψ e) μ x) e := by
  simp only [D0, Dfw]
  exact ((SFBounds.Ad_analyticAt hU (hψ _)).sub (hψ _)).fun_const_smul

end Maps

/-! ### The quintuple `P₁` -/

section Fin

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))}
  {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {D : ℝ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

omit [NeZero N] in
lemma aC_ne_zero : aC S ≠ 0 := by
  have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (a0_pos S).ne'
  exact this

omit [NeZero N] in
/-- `e^{iY} ∈ G^c` for `Y ∈ 𝔤^c`. -/
lemma expU_mem_complexified (hG : G.LieInput) {Y : Mat} (hY : Y ∈ G.lieC) : expU (Complex.I • Y) ∈ G.complexified := by
  have h := expMul_mem 1 hG (n := 1) (U := 1) (fun _ _ => G.complexified.one_mem) (A := fun _ _ => Y) (fun _ _ => hY)
    0 0
  have e : expMul (1 : ℂ) (fun _ _ => Y) (1 : Config N 1) 0 0 = expU (Complex.I • Y) := by
    show expU ((Complex.I * 1) • Y) * 1 = _
    rw [mul_one, mul_one]
  rwa [e] at h

omit [NeZero N] in
lemma D0_mem_lieC (hG : G.LieInput) {n : ℕ} [NeZero n] (a : ℂ) {U : Config N n} (hU : ∀ μ x, U μ x ∈ G.complexified)
    {ψ : Form0 N n} (hψ : ∀ x, ψ x ∈ G.lieC) (μ : Fin 4) (x : Site n) : D0 a U ψ μ x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sub_mem
    (GaugeGroup.Ad_mem_lieC hG (hU μ x) (hψ _)) (hψ _))

/-- **The quintuple `P₁` has values in `𝔤^c`.** -/
theorem Quint.InLie.fin {Q : Quint N (SequenceAverages.N0 S)} (hQ : Q.InLie G) (h : Q.Near X x₀ crd D) :
    (Q.fin hG X x₀ crd).InLie G := by
  have sm : ∀ (c : ℂ) {Y : Mat}, Y ∈ G.lieC → c • Y ∈ G.lieC := fun c Y hY => (G.lieCSubmodule hG).smul_mem c hY
  have add : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y + Z ∈ G.lieC := (G.lieCSubmodule hG).add_mem
  have sub : ∀ {Y Z : Mat}, Y ∈ G.lieC → Z ∈ G.lieC → Y - Z ∈ G.lieC := (G.lieCSubmodule hG).sub_mem
  have neg : ∀ {Y : Mat}, Y ∈ G.lieC → -Y ∈ G.lieC := (G.lieCSubmodule hG).neg_mem
  have zero : (0 : Mat) ∈ G.lieC := (G.lieCSubmodule hG).zero_mem
  have hlin : ∀ x, linExp (a0 S) (Q.cst x₀) crd x ∈ G.lieC := Quint.fg_mem hQ.A hQ.B hG
  have hg : ∀ x, Q.fg x₀ crd x ∈ G.complexified := fun x => expU_mem_complexified hG (hlin x)
  have hAd : ∀ x {Y : Mat}, Y ∈ G.lieC → Ad (Q.fg x₀ crd x) Y ∈ G.lieC := fun x Y hY => Ad_expU_mem hG (hlin x) hY
  have hC : ∀ ν, Q.cst x₀ ν ∈ G.lieC := fun ν => add (hQ.A ν x₀) (hQ.B ν x₀)
  have h1 : ∀ μ x, (1 : Config N (SequenceAverages.N0 S)) μ x ∈ G.complexified := fun _ _ => G.complexified.one_mem
  have hb1 : ∀ {A : Form1 N (SequenceAverages.N0 S)}, (∀ ν x, A ν x ∈ G.lieC) → ∀ μ x,
      expMul (aC S) A 1 μ x ∈ G.complexified := fun hA => expMul_mem _ hG h1 hA
  have hBh : ∀ ν x, Q.hatB x₀ ν x ∈ G.lieC := fun ν x => add (hQ.B ν x) (hQ.A ν x₀)
  refine ⟨fun ν x => ?_, fun ν x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_, fun μ ν x => ?_⟩
  · simp only [Quint.fin]
    split_ifs with hx
    · refine hAd x (add (sub (hQ.A ν x) (hQ.A ν x₀)) (sm _ (omega_mem hG (sm _ (hQ.A ν x)) (sm _ (hQ.B ν x))
        (sm _ (hQ.A ν x₀)) (le_refl (1 / 1024 : ℝ)) ?_ ?_ ?_)))
      · rw [norm_aC_smul]; exact h.smallA ν x hx
      · rw [norm_aC_smul]; exact h.smallB ν x hx
      · rw [norm_aC_smul]; exact h.smallA ν x₀ (h.base ν)
    · exact zero
  · simp only [Quint.fin]
    split_ifs with hx
    · refine sm _ (upsilon_mem hG (hlin x) (sm _ (hC ν)) (sm _ (sub (hQ.B ν x) (hQ.B ν x₀)))
        ((h.small x hx.1).trans (by norm_num)) ?_ ?_)
      · rw [norm_real_smul (a0_pos S).le]; exact (h.smallC ν).trans (by norm_num)
      · rw [norm_real_smul (a0_pos S).le]
        have h2 := h.smallB ν x hx
        have h3 := h.smallB ν x₀ (h.base ν)
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (a0_pos S).le).trans (by linarith only [h2, h3])
    · exact zero
  · simp only [Quint.fin]
    split_ifs
    · exact hAd x (hQ.K μ ν x)
    · exact zero
  · simp only [Quint.fin]
    split_ifs
    · exact hAd x (hQ.ψ x)
    · exact zero
  · simp only [Quint.fin]
    split_ifs with hx
    · refine add (hAd x ?_) ?_
      · refine add (add (hQ.p μ x) (sub (current_mem_lieC _ hG (hb1 hBh) μ x) (current_mem_lieC _ hG (hb1 hQ.B) μ x)))
          (sub (D0_mem_lieC hG _ (hb1 hQ.B) hQ.ψ μ x) (D0_mem_lieC hG _ (hb1 hBh) hQ.ψ μ x))
      · -- the divergence at the bonds which enter
        have hK : ∀ μ ν x, AdF2 (Q.fg x₀ crd) Q.K μ ν x ∈ G.lieC := fun μ ν x => hAd x (hQ.K μ ν x)
        have hV : ∀ μ x, (1 : Config N (SequenceAverages.N0 S)).gauge (Q.fg x₀ crd) μ x ∈ G.complexified := fun μ x =>
          G.complexified.mul_mem (G.complexified.mul_mem (hg x) (h1 μ x)) (G.complexified.inv_mem (hg _))
        have e : Ds2 (aC S) (expMul (aC S) (Q.fG x₀ crd) 1) (AdF2 (Q.fg x₀ crd) Q.K) μ x =
            Ds2 (aC S) ((1 : Config N (SequenceAverages.N0 S)).gauge (Q.fg x₀ crd)) (AdF2 (Q.fg x₀ crd) Q.K) μ x :=
          Ds2_congr_stencil (fun ν hν => by
            obtain ⟨b1, -, b3, -⟩ := (hx.2 ν hν).2
            exact Quint.expMul_fG h ⟨b1, b3⟩) fun _ _ => ⟨rfl, rfl⟩
        rw [e]
        exact sub (Ds2_mem _ hG hV hK μ x) (Ds2_mem _ hG h1 hK μ x)
    · exact zero
  · have hs : PlaqIn (fineSet S X) ν μ x ↔ PlaqIn (fineSet S X) μ ν x := by
      constructor <;> rintro ⟨a1, a2, a3, a4⟩ <;> exact ⟨a1, a3, a2, by rwa [add_right_comm]⟩
    simp only [Quint.fin]
    by_cases hp : PlaqIn (fineSet S X) μ ν x
    · rw [ite_eq_left hp, ite_eq_left (hs.2 hp), hQ.skew μ ν x]
      show Ad _ (-_) = -Ad _ _
      rw [Ad_neg]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp (hs.1 h), neg_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The quintuple `P₁` is analytic in the parameters.** -/
theorem AnQuint.fin {Q : E → Quint N (SequenceAverages.N0 S)} {e : E} (hQ : AnQuint Q e) (h : (Q e).Near X x₀ crd D) :
    AnQuint (fun e => (Q e).fin hG X x₀ crd) e := by
  have ha := a0_pos S
  have hC : ∀ ν, AnalyticAt ℂ (fun e => (Q e).cst x₀ ν) e := fun ν => (hQ.A ν x₀).add (hQ.B ν x₀)
  have hlin : ∀ x, AnalyticAt ℂ (fun e => linExp (a0 S) ((Q e).cst x₀) crd x) e := fun x =>
    Finset.analyticAt_fun_sum _ fun ν _ => (hC ν).fun_const_smul
  have hg : ∀ x, AnalyticAt ℂ (fun e => (((Q e).fg x₀ crd x : GLN) : Mat)) e := fun x => analyticAt_expU (hlin x) _
  have hAd : ∀ x {f : E → Mat}, AnalyticAt ℂ f e → AnalyticAt ℂ (fun e => Ad ((Q e).fg x₀ crd x) (f e)) e :=
    fun x f hf => SFBounds.Ad_analyticAt (hg x) hf
  have h1 : ∀ μ x, AnalyticAt ℂ (fun _ : E => (((1 : Config N (SequenceAverages.N0 S)) μ x : GLN) : Mat)) e :=
    fun _ _ => analyticAt_const
  have hB : ∀ μ x, AnalyticAt ℂ (fun e => (((Q e).base (aC S) μ x : GLN) : Mat)) e := fun μ x =>
    analyticAt_expMul (hQ.B μ x) (h1 μ x)
  have hBh : ∀ μ x, AnalyticAt ℂ (fun e => ((expMul (aC S) ((Q e).hatB x₀) 1 μ x : GLN) : Mat)) e := fun μ x =>
    analyticAt_expMul ((hQ.B μ x).add (hQ.A μ x₀)) (h1 μ x)
  refine ⟨fun ν x => ?_, fun ν x => ?_, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
  · simp only [Quint.fin]
    split_ifs with hx
    · refine hAd x (((hQ.A ν x).sub (hQ.A ν x₀)).add (AnalyticAt.fun_const_smul (analyticAt_omega (hQ.A ν x).fun_const_smul
        (hQ.B ν x).fun_const_smul (hQ.A ν x₀).fun_const_smul (le_refl (1 / 1024 : ℝ)) ?_ ?_ ?_)))
      · rw [norm_aC_smul]; exact h.smallA ν x hx
      · rw [norm_aC_smul]; exact h.smallB ν x hx
      · rw [norm_aC_smul]; exact h.smallA ν x₀ (h.base ν)
    · exact analyticAt_const
  · simp only [Quint.fin]
    split_ifs with hx
    · refine AnalyticAt.fun_const_smul (analyticAt_upsilon (hlin x) (hC ν).fun_const_smul
        ((hQ.B ν x).sub (hQ.B ν x₀)).fun_const_smul ((h.small x hx.1).trans (by norm_num)) ?_ ?_)
      · rw [norm_real_smul ha.le]; exact (h.smallC ν).trans (by norm_num)
      · rw [norm_real_smul ha.le]
        have h2 := h.smallB ν x hx
        have h3 := h.smallB ν x₀ (h.base ν)
        exact (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ha.le).trans (by linarith only [h2, h3])
    · exact analyticAt_const
  · simp only [Quint.fin]
    split_ifs
    · exact hAd x (hQ.K μ ν x)
    · exact analyticAt_const
  · simp only [Quint.fin]
    split_ifs
    · exact hAd x (hQ.ψ x)
    · exact analyticAt_const
  · simp only [Quint.fin]
    split_ifs with hx
    · refine (hAd x ?_).add ?_
      · exact ((hQ.p μ x).add ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hBh) μ) x).sub
          (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_current (aC S) hG hB) μ) x))).add
            ((analyticAt_D0 (hB μ x) hQ.ψ).sub (analyticAt_D0 (hBh μ x) hQ.ψ))
      · have hK : ∀ μ ν x, AnalyticAt ℂ (fun e => AdF2 ((Q e).fg x₀ crd) (Q e).K μ ν x) e := fun μ ν x =>
          hAd x (hQ.K μ ν x)
        have hd : AnalyticAt ℂ (fun e => Ds2 (aC S) (expMul (aC S) ((Q e).fG x₀ crd) 1) (AdF2 ((Q e).fg x₀ crd) (Q e).K)
            μ x) e := by
          simp only [Ds2]
          refine Finset.analyticAt_fun_sum _ fun ν _ => ?_
          by_cases hν : ν ≠ μ
          · simp only [hν, ne_eq, not_false_eq_true, ↓reduceIte, Dbw]
            obtain ⟨b1, -, b3, -⟩ := (hx.2 ν hν).2
            have hG' : AnalyticAt ℂ (fun e => (Q e).fG x₀ crd ν (x - unit _ ν)) e := by
              refine AnalyticAt.fun_const_smul (analyticAt_upsilon (hlin _) (hC ν).fun_const_smul
                (hC ν).neg.fun_const_smul ((h.small _ b1).trans (by norm_num)) ?_ ?_)
              · rw [norm_real_smul ha.le]; exact (h.smallC ν).trans (by norm_num)
              · rw [norm_real_smul ha.le, norm_neg]; exact (h.smallC ν).trans (by norm_num)
            have hb : AnalyticAt ℂ (fun e => (((expMul (aC S) ((Q e).fG x₀ crd) 1).val ⟨x, ν, false⟩ : GLN) : Mat)) e :=
              RelativeAverage.inv_analyticAt (analyticAt_expMul hG' (h1 ν _))
            exact ((SFBounds.Ad_analyticAt hb (hK _ _ _)).sub (hK _ _ _)).fun_const_smul
          · simp only [hν, ↓reduceIte]
            exact analyticAt_const
        exact hd.sub (analyticAt_Ds2 h1 hK μ x)
    · exact analyticAt_const

end Fin

/-! ### The second order -/

section Main

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput} {X : Set (Tor (ellT S.L S.mT))} {j : ℕ}
  {β : ℝ} {x₀ : Site (SequenceAverages.N0 S)} {crd : Site (SequenceAverages.N0 S) → Fin 4 → ℤ} {δ s₁ s₂ : ℝ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The weights and the number `σ`** (`eq:finer-sigma`): with `M = δ_Z(s₂ + s₁²)` the numbers of `P₁`, in the units of
the radii, are at most `σ ≤ ¼`. -/
structure QWeights.Small (w : QWeights) (N : ℕ) (M σ : ℝ) : Prop where
  pos : 0 < σ
  le : σ ≤ 1 / 4
  h₁ : w.w₁ * (2 ^ 14 * M) ≤ σ
  h₂ : w.w₂ * (2 ^ 17 * M) ≤ σ
  h₃ : w.w₃ * (2 ^ 30 * Real.sqrt N * M) ≤ σ
  h₄ : w.w₄ * (3 * M) ≤ σ

/-- **The number `𝒩_Z(P₁) ≤ σ`.** -/
theorem Quint.Num.semZ_fin_le (hj : j ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {Q : Quint N (SequenceAverages.N0 S)}
    (hg : BoxGeom S X j δ x₀ crd) (hs : SmallNum δ s₁ s₂) (hQ : Q.Num X j β s₁ s₂) (hl : Q.InLie G) {w : QWeights} {σ : ℝ}
    (hw : w.Small N (δ * (s₂ + s₁ ^ 2)) σ) :
    semZ hG S X j β w (QCoord.ofQuint (Q.fin hG X x₀ crd)) ≤ σ := by
  have hs2 := hs.s₂_nonneg
  have hδ := hg.one_le
  have hsq := sq_nonneg s₁
  have hM2 : s₂ + s₁ ^ 2 ≤ δ * (s₂ + s₁ ^ 2) := le_mul_of_one_le_left (add_nonneg hs2 hsq) hδ
  set M := δ * (s₂ + s₁ ^ 2) with hM
  have hM0 : 0 ≤ M := (add_nonneg hs2 hsq).trans hM2
  have hsM : 3 * s₂ ≤ 3 * M := by linarith only [hM2, hsq]
  have e := QCoord.toQuint_ofQuint (hG := hG) (hl.fin (hG := hG) (hQ.near hg hs))
  have eA : prA hG S (QCoord.ofQuint (Q.fin hG X x₀ crd)) = (Q.fin hG X x₀ crd).A := congrArg Quint.A e
  have eB : prB hG S (QCoord.ofQuint (Q.fin hG X x₀ crd)) = (Q.fin hG X x₀ crd).B := congrArg Quint.B e
  have eK : prK hG S (QCoord.ofQuint (Q.fin hG X x₀ crd)) = (Q.fin hG X x₀ crd).K := congrArg Quint.K e
  have eψ : prψ hG S (QCoord.ofQuint (Q.fin hG X x₀ crd)) = (Q.fin hG X x₀ crd).ψ := congrArg Quint.ψ e
  have ep := congrArg Quint.p e
  have mul : ∀ (v : ℝ≥0) {a b : ℝ}, a ≤ b → v * b ≤ σ → (v : ℝ) * a ≤ σ := fun v a b h1 h2 =>
    (mul_le_mul_of_nonneg_left h1 v.2).trans h2
  refine semZ_le_iff.2 ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine mul _ ?_ hw.h₁
    refine (sem1_le_iff (by positivity)).2 ?_
    rw [eA]; exact hQ.fin_A hG hj hβ0 hβ1 hg hs
  · refine mul _ (b := 2 ^ 14 * M) ?_ hw.h₁
    refine ((sem0_le_iff (h := 3 * s₂) (by positivity)).2 ?_).trans (by linarith only [hsM, hM0])
    rw [eψ]; exact hQ.fin_ψ hG hj hβ1 hg hs
  · refine mul _ ?_ hw.h₂
    refine (semB_le_iff (by positivity)).2 ?_
    rw [eB]; exact hQ.fin_B hG hg hs
  · refine mul _ ?_ hw.h₃
    refine (semP_le_iff (by positivity)).2 fun μ x hx => ?_
    have h1 := hQ.fin_p hG hg hs hx
    rw [← ep] at h1
    exact h1
  · refine mul _ (b := 3 * M) ?_ hw.h₄
    refine ((sem2_le_iff (h := 3 * s₂) (by positivity)).2 ?_).trans hsM
    rw [eK]; exact hQ.fin_K hG hj hβ1 hg hs

/-- **`prop:finer-second-order`, for a family of pairs.** Let `q(w)`, `w ∈ Ω`, be a family of pairs along which `f` is
holomorphic, and let `Q(w)` be a family of quintuples with the numbers `s₁`, `s₂` such that at the real points `q(w)` is a
real pair of `𝔇` whose transform by a fixed gauge transformation `v` with values in `G` is the pair of `Q(w)` on `X`. Then
`|f(q(w)) - f(1, 0)| ≤ 8ϱσ²` on `Ω`. -/
theorem TrivTerm.family_norm_sub_le (hsimple : G.IsSimple) (hj : j ≤ S.k) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {w₀ : QWeights}
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG X j β w₀ 𝔇 f ϱ) (hg : BoxGeom S X j δ x₀ crd) (hs : SmallNum δ s₁ s₂) {σ : ℝ}
    (hw₀ : w₀.Small N (δ * (s₂ + s₁ ^ 2)) σ)
    {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {Q : (ι → ℂ) → Quint N (SequenceAverages.N0 S)} (hQa : ∀ w ∈ Ω, AnQuint Q w) (hQl : ∀ w ∈ Ω, (Q w).InLie G)
    (hQn : ∀ w ∈ Ω, (Q w).Num X j β s₁ s₂)
    (hQr : ∀ w ∈ Ω, star w = w → ∀ ν, (Q w).A ν x₀ ∈ G.lie ∧ (Q w).B ν x₀ ∈ G.lie)
    {q : (ι → ℂ) → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    (hqa : AnalyticOnNhd ℂ (fun w => f (q w)) Ω) (hqr : ∀ w ∈ Ω, star w = w → q w ∈ 𝔇 ∧ IsRealPair G (q w))
    {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hv : ∀ x, v x ∈ G.carrier)
    (hq1 : ∀ w ∈ Ω, star w = w → ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (Q w).cfg (aC S) μ x = (q w).1.gauge v μ x)
    (hq2 : ∀ w ∈ Ω, star w = w → ∀ μ x, IsInteriorBond S (fineSet S X) μ x →
      (Q w).second (aC S) hG μ x = Ad (v x) ((q w).2 μ x)) {w : ι → ℂ} (hw : w ∈ Ω) :
    ‖f (q w) - f (1, 0)‖ ≤ 8 * ϱ * σ ^ 2 := by
  set P : (ι → ℂ) → QCoord hG S := fun w => QCoord.ofQuint ((Q w).fin hG X x₀ crd) with hP
  have hnear : ∀ w ∈ Ω, (Q w).Near X x₀ crd (δ * (S.L : ℝ) ^ j) := fun w hw => (hQn w hw).near hg hs
  have hPq : ∀ w ∈ Ω, (P w).toQuint = (Q w).fin hG X x₀ crd := fun w hw =>
    QCoord.toQuint_ofQuint ((hQl w hw).fin (hnear w hw))
  have hPs : ∀ w ∈ Ω, semZ hG S X j β w₀ (P w) ≤ σ := fun w hw =>
    (hQn w hw).semZ_fin_le hj hβ0 hβ1 hg hs (hQl w hw) hw₀
  have hPs1 : ∀ w ∈ Ω, semZ hG S X j β w₀ (P w) < 1 := fun w hw =>
    (hPs w hw).trans_lt (hw₀.le.trans_lt (by norm_num))
  have hPa : ∀ w ∈ Ω, AnalyticAt ℂ P w := fun w hw => ((hQa w hw).fin (hG := hG) (hnear w hw)).ofQuint
  -- the equality at the real points
  have hreal : ∀ w ∈ Ω, star w = w → f ((P w).toQuint.cfg (aC S), (P w).toQuint.second (aC S) hG) = f (q w) :=
    fun w hw hwr => by
      obtain ⟨d1, d2⟩ := hqr w hw hwr
      have hC : ∀ x, (Q w).fg x₀ crd x ∈ G.carrier := fun x => by
        refine RetainedSmallField.expU_mem_of_lie ?_
        refine Finset.sum_induction _ (· ∈ G.lie) (fun a b ha hb => hG.add_mem a ha b hb) G.zero_mem_lie fun ν _ => ?_
        obtain ⟨r1, r2⟩ := hQr w hw hwr ν
        exact G.smul_mem_lie (hG.add_mem _ r1 _ r2) _
      refine hf.gauge (q w) d1 _ (hf.mem _ (hPs1 w hw)) d2 (fun x => (Q w).fg x₀ crd x * v x)
        (fun x => G.carrier.mul_mem (hC x) (hv x)) (fun μ x hx => ?_) fun μ x hx => ?_
      · show (P w).toQuint.cfg (aC S) μ x = _
        rw [hPq w hw, Quint.fin_cfg (hnear w hw) hx]
        show _ * (Q w).cfg (aC S) μ x * _ = _ * _ * _ * _
        rw [hq1 w hw hwr μ x hx]
        show _ * (_ * _ * _) * _ = _
        rw [mul_inv_rev]
        group
      · show (P w).toQuint.second (aC S) hG μ x = _
        rw [hPq w hw, Quint.fin_second (hnear w hw) (hQl w hw).A (hQl w hw).B hx, hq2 w hw hwr μ x hx, ← Ad_mul]
  -- the continuation
  have heq : f ((P w).toQuint.cfg (aC S), (P w).toQuint.second (aC S) hG) - f (q w) = 0 := by
    have ha : AnalyticOnNhd ℂ (fun w => f ((P w).toQuint.cfg (aC S), (P w).toQuint.second (aC S) hG) - f (q w)) Ω :=
      fun w hw => by
        have h1 := hf.holo (P w) (hPs1 w hw)
        have h2 : AnalyticAt ℂ ((fun P : QCoord hG S => f (P.toQuint.cfg (aC S), P.toQuint.second (aC S) hG)) ∘ P) w :=
          h1.comp (hPa w hw)
        exact h2.sub (hqa w hw)
    exact eq_zero_of_real_points ho hc hst ha (fun w hw hwr => sub_eq_zero.2 (hreal w hw hwr)) hw
  rw [← sub_eq_zero.1 heq]
  exact hf.norm_sub_le hsimple hw₀.pos hw₀.le (hPs w hw)

end Main

end CoreLean.WilsonLoop

end
