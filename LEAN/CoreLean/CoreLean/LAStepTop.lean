module

public import CoreLean.LADivRestrict
public import CoreLean.LAPairDef
public import CoreLean.LARestrForms
public import CoreLean.LocalisedActionStatement

@[expose] public section

/-! # The representatives of (ii) at one triple of radii

BALABAN_CORE.tex, `prop:localised-action`(ii). The representatives of the pairs have numbers `B_r'`, `α'₀`, `α'₁` with
`eq:localised-space-radii`, and one restriction to `Y` may have representatives with different numbers. The conditions of
`def:pair-space` grow with `α'₀`, `α'₁`, and `B_r'α'₀`, so all of them are representatives with the numbers
`α*₀ = min(c_sp, Lα₀/6, α₁/(4C₁₈M))`, `α*₁ = min(c_sp, Lα₁/2)`, `B* = min(c_sp, B_rα*₀)/α*₀ ∈ [1, B_r]`. The setting with
`B_r` replaced by `B*` has the same background and old terms (the spaces of the terms become smaller), and the potentials
of the step are formed in it.
* `PairSpaceRep.withBr_mono`, `pairSpace_withBr_sub`, `OldFamily.withBr`.
* `StepGeometry.withBr`, `StepCouplings.withBr`.
* `topα₀`, `topα₁`, `topBr`, `LocRadii.top_le`, `StepRep.withBr_mono`.
* `SpaceChoice.restr`: the forms `K`, `ψ` of a datum may be taken `0` off `Z`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace RetainedSmallField

variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
/-- The gauge of a box with a larger bound. -/
theorem _root_.CoreLean.WalkFamilies.BoxGaugeG.mono {U : Config N (SequenceAverages.N0 S)} {j : ℕ} {B : CoverGridBox}
    {K K' : ℝ} (h : WalkFamilies.BoxGaugeG G S U j B K) (hK : K ≤ K') : WalkFamilies.BoxGaugeG G S U j B K' := by
  obtain ⟨v, A, hv, hA, hrel, hb, hDb⟩ := h
  exact ⟨v, A, hv, hA, hrel, fun μ x h1 h2 => (hb μ x h1 h2).trans hK,
    fun μ ν x h1 h2 h3 h4 => (hDb μ ν x h1 h2 h3 h4).trans hK⟩

omit [NeZero N] in
theorem DivergenceFormsOn.mono_size {βd : ℝ} {X : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
    {j : ℕ} {γ γ' : ℝ} {J : Form1 N (SequenceAverages.N0 S)} {K : Form2 N (SequenceAverages.N0 S)}
    {ψ : Form0 N (SequenceAverages.N0 S)} {p : Form1 N (SequenceAverages.N0 S)}
    (hD : DivergenceFormsOn S hG βd X U j γ J K ψ p) (hγ : γ ≤ γ') : DivergenceFormsOn S hG βd X U j γ' J K ψ p :=
  ⟨hD.K_mem, hD.ψ_mem, hD.p_mem, hD.eq, hD.K_sup.trans hγ, hD.K_holder.trans hγ, hD.ψ_sup.trans hγ,
    hD.ψ_holder.trans hγ, hD.p_sup.trans hγ, hD.K_skew⟩

/-- The bound of the gauge of a box grows with `B_rα₀`. -/
theorem boxBound_mono (S : SeqDom) (j : ℕ) (B : CoverGridBox) {Br Br' α₀ α₀' : ℝ} (h : Br * α₀ ≤ Br' * α₀') :
    boxSide S j B / sp S.L S.k j * Br * α₀ ≤ boxSide S j B / sp S.L S.k j * Br' * α₀' := by
  have hb : 0 ≤ boxSide S j B / sp S.L S.k j := by
    have := gridSide_pos S S.mM j
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
    unfold boxSide
    positivity
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hb

/-- **The conditions (i)–(iv) grow with `α₀`, `α₁`, `γ₀`, and `B_rα₀`.** -/
theorem PairSpaceRep.withBr_mono {Q : PairSetting hG S} {Br Br' : ℝ} {hBr : 1 ≤ Br} {hBr' : 1 ≤ Br'} {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ γ₀ α₀' α₁' γ₀' : ℝ} {q : PairOn (N := N) S X}
    {U : SupportedConfig S (fineSet S X) N} {A' : XBonds S X → Mat}
    (h : PairSpaceRep (Q.withBr Br hBr) j X α₀ α₁ γ₀ q U A') (h0 : α₀ ≤ α₀') (h1 : α₁ ≤ α₁') (h2 : γ₀ ≤ γ₀')
    (hB : Br * α₀ ≤ Br' * α₀') : PairSpaceRep (Q.withBr Br' hBr') j X α₀' α₁' γ₀' q U A' := by
  have hsq : ∀ m : ℕ, 0 ≤ (a0 S / sp S.L S.k m) ^ 2 := fun m => sq_nonneg _
  exact ⟨h.second_mem, h.rep, h.real_mem, fun μ ν x h₁ h₂ => (h.real_plaq μ ν x h₁ h₂).trans
    (mul_le_mul_of_nonneg_right h0 (hsq j)), fun B hB' => BoxGauge.mono (h.real_boxes B hB') (boxBound_mono S j B hB),
    h.form_mem, h.form_sup.trans h1, h.form_grad.trans h1, fun μ ν x h₁ h₂ => (h.plaq_bound μ ν x h₁ h₂).trans
    (mul_le_mul_of_nonneg_right h0 (hsq j)), h.second_size.mono h2, h.derived.mono h0⟩

/-- **A smaller `B_r` gives a smaller space.** -/
theorem pairSpace_withBr_sub {Q : PairSetting hG S} {Br : ℝ} {hBr : 1 ≤ Br} (hle : Br ≤ Q.Br) {j : ℕ}
    {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ} : pairSpace₂ (Q.withBr Br hBr) j X α₀ α₁ ⊆ pairSpace₂ Q j X α₀ α₁ := by
  rintro q ⟨U, A', hR⟩
  have h0 : 0 ≤ α₀ := hR.second_size.1
  exact ⟨U, A', hR.withBr_mono (Br' := Q.Br) (hBr' := Q.one_le_Br) le_rfl le_rfl le_rfl
    (mul_le_mul_of_nonneg_right hle h0)⟩

/-- **The class of the pairs for a smaller `B_r`**: the pairs of the class in the smaller space, with the same arguments. -/
def TermDomain.withBr {Q : PairSetting hG S} {Br : ℝ} (hBr : 1 ≤ Br) (hle : Br ≤ Q.Br) {j : ℕ} {α₀ α₁ : ℝ}
    (𝔡 : TermDomain Q j α₀ α₁) : TermDomain (Q.withBr Br hBr) j α₀ α₁ where
  set X := 𝔡.set X ∩ pairSpace₂ (Q.withBr Br hBr) j X α₀ α₁
  arg := 𝔡.arg
  set_sub _ _ hq := hq.2
  interior_mem X q hq q' hq' he hi := ⟨𝔡.interior_mem X q hq.1 q' (pairSpace_withBr_sub hle hq') he hi, hq'⟩
  gauge_mem X q hq w hw h := ⟨𝔡.gauge_mem X q hq.1 w hw (pairSpace_withBr_sub hle h), h⟩
  over X := {p | p ∈ 𝔡.over X ∧ p.1 ∈ pairSpace₂ (Q.withBr Br hBr) j X α₀ α₁}
  over_set X q U h := ⟨𝔡.over_set X q U h.1, h.2⟩
  over_interior X q U h q' hq' he hi := ⟨𝔡.over_interior X q U h.1 q' (pairSpace_withBr_sub hle hq') he hi, hq'⟩
  over_gauge X q U h w hw hq := ⟨𝔡.over_gauge X q U h.1 w hw (pairSpace_withBr_sub hle hq), hq⟩
  trivial_arg := 𝔡.trivial_arg
  arg_interior := 𝔡.arg_interior
  move_mem X hX q U ha A' hR A ψ hA hψ hF hψ1 hψ2 A'' h :=
    ⟨𝔡.move_mem X hX q U ha A' (hR.withBr_mono (Br' := Q.Br) (hBr' := Q.one_le_Br) le_rfl le_rfl le_rfl
      (mul_le_mul_of_nonneg_right hle hR.second_size.1)) A ψ hA hψ hF hψ1 hψ2 A''
      (h.withBr_mono (Br' := Q.Br) (hBr' := Q.one_le_Br) le_rfl le_rfl le_rfl (mul_le_mul_of_nonneg_right hle h.second_size.1)), U, A'', h⟩

/-- **The old terms are old terms for a smaller `B_r`.** -/
def OldFamily.withBr {Q : PairSetting hG S} {Br : ℝ} (hBr : 1 ≤ Br) (hle : Br ≤ Q.Br) {j : ℕ} {α₀ α₁ E₀ κ : ℝ}
    (T : OldFamily Q j α₀ α₁ E₀ κ) : OldFamily (Q.withBr Br hBr) j α₀ α₁ E₀ κ where
  dom := T.dom.withBr hBr hle
  E := T.E
  holo X hX z hz _ c r f hf U hm := T.holo X hX z hz c r f hf U fun w hw => ⟨(hm w hw).1.1, (hm w hw).2⟩
  gauge_inv X hX z hz q hq := T.gauge_inv X hX z hz q hq.1
  bound X hX z hz q hq := T.bound X hX z hz q hq.1
  sum_covariant hj := by
    obtain ⟨ε, hε, h⟩ := T.sum_covariant hj
    exact ⟨ε, hε, fun r B hB hBn U hU hX hrX => h r B hB hBn U hU (fun X hXd => (hX X hXd).1) fun X hXd => (hrX X hXd).1⟩
  grid_covariant t ht X hX hsm z hz q U hq htq := T.grid_covariant t ht X hX hsm z hz q U hq.1 htq.1
  perm_covariant P hP X hX z hz q U hq hq1 hq2 hPq := T.perm_covariant P hP X hX z hz q U hq.1 hq1 hq2 hPq.1
  interior_local X hX z hz q hq q' hq' he hi := T.interior_local X hX z hz q hq.1 q' hq'.1 he hi

end RetainedSmallField

namespace RetainedUnit

open RetainedSmallField WalkFamilies

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}

/-- **The setting with `B_r` replaced.** -/
def StepGeometry.withBr (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (Br : ℝ) (hBr : 1 ≤ Br) :
    StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM :=
  { 𝒢 with
    Q := 𝒢.Q.withBr Br hBr
    numbers := ⟨𝒢.numbers.P_eq, 𝒢.numbers.βd_eq, 𝒢.numbers.layer_eq, 𝒢.numbers.block_eq, 𝒢.numbers.mc_eq,
      𝒢.numbers.κ₁_eq⟩ }

/-- **The couplings and the old terms in the setting with a smaller `B_r`.** -/
def StepCouplings.withBr {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
    (Br : ℝ) (hBr : 1 ≤ Br) (hle : Br ≤ 𝒢.Q.Br) : StepCouplings ρ (𝒢.withBr Br hBr) α₀ α₁ E₀ where
  g := 𝒞.g
  g_pos := 𝒞.g_pos
  T j := (𝒞.T j).withBr hBr hle
  β := 𝒞.β
  ℓr := 𝒞.ℓr
  ℓr_ge := 𝒞.ℓr_ge
  ref j h1 h2 hj := by
    obtain ⟨c, hc⟩ := 𝒞.ref j h1 h2 hj
    exact ⟨{ hΩ := c.hΩ, D := c.D, F₀ := c.F₀, move := c.move, inner := c.inner, cont := c.cont, cov := c.cov }, hc⟩

/-! ### The numbers of the representatives -/

/-- `α*₀`. -/
def topα₀ (L M α₀ α₁ csp C₁₈ : ℝ) : ℝ := min csp (min (L * α₀ / 6) (α₁ / (4 * C₁₈ * M)))

/-- `α*₁`. -/
def topα₁ (L α₁ csp : ℝ) : ℝ := min csp (L * α₁ / 2)

/-- `B*`. -/
def topBr (Br csp αt : ℝ) : ℝ := min csp (Br * αt) / αt

variable {L M csp C₁₈ : ℝ}

theorem topα₀_pos (hL : 0 < L) (hM : 0 < M) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hcsp : 0 < csp) (hC : 0 < C₁₈) :
    0 < topα₀ L M α₀ α₁ csp C₁₈ :=
  lt_min hcsp (lt_min (by positivity) (by positivity))

theorem topα₁_pos (hL : 0 < L) (hα₁ : 0 < α₁) (hcsp : 0 < csp) : 0 < topα₁ L α₁ csp :=
  lt_min hcsp (by positivity)

theorem topBr_mul {Br αt : ℝ} (hαt : 0 < αt) : topBr Br csp αt * αt = min csp (Br * αt) :=
  div_mul_cancel₀ _ hαt.ne'

theorem one_le_topBr {Br αt : ℝ} (hBr : 1 ≤ Br) (hαt : 0 < αt) (hle : αt ≤ csp) : 1 ≤ topBr Br csp αt := by
  unfold topBr
  rw [le_div_iff₀ hαt, one_mul]
  exact le_min hle (le_mul_of_one_le_left hαt.le hBr)

theorem topBr_le {Br αt : ℝ} (hαt : 0 < αt) : topBr Br csp αt ≤ Br := by
  unfold topBr
  rw [div_le_iff₀ hαt]
  exact min_le_right _ _

/-- **The numbers of a representative are at most `α*₀`, `α*₁`, `B*α*₀`.** -/
theorem LocRadii.top_le {Br Br₀ α₀' α₁' : ℝ} (hM : 0 < M) (hC : 0 < C₁₈) (hBr : 1 ≤ Br) (hBr₀ : Br ≤ Br₀)
    (h : LocRadii L M Br α₀ α₁ csp C₁₈ α₀' α₁') :
    α₀' ≤ topα₀ L M α₀ α₁ csp C₁₈ ∧ α₁' ≤ topα₁ L α₁ csp ∧
      Br * α₀' ≤ topBr Br₀ csp (topα₀ L M α₀ α₁ csp C₁₈) * topα₀ L M α₀ α₁ csp C₁₈ := by
  have h0 := h.pos₀
  have h1 := h.pos₁
  have hsum := h.sum
  have hBα : α₀' ≤ Br * α₀' := le_mul_of_one_le_left h0.le hBr
  have hle : α₀' ≤ topα₀ L M α₀ α₁ csp C₁₈ := by
    refine le_min (by linarith only [hsum, hBα, h1]) (le_min (by linarith only [h.six]) ?_)
    rw [le_div_iff₀ (by positivity)]
    linarith only [h.four]
  have hpos : 0 < topα₀ L M α₀ α₁ csp C₁₈ := h0.trans_le hle
  refine ⟨hle, le_min (by linarith only [hsum, hBα, h0]) (by linarith only [h.two]), ?_⟩
  rw [topBr_mul hpos]
  exact le_min (by linarith only [hsum, h1]) (mul_le_mul hBr₀ hle h0.le (by linarith only [hBr, hBr₀]))

/-- **A representative is a representative at larger numbers.** -/
theorem StepGeometry.StepRep.withBr_mono {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {Br Bt : ℝ}
    {hBr : 1 ≤ Br} {hBt : 1 ≤ Bt} {Z : Set 𝒢.Tr} {α₀' α₁' αt₀ αt₁ : ℝ} {q : PairOn (N := N) 𝒢.S Z}
    {U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N} {A' : XBonds 𝒢.S Z → Mat} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr Z α₀' α₁' q U A' K ψ p) (h0 : α₀' ≤ αt₀) (h1 : α₁' ≤ αt₁) (hB : Br * α₀' ≤ Bt * αt₀) :
    (𝒢.withBr Bt hBt).StepRep Bt hBt Z αt₀ αt₁ q U A' K ψ p :=
  ⟨h.rep.withBr_mono h0 h1 h0 hB, fun B hB' => (h.boxes B hB').mono (boxBound_mono 𝒢.S (n + 1) B hB),
    h.div.mono_size h0, h.skew⟩

/-- **The datum with the forms `K`, `ψ` restricted to `Z`**: the chart, the real part, and `A'` are the same. -/
def SpaceChoice.restr {S : SeqDom} {n : ℕ} {Q : PairSetting hG S} {hn : n < S.k} {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R}
    {Yt Z : Set (Tor (ellT S.L S.mT))} {q : PairOn (N := N) S Z} {α₀ α₁ : ℝ}
    (hN : 2 * (S.L ^ (n + 1) + 2) < SequenceAverages.N0 S) (c : SpaceChoice hG S n Q hn hmc hRS Yt q α₀ α₁) :
    SpaceChoice hG S n Q hn hmc hRS Yt q α₀ α₁ :=
  { c with
    K := restrK S Z c.K
    ψ := restrψ S Z c.ψ
    div := c.div.congr_forms hN (restrK_agree c.K) (restrψ_agree c.ψ)
    skew := restrK_skew c.skew }

end RetainedUnit
end CoreLean
