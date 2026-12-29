module

public import CoreLean.DT3
public import CoreLean.SmallPlaquettes
public import CoreLean.WilsonLoop.Core.ConstantShift
public import CoreLean.WilsonLoop.Core.FlatNumbers
public import CoreLean.WilsonLoop.Core.LinearGauge

/-!
# The numbers of a field in a gauge

`lem:gauge-numbers` (Core, `BALABAN_CORE.tex`): if `U^v = e^{ia₀A}` on the bonds of `X`, with `a_n‖A‖_∞ ≤ t_A` and
`a_n²‖∇A‖_∞ ≤ t_A`, then the numbers of `Ad_v𝐀` with the trivial gauge field are at most twice those of `𝐀` with the gauge
field `U`.

* `GaugeOn`: the gauge field, the gauge transformation, and the form `A`.
* `GaugeOn.norm_Ad_hol_sub_le`: the transports along a path in `X`.
* `GaugeOn.norm_sub_le`: the differences of `Ad_vf` from the covariant differences of `f`.
* `GaugeOn.flat1`: the lemma for a `1`-form.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedGauge RetainedVariational PairConcrete
  LatticePaths

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **A gauge field `U` which is `e^{ia₀A}` in the gauge `v`** on the bonds of `X`, with the numbers of `A` at scale `n`. -/
structure GaugeOn (G : GaugeGroup N) (S : SeqDom) (X : Set (Tor (ellT S.L S.mT))) (n : ℕ) (tA : ℝ)
    (U : Config N (SequenceAverages.N0 S)) (v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  hU : ∀ μ x, U μ x ∈ G.carrier
  hv : ∀ x, v x ∈ G.carrier
  hA : ∀ μ x, A μ x ∈ G.lie
  eq : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, U.gauge v μ x = expU (Complex.I • (aC S • A μ x))
  sup : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, sp S.L S.k n * ‖A μ x‖ ≤ tA
  grad : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → sp S.L S.k n ^ 2 * ‖dF S A μ ν x‖ ≤ tA
  nonneg : 0 ≤ tA
  small : tA ≤ 1 / 64

variable {X : Set (Tor (ellT S.L S.mT))} {n : ℕ} {tA : ℝ} {U : Config N (SequenceAverages.N0 S)}
  {v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {A : Form1 N (SequenceAverages.N0 S)}

namespace GaugeOn

omit [NeZero N] in
lemma gauge_mem (h : GaugeOn G S X n tA U v A) (μ : Fin 4) (x : Fine) : U.gauge v μ x ∈ G.carrier :=
  G.carrier.mul_mem (G.carrier.mul_mem (h.hv x) (h.hU μ x)) (G.carrier.inv_mem (h.hv _))

omit [NeZero N] in
/-- `a₀‖A(b)‖ ≤ t_A/L^n`. -/
lemma norm_aA_le (h : GaugeOn G S X n tA U v A) {μ : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) μ) :
    ‖aC S • A μ x‖ ≤ tA / (S.L : ℝ) ^ n := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have h1 := h.sup μ x hx
  have e : sp S.L S.k n = a0 S * (S.L : ℝ) ^ n := by simp only [sp, a0]; ring
  rw [e] at h1
  have e2 : ‖aC S • A μ x‖ = a0 S * ‖A μ x‖ := norm_real_smul (a0_pos S).le _
  rw [e2, le_div_iff₀ hL]
  linarith only [h1]

omit [NeZero N] in
lemma div_le (h : GaugeOn G S X n tA U v A) : tA / (S.L : ℝ) ^ n ≤ 1 / 64 :=
  (div_le_self h.nonneg (one_le_pow₀ (by exact_mod_cast S.Lpos))).trans h.small

/-- `‖Ad_{U^v(b)}Y - Y‖ ≤ 6(t_A/L^n)‖Y‖` on the bonds of `X`. -/
lemma norm_Ad_sub_le (h : GaugeOn G S X n tA U v A) {μ : Fin 4} {x : Fine} (hx : x ∈ bondsOf (fineSet S X) μ) (Y : Mat) :
    ‖Ad (U.gauge v μ x) Y - Y‖ ≤ 6 * (tA / (S.L : ℝ) ^ n) * ‖Y‖ := by
  rw [h.eq μ x hx]
  have h1 := h.norm_aA_le hx
  exact (norm_Ad_exp_sub_le (h1.trans (h.div_le.trans (by norm_num))) Y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (norm_nonneg _))

/-- **The transport `U^v(γ)` along a path in `X`** changes a matrix by at most `6|γ|(t_A/L^n)‖Y‖`. -/
theorem norm_Ad_hol_sub_le (h : GaugeOn G S X n tA U v A) (Y : Mat) :
    ∀ γ : List (Bond (SequenceAverages.N0 S)), (∀ t ∈ γ, t.site ∈ fineSet S X ∧ t.plus ∈ fineSet S X) →
      ‖Ad ((U.gauge v).hol γ) Y - Y‖ ≤ γ.length * (6 * (tA / (S.L : ℝ) ^ n) * ‖Y‖)
  | [], _ => by simp [Config.hol, Ad_one]
  | t :: γ, hW => by
    have h1 := h.norm_Ad_hol_sub_le Y γ fun s hs => hW s (List.mem_cons_of_mem _ hs)
    obtain ⟨t0, t1⟩ := hW t List.mem_cons_self
    obtain ⟨hm, h2⟩ : (U.gauge v).val t ∈ G.carrier ∧ ‖Ad ((U.gauge v).val t) Y - Y‖ ≤ 6 * (tA / (S.L : ℝ) ^ n) * ‖Y‖ := by
      obtain ⟨y, κ, s⟩ := t
      cases s with
      | true => exact ⟨h.gauge_mem κ y, h.norm_Ad_sub_le ⟨t0, t1⟩ Y⟩
      | false =>
        have e : (Bond.plus ⟨y, κ, false⟩ : Fine) + unit _ κ = y := sub_add_cancel _ _
        have hb : (Bond.plus ⟨y, κ, false⟩ : Fine) ∈ bondsOf (fineSet S X) κ := ⟨t1, by rw [e]; exact t0⟩
        have hg := h.gauge_mem κ (Bond.plus ⟨y, κ, false⟩)
        have h3 := h.norm_Ad_sub_le hb Y
        refine ⟨G.carrier.inv_mem hg, ?_⟩
        show ‖Ad (U.gauge v κ (Bond.plus ⟨y, κ, false⟩))⁻¹ Y - Y‖ ≤ _
        have e2 : Ad (U.gauge v κ (Bond.plus ⟨y, κ, false⟩))⁻¹ Y - Y =
            Ad (U.gauge v κ (Bond.plus ⟨y, κ, false⟩))⁻¹ (Y - Ad (U.gauge v κ (Bond.plus ⟨y, κ, false⟩)) Y) := by
          rw [Ad_sub, ← Ad_mul, inv_mul_cancel, Ad_one]
        rw [e2, SmallPlaquettes.norm_Ad_unitary G (G.carrier.inv_mem hg), norm_sub_rev]
        exact h3
    have e : Ad ((U.gauge v).hol (t :: γ)) Y - Y =
        Ad ((U.gauge v).val t) (Ad ((U.gauge v).hol γ) Y - Y) + (Ad ((U.gauge v).val t) Y - Y) := by
      have e3 : (U.gauge v).hol (t :: γ) = (U.gauge v).val t * (U.gauge v).hol γ := by
        simp only [Config.hol, List.map_cons, List.prod_cons]
      rw [e3, Ad_mul, Ad_sub]; abel
    rw [e, List.length_cons]
    refine (norm_add_le _ _).trans ?_
    rw [SmallPlaquettes.norm_Ad_unitary G hm]
    push_cast
    exact (add_le_add h1 h2).trans_eq (by ring)

/-- **The differences of `Ad_vf`** at the sites of a pair whose box lies in `X`, from the covariant differences of `f`. -/
theorem norm_sub_le (h : GaugeOn G S X n tA U v A) (hn : n ≤ S.k) {O : Finset (Fin 4 → ℤ)} (hO : O.Nonempty)
    (h0 : (0 : Fin 4 → ℤ) ∈ O) {x x' : Fine} (hbox : pairBox S O hO x x' ⊆ X) (hd : Blocks.d1 x x' ≤ S.L ^ n)
    {γ : List (Bond (SequenceAverages.N0 S))} (hγ : Transports.IsShortest x x' γ) (f : Site (SequenceAverages.N0 S) → Mat) :
    ‖Ad (v x') (f x') - Ad (v x) (f x)‖ ≤ ‖Ad (U.hol γ) (f x') - f x‖ +
      Blocks.d1 x x' * (6 * (tA / (S.L : ℝ) ^ n) * ‖f x'‖) := by
  have hL := ladderIn_of_pairBox S hO h0 h0 hγ (fourD1_lt S hn hd) hbox
  have h1 := h.norm_Ad_hol_sub_le (Ad (v x') (f x')) γ fun t ht => ⟨(hL t ht).1, (hL t ht).2.1⟩
  rw [hγ.2.2, SmallPlaquettes.norm_Ad_unitary G (h.hv _)] at h1
  have he : endpt x γ = x' := by rw [SFBounds.endpt_eq_pend]; exact hγ.2.1
  have hh : (U.gauge v).hol γ = v x * U.hol γ * (v x')⁻¹ := by
    have := RegularAverages.hol_gauge U v γ x (SFBounds.chain_of_isPath γ x hγ.1)
    rw [he] at this; exact this
  have e1 : Ad ((U.gauge v).hol γ) (Ad (v x') (f x')) = Ad (v x) (Ad (U.hol γ) (f x')) := by
    rw [hh]; exact Ad_gauge (v x) (U.hol γ) (v x') (f x')
  have e2 : Ad (v x') (f x') - Ad (v x) (f x) = Ad (v x) (Ad (U.hol γ) (f x') - f x) -
      (Ad ((U.gauge v).hol γ) (Ad (v x') (f x')) - Ad (v x') (f x')) := by rw [e1, Ad_sub]; abel
  rw [e2]
  refine (_root_.norm_sub_le _ _).trans ?_
  rw [SmallPlaquettes.norm_Ad_unitary G (h.hv _)]
  exact add_le_add le_rfl h1

/-- **`lem:gauge-numbers`**: the numbers of `Ad_v𝐀` at the trivial gauge field are at most `2h` if those of `𝐀` at the
gauge field `U` are at most `h`. -/
theorem flat1 (h : GaugeOn G S X n tA U v A) (hn : n ≤ S.k) {β h₀ : ℝ} (hβ1 : β ≤ 1) {H : Form1 N (SequenceAverages.N0 S)}
    (hH : FieldBounds S X n U β h₀ H) : Flat1 S X n β (2 * h₀) (AdF1 v H) := by
  have ha := a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos n
  have hs2 : 0 < sp S.L S.k n ^ 2 := by positivity
  have hL0 : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hh0 : 0 ≤ h₀ := (mul_nonneg hsp.le (supOn_nonneg fun _ => norm_nonneg _)).trans hH.sup
  have ht := h.nonneg
  have ht1 := h.small
  have esp : sp S.L S.k n = a0 S * (S.L : ℝ) ^ n := by simp only [sp, a0]; ring
  have na : ∀ M : Mat, ‖(aC S)⁻¹ • M‖ = (a0 S)⁻¹ * ‖M‖ := fun M => by
    rw [norm_smul, norm_inv]
    show ‖((a0 S : ℝ) : ℂ)‖⁻¹ * _ = _
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  set F := AdF1 v H with hF
  -- the numbers with the gauge field `U`
  have b1 : ∀ ν, ∀ x ∈ bondsOf (fineSet S X) ν, ‖F ν x‖ ≤ h₀ / sp S.L S.k n := fun ν x hx => by
    show ‖Ad (v x) (H ν x)‖ ≤ _
    rw [SmallPlaquettes.norm_Ad_unitary G (h.hv x)]
    exact (supOn_le_iff (div_nonneg hh0 hsp.le)).1 ((le_div_iff₀' hsp).2 hH.sup) (ν, x) hx
  set D : Fin 4 → Fin 4 → Fine → Mat := fun μ ν => Transports.gradU (aC S) U H (μ, ν) with hD
  have b2 : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖D μ ν x‖ ≤ h₀ / sp S.L S.k n ^ 2 := fun μ ν x hx =>
    (supOn_le_iff (div_nonneg hh0 hs2.le)).1 ((le_div_iff₀' hs2).2 hH.grad) (μ, ν, x) hx
  -- `∂Ad_v𝐀 = Ad_vD_U𝐀 - T`
  set T : Fin 4 → Fin 4 → Fine → Mat := fun μ ν x =>
    (aC S)⁻¹ • (Ad (U.gauge v μ x) (F ν (x + unit _ μ)) - F ν (x + unit _ μ)) with hT
  have edF : ∀ μ ν x, dF S F μ ν x = Ad (v x) (D μ ν x) - T μ ν x := fun μ ν x => by
    have h1 : (aC S)⁻¹ • (Ad (U.gauge v μ x) (F ν (x + unit _ μ)) - F ν x) = Ad (v x) (D μ ν x) :=
      congrFun (Dfw_gauge (aC S) U v μ (H ν)) x
    rw [← h1, hT]
    show (aC S)⁻¹ • (F ν (x + unit _ μ) - F ν x) = _
    rw [← smul_sub]; congr 1; abel
  have nT : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖T μ ν x‖ ≤ 6 * tA * (h₀ / sp S.L S.k n ^ 2) := fun μ ν x hx => by
    rw [hT, na]
    have h1 := h.norm_Ad_sub_le (μ := μ) (x := x) ⟨hx.1, hx.2.1⟩ (F ν (x + unit _ μ))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (b1 ν _ ⟨hx.2.1, hx.2.2.2⟩) (by positivity))
    refine (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 ha.le)).trans_eq ?_
    rw [esp]; field_simp
  set g₀ := h₀ / sp S.L S.k n ^ 2 with hg₀
  have hg0 : 0 ≤ g₀ := div_nonneg hh0 hs2.le
  have b3 : ∀ μ ν x, PlaqIn (fineSet S X) μ ν x → ‖dF S F μ ν x‖ ≤ (1 + 6 * tA) * g₀ := fun μ ν x hx => by
    rw [edF]
    refine (_root_.norm_sub_le _ _).trans ?_
    rw [SmallPlaquettes.norm_Ad_unitary G (h.hv x)]
    exact (add_le_add (b2 μ ν x hx) (nT μ ν x hx)).trans_eq (by ring)
  have htg : tA * g₀ ≤ 1 / 64 * g₀ := mul_le_mul_of_nonneg_right ht1 hg0
  have htg0 : 0 ≤ tA * g₀ := mul_nonneg ht hg0
  refine ⟨fun ν x hx => ?_, fun μ ν x hx => ?_, fun μ ν x x' hbox hne hd => ?_⟩
  · have h1 := (le_div_iff₀' hsp).1 (b1 ν x hx)
    linarith only [h1, hh0]
  · have h1 := b3 μ ν x hx
    have h2 : ‖dF S F μ ν x‖ ≤ 2 * h₀ / sp S.L S.k n ^ 2 := by
      rw [mul_div_assoc, ← hg₀]; linarith only [h1, htg, hg0]
    exact (le_div_iff₀' hs2).1 h2
  · obtain ⟨p1, p2⟩ := plaqIn_of_box hn hbox hd
    obtain ⟨γ, hγ⟩ := Transports.exists_shortest x x'
    set t : ℝ := (Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ n with ht'
    have hd1 : (1 : ℝ) ≤ (Blocks.d1 x x' : ℝ) := by exact_mod_cast Transports.d1_pos hne
    have hd0 : (0 : ℝ) < (Blocks.d1 x x' : ℝ) := zero_lt_one.trans_le hd1
    have ht0 : 0 < t := div_pos hd0 hL0
    have htle : t ≤ 1 := (div_le_one hL0).2 (by exact_mod_cast hd)
    have htβ : t ≤ t ^ β := by
      have := Real.rpow_le_rpow_of_exponent_ge ht0 htle hβ1
      rwa [Real.rpow_one] at this
    -- the first term
    have c1 : ‖Ad (U.hol γ) (D μ ν x') - D μ ν x‖ ≤ g₀ * t ^ β := by
      have h1 := (holderNormOn_le_iff (div_nonneg hh0 hs2.le)).1 ((le_div_iff₀' hs2).2 hH.holder) (μ, ν) x x' γ hbox
        hne hd hγ
      rw [Real.rpow_neg ht0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos ht0 _), mul_comm] at h1
      exact h1
    have c2 := h.norm_sub_le hn (squareOffsets_nonempty μ ν) (zero_mem_squareOffsets μ ν) hbox hd hγ (D μ ν)
    have c3 : (Blocks.d1 x x' : ℝ) * (6 * (tA / (S.L : ℝ) ^ n) * ‖D μ ν x'‖) ≤ 6 * (tA * g₀) * t := by
      have h1 := mul_le_mul_of_nonneg_left (b2 μ ν x' p2) (show 0 ≤ (Blocks.d1 x x' : ℝ) * (6 * (tA / (S.L : ℝ) ^ n)) by
        positivity)
      rw [← mul_assoc]
      refine h1.trans_eq ?_
      rw [ht']; ring
    -- the second term
    have c4 : ‖A μ x' - A μ x‖ ≤ Blocks.d1 x x' * (a0 S * (tA / sp S.L S.k n ^ 2)) :=
      norm_sub_le_of_square hn hbox hd μ (Or.inl rfl) fun κ y hy => by
        have h1 := h.grad κ μ y hy
        rw [dF, na, ← le_div_iff₀' hs2, inv_mul_le_iff₀ ha] at h1
        exact h1
    have c5 : ‖F ν x' - F ν x‖ ≤ Blocks.d1 x x' * (a0 S * ((1 + 6 * tA) * g₀)) :=
      norm_sub_le_of_square hn hbox hd ν (Or.inr rfl) fun κ y hy => by
        have h1 := b3 κ ν y hy
        rw [dF, na, inv_mul_le_iff₀ ha] at h1
        exact h1
    have c6 : ‖F ν (x' + unit _ μ) - F ν (x + unit _ μ)‖ ≤ 3 * (Blocks.d1 x x' * (a0 S * ((1 + 6 * tA) * g₀))) := by
      have e : ∀ y, F ν (y + unit _ μ) = F ν y + aC S • dF S F μ ν y := fun y => by
        have hac : aC S ≠ 0 := by
          have : ((a0 S : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
          exact this
        rw [dF, smul_inv_smul₀ hac]; abel
      have n1 : ∀ y, PlaqIn (fineSet S X) μ ν y → ‖aC S • dF S F μ ν y‖ ≤ Blocks.d1 x x' * (a0 S * ((1 + 6 * tA) * g₀)) :=
        fun y hy => by
          have e3 : ‖aC S • dF S F μ ν y‖ = a0 S * ‖dF S F μ ν y‖ := norm_real_smul ha.le _
          rw [e3]
          exact (mul_le_mul_of_nonneg_left (b3 μ ν y hy) ha.le).trans (le_mul_of_one_le_left (by positivity) hd1)
      rw [e, e, show F ν x' + aC S • dF S F μ ν x' - (F ν x + aC S • dF S F μ ν x) =
        (F ν x' - F ν x) + (aC S • dF S F μ ν x' - aC S • dF S F μ ν x) by abel]
      have h2 := _root_.norm_sub_le (aC S • dF S F μ ν x') (aC S • dF S F μ ν x)
      refine (norm_add_le _ _).trans ?_
      linarith only [c5, h2, n1 x p1, n1 x' p2]
    have q1 : x ∈ bondsOf (fineSet S X) μ := ⟨p1.1, p1.2.1⟩
    have q2 : x' ∈ bondsOf (fineSet S X) μ := ⟨p2.1, p2.2.1⟩
    have c7 : ‖T μ ν x' - T μ ν x‖ ≤ 8 * (tA * g₀) * t + 18 * (tA * ((1 + 6 * tA) * g₀)) * t := by
      have e : T μ ν x' - T μ ν x = (aC S)⁻¹ • ((Ad (U.gauge v μ x') (F ν (x' + unit _ μ)) -
          Ad (U.gauge v μ x) (F ν (x' + unit _ μ))) + (Ad (U.gauge v μ x) (F ν (x' + unit _ μ) - F ν (x + unit _ μ)) -
            (F ν (x' + unit _ μ) - F ν (x + unit _ μ)))) := by
        rw [hT, ← smul_sub, Ad_sub]; congr 1; abel
      have h1 : ‖Ad (U.gauge v μ x') (F ν (x' + unit _ μ)) - Ad (U.gauge v μ x) (F ν (x' + unit _ μ))‖ ≤
          8 * (a0 S * (Blocks.d1 x x' * (a0 S * (tA / sp S.L S.k n ^ 2)))) * (h₀ / sp S.L S.k n) := by
        rw [h.eq μ x q1, h.eq μ x' q2]
        have k1 := (h.norm_aA_le q1).trans (h.div_le.trans (by norm_num : (1 / 64 : ℝ) ≤ 1 / 32))
        have k2 := (h.norm_aA_le q2).trans (h.div_le.trans (by norm_num : (1 / 64 : ℝ) ≤ 1 / 32))
        refine (norm_Ad_exp_sub_Ad_exp_le k1 k2 _).trans ?_
        have e3 : ‖aC S • A μ x' - aC S • A μ x‖ = a0 S * ‖A μ x' - A μ x‖ := by
          rw [← smul_sub]; exact norm_real_smul ha.le _
        rw [e3]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c4 ha.le) (by norm_num))
          (b1 ν _ ⟨p2.2.1, p2.2.2.2⟩) (norm_nonneg _) (by positivity)
      have h2 := (h.norm_Ad_sub_le q1 (F ν (x' + unit _ μ) - F ν (x + unit _ μ))).trans
        (mul_le_mul_of_nonneg_left c6 (by positivity))
      rw [e, na]
      refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (inv_nonneg.2 ha.le)).trans_eq ?_
      rw [hg₀, ht', esp]; field_simp; ring
    have e : dF S F μ ν x' - dF S F μ ν x = (Ad (v x') (D μ ν x') - Ad (v x) (D μ ν x)) - (T μ ν x' - T μ ν x) := by
      rw [edF, edF]; abel
    rw [e]
    refine (_root_.norm_sub_le _ _).trans ?_
    have e4 : 2 * h₀ / sp S.L S.k n ^ 2 = 2 * g₀ := by rw [hg₀]; ring
    rw [e4]
    have k1 : 6 * (tA * g₀) * t + (8 * (tA * g₀) * t + 18 * (tA * ((1 + 6 * tA) * g₀)) * t) ≤ g₀ * t := by
      have m1 : tA * ((1 + 6 * tA) * g₀) ≤ 1 / 64 * (2 * g₀) := by
        refine mul_le_mul ht1 (mul_le_mul_of_nonneg_right (by linarith only [ht1]) hg0) (by positivity) (by norm_num)
      have m2 : 6 * (tA * g₀) + (8 * (tA * g₀) + 18 * (tA * ((1 + 6 * tA) * g₀))) ≤ g₀ := by
        linarith only [m1, htg, hg0]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right m2 ht0.le)
      ring
    have k2 := mul_le_mul_of_nonneg_left htβ hg0
    linarith only [c1, c2, c3, c7, k1, k2]

end GaugeOn

end CoreLean.WilsonLoop

end
