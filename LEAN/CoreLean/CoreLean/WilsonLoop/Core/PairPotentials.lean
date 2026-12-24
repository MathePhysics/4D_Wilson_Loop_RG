module

public import CoreLean.WilsonLoop.Core.PairMove
public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.FinerPotentials
public import CoreLean.WilsonLoop.Core.EvaluationPairs

@[expose] public section

/-!
# The potentials of terms of finer scales at a pair

`prop:r-potentials-pairs` (Core, `BALABAN_CORE.tex`). The potentials are those of `layerPot`, the function of a term being its value at
the moved pair over the pair of the quadruple. At a scale `j < n` a term gains `L^{-4(n-j)}` by `prop:finer-explicit`.

* `pairFn`: the function `𝓗 ↦ f(Q(𝓗))` of the moved pair.
* `PairTerm`: the hypotheses (b) and (c) on a term; `PairTerm.norm_sub_le`, `PairTerm.norm_constituent_le`: the gain.
* `PairPotSetting`, `PairPotSetting.norm_pairPot_le`: part (iii).
* `layerPot_background`: part (ii), the value at the background.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ}

/-- **The function of a term at the moved pairs** over the pair `q`, read through the projection onto `𝔤^c`. -/
def pairFn (hG : G.LieInput) (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  f (pairMove hG q (projF hG S H))

omit [NeZero N] in
/-- Over a configuration with its current the moved pair is `movePair`. -/
theorem pairFn_current (V : Config N (SequenceAverages.N0 S))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) :
    pairFn hG (V, current (aC S) hG V) f = moveFn hG V f := by
  funext H
  show f (_, movedSecond S hG V (current (aC S) hG V) (projF hG S H) 0) = f (_, _)
  rw [movedSecond_current]

/-- A term reads the moved pair on the bonds of its domain, and the second entry at the interior ones. -/
theorem ReadsOn.pairMove {X : Set (Tor (ellT S.L S.mT))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hf : ReadsOn X f)
    {q q' : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)} {H H' : Form1 N (SequenceAverages.N0 S)}
    (h1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, q.1 μ x = q'.1 μ x)
    (h2 : ∀ μ x, IsInteriorBond S (fineSet S X) μ x → q.2 μ x = q'.2 μ x)
    (h3 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, H μ x = H' μ x) :
    f (CoreLean.WilsonLoop.pairMove hG q H) = f (CoreLean.WilsonLoop.pairMove hG q' H') := by
  have e1 : ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, expMul (aC S) H q.1 μ x = expMul (aC S) H' q'.1 μ x := fun μ x hx => by
    show expU _ * q.1 μ x = expU _ * q'.1 μ x
    rw [h1 μ x hx, h3 μ x hx]
  refine hf _ _ e1 fun μ x hx => ?_
  show movedSecond S hG q.1 q.2 H 0 μ x = movedSecond S hG q'.1 q'.2 H' 0 μ x
  rw [movedSecond_zero, movedSecond_zero, h2 μ x hx, current_congr_interior hG e1 hx, current_congr_interior hG h1 hx]

variable {hn : n ≤ S.k}

/-- The conditions on the numbers of the move at a pair, `t_J` being the number `t₁` of the base. -/
structure MoveNums.GoodPair (m : MoveNums) : Prop where
  T_pos : 0 < m.T
  T_le : m.T ≤ 1
  tA_le : m.tA ≤ 1 / 256
  tJ_le : 3 * m.tJ ≤ 1 / 256
  sum_le : 12 * m.tJ + 2 * m.tA ≤ m.T
  ts_le : 2 * m.ts ≤ m.T
  Λ_pos : 0 < m.Λ

/-- **The hypotheses (b), (c) of `prop:r-potentials-pairs` on a term** `(j, X)` with the function `f`, at the pair `q`: on the domain
`q` is the pair of the forms `P` over the gauge field `V`, with numbers at most `t_J` at the scale `n` if `j < n`; near the domain `V`
has the gauge of the cubes; and `f` is holomorphic and bounded by `ϱ` along the family of `PairFam` and has at the scales `j < n` the
properties of `prop:finer-second-order`. -/
structure PairTerm (hG : G.LieInput) (V : Config N (SequenceAverages.N0 S))
    (q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) (β : ℝ) (m : MoveNums) (i : FinerIdx hn)
    (P : BaseForms N S) (𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (ϱ : ℝ) : Prop where
  isConn : Cubes.IsConn i.2
  one_le : 1 ≤ (i.1 : ℕ)
  reads : ReadsOn i.dom f
  cfg : ∀ μ, ∀ x ∈ bondsOf (fineSet S i.dom) μ, q.1 μ x = P.cfg V μ x
  second : ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → q.2 μ x = P.second V μ x
  nums : ∃ t, BaseNums G S i.dom n β t V P ∧ ((i.1 : ℕ) < n → t ≤ m.tJ)
  fam : PairFam hG S i.dom n β V P m.ts 𝔇 f ϱ
  triv : (i.1 : ℕ) < n → ∃ w : QWeights, w.Le N m.Λ ∧ TrivTerm hG i.dom i.1 β w 𝔇 f ϱ
  gauge : (i.1 : ℕ) < n → ∀ c : (stepGrid S hn).Idx,
    (∃ x ∈ RetainedSmallField.fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant c) →
      ∃ v A, GaugeOn G S (gset S n (octant c)) n m.tA V v A

omit [NeZero N] in
/-- A function of the forms minus a constant. -/
theorem FormFam.sub_const {X : Set (Tor (ellT S.L S.mT))} {β ts K K' : ℝ} {V : Config N (SequenceAverages.N0 S)}
    {Φ : Form1 N (SequenceAverages.N0 S) → ℂ} (hF : FormFam hG S X n β V ts Φ K) (z : ℂ)
    (hK : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts, FieldBounds S X n V β h H →
      ‖Φ H - z‖ ≤ K') : FormFam hG S X n β V ts (fun H => Φ H - z) K' where
  holo H hH h hh hb := (hF.holo H hH h hh hb).sub analyticAt_const
  bound := hK

omit [NeZero N] in
theorem cauchyConstituent_sub_const (Φ : Form1 N (SequenceAverages.N0 S) → ℂ) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (H : Form1 N (SequenceAverages.N0 S)) (z : ℂ) : cauchyConstituent (fun A => Φ A - z) ζ H = cauchyConstituent Φ ζ H := by
  unfold cauchyConstituent
  refine intervalIntegral.integral_congr fun t _ => ?_
  exact deriv_sub_const z

namespace PairTerm

variable {V : Config N (SequenceAverages.N0 S)} {q : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {β : ℝ} {m : MoveNums} {i : FinerIdx hn} {P : BaseForms N S}
  {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}

/-- The pair lies on the line through the Hermitian parts of its forms. -/
theorem line_I (h : PairTerm hG V q β m i P 𝔇 f ϱ) : P.line Complex.I = P := by
  obtain ⟨t, ht, -⟩ := h.nums
  obtain ⟨A, K, ψ, p⟩ := P
  have e1 : (fun μ x => matLine (A μ x) Complex.I) = A := funext fun μ => funext fun x => matLine_I hG (ht.A_mem μ x)
  have e2 : (fun μ ν x => matLine (K μ ν x) Complex.I) = K := funext fun μ => funext fun ν => funext fun x =>
    matLine_I hG (ht.K_mem μ ν x)
  have e3 : (fun x => matLine (ψ x) Complex.I) = ψ := funext fun x => matLine_I hG (ht.ψ_mem x)
  have e4 : (fun μ x => matLine (p μ x) Complex.I) = p := funext fun μ => funext fun x => matLine_I hG (ht.p_mem μ x)
  show BaseForms.mk _ _ _ _ = _
  rw [e1, e2, e3, e4]

theorem pairFn_eq (h : PairTerm hG V q β m i P 𝔇 f ϱ) (H : Form1 N (SequenceAverages.N0 S)) :
    pairFn hG q f H = f (pairMove hG ((P.line Complex.I).cfg V, (P.line Complex.I).second V) (projF hG S H)) := by
  rw [h.line_I]
  exact h.reads.pairMove h.cfg h.second fun _ _ _ => rfl

theorem formReads (h : PairTerm hG V q β m i P 𝔇 f ϱ) : FormReads i.dom (pairFn hG q f) := fun H H' hH =>
  h.reads.pairMove (fun _ _ _ => rfl) (fun _ _ _ => rfl) fun μ x hx => by rw [projF_apply, projF_apply, hH μ x hx.1]

lemma norm_I_lt : ‖Complex.I‖ < 2 := by rw [Complex.norm_I]; norm_num

theorem formFam (h : PairTerm hG V q β m i P 𝔇 f ϱ) : FormFam hG S i.dom n β V m.ts (pairFn hG q f) ϱ where
  holo H hH h' hh hb := by
    have h1 := h.fam.holo H hH h' hh hb Complex.I norm_I_lt
    have h2 : AnalyticAt ℂ (fun H : Form1 N (SequenceAverages.N0 S) => (H, Complex.I)) H := analyticAt_id.prod analyticAt_const
    have h3 : pairFn hG q f = (fun e : Form1 N (SequenceAverages.N0 S) × ℂ =>
        f (pairMove hG ((P.line e.2).cfg V, (P.line e.2).second V) (projF hG S e.1))) ∘ fun H => (H, Complex.I) :=
      funext h.pairFn_eq
    rw [h3]; exact AnalyticAt.comp h1 h2
  bound H hH h' hh hb := by
    rw [h.pairFn_eq, projF_of_mem hH]; exact h.fam.bound H hH h' hh hb Complex.I norm_I_lt

/-- **The change of the term at the moved pairs**, at a scale `j < n`, if the domain is small against the cubes of `π_n`. -/
theorem norm_sub_le (h : PairTerm hG V q β m i P 𝔇 f ϱ) (hsimple : G.IsSimple) (hL : 3 ≤ S.L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hm : m.GoodPair) (hjn : (i.1 : ℕ) < n)
    (hc₁ : finerLam S * (1 + i.size) * (m.T / (S.L : ℝ) ^ (n - i.1)) ≤ 1 / 4096)
    (hc₂ : 2 * m.Λ * (finerLam S * (1 + i.size)) * (m.T / ((S.L : ℝ) ^ (n - i.1)) ^ 2) ≤ 1 / 4)
    (hc₃ : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (n - i.1))
    {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ ν x, A ν x ∈ G.lieC) {h' : ℝ} (hh : h' < m.ts)
    (hAb : FieldBounds S i.dom n V β h' A) :
    ‖pairFn hG q f A - f (1, 0)‖ ≤
      32 * ϱ * (m.Λ * (finerLam S * (1 + i.size)) * m.T) ^ 2 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 := by
  obtain ⟨w, hw, hf⟩ := h.triv hjn
  obtain ⟨t, ht, ht'⟩ := h.nums
  have htJ := ht' hjn
  have ht0 := ht.nonneg
  obtain ⟨δ, x₀, crd, v, A₀, hδ0, hδle, hbox, hv⟩ := i.exists_box h.isConn h.one_le hL hjn hc₃ (h.gauge hjn)
  have hT0 := hm.T_pos
  have hΛ := hm.Λ_pos
  have hcond : FinerCond S i.1 n δ m.Λ m.T := by
    refine ⟨hT0, hm.T_le, le_trans ?_ hc₁, le_trans ?_ hc₂⟩
    · exact mul_le_mul_of_nonneg_right hδle (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle (by positivity)) (by positivity)
  have h5 := h.fam.norm_sub_le hsimple hjn.le hn hβ0 hβ1 hw hf hbox ht hv (by linarith only [htJ, hm.tJ_le]) hm.tA_le hm.ts_le
    (by linarith only [htJ, hm.sum_le]) hcond hA hh hAb norm_I_lt
  rw [h.pairFn_eq, projF_of_mem hA]
  refine h5.trans ?_
  have hϱ : 0 ≤ ϱ := hf.bound_nonneg
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity))
    (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδle hΛ.le) hT0.le

/-- **The bound of a constituent at a pair**, for a form `H` with numbers at most `η < t_*`. -/
theorem norm_constituent_le (h : PairTerm hG V q β m i P 𝔇 f ϱ) (hsimple : G.IsSimple) (hL : 3 ≤ S.L) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hVc : ∀ μ x, V μ x ∈ G.carrier) (hm : m.GoodPair) {H : Form1 N (SequenceAverages.N0 S)}
    (hH : ∀ ν x, H ν x ∈ G.lieC) {η c : ℝ} (hη : 0 < η) (hηs : η < m.ts) (hc0 : 0 ≤ c)
    (hHb : FieldBounds S i.dom n V β η H) {ζ : Site (SequenceAverages.N0 S) → ℝ} (hζ : ZetaBounds S i.dom n c ζ) :
    ‖cauchyConstituent (pairFn hG q f) ζ H‖ ≤ (1 + 3 * c) * η / (m.ts - η) * (ϱ *
      ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)))) := by
  have hF := h.formFam
  set r := (m.ts - η) / ((1 + 3 * c) * η) with hr
  have hr0 : 0 < r := div_pos (sub_pos.2 hηs) (by positivity)
  have hrinv : (1 + 3 * c) * η / (m.ts - η) = r⁻¹ := by rw [hr, inv_div]
  have hd := i.size_nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK := finerConst_nonneg (Λ := m.Λ) (lam := finerLam S) (T := m.T) (c := (S.L : ℝ) ^ S.mM / 2)
  have hϱ : 0 ≤ ϱ := (norm_nonneg _).trans (hF.bound H hH η hηs hHb)
  have h1 : ‖cauchyConstituent (pairFn hG q f) ζ H‖ ≤ ϱ / r :=
    hF.norm_cauchyConstituent_le hn hVc hβ1 hη hηs hc0 hH hHb hζ
  rw [hrinv, inv_mul_eq_div, le_div_iff₀ hr0]
  rw [le_div_iff₀ hr0] at h1
  rcases (Nat.lt_succ_iff.1 i.1.2).lt_or_eq with hjn | hjn
  · have ht : (1 : ℝ) ≤ (S.L : ℝ) ^ (n - i.1) := one_le_pow₀ hL1
    have h2 := le_of_finer_conditions (b := ‖cauchyConstituent (pairFn hG q f) ζ H‖ * r) (e := ϱ) (T := m.T)
      (c := (S.L : ℝ) ^ S.mM / 2) hm.Λ_pos.le (finerLam_pos S).le hm.T_pos.le
      (half_pos (zero_lt_one.trans_le (one_le_M S))) hd ht hϱ (by linarith only [h1, hϱ]) fun k1 k2 k3 => by
        have h3 := (hF.sub_const (f (1, 0)) fun A hA h' hh hAb =>
          h.norm_sub_le hsimple hL hβ0 hβ1 hm hjn k1 k2 k3 hA hh hAb).norm_cauchyConstituent_le hn hVc hβ1 hη hηs hc0 hH hHb hζ
        rw [cauchyConstituent_sub_const] at h3
        exact (le_div_iff₀ hr0).1 h3
    refine h2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hϱ)
    linarith only
  · refine h1.trans (le_mul_of_one_le_right hϱ ?_)
    have h3 : (S.L : ℝ) ^ (n - i.1) = 1 := by rw [hjn, Nat.sub_self, pow_zero]
    rw [h3, one_pow, div_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hd])) (by linarith only [hK])

end PairTerm

/-! ### The potentials -/

variable {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- The pair `(𝐔, 𝐉)` of a quadruple. -/
def quadPair (q : Quad (TT) N) : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) := (q.U, q.J)

variable {O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb κ η cζ : ℝ} {ϱ : Fin (n + 1) → ℝ} {T : Finset (FinerIdx hj.le)} {m : MoveNums}
  {P : FinerIdx hj.le → BaseForms N S}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
  {Y : Finset (scaleGrid S n).Idx}

/-- **The hypotheses of `prop:r-potentials-pairs`** at a quadruple `q = Quad.move U' v` whose configuration is `e^{ia₀A'}V` on the
domains, and at a union of cubes `Y`. The domains lie in the blocks of the scales up to `n`, so that no factor of the layers enters. -/
structure PairPotSetting (O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (V : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S))
    (α : ℝ) (T : Finset (FinerIdx hj.le)) (P : FinerIdx hj.le → BaseForms N S)
    (𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (m : MoveNums)
    (κ Bb η cζ : ℝ) (ϱ : Fin (n + 1) → ℝ) (Y : Finset (scaleGrid S n).Idx) : Prop where
  simple : G.IsSimple
  data : ∀ i ∈ T, i.hat ⊆ Y → FieldData O U' v g A i.hat (Y \ i.hat)
  nums : FieldNums O (Quad.move U' v) g A Bb
  L11 : 11 ≤ S.L
  β_le : F.β ≤ 1
  Lω : (S.L : ℝ) ^ 3 * layerOmega S mw F ≤ 1
  V_mem : ∀ μ x, V μ x ∈ G.carrier
  α_nonneg : 0 ≤ α
  α_le : 6 * (S.L : ℝ) ^ 3 * α ≤ 1
  pair : ∀ i ∈ T, PairOver (n := n) (mw := mw) (hmw' := hmw') (hC := hC) (Quad.move U' v).U V A' α
    (RetainedSmallField.fineSet S i.dom)
  layer : ∀ i ∈ T, ∀ x ∈ RetainedSmallField.fineSet S i.dom, oldScale S n mw hmw' hC x ≤ n
  good : m.GoodPair
  term : ∀ i ∈ T, PairTerm (S := S) hG V (quadPair (Quad.move U' v)) F.β m i (P i) (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ * i.size)))
  ϱ_nonneg : ∀ j, 0 ≤ ϱ j
  η_pos : 0 < η
  η_lt : η < m.ts
  η₀_le : 2 * (S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)

namespace PairPotSetting

variable (h : PairPotSetting O U' v g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y)
include h

/-- The setting of `cor:layer-r-potentials`, all domains lying in the layers up to `n`. -/
theorem layerSetting : LayerSetting O U' v g A V A' α T (fun i => pairFn hG (quadPair (Quad.move U' v)) (f i)) (fun _ => n) κ Bb η
    m.ts cζ ϱ Y where
  data := h.data
  nums := h.nums
  L11 := h.L11
  β_le := h.β_le
  Lω := h.Lω
  V_mem := h.V_mem
  α_nonneg := h.α_nonneg
  α_le := h.α_le
  pair := h.pair
  lay_le _ _ := le_rfl
  layer := h.layer
  isConn i hi := (h.term i hi).isConn
  reads i hi := (h.term i hi).formReads
  term i hi := (h.term i hi).formFam
  ϱ_nonneg := h.ϱ_nonneg
  η_pos := h.η_pos
  η_lt := h.η_lt
  η₀_le := h.η₀_le
  cζ_nonneg := h.cζ_nonneg
  zeta := h.zeta

theorem norm_constituent_le {i : FinerIdx hj.le} (hi : i ∈ T) (hY : i.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    ‖cauchyConstituent (pairFn hG (quadPair (Quad.move U' v)) (f i)) (StepCubes.stepZeta S n k)
      (rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p)‖ ≤
        (1 + 3 * cζ) * η / (m.ts - η) * (ϱ i.1 * Real.exp (-(κ * i.size)) *
          ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 *
            (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)))) := by
  have h1 := h.layerSetting.fieldBounds hi hY hp
  have e : n - n - 1 = 0 := by omega
  rw [e, pow_zero, mul_one] at h1
  exact (h.term i hi).norm_constituent_le h.simple (le_trans (by norm_num) h.L11) h.nums.β_nonneg h.β_le h.V_mem h.good
    (rangedField_mem_lieC O _ g A _ _ p) h.η_pos h.η_lt h.cζ_nonneg h1 (h.zeta k _)

/-- **`prop:r-potentials-pairs`(iii)**, with the rate `κ' - 1` for `κ ≥ κ_c + 5 + κ'`. -/
theorem norm_pairPot_le (hY : Cubes.IsConn Y) {κ' : ℝ} (hκ' : 0 ≤ κ') (hκ : kappaC + 5 + κ' ≤ κ)
    (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1) :
    ‖layerPot O (Quad.move U' v) g A T (fun i => pairFn hG (quadPair (Quad.move U' v)) (f i)) h.layerSetting.conn_reads Y‖ ≤
      2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * ((1 + 3 * cζ) * η / (m.ts - η)) *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) * (∑ j ∈ T.image Sigma.fst, ϱ j) *
          Real.exp (-((κ' - 1) * linearSize S n (gset S n Y))) := by
  set c₀ := (1 + 3 * cζ) * η / (m.ts - η) with hc₀
  set M₀ := 1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2) with hM₀
  have hc₀0 : 0 ≤ c₀ := div_nonneg (mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le) (sub_pos.2 h.η_lt).le
  have hM₀0 : 0 ≤ M₀ := by
    have := finerConst_nonneg (Λ := m.Λ) (lam := finerLam S) (T := m.T) (c := (S.L : ℝ) ^ S.mM / 2)
    linarith only [this]
  set Bd : FinerIdx hj.le → ℝ := fun i => c₀ * (ϱ i.1 * Real.exp (-(κ * i.size)) *
    ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 * M₀)) with hBd
  have hBd0 : ∀ i, 0 ≤ Bd i := fun i => by
    have h1 := h.ϱ_nonneg i.1
    have h2 := i.size_nonneg
    rw [hBd]; positivity
  have hcr := h.layerSetting.conn_reads
  have h1 := norm_cauchyPot_le (O := O) (g := g) (A := A) (T := T.attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => layerCauchyTerm i.1 (hcr i.1 i.2).1 (pairFn hG (quadPair (Quad.move U' v)) (f i.1)) (hcr i.1 i.2).2)
    hY (U₁ := U') (v₁ := v) (fun i _ hX => h.data i.1 i.2 hX)
    (fun i _ hX p hp t ht => h.layerSetting.analyticAt i.2 hX hp ht) (Bd := fun i => Bd i.1) (fun i _ => hBd0 i.1)
    (fun i _ hX k _ p hp => h.norm_constituent_le i.2 hX hp k) hκ' hκκ
  refine h1.trans ?_
  have h2 := sum_finer_le (T := T) (fun i hi => (h.term i hi).isConn) hY hκ' hκ (cG := 2 ^ 29) (by norm_num) hc₀0 hM₀0
    h.ϱ_nonneg (m := fun i => (#(stepActive S n i.natural) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => i.card_active_le (h.term i hi).isConn) (Bd := Bd) (fun i _ _ => le_rfl)
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach T fun i => if i.hat ⊆ Y then (#(stepActive S n i.natural) : ℝ) * Bd i *
    Real.exp (κ' * linearSize S n (gset S n i.hat)) else 0

/-- **`prop:r-potentials-pairs`(iii)** with the rate of the Core: for `κ ≥ 5(κ_c + 6)` and `κ₁ ≥ 2¹⁰κ`, the bound of
`eq:r-potentials` with the decay `(4/5)κ`. -/
theorem norm_pairPot_le_rate (hY : Cubes.IsConn Y) (hκ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts) :
    ‖layerPot O (Quad.move U' v) g A T (fun i => pairFn hG (quadPair (Quad.move U' v)) (f i)) h.layerSetting.conn_reads Y‖ ≤
      2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) *
        (η / m.ts) * (∑ j ∈ T.image Sigma.fst, ϱ j) * Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y))) := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have h1 := h.norm_pairPot_le hY (κ' := 4 / 5 * κ + 1) (by linarith only [hκ, hkc]) (by linarith only [hκ, hkc])
    (by linarith only [hκ, hκp, hkc])
  rw [add_sub_cancel_right] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun j _ => h.ϱ_nonneg j)) (Real.exp_pos _).le)
  have hts : 0 < m.ts := h.η_pos.trans h.η_lt
  have hK := finerConst_nonneg (Λ := m.Λ) (lam := finerLam S) (T := m.T) (c := (S.L : ℝ) ^ S.mM / 2)
  have hD7 : (0 : ℝ) < PolymerGrid.D7 := PolymerGrid.D7_pos
  have h2 : (1 + 3 * cζ) * η / (m.ts - η) ≤ 2 * ((1 + 3 * cζ) * (η / m.ts)) := by
    rw [div_le_iff₀ (sub_pos.2 h.η_lt)]
    have h3 : 1 ≤ 2 * ((m.ts - η) / m.ts) := by
      rw [← mul_div_assoc, le_div_iff₀ hts]; linarith only [hη]
    have h4 : 0 ≤ (1 + 3 * cζ) * η := mul_nonneg (by linarith only [h.cζ_nonneg]) h.η_pos.le
    calc (1 + 3 * cζ) * η ≤ (1 + 3 * cζ) * η * (2 * ((m.ts - η) / m.ts)) := le_mul_of_one_le_right h4 h3
      _ = _ := by ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by linarith only [hK])).trans_eq ?_
  ring

end PairPotSetting

/-- **`prop:r-potentials-pairs`(ii)**: at a quadruple whose second entry is the current of its configuration at the interior bonds of
the domains, the potential is the one of `prop:r-potentials`. -/
theorem layerPot_background {q : Quad (TT) N} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    (hT' : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (pairFn hG (quadPair q) (f i)))
    (hJ : ∀ i ∈ T, ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x →
      (quadPair q).2 μ x = current (aC S) (n := SequenceAverages.N0 S) hG (quadPair q).1 μ x) :
    layerPot O q g A T (fun i => pairFn hG (quadPair q) (f i)) hT' Y = finerPot O q g A (quadPair q).1 T f hT Y := by
  unfold layerPot finerPot
  have e : (fun i : {i // i ∈ T} => layerCauchyTerm i.1 (hT' i.1 i.2).1 (pairFn hG (quadPair q) (f i.1)) (hT' i.1 i.2).2) =
      fun i : {i // i ∈ T} => finerCauchyTerm hG (quadPair q).1 i.1 (hT i.1 i.2).1 (f i.1) (hT i.1 i.2).2 := by
    funext i
    have h1 : pairFn hG (quadPair q) (f i.1) = moveFn hG (quadPair q).1 (f i.1) := by
      rw [← pairFn_current]
      funext H
      exact (hT i.1 i.2).2.pairMove (fun _ _ _ => rfl) (hJ i.1 i.2) fun _ _ _ => rfl
    unfold layerCauchyTerm finerCauchyTerm
    simp only [h1]
  rw [e]

end CoreLean.WilsonLoop

end
