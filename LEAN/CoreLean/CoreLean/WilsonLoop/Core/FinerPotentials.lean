module

public import CoreLean.LAA2ConsTerm
public import CoreLean.WilsonLoop.Core.FinerTerm

/-!
# The potentials of the terms of finer scales in the interior

`prop:r-potentials` (Core, `BALABAN_CORE.tex`): for a finite set of terms `τ = (j, X)`, `1 ≤ j ≤ n`, with the domains
`X^{∼3}` in the layer `n` of the old sequence, the change of the terms along the field of the fluctuation is a sum of
potentials `𝐕_𝐑(Y; A)` over the connected unions `Y` of cubes of `π_n`, with the bound `eq:r-potentials`. The powers of
the ratio of the scales gained in `prop:finer-second-order` pay for the number of the domains of a finer scale in a cube
of `π_n` (`lem:finer-sum`).

* `finerPot`: the potential `𝐕_𝐑(Y; A)`.
* `sum_finerPot`, `sum_finerPot_eq`: part (i).
* `finerPot_eq_zero`: part (ii), the vanishing.
* `norm_finerPot_le`, `norm_finerPot_le_rate`: part (iii).
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
/-- **The potential `𝐕_𝐑(Y; A)`** of `prop:r-potentials`, at the configuration `V` of the background. -/
def finerPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (V : Config N (SequenceAverages.N0 S)) (T : Finset (FinerIdx hj.le))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  cauchyPot O q g A T.attach (fun i => finerCauchyTerm hG V i.1 (hT i.1 i.2).1 (f i.1) (hT i.1 i.2).2)
    (mem_stepSupp hj.le) Y

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {T : Finset (FinerIdx hj.le)}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {m : MoveNums}
  {κ Bb η cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The hypotheses of `prop:r-potentials`**: the data of the field at the background with the centres `X̂`, its numbers,
the terms with the bounds `ϱ_j e^{-κd_j(X)}`, and the numbers `η₀ ≤ η < t_*` and `c_ζ`. -/
structure FinerSetting (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (T : Finset (FinerIdx hj.le))
    (𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ) (m : MoveNums)
    (κ Bb η cζ : ℝ) (ϱ : Fin (n + 1) → ℝ) : Prop where
  simple : G.IsSimple
  data : ∀ i ∈ T, ∀ Z, Disjoint Z i.hat → FieldData O U' v g A i.hat Z
  nums : FieldNums O (Quad.move U' v) g A Bb
  real : ∀ μ x, (Quad.move U' v).U μ x ∈ G.carrier
  β_le : F.β ≤ 1
  good : m.Good
  term : ∀ i ∈ T, FinerTerm (S := S) hG (Quad.move U' v).U F.β m i (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ * i.size)))
  ϱ_nonneg : ∀ j, 0 ≤ ϱ j
  η_pos : 0 < η
  η_lt : η < m.ts
  η₀_le : FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)

namespace FinerSetting

variable (h : FinerSetting O U' v g A T 𝔇 f m κ Bb η cζ ϱ)
include h

theorem conn_reads : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i) := fun i hi =>
  ⟨(h.term i hi).isConn, (h.term i hi).reads⟩

/-- The field on the domain of a term. -/
theorem fieldBounds {i : FinerIdx hj.le} (hi : i ∈ T) {Z : Finset (scaleGrid S n).Idx} (hZ : Disjoint Z i.hat)
    {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) :
    FieldBounds S i.dom n (Quad.move U' v).U F.β η (rangedField O (Quad.move U' v) g A i.hat Z p) :=
  (rangedField_fieldBounds (h.data i hi Z hZ) h.nums h.real hp
    ((h.term i hi).one_le.trans (Nat.lt_succ_iff.1 i.1.2)) (h.term i hi).interior).mono_h h.η₀_le

theorem analyticAt {i : FinerIdx hj.le} (hi : i ∈ T) {Z : Finset (scaleGrid S n).Idx} (hZ : Disjoint Z i.hat)
    {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    AnalyticAt ℂ (moveFn (S := S) hG (Quad.move U' v).U (f i))
      ((t : ℂ) • rangedField O (Quad.move U' v) g A i.hat Z p) := by
  exact (h.term i hi).holo.analyticAt_smul h.η_lt (rangedField_mem_lieC O _ g A _ Z p) (h.fieldBounds hi hZ hp) ht

/-- The number of the bound of the constituents of a term. -/
theorem norm_constituent_le {i : FinerIdx hj.le} (hi : i ∈ T) {Z : Finset (scaleGrid S n).Idx} (hZ : Disjoint Z i.hat)
    {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    ‖cauchyConstituent (moveFn (S := S) hG (Quad.move U' v).U (f i)) (StepCubes.stepZeta S n k)
      (rangedField O (Quad.move U' v) g A i.hat Z p)‖ ≤
        (1 + 3 * cζ) * η / (m.ts - η) * (ϱ i.1 * Real.exp (-(κ * i.size)) *
          ((1 + i.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1)) ^ 4 *
            (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)))) :=
  (h.term i hi).norm_constituent_le h.simple (le_trans (by norm_num) h.nums.L9) h.nums.β_nonneg h.β_le h.real h.good
    (rangedField_mem_lieC O _ g A _ Z p) h.η_pos h.η_lt h.cζ_nonneg (h.fieldBounds hi hZ hp) (h.zeta k _)

omit h [NeZero N] in
theorem hat_disjoint {hn : n ≤ S.k} (i : FinerIdx hn) (Y : Finset (scaleGrid S n).Idx) : Disjoint (Y \ i.hat) i.hat :=
  disjoint_sdiff_self_left

/-- **`prop:r-potentials`(iii)**: the bound `eq:r-potentials`, with the rate `κ' - 1` for `κ ≥ κ_c + 5 + κ'`. -/
theorem norm_finerPot_le {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (hκ : kappaC + 5 + κ' ≤ κ) (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1) :
    ‖finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f h.conn_reads Y‖ ≤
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
  have h1 := norm_cauchyPot_le (O := O) (g := g) (A := A) (T := T.attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => finerCauchyTerm (S := S) hG (Quad.move U' v).U i.1 (h.conn_reads i.1 i.2).1 (f i.1) (h.conn_reads i.1 i.2).2)
    hY (U₁ := U') (v₁ := v) (fun i _ _ => h.data i.1 i.2 _ (hat_disjoint i.1 Y))
    (fun i _ _ p hp t ht => h.analyticAt i.2 (hat_disjoint i.1 Y) hp ht) (Bd := fun i => Bd i.1) (fun i _ => hBd0 i.1)
    (fun i _ _ k _ p hp => h.norm_constituent_le i.2 (hat_disjoint i.1 Y) hp k) hκ' hκκ
  refine h1.trans ?_
  have h2 := sum_finer_le (T := T) (fun i hi => (h.term i hi).isConn) hY hκ' hκ (cG := 2 ^ 29) (by norm_num) hc₀0 hM₀0
    h.ϱ_nonneg (m := fun i => (#(stepActive S n i.natural) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => i.card_active_le (h.term i hi).isConn) (Bd := Bd) (fun i _ _ => le_rfl)
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach T fun i => if i.hat ⊆ Y then (#(stepActive S n i.natural) : ℝ) * Bd i *
    Real.exp (κ' * linearSize S n (gset S n i.hat)) else 0

/-- **`prop:r-potentials`(i)**: the sum of the potentials over the connected unions of cubes is the change of the terms
between the background and the configuration `e^{ia₀𝓗°(1, …, 1)}U`. -/
theorem sum_finerPot (hκ : 1 ≤ κp) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f h.conn_reads Y =
      ∑ i ∈ T, (f i (movePair (S := S) hG (Quad.move U' v).U
          (rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) fun _ => 1)) -
        f i (movePair (S := S) hG (Quad.move U' v).U 0)) := by
  refine (sum_cauchyPot (O := O) (g := g) (A := A) (T := T.attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => finerCauchyTerm (S := S) hG (Quad.move U' v).U i.1 (h.conn_reads i.1 i.2).1 (f i.1) (h.conn_reads i.1 i.2).2)
    (U₁ := U') (v₁ := v) hκ (fun i _ => h.data i.1 i.2 _ (hat_disjoint i.1 univ))
    (fun i _ p hp t ht => h.analyticAt i.2 (hat_disjoint i.1 univ) hp ht)
    (Bd := fun i => (1 + 3 * cζ) * η / (m.ts - η) * (ϱ i.1.1 * Real.exp (-(κ * i.1.size)) *
          ((1 + i.1.size) ^ 4 / ((S.L : ℝ) ^ (n - i.1.1)) ^ 4 *
            (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)))))
    (fun i _ k _ p hp => h.norm_constituent_le i.2 (hat_disjoint i.1 univ) hp k)).trans ?_
  refine (Finset.sum_attach T fun i => moveFn (S := S) hG (Quad.move U' v).U (f i)
    (rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) fun _ => 1) - moveFn (S := S) hG (Quad.move U' v).U (f i) 0).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have e0 : ∀ ν x, (0 : Form1 N (SequenceAverages.N0 S)) ν x ∈ G.lieC := fun _ _ => (G.lieCSubmodule hG).zero_mem
  unfold moveFn
  rw [projF_of_mem (rangedField_mem_lieC O _ g A _ _ _), projF_of_mem e0]

/-- **`prop:r-potentials`(i)**: if the forms at the parameters one are one form `𝓗` with values in `𝔤` and `U_n` is the
transform of `e^{ia₀𝓗}U` by a gauge transformation with values in `G`, the sum of the potentials is the change of the
terms from the background to `U_n`. -/
theorem sum_finerPot_eq (hκ : 1 ≤ κp) {ℋ : Form1 N (SequenceAverages.N0 S)} (hℋ : ∀ ν x, ℋ ν x ∈ G.lie)
    (hone : ∀ i ∈ T, rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) (fun _ => 1) = ℋ)
    {Un : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hu : ∀ x, u x ∈ G.carrier) (hUn : Un = (expMul (aC S) ℋ (Quad.move U' v).U).gauge u)
    (hmem : ∀ i ∈ T, (Un, current (aC S) hG Un) ∈ 𝔇 i) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f h.conn_reads Y =
      ∑ i ∈ T, (f i (Un, current (aC S) hG Un) -
        f i ((Quad.move U' v).U, current (aC S) (n := SequenceAverages.N0 S) hG (Quad.move U' v).U)) := by
  refine (h.sum_finerPot hκ).trans (Finset.sum_congr rfl fun i hi => ?_)
  have h1 : ∀ Δ : (scaleGrid S n).Idx, ‖(fun _ => (1 : ℂ)) Δ‖ < Real.exp κp := fun _ => by
    rw [norm_one]; exact Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)
  have hb := h.fieldBounds hi (hat_disjoint i univ) h1
  rw [hone i hi] at hb ⊢
  have hr : IsRealPair G (movePair (S := S) hG (Quad.move U' v).U ℋ) := by
    have h2 : ∀ μ x, expMul (aC S) ℋ (Quad.move U' v).U μ x ∈ G.carrier := expMul_mem_carrier (a0 S) hℋ h.real
    exact ⟨h2, fun μ x => current_mem_lie hG (a0 S) h2 μ x⟩
  have h3 : f i (Un, current (aC S) hG Un) = f i (movePair (S := S) hG (Quad.move U' v).U ℋ) := by
    refine (h.term i hi).inv _ ((h.term i hi).holo.mem ℋ hℋ η h.η_lt hb) _ (hmem i hi) hr u hu (fun μ x _ => ?_)
      fun μ x _ => ?_
    · rw [hUn]; rfl
    · show current (aC S) hG Un μ x = _
      rw [hUn, current_gauge_of_mem_carrier _ hG _ hu]; rfl
  have h4 : ∀ V : Config N (SequenceAverages.N0 S), movePair hG V 0 = (V, current (aC S) hG V) := fun V => by
    have e : expMul (aC S) (0 : Form1 N (SequenceAverages.N0 S)) V = V := by
      funext μ x
      show expU ((Complex.I * aC S) • (0 : Mat)) * V μ x = V μ x
      have h5 : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
      rw [smul_zero, h5, one_mul]
    unfold movePair
    rw [e]
  exact congrArg₂ (fun a b : ℂ => a - b) h3.symm (congrArg (f i) (h4 _))

/-- **`prop:r-potentials`(ii)**: the potential of `Y` vanishes unless `Y` contains a set `X̂`. -/
theorem finerPot_eq_zero {Y : Finset (scaleGrid S n).Idx} (hY : ∀ i ∈ T, ¬ i.hat ⊆ Y) :
    finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f h.conn_reads Y = 0 :=
  constituentPot_eq_zero _ fun i _ => hY i.1.1 i.1.2

/-- **`eq:r-potentials`** with the rate of the Core: for `κ ≥ 5(κ_c + 6)` and `κ₁ ≥ 2¹⁰κ`, the potential of `Y` is at most
`C_𝐑 (η/t_*) Σ_j ϱ_j e^{-(4/5)κ d_n(Y)}`. -/
theorem norm_finerPot_le_rate {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) (hκ : 5 * (kappaC + 6) ≤ κ)
    (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts) :
    ‖finerPot O (Quad.move U' v) g A (Quad.move U' v).U T f h.conn_reads Y‖ ≤
      2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) *
        (η / m.ts) * (∑ j ∈ T.image Sigma.fst, ϱ j) * Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y))) := by
  have hkc : 0 ≤ kappaC := kappaC_pos.le
  have h1 := h.norm_finerPot_le hY (κ' := 4 / 5 * κ + 1) (by linarith only [hκ, hkc]) (by linarith only [hκ, hkc])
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
  calc 2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * ((1 + 3 * cζ) * η / (m.ts - η)) *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) ≤
      2 ^ 9 * PolymerGrid.D7 * 2 ^ 29 * (2 * ((1 + 3 * cζ) * (η / m.ts))) *
        (1 + finerConst m.Λ (finerLam S) m.T ((S.L : ℝ) ^ S.mM / 2)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (by linarith only [hK])
    _ = _ := by ring

end FinerSetting

end CoreLean.WilsonLoop

end
