module

public import CoreLean.WilsonLoop.Core.ReachPotentials

/-!
# The potentials of the differences along the move, for terms with long links

The construction of `prop:cauchy-potentials` for terms which read the form on supports with long links to their centres
(Core, `BALABAN_CORE.tex`, `prop:boundary-potentials`): the constituents `(τ, □)` with the functions
`eq:cauchy-constituent`, their potentials, the bound, and the sum.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

/-- **A term `τ`**: the centre `X`, the cubes `Yn` on which the function `Φ` reads the form, the finite set `𝒢` of the
functions `ζ_□` which occur, with values whose sum is one at the sites of these cubes, and the cubes `S₀ □` which contain
the sites at which `ζ_□` does not vanish, with the lengths `P(q)` of the links. -/
structure ReachTerm (N : ℕ) [NeZero N] (S : SeqDom) (n : ℕ) (κ : Type*) (ζ : κ → Site (SequenceAverages.N0 S) → ℝ)
    (S₀ : κ → Finset (scaleGrid S n).Idx) where
  X : Finset (scaleGrid S n).Idx
  Yn : Finset (scaleGrid S n).Idx
  Φ : Form1 N (SequenceAverages.N0 S) → ℂ
  𝒢 : Finset κ
  P : (scaleGrid S n).Idx → ℕ
  Pc : ℕ
  Dc : ℕ
  isConn : Cubes.IsConn X
  subset : X ⊆ Yn
  Pc_le : Pc ≤ 70 * Dc
  P_le : ∀ q ∈ Yn, P q ≤ Pc
  link : ∀ q ∈ Yn, ∃ W ⊆ Yn, Cubes.IsConn W ∧ q ∈ W ∧ (W ∩ X).Nonempty ∧ W.card ≤ P q + 1
  le_card : ∀ W, Cubes.IsConn W → (W ∩ activeCubes S n).Nonempty → ∀ q ∈ W ∩ Yn, 70 < P q → Dc ≤ W.card
  reads : ∀ H H' : Form1 N (SequenceAverages.N0 S),
    (∀ μ x, S.ef x ∈ gset S n Yn → H μ x = H' μ x) → Φ H = Φ H'
  sum_eq : ∀ x, S.ef x ∈ gset S n Yn → ∑ i ∈ 𝒢, ζ i x = 1

variable {κ : Type*} {ζ : κ → Site (SequenceAverages.N0 S) → ℝ} {S₀ : κ → Finset (scaleGrid S n).Idx}

/-- **The constituent `(τ, □)`**, with the function `eq:cauchy-constituent`. -/
def ReachTerm.constituent (τ : ReachTerm N S n κ ζ S₀) (hS₀ : ∀ i x, ζ i x ≠ 0 → S.ef x ∈ gset S n (S₀ i)) (i : κ) :
    ReachConstituent N S n where
  X := τ.X
  Yn := τ.Yn
  S₀ := S₀ i
  K := cauchyConstituent τ.Φ (ζ i)
  isConn := τ.isConn
  subset := τ.subset
  P := τ.P
  Pc := τ.Pc
  Dc := τ.Dc
  Pc_le := τ.Pc_le
  P_le := τ.P_le
  link := τ.link
  le_card := τ.le_card
  reads H H' h := cauchyConstituent_congr (ζ i) (P := fun _ x => S.ef x ∈ gset S n τ.Yn) (fun H H' h => τ.reads H H' h) h
  vanishes H h := cauchyConstituent_eq_zero (P := fun _ x => S.ef x ∈ gset S n τ.Yn) (fun H H' h => τ.reads H H' h)
    fun μ x _ => by
      by_cases hx : ζ i x = 0
      · exact Or.inl hx
      · exact Or.inr (h μ x (hS₀ i x hx))

/-- **The potential `𝐕_𝒯'(Y; q, A)`** (`prop:boundary-potentials`(iii)) of the terms `τ_i`, `i ∈ T`. -/
def reachCauchyPot {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) {ι : Type*} (T : Finset ι) (τ : ι → ReachTerm N S n κ ζ S₀)
    (hS₀ : ∀ i x, ζ i x ≠ 0 → S.ef x ∈ gset S n (S₀ i)) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  reachPot O q g A (T.sigma fun j => (τ j).𝒢) (fun c => (τ c.1).constituent hS₀ c.2) Y

section Lemmata

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {ι : Type*} {T : Finset ι} {τ : ι → ReachTerm N S n κ ζ S₀}
  {hS₀ : ∀ i x, ζ i x ≠ 0 → S.ef x ∈ gset S n (S₀ i)} {Y : Finset (scaleGrid S n).Idx}

/-- **The bound `eq:ranged-constituents`** (`prop:boundary-potentials`(v)): `Φ_τ` is holomorphic at the forms
`t 𝓗°(s)`, `0 ≤ t ≤ 1`, and the number `Bd τ` bounds the functions of its constituents on the polydisc, `Bd τ = K_τ/r` by
`norm_cauchyConstituent_le`; only the functions `ζ_□` which do not vanish on `Y` are counted. -/
theorem norm_reachCauchyPot_le (hY : Cubes.IsConn Y)
    (hd : ∀ j ∈ T, (τ j).X ⊆ Y → FieldData O U₁ v₁ g A (τ j).X (Y \ (τ j).X))
    (hΦ : ∀ j ∈ T, (τ j).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (τ j).Φ
        ((t : ℂ) • rangedField O (Quad.move U₁ v₁) g A (τ j).X (Y \ (τ j).X) p))
    {Bd : ι → ℝ}
    (hB : ∀ j ∈ T, (τ j).X ⊆ Y → ∀ i ∈ (τ j).𝒢, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ‖cauchyConstituent (τ j).Φ (ζ i) (rangedField O (Quad.move U₁ v₁) g A (τ j).X (Y \ (τ j).X) p)‖ ≤ Bd j)
    {κ' : ℝ} (hκ' : 0 ≤ κ') (hκκ : 71 * (18 * κ' + 1) ≤ κp - 1) :
    ‖reachCauchyPot O (Quad.move U₁ v₁) g A T τ hS₀ Y‖ ≤ Real.exp (-(κ' * linearSize S n (gset S n Y))) *
      ∑ j ∈ T with (τ j).X ⊆ Y, (((τ j).𝒢.filter fun i => (Y ∩ S₀ i).Nonempty).card : ℝ) * Bd j *
        Real.exp (κ' * linearSize S n (gset S n (τ j).X)) := by
  refine (norm_reachPot_le (Bd := fun c => Bd c.1) hY (fun c hc => hd c.1 (Finset.mem_sigma.1 hc).1)
    (fun c hc hX p hp => analyticAt_cauchyConstituent _ (hΦ c.1 (Finset.mem_sigma.1 hc).1 hX p hp))
    (fun c hc hX p hp => hB c.1 (Finset.mem_sigma.1 hc).1 hX c.2 (Finset.mem_sigma.1 hc).2 p hp) hκ' hκκ).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_filter]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hX : (τ j).X ⊆ Y
  · rw [ite_eq_left hX, mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
    exact (Finset.sum_congr rfl fun i _ => if_congr (and_iff_right hX) rfl rfl).le
  · rw [ite_eq_right hX]
    exact (Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hX h.1).le

/-- **The identity of `prop:boundary-potentials`(iii)**: the potentials of the connected sets `Y` have the sum
`Σ_τ (Φ_τ(𝓗°(1, …, 1)) - Φ_τ(0))`, the hypotheses holding on the torus. -/
theorem sum_reachCauchyPot (hκ : 1 ≤ κp) (hd : ∀ j ∈ T, FieldData O U₁ v₁ g A (τ j).X (Finset.univ \ (τ j).X))
    (hΦ : ∀ j ∈ T, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (τ j).Φ
        ((t : ℂ) • rangedField O (Quad.move U₁ v₁) g A (τ j).X (Finset.univ \ (τ j).X) p))
    {Bd : ι → ℝ}
    (hB : ∀ j ∈ T, ∀ i ∈ (τ j).𝒢, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ‖cauchyConstituent (τ j).Φ (ζ i)
        (rangedField O (Quad.move U₁ v₁) g A (τ j).X (Finset.univ \ (τ j).X) p)‖ ≤ Bd j) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), reachCauchyPot O (Quad.move U₁ v₁) g A T τ hS₀ Y =
      ∑ j ∈ T, ((τ j).Φ (rangedField O (Quad.move U₁ v₁) g A (τ j).X (Finset.univ \ (τ j).X) fun _ => 1) -
        (τ j).Φ 0) := by
  refine (sum_reachPot (Bd := fun c => Bd c.1) hκ (fun c hc => hd c.1 (Finset.mem_sigma.1 hc).1)
    (fun c hc p hp => analyticAt_cauchyConstituent _ (hΦ c.1 (Finset.mem_sigma.1 hc).1 p hp))
    (fun c hc p hp => hB c.1 (Finset.mem_sigma.1 hc).1 c.2 (Finset.mem_sigma.1 hc).2 p hp)).trans ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun j hjT => ?_
  set H := rangedField O (Quad.move U₁ v₁) g A (τ j).X (Finset.univ \ (τ j).X) fun _ => 1 with hH
  -- the form cut to the cubes which the term reads
  set H' : Form1 N (SequenceAverages.N0 S) := formP (gset S n (τ j).Yn) H with hH'
  have hcut : ∀ (z : ℂ) μ x, S.ef x ∈ gset S n (τ j).Yn → (z • H) μ x = (z • H') μ x := fun z μ x hx => by
    have h : H' μ x = H μ x := ite_eq_left hx
    show z • H μ x = z • H' μ x
    rw [h]
  have e1 : ∀ i ∈ (τ j).𝒢, cauchyConstituent (τ j).Φ (ζ i) H = cauchyConstituent (τ j).Φ (ζ i) H' := fun i _ =>
    cauchyConstituent_congr (ζ i) (P := fun _ x => S.ef x ∈ gset S n (τ j).Yn) (fun H H' h => (τ j).reads H H' h)
      fun μ x hx => (ite_eq_left hx).symm
  have h1 : ∀ _ : (scaleGrid S n).Idx, ‖(1 : ℂ)‖ < Real.exp κp := fun _ => by
    rw [norm_one]; exact Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)
  -- `Φ` is holomorphic at `t H'`, since `Φ(X) = Φ(X + t(H - H'))`
  have han : ∀ t ∈ Set.Icc (0 : ℝ) 1, AnalyticAt ℂ (τ j).Φ ((t : ℂ) • H') := fun t ht => by
    have h2 : AnalyticAt ℂ (fun X => (τ j).Φ (X + ((t : ℂ) • H - (t : ℂ) • H'))) ((t : ℂ) • H') :=
      AnalyticAt.comp_of_eq (hΦ j hjT _ h1 t ht) (analyticAt_id.add analyticAt_const) (by
        show (t : ℂ) • H' + ((t : ℂ) • H - (t : ℂ) • H') = _
        abel)
    refine h2.congr (Filter.Eventually.of_forall fun X => (τ j).reads _ _ fun μ x hx => ?_)
    show X μ x + (((t : ℂ) • H) μ x - ((t : ℂ) • H') μ x) = X μ x
    rw [hcut _ μ x hx, sub_self, add_zero]
  refine (Finset.sum_congr rfl e1).trans ((sum_cauchyConstituent (τ j).𝒢 (fun x hx => ?_) han).trans ?_)
  · refine (τ j).sum_eq x ?_
    obtain ⟨μ, hμ⟩ := hx
    by_contra hx'
    exact hμ (ite_eq_right hx')
  · exact congrArg (· - (τ j).Φ 0) ((τ j).reads _ _ fun μ x hx => ite_eq_left hx)

end Lemmata

end CoreLean.WilsonLoop

end
