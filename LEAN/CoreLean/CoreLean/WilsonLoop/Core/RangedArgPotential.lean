module

public import CoreLean.WilsonLoop.Core.ArgPotentials
public import CoreLean.WilsonLoop.Core.RangedFieldPair
public import CoreLean.WilsonLoop.Core.CreatedTerms

@[expose] public section

/-!
# The ranged potentials as functions of the arguments of a boundary term

Core, `prop:r-potentials-pairs`, `prop:boundary-potentials-pairs`: the potentials of constituents, formed at the quadruple of a representative with the field
`B + a(x)`, where `B` is the inner field and `a(x)` the outer field of the arguments `x`.

* `IsFieldArg`: a field on the bonds of the scale `n` which is a holomorphic function of the arguments and is transformed with them.
* `IsRowsMap`: the function `𝔟(q; A)` is holomorphic, and it is covariant under the gauge transformations with values in `G`, at small fields.
* `exists_isRowsMap`: these properties for the operations of a step.
* `argPot`, `isArgPotential_argPot`: the potentials, and the proof that they are potentials of the arguments.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable (hG) in
/-- **A field on the bonds of the scale `n` which is a function of the arguments**, with values in `𝔤^c`. The sets and the relation are those of `IsArgPotential`. -/
structure IsFieldArg (Y D : Finset (Site (SequenceAverages.N0 S))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))) (An : Finset (Site (SequenceAverages.N0 S)))
    (f : ScaleForms N (SequenceAverages.N0 S)) (𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)) (a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n) : Prop where
  mem : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ μ y, a x μ y ∈ G.lieC
  holo : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (O : Set (RepCoords hG (SequenceAverages.N0 S) j)), IsOpen O → x₀.IsBase G → (∀ z ∈ O, x₀.ofCoords z ∈ 𝒟) →
    AnalyticOnNhd ℂ (fun z => a (x₀.ofCoords z)) O
  rel : ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
    ∀ u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
      (u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, f i μ y ∈ G.lie) →
        (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (f i μ y) = f i μ y) → (∀ y ∈ An, s y = 1) →
          x.Rel (PairConcrete.aC S) Y D Rb u s x' → a x' = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (a x)

/-- **The function `𝔟(q; A)` at the fields with `‖A(b)‖ < t`**: its rows on the sets `Z(σ)` are holomorphic in the quadruple and in the field, and they are covariant
under the gauge transformations with values in `G`; they read the configuration of the quadruple only. -/
structure IsRowsMap {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (g t : ℝ) : Prop where
  holo : ∀ (U₁ : Config N (SequenceAverages.N0 (TT))) (w₀ : QuadCoord hG (S := TT)) (A₀ : Fd N S n) (X Z : Finset (scaleGrid S n).Idx),
    FieldData O U₁ (liftQ hG w₀) g A₀ X Z → (∀ μ y, ‖A₀ μ y‖ < t) →
      AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Fd N S n => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
        (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (liftQ hG p.1)) p.2)) (w₀, A₀)
  rel : ∀ (U₁ U' : Config N (SequenceAverages.N0 (TT)))
    (v₁ v' : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Fd N S n) (X Z : Finset (scaleGrid S n).Idx) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      FieldData O U₁ v₁ g A X Z → (∀ μ y, A μ y ∈ G.lieC) → (∀ μ y, ‖A μ y‖ < t) →
      (∀ μ x, x ∈ (TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW → x + unit _ μ ∈ (TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW → (Quad.move U' v').U μ x = ((Quad.move U₁ v₁).gauge u).U μ x) →
      ∀ b : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)),
        rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) b.val =
          Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val)) (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val)

/-- **The properties of `𝔟(q; A)` for the operations of a step**, for small numbers `gt`. -/
theorem exists_isRowsMap (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ {hG : G.LieInput} {S : SeqDom} {n : ℕ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
      {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
      {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw' hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw' hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 * S.L ≤ S.L ^ mw → 8 ≤ S.R →
      F.ccube ≤ c → G.carrier ≤ G.complexified →
      ∀ {g t : ℝ}, 0 < g → 0 < t → (1 + 2 * Lr (hS S) ^ 3 * Cb) * (g * t) < a7 (hS S) rM →
        Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * (g * t)) ^ 2 ≤ a7 (hS S) rM → IsRowsMap O g t := by
  obtain ⟨c₁, C₁, hc₁, hC₁, H₁⟩ := exists_analyticAt_rowsOf G hGc hN h h28 rM hrM
  obtain ⟨c₂, C₂, hc₂, hC₂, H₂⟩ := exists_rows_transform G hGc hN h h28 rM hrM
  refine ⟨min c₁ c₂, max C₁ C₂, lt_min hc₁ hc₂, hC₁.trans (le_max_left _ _), fun {hG S n F hj mw hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ ΩD} _ O hSh hlev hR2 hRM hML h3L hR8 hcc hle
    {g t} hg ht h1 h2 => ?_⟩
  have hQ : ∀ {c}, min c₁ c₂ ≤ c → ∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G c 9 q := fun hc q =>
    qXT_zero_sub (hcc.trans hc) q
  have hL : 0 ≤ Lr (hS S) := by unfold Lr; positivity
  have hn : ∀ {A : Fd N S n}, (∀ μ y, ‖A μ y‖ < t) → ‖(g : ℂ) • A‖ ≤ g * t := fun {A} hA => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg ht.le).2 fun μ => (pi_norm_le_iff_of_nonneg ht.le).2 fun y => (hA μ y).le) hg.le
  have hCA : ∀ {C}, 0 ≤ C → C ≤ max C₁ C₂ → ∀ {A : Fd N S n}, (∀ μ y, ‖A μ y‖ < t) →
      0 ≤ (1 + 2 * Lr (hS S) ^ 3 * C) * ‖(g : ℂ) • A‖ ∧ (1 + 2 * Lr (hS S) ^ 3 * C) * ‖(g : ℂ) • A‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * max C₁ C₂) * (g * t) := fun {C} h0 h3 {A} hA => by
    have h4 : 2 * Lr (hS S) ^ 3 * C ≤ 2 * Lr (hS S) ^ 3 * max C₁ C₂ := mul_le_mul_of_nonneg_left h3 (by positivity)
    exact ⟨by positivity, mul_le_mul (by linarith only [h4]) (hn hA) (norm_nonneg _) (by linarith only [h4, mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hL 3)) h0])⟩
  refine ⟨fun U₁ w₀ A₀ X Z hd hA => ?_, fun U₁ U' v₁ v' A X Z u hu hd hl hA hU b => ?_⟩
  · exact H₁ O hSh hlev hR2 hRM hML hR8 (hQ (min_le_left _ _)) U₁ hd ((hCA hC₁ (le_max_left _ _) hA).2.trans_lt h1)
  · obtain ⟨h5, h6⟩ := hCA hC₂ (le_max_right _ _) hA
    have h7 : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    -- the rows read the configuration only
    obtain ⟨mid, hmid⟩ : ∃ mid : Quad (TT) N, mid = ⟨(Quad.move U' v').U, ((Quad.move U₁ v₁).gauge u).K, ((Quad.move U₁ v₁).gauge u).ψ, ((Quad.move U₁ v₁).gauge u).p⟩ := ⟨_, rfl⟩
    have h3 := H₂ O hSh hlev hR2 hRM hML h3L hR8 (hQ (min_le_right _ _)) hle (U' := mid.U) (v' := (0, mid.K, mid.ψ, mid.p)) hu hd hl (by
      rw [quad_eq_move, hmid]
      exact ⟨fun _ _ => rfl, fun μ x h1 h2 => ⟨hU μ x h1 h2, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩) (h6.trans h1.le)
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h6 2) h7).trans h2) b
    refine Eq.trans ?_ h3
    rw [quad_eq_move]
    unfold rowsQ
    rw [hmid]

section Pot

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
  {ι : Type*} (T : Finset ι) (Ac : Finset (scaleGrid S n).Idx) (X Yn : ι → Finset (scaleGrid S n).Idx) (P : ι → (scaleGrid S n).Idx → ℕ)

/-- **The ranged potential of the functions `K_i(𝓗°(s))`** at a quadruple `q` and a field `A`; `constituentPot` and `reachPot` have this form. -/
def fieldPot (q : Quad (TT) N) (g : ℝ) (A : Fd N S n) (K : ι → Form1 N (SequenceAverages.N0 S) → ℂ) (Y' : Finset (scaleGrid S n).Idx) : ℂ :=
  rangedPotential (g := stepGrid S hj.le) T Ac X Yn (fun i => (X i)ᶜ) P (fun i s => K i (rangedField O q g A (X i) (Y' \ X i) (extPar s))) Y'

/-- Only the constituents with `X_i ⊆ Y` contribute. -/
theorem fieldPot_filter (q : Quad (TT) N) (g : ℝ) (A : Fd N S n) (K : ι → Form1 N (SequenceAverages.N0 S) → ℂ) (Y' : Finset (scaleGrid S n).Idx) :
    fieldPot O T Ac X Yn P q g A K Y' = fieldPot O (T.filter fun i => X i ⊆ Y') Ac X Yn P q g A K Y' := by
  unfold fieldPot rangedPotential
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · refine Finset.sum_eq_zero fun σ hσ => absurd ?_ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact subset_of_mem_rangedHulls (g := stepGrid S hj.le) hσ.2

variable {O T Ac X Yn P}

/-- **The ranged potentials are holomorphic along holomorphic families** of quadruples over one gauge field, fields, and functions `K_i`. -/
theorem analyticAt_fieldPot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g t : ℝ} (hR : IsRowsMap O g t) (hκ : 0 < κp)
    {U₁ : Config N (SequenceAverages.N0 (TT))} {w : E → QuadCoord hG (S := TT)} {A : E → Fd N S n} {K : E → ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    {Y' : Finset (scaleGrid S n).Idx} {e₀ : E} (hw : AnalyticAt ℂ w e₀) (hA : AnalyticAt ℂ A e₀)
    (hsk : ∀ e μ ν x, (liftQ hG (w e)).2.1 μ ν x = -(liftQ hG (w e)).2.1 ν μ x) (hAt : ∀ μ y, ‖A e₀ μ y‖ < t)
    (hd : ∀ i ∈ T, X i ⊆ Y' → FieldData O U₁ (liftQ hG (w e₀)) g (A e₀) (X i) (Y' \ X i))
    (hK : ∀ i ∈ T, X i ⊆ Y' → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (fun x : E × Form1 N (SequenceAverages.N0 S) => K x.1 i x.2) (e₀, rangedField O (Quad.move U₁ (liftQ hG (w e₀))) g (A e₀) (X i) (Y' \ X i) p)) :
    AnalyticAt ℂ (fun e => fieldPot O T Ac X Yn P (Quad.move U₁ (liftQ hG (w e))) g (A e) (K e) Y') e₀ := by
  have : FiniteDimensional ℂ (Fd N S n) := inferInstanceAs (FiniteDimensional ℂ (Form1 N (nn (hS S) S.mT S.k n)))
  have : FiniteDimensional ℂ (QuadCoord hG (S := TT)) := inferInstance
  obtain ⟨φ, hφ⟩ : ∃ φ : QuadCoord hG (S := TT) × Fd N S n →L[ℂ] _, φ = ((liftQ hG (S := TT)).comp (skewQ hG (TT))).comp (ContinuousLinearMap.fst ℂ _ _) := ⟨_, rfl⟩
  have hφz : ∀ z, (0 : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) + φ z = liftQ hG (skewQ hG (TT) z.1) := fun z => by
    rw [zero_add, hφ]; rfl
  have hs : ∀ e, skewQ hG (TT) (w e) = w e := fun e => skewQ_of_skew hG (hsk e)
  have hφw : ∀ e, (0 : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) + φ (w e, A e) = liftQ hG (w e) := fun e => by rw [hφz, hs]
  have e1 : (fun e => fieldPot O T Ac X Yn P (Quad.move U₁ (liftQ hG (w e))) g (A e) (K e) Y') =
      fun e => fieldPot O (T.filter fun i => X i ⊆ Y') Ac X Yn P (Quad.move U₁ (liftQ hG (w e))) g (A e) (K e) Y' := funext fun e => fieldPot_filter O T Ac X Yn P _ g _ _ Y'
  rw [e1]
  unfold fieldPot rangedPotential
  refine Finset.analyticAt_fun_sum _ fun i hi => Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_smul ?_
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ X i ⊆ Y' := Finset.mem_filter.1 hi
  set f : E → ({Δ // Δ ∈ (X i)ᶜ} → ℂ) → ℂ := fun e s => K e i (rangedField O (Quad.move U₁ (liftQ hG (w e))) g (A e) (X i) (Y' \ X i) (extPar s)) with hf
  have hfa : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κp) → AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (X i)ᶜ} → ℂ) => f x.1 x.2) (e₀, s) := fun s hs' => by
    have h0 : AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Fd N S n => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (X i))) (gT (Y' \ X i)))
        (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (0 + φ p)) p.2)) (w e₀, A e₀) := by
      have h2 : AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Fd N S n => (skewQ hG (TT) p.1, p.2)) (w e₀, A e₀) :=
        (AnalyticAt.comp_of_eq (ContinuousLinearMap.analyticAt (skewQ hG (TT)) (w e₀)) analyticAt_fst rfl).prod analyticAt_snd
      refine (AnalyticAt.comp_of_eq (hR.holo U₁ (w e₀) (A e₀) (X i) (Y' \ X i) (hd i hiT hiY) hAt) h2 (by rw [hs])).congr (Filter.Eventually.of_forall fun p => ?_)
      exact congrArg (fun v => rowsOf _ (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v) p.2)) (hφz p).symm
    have h1 : AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (X i)ᶜ} → ℂ) => rangedField O (Quad.move U₁ (liftQ hG (w x.1))) g (A x.1) (X i) (Y' \ X i) (extPar x.2)) (e₀, s) := by
      have h3 := analyticAt_rangedField_family (O := O) (U₁ := U₁) (v₁ := 0) (φ := φ) (g := g) (A := Prod.snd) (w₀ := (w e₀, A e₀)) (X := X i) (Z := Y' \ X i)
        (by rw [hφw]; exact hd i hiT hiY) (fun z => by rw [hφz]; exact lieCQuad_liftQ hG _) (fun z => by rw [hφz]; exact liftQ_skewQ hG z.1) h0
        (W := fun x : E × ({Δ // Δ ∈ (X i)ᶜ} → ℂ) => (w x.1, A x.1)) (P := fun x => extPar x.2) (e := (e₀, s))
        ((AnalyticAt.comp_of_eq hw analyticAt_fst rfl).prod (AnalyticAt.comp_of_eq hA analyticAt_fst rfl)) rfl
        (fun Δ => AnalyticAt.comp_of_eq (analyticAt_extPar s Δ) analyticAt_snd rfl) (norm_extPar_lt (Real.exp_pos _) hs')
      refine h3.congr (Filter.Eventually.of_forall fun x => ?_)
      exact congrArg (fun v => rangedField O (Quad.move U₁ v) g (A x.1) (X i) (Y' \ X i) (extPar x.2)) (hφw x.1)
    exact AnalyticAt.comp_of_eq (hK i hiT hiY _ (norm_extPar_lt (Real.exp_pos _) hs')) (analyticAt_fst.prod h1) rfl
  obtain ⟨R, hR1, hRκ⟩ := exists_between (Real.one_lt_exp_iff.2 hκ)
  have hΩ : IsOpen {x : E × ({Δ // Δ ∈ (X i)ᶜ} → ℂ) | AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (X i)ᶜ} → ℂ) => f x.1 x.2) x} := isOpen_analyticAt ℂ _
  obtain ⟨V, V', hV, -, hwV, hV', hVV⟩ := generalized_tube_lemma (isCompact_singleton (x := e₀))
    (isCompact_univ_pi fun _ : {Δ // Δ ∈ (X i)ᶜ} => isCompact_closedBall (0 : ℂ) R) hΩ (fun x hx => by
      obtain ⟨h1, h2⟩ := Set.mem_prod.1 hx
      obtain ⟨e, s⟩ := x
      obtain rfl : e = e₀ := h1
      exact hfa s fun Δ => (mem_closedBall_zero_iff.1 (h2 Δ (Set.mem_univ _))).trans_lt hRκ)
  exact analyticAt_term_param hV hR1 _ σ (F := f) (fun x hx => hVV ⟨hx.1, hV' fun Δ _ => mem_closedBall_zero_iff.2 (hx.2 Δ).le⟩) (hwV rfl)

variable {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {f : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' : ℝ} {g b : ℝ} {K : RepArgs N (SequenceAverages.N0 S) j → ι → Form1 N (SequenceAverages.N0 S) → ℂ} {Y' : Finset (scaleGrid S n).Idx}

variable (O T Ac X Yn P) in
/-- **The ranged potential at the arguments `x`**: the quadruple is that of the representative, and the field is `B + a(x)`. -/
def argPot (g : ℝ) (a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n) (K : RepArgs N (SequenceAverages.N0 S) j → ι → Form1 N (SequenceAverages.N0 S) → ℂ)
    (Y' : Finset (scaleGrid S n).Idx) (x : RepArgs N (SequenceAverages.N0 S) j) (B : Fd N S n) : ℂ :=
  fieldPot O T Ac X Yn P (RepArgs.quad (T := TT) x) g (B + a x) (K x) Y'

/-- **The ranged potentials are potentials of the arguments.** The hypotheses: the data of the field at every inner field `B` (`hd`, `h16`, `hat`), the holomorphy of the
functions `K_i` in the arguments and in the form (`hKh`, `hKa`), their values at two representatives of related pairs (`hKr`), and a bound (`hb`). -/
theorem isArgPotential_argPot (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An f 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D)
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    (hd : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, X i ⊆ Y' →
      FieldData O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) (X i) (Y' \ X i))
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, X i ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (X i))) (gT (Y' \ X i))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (X i))) (gT (Y' \ X i)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    (hKh : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (V : Set (RepCoords hG (SequenceAverages.N0 S) j)), IsOpen V → x₀.IsBase G → (∀ z ∈ V, x₀.ofCoords z ∈ 𝒟) →
      ∀ z₀ ∈ V, ∀ B ∈ SmallFd G R t, ∀ i ∈ T, X i ⊆ Y' → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
        AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => K (x₀.ofCoords q.1) i q.2)
          (z₀, rangedField O (RepArgs.quad (T := TT) (x₀.ofCoords z₀)) g (B + a (x₀.ofCoords z₀)) (X i) (Y' \ X i) p))
    (hKa : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, X i ⊆ Y' → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (K x i) (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (X i) (Y' \ X i) p))
    (hKr : ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
      ∀ u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
        (u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, f i μ y ∈ G.lie) →
          (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (f i μ y) = f i μ y) → (∀ y ∈ An, s y = 1) → x.Rel (PairConcrete.aC S) Y D Rb u s x' →
            ∀ B ∈ SmallFd G R t, ∀ i ∈ T, X i ⊆ Y' → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
              rangedField O (RepArgs.quad (T := TT) x') g (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B + a x') (X i) (Y' \ X i) p =
                AdF1 u (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (X i) (Y' \ X i) p) →
              K x' i (AdF1 u (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (X i) (Y' \ X i) p)) =
                K x i (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (X i) (Y' \ X i) p))
    (hb : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ‖argPot O T Ac X Yn P g a K Y' x B‖ ≤ b) :
    IsArgPotential hG Y D Rb An f 𝒟 R t (argPot O T Ac X Yn P g a K Y') b := by
  have hq : ∀ x : RepArgs N (SequenceAverages.N0 S) j, x.IsBase G → x.LieForms G →
      liftQ hG (RepArgs.quadCoord (T := TT) hG x) = (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) := fun x h1 h2 => liftQ_projQ hG (RepArgs.lieCQuad (T := TT) hG hle h1 h2)
  have hm : ∀ x : RepArgs N (SequenceAverages.N0 S) j, x.IsBase G → x.LieForms G →
      Quad.move (S := TT) x.U (liftQ hG (RepArgs.quadCoord (T := TT) hG x)) = RepArgs.quad (T := TT) x := fun x h1 h2 => by rw [hq x h1 h2]; rfl
  have hskew : ∀ x : RepArgs N (SequenceAverages.N0 S) j, x.IsBase G → x.LieForms G → ∀ μ ν y,
      (liftQ hG (RepArgs.quadCoord (T := TT) hG x)).2.1 μ ν y = -(liftQ hG (RepArgs.quadCoord (T := TT) hG x)).2.1 ν μ y := fun x h1 h2 μ ν y => by
    rw [hq x h1 h2]; exact h1.skew ν μ y
  refine ⟨fun x₀ V hV h₀ hz B hB z₀ hz₀ => ?_, fun x hx h1 h2 B hB => ?_, hb, fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB => ?_⟩
  · have h1 := h₀.ofCoords z₀
    have h2 := RepArgs.lieForms_ofCoords (G := G) (hG := hG) (x₀ := x₀) z₀
    have hx := hz z₀ hz₀
    have a1 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => RepArgs.quadCoord (T := TT) hG (x₀.ofCoords z)) z₀ := RepArgs.analyticAt_quadCoord (T := TT) z₀
    have a2 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => B + a (x₀.ofCoords z)) z₀ := analyticAt_const.fun_add (ha.holo x₀ V hV h₀ hz z₀ hz₀)
    refine (analyticAt_fieldPot (E := RepCoords hG (SequenceAverages.N0 S) j) (O := O) (T := T) (Ac := Ac) (X := X) (Yn := Yn) (P := P) (Y' := Y') hR hκ (U₁ := x₀.U) (w := fun z => RepArgs.quadCoord (T := TT) hG (x₀.ofCoords z))
      (A := fun z => B + a (x₀.ofCoords z)) (K := fun z => K (x₀.ofCoords z)) (e₀ := z₀) a1 a2 (fun z => hskew _ (h₀.ofCoords z) (RepArgs.lieForms_ofCoords z)) (hat _ hx h1 h2 B hB)
      (fun i hi hY => by rw [hq _ h1 h2]; exact hd _ hx h1 h2 B hB i hi hY) fun i hi hY p hp => ?_).congr (Filter.Eventually.of_forall fun z => ?_)
    · have e := hm _ h1 h2
      change Quad.move (S := TT) x₀.U _ = _ at e
      rw [e]
      exact hKh x₀ V hV h₀ hz z₀ hz₀ B hB i hi hY p hp
    · exact congrArg (fun q => fieldPot O T Ac X Yn P q g (B + a (x₀.ofCoords z)) (K (x₀.ofCoords z)) Y') (hm _ (h₀.ofCoords z) (RepArgs.lieForms_ofCoords z))
  · refine ContinuousAt.continuousWithinAt (AnalyticAt.continuousAt (𝕜 := ℂ) ?_)
    refine (analyticAt_fieldPot (E := Fd N S n) (O := O) (T := T) (Ac := Ac) (X := X) (Yn := Yn) (P := P) (Y' := Y') hR hκ (U₁ := x.U) (w := fun _ : Fd N S n => RepArgs.quadCoord (T := TT) hG x)
      (A := fun B => B + a x) (K := fun _ => K x) (e₀ := B) analyticAt_const (analyticAt_id.add analyticAt_const) (fun _ => hskew x h1 h2) (hat x hx h1 h2 B hB)
      (fun i hi hY => by rw [hq x h1 h2]; exact hd x hx h1 h2 B hB i hi hY) fun i hi hY p hp => ?_).congr (Filter.Eventually.of_forall fun B' => ?_)
    · rw [hm x h1 h2]
      exact AnalyticAt.comp_of_eq (hKa x hx h1 h2 B hB i hi hY p hp) analyticAt_snd rfl
    · exact congrArg (fun q => fieldPot O T Ac X Yn P q g (B' + a x) (K x) Y') (hm x h1 h2)
  · have hB' : AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B ∈ SmallFd G R t := smallFd_adF (fun y => k5 _) hB
    have hA' : AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B + a x' = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (B + a x) := by
      rw [ha.rel x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10]
      exact funext fun μ => funext fun y => (Ad_add _ _ _).symm
    unfold argPot
    rw [fieldPot_filter, fieldPot_filter (K := K x)]
    unfold fieldPot rangedPotential
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_
    obtain ⟨hiT, hiY⟩ : i ∈ T ∧ X i ⊆ Y' := Finset.mem_filter.1 hi
    have hXY : X i ∪ (Y' \ X i) = Y' := Finset.union_sdiff_of_subset hiY
    refine congrArg (HSMul.hSMul _) (term_congr_open _ σ (Real.one_lt_exp_iff.2 hκ) fun p hp => ?_)
    have hp' := norm_extPar_lt (n := n) (Real.exp_pos κp) hp
    have hD : ∀ z, z ∈ (TT).ef ⁻¹' gset S n (X i ∪ (Y' \ X i)) ∩ walkZone O.hD F.RW → z ∈ D := fun z hz => hsub z (by rw [hXY] at hz; exact hz.1) hz.2
    have hU : ∀ μ y, y ∈ (TT).ef ⁻¹' gset S n (X i ∪ (Y' \ X i)) ∩ walkZone O.hD F.RW → y + unit _ μ ∈ (TT).ef ⁻¹' gset S n (X i ∪ (Y' \ X i)) ∩ walkZone O.hD F.RW →
        (RepArgs.quad (T := TT) x').U μ y = ((RepArgs.quad (T := TT) x).gauge u).U μ y := fun μ y h1 h2 => RepArgs.Rel.quad_U (T := TT) k10 (hD y h1) (hD _ h2)
    have hJ : ∀ μ y, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n (X i ∪ (Y' \ X i)) ∩ walkZone O.hD F.RW) μ y →
        (RepArgs.quad (T := TT) x').J μ y = ((RepArgs.quad (T := TT) x).gauge u).J μ y := fun μ y hy =>
      RepArgs.Rel.quad_J (T := TT) k10 (D' := (TT).ef ⁻¹' gset S n (X i ∪ (Y' \ X i)) ∩ walkZone O.hD F.RW) hD μ y
        fun ν hν => ⟨RetainedSmallField.plaqIn_swap (hy.2 ν hν).1, RetainedSmallField.plaqIn_swap (hy.2 ν hν).2⟩
    have hl : ∀ μ y, (B + a x) μ y ∈ G.lieC := fun μ y => (G.lieCSubmodule hG).add_mem (G.lie_subset_lieC (hB.1 μ y)) (ha.mem x hx k1 k3 μ y)
    have hrow := hR.rel x.U x'.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) (x'.A, x'.K, x'.ψ, RepArgs.second (T := TT) x') (B + a x) (X i) (Y' \ X i) u k5
      (hd x hx k1 k3 B hB i hiT hiY) hl (hat x hx k1 k3 B hB) hU
    rw [← hA'] at hrow
    have h1 : rangedField O (RepArgs.quad (T := TT) x') g (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B + a x') (X i) (Y' \ X i) (extPar p) =
        AdF1 u (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (X i) (Y' \ X i) (extPar p)) :=
      rangedField_transform_pair (hd x hx k1 k3 B hB i hiT hiY) hmM (hd x' hx' k2 k4 _ hB' i hiT hiY) hle k5 (RepArgs.vOk_quad (T := TT) hG hle k1 k3)
        (RepArgs.vOk_quad (T := TT) hG hle k2 k4) hU hJ (h16 x hx k1 k3 B hB i hiT hiY) hrow hp'
    exact (congrArg (K x' i) h1).trans (hKr x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB i hiT hiY _ hp' h1)

end Pot

end CoreLean.WilsonLoop

end
