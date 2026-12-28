module

public import CoreLean.WilsonLoop.Core.ConstituentPotTransform

/-!
# The potentials of constituents are holomorphic in parameters

`prop:cauchy-potentials`(ii) (Core, `BALABAN_CORE.tex`): "if the forms of the quadruple, at a fixed gauge field, and the
functions `Φ_τ` depend holomorphically on a parameter […], it is holomorphic in the parameter and in `A`".

* `analyticAt_rangedField_family`: the form `𝓗°(s)` is jointly holomorphic in the parameters `s` and in a parameter of
  the forms of the quadruple and of the data `𝔟`.
* `analyticAt_constituentPot`: the potentials are holomorphic in it.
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

section Lemmata

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {X Z : Finset (scaleGrid S n).Idx} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {φ : E →L[ℂ] (Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)))}
  {A : E → Form1 N (nn (hS S) S.mT S.k n)} {w₀ : E}

/-- **The form `𝓗°(s)` is jointly holomorphic** in the parameters `s` and in a parameter `w` of the forms `v₁ + φ w` of
the quadruple and of the data (`prop:parameter-field`(iii)). -/
theorem analyticAt_rangedField_family (h : FieldData O U₁ (v₁ + φ w₀) g (A w₀) X Z)
    (hlie : ∀ w, LieCQuad G (v₁ + φ w)) (hskew : ∀ w μ ν x, (v₁ + φ w).2.1 μ ν x = -(v₁ + φ w).2.1 ν μ x)
    (hrows : AnalyticAt ℂ (fun w => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ w)) (A w))) w₀)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {W : E' → E} {P : E' → (scaleGrid S n).Idx → ℂ} {e : E'}
    (hW : AnalyticAt ℂ W e) (hWe : W e = w₀) (hP : ∀ c, AnalyticAt ℂ (fun e => P e c) e)
    (hp : ∀ c, ‖P e c‖ < Real.exp κp) :
    AnalyticAt ℂ (fun e => rangedField O (Quad.move U₁ (v₁ + φ (W e))) g (A (W e)) X Z (P e)) e := by
  subst hWe
  have hadm := h.adm
  rw [← YSigma_gcells X Z] at hadm
  set tp : E' → (gT Z) → ℂ := fun e c => P e (Function.invFun (gctr S n) c.1) with htp
  have hin : AnalyticAt ℂ tp e := analyticAt_pi_iff.2 fun c => hP _
  -- the form with the data `𝔟(e)`, for data which depend holomorphically on `e`
  have key : ∀ 𝔟 : E' → LBond (TT) → Mat,
      AnalyticAt ℂ (fun e' => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 e')) e →
        (∀ c, 𝔟 e c ∈ G.lieC) →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 e)) ≤ c₁₂ →
      AnalyticAt ℂ (fun e' => (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0 wT fT a₃ a₅
        (extendParam (S := TT) (gT Z) (tp e')) (Quad.move U₁ (v₁ + φ (W e')))
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (𝔟 e'))).val) e :=
    fun 𝔟 h𝔟a h𝔟 h𝔟s => by
      obtain ⟨-, -, hiii, -⟩ := O.pf (centreYc S n mw hmw' hC (gT X)) (gT Z) h.gcells_subset U₁ (tp e) (v₁ + φ (W e))
        h.lie h.skew hadm fun c => hp _
      set Zs := ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) with hZs
      have hr : AnalyticAt ℂ (fun e' => rowsOf Zs (𝔟 e')) e := h𝔟a
      have h1 := hiii (((gT Z) → ℂ) × E × (retainedTripleSetRows (S := TT) Zs → Mat))
        (ContinuousLinearMap.fst ℂ _ _)
        (φ.comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
        (fun w => by
          have := hlie (W e + w.2.1)
          rwa [map_add, ← add_assoc] at this)
        (fun w => by
          have := hskew (W e + w.2.1)
          rwa [map_add, ← add_assoc] at this)
        (rowsOf Zs (𝔟 e)) (fun c => h𝔟 c.val) h𝔟s
      have h2 : AnalyticAt ℂ (fun e' => (tp e' - tp e, W e' - W e, rowsOf Zs (𝔟 e') - rowsOf Zs (𝔟 e))) e :=
        (hin.sub analyticAt_const).prod ((hW.sub analyticAt_const).prod (hr.sub analyticAt_const))
      have h3 := AnalyticAt.comp_of_eq h1 h2 (by simp only [sub_self]; rfl)
      have h4 := (ContinuousLinearMap.analyticAt (Submodule.subtypeL _) _).comp h3
      refine h4.congr (Filter.Eventually.of_forall fun e' => ?_)
      have e1 : tp e + (tp e' - tp e) = tp e' := add_sub_cancel _ _
      have e2 : v₁ + φ (W e) + φ (W e' - W e) = v₁ + φ (W e') := by rw [map_sub]; abel
      have e3 : rowsOf Zs (𝔟 e) + (rowsOf Zs (𝔟 e') - rowsOf Zs (𝔟 e)) = rowsOf Zs (𝔟 e') := add_sub_cancel _ _
      show (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0 wT fT a₃ a₅
        (extendParam (S := TT) (gT Z) (tp e + (tp e' - tp e))) (Quad.move U₁ (v₁ + φ (W e) + φ (W e' - W e)))
          (rowsOf Zs (𝔟 e) + (rowsOf Zs (𝔟 e') - rowsOf Zs (𝔟 e)))).val = _
      rw [e1, e2, e3]
  exact (key (fun e' => rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ (W e'))) (A (W e')))
    (hrows.comp hW) (rowsQ_mem _) (h.small' subset_rfl)).sub
      (key (fun _ => 0) analyticAt_const (zero_mem_lieC hG) (h.small_zero _))

variable {ι : Type*} {T : Finset ι} {c : ι → StepConstituent N S n} {Y : Finset (scaleGrid S n).Idx}

/-- **The potentials are holomorphic in a parameter** of the forms of the quadruple, of `A` through the data, and of the
functions `K` (`prop:cauchy-potentials`(ii)). -/
theorem analyticAt_constituentPot (hκ : 0 < κp) {K : E → ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ w i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) →
      K w i H = K w i H')
    (hv : ∀ w i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K w i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ (v₁ + φ w₀) g (A w₀) (c i).X (Y \ (c i).X))
    (hlie : ∀ w, LieCQuad G (v₁ + φ w)) (hskew : ∀ w μ ν x, (v₁ + φ w).2.1 μ ν x = -(v₁ + φ w).2.1 ν μ x)
    (hrows : ∀ i ∈ T, (c i).X ⊆ Y → AnalyticAt ℂ (fun w => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (c i).X)) (gT (Y \ (c i).X)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ w)) (A w))) w₀)
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (fun x : E × Form1 N (SequenceAverages.N0 S) => K x.1 i x.2)
        (w₀, rangedField O (Quad.move U₁ (v₁ + φ w₀)) g (A w₀) (c i).X (Y \ (c i).X) p)) :
    AnalyticAt ℂ (fun w => constituentPot O (Quad.move U₁ (v₁ + φ w)) g (A w) T
      (fun i => (c i).withK (K w i) (hr w i) (hv w i)) Y) w₀ := by
  have e : (fun w => constituentPot O (Quad.move U₁ (v₁ + φ w)) g (A w) T
        (fun i => (c i).withK (K w i) (hr w i) (hv w i)) Y) =
      fun w => rangedPotential (g := stepGrid S hj.le) (T.filter fun i => (c i).X ⊆ Y) Finset.univ (fun i => (c i).X)
        (fun i => (c i).Yn) (fun i => (c i).Xᶜ) (fun _ _ => 12)
          (fun i => ((c i).withK (K w i) (hr w i) (hv w i)).fn O (Quad.move U₁ (v₁ + φ w)) g (A w) Y) Y :=
    funext fun w => constituentPot_filter _
  rw [e]
  unfold rangedPotential
  refine Finset.analyticAt_fun_sum _ fun i hi => Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_smul ?_
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  set f : E → ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) → ℂ := fun w s =>
    K w i (rangedField O (Quad.move U₁ (v₁ + φ w)) g (A w) (c i).X (Y \ (c i).X) (extPar s)) with hf
  have hfa : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) => f x.1 x.2) (w₀, s) := fun s hs => by
    have h1 : AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) =>
        rangedField O (Quad.move U₁ (v₁ + φ x.1)) g (A x.1) (c i).X (Y \ (c i).X) (extPar x.2)) (w₀, s) :=
      analyticAt_rangedField_family (hd i hiT hiY) hlie hskew (hrows i hiT hiY) (W := Prod.fst) (P := fun x => extPar x.2)
        analyticAt_fst rfl (fun Δ => AnalyticAt.comp_of_eq (analyticAt_extPar s Δ) analyticAt_snd rfl)
        (norm_extPar_lt (Real.exp_pos _) hs)
    exact AnalyticAt.comp_of_eq (hK i hiT hiY _ (norm_extPar_lt (Real.exp_pos _) hs)) (analyticAt_fst.prod h1) rfl
  -- a neighbourhood of `w₀` and a radius between `1` and `e^{κ₁}`
  obtain ⟨R, hR1, hRκ⟩ := exists_between (Real.one_lt_exp_iff.2 hκ)
  have hΩ : IsOpen {x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) |
      AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) => f x.1 x.2) x} := isOpen_analyticAt ℂ _
  obtain ⟨V, V', hV, -, hwV, hV', hVV⟩ := generalized_tube_lemma (isCompact_singleton (x := w₀))
    (isCompact_univ_pi fun _ : {Δ // Δ ∈ (c i).Xᶜ} => isCompact_closedBall (0 : ℂ) R) hΩ (fun x hx => by
      obtain ⟨h1, h2⟩ := Set.mem_prod.1 hx
      obtain ⟨w, s⟩ := x
      obtain rfl : w = w₀ := h1
      exact hfa s fun Δ => (mem_closedBall_zero_iff.1 (h2 Δ (Set.mem_univ _))).trans_lt hRκ)
  exact analyticAt_term_param hV hR1 _ σ (F := f) (fun x hx => hVV ⟨hx.1, hV' fun Δ _ =>
    mem_closedBall_zero_iff.2 (hx.2 Δ).le⟩) (hwV rfl)

end Lemmata

end CoreLean.WilsonLoop

end
