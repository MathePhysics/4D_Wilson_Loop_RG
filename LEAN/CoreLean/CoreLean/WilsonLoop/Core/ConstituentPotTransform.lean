module

public import CoreLean.WilsonLoop.Core.ConstituentPot
public import CoreLean.LACritQuad

/-!
# The potentials of constituents at two quadruples

`prop:cauchy-potentials`(ii), (v) (Core, `BALABAN_CORE.tex`): the potential of `Y` depends on the quadruple on `Y` and on
the data of the cubes of `Y` only, and it is invariant under gauge transformations. Both are the case of a quadruple
which agrees on `Y` with the transform of another one.

* `rangedField_transform`: the form `𝓗°(s)` at such a quadruple is `Ad_u` of the form at the other one.
* `StepConstituent.withK`: a constituent with another function; `constituentPot_transform`: the potentials agree.
* `continuous_constituentPot`: the continuity in further variables of the functions `K`.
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
  {U₁ Ug U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ vg v' : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A' : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx} {p : (scaleGrid S n).Idx → ℂ}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The form at a quadruple `q'` which agrees on the cubes of `X ∪ Z`, in the zone of the walks, with the transform by `u` of a quadruple `q`** is
`Ad_u` of the form at `q` there, the data being transforms of each other on the rows of these cubes
(`prop:parameter-field`(iv), (vi)). -/
theorem rangedField_transform (h : FieldData O U₁ v₁ g A X Z) (h' : FieldData O U' v' g A' X Z)
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n (X ∪ Z) ∩ walkZone O.hD F.RW))
    (h16 : 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ c : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A' c.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) c.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A c.val))
    (hp : ∀ c, ‖p c‖ < Real.exp κp) {x : Site (SequenceAverages.N0 S)} (hx : S.ef x ∈ gset S n (X ∪ Z)) (μ : Fin 4) :
    rangedField O (Quad.move U' v') g A' X Z p μ x =
      Ad (u x) (rangedField O (Quad.move U₁ v₁) g A X Z p μ x) := by
  have hadm := h.adm
  have hadm' := h'.adm
  have hadmg := admissible_QXT_eqOn_cubes G F.ccube F.cE F.RX γ F.β hadm' hEq fun q r hq hr hs => Set.subset_inter hs (enl_subset_walkZone hq hr)
  rw [← YSigma_gcells X Z] at hadm hadm' hadmg
  have hadmu := hadmg
  rw [← hg] at hadmu
  have key : ∀ 𝔟 𝔟' : LBond (TT) → Mat, (∀ c, 𝔟 c ∈ G.lieC) → (∀ c, 𝔟' c ∈ G.lieC) →
      16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟) ≤ c₁₂ →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟') ≤ c₁₂ →
      rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟' =
        rowAd (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) u
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟) →
      (paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0 wT fT a₃ a₅
        (extendParam (S := TT) (gT Z) fun c => p (Function.invFun (gctr S n) c.1)) (Quad.move U' v')
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟')).val μ x =
      Ad (u x) ((paramField hG S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z) wH fH w0 f0 wT fT a₃ a₅
        (extendParam (S := TT) (gT Z) fun c => p (Function.invFun (gctr S n) c.1)) (Quad.move U₁ v₁)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟)).val μ x) :=
    fun 𝔟 𝔟' h𝔟 h𝔟' h𝔟s h𝔟's hrr => by
      obtain ⟨-, -, -, -, -, hcov, -⟩ := O.pf (centreYc S n mw hmw' hC (gT X)) (gT Z) h.gcells_subset U₁
        (fun c => p (Function.invFun (gctr S n) c.1)) v₁ h.lie h.skew hadm fun c => hp _
      have h1 := hcov u hu hu16 hadmu (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) 𝔟) (fun c => h𝔟 c.val) h𝔟s
      rw [← hrr, hg] at h1
      have hsplit : SplitBy (hD := O.hD) (RW := F.RW) (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z))
          ((TT).ef ⁻¹' gset S n (X ∪ Z)) := fun q _ r _ hq => Or.inl (by rwa [YSigma_gcells] at hq)
      have h2 := PFConclusions.local_zone (O.pf (centreYc S n mw hmw' hC (gT X))) h.gcells_subset (t := fun c => p (Function.invFun (gctr S n) c.1))
        (t' := fun c => p (Function.invFun (gctr S n) c.1)) hvg hskewg h'.lie h'.skew hadmg hadm' (fun c => hp _) (fun c => hp _) hsplit hEq (fun _ _ _ => rfl)
        (fun c => h𝔟' c.val) (fun c => h𝔟' c.val) h𝔟's h𝔟's rfl
      have h3 := congrFun (congrFun h2 μ) x
      refine (ite_eq_left hx).symm.trans (h3.trans ((ite_eq_left hx).trans ?_))
      exact congrFun (congrFun h1 μ) x
  have h1 := key _ _ (rowsQ_mem _) (rowsQ_mem _) h16 (h'.small' subset_rfl) (funext hrow)
  have h2 := key 0 0 (zero_mem_lieC hG) (zero_mem_lieC hG) ((mul_assoc _ _ _).trans_le (by
      have h0 : retainedTripleSetLayerNorm (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT X)) (gT Z)) (0 : LBond (TT) → Mat)) ≤ 0 :=
        (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
          show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
          rw [Pi.zero_apply, norm_zero, mul_zero]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (112 * κp)).le h0
      have h2 := h.nonneg
      linarith only [h1, h2])) (h.small_zero _)
    (funext fun c => (map_zero (AdL (u (BlockFormDirichlet.LayerBump.initialFine (TT) c.val)))).symm)
  exact (congrArg₂ (· - ·) h1 h2).trans (map_sub (AdL (u x)) _ _).symm

/-- A constituent with another function `K'`, which reads and vanishes as the first one. -/
def StepConstituent.withK (c : StepConstituent N S n) (K' : Form1 N (SequenceAverages.N0 S) → ℂ)
    (hr : ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n c.Yn → H μ x = H' μ x) → K' H = K' H')
    (hv : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n c.S₀ → H μ x = 0) → K' H = 0) :
    StepConstituent N S n := { c with K := K', reads := hr, vanishes := hv }

variable {ι : Type*} {T : Finset ι} {c : ι → StepConstituent N S n} {Y : Finset (scaleGrid S n).Idx}

/-- **The potentials of `Y` at a quadruple `q'` which agrees on `Y` with the transform by `u` of `q`**, with functions
`K'_i(Ad_u H) = K_i(H)` at the forms `H` of `q`, are those at `q` (`prop:cauchy-potentials`(ii) for `u = 1` and the same
functions, and (v)). -/
theorem constituentPot_transform (hκ : 0 < κp) {K' : ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) →
      K' i H = K' i H')
    (hv : ∀ i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K' i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ v₁ g A (c i).X (Y \ (c i).X))
    (hd' : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v' g A' (c i).X (Y \ (c i).X))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, (c i).X ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, (c i).X ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A' b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      K' i (AdF1 u (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) =
        (c i).K (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) :
    constituentPot O (Quad.move U' v') g A' T (fun i => (c i).withK (K' i) (hr i) (hv i)) Y =
      constituentPot O (Quad.move U₁ v₁) g A T c Y := by
  rw [constituentPot_filter, constituentPot_filter (c := c)]
  unfold constituentPot rangedPotential
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun σ _ => ?_
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  have hXY : (c i).X ∪ (Y \ (c i).X) = Y := Finset.union_sdiff_of_subset hiY
  refine congrArg (HSMul.hSMul _) ?_
  refine term_congr_open _ σ (Real.one_lt_exp_iff.2 hκ) fun s hs => ?_
  have hp := norm_extPar_lt (n := n) (Real.exp_pos κp) hs
  refine Eq.trans (hr i _ _ fun μ x _ => ?_) (hK i hiT hiY _ hp)
  by_cases hx : S.ef x ∈ gset S n ((c i).X ∪ (Y \ (c i).X))
  · exact rangedField_transform (hd i hiT hiY) (hd' i hiT hiY) hvg hskewg hu hu16 hg (by rw [hXY]; exact hEq.mono Set.inter_subset_left)
      (h16 i hiT hiY) (hrow i hiT hiY) hp hx μ
  · refine (rangedField_eq_zero (hd' i hiT hiY) hp hx μ).trans ?_
    show 0 = Ad (u x) (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) _ μ x)
    exact ((congrArg (Ad (u x)) (rangedField_eq_zero (hd i hiT hiY) hp hx μ)).trans (map_zero (AdL (u x)))).symm

/-- **The potentials are continuous in further variables** of the functions `K`, with bounds uniform in them
(`prop:cauchy-potentials`(ii)). -/
theorem continuous_constituentPot (hκ : 1 ≤ κp) {P : Type*} [TopologicalSpace P]
    {K : P → ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ q i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) →
      K q i H = K q i H')
    (hv : ∀ q i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K q i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ v₁ g A (c i).X (Y \ (c i).X))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ q, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (K q i) (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p))
    {Bd : ι → ℝ} (hB : ∀ i ∈ T, (c i).X ⊆ Y → ∀ q, ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      ‖K q i (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)‖ ≤ Bd i) (hBd : ∀ i ∈ T, 0 ≤ Bd i)
    (hc : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      Continuous fun q => K q i (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) :
    Continuous fun q => constituentPot O (Quad.move U₁ v₁) g A T
      (fun i => (c i).withK (K q i) (hr q i) (hv q i)) Y := by
  have e : (fun q => constituentPot O (Quad.move U₁ v₁) g A T (fun i => (c i).withK (K q i) (hr q i) (hv q i)) Y) =
      fun q => rangedPotential (g := stepGrid S hj.le) (T.filter fun i => (c i).X ⊆ Y) Finset.univ (fun i => (c i).X)
        (fun i => (c i).Yn) (fun i => (c i).Xᶜ) (fun _ _ => 12)
          (fun i => ((c i).withK (K q i) (hr q i) (hv q i)).fn O (Quad.move U₁ v₁) g A Y) Y :=
    funext fun q => constituentPot_filter _
  rw [e]
  unfold rangedPotential
  refine continuous_finsetSum _ fun i hi => continuous_finsetSum _ fun σ _ => Continuous.fun_const_smul ?_ _
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  set f : P → ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) → ℂ := fun q s =>
    K q i (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) (extPar s)) with hf
  have hfa : ∀ q s, (∀ Δ, ‖s Δ‖ < Real.exp κp) → AnalyticAt ℂ (f q) s := fun q s hs =>
    AnalyticAt.comp_of_eq (hK i hiT hiY q _ (norm_extPar_lt (Real.exp_pos _) hs))
      (analyticAt_rangedField (hd i hiT hiY) (analyticAt_extPar s) (norm_extPar_lt (Real.exp_pos _) hs)) rfl
  have hfb : ∀ q s, (∀ Δ, ‖s Δ‖ < Real.exp κp) → ‖f q s‖ ≤ Bd i := fun q s hs =>
    hB i hiT hiY q _ (norm_extPar_lt (Real.exp_pos _) hs)
  have hfc : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κp) → Continuous fun q => f q s := fun s hs =>
    hc i hiT hiY _ (norm_extPar_lt (Real.exp_pos _) hs)
  exact continuous_term_polydisc (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ)) (hBd i hiT) Finset.univ.toList σ
    hfa hfb hfc

end Lemmata

end CoreLean.WilsonLoop

end
