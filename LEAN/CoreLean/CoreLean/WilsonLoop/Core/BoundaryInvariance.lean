module

public import CoreLean.WilsonLoop.Core.BoundaryMembership
public import CoreLean.WilsonLoop.Core.BoundaryIdentity
public import CoreLean.WilsonLoop.Core.RealForms

/-!
# The invariance and the holomorphy of the potentials of the boundary terms

`prop:boundary-potentials-pairs`(ii), (v) (Core, `BALABAN_CORE.tex`).

* `reachPot_transform`, `analyticAt_reachPot`: the statements of `prop:cauchy-potentials`(ii), (v) for constituents with long links.
* `BoundarySetting.boundaryPot_transform`, `BoundarySetting.analyticAt_boundaryPot`: the same for the potentials of boundary terms.
* `boundaryTriple_gauge`, `boundaryMoveFn_gauge`: the arguments and the value of a term at the transformed data.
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

open Finset


/-- A constituent with another function, which reads and vanishes as the first one. -/
def ReachConstituent.withK (c : ReachConstituent N S n) (K' : Form1 N (SequenceAverages.N0 S) → ℂ)
    (hr : ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n c.Yn → H μ x = H' μ x) → K' H = K' H')
    (hv : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n c.S₀ → H μ x = 0) → K' H = 0) :
    ReachConstituent N S n := { c with K := K', reads := hr, vanishes := hv }

section Lemmata

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U' Ug : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' vg : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {ι : Type*} {T : Finset ι} {c : ι → ReachConstituent N S n} {Y : Finset (scaleGrid S n).Idx}

/-- **The potentials of `Y` at a quadruple `q'` which agrees on `Y` with the transform by `u` of `q`** (`constituentPot_transform` for
constituents with long links). -/
theorem reachPot_transform (hκ : 0 < κp) {K' : ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) →
      K' i H = K' i H')
    (hv : ∀ i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K' i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ v₁ g A (c i).X (Y \ (c i).X))
    (hd' : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U' v' g A₂ (c i).X (Y \ (c i).X))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, (c i).X ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, (c i).X ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT ((c i).X))) (gT (Y \ (c i).X))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      K' i (AdF1 u (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) =
        (c i).K (rangedField O (Quad.move U₁ v₁) g A (c i).X (Y \ (c i).X) p)) :
    reachPot O (Quad.move U' v') g A₂ T (fun i => (c i).withK (K' i) (hr i) (hv i)) Y =
      reachPot O (Quad.move U₁ v₁) g A T c Y := by
  rw [reachPot_filter, reachPot_filter (c := c)]
  unfold reachPot rangedPotential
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

/-- **The potentials are holomorphic in a parameter** (`analyticAt_constituentPot` for constituents with long links). -/
theorem analyticAt_reachPot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {φ : E →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))}
    {Aw : E → Form1 N (nn (hS S) S.mT S.k n)} {w₀ : E} (hκ : 0 < κp) {K : E → ι → Form1 N (SequenceAverages.N0 S) → ℂ}
    (hr : ∀ w i, ∀ H H' : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).Yn → H μ x = H' μ x) →
      K w i H = K w i H')
    (hv : ∀ w i, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, S.ef x ∈ gset S n (c i).S₀ → H μ x = 0) → K w i H = 0)
    (hd : ∀ i ∈ T, (c i).X ⊆ Y → FieldData O U₁ (v₁ + φ w₀) g (Aw w₀) (c i).X (Y \ (c i).X))
    (hlie : ∀ w, LieCQuad G (v₁ + φ w)) (hskew : ∀ w μ ν x, (v₁ + φ w).2.1 μ ν x = -(v₁ + φ w).2.1 ν μ x)
    (hrows : ∀ i ∈ T, (c i).X ⊆ Y → AnalyticAt ℂ (fun w => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (c i).X)) (gT (Y \ (c i).X)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ w)) (Aw w))) w₀)
    (hK : ∀ i ∈ T, (c i).X ⊆ Y → ∀ p : (scaleGrid S n).Idx → ℂ, (∀ Δ, ‖p Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (fun x : E × Form1 N (SequenceAverages.N0 S) => K x.1 i x.2)
        (w₀, rangedField O (Quad.move U₁ (v₁ + φ w₀)) g (Aw w₀) (c i).X (Y \ (c i).X) p)) :
    AnalyticAt ℂ (fun w => reachPot O (Quad.move U₁ (v₁ + φ w)) g (Aw w) T
      (fun i => (c i).withK (K w i) (hr w i) (hv w i)) Y) w₀ := by
  have e : (fun w => reachPot O (Quad.move U₁ (v₁ + φ w)) g (Aw w) T (fun i => (c i).withK (K w i) (hr w i) (hv w i)) Y) =
      fun w => rangedPotential (g := stepGrid S hj.le) (T.filter fun i => (c i).X ⊆ Y) (activeCubes S n) (fun i => (c i).X)
        (fun i => (c i).Yn) (fun i => (c i).Xᶜ) (fun i => (c i).P)
          (fun i => ((c i).withK (K w i) (hr w i) (hv w i)).fn O (Quad.move U₁ (v₁ + φ w)) g (Aw w) Y) Y :=
    funext fun w => reachPot_filter _
  rw [e]
  unfold rangedPotential
  refine Finset.analyticAt_fun_sum _ fun i hi => Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_smul ?_
  obtain ⟨hiT, hiY⟩ : i ∈ T ∧ (c i).X ⊆ Y := Finset.mem_filter.1 hi
  set f : E → ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) → ℂ := fun w s =>
    K w i (rangedField O (Quad.move U₁ (v₁ + φ w)) g (Aw w) (c i).X (Y \ (c i).X) (extPar s)) with hf
  have hfa : ∀ s, (∀ Δ, ‖s Δ‖ < Real.exp κp) →
      AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) => f x.1 x.2) (w₀, s) := fun s hs => by
    have h1 : AnalyticAt ℂ (fun x : E × ({Δ // Δ ∈ (c i).Xᶜ} → ℂ) =>
        rangedField O (Quad.move U₁ (v₁ + φ x.1)) g (Aw x.1) (c i).X (Y \ (c i).X) (extPar x.2)) (w₀, s) :=
      analyticAt_rangedField_family (hd i hiT hiY) hlie hskew (hrows i hiT hiY) (W := Prod.fst) (P := fun x => extPar x.2)
        analyticAt_fst rfl (fun Δ => AnalyticAt.comp_of_eq (analyticAt_extPar s Δ) analyticAt_snd rfl)
        (norm_extPar_lt (Real.exp_pos _) hs)
    exact AnalyticAt.comp_of_eq (hK i hiT hiY _ (norm_extPar_lt (Real.exp_pos _) hs)) (analyticAt_fst.prod h1) rfl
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

/-! ### The boundary terms -/

/-- A boundary term with another function, which reads the form where the first one does. -/
def BoundaryTerm.withΦ {hn : n ≤ S.k} (τ : BoundaryTerm N S n hn) (Φ' : Form1 N (SequenceAverages.N0 S) → ℂ)
    (hr : FormReads τ.dom Φ') : BoundaryTerm N S n hn := { τ with Φ := Φ', reads := hr }

namespace BoundarySetting

variable {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)]
  {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U' Ug : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v' vg : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A A₂ : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} {α Bb : ℝ}
  {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ} {Y : Finset (scaleGrid S n).Idx}

/-- **`prop:boundary-potentials-pairs`(ii), (v)**: the potentials at a quadruple `q'` which agrees on `Y` with the transform by `u`
of `q`, with terms `Φ'_i(Ad_u𝐇) = Φ_i(𝐇)` at the forms of the family, are those at `q`. For `u = 1` and the same terms this is the
locality. -/
theorem boundaryPot_transform (h : BoundarySetting O U₁ v₁ g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Y) (hκ : 0 < κp)
    {Φ' : ι → Form1 N (SequenceAverages.N0 S) → ℂ} (hr : ∀ i, FormReads (τ i).dom (Φ' i))
    (hd' : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → FieldData O U' v' g A₂ (τ i).idx.hat (Y \ (τ i).idx.hat))
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U₁ v₁).gauge u = Quad.move Ug vg)
    (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' gset S n Y))
    (h16 : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂)
    (hrow : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → ∀ b : retainedTripleSetRows (S := TT)
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat))),
      rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') A₂ b.val =
        Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val))
    (hΦ : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S (τ i).dom n V F.β h H → FieldBounds S (τ i).inner n V F.β (h * nearFactor S n F d₀) H →
        Φ' i (AdF1 u H) = (τ i).Φ H) :
    boundaryPot O (Quad.move U' v') g A₂ T (fun i => (τ i).withΦ (Φ' i) (hr i)) Y =
      boundaryPot O (Quad.move U₁ v₁) g A T τ Y := by
  set c : (Σ _ : ι, Fin 4 → Fin (StepCubes.stepQ S n)) → ReachConstituent N S n := fun x =>
    (τ x.1).reachTerm.constituent (mem_stepSupp hj.le) x.2 with hcdef
  set c' : (Σ _ : ι, Fin 4 → Fin (StepCubes.stepQ S n)) → ReachConstituent N S n := fun x =>
    ((τ x.1).withΦ (Φ' x.1) (hr x.1)).reachTerm.constituent (mem_stepSupp hj.le) x.2 with hcdef'
  refine reachPot_transform (c := c) (T := T.sigma fun i => stepActive S n (τ i).nat) (Y := Y) hκ
    (K' := fun x => (c' x).K) (fun x => (c' x).reads) (fun x => (c' x).vanishes)
    (fun x hx hX => h.data x.1 (Finset.mem_sigma.1 hx).1 hX) (fun x hx hX => hd' x.1 (Finset.mem_sigma.1 hx).1 hX) hvg hskewg hu hu16
    hg hEq (fun x hx hX => h16 x.1 (Finset.mem_sigma.1 hx).1 hX) (fun x hx hX => hrow x.1 (Finset.mem_sigma.1 hx).1 hX)
    fun x hx hX p hp => ?_
  obtain ⟨i, k⟩ := x
  have hi : i ∈ T := (Finset.mem_sigma.1 hx).1
  have hb := h.fieldBounds hi hX hp
  have hbi := h.fieldBounds_inner hi hX hp
  have hR := rangedField_mem_lieC O (Quad.move U₁ v₁) g A (τ i).idx.hat (Y \ (τ i).idx.hat) p
  obtain ⟨hw0, hw1⟩ := h.weight_mem i
  set ε := ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (τ i).lay - 1) *
    (if near i then nearFactor S n F d₀ else 1) with hε
  have hη : 0 < η * ε := mul_pos h.η_pos hw0
  have hlt : η * ε < ts := (mul_le_of_le_one_right h.η_pos.le hw1).trans_lt h.η_lt
  have hE := h.nearFactor_mem.1
  refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun t ht => ?_
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  have hc0 := h.cζ_nonneg
  have hr0 : 0 < (ts - η * ε) / ((1 + 3 * cζ) * (η * ε)) := div_pos (sub_pos.2 hlt) (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with σ hσ
  have hσ' := mem_ball_zero_iff.1 hσ
  rw [lt_div_iff₀ (by positivity)] at hσ'
  refine hΦ i hi hX _ (FieldFam.scaleForm_mem hR hG _) (1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) (by linarith only [hσ']) ?_ ?_
  · rw [FieldFam.scaleForm_eq]
    exact (hb.smul ht1).add ((hb.zeta hj.le h.V_mem h.β_le hc0 (h.zeta k _)).smul le_rfl)
  · rw [FieldFam.scaleForm_eq]
    exact ((hbi.smul ht1).add ((hbi.zeta hj.le h.V_mem h.β_le hc0 (h.zeta k _)).smul le_rfl)).mono_h (le_of_eq (by ring))

/-- **The potentials are holomorphic in a parameter** `w` of the quadruple, the data, and the terms; the boundary field and the
rotation are such parameters (`prop:boundary-potentials-pairs`(ii), (v)). -/
theorem analyticAt_boundaryPot {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {φ : E →L[ℂ] (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))}
    {Aw : E → Form1 N (nn (hS S) S.mT S.k n)} {w₀ : E}
    (h : BoundarySetting O U₁ (v₁ + φ w₀) g (Aw w₀) V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Y) (hκ : 0 < κp)
    {Φw : E → ι → Form1 N (SequenceAverages.N0 S) → ℂ} (hr : ∀ w i, FormReads (τ i).dom (Φw w i))
    (hlie : ∀ w, LieCQuad G (v₁ + φ w)) (hskew : ∀ w μ ν x, (v₁ + φ w).2.1 μ ν x = -(v₁ + φ w).2.1 ν μ x)
    (hrows : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → AnalyticAt ℂ (fun w => rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y \ (τ i).idx.hat)))
      (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ (v₁ + φ w)) (Aw w))) w₀)
    (hΦ : ∀ i ∈ T, (τ i).idx.hat ⊆ Y → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν x, H ν x ∈ G.lieC) → ∀ h < ts,
      FieldBounds S (τ i).dom n V F.β h H → FieldBounds S (τ i).inner n V F.β (h * nearFactor S n F d₀) H →
        AnalyticAt ℂ (fun x : E × Form1 N (SequenceAverages.N0 S) => Φw x.1 i x.2) (w₀, H)) :
    AnalyticAt ℂ (fun w => boundaryPot O (Quad.move U₁ (v₁ + φ w)) g (Aw w) T (fun i => (τ i).withΦ (Φw w i) (hr w i)) Y) w₀ := by
  set c : E → (Σ _ : ι, Fin 4 → Fin (StepCubes.stepQ S n)) → ReachConstituent N S n := fun w x =>
    ((τ x.1).withΦ (Φw w x.1) (hr w x.1)).reachTerm.constituent (mem_stepSupp hj.le) x.2 with hcdef
  refine analyticAt_reachPot (c := c w₀) (T := T.sigma fun i => stepActive S n (τ i).nat) (Y := Y) hκ
    (K := fun w x => (c w x).K) (fun w x => (c w x).reads) (fun w x => (c w x).vanishes)
    (fun x hx hX => h.data x.1 (Finset.mem_sigma.1 hx).1 hX) hlie hskew
    (fun x hx hX => hrows x.1 (Finset.mem_sigma.1 hx).1 hX) fun x hx hX p hp => ?_
  obtain ⟨i, k⟩ := x
  have hi : i ∈ T := (Finset.mem_sigma.1 hx).1
  refine analyticAt_cauchyConstituent_joint (Φ := fun w => Φw w i) (StepCubes.stepZeta S n k) fun t ht => ?_
  have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  exact hΦ i hi hX _ (fun ν x => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g _ _ _ p ν x)) _
    (by rw [one_mul]; exact (mul_le_of_le_one_right h.η_pos.le (h.weight_mem i).2).trans_lt h.η_lt)
    ((h.fieldBounds hi hX hp).smul ht1) (((h.fieldBounds_inner hi hX hp).smul ht1).mono_h (le_of_eq (by ring)))

end BoundarySetting

end CoreLean.WilsonLoop

end
