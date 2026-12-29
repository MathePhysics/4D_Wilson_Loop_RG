module

public import CoreLean.WilsonLoop.Core.MoveRead
public import CoreLean.WilsonLoop.Core.ArgBoundary

@[expose] public section

/-!
# The potentials of the old `𝐑`-terms at the arguments of a step

Core, `cor:layer-r-potentials` for the boundary terms of a step. The domains of the terms lie in all layers of the old sequence.

* `layerPot_filter`, `boundaryPot_filter`: the potential of `Y` contains only the terms with centres in `Y`, so that the conditions on the terms are needed for these only.
* `isArgPotential_oldRTerms`: the potentials of the old `𝐑`-terms, moved over the pair of the argument, are potentials of the arguments.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}

/-! ### The terms with centres in `Y` -/

/-- A sum over the members of `T`, whose summands need a property of the members, is the sum over a subset if the other summands vanish. -/
theorem sum_attach_of_subset {ι : Type*} {C : ι → Prop} (L : ∀ i, C i → ℂ) {T T' : Finset ι} (hT : ∀ i ∈ T, C i) (hT' : ∀ i ∈ T', C i) (h1 : T' ⊆ T)
    (h0 : ∀ i ∈ T, ∀ h, i ∉ T' → L i h = 0) : ∑ i ∈ T.attach, L i.1 (hT i.1 i.2) = ∑ i ∈ T'.attach, L i.1 (hT' i.1 i.2) := by
  obtain ⟨M, hM⟩ : ∃ M : ι → ℂ, M = fun i => if h : C i then L i h else 0 := ⟨_, rfl⟩
  have h2 : ∀ i (h : C i), L i h = M i := fun i h => by rw [hM]; exact (dite_eq_left h).symm
  have e1 : ∑ i ∈ T.attach, L i.1 (hT i.1 i.2) = ∑ i ∈ T, M i := (Finset.sum_congr rfl fun i _ => h2 i.1 (hT i.1 i.2)).trans (Finset.sum_attach T M)
  have e2 : ∑ i ∈ T'.attach, L i.1 (hT' i.1 i.2) = ∑ i ∈ T', M i := (Finset.sum_congr rfl fun i _ => h2 i.1 (hT' i.1 i.2)).trans (Finset.sum_attach T' M)
  rw [e1, e2]
  exact (Finset.sum_subset h1 fun i hi hi' => (h2 i (hT i hi)).symm.trans (h0 i hi _ hi')).symm

/-- The potential is the sum of the potentials of the terms. -/
theorem layerPot_eq_sum (q : Quad (TT) N) (g : ℝ) (A : Fd N S n) (T : Finset (FinerIdx hj.le)) (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (Y : Finset (scaleGrid S n).Idx) :
    layerPot O q g A T Φ hT Y = ∑ i ∈ T.attach, constituentPot O q g A (stepActive S n i.1.natural)
      (fun k => (layerCauchyTerm i.1 (hT i.1 i.2).1 (Φ i.1) (hT i.1 i.2).2).constituent (mem_stepSupp hj.le) k) Y := by
  unfold layerPot cauchyPot constituentPot rangedPotential
  exact Finset.sum_sigma _ _ _

/-- **Only the terms with the centre in `Y` contribute to the potential of `Y`**: the terms of the operation in all layers. -/
theorem layerPot_filter (q : Quad (TT) N) (g : ℝ) (A : Fd N S n) (T : Finset (FinerIdx hj.le)) (Φ : FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i)) (Y : Finset (scaleGrid S n).Idx) {T' : Finset (FinerIdx hj.le)} (h1 : T' ⊆ T)
    (h2 : ∀ i ∈ T, i.hat ⊆ Y → i ∈ T') : layerPot O q g A T Φ hT Y = layerPot O q g A T' Φ (fun i hi => hT i (h1 hi)) Y := by
  obtain ⟨L, hL⟩ : ∃ L : ∀ i : FinerIdx hj.le, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ i) → ℂ, L = fun i h => constituentPot O q g A (stepActive S n i.natural)
    (fun k => (layerCauchyTerm i h.1 (Φ i) h.2).constituent (mem_stepSupp hj.le) k) Y := ⟨_, rfl⟩
  have e1 : layerPot O q g A T Φ hT Y = ∑ i ∈ T.attach, L i.1 (hT i.1 i.2) := by rw [hL]; exact layerPot_eq_sum q g A T Φ hT Y
  have e2 : layerPot O q g A T' Φ (fun i hi => hT i (h1 hi)) Y = ∑ i ∈ T'.attach, L i.1 (hT i.1 (h1 i.2)) := by
    rw [hL]; exact layerPot_eq_sum q g A T' Φ (fun i hi => hT i (h1 hi)) Y
  have e3 := sum_attach_of_subset L hT (fun i hi => hT i (h1 hi)) h1 fun i hi h hi' => by
    rw [hL]; exact constituentPot_eq_zero q fun _ _ hY => hi' (h2 i hi hY)
  exact e1.trans (e3.trans e2.symm)

/-- **Only the terms with the centre in `Y` contribute to the potential of `Y`**: the boundary terms. -/
theorem boundaryPot_filter (q : Quad (TT) N) (g : ℝ) (A : Fd N S n) {ι : Type*} (T : Finset ι) (τ : ι → BoundaryTerm N S n hj.le) (Y : Finset (scaleGrid S n).Idx) :
    boundaryPot O q g A T τ Y = boundaryPot O q g A (T.filter fun i => (τ i).idx.hat ⊆ Y) τ Y := by
  have h1 : ∀ T : Finset ι, boundaryPot O q g A T τ Y =
      ∑ i ∈ T, reachPot O q g A (stepActive S n (τ i).nat) (fun k => (τ i).reachTerm.constituent (mem_stepSupp hj.le) k) Y := fun T => Finset.sum_sigma _ _ _
  rw [h1, h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · rfl
  · exact reachPot_eq_zero q fun _ _ => hi

/-! ### The old `𝐑`-terms -/

/-- The pair of the quadruple of a representative is its pair. -/
theorem quadPair_quad (x : RepArgs N (SequenceAverages.N0 S) j) : quadPair (RepArgs.quad (T := TT) x) = (x.config (PairConcrete.aC S), x.current (PairConcrete.aC S)) :=
  Prod.ext rfl (funext fun μ => funext fun y => RepArgs.quad_J (T := TT) x μ y)

variable {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g b : ℝ} {Y' : Finset (scaleGrid S n).Idx} {T : Finset (FinerIdx hj.le)}
  {α κ Bb η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The potentials of the old `𝐑`-terms in all layers are potentials of the arguments** (`cor:layer-r-potentials`): the terms `f_i` are taken at the pairs which are moved
over the pair of the argument by the form, and these pairs lie in the domains `𝔇_i` at all arguments of `𝒟` (`hm`). -/
theorem isArgPotential_oldRTerms (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D)
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
    {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} (hY' : Cubes.IsConn Y')
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (ho : ∀ i ∈ T, IsOldTerm G i.dom (𝔇 i) (f i) (ϱ i.1 * Real.exp (-(κ * i.size))))
    (hinv : ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i)) (hdom : ∀ i ∈ T, ∀ z ∈ RetainedSmallField.fineSet S i.dom, z ∈ D)
    (hm : ∀ x ∈ 𝒟, ∀ i ∈ T, x ∈ moveRead hG i.dom n F.β ts (𝔇 i)) {lay : FinerIdx hj.le → ℕ}
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      LayerSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) x.U x.A α T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i)) lay
        κ Bb η ts cζ ϱ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, i.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    {ε : Fin (n + 1) → ℝ} (hε0 : ∀ j, 0 ≤ ε j) (hε : ∀ i ∈ T, ((S.L : ℝ) ^ 3 * layerOmega S F) ^
        (n - lay i - 1) ≤ ε i.1)
    (hκ₂ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts)
    (hb : 2 ^ 39 * PolymerGrid.D7 * (1 + 3 * cζ) * (η / ts) * (∑ j ∈ T.image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * ε j * ϱ j) *
      Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => layerPot O (RepArgs.quad (T := TT) x) g (B + a x) T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y') b := by
  refine isArgPotential_layerPot (Φ := fun x i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i)) (V := fun x => x.U) (A' := fun x => x.A) hle hκ hmM hR ha hsub hat _
    hs h16 (fun x₀ W hW h₀ hz z₀ hz₀ i hi _ H hH h hh hF => ?_) (fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 i hi _ H hH h hh hF₁ hF₂ => ?_)
    (fun x hx h1 h2 B hB => ((hs x hx h1 h2 B hB).norm_layerPot_le_rate hY' hε0 hε hκ₂ hκp hη).trans hb)
  · simp only [quadPair_quad]
    exact RepArgs.analyticAt_pairFn (ho i hi) hle h₀ (hm _ (hz z₀ hz₀) i hi) hH (hF.mono_h hh.le)
  · have hcfg : ∀ μ, ∀ y ∈ bondsOf (RetainedSmallField.fineSet S i.dom) μ, (quadPair (RepArgs.quad (T := TT) x')).1 μ y =
        (quadPair (RepArgs.quad (T := TT) x)).1.gauge u μ y := fun μ y hy => RepArgs.Rel.quad_U (T := TT) k10 (hdom i hi _ hy.1) (hdom i hi _ hy.2)
    have hsec : ∀ μ y, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ y → (quadPair (RepArgs.quad (T := TT) x')).2 μ y =
        Ad (u y) ((quadPair (RepArgs.quad (T := TT) x)).2 μ y) := fun μ y hy =>
      (RepArgs.Rel.quad_J (T := TT) k10 (D' := RetainedSmallField.fineSet S i.dom) (hdom i hi) μ y
        fun ν hν => ⟨RetainedSmallField.plaqIn_swap (hy.2 ν hν).1, RetainedSmallField.plaqIn_swap (hy.2 ν hν).2⟩).trans
          (congrFun (congrFun (WalkFamilies.J_gauge (S := TT) (RepArgs.quad (T := TT) x) u) μ) y)
    rcases k7 with rfl | ⟨hq, -⟩
    · have e : AdF1 (1 : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) H = H := AdF1_one H
      rw [e]
      refine (hT i hi).2.pairMove (fun μ y hy => (hcfg μ y hy).trans ?_) (fun μ y hy => (hsec μ y hy).trans (Ad_one _)) fun _ _ _ => rfl
      show 1 * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
      rw [_root_.inv_one, one_mul, mul_one]
    · rw [quadPair_quad, quadPair_quad] at hcfg hsec ⊢
      refine (ho i hi).pairFn_gauge (hinv i hi) k1.U_mem k2.U_mem k5 (formFam_of_moveRead (ho i hi) hle k1 k3 (hm x hx i hi))
        (formFam_of_moveRead (ho i hi) hle k2 k4 (hm x' hx' i hi)) (hm x hx i hi) (hm x' hx' i hi)
        (fun μ y hy => hq.U (μ, y) (mem_bondsIn.2 ⟨hdom i hi _ hy.1, hdom i hi _ hy.2⟩)) (fun μ y hy => hq.J (μ, y) ?_) hcfg hsec hH hh hF₁ hF₂
      exact RepArgs.mem_innerBondsIn_of_isInteriorBond (WalkFamilies.isInteriorBond_mono (fun z hz => Finset.mem_coe.2 (hdom i hi z hz)) hy)

end CoreLean.WilsonLoop

end
