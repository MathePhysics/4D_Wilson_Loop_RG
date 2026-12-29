module

public import CoreLean.WilsonLoop.Core.RangedArgPotential

@[expose] public section

/-!
# The potentials of the terms of the operation as functions of the arguments

Core, `prop:r-potentials-pairs`, for the boundary terms of a step: the potentials of the old `𝐑`-terms at the quadruple of a representative, with the field `B + a(x)`.

* `RepArgs.Rel.realPair`: the transform of a real pair is real.
* `isArgPotential_layerPot`: the potentials of terms `Φ_i(x; 𝐇)` in all layers which depend on the arguments.
* `isArgPotential_pairPot`: the terms `f_i` of the pairs, moved by the form.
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

omit [NeZero N] in
/-- **The transform of a real pair is real.** -/
theorem RepArgs.Rel.realPair {n : ℕ} [NeZero n] {a : ℂ} {Y D : Finset (Site n)} {Rb : Fin j → Set (Fin 4 × Site n)} {u s : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {x x' : RepArgs N n j} (h : x.Rel a Y D Rb u s x') (hu : ∀ y, u y ∈ G.carrier) (hs : ∀ y, s y ∈ G.carrier) (hx : x.RealPair G a Y D Rb) :
    x'.RealPair G a Y D Rb where
  U b hb := by
    rw [h.U b hb]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hx.U b hb)) (G.carrier.inv_mem (hu _))
  J b hb := by rw [h.J b hb]; exact G.Ad_mem_lie (hu _) (hx.J b hb)
  r z hz := by rw [h.r z hz]; exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hx.r z hz)) (hs _)
  h i μ z hz := by rw [h.h i μ z hz]; exact G.Ad_mem_lie (hu _) (hx.h i μ z hz)

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g b : ℝ} {Y' : Finset (scaleGrid S n).Idx} {T : Finset (FinerIdx hj.le)}
  {V : RepArgs N (SequenceAverages.N0 S) j → Config N (SequenceAverages.N0 S)} {A' : RepArgs N (SequenceAverages.N0 S) j → Form1 N (SequenceAverages.N0 S)}
  {α κ Bb η ts cζ : ℝ} {ϱ : Fin (n + 1) → ℝ}

/-- **The potentials of terms in all layers are potentials of the arguments.** The terms `Φ_i(x; 𝐇)` are holomorphic in the arguments and in the form (`hΦh`), and
`Φ_i(x'; Ad_u𝐇) = Φ_i(x; 𝐇)` for representatives of related pairs (`hΦr`). -/
theorem isArgPotential_layerPot (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D)
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {Φ : RepArgs N (SequenceAverages.N0 S) j → FinerIdx hj.le → Form1 N (SequenceAverages.N0 S) → ℂ} (hT : ∀ x, ∀ i ∈ T, Cubes.IsConn i.2 ∧ FormReads i.dom (Φ x i))
    {lay : FinerIdx hj.le → ℕ}
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      LayerSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) (V x) (A' x) α T (Φ x) lay κ Bb η ts cζ ϱ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, i.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    (hΦh : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (W : Set (RepCoords hG (SequenceAverages.N0 S) j)), IsOpen W → x₀.IsBase G → (∀ z ∈ W, x₀.ofCoords z ∈ 𝒟) →
      ∀ z₀ ∈ W, ∀ i ∈ T, i.hat ⊆ Y' → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ h < ts,
        FieldBounds S i.dom n (V (x₀.ofCoords z₀)) F.β h H →
          AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => Φ (x₀.ofCoords q.1) i q.2) (z₀, H))
    (hΦr : ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
      ∀ u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
        (u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, fl i μ y ∈ G.lie) →
          (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (fl i μ y) = fl i μ y) → (∀ y ∈ An, s y = 1) → x.Rel (PairConcrete.aC S) Y D Rb u s x' →
            ∀ i ∈ T, i.hat ⊆ Y' → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ h < ts,
              FieldBounds S i.dom n (V x) F.β h H → FieldBounds S i.dom n (V x') F.β h (AdF1 u H) → Φ x' i (AdF1 u H) = Φ x i H)
    (hb : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ‖layerPot O (RepArgs.quad (T := TT) x) g (B + a x) T (Φ x) (hT x) Y'‖ ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => layerPot O (RepArgs.quad (T := TT) x) g (B + a x) T (Φ x) (hT x) Y') b := by
  refine isArgPotential_argPot (O := O) (T := T.attach.sigma fun i => stepActive S n i.1.natural) (Ac := Finset.univ) (X := fun c => c.1.1.hat) (Yn := fun c => c.1.1.natural)
    (P := fun _ _ => 12) (K := fun x c => cauchyConstituent (Φ x c.1.1) (StepCubes.stepZeta S n c.2)) (Y' := Y') hle hκ hmM hR ha hsub hat
    (fun x hx h1 h2 B hB c _ hY => (hs x hx h1 h2 B hB).data c.1.1 c.1.2 hY) (fun x hx h1 h2 B hB c _ hY => h16 x hx h1 h2 B hB c.1.1 c.1.2 hY)
    (fun x₀ W hW h₀ hz z₀ hz₀ B hB c _ hY p hp => ?_) (fun x hx h1 h2 B hB c _ hY p hp => ?_) (fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB c _ hY p hp hfull => ?_) hb
  · have hs' := hs _ (hz z₀ hz₀) (h₀.ofCoords z₀) (RepArgs.lieForms_ofCoords z₀) B hB
    refine analyticAt_cauchyConstituent_joint (Φ := fun z => Φ (x₀.ofCoords z) c.1.1) (StepCubes.stepZeta S n c.2) fun r hr => ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
    exact hΦh x₀ W hW h₀ hz z₀ hz₀ c.1.1 c.1.2 hY _ (fun ν y => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g _ _ _ p ν y)) _
      (by rw [one_mul]; exact hs'.lt_ts _) ((hs'.fieldBounds c.1.2 hY hp).smul hr1)
  · exact analyticAt_cauchyConstituent _ fun r hr => (hs x hx h1 h2 B hB).analyticAt c.1.2 hY hp hr
  · obtain ⟨⟨i, hi⟩, k⟩ := c
    have h := hs x hx k1 k3 B hB
    have h' := hs x' hx' k2 k4 _ (smallFd_adF (u := u ∘ SFCov.ups (hS S) S.mT S.k n) (fun y => k5 _) hB)
    have hb₁ := h.fieldBounds hi hY hp
    have hb₂ := h'.fieldBounds hi hY hp
    change FieldBounds S i.dom n (V x') F.β _ (rangedField O (RepArgs.quad (T := TT) x') g _ i.hat (Y' \ i.hat) p) at hb₂
    rw [hfull] at hb₂
    have hH := rangedField_mem_lieC O (RepArgs.quad (T := TT) x) g (B + a x) i.hat (Y' \ i.hat) p
    have hη : 0 < η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1) :=
        mul_pos h.η_pos (h.factor_mem _).1
    have hlt := h.lt_ts (n - lay i - 1)
    refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun r hr => ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr.1]; exact hr.2
    have hc0 := h.cζ_nonneg
    have hr0 : 0 < (ts - η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1)) /
        ((1 + 3 * cζ) * (η * ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - lay i - 1))) :=
            div_pos (sub_pos.2 hlt) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with τ hτ
    obtain ⟨s₁, h1, h2⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hj.le h.V_mem h.β_le hη hc0 hb₁ (h.zeta k i.dom) hr1 (mem_ball_zero_iff.1 hτ)
    obtain ⟨s₂, h1', h2'⟩ := FieldFam.fieldBounds_scaleForm (ts := ts) hj.le h'.V_mem h.β_le hη hc0 hb₂ (h.zeta k i.dom) hr1 (mem_ball_zero_iff.1 hτ)
    rw [← AdF1_scaleForm] at h2'
    exact hΦr x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 i hi hY _ (FieldFam.scaleForm_mem hH hG _) (max s₁ s₂) (max_lt h1 h1') (h2.mono_h (le_max_left _ _))
      (h2'.mono_h (le_max_right _ _))

/-- **The potentials of the old `𝐑`-terms are potentials of the arguments** (`prop:r-potentials-pairs`): the terms `f_i` of the pairs are taken at the pair of the
representative, moved by the form. At real pairs the terms are invariant (`hinv`), and their base forms are real (`hreal`). -/
theorem isArgPotential_pairPot (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D)
    (hdom : ∀ i ∈ T, i.hat ⊆ Y' → ∀ z ∈ RetainedSmallField.fineSet S i.dom, z ∈ D) (hY' : Cubes.IsConn Y') (ht : 0 < t)
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i))
    {P : RepArgs N (SequenceAverages.N0 S) j → FinerIdx hj.le → BaseForms N S} {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))} {m : MoveNums}
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      PairPotSetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) (V x) (A' x) α T (P x) 𝔇 f m κ Bb η cζ ϱ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, i.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y' \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    (hterms : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ i ∈ T, ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ h < m.ts,
      FieldBounds S i.dom n (V x) F.β h H → AnalyticAt ℂ (fun p : QuadCoord hG (S := TT) × Form1 N (SequenceAverages.N0 S) =>
        pairFn hG (quadPair (WalkFamilies.pt hG x.U p.1)) (f i) p.2) (RepArgs.quadCoord (T := TT) hG x, H))
    (hreal : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → x.RealPair G (PairConcrete.aC S) Y D Rb → ∀ i ∈ T, (P x i).IsReal G)
    (hinv : ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i)) (hκ₂ : 5 * (kappaC + 6) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ m.ts)
    (hb : createdConst S m η cζ (∑ j ∈ T.image Sigma.fst, ϱ j) * Real.exp (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => layerPot O (RepArgs.quad (T := TT) x) g (B + a x) T (fun i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i))
      (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y') b := by
  refine isArgPotential_layerPot (Φ := fun x i => pairFn hG (quadPair (RepArgs.quad (T := TT) x)) (f i)) hle hκ hmM hR ha hsub hat _
    (fun x hx h1 h2 B hB => (hs x hx h1 h2 B hB).layerSetting) h16 (fun x₀ W hW h₀ hz z₀ hz₀ i hi hY H hH h hh hF => ?_)
    (fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 i hi hY H hH h hh hF₁ hF₂ => ?_) (fun x hx h1 h2 B hB => ?_)
  · have a0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => RepArgs.quadCoord (T := TT) hG (x₀.ofCoords z)) z₀ := RepArgs.analyticAt_quadCoord (T := TT) z₀
    have a1 : AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => (RepArgs.quadCoord (T := TT) hG (x₀.ofCoords q.1), q.2)) (z₀, H) :=
      (AnalyticAt.comp_of_eq a0 analyticAt_fst rfl).prod analyticAt_snd
    refine (AnalyticAt.comp_of_eq (hterms _ (hz z₀ hz₀) (h₀.ofCoords z₀) (RepArgs.lieForms_ofCoords z₀) i hi H hH h hh hF) a1 rfl).congr (Filter.Eventually.of_forall fun q => ?_)
    exact congrArg (fun q' => pairFn hG (quadPair q') (f i) q.2) (RepArgs.pt_quadCoord (T := TT) hG hle (h₀.ofCoords q.1) (RepArgs.lieForms_ofCoords q.1))
  · have hcfg : ∀ μ, ∀ y ∈ bondsOf (RetainedSmallField.fineSet S i.dom) μ, (quadPair (RepArgs.quad (T := TT) x')).1 μ y =
        (quadPair (RepArgs.quad (T := TT) x)).1.gauge u μ y := fun μ y hy => RepArgs.Rel.quad_U (T := TT) k10 (hdom i hi hY _ hy.1) (hdom i hi hY _ hy.2)
    have hsec : ∀ μ y, IsInteriorBond S (RetainedSmallField.fineSet S i.dom) μ y → (quadPair (RepArgs.quad (T := TT) x')).2 μ y =
        Ad (u y) ((quadPair (RepArgs.quad (T := TT) x)).2 μ y) := fun μ y hy =>
      (RepArgs.Rel.quad_J (T := TT) k10 (D' := RetainedSmallField.fineSet S i.dom) (hdom i hi hY) μ y
        fun ν hν => ⟨RetainedSmallField.plaqIn_swap (hy.2 ν hν).1, RetainedSmallField.plaqIn_swap (hy.2 ν hν).2⟩).trans
          (congrFun (congrFun (WalkFamilies.J_gauge (S := TT) (RepArgs.quad (T := TT) x) u) μ) y)
    rcases k7 with rfl | ⟨hq, -⟩
    · have e : AdF1 (1 : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) H = H := AdF1_one H
      rw [e]
      refine (hT i hi).2.pairMove (fun μ y hy => (hcfg μ y hy).trans ?_) (fun μ y hy => (hsec μ y hy).trans (Ad_one _)) fun _ _ _ => rfl
      show 1 * _ * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = _
      rw [_root_.inv_one, one_mul, mul_one]
    · have hB : (0 : Fd N S n) ∈ SmallFd G R t := ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl, fun _ _ => by simpa using ht⟩
      have s1 := hs x hx k1 k3 0 hB
      have s2 := hs x' hx' k2 k4 0 hB
      exact (s1.term i hi).pairFn_gauge (s2.term i hi) (hreal x hx k1 k3 hq i hi) (hreal x' hx' k2 k4 (k10.realPair k5 k6 hq) i hi) s1.V_mem s2.V_mem k5 (hinv i hi)
        hcfg hsec hH hh hF₁ hF₂
  · exact ((hs x hx h1 h2 B hB).norm_pairPot_le_rate hY' hκ₂ hκp hη).trans hb

end CoreLean.WilsonLoop

end
