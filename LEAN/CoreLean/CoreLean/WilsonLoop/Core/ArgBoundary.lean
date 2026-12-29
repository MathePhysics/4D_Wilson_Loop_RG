module

public import CoreLean.WilsonLoop.Core.ArgLayer

@[expose] public section

/-!
# The potentials of the boundary terms as functions of the arguments

Core, `prop:boundary-potentials-pairs`, for the boundary terms of a step: the potentials `𝐕_𝐁(Y; q, A)` of the earlier boundary and relic terms at the quadruple of a
representative, with the field `B + a(x)`. The functions `Φ_τ(x; 𝐇)` of the terms depend on the arguments through the pair, the rotation, and the boundary field.

* `isArgPotential_boundaryPot`: the potentials.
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

variable {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))} {An : Finset (Site (SequenceAverages.N0 S))}
  {fl : ScaleForms N (SequenceAverages.N0 S)} {𝒟 : Set (RepArgs N (SequenceAverages.N0 S) j)} {a : RepArgs N (SequenceAverages.N0 S) j → Fd N S n}
  {R : Set (Bd S n)} {t t' g b : ℝ} {Y' : Finset (scaleGrid S n).Idx}
  {V : RepArgs N (SequenceAverages.N0 S) j → Config N (SequenceAverages.N0 S)} {A' : RepArgs N (SequenceAverages.N0 S) j → Form1 N (SequenceAverages.N0 S)}
  {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {α κ B₀ Bb η ts cζ : ℝ}

/-- **The potentials of the boundary terms are potentials of the arguments.** The functions `Φ_i(x; 𝐇)` are holomorphic in the arguments and in the form (`hΦh`), and
`Φ_i(x'; Ad_u𝐇) = Φ_i(x; 𝐇)` for representatives of related pairs (`hΦr`), at the forms with numbers less than `t_*` which are small on the inner sets. -/
theorem isArgPotential_boundaryPot (hle : G.carrier ≤ G.complexified) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hR : IsRowsMap O g t') (ha : IsFieldArg hG Y D Rb An fl 𝒟 a)
    (hsub : ∀ z, S.ef z ∈ gset S n Y' → z ∈ walkZone O.hD F.RW → z ∈ D) (hY' : Cubes.IsConn Y')
    (hat : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ μ y, ‖(B + a x) μ y‖ < t')
    {Φ : RepArgs N (SequenceAverages.N0 S) j → ι → Form1 N (SequenceAverages.N0 S) → ℂ} (hr : ∀ x i, FormReads (τ i).dom (Φ x i))
    (hs : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t,
      BoundarySetting O x.U (x.A, x.K, x.ψ, RepArgs.second (T := TT) x) g (B + a x) (V x) (A' x) α T (fun i => (τ i).withΦ (Φ x i) (hr x i)) near w d₀ Nc κ B₀ Bb η ts cζ Y')
    (h16 : ∀ x ∈ 𝒟, x.IsBase G → x.LieForms G → ∀ B ∈ SmallFd G R t, ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y' \ (τ i).idx.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT (τ i).idx.hat)) (gT (Y' \ (τ i).idx.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (RepArgs.quad (T := TT) x) (B + a x))) ≤ c₁₂)
    (hΦh : ∀ (x₀ : RepArgs N (SequenceAverages.N0 S) j) (W : Set (RepCoords hG (SequenceAverages.N0 S) j)), IsOpen W → x₀.IsBase G → (∀ z ∈ W, x₀.ofCoords z ∈ 𝒟) →
      ∀ z₀ ∈ W, ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ h < ts,
        FieldBounds S (τ i).dom n (V (x₀.ofCoords z₀)) F.β h H → FieldBounds S (τ i).inner n (V (x₀.ofCoords z₀)) F.β (h * nearFactor S n F d₀) H →
          AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => Φ (x₀.ofCoords q.1) i q.2) (z₀, H))
    (hΦr : ∀ x ∈ 𝒟, ∀ x' ∈ 𝒟, x.IsBase G → x'.IsBase G → x.LieForms G → x'.LieForms G →
      ∀ u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ y, u y ∈ G.carrier) → (∀ y, s y ∈ G.carrier) →
        (u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, fl i μ y ∈ G.lie) →
          (∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (fl i μ y) = fl i μ y) → (∀ y ∈ An, s y = 1) → x.Rel (PairConcrete.aC S) Y D Rb u s x' →
            ∀ i ∈ T, (τ i).idx.hat ⊆ Y' → ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ h < ts,
              FieldBounds S (τ i).dom n (V x) F.β h H → FieldBounds S (τ i).inner n (V x) F.β (h * nearFactor S n F d₀) H →
              FieldBounds S (τ i).dom n (V x') F.β h (AdF1 u H) → FieldBounds S (τ i).inner n (V x') F.β (h * nearFactor S n F d₀) (AdF1 u H) →
                Φ x' i (AdF1 u H) = Φ x i H)
    (hκ₂ : 5 * (kappaC + 7) ≤ κ) (hκp : 2 ^ 10 * κ ≤ κp) (hη : 2 * η ≤ ts)
    (hb : 2 ^ 27 * (1 + 3 * cζ) * (η / ts) * (nearFactor S n F d₀ * ∑ i : Fin (n + 1), (S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
      ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀) * Real.exp
          (-(4 / 5 * κ * linearSize S n (gset S n Y'))) ≤ b) :
    IsArgPotential hG Y D Rb An fl 𝒟 R t (fun x B => boundaryPot O (RepArgs.quad (T := TT) x) g (B + a x) T (fun i => (τ i).withΦ (Φ x i) (hr x i)) Y') b := by
  refine isArgPotential_argPot (O := O) (T := T.sigma fun i => stepActive S n (τ i).nat) (Ac := activeCubes S n) (X := fun c => (τ c.1).idx.hat) (Yn := fun c => (τ c.1).nat)
    (P := fun c => (τ c.1).P) (K := fun x c => cauchyConstituent (Φ x c.1) (StepCubes.stepZeta S n c.2)) (Y' := Y') hle hκ hmM hR ha hsub hat
    (fun x hx h1 h2 B hB c hc hY => (hs x hx h1 h2 B hB).data c.1 (Finset.mem_sigma.1 hc).1 hY) (fun x hx h1 h2 B hB c hc hY => h16 x hx h1 h2 B hB c.1 (Finset.mem_sigma.1 hc).1 hY)
    (fun x₀ W hW h₀ hz z₀ hz₀ B hB c hc hY p hp => ?_) (fun x hx h1 h2 B hB c hc hY p hp => ?_)
    (fun x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 B hB c hc hY p hp hfull => ?_)
    fun x hx h1 h2 B hB => ((hs x hx h1 h2 B hB).norm_boundaryPot_le_rate hY' hκ₂ hκp hη).trans hb
  · have hi := (Finset.mem_sigma.1 hc).1
    have hs' := hs _ (hz z₀ hz₀) (h₀.ofCoords z₀) (RepArgs.lieForms_ofCoords z₀) B hB
    refine analyticAt_cauchyConstituent_joint (Φ := fun z => Φ (x₀.ofCoords z) c.1) (StepCubes.stepZeta S n c.2) fun r hr' => ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr'.1]; exact hr'.2
    exact hΦh x₀ W hW h₀ hz z₀ hz₀ c.1 hi hY _ (fun ν y => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g _ _ _ p ν y)) _
      (by rw [one_mul]; exact (mul_le_of_le_one_right hs'.η_pos.le (hs'.weight_mem c.1).2).trans_lt hs'.η_lt)
      ((hs'.fieldBounds hi hY hp).smul hr1) (((hs'.fieldBounds_inner hi hY hp).smul hr1).mono_h (le_of_eq (by ring)))
  · have hi := (Finset.mem_sigma.1 hc).1
    have hs' := hs x hx h1 h2 B hB
    refine analyticAt_cauchyConstituent _ fun r hr' => ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr'.1]; exact hr'.2
    exact (hs'.term c.1 hi).holo _ (fun ν y => (G.lieCSubmodule hG).smul_mem _ (rangedField_mem_lieC O _ g _ _ _ p ν y)) _
      (by rw [one_mul]; exact (mul_le_of_le_one_right hs'.η_pos.le (hs'.weight_mem c.1).2).trans_lt hs'.η_lt)
      ((hs'.fieldBounds hi hY hp).smul hr1) (((hs'.fieldBounds_inner hi hY hp).smul hr1).mono_h (le_of_eq (by ring)))
  · obtain ⟨i, k⟩ := c
    have hi : i ∈ T := (Finset.mem_sigma.1 hc).1
    have h := hs x hx k1 k3 B hB
    have h' := hs x' hx' k2 k4 _ (smallFd_adF (u := u ∘ SFCov.ups (hS S) S.mT S.k n) (fun y => k5 _) hB)
    obtain ⟨hw0, hw1⟩ := h.weight_mem i
    have hb₁ := h.fieldBounds hi hY hp
    have hbi₁ := h.fieldBounds_inner hi hY hp
    have hb₂ := h'.fieldBounds hi hY hp
    have hbi₂ := h'.fieldBounds_inner hi hY hp
    have e₂ : rangedField O (Quad.move (S := TT) x'.U (x'.A, x'.K, x'.ψ, RepArgs.second (T := TT) x')) g (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B + a x')
        (τ i).idx.hat (Y' \ (τ i).idx.hat) p = AdF1 u (rangedField O (RepArgs.quad (T := TT) x) g (B + a x) (τ i).idx.hat (Y' \ (τ i).idx.hat) p) := hfull
    have hH := rangedField_mem_lieC O (RepArgs.quad (T := TT) x) g (B + a x) (τ i).idx.hat (Y' \ (τ i).idx.hat) p
    set ε := ((S.L : ℝ) ^ 3 * layerOmega S F) ^ (n - (τ i).lay - 1) * (if near i then nearFactor S n
        F d₀ else 1) with hε
    change FieldBounds S (τ i).dom n (V x') F.β (η * ε) (rangedField O (Quad.move (S := TT) x'.U (x'.A, x'.K, x'.ψ, RepArgs.second (T := TT) x')) g _
      (τ i).idx.hat (Y' \ (τ i).idx.hat) p) at hb₂
    change FieldBounds S (τ i).inner n (V x') F.β (η * ε * nearFactor S n F d₀) (rangedField O (Quad.move (S := TT) x'.U (x'.A, x'.K, x'.ψ, RepArgs.second (T := TT) x')) g _
      (τ i).idx.hat (Y' \ (τ i).idx.hat) p) at hbi₂
    rw [e₂] at hb₂ hbi₂
    have hη' : 0 < η * ε := mul_pos h.η_pos hw0
    have hlt : η * ε < ts := (mul_le_of_le_one_right h.η_pos.le hw1).trans_lt h.η_lt
    refine cauchyConstituent_transform (StepCubes.stepZeta S n k) (AdF1 u) (AdF1_scaleForm u) fun r hr' => ?_
    have hr1 : ‖((r : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg hr'.1]; exact hr'.2
    have hc0 := h.cζ_nonneg
    have hr0 : 0 < (ts - η * ε) / ((1 + 3 * cζ) * (η * ε)) := div_pos (sub_pos.2 hlt) (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr0] with σ hσ
    have hσ' := mem_ball_zero_iff.1 hσ
    rw [lt_div_iff₀ (by positivity)] at hσ'
    have q₁ : ∀ {D' : Set (Tor (ellT S.L S.mT))} {W : Config N (SequenceAverages.N0 S)} {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, W μ x ∈ G.carrier) →
        FieldBounds S D' n W F.β (η * ε) H →
          FieldBounds S D' n W F.β (1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) (scaleForm (fun x => (r : ℂ) + σ * StepCubes.stepZeta S n k x) H) := by
      intro D' W H hW hH
      rw [FieldFam.scaleForm_eq]
      exact (hH.smul hr1).add ((hH.zeta hj.le hW h.β_le hc0 (h.zeta k _)).smul le_rfl)
    have q₂ : ∀ {D' : Set (Tor (ellT S.L S.mT))} {W : Config N (SequenceAverages.N0 S)} {H : Form1 N (SequenceAverages.N0 S)}, (∀ μ x, W μ x ∈ G.carrier) →
        FieldBounds S D' n W F.β (η * ε * nearFactor S n F d₀) H →
          FieldBounds S D' n W F.β ((1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) * nearFactor S n F d₀) (scaleForm (fun x => (r : ℂ) + σ * StepCubes.stepZeta S n k x) H) := by
      intro D' W H hW hH
      rw [FieldFam.scaleForm_eq]
      exact ((hH.smul hr1).add ((hH.zeta hj.le hW h.β_le hc0 (h.zeta k _)).smul le_rfl)).mono_h (le_of_eq (by ring))
    refine hΦr x hx x' hx' k1 k2 k3 k4 u s k5 k6 k7 k8 k9 k10 i hi hY _ (FieldFam.scaleForm_mem hH hG _) (1 * (η * ε) + ‖σ‖ * ((1 + 3 * cζ) * (η * ε))) (by linarith only [hσ'])
      (q₁ h.V_mem hb₁) (q₂ h.V_mem hbi₁) ?_ ?_
    · rw [AdF1_scaleForm]; exact q₁ h'.V_mem hb₂
    · rw [AdF1_scaleForm]; exact q₂ h'.V_mem hbi₂

end CoreLean.WilsonLoop

end
