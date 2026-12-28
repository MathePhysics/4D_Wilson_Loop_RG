module

public import CoreLean.LAIIFC12
public import CoreLean.LAStepObjs

@[expose] public section

/-! # The fixed points of the families of a step with one choice of constants

BALABAN_CORE.tex, `prop:localised-action`(ii), the grid maps. The function `ℋ_n` of `prop:parameter-field` is transported by
the uniqueness of its fixed points, with the same constants in the two settings and at all sets of parameters. Part (ix) of
`prop:parameter-field` gives these constants at each set of parameters, with the common bounds `B' ≤ C₁₉e^{16κ₁}` and
`C₇ ≤ C₁₉e^{112κ₁}`, and with the common radius `a₃`. The conclusions are monotone in `B'` and `C₇` at a fixed radius
(`fixedPointsAtD_mono`), and `a₃` is the radius of constants `c₄`, `κ`, `κ'` at any `B'` (`exists_radius_eq`).
* `StepObjs.lift` : the fixed points and the convergence of the walk sums for the objects of a step, with the constants
  `C₁₉e^{16κ₁}` and `C₁₉e^{112κ₁}`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

/-- A positive number is the radius of the linearising step for suitable constants, at every `B`. -/
theorem exists_radius_eq {L : ℕ} (hL : 0 < L) {a₃ B : ℝ} (ha : 0 < a₃) (hB : 0 ≤ B) :
    ∃ c₄ κ κ' : ℝ, 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ retainedLinearisingRadius L c₄ κ κ' B = a₃ := by
  have hB1 : 0 < 1 + B := by linarith only [hB]
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨a₃ * (2 * L * (1 + B)), 1 / (a₃ * (1 + B) ^ 2), 1 / (2 * a₃ * (1 + B) ^ 2), by positivity, by positivity,
    by positivity, ?_⟩
  have e1 : a₃ * (2 * L * (1 + B)) / (2 * L * (1 + B)) = a₃ := by field_simp
  have e2 : 1 / (1 / (a₃ * (1 + B) ^ 2) * (1 + B) ^ 2) = a₃ := by field_simp
  have e3 : 1 / (2 * (1 / (2 * a₃ * (1 + B) ^ 2)) * (1 + B) ^ 2) = a₃ := by field_simp
  unfold retainedLinearisingRadius
  rw [e1, e2, e3, min_self, min_self]

/-- **The conclusions on the fixed points are monotone in `B` and `C₇`**, at a fixed radius. -/
theorem fixedPointsAtD_mono {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput}
    {Z : Set (Tor (ellT S.L S.mT))} {q₀ : E} {V : E → Config N (SequenceAverages.N0 S)}
    {s : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
    {op : E → RetainedTripleSetOperators hG Z} {β B B' θ γ c₄ κ κ' d₄ l l' a₅ C C' : ℝ}
    {D : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ)}
    (hγ : 0 ≤ γ) (hB : B ≤ B') (hC : C ≤ C')
    (hr : retainedLinearisingRadius S.L c₄ κ κ' B = retainedLinearisingRadius S.L d₄ l l' B')
    (h : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C D) :
    RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B' θ γ d₄ l l' a₅ C' D := by
  have o1 : ∀ y : Bp S, (0 : ℝ) ≤ (fun _ : Bp S => (1 : ℝ)) y := fun _ => zero_le_one
  have hn0 : ∀ A, 0 ≤ landauFieldNorm (V q₀) (fun _ => 1) A := fun A => landauFieldNorm_nonneg _ _ o1 A
  have hr0 : ∀ (w : Bp S → ℝ) (_ : ∀ y, 0 < w y) A, 0 ≤ retainedTripleResponseNorm (V q₀) w β A :=
    fun w hw A => (landauFieldNorm_nonneg (V q₀) w (fun y => (hw y).le) A).trans
      (retainedTripleResponseNorm_field_le (V q₀) w hw β A)
  have hb0 : ∀ A, 0 ≤ retainedTripleResponseNorm (V q₀) (fun _ => 1) β A := hr0 _ fun _ => one_pos
  have hl0 : ∀ ν : retainedTripleSetRows (S := S) Z → Matrix (Fin N) (Fin N) ℂ, 0 ≤ retainedTripleSetLayerNorm Z (fun _ => 1) ν := fun ν => retainedTripleSetLayerNorm_nonneg Z _ o1 ν
  have m : ∀ {x : ℝ}, 0 ≤ x → C * x ≤ C' * x := fun hx => mul_le_mul_of_nonneg_right hC hx
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at h ⊢
  obtain ⟨h1, g, hg, F, hF, hs0, hs⟩ := h
  refine ⟨by rw [← hr]; exact h1, g, fun A hA => ?_, F, fun Abar f hAbar hf => ?_, hs0, fun ν f hν hBν hf => ?_⟩
  · obtain ⟨g1, g2, g3, g4, g5⟩ := hg A hA
    refine ⟨g1, g2, g3, g4.trans (m (sq_nonneg _)), fun w hw δ => (g5 w hw δ).trans ?_⟩
    have hwn := landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) δ.val
    exact mul_le_mul_of_nonneg_right (m (hn0 _)) hwn
  · obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := hF Abar f hAbar hf
    have p1 : 0 ≤ γ * landauFieldNorm (V q₀) (fun _ => 1) Abar.val + landauFieldNorm (V q₀) (fun _ => 1) Abar.val ^ 2 :=
      add_nonneg (mul_nonneg hγ (hn0 _)) (sq_nonneg _)
    refine ⟨f1, f2, f3, f4, f5, f6, f7, f8.trans (add_le_add le_rfl (m p1)),
      f9.trans (m (add_nonneg p1 (sq_nonneg _))), fun w hw δA δf => (f10 w hw δA δf).trans ?_⟩
    exact add_le_add (m (landauFieldNorm_nonneg (V q₀) w (fun y => (hw.1 y).le) _)) le_rfl
  · obtain ⟨s1, s2, s3⟩ := hs ν f hν ((mul_le_mul_of_nonneg_right hB (hl0 ν)).trans hBν) hf
    refine ⟨s1, s2.trans (m (add_nonneg (hl0 _) (hb0 _))), fun w hw δν δf hδν => (s3 w hw δν δf hδν).trans ?_⟩
    exact m (add_nonneg (retainedTripleSetLayerNorm_nonneg Z w (fun y => (hw.1 y).le) _)
      (hr0 w hw.1 _))

end WalkLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The fixed points and the walk sums of a step with one choice of constants** (see the module documentation). -/
theorem StepObjs.lift {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {S : SeqDom} {n : ℕ} {hj : n < S.k} {mw : ℕ}
    {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
    {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (h28 : 28 ≤ S.L) (h27 : 27 ≤ S.R)
    (hγ : 0 ≤ γ) (hcc : F.ccube ≤ 1 / 256) (hRWM : (20 + 2 * F.RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    (hcells : S.mM + n ≤ (TT).mT + (TT).k) {c₄ κ κ' : ℝ}
    (hr : retainedLinearisingRadius S.L c₄ κ κ' (C₁₉ * Real.exp (16 * κp)) = a₃) {γ₂ : ℝ}
    (hγ₂ : γ₂ = 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * F.β) * γ)
    (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (hσ : (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n Yc)
    (U₁ : Config N (SequenceAverages.N0 (TT))) (t : σ → ℂ)
    (v₁ : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v₁) (hsk : ∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      (YSigma (S := TT) S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U₁ v₁))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) :
    (∃ D, RetainedTripleSetFixedPointsAtD (S := TT) hG
      (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) (0 : ℂ) (fun _ => (Quad.move U₁ v₁).U)
      (fun _ => ((Quad.move U₁ v₁).K, (Quad.move U₁ v₁).ψ, (Quad.move U₁ v₁).p))
      (fun _ => paramTripleOps hG (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) S.mM n Yc
        (trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW))
        (tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb)
        (trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW))
        (tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb) (tωGt O.hD F.hRW F.hRXW)
        (tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb) (extendParam σ t) (Quad.move U₁ v₁)) F.β
      (C₁₉ * Real.exp (16 * κp)) (F.δ / 4) γ₂ c₄ κ κ' a₅
      (C₁₉ * Real.exp (112 * κp)) D) ∧
    (∀ ν : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) →
        Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam S.mM n Yc (extendParam σ t)
      (trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW) ι) •
      tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb ι (Quad.move U₁ v₁)
        (extRows (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) ν)) ∧
    (∀ ν : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) →
        Matrix (Fin N) (Fin N) ℂ, Summable fun ι => walkParam S.mM n Yc (extendParam σ t)
      (trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW) ι) •
      tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb ι (Quad.move U₁ v₁)
        (extRows (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))) ν)) ∧
    (∀ g : retainedTripleFineSpace (S := TT) hG (ZSigma O.hD S.mM n Yc (σ : Set (Tor (ellT (TT).L (TT).mT)))),
      Summable fun ι => walkParam S.mM n Yc (extendParam σ t) (tωGt O.hD F.hRW F.hRXW ι) •
        tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb ι (Quad.move U₁ v₁) (0, 0, g.val)) := by
  subst hγ₂
  have hloc := qXT_localDomains (S := TT) (hM := O.hM) (hR := O.hR) (N := N) hG (F.cE_le.trans hcc) F.cE_le hcc F.RX γ F.β
  obtain ⟨aw, bH, b0, bT, ⟨hH, -⟩, ⟨h0, -⟩, hT, -⟩ := O.fam
  have hsep : 27 * ((20 + 2 * F.RW) * (TT).L) ≤ (TT).R := by
    change 27 * ((20 + 2 * F.RW) * S.L) ≤ S.R * S.L ^ (S.mM - mw)
    have h2 : (20 + 2 * F.RW) * S.L ≤ S.L ^ (S.mM - mw) := by
      refine Nat.le_of_mul_le_mul_right (c := S.L ^ mw) ?_ (Nat.pow_pos S.Lpos)
      rwa [← pow_add, Nat.sub_add_cancel (show mw ≤ S.mM from hmw')]
    exact Nat.mul_le_mul h27 h2
  have hΩ : (TT).Ω (n + 1) = ∅ := by
    change (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅
    rw [ite_eq_right (by omega)]
  have dk := dataKind_isBlockNorm (N := N) (TT) (CoreLean.WalkFamilies.L_le_RM O.hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := TT) F.β
  have dvk := divKind_isBlockNorm (N := N) (S := TT) F.β
  have hpf := O.pf Yc σ hσ U₁ t v₁ hv hsk hadm ht
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hpf
  obtain ⟨B', d₄, l, l', C₇, ha, -, -, -, -, hB', hC₇, -, D, -, hD⟩ := h9
  refine ⟨⟨D, fixedPointsAtD_mono (by positivity) hB' hC₇ (ha.symm.trans hr.symm) hD⟩, fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · exact pf_opParam_summable (S := TT) h28 hsep hRWM hΩ hcells Yc dk fk dataKind_isSeminormKind
      (fieldKind1_isSeminormKind F.β) hloc hH O.κp_nonneg F.δ_pos O.rate hσ U₁ t v₁ hadm ht _
  · exact pf_opParam_summable (S := TT) h28 hsep hRWM hΩ hcells Yc dk fk dataKind_isSeminormKind
      (fieldKind1_isSeminormKind F.β) hloc h0 O.κp_nonneg F.δ_pos O.rate hσ U₁ t v₁ hadm ht _
  · exact pf_opParam_summable (S := TT) h28 hsep hRWM hΩ hcells Yc dvk fk (divKind_isSeminormKind F.β)
      (fieldKind1_isSeminormKind F.β) hloc hT O.κp_nonneg F.δ_pos O.rate hσ U₁ t v₁ hadm ht _

end RetainedUnit
end CoreLean
