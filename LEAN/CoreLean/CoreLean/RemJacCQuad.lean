module

public import CoreLean.RemJacQuad
public import CoreLean.RemJacSmall
public import CoreLean.RemRowsQuad

@[expose] public section

/-! # The Jacobian terms `J_c` at the quadruples of a family

`lem:remainder-local`(ii) for `J_c(A) = log det(I − (Lq_c)⁻¹K_c(CB̃))`, `B̃ = gA`: at a cube `□ ∈ 𝒟_n` of the index `n`
with the quadruple `Quad.move U (v + φw₀)` in `𝔔(□, 0)` and the box of `c` in `□̃¹` (F599), the boxes of `c` and of
the bonds `c' ∈ c'` whose central bonds lie in `B¹(c)` lie in `□̃²` (`box_of_lbc_enl`), where the configuration is
`e^{iB}U₀` small; so
* `Q̃`, `(Lq_{c'})⁻¹` and `D̃` are holomorphic there (`moved_bond_analytic_small`), hence the components of `CB̃` on
  `B¹(c)` (`CmapW_restrictC_analyticAt`);
* `‖CB̃‖_c ≤ (1 + K)‖B̃‖` (`Bprime_central_small_bound`), `‖(Lq_c)⁻¹‖ ≤ 2L³` (`unit_bounds_small`) and
  `‖K_c‖ ≤ 4C_ul‖CB̃‖_c` (`KcW_bound` with `unit_Dt_small`), so `det(I − (Lq_c)⁻¹K_c)` lies off the negative axis for
  `16L³C_ulK_d(1 + K)‖B̃‖ ≤ 1` (`detLie_slit`);
and `JcW_moved_analyticAt` gives the holomorphy of `J_c` in `(w, A)` at `(w₀, A₀)` (`jacC_quad`).
* `jacC_quad`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages

/-- **`J_c` at the quadruples of a family is holomorphic in `(w, A)`** at `(w₀, A₀)`, for a cube of the index `n` whose
`□̃¹` contains the box of `c` and at which the quadruple at `w₀` lies in `𝔔(□, 0)`, and `gA₀` small. -/
theorem jacC_quad {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N)
    (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (c₀ : Fin 4 × CoarseL (hS S) S.mT S.k n), c₀ ∈ cset →
      ∀ (q : Cube (walkSeq S n mw hmw hC) hM hR), (toDomainsDirichlet _ hM hR hD).InD q → (q.1 : ℕ) = n →
      ∀ (w₀ : W), Quad.move U (v + φ w₀) ∈ 𝔔 q 0 →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S), blockN S n z) ⊆
        enl (S := walkSeq S n mw hmw hC) q 1 →
      ∀ (g : ℝ) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      2 * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) < a7 (hS S) rM →
      2 * detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
        ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖))) ≤ 1 →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) =>
        JcW hG cset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n)
          (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2)) c₀) (w₀, A₀) ∧
      ‖JcW hG cset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n)
          (CmapW cset bset (Vq (hS S) S.mT S.k (Quad.move U (v + φ w₀)).U n) ((g : ℂ) • A₀)) c₀‖ ≤
        3 / 2 * (detK hG * (2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖)))) := by
  have hh : 1 ≤ h := by omega
  obtain ⟨c₁, hc₁, HJ⟩ := JcW_moved_analyticAt G hG hGc hN h hh rM hrM
  obtain ⟨c₂, hc₂, HM⟩ := moved_bond_analytic_small G hGc hN h hh rM hrM
  obtain ⟨c₃, Cb, hc₃, hCb, HC⟩ := Bprime_central_small_bound G hGc hN h h28 rM hrM
  obtain ⟨c₄, Cb₄, hc₄, -, HU⟩ := unit_bounds_small G hGc hN h hh h28
  obtain ⟨c₅, hc₅, HD⟩ := unit_Dt_small G hGc hN h h28 rM hrM
  set c := min (min c₁ c₂) (min c₃ (min c₄ c₅)) with hcd
  have hc : 0 < c := lt_min (lt_min hc₁ hc₂) (lt_min hc₃ (lt_min hc₄ hc₅))
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hML hR8 𝔔 h𝔔 U v W _ _ φ cset bset hcO c₀ hc₀ q hq hqn w₀ hΦ hbox g A₀
    hA hdet
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := le_trans (by omega) (hlev n)
  -- the smallness at `□`
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := h𝔔 q hΦ
  rw [hqn] at hSW
  -- the boxes of `c₀` and of its neighbours lie in `□̃⁹`
  have hx1 : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c₀, hcO c₀ hc₀⟩) ∈ enl (S := walkSeq S n mw hmw hC) q 1 :=
    hbox (lbc_mem_boxR hn hlev ⟨c₀, hcO c₀ hc₀⟩)
  have hboxN : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆
        enl (S := walkSeq S n mw hmw hC) q 9 := by
    intro c' hc' hr
    rcases hr with e | hb
    · subst e
      exact hbox.trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
    · have hx' : LayerBump.initialFine (oldSeq S n) (lbc hn ⟨c', hcO c' hc'⟩) ∈
          enl (S := walkSeq S n mw hmw hC) q 1 :=
        hbox (bond_mem_boxR hn hb (central_mem_bO S hn c' (hcO c' hc')))
      exact (box_of_lbc_enl mw hmw hC hn hlev hD (three_L_le S hML) (r := 1) (by omega) hq ⟨c', hcO c' hc'⟩
        hx').trans (CoreLean.WalkFamilies.enl_mono q (by norm_num))
  -- the family of configurations
  set P : W × Form1 N (nn (hS S) S.mT S.k n) → Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) :=
    fun p => (Quad.move U (v + φ p.1)).U with hPd
  have hP : ∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))
      (w₀, A₀) := fun μ z => by
    have h1 : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => v + φ p.1) (w₀, A₀) :=
      analyticAt_const.add ((φ.analyticAt _).comp analyticAt_fst)
    exact (move_val_analyticAt U (v + φ w₀) μ z).comp_of_eq h1 rfl
  have hlt : ∀ c', c ≤ c' → α + α₁ < c' := fun c' h' => hαc.trans_le h'
  -- the unit maps at `c₀` and at its neighbours along the family
  have HM' := fun (c' : Fin 4 × CoarseL (hS S) S.mT S.k n) (hc' : c' ∈ cset) (hr : c' = c₀ ∨
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 (cb (hS S) S.mT S.k n c').1
        (cb (hS S) S.mT S.k n c').2) =>
    HM (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁ (hlt c₂ ((min_le_left _ _).trans (min_le_right _ _))) hSW
      P (w₀, A₀) hP hUB0 (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1 (hboxN c' hc' hr)
  have hBf : AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => (g : ℂ) • p.2) (w₀, A₀) := by
    have hL := ((g : ℂ) • ContinuousLinearMap.id ℂ (Form1 N (nn (hS S) S.mT S.k n))).analyticAt (w₀, A₀).2
    exact hL.comp_of_eq analyticAt_snd rfl
  have hCr := CmapW_restrictC_analyticAt hn cset bset (fun p => Vq (hS S) S.mT S.k (P p) n)
    (fun p => (g : ℂ) • p.2) (w₀, A₀) hBf c₀ (fun c' hc' hr B' hB' => (HM' c' hc' hr).1 B' hB')
    (fun c' hc' hr => (HM' c' hc' hr).2.1)
  have hBc : ∀ ν z, BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1 ν z →
      AnalyticAt ℂ (fun p => CmapW cset bset (Vq (hS S) S.mT S.k (P p) n) ((g : ℂ) • p.2) ν z) (w₀, A₀) := by
    intro ν z hb
    have h1 := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hCr ν) z
    refine h1.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [restrictC_of_bond hb]
  -- `‖CB̃‖_c ≤ (1 + K)‖gA₀‖`
  have hsm : ∀ c' ∈ cset, (c' = c₀ ∨ BondBc (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (cb (hS S) S.mT S.k n c').1 (cb (hS S) S.mT S.k n c').2) →
      ∃ (Q : Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))))
        (U0 : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (B : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c₃ ∧
        SmallWith G (walkSeq S n mw hmw hC) n Q U0 B α α₁ ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (Quad.move U (v + φ w₀)).U μ x = AverageHolo.moveC U0 B μ x) ∧
        (⋃ z ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q :=
    fun c' hc' hr => ⟨_, U0, B, α, α₁, hα, hα₁,
      hlt c₃ ((min_le_right _ _).trans (min_le_left _ _)), hSW, hUB0, hboxN c' hc' hr⟩
  have hCb : normC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) ≤
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖ :=
    (HC (walkSeq S n mw hmw hC) hSh hlev hn (Quad.move U (v + φ w₀)).U cset bset hc₀ hsm ((g : ℂ) • A₀)).1
  have hnC : normC (RetainedUnit.cm (hS S) S.mT S.k n c₀) (hS S) c₀.1
      (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) < a7 (hS S) rM := by
    have h0 := norm_nonneg ((g : ℂ) • A₀)
    have hK0 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := (Lr_pos (hS S)).le; positivity
    have := mul_nonneg hK0 h0
    linarith only [hCb, hA, this]
  -- the slit-plane condition
  have hqb := (HU (walkSeq S n mw hmw hC) hSh hlev hn hα hα₁
    (hlt c₄ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hSW (P (w₀, A₀)) hUB0
    (RetainedUnit.cm (hS S) S.mT S.k n c₀) c₀.1 (hboxN c₀ hc₀ (Or.inl rfl))).1
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hKc := KcW_bound cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) hc₀ hCul
    (fun X hX => by
      have H := (HM (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁
        (hlt c₂ ((min_le_left _ _).trans (min_le_right _ _))) hSW
        (fun _ : Form1 N (nn (hS S) S.mT S.k n) => P (w₀, A₀)) X (fun _ _ => analyticAt_const) hUB0
        (RetainedUnit.cm (hS S) S.mT S.k n c₀) c₀.1 (hboxN c₀ hc₀ (Or.inl rfl))).2.2.2.2 id analyticAt_id hX
      exact H)
    (fun X hX => HD (walkSeq S n mw hmw hC) hSh hlev hn hα hα₁
      (hlt c₅ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))) hSW (P (w₀, A₀)) hUB0
      (RetainedUnit.cm (hS S) S.mT S.k n c₀) c₀.1 (hboxN c₀ hc₀ (Or.inl rfl)) X hX.le)
    (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) (by
      have h0 := norm_nonneg ((g : ℂ) • A₀)
      linarith only [hCb, hA])
  -- `‖(Lq_c)⁻¹K_c‖ ≤ 2L³ · 4C_ul(1 + K)‖gA₀‖`
  have hTb : ‖(qinvW (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) c₀).comp
      (KcW cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n)
        (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) c₀)‖ ≤
      2 * Lr (hS S) ^ 3 * (4 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖)) := by
    have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
    have h1 := ContinuousLinearMap.opNorm_comp_le (qinvW (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) c₀)
      (KcW cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n)
        (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) c₀)
    have h2 : ‖KcW cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n)
        (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) c₀‖ ≤
        4 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A₀‖) :=
      hKc.trans (mul_le_mul_of_nonneg_left hCb (by positivity))
    exact h1.trans (mul_le_mul hqb h2 (norm_nonneg _) (by positivity))
  have hTd : 2 * detK hG * ‖(qinvW (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) c₀).comp
      (KcW cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n)
        (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) c₀)‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hTb (show 0 ≤ 2 * detK hG by have := (detK_pos hG).le; positivity)).trans hdet
  have hslit : detLie hG (ContinuousLinearMap.id ℂ (Matrix (Fin N) (Fin N) ℂ) -
      (qinvW (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) c₀).comp
        (KcW cset rM (Vq (hS S) S.mT S.k (P (w₀, A₀)) n)
          (CmapW cset bset (Vq (hS S) S.mT S.k (P (w₀, A₀)) n) ((g : ℂ) • A₀)) c₀)) ∈ Complex.slitPlane :=
    detLie_slit hG _ hTd
  refine ⟨?_, (norm_log_detLie_le hG _ hTd).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hTb (detK_pos hG).le) (by norm_num))⟩
  exact HJ (walkSeq S n mw hmw hC) hSh hlev hn.le hα hα₁ (hlt c₁ ((min_le_left _ _).trans (min_le_left _ _))) hSW
    P (w₀, A₀) hP hUB0 cset hc₀ (hboxN c₀ hc₀ (Or.inl rfl))
    (fun p => CmapW cset bset (Vq (hS S) S.mT S.k (P p) n) ((g : ℂ) • p.2)) hBc hnC hslit

end WalkFamilies
end CoreLean
