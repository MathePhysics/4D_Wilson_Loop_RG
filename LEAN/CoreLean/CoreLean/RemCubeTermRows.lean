module

public import CoreLean.SRFam
public import CoreLean.RemCubeTermQuad
public import CoreLean.RemRowsData

@[expose] public section

/-! # The cube terms of the remainder at the quadruples of a family

`lem:remainder-local`(ii): the terms of the cubes are holomorphic in the quadruple on `Y` and in `A`. With the data
`𝔟(w, A) = PΛB'(gA)` at `Quad.move U (v + φw)` on the rows of `Z(σ)`: on the open set `O_q` of the `(w, A)` at which
the quadruple is admissible on `Y(σ)` (`admissible_nhds`) and `‖gA‖ < r₁`, the data are holomorphic
(`rows_quad_data` at the quadruple `v + φw`, shifted), `𝔤^c`-valued (`rowsProj_mem`), and of a layer norm at most
`‖P‖((1 + K)r₁ + 2L³C_ul((1 + K)r₁)²)`, which `r₁` makes at most `e^{-112κ}c₁₂`; so `cube_term_quad` applies
(`cube_term_rows`).
* `cube_term_rows`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge Transports ParamExp

/-- **The cube terms at the quadruples of a family are holomorphic in `(w, A)`** at every `(w₀, A₀)` at which the
quadruple is admissible on `Y(σ)` and `‖gA₀‖ < r₁`. -/
theorem cube_term_rows {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (hG : G.LieInput) {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ {m : ℕ} {Yc : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
        {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ → 0 < κp →
      ∀ (σ : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (σ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) m n Yc →
      ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
        (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (g : ℝ) (Cs : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (ζ : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → ℝ) (η : ℝ) {r₁ : ℝ},
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ +
            2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2))) ≤ c₁₂ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : (ι → ℂ) →L[ℂ] (σ → ℂ)),
      (∀ s : ι → ℂ, (∀ i, ‖s i‖ < Real.exp κp) → ∀ c, ‖ρ s c‖ < Real.exp κp) →
      ∀ (l : List ι) (σ' : Finset ι) (w₀ : W) (A₀ : Form1 N (nn (hS S) S.mT S.k n)),
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := walkSeq S n mw hmw hC) m n Yc σ) (Quad.move U (v + φ w₀)) →
      ‖(g : ℂ) • A₀‖ < r₁ →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => term l σ' (fun s =>
        DirectAction.phiBox ζ (Quad.move U (v + φ p.1)).U η
          (formP Cs (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ s)) (Quad.move U (v + φ p.1))
            (rowsOf (ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ) (rowsAll (S := oldSeq S n)
              (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
                (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ p.1)).U n) ((g : ℂ) • p.2))))))).val) -
        DirectAction.phiBox ζ (Quad.move U (v + φ p.1)).U η
          (formP Cs (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (ρ s)) (Quad.move U (v + φ p.1))
            0).val)) 0) (w₀, A₀) := by
  obtain ⟨c, Cb, hc, hCb, hRD⟩ := rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW hG ccube cE γ β RX h𝔔 hloc m Yc κp B δ θ IH I0 IT
    ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ σ hσ U v W _ _ _ φ hφ hφs cset bset hcO g Cs ζ η r₁ hr₁a hr₁s ι _ _ ρ hρ
    l σ' w₀ A₀ hw₀ hA₀
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hK0 : 0 ≤ 2 * Lr (hS S) ^ 3 * Cb := by positivity
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  set P := (G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG) with hPd
  set φ' : W × Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] _ := φ.comp (ContinuousLinearMap.fst ℂ W _) with hφ'd
  have hφ' : ∀ p, LieCQuad G (v + φ' p) := fun p => hφ p.1
  have hφs' : ∀ p μ ν x, (v + φ' p).2.1 μ ν x = -(v + φ' p).2.1 ν μ x := fun p => hφs p.1
  set Oq : Set (W × Form1 N (nn (hS S) S.mT S.k n)) := {p | Admissible hD RW
    (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := walkSeq S n mw hmw hC) m n Yc σ)
      (Quad.move U (v + φ' p)) ∧ ‖(g : ℂ) • p.2‖ < r₁} with hOqd
  have hOq : IsOpen Oq := by
    have h1 : IsOpen {p : W × Form1 N (nn (hS S) S.mT S.k n) | Admissible hD RW
        (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := walkSeq S n mw hmw hC) m n Yc σ)
        (Quad.move U (v + φ' p))} :=
      isOpen_iff_mem_nhds.2 fun p hp => admissible_nhds hloc U v φ' hφ' hp
    have h2 : IsOpen {p : W × Form1 N (nn (hS S) S.mT S.k n) | ‖(g : ℂ) • p.2‖ < r₁} :=
      isOpen_lt (((continuous_snd (X := W) (Y := Form1 N (nn (hS S) S.mT S.k n))).const_smul
        (g : ℂ)).norm) continuous_const
    exact h1.inter h2
  -- the size of the data on `O_q`
  have hmono : ∀ x : ℝ, 0 ≤ x → x ≤ r₁ →
      ‖P‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2)) ≤
      ‖P‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2)) := by
    intro x hx hxr
    have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by linarith only [hK0]
    have a1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * x ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ :=
      mul_le_mul_of_nonneg_left hxr h1K
    have a2 : ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2 ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1K hx) a1 2
    have a3 := mul_le_mul_of_nonneg_left a2 hCul
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity)
    exact mul_le_mul_of_nonneg_left (add_le_add a1 a4) (norm_nonneg _)
  refine cube_term_quad (S := walkSeq S n mw hmw hC) hG hPF hκ σ hσ U v φ' hφ' hφs' Cs ζ η
    (fun p => rowsOf (ZSigma (S := walkSeq S n mw hmw hC) hD m n Yc σ) (rowsAll (S := oldSeq S n)
      (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
        (BprimeW cset bset rM (Vq (hS S) S.mT S.k (Quad.move U (v + φ' p)).U n) ((g : ℂ) • p.2))))))
    hOq (fun p hp => hp.1) (fun p hp => ?_) (fun p hp c' => rowsProj_mem hG _ _) (fun p hp => ?_) ρ hρ l σ'
    ⟨hw₀, hA₀⟩
  · -- holomorphy: `rows_quad_data` at the quadruple `v + φ p.1`, shifted
    have hφ1 : ∀ w', LieCQuad G ((v + φ p.1) + φ w') := fun w' => by
      have h := hφ (p.1 + w')
      rwa [map_add, ← add_assoc] at h
    have hA : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • p.2‖ < a7 (hS S) rM :=
      (mul_le_mul_of_nonneg_left hp.2.le (by linarith only [hK0])).trans_lt hr₁a
    have H := (hRD S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) _ h𝔔 U (v + φ p.1) hp.1 cset bset hcO
      hG g).2 φ p.2 hA
    have hT : AnalyticAt ℂ (fun q : W × Form1 N (nn (hS S) S.mT S.k n) => (q.1 - p.1, q.2)) p :=
      (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
    have hc := AnalyticAt.comp_of_eq H hT (by simp)
    refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
    have e : v + φ p.1 + φ (q.1 - p.1) = v + φ q.1 := by rw [map_sub, add_assoc, add_sub_cancel]
    simp only [Function.comp_apply, e, hφ'd, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_fst']
  · -- the size
    have hA : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • p.2‖ ≤ a7 (hS S) rM :=
      ((mul_le_mul_of_nonneg_left hp.2.le (by linarith only [hK0])).trans_lt hr₁a).le
    have H := (hRD S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) _ h𝔔 U (v + φ' p) hp.1 cset bset hcO
      hG g).1 p.2 hA
    have h2 := hmono ‖(g : ℂ) • p.2‖ (norm_nonneg _) hp.2.le
    have h3 := mul_le_mul_of_nonneg_left (H.trans h2) (Real.exp_pos (112 * κp)).le
    exact h3.trans hr₁s

end WalkFamilies
end CoreLean
