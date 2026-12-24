module

public import CoreLean.LARowsGaugeC
public import CoreLean.LAConsTQCongr
public import CoreLean.LAConsGood
public import CoreLean.ParamTermCongr
public import CoreLean.RemCubeGauge

@[expose] public section

/-! # The fourth term of the potential at a pair under a complex gauge transformation

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": for the transformation `v` of
`lem:domain-pair`(v), "`𝔟(q^v; Ad_va) = Ad_v𝔟(q; a)`, and by Proposition `prop:parameter-field`(vi),
`𝓗°(q^v; s; Ad_va) = Ad_v𝓗°(q; s; a)`. [...] `𝖪_□` takes the same value at both. Hence `f_□(s)` is the same function
for the two real parts, and so are its terms `f_{□,Y₀}`."

* `ParamExp.Dσ_congr_open`, `ParamExp.term_congr_open`: the term `f_σ` of the expansion depends only on the values of
  `f` on an open polydisc of a radius `R > 1` (the derivatives of functions which agree on an open set agree there,
  and the iterated integral evaluates them in the closed unit polydisc).
* `consTQ_congr_open`: the terms of a constituent at two quadruples, two functions, and two forms agree if the
  functions agree at the fields of the lifts for the parameters in that polydisc.
* `fieldQ_gauge`: `𝓗°(Φ^u; s; A') = Ad_u𝓗°(Φ; s; A)` for `‖s‖ < e^{κ₁}`, from `prop:parameter-field`(vi) at
  `u ∈ G^c` with `‖Ad_u‖ ⩽ 16` and the covariance `𝔟(Φ^u; A') = Ad_u𝔟(Φ; A)` of the rows.
* `consTQ_gauge`: the two give the equality of the terms `f_{□,Y₀}` at `(Φ, K, A)` and at `(Φ^u, K', A')` for functions
  with `K'(Ad_uH) = K(H)` (`KCube_rep_v`). -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The derivatives of two functions which agree on an open set agree there.** -/
lemma Dσ_congr_open (l : List ι) (σ : Finset ι) {O : Set (ι → ℂ)} (hO : IsOpen O) :
    ∀ {h₁ h₂ : (ι → ℂ) → E}, (∀ p ∈ O, h₁ p = h₂ p) → ∀ p ∈ O, Dσ l σ h₁ p = Dσ l σ h₂ p := by
  induction l with
  | nil => intro h₁ h₂ heq; exact heq
  | cons b l ih =>
    intro h₁ h₂ heq
    by_cases hb : b ∈ σ
    · simp only [Dσ, hb, if_true]
      refine ih fun p hp => ?_
      have he : h₁ =ᶠ[𝓝 p] h₂ := Filter.eventually_of_mem (hO.mem_nhds hp) heq
      simp only [pd, he.fderiv_eq]
    · simp only [Dσ, hb, if_false]
      exact ih heq

/-- **`f_σ` depends only on the values of `f` on an open polydisc of a radius `R > 1`.** -/
theorem term_congr_open [Fintype ι] (l : List ι) (σ : Finset ι) {R : ℝ} (hR : 1 < R) {f₁ f₂ : (ι → ℂ) → E}
    (heq : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → f₁ p = f₂ p) :
    term l σ f₁ 0 = term l σ f₂ 0 := by
  set O : Set (ι → ℂ) := Set.pi Set.univ fun _ => ball (0 : ℂ) R
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_ball
  have hmem : ∀ p : ι → ℂ, p ∈ O ↔ ∀ i, ‖p i‖ < R := fun p => by
    simp only [O, Set.mem_pi, Set.mem_univ, true_implies, mem_ball_zero_iff]
  have hD := Dσ_congr_open l σ hO fun p hp => heq p ((hmem p).1 hp)
  unfold term
  exact iterInt_congr_on l σ (fun q hq1 _ => hD q ((hmem q).2 fun i => (hq1 i).trans_lt hR)) 0
    (fun i => by simp) (fun i _ => rfl)

end ParamExp

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The terms of a constituent at two quadruples, two functions, and two forms** which agree at the fields of the
lifts for the parameters in an open polydisc of a radius `R > 1`. -/
theorem consTQ_congr_open {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) {Φ Φ' : Quad (TT) N} {K K' : Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (A A' : Form1 N (nn (hS S) S.mT S.k n)) {R : ℝ} (hR1 : 1 < R)
    (h : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ s, (∀ c, ‖s c‖ < R) →
      K' (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF _ σ) cset bset rM g Φ' A' s) =
        K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF _ σ) cset bset rM g Φ A s)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ' K' σ A' =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g Φ K σ A := by
  unfold consTQ cubeTQ liftT
  split_ifs with hσ
  · exact term_congr_open _ _ hR1 fun p hp => h hσ.1 p hp
  · rfl

/-- **`𝓗°(Φ^u; s; A') = Ad_u𝓗°(Φ; s; A)`** for `‖s‖ < e^{κ₁}` (see the module documentation). -/
theorem fieldQ_gauge {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅) (hc₁₂ : 0 ≤ c₁₂)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U v))
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖)
    (hadmu : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) ((Quad.move U v).gauge u))
    (A A' : Form1 N (nn (hS S) S.mT S.k n))
    (hrow : rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g ((Quad.move U v).gauge u) A') =
      rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) u
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
    (h𝔟 : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ∈ G.lieC)
    (h𝔟s : 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
      (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hs : ∀ c, ‖s c‖ < Real.exp κ₁) :
    fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g ((Quad.move U v).gauge u) A' s =
      AdF1 u (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s) := by
  have hσ : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := by
    rw [← centreSigma0_coe S n mw hmw' hC hmn C]
    exact_mod_cast finT_sub σ'
  obtain ⟨-, -, -, -, -, hcov, -⟩ := hPF (finT σ') hσ U (restrLift σ' s) v hv hskew hadm (fun c => hs _)
  have h0 : ∀ c, (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) c ∈
      G.lieC := fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
      (finT σ')) (fun _ => 1)
        (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) ≤ c₁₂ := by
    have hn : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        rw [Pi.zero_apply, norm_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans (by rw [mul_zero]; exact hc₁₂)
  have h1 := hcov u hu hu16 hadmu _ h𝔟 h𝔟s
  have h2 := hcov u hu hu16 hadmu 0 h0 h0s
  rw [rowAd_zero] at h2
  unfold fieldQ
  rw [hrow, show rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat) = 0 from rfl,
    h1, h2]
  funext μ x
  simp only [AdF1, Pi.sub_apply, Ad, mul_sub, sub_mul]

/-- **The terms of a constituent at `(Φ, K, A)` and at `(Φ^u, K', A')`** for `K'(Ad_uH) = K(H)`, `u ∈ G^c` with
`‖Ad_u‖ ⩽ 16`, at quadruples admissible on the sets `Y(σ)` of all lifts, with the rows covariant and small (see the
module documentation). -/
theorem consTQ_gauge {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁)
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅) (hc₁₂ : 0 ≤ c₁₂)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (A A' : Form1 N (nn (hS S) S.mT S.k n))
    (hadm : ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn C),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U v))
    (hadmu : ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn C),
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) ((Quad.move U v).gauge u))
    (hrow : ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn C),
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g ((Quad.move U v).gauge u) A') =
        rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) u
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
    (h𝔟 : ∀ (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)) c,
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ∈ G.lieC)
    (h𝔟s : ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn C),
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C)
        (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    {K K' : Form1 N (SequenceAverages.N0 (TT)) → ℂ} (hK : ∀ H, K' (AdF1 u H) = K H)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g ((Quad.move U v).gauge u) K' σ A' =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A := by
  refine consTQ_congr_open S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g σ A A'
    (Real.one_lt_exp_iff.2 hκ) fun _ s hs => ?_
  rw [fieldQ_gauge S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF hc₁₂ _ cset bset rM g U v hv hskew (hadm _)
    u hu hu16 (hadmu _) A A' (hrow _) (h𝔟 _) (h𝔟s _) s hs]
  exact hK _

end RetainedUnit
end CoreLean
