module

public import CoreLean.LAConsGoodBg
public import CoreLean.LAIII24

@[expose] public section

/-! # `prop:localised-action`(iii): the bound of one term of a constituent from the data on `Y(σ)`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": "`|f_{𝔠,Y₀}| ⩽
sup_s|f_𝔠(s)|e^{−(κ₁−1)#(Y₀∖Y_𝔠)}` […] the term `f_{𝔠,Y₀}` is formed from the values `f_𝔠(s)` at the `s` which
vanish outside `Y₀`". The term `consTQ(σ)`, `σ ⊂ σ₀`, is the term of the lift `σ'` of `σ` of the function
`s ↦ h(s|_σ)`, where `h` is `𝖪` at the difference of the fields formed with the parameters of `σ`; so the supremum
needs only the parameters of `σ`, and the hypotheses of `prop:parameter-field` only on `Y(σ)` (F607). This is the
form used at the pairs of (ii), at which the quadruple is admissible on the sets of `Y` only.
* `consTQ_bound_loc`: for `σ ⊂ σ₀`, with the quadruple admissible on `Y(σ)`, the data small on `Z(σ)`, `𝖪` holomorphic
  at the differences of the fields of `σ` on the polydisc of the radius `e^{κ₁}` and bounded by `F` on that of the
  radius `e^{κ_p}`, `|consTQ(σ)| ⩽ Fe^{−(κ_p−1)#σ}`: `parameter_expansion_open` for the function of the lift, whose
  holomorphy is that of `𝖪` composed with `field_analyticAt` at `σ` and the restriction `restrLift`.
* `consTQ_bound_field_loc`: the same with the bound `F₀` of `𝖪` at the fields with the bounds `eq:cube-field` on `X`,
  through `fieldBounds_decay` at `σ` (`consTQ_bound_field` with the data on `Y(σ)`). -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The locality and the holomorphy of the function of a constituent at one `σ`**: `𝖪` reads the field on a set
`C_S` (of the centre, in the uses) and is holomorphic at the differences of the fields formed with the parameters of
`σ` on the polydisc of the radius `e^{κ₁}`; `ConsGood` gives it for every `σ ⊂ σ₀` (`ConsGood.at`). -/
def ConsGoodAt {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Φ : Quad (TT) N) (A : Form1 N (nn (hS S) S.mT S.k n)) (κ₁ : ℝ)
    (C : Finset (Tor (ellT (TT).L (TT).mT))) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) : Prop :=
  ∃ CS : Set (Tor (ellT (TT).L (TT).mT)), (∀ X, K (formP CS X) = K X) ∧
    ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) → AnalyticAt ℂ K
      (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g Φ A))).val -
        formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) Φ
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val)

/-- `ConsGood` gives `ConsGoodAt` at every `σ ⊂ σ₀`. -/
theorem ConsGood.at {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} {hD : GridDirichlet (TT) hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {a₃ a₅ : ℝ} {hG : G.LieInput} {hmn : S.mM + n ≤ (TT).mT + (TT).k}
    {cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)} {bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)}
    {rM g : ℝ} {Φ : Quad (TT) N} {A : Form1 N (nn (hS S) S.mT S.k n)} {κ₁ κp : ℝ}
    {C : Finset (Tor (ellT (TT).L (TT).mT))} {K : Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (h : ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Φ A κ₁ κp C K)
    {σ : Finset (Tor (ellT (TT).L (TT).mT))} (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C) :
    ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g Φ A κ₁ C K σ := by
  obtain ⟨CS, -, hK, hKan, -⟩ := h
  exact ⟨CS, hK, hKan σ hσ⟩

/-- **The bound of one term of a constituent from the data on `Y(σ)`** (see the module documentation). -/
theorem consTQ_bound_loc {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (CS : Set (Tor (ellT (TT).L (TT).mT))) (hK : ∀ X, K (formP CS X) = K X)
    (hKan : ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) → AnalyticAt ℂ K
      (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val))
    {F : ℝ} (hKF : ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
      ‖K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t)
          (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ) 0)).val)‖ ≤ F) :
    ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A‖ ≤
      F * Real.exp (-(κp - 1) * σ.card) := by
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hKF (fun _ => 0) fun _ => by
    rw [norm_zero]; exact Real.exp_pos _)
  unfold consTQ cubeTQ liftT
  split_ifs with hσP
  swap
  · rw [norm_zero]; positivity
  set σ₀ := centreSigma0 S n mw hmw' hC hmn C with hσ₀d
  set σ' := liftF σ₀ σ with hσ'd
  set l := (Finset.univ : Finset σ₀).toList with hld
  have hcard : (σ'.card : ℝ) = (σ.card : ℝ) := by
    have h := congrArg Finset.card (GridMaps.finT_liftF (T := TT) hσ)
    rw [finT, Finset.card_map] at h
    exact_mod_cast h
  rw [← hcard]
  have hexp : Real.exp κp < Real.exp κ₁ := Real.exp_lt_exp.2 hκ₁
  have h0 : ∀ c : LBond (TT), (0 : LBond (TT) → Mat) c ∈ G.lieC := fun _ =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  -- the function of the lift reads the parameters of `σ₁ = finT σ' = σ` only
  have key : ∀ σ₁ : Finset (Tor (ellT (TT).L (TT).mT)), finT σ' = σ₁ →
      (σ₁ : Set (Tor (ellT (TT).L (TT).mT))) ⊆ paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ₁) (Quad.move U v) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁)
        (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂ →
      (∀ t : σ₁ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) → AnalyticAt ℂ K
        (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ₁ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₁ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁)
              (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
          formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ₁ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₁ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁) 0)).val)) →
      (∀ t : σ₁ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
        ‖K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) σ₁ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₁ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁)
              (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
          (paramField hG S.mM n (centreYc S n mw hmw' hC C) σ₁ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₁ t)
            (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ₁) 0)).val)‖ ≤ F) →
      ‖term l σ' (consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A) 0‖
        ≤ F * Real.exp (-(κp - 1) * (σ'.card : ℝ)) := by
    intro σ₁ hσ₁ hP hadm₁ h𝔟s₁ hKan₁ hKF₁
    subst hσ₁
    have h0s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ c₁₂ := by
      have hn : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat)) ≤ 0 :=
        (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
          show _ * ‖(0 : LBond (TT) → Mat) c.val‖ ≤ 0
          rw [Pi.zero_apply, norm_zero, mul_zero]
      exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
    -- the function of the parameters of `σ₁`
    set h : (finT σ' → ℂ) → ℂ := fun t => K
      (formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') t) (Quad.move U v) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        formP CS (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') t) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) 0)).val) with hhd
    have hfun : consFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ' A =
        fun s => h (restrLift σ' s) := by
      funext s
      unfold consFQ fieldQ
      rw [hhd]; dsimp only; rw [← formP_sub, hK]
    have hres : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → ∀ c, ‖restrLift σ' p c‖ < Real.exp κp :=
      fun p hp c => by rw [restrLift_apply]; exact hp _
    have hfan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
        AnalyticAt ℂ (fun s => h (restrLift σ' s)) p := fun p hp => by
      have hr1 : ∀ c, ‖restrLift σ' p c‖ < Real.exp κ₁ := fun c => (hres p hp c).trans hexp
      have hhan : AnalyticAt ℂ h (restrLift σ' p) :=
        AnalyticAt.comp_of_eq (hKan₁ _ hr1)
          ((field_analyticAt hG hPF (finT σ') hP U v hv hskew hadm₁ _ h𝔟 h𝔟s₁ CS _ hr1).sub
            (field_analyticAt hG hPF (finT σ') hP U v hv hskew hadm₁ 0 h0 h0s CS _ hr1)) rfl
      exact hhan.comp ((restrLift σ').analyticAt p)
    have hfF : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → ‖h (restrLift σ' p)‖ ≤ F := fun p hp => by
      have e : h (restrLift σ' p) = K ((paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT
            KT a₃ a₅ (extendParam (finT σ') (restrLift σ' p)) (Quad.move U v)
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
              (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
          (paramField hG S.mM n (centreYc S n mw hmw' hC C) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (finT σ') (restrLift σ' p)) (Quad.move U v)
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) 0)).val) := by
        rw [hhd]; dsimp only; rw [← formP_sub, hK]
      rw [e]; exact hKF₁ _ (hres p hp)
    rw [hfun]
    exact (parameter_expansion_open l (Finset.nodup_toList _)
      (fun i => Finset.mem_toList.2 (Finset.mem_univ i)) hκ1 _ hfan hfF).2.1 σ'
  have hσPC : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have h := hσ hc
    rw [hσ₀d, centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨h.1, h.2⟩
  exact key σ (GridMaps.finT_liftF (T := TT) hσ) hσPC hadm h𝔟s hKan hKF

/-- **The transports of a `G`-valued configuration are isometries**, so bounded by `2` on every path. -/
theorem ad_le_two_of_mem {n' : ℕ} [NeZero n'] {Ub : Config N n'} (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (γ' : List (Bond n')) (Z : Mat) : ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
  rw [SmallPlaquettes.norm_Ad_unitary G (WalkFamilies.hol_mem_G G fun t _ => WalkFamilies.val_mem_G G hUbG t)]
  linarith [norm_nonneg Z]

/-- **The terms of a constituent from a bound of its function at the fields with bounds, from the data on `Y(σ)`**
(see the module documentation). -/
theorem consTQ_bound_field_loc {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hgood : ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁ C K σ)
    -- the bounds of the field on `X`
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    {X : Set (Tor (ellT (TT).L (TT).mT))} {i : ℕ} (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT))
    (iX : ℕ) (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ iX)
    -- the transports of the configuration along the short paths of `X` are at most `2`
    (hAdU : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad (Ub.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - iX - 1) ≤ η)
    -- the bound of the function at the fields with bounds
    {F₀ : ℝ} (hKB : ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X i Ub β η H₀ → ‖K H₀‖ ≤ F₀) :
    ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A‖ ≤
      F₀ * Real.exp (-(κp - 1) * σ.card) := by
  obtain ⟨CS, hK, hKan⟩ := hgood
  have hσP : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have h := hσ hc
    rw [centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨h.1, h.2⟩
  -- the values of the fields lie in `𝔤^c`
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  have hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖ := fun γ' hγ hl Z => by
    rw [hUe]; exact hAdU γ' hγ hl Z
  refine consTQ_bound_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v K A hPF hc₁₂ hκ1 hκ₁
    hv hskew h𝔟 σ hσ hadm h𝔟s CS hK hKan fun t ht => ?_
  have ht' : ∀ c, ‖t c‖ < Real.exp κ₁ := fun c => (ht c).trans (Real.exp_lt_exp.2 hκ₁)
  have hFB := fieldBounds_decay hG hPF hC₁₉ hL hθ hr σ hσP U t v hv hskew hadm ht'
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    (fun c => h𝔟 c.val) h𝔟s hlayer hBb0 hBb hc1 hL9 hβ hN iX hj hAd
  rw [hUe] at hFB
  refine hKB _ (fun μ x => ?_) ⟨hFB.sup.trans hη, hFB.grad.trans hη, hFB.holder.trans hη⟩
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
    ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))

/-- **The cubes of `Y` outside the centre are parameter cubes of the centre**: a cube `c ∉ C` of `π_n` is not
covered by the cells of `C`, its centre lying in no other cell (`cells_inter`). -/
theorem sdiff_sub_centreSigma0 (hmn : S.mM + n ≤ (TT).mT + (TT).k) {Y C : Finset (Tor (ellT (TT).L (TT).mT))}
    (hY : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hCL : (C : Set (Tor (ellT (TT).L (TT).mT))) ⊆ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n)) :
    Y \ C ⊆ centreSigma0 S n mw hmw' hC hmn C := fun c hc => by
  obtain ⟨hcY, hcC⟩ := Finset.mem_sdiff.1 hc
  have hcL := hY hcY
  rw [centreSigma0, Finset.mem_filter]
  refine ⟨hcL, fun hsub => ?_⟩
  rw [Set.Finite.mem_toFinset] at hcL
  have hpos := piSide_pos (S := TT) S.mM n
  have hcc : c ∈ cell (piSide (S := TT) S.mM n) c := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  obtain ⟨c', hc'C, hc'⟩ := Set.mem_iUnion₂.1 (hsub hcc)
  have hne : c ≠ c' := fun e => hcC (e ▸ hc'C)
  have hK : 0 < 2 * (TT).L ^ ((TT).mT + (TT).k - (S.mM + n)) := by have := (TT).Lpos; positivity
  have h := (cells_inter hpos hK (RetainedSmallField.ellT_eq_gridSide (TT) hmn) hcL (hCL hc'C) hne hcc hc').1
  rw [sub_self, norm_zero] at h
  linarith

/-- **The centres of the constituents lie on the lattice of `π_n`.** -/
theorem consCc_lat (hmn : S.mM + n ≤ (TT).mT + (TT).k) (i : RetainedSmallField.ConsIdx S n) :
    ((consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc => by
  refine (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 ?_
  rcases i with ⟨τ, i⟩ | x
  · cases τ <;> exact hatCells_sub S n mw hmw' hC hmn _ hc
  · exact hatCells_sub S n mw hmw' hC hmn _ hc

end RetainedUnit
end CoreLean
