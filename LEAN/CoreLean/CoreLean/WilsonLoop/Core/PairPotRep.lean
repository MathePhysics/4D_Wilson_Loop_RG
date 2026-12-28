module

public import CoreLean.WilsonLoop.Core.PairLocality
public import CoreLean.WilsonLoop.Core.InnerVanishing

@[expose] public section

/-!
# The potentials at two quadruples of one pair

Core (`BALABAN_CORE.tex`), `prop:r-potentials-pairs`(i) for the trivial transformation: the hypotheses on the terms and the potentials `𝐕_𝐑(Y; q, A)` depend on the
quadruple through its pair only: the configuration, and the second entry at the interior bonds.

* `PairPotSetting.of_samePair`: the hypotheses at a second quadruple with the same pair.
* `PairPotSetting.pairPot_samePair`: the potentials.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U₁ U₂ : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v₁ v₂ : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) × Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) × Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)} {α Bb κ η cζ : ℝ}
  {ϱ : Fin (n + 1) → ℝ} {T : Finset (FinerIdx hj.le)} {P : FinerIdx hj.le → BaseForms N S} {m : MoveNums}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {Y : Finset (scaleGrid S n).Idx}

/-- **The hypotheses of `prop:r-potentials-pairs` at a second quadruple** with the same configuration and, on the sets of the terms, the same second entry at the
interior bonds. -/
theorem PairPotSetting.of_samePair (h : PairPotSetting O U₁ v₁ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y) (hU : (Quad.move U₂ v₂).U = (Quad.move U₁ v₁).U)
    (hJ : ∀ i ∈ T, ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → (Quad.move U₂ v₂).J μ x = (Quad.move U₁ v₁).J μ x) (hv : LieCQuad G v₂)
    (hs : ∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) ((TT).ef ⁻¹' gset S n Y) (Quad.move U₂ v₂))
    (hn : FieldNums O (Quad.move U₂ v₂) g A Bb) : PairPotSetting O U₂ v₂ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y where
  simple := h.simple
  data i hi hiY := by
    have hd := h.data i hi hiY
    refine ⟨hv, hs, by rw [Finset.union_sdiff_of_subset hiY]; exact hadm, fun W hW => ?_, hd.disj⟩
    have e : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₂ v₂) A = rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A := by
      unfold rowsQ; rw [hU]
    rw [e]; exact hd.small W hW
  nums := hn
  L11 := h.L11
  β_le := h.β_le
  Lω := h.Lω
  V_mem := h.V_mem
  α_nonneg := h.α_nonneg
  α_le := h.α_le
  pair i hi := by rw [hU]; exact h.pair i hi
  layer := h.layer
  good := h.good
  term i hi := by
    have ht := h.term i hi
    exact { ht with
      cfg := fun μ x hx => (congrFun (congrFun hU μ) x).trans (ht.cfg μ x hx)
      second := fun μ x hx => (hJ i hi μ x hx).trans (ht.second μ x hx) }
  ϱ_nonneg := h.ϱ_nonneg
  η_pos := h.η_pos
  η_lt := h.η_lt
  η₀_le := h.η₀_le
  cζ_nonneg := h.cζ_nonneg
  zeta := h.zeta

/-- **The potentials at two quadruples of one pair** (`prop:r-potentials-pairs`(i)). The bound of the rows leaves room for the comparison. -/
theorem PairPotSetting.pairPot_samePair (h : PairPotSetting O U₁ v₁ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y)
    (h₂ : PairPotSetting O U₂ v₂ g A V A' α T P 𝔇 f m κ Bb η cζ ϱ Y) (hκ : 0 < κp) (hmM : 3 ≤ mw) (hle : G.carrier ≤ G.complexified)
    (hq : VOk G (Quad.move U₁ v₁)) (hq₂ : VOk G (Quad.move U₂ v₂)) (hU : (Quad.move U₂ v₂).U = (Quad.move U₁ v₁).U)
    (hJ : ∀ μ x, IsInteriorBond (TT) ((TT).ef ⁻¹' gset S n Y) μ x → (Quad.move U₂ v₂).J μ x = (Quad.move U₁ v₁).J μ x)
    (hJT : ∀ i ∈ T, ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x → (Quad.move U₂ v₂).J μ x = (Quad.move U₁ v₁).J μ x)
    (h16 : ∀ i ∈ T, i.hat ⊆ Y → 16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
      (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
        (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
          (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A)) ≤ c₁₂) :
    layerPot O (Quad.move U₂ v₂) g A T (fun i => pairFn hG (quadPair (Quad.move U₂ v₂)) (f i)) h₂.layerSetting.conn_reads Y =
      layerPot O (Quad.move U₁ v₁) g A T (fun i => pairFn hG (quadPair (Quad.move U₁ v₁)) (f i)) h.layerSetting.conn_reads Y := by
  have hg : (Quad.move U₁ v₁).gauge (fun _ => 1) = Quad.move U₁ v₁ := Quad.gauge_one _
  have e : rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₂ v₂) A = rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A := by
    unfold rowsQ; rw [hU]
  refine layerPot_transform_pair (u := fun _ => 1) h.layerSetting hκ hmM h₂.layerSetting hle (fun _ => G.carrier.one_mem) hq hq₂
    (fun μ x _ _ => (congrFun (congrFun hU μ) x).trans (congrArg (fun q : Quad (TT) N => q.U μ x) hg).symm)
    (fun μ x hx => (hJ μ x hx).trans (congrArg (fun q : Quad (TT) N => q.J μ x) hg).symm) h16
    (fun i _ _ b => by rw [e]; exact (Ad_one _).symm) fun i hi _ H _ s _ _ _ => ?_
  rw [AdF1_one]
  exact (h.term i hi).reads.pairMove (fun μ x _ => congrFun (congrFun hU μ) x) (hJT i hi) fun _ _ _ => rfl

end CoreLean.WilsonLoop

end
