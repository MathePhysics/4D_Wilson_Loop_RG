import CoreLean.ParamFieldN
import CoreLean.MW2f3a
import CoreLean.WalkAverageCharts

/-!
# `prop:parameter-field`(vi): the covariance of the remainder of the constraint

The remainder `𝖢 = 𝖱 - 𝖫` of the constraint field at a layer bond `c` is covariant near `0` under a complex gauge
transformation `u` for which the averages of `V` and of `V^u` are in their charts (`Cseq_gauge_near`, from
`Bseq_gauge_chart` and `Qseq_gauge_chart`); on a preconnected set containing `0` on which both sides are holomorphic it
is covariant everywhere (`tripleSetRemainder_gauge`, the identity theorem). This is the step of the proof of
`prop:parameter-field`(vi), "the averages are formed from products of transports along paths and from logarithms and
exponentials of such products, by the holomorphic functional calculus, which commutes with conjugation; so they are
covariant under every complex gauge transformation for which they are defined at both configurations".
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages PairConcrete WalkLocal Filter Topology
  BlockFormDirichlet.LayerBump

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

omit [NeZero N] in
/-- The site of the covariance of a layer average is the initial point of the bond. -/
lemma uC_eq_initial (u : Fine → GLN) (b : SequenceIndex.LBond S) : SFCov.uC S u b = u (initialFine S b) := by
  unfold SFCov.uC
  rw [← ef_initialFine S b, ups_crd_ef S b.property.1 (initialFine_inLat S b)]

/-- `Ad_W` is holomorphic. -/
lemma analyticAt_Ad {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Mat} {x : E}
    (W : GLN) (hf : AnalyticAt ℂ f x) : AnalyticAt ℂ (fun y => Ad W (f y)) x := by
  unfold Ad
  exact (analyticAt_const.mul hf).mul analyticAt_const

/-- **The remainder of the constraint is covariant near `0`** in the charts of `V` and of `V^u`. -/
theorem Cseq_gauge_near (V : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (c : SequenceIndex.LBond S)
    (hg : SFCov.QGood1 (hS S) S.mT S.k V c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1))
    (hg' : SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    (fun A => RemainderLink.Cseq S (fun _ => True) logM (V.gauge u) c (AdF1 u A)) =ᶠ[𝓝 0]
      fun A => Ad (u (initialFine S c)) (RemainderLink.Cseq S (fun _ => True) logM V c A) := by
  have hB := Bseq_gauge_chart (hS S) S.mT S.k hn V u c.1.1 c.property.1 c.1.2.2 (crd S c.1.1 c.1.2.1) hg hg'
  have hs : Tendsto (fun A : Form1 N (SequenceAverages.N0 S) => aC S • A) (𝓝 0) (𝓝 0) := by
    have := (continuous_const_smul (aC S)).tendsto (0 : Form1 N (SequenceAverages.N0 S))
    rwa [smul_zero] at this
  filter_upwards [hs.eventually hB] with A hA
  have e : aC S • AdF1 u A = AdF1 u (aC S • A) := by
    funext μ z; simp only [AdF1, Pi.smul_apply, Ad_smul]
  have hR : remMap S (fun _ => True) logM (V.gauge u) c (AdF1 u A) =
      Ad (u (initialFine S c)) (remMap S (fun _ => True) logM V c A) := by
    change Bseq (hS S) S.mT S.k (fun _ => True) logM (V.gauge u) (aC S • AdF1 u A) c.1.1 c.1.2.2
        (crd S c.1.1 c.1.2.1) =
      Ad (u (initialFine S c)) (Bseq (hS S) S.mT S.k (fun _ => True) logM V (aC S • A) c.1.1 c.1.2.2
        (crd S c.1.1 c.1.2.1))
    have hu := uC_eq_initial u c
    unfold SFCov.uC at hu
    rw [e, hA, hu]
  have hQ := SFCov.Qseq_gauge_chart S V u (fun l _ => hn l) A c hg hg'
  rw [uC_eq_initial] at hQ
  simp only [RemainderLink.Cseq, RemainderLink.Lseq_apply, hR, hQ, Ad_sub, Ad_smul]

/-- **The remainder on the rows of a set is covariant** on a preconnected set containing `0` on which both sides are
holomorphic (the identity theorem with `Cseq_gauge_near`). -/
theorem tripleSetRemainder_gauge (Z : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (u : Fine → GLN) (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (b : retainedTripleSetRows Z)
    (hg : SFCov.QGood1 (hS S) S.mT S.k V b.val.1.1 b.val.1.2.2 (crd S b.val.1.1 b.val.1.2.1))
    (hg' : SFCov.QGood1 (hS S) S.mT S.k (V.gauge u) b.val.1.1 b.val.1.2.2 (crd S b.val.1.1 b.val.1.2.1))
    {Ω : Set (Form1 N (SequenceAverages.N0 S))} (hΩ : IsPreconnected Ω) (h0 : 0 ∈ Ω)
    (hR : AnalyticOnNhd ℂ (fun A => retainedTripleSetRemainder Z V A b) Ω)
    (hR' : AnalyticOnNhd ℂ (fun A => retainedTripleSetRemainder Z (V.gauge u) (AdF1 u A) b) Ω) :
    ∀ A ∈ Ω, retainedTripleSetRemainder Z (V.gauge u) (AdF1 u A) b =
      Ad (u (initialFine S b.val)) (retainedTripleSetRemainder Z V A b) := by
  have hR'' : AnalyticOnNhd ℂ (fun A => Ad (u (initialFine S b.val)) (retainedTripleSetRemainder Z V A b)) Ω :=
    fun A hA => analyticAt_Ad _ (hR A hA)
  have hnear : (fun A => retainedTripleSetRemainder Z (V.gauge u) (AdF1 u A) b) =ᶠ[𝓝 0]
      fun A => Ad (u (initialFine S b.val)) (retainedTripleSetRemainder Z V A b) := by
    filter_upwards [Cseq_gauge_near V u hn b.val hg hg'] with A hA
    simp only [retainedTripleSetRemainder, hA, Ad_smul]
  exact fun A hA => hR'.eqOn_of_preconnected_of_eventuallyEq hR'' hΩ h0 hnear hA

end WalkFamilies
end CoreLean
