module

public import CoreLean.WilsonLoop.Core.StepCollected
public import CoreLean.WilsonLoop.Core.StepTorusFamilies

/-!
# The second family of regular terms of a step is continuous in the couplings

Core (`BALABAN_CORE.tex`), `thm:collected-step`(iv): if the families and the numbers depend continuously on a parameter, the old terms at every real pair at which they are defined, then
`𝐄_c^{(n+1)} = 𝐄_g^{(n+1)} + Σ_{m_j = n+1} 𝐄'_j` is continuous in the parameter at every real pair of its class.

* `IsStepClass.gain_add_continuous`: the statement in the setting of `collected_step`, on the classes `𝔠 j` of the second family.
* `StepWorld.collected_continuous`: **the statement for the second family which a step of the density forms** (`TorusStep.Ec`), on the open class of the scale `n + 1`, which contains the pairs of the constructions.
-/

@[expose] public section

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedGauge RetainedUnit RetainedVariational RetainedSmallField PairConcrete
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`thm:collected-step`(iv)** in the setting of `collected_step`: `X₀ t` are the steps without and `X₁ t` those with the second family, on the classes `𝔠 j`, for couplings which are continuous in the
parameter `t` (`Couplings.Cont`; for the sum of two families `Couplings.Cont.line`), and `Tr t` is the sum of the collected families. -/
theorem IsStepClass.gain_add_continuous {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρr : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρr α₀ α₁ E₀}
    {𝔠 : ∀ j, j ≤ n + 1 → TermClass 𝒢.Q j α₀ α₁} (h𝔠 : IsStepClass 𝒢 𝔠) (hcont : GainCont 𝒢 𝒱) {Pm : Type} [MetricSpace Pm] {𝒞₀ 𝒞₁ : Pm → StepCouplings ρr 𝒢 α₀ α₁ E₀}
    (X₀ : ∀ t, FluctStep 𝔫 𝒢 (𝒞₀ t)) (X₁ : ∀ t, FluctStep 𝔫 𝒢 (𝒞₁ t)) (h₀ : Couplings.Cont 𝒢 𝒞₀) (h₁ : Couplings.Cont 𝒢 𝒞₁) (hfull : ∀ t j, ((𝒞₀ t).T j).IsFull)
    (hdom : ∀ t j, ∀ hj : j ≤ n, ((𝒞₁ t).T j).dom = (𝔠 j (Nat.le_succ_of_le hj)).toTermDomain) {c : StepCut (Bd 𝒢.S n) 𝔫.εf} (hcut₀ : ∀ t, (X₀ t).cut = c) (hcut₁ : ∀ t, (X₁ t).cut = c)
    (hχ : ∀ b, ∀ᵐ s ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 0 < s → ContinuousAt (c.χ b) s) {Tr : Pm → TermFamily (N := N) 𝒢.S} {Z : Set 𝒢.Tr} (hZ : IsLocDomain 𝒢.S (n + 1) Z)
    {q : RetainedSmallField.PairOn (N := N) 𝒢.S Z} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S Z) N} (hq : (q, U) ∈ (𝔠 (n + 1) le_rfl).over Z)
    (hq₁ : ∀ b, q.1 b ∈ G.carrier) (hq₂ : ∀ b, q.2 b ∈ G.lie) (z : 𝒢.Tr) (hTr : Continuous fun t => Tr t Z q z) :
    Continuous fun t => gain (X₀ t) (X₁ t) 𝒱 𝒢.Q.Br 𝒢.Q.one_le_Br Z q z + Tr t Z q z := by
  obtain ⟨A', hA'⟩ := (𝔠 (n + 1) le_rfl).rep Z q U hq
  exact (hcont X₀ X₁ h₀ h₁ hcut₀ hcut₁ hχ Z hZ q U A' hA' (fun t => pairArgs_of_isFull 𝒢.OD (hfull t) Z q U)
    (fun t => (h𝔠.isArgClass (hdom t)).pairArgs hZ hq) hq₁ hq₂ z).add hTr

variable [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)}

/-- **`thm:collected-step`(iv) for the second family `𝐄_c^{(n+1)}` of a step of the density** (`TorusStep.Ec`): the gain of the steps `X₀ t`, `X₁ t` on the torus, whose couplings are continuous in the parameter
`t`, and the `𝐑`-terms `f t` which the step collects, defined on the sets of the families `Rf` and continuous at every real pair at which they are defined. The sum is continuous at every real pair of the open
class of the scale `n + 1`. -/
theorem StepWorld.collected_continuous (𝒲 : StepWorld Φ) (𝒯 : 𝒲.Torus n) (htor : 𝒯.geo.IsTorus) (hε : 𝒯.geo.D.ε₁ = 0) {Pm : Type} [MetricSpace Pm]
    {𝒞₀ 𝒞₁ : Pm → StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁} (h₀ : Couplings.Cont 𝒯.geo 𝒞₀) (h₁ : Couplings.Cont 𝒯.geo 𝒞₁) (hfull : ∀ t j, ((𝒞₀ t).T j).IsFull)
    (hargs : ∀ t j, 1 ≤ j → j ≤ n → (fun X => ((𝒞₁ t).T j).dom.arg X) = moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j))
    (X₀ : ∀ t, FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo (𝒞₀ t)) (X₁ : ∀ t, FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo (𝒞₁ t))
    (hcut₀ : ∀ t b s, (X₀ t).cut.χ b s = if s < Φ.s.ϑ n then 1 else 0) (hcut₁ : ∀ t b s, (X₁ t).cut.χ b s = if s < Φ.s.ϑ n then 1 else 0)
    {f : Pm → ∀ j (hj : j ≤ C.k) X, PairOn N ((Rf j hj).sites X) → ℂ} (hf : ∀ j hj X, ∀ q ∈ (Rf j hj).domain X, q.IsReal G → Continuous fun t => f t j hj X q)
    {F : Finset (C.pi (n + 1) hk).Idx} (hF : IsLocDomain Φ.D₀.toSeqDom (n + 1) (C.toTorus ((C.pi (n + 1) hk).unionSites F))) {q : PairOn N ((C.pi (n + 1) hk).unionSites F)}
    (hq : q ∈ overPairs (torusOver Φ.D₀ hk (Φ.openOver Rf (n + 1))) F) (hr : q.IsReal G) (z : (C.cells (n + 1) hk).Idx) :
    Continuous fun t => ((regularFamilyOf Φ.D₀ hk (gain (𝒢 := 𝒯.geo) (X₀ t) (X₁ t)
        (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq)).realPart +
      RegularFamily.sum fun j : Fin n => if h : (j + 1 : ℕ) + Φ.c.collection.depth C
          (j + 1) = n + 1 then
        ((Rf (j + 1) (j.2.trans hk)).withFun (f t (j + 1) (j.2.trans hk))).collectedInto h hk else
            ⟨fun _ _ _ => 0⟩) F q z := by
  refine Continuous.add ?_ ?_
  · -- the gain
    rcases isEmpty_or_nonempty Pm with hP | ⟨⟨t₀⟩⟩
    · exact continuous_iff_continuousAt.2 fun t => isEmptyElim t
    obtain ⟨U, hU⟩ := hq
    obtain ⟨A', hA'⟩ := hU.2
    have hcut : ∀ {𝒞 𝒞' : StepCouplings Φ.ref 𝒯.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁} (X : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo 𝒞) (X' : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) 𝒯.geo 𝒞'),
        (∀ b s, X.cut.χ b s = X'.cut.χ b s) → X.cut = X'.cut := fun X X' h => by
      have ext : ∀ c c' : StepCut (Bd 𝒯.geo.S n) (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf, c.χ = c'.χ → c = c' := by
        rintro ⟨χ, h1, h2, h3, h4, h5⟩ ⟨χ', h1', h2', h3', h4', h5'⟩ e
        obtain rfl : χ = χ' := e
        rfl
      exact ext _ _ (funext fun b => funext fun s => h b s)
    have hχ : ∀ b, (X₀ t₀).cut.χ b = fun s => if s < Φ.s.ϑ n then 1 else 0 := fun b => funext fun s => hcut₀ t₀ b s
    obtain ⟨-, H⟩ := 𝒲.steps n (5 / 3 * Φ.s.ϑ n) (𝒲.thr_pos n hk) (𝒲.thr_le n hk)
    obtain ⟨-, -, -, K, -⟩ := H 𝒯.geo _ (X₀ t₀) (hfull t₀) htor rfl hε ⟨_, hχ⟩
    have key := K X₀ X₁ h₀ h₁ (c := (X₀ t₀).cut) (fun t => hcut _ _ fun b s => (hcut₀ t b s).trans (hcut₀ t₀ b s).symm)
      (fun t => hcut _ _ fun b s => (hcut₁ t b s).trans (hcut₀ t₀ b s).symm) (fun b => by
        rw [hχ b]
        filter_upwards [MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton (Φ.s.ϑ n))] with s hs _
        rcases lt_or_gt_of_ne (show s ≠ Φ.s.ϑ n from hs) with h | h
        · exact continuousAt_const.congr (by filter_upwards [Iio_mem_nhds h] with s hs using (ite_eq_left hs).symm)
        · exact continuousAt_const.congr (by filter_upwards [Ioi_mem_nhds h] with s hs using (ite_eq_right (not_lt.2 (le_of_lt hs))).symm))
      _ hF _ _ A' hA' (fun t => pairArgs_of_isFull 𝒯.geo.OD (hfull t) _ _ _)
      (fun t j Y _ hm hY => by
        rw [show ((𝒞₁ t).T j).dom.arg Y = _ from congrFun (hargs t j hm.1 hm.2.1) Y]
        exact (mem_pairClass.1 hU.1).2 j (Nat.lt_succ_of_le hm.2.1) hm.1 Y hY hm.2.2.2.1)
      (fun b => (hr _).1) (fun b => (hr _).2) (C.emb ((C.cells (n + 1) hk).centre z))
    refine (Complex.continuous_ofReal.comp (Complex.continuous_re.comp key)).congr fun t => ?_
    exact (RegularFamily.realPart_of_isReal (regularFamilyOf Φ.D₀ hk (gain (𝒢 := 𝒯.geo) (X₀ t) (X₁ t) (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq)) hr z).symm
  · -- the collected terms
    simp only [RegularFamily.sum]
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs with h
    · exact RTermFamily.collectedInto_continuous (hf _ _) h hk F (StepFrame.overPairs_subset_fullPairs (j.2.trans hk) hk (Nat.le_add_left 1 j) h F hq) hr z
    · exact continuous_const

end CoreLean.WilsonLoop

end
