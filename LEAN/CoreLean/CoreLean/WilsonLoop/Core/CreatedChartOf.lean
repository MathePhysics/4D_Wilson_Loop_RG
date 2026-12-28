module

public import CoreLean.WilsonLoop.Core.CreatedSettingOf
public import CoreLean.WilsonLoop.Core.MoveFamilies
public import CoreLean.WilsonLoop.Core.PairArgsClass

@[expose] public section

/-!
# The domain of the new term

`lem:space-bounds` and `thm:step-density`(iii) (Core, `BALABAN_CORE.tex`): a pair of the space on the set of `Z` whose moved pairs lie in the domains of
the old terms lies in the domain of the new term `𝐑^{(n+1)}(Z, ·)`, with a neighbourhood in the coordinates `(A', 𝐉)`.

* `FluctStep.Radii.mono`: the radii can be decreased.
* `FluctStep.nonempty_createdChart`: the chart at a pair with given forms.
* `FluctStep.CreatedInput.MovesOver`, `FluctStep.mem_createdDom_of_movesOver`: the condition on the moved pairs, and the statement for all pairs.
-/

open Set Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid RetainedVariational LatticePaths RelativeAverage
open CoreLean.WilsonLoop (pairForms BaseForms FinerIdx MovesInto matLine matLine_real)

variable {N : ℕ} [NeZero N]

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞}

/-- The radii can be decreased. -/
theorem Radii.mono {Br a₀ a₁ b₀ b₁ : ℝ} (h : X.Radii Br a₀ a₁) (hBr : 1 ≤ Br) (h0 : 0 < b₀) (h1 : 0 < b₁) (h2 : b₀ ≤ a₀) (h3 : b₁ ≤ a₁) :
    X.Radii Br b₀ b₁ where
  pos₀ := h0
  pos₁ := h1
  sum := by
    have h4 := mul_le_mul_of_nonneg_left h2 (zero_le_one.trans hBr)
    exact lt_of_le_of_lt (by linarith only [h4, h3]) h.sum
  six := by linarith only [h.six, h2]
  two := by linarith only [h.two, h3]
  four := by
    have hα₁ : 0 < α₁ := by
      have hL : (0 : ℝ) < R₀.L := by exact_mod_cast R₀.Lpos
      exact pos_of_mul_pos_right ((mul_pos (by norm_num) h.pos₁).trans_le h.two) hL.le
    rcases le_total 0 (4 * 𝔫.C₁₈ * (R₀.L : ℝ) ^ mM) with hc | hc
    · exact (mul_le_mul_of_nonneg_left h2 hc).trans h.four
    · exact (mul_nonpos_of_nonpos_of_nonneg hc h0.le).trans hα₁.le

variable {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {I : X.CreatedInput O}
  {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx}

/-- **The chart at a pair of the space** (`lem:space-bounds`). The moved pairs over the pair lie in the domains of the old terms; `K` and `ψ` are real if the
pair is. -/
theorem nonempty_createdChart (hI : I.IsReady) (hcl : ∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X) (hle : G.carrier ≤ G.complexified) (hGc : IsClosed G.mats) {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br)
    {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) (hrI : I.RadiiLe Br (2 * a₀) (2 * a₁)) {r : ℝ} (hlog : G.IsLogRadius r) (htA : Real.exp I.m.tA - 1 ≤ r)
    (hr1 : Real.exp (2 * a₁) - 1 ≤ r) (hsm : a₁ < 1 / 1024) (hZ : Z ⊆ X.ΛF)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p)
    (harg : PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U)
    (hD : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ (A₂ : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ)
      (q₂ : PairOn (N := N) 𝒢.S (X.gs Z)), (∀ b, A₂ b ∈ G.lieC) → (∀ b, ‖A₂ b - A' b‖ ≤ r) →
      (∀ b, q₂.1 b = expU ((Complex.I * PairConcrete.aC 𝒢.S) • A₂ b) * U b) →
      DerivedBounds 𝒢.S 𝒢.Q.P 𝒢.Q.mc 𝒢.Q.mc_le 𝒢.Q.m₁_le (n + 1) (X.gs Z) (a₀ + δ)
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U) (pairConfig 𝒢.S q₂))
    (hreal : (∀ b, A' b ∈ G.lie) → (∀ b, (innerPair q).2 b ∈ G.lie) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x → K μ ν x ∈ G.lie) ∧
        ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), ψ x ∈ G.lie)
    (hm : ∀ i ∈ I.on Z, MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (3 * I.m.tJ) (X.Ur U) (I.𝔇 i) (pairForms 𝒢.S (X.gs Z) A' K ψ p)) : Nonempty (CreatedChart I Z q) := by
  have h' := h.innerPair
  obtain ⟨ε₀, hε₀, hR₀⟩ := hR.room hBr
  have p0 := hR.pos₀
  have p1 := hR.pos₁
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = min ε₀ (min a₀ a₁) := ⟨_, rfl⟩
  have hε : 0 < ε := hεd ▸ lt_min hε₀ (lt_min p0 p1)
  have e0 : ε ≤ ε₀ := hεd ▸ min_le_left _ _
  have e1 : ε ≤ a₀ := hεd ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e2 : ε ≤ a₁ := hεd ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hRε : X.Radii Br (a₀ + ε) (a₁ + ε) := hR₀.mono hBr (add_pos p0 hε) (add_pos p1 hε) (by linarith only [e0]) (by linarith only [e0])
  have hN : 2 * (𝒢.S.L ^ n + 2) < SequenceAverages.N0 𝒢.S := by
    have h3 : 𝒢.S.L ^ n ≤ 𝒢.S.L ^ (n + 1) := Nat.pow_le_pow_right 𝒢.S.Lpos (Nat.le_succ n)
    have := X.two_lt
    omega
  have hV : ∀ μ x, X.Ur U μ x ∈ G.carrier := X.Ur_mem h.rep.real_mem
  -- the coordinates of the pair
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = h'.rep.coord := ⟨_, rfl⟩
  have hin : innerC hG 𝒢.S (X.gs Z) c₀ = c₀ := by
    refine Prod.ext rfl (funext fun b => ?_)
    rw [innerC_snd]
    split_ifs with hb
    · rfl
    · refine Subtype.ext ?_
      rw [hc₀]
      exact (ite_eq_right hb : (if InnerBond b then q.2 b else 0) = 0).symm
  have hT : Tendsto (innerC hG 𝒢.S (X.gs Z)) (𝓝 c₀) (𝓝 c₀) := by
    have h1 := (innerC hG 𝒢.S (X.gs Z)).continuous.tendsto c₀
    rwa [hin] at h1
  have hAc : Continuous fun c : PairTerms.PCX hG 𝒢.S (X.gs Z) => formValue 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) :=
    ((PairTerms.formValueL 𝒢.S (X.gs Z)).comp (PairTerms.coordA hG 𝒢.S (X.gs Z))).continuous
  have hJc : Continuous fun c : PairTerms.PCX hG 𝒢.S (X.gs Z) => formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) c) :=
    ((PairTerms.formValueL 𝒢.S (X.gs Z)).comp (PairTerms.coordJ hG 𝒢.S (X.gs Z))).continuous
  have hAm : ∀ (c : PairTerms.PCX hG 𝒢.S (X.gs Z)) b, PairTerms.coordA hG 𝒢.S (X.gs Z) c b ∈ G.lieC := fun c b => (GaugeGroup.mem_lieCSubmodule hG).1 (c.1 b).2
  have hJm : ∀ (c : PairTerms.PCX hG 𝒢.S (X.gs Z)) b, PairTerms.coordJ hG 𝒢.S (X.gs Z) c b ∈ G.lieC := fun c b => (GaugeGroup.mem_lieCSubmodule hG).1 (c.2 b).2
  -- (a) the pairs near it are represented
  have E1 := StepGeometry.stepRep_eventually h' hε (hD ε hε)
  rw [← hc₀] at E1
  -- (b) their moved pairs lie in the domains of the old terms
  obtain ⟨pf, hpf⟩ : ∃ pf : PairTerms.PCX hG 𝒢.S (X.gs Z) → Form1 N (SequenceAverages.N0 𝒢.S), pf = fun c =>
    p + (formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) c) - formValue 𝒢.S (X.gs Z) (innerPair q).2) := ⟨_, rfl⟩
  have hz0 : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).zero_mem
  have hlie : ∀ c, (pairForms 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) K ψ (pf c)).IsLieC G := fun c => by
    refine ⟨fun μ x => PairTerms.formValue_mem (hAm c) μ x, fun μ ν x => ?_, fun x => ?_, fun μ x => ?_⟩
    · show (if μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x then K μ ν x else 0) ∈ G.lieC
      split_ifs with hx
      · exact h.div.K_mem μ ν x hx.1 hx.2
      · exact hz0
    · show (if x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z) then ψ x else 0) ∈ G.lieC
      split_ifs with hx
      · exact h.div.ψ_mem x hx
      · exact hz0
    · show (if IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x then pf c μ x else 0) ∈ G.lieC
      split_ifs with hx
      · rw [hpf]
        exact (GaugeGroup.lieCSubmodule hG).add_mem (h.div.p_mem μ x hx)
          ((GaugeGroup.lieCSubmodule hG).sub_mem (PairTerms.formValue_mem (hJm c) μ x) (PairTerms.formValue_mem h'.rep.second_mem μ x))
      · exact hz0
  have E2 : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ I.on Z, MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (3 * I.m.tJ) (X.Ur U) (I.𝔇 i)
      (pairForms 𝒢.S (X.gs Z) (PairTerms.coordA hG 𝒢.S (X.gs Z) c) K ψ (pf c)) := by
    refine (Filter.eventually_all_finset _).2 fun i hi => ?_
    refine (hI.old i (CreatedInput.mem_on.1 hi).1).eventually_movesInto X.lieC hV hN hAc.continuousAt ?_ hlie ?_
    · refine Continuous.continuousAt (continuous_pi fun μ => continuous_pi fun x => ?_)
      show Continuous fun c => if IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ x then pf c μ x else 0
      split_ifs
      · rw [hpf]
        exact continuous_const.add (((continuous_apply x).comp ((continuous_apply μ).comp hJc)).sub continuous_const)
      · exact continuous_const
    · have e : pf c₀ = p := by
        rw [hpf, hc₀]
        exact (congrArg (p + ·) (sub_self _)).trans (add_zero p)
      rw [e, hc₀]
      exact hm i hi
  -- (c) their forms are real if they are
  have E3 : ∀ᶠ c in 𝓝 c₀, (∀ b, PairTerms.coordA hG 𝒢.S (X.gs Z) c b ∈ G.lie) → (∀ b, PairTerms.coordJ hG 𝒢.S (X.gs Z) c b ∈ G.lie) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) μ ν x → K μ ν x ∈ G.lie) ∧
        ∀ x ∈ RetainedSmallField.fineSet 𝒢.S (X.gs Z), ψ x ∈ G.lie := by
    have hcl : IsClosed {c : PairTerms.PCX hG 𝒢.S (X.gs Z) | (∀ b, PairTerms.coordA hG 𝒢.S (X.gs Z) c b ∈ G.lie) ∧
        ∀ b, PairTerms.coordJ hG 𝒢.S (X.gs Z) c b ∈ G.lie} := by
      refine IsClosed.and ?_ ?_
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun b => (GaugeGroup.isClosed_lie hGc).preimage ((continuous_apply b).comp (PairTerms.coordA hG 𝒢.S (X.gs Z)).continuous)
      · simp only [Set.ofPred_forall]
        exact isClosed_iInter fun b => (GaugeGroup.isClosed_lie hGc).preimage ((continuous_apply b).comp (PairTerms.coordJ hG 𝒢.S (X.gs Z)).continuous)
    by_cases hr : (∀ b, PairTerms.coordA hG 𝒢.S (X.gs Z) c₀ b ∈ G.lie) ∧ ∀ b, PairTerms.coordJ hG 𝒢.S (X.gs Z) c₀ b ∈ G.lie
    · rw [hc₀] at hr
      exact Eventually.of_forall fun _ _ _ => hreal hr.1 hr.2
    · exact (hcl.isOpen_compl.eventually_mem hr).mono fun c hc a b => absurd ⟨a, b⟩ hc
  -- (d) the restrictions of the pairs are arguments of the classes of the old terms
  have E4 : ∀ᶠ c in 𝓝 c₀, PairArgs 𝒢.OD 𝒞.T (X.gs Z) (PairTerms.mkPair hG 𝒢.S U c) U :=
    WilsonLoop.pairArgs_mkPair_nhds hcl 𝒢.step.lt_k.le Set.Subset.rfl hle h.rep.real_mem
      (by rw [hc₀, h'.rep.mkPair_coord]; exact WilsonLoop.pairArgs_innerPair hcl Set.Subset.rfl harg)
  obtain ⟨W, hW, hWo, hWc⟩ := eventually_nhds_iff.1 (hT.eventually (E1.and (E2.and (E3.and E4))))
  let E : (Fin (Module.finrank ℂ (PairTerms.PCX hG 𝒢.S (X.gs Z))) → ℂ) ≃L[ℂ] PairTerms.PCX hG 𝒢.S (X.gs Z) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℂ)
  let e : (Fin (Module.finrank ℂ (PairTerms.PCX hG 𝒢.S (X.gs Z))) → ℂ) →L[ℂ] PairTerms.PCX hG 𝒢.S (X.gs Z) :=
    (innerC hG 𝒢.S (X.gs Z)).comp E.toContinuousLinearMap
  let f : X.RepFam Z _ (E ⁻¹' W) :=
    { isOpen := hWo.preimage E.continuous
      Br := Br
      hBr := hBr
      le_Br := hQ
      a₀ := a₀ + ε
      a₁ := a₁ + ε
      radii := hRε
      U := U
      q := fun y => PairTerms.mkPair hG 𝒢.S U (e y)
      A' := fun y => PairTerms.coordA hG 𝒢.S (X.gs Z) (e y)
      K := fun _ => K
      ψ := fun _ => ψ
      p := fun y => p + (formValue 𝒢.S (X.gs Z) (PairTerms.coordJ hG 𝒢.S (X.gs Z) (e y)) - formValue 𝒢.S (X.gs Z) (innerPair q).2)
      hA := fun y _ => ((PairTerms.coordA hG 𝒢.S (X.gs Z)).analyticAt _).comp (e.analyticAt y)
      hK := fun _ _ => analyticAt_const
      hψ := fun _ _ => analyticAt_const
      hp := fun y _ => analyticAt_const.add ((((PairTerms.formValueL 𝒢.S (X.gs Z)).comp
        (PairTerms.coordJ hG 𝒢.S (X.gs Z))).analyticAt _).comp (e.analyticAt y) |>.sub analyticAt_const)
      rep := fun y hy => (hW _ hy).1
      args := fun y hy => (hW _ hy).2.2.2 }
  have hrI' : I.RadiiLe f.Br f.a₀ f.a₁ := by
    have hc : 0 ≤ 6 * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * Br := by have := zero_le_one.trans hBr; positivity
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, (mul_le_mul_of_nonneg_left ?_ hc).trans hrI.tA⟩
    · exact le_trans (show a₀ + ε ≤ 2 * a₀ by linarith only [e1]) hrI.tJ₀
    · exact le_trans (show a₁ + ε ≤ 2 * a₁ by linarith only [e2]) hrI.tJ₁
    · exact le_trans (show a₀ + ε ≤ 2 * a₀ by linarith only [e1]) hrI.α₀
    · exact le_trans (show a₁ + ε ≤ 2 * a₁ by linarith only [e2]) hrI.α₁
    · exact le_trans (show a₀ + ε ≤ 2 * a₀ by linarith only [e1]) hrI.b₀
    · exact le_trans (show a₁ + ε ≤ 2 * a₁ by linarith only [e2]) hrI.b₁
    · show a₀ + ε ≤ 2 * a₀
      linarith only [e1]
  have hfr : ∀ z ∈ E ⁻¹' W, 𝒢.PairReal (f.q z) → (f.forms z).IsReal G := fun z hz hq => by
    have hS := (hW _ hz).1
    have hr' : ∀ M : Matrix (Fin N) (Fin N) ℂ, ‖M‖ ≤ 2 * a₁ → expU (Complex.I • M) ∈ G.carrier → M ∈ G.lie := fun M h1 h2 =>
      hlog.mem_lie_of_expU_mem h2 ((sub_le_sub_right (Real.exp_le_exp.2 h1) 1).trans hr1)
    have hn : ∀ b, ‖PairConcrete.aC 𝒢.S • PairTerms.coordA hG 𝒢.S (X.gs Z) (e z) b‖ ≤ 2 * a₁ := fun b =>
      (hS.norm_form_le b).trans (by linarith only [e2])
    obtain ⟨hK, hψ⟩ := (hW _ hz).2.2.1 (hS.form_real hq hr' hn) hq.2
    exact hS.isReal hq hr' hn hK hψ
  have hE0 : E (E.symm c₀) = c₀ := E.apply_symm_apply c₀
  refine ⟨⟨_, E, E ⁻¹' W, f.createdFam hI hZ hrI' hlog htA (fun z hz i hi => ?_) hfr, E.symm c₀, ?_, fun z _ => rfl, ?_, fun b => ?_, hrI'.b₀, hrI'.b₁⟩⟩
  · have h1 := (hW _ hz).2.1 i hi
    rw [hpf] at h1
    exact h1
  · show E (E.symm c₀) ∈ W
    rw [hE0]; exact hWc
  · show PairTerms.mkPair hG 𝒢.S U (innerC hG 𝒢.S (X.gs Z) (E (E.symm c₀))) = innerPair q
    rw [hE0, hin, hc₀]
    exact h'.rep.mkPair_coord
  · rw [hE0, hc₀]
    exact (h.norm_form_le b).trans_lt hsm

/-- **The moved pairs over a pair with the gauge field `U` and the field `A'` lie in the domains of the old terms**: for each of these terms there are forms
over `U` with the field `A'` and the second entry of the pair on the set of the term, for which the condition `MovesInto` holds. -/
def CreatedInput.MovesOver (I : X.CreatedInput O) (Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx) (q : PairOn (N := N) 𝒢.S (X.gs Z))
    (U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N) (A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ i ∈ I.on Z, ∃ P : BaseForms N 𝒢.S,
    (∀ μ, ∀ x ∈ bondsOf (RetainedSmallField.fineSet 𝒢.S i.dom) μ, P.A μ x = formValue 𝒢.S (X.gs Z) A' μ x) ∧
      (∀ μ x, IsInteriorBond 𝒢.S (RetainedSmallField.fineSet 𝒢.S i.dom) μ x → P.second (X.Ur U) μ x = formValue 𝒢.S (X.gs Z) q.2 μ x) ∧
        MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (I.m.tJ / 4) (X.Ur U) (I.𝔇 i) P

/-- **A pair of the space lies in the domain of the new term** if the pairs moved over it lie in the domains of the old terms. The forms of the second entry
are replaced by their Hermitian parts if the pair is real. -/
theorem mem_createdDom_of_movesOver (hI : I.IsReady) (hcl : ∀ j, 1 ≤ j → j ≤ n → WilsonLoop.IsPairClass G fun X => (𝒞.T j).dom.arg X) (hle : G.carrier ≤ G.complexified) (hGc : IsClosed G.mats) {Br : ℝ} (hBr : 1 ≤ Br) (hQ : Br ≤ 𝒢.Q.Br)
    {a₀ a₁ : ℝ} (hR : X.SpaceRadii Br a₀ a₁) (hrI : I.RadiiLe Br (2 * a₀) (2 * a₁)) {r : ℝ} (hlog : G.IsLogRadius r) (htA : Real.exp I.m.tA - 1 ≤ r)
    (hr1 : Real.exp (2 * a₁) - 1 ≤ r) (hsm : a₁ < 1 / 1024) (hZ : Z ⊆ X.ΛF)
    {q : PairOn (N := N) 𝒢.S (X.gs Z)} {U : SupportedConfig 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) N}
    {A' : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ} {K : Form2 N (SequenceAverages.N0 𝒢.S)}
    {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)}
    (h : 𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K ψ p)
    (harg : PairArgs 𝒢.OD 𝒞.T (X.gs Z) q U)
    (hD : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ ∀ (A₂ : XBonds 𝒢.S (X.gs Z) → Matrix (Fin N) (Fin N) ℂ)
      (q₂ : PairOn (N := N) 𝒢.S (X.gs Z)), (∀ b, A₂ b ∈ G.lieC) → (∀ b, ‖A₂ b - A' b‖ ≤ r) →
      (∀ b, q₂.1 b = expU ((Complex.I * PairConcrete.aC 𝒢.S) • A₂ b) * U b) →
      DerivedBounds 𝒢.S 𝒢.Q.P 𝒢.Q.mc 𝒢.Q.mc_le 𝒢.Q.m₁_le (n + 1) (X.gs Z) (a₀ + δ)
        (supportedConfigValue 𝒢.S (RetainedSmallField.fineSet 𝒢.S (X.gs Z)) U) (pairConfig 𝒢.S q₂))
    (hm : I.MovesOver Z q U A') : q ∈ createdDom I Z := by
  have hL0 : (0 : ℝ) < 𝒢.S.L := by exact_mod_cast 𝒢.S.Lpos
  have ht0 : max a₁ a₀ / 𝒢.S.L ≤ I.m.tJ / 2 := by
    rw [div_le_iff₀ hL0]
    exact max_le (by linarith only [hrI.tJ₁]) (by linarith only [hrI.tJ₀])
  have htJ : 0 ≤ I.m.tJ := by
    have h1 : 0 ≤ max a₁ a₀ / 𝒢.S.L := div_nonneg (hR.pos₀.le.trans (le_max_right _ _)) hL0.le
    linarith only [h1, ht0]
  -- the condition for all forms of the second entry
  have key : ∀ {K' : Form2 N (SequenceAverages.N0 𝒢.S)} {ψ' : Form0 N (SequenceAverages.N0 𝒢.S)} {p' : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.StepRep Br hBr (X.gs Z) a₀ a₁ q U A' K' ψ' p' → ∀ i ∈ I.on Z,
        MovesInto hG i.dom n F.β I.m.ts ((i.1 : ℕ) < n) (3 * I.m.tJ) (X.Ur U) (I.𝔇 i) (pairForms 𝒢.S (X.gs Z) A' K' ψ' p') := by
    intro K' ψ' p' hH i hi
    obtain ⟨P, hA, hs2, hP⟩ := hm i hi
    have hdom := CreatedInput.dom_subset (CreatedInput.mem_on.1 hi).2
    obtain ⟨-, g2, g3⟩ := WilsonLoop.PairConditions.pairForms_spec hH.rep.conditions hR.pos₀.le hH.div X.two_lt
    have hn := g3 i.dom hdom
    rw [show (𝒢.Q.withBr Br hBr).βd = F.β from hI.βd_eq] at hn
    exact hP.of_second (hI.old i (CreatedInput.mem_on.1 hi).1) (X.Ur_mem h.rep.real_mem) (hn.finer hI.β_nonneg)
      (fun _ => by linarith only [ht0, htJ]) (fun μ x hx => (hA μ x hx).symm)
      fun μ x hx => (g2 μ x (isInteriorBond_mono (preimage_mono hdom) hx)).symm.trans (hs2 μ x hx).symm
  by_cases hc : (∀ b, A' b ∈ G.lie) ∧ ∀ b, (innerPair q).2 b ∈ G.lie
  · have hH := h.hermitian fun b hb => by
      have h1 := hc.2 b
      rwa [show (innerPair q).2 b = q.2 b from ite_eq_left hb] at h1
    refine nonempty_createdChart hI hcl hle hGc hBr hQ hR hrI hlog htA hr1 hsm hZ hH harg hD (fun _ _ => ⟨fun μ ν x hne hx => ?_, fun x hx => ?_⟩) (key hH)
    · exact_mod_cast matLine_real hG (h.div.K_mem μ ν x hne hx) 0
    · exact_mod_cast matLine_real hG (h.div.ψ_mem x hx) 0
  · exact nonempty_createdChart hI hcl hle hGc hBr hQ hR hrI hlog htA hr1 hsm hZ h harg hD (fun h1 h2 => absurd ⟨h1, h2⟩ hc) (key h)

end FluctStep

end WalkFamilies
end CoreLean

end
