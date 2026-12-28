/-
`lem:activity-parameters`(ii) of BALABAN_CORE.tex at the step: the activities are continuous in a parameter of the data.

* `ParamExp.term_tendsto`: the terms of the expansion in the parameters are continuous for the uniform convergence on a polydisc;
* `cut_ae`: a cut-off which is continuous in `h` at almost every `X ∈ 𝔤` is so at the values of almost every field;
* `actH_tendsto`: the activities at the background, and at a fixed quadruple, are continuous in `h`.

The uniform convergence of the functions `f(Z_0; s)` on compact sets is `activity_term_continuous`.
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import CoreLean.StepActLin

@[expose] public section

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The terms are continuous for the uniform convergence on the polydisc of the radius `2`. -/
theorem term_tendsto [CompleteSpace E] {H : Type*} {𝓕 : Filter H} (l : List ι) (hl : l.Nodup) {σ : Finset ι}
    (hσ : σ ⊆ l.toFinset) {R : ℝ} (hR : 2 < R) {g : H → (ι → ℂ) → E} {g₀ : (ι → ℂ) → E}
    (hg : ∀ h, ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ (g h) p) (hg₀ : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ g₀ p)
    (hu : TendstoUniformlyOn g g₀ 𝓕 (Poly fun _ => 2)) : Tendsto (fun h => term l σ (g h) 0) 𝓕 (𝓝 (term l σ g₀ 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu (ε / 2) (half_pos hε)] with h hh
  have hP : ∀ p ∈ Poly (fun _ : ι => (2 : ℝ)), ∀ i, ‖p i‖ < R := fun p hp i => (hp i).trans_lt hR
  have e : term l σ (fun p => g h p + (-1 : ℂ) • g₀ p) 0 = term l σ (g h) 0 + (-1 : ℂ) • term l σ g₀ 0 :=
    term_lin l σ (by linarith only [hR]) (-1) (hg h) hg₀
  have h1 := norm_term_le_div_pow l hl (R := 2) (by norm_num) (ρ := fun _ => 2) (fun _ _ => rfl)
    (fun p => g h p + (-1 : ℂ) • g₀ p) (fun p hp => by
      have h2 : AnalyticAt ℂ (fun p => (-1 : ℂ) • g₀ p) p := analyticAt_const.smul (f := fun _ => (-1 : ℂ)) (hg₀ p (hP p hp))
      exact (hg h p (hP p hp)).add h2) (F := ε / 2) (fun p hp => by
      have h2 := (hh p hp).le
      rw [dist_comm, dist_eq_norm] at h2
      rwa [neg_one_smul, ← sub_eq_add_neg]) σ hσ 0 (fun i => by simp)
  rw [e, neg_one_smul, ← sub_eq_add_neg, show (2 : ℝ) - 1 = 1 by norm_num, one_pow, div_one] at h1
  rw [dist_eq_norm]
  linarith only [h1, hε]

end ParamExp

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField ComplexGauss
  ConjAlgebra ActStep Contracted Contracted.Grid

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}
  {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] {Gm : Type*} {κ E₀ εV t : ℝ}

/-- The element of `𝔤` with the coordinates `z`. -/
def lieOf (hG : G.LieInput) (z : Fin (Module.finrank ℝ (HS hG)) → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ a, ((z a : ℝ) : ℂ) • eb hG a

/-- **A property of almost every element of `𝔤`** holds for the value of almost every field at a bond. -/
lemma fld_ae {Z : Finset (scaleGrid S n).Idx} {p : Matrix (Fin N) (Fin N) ℂ → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (Fin (Module.finrank ℝ (HS hG)) → ℝ)), p (lieOf hG z)) (h0 : p 0) (b : Bd S n) :
    ∀ᵐ x ∂(volume : Measure (Cix hG (A.u₀ Sb Z) → ℝ)), p (A.fld Sb Z x b.1 b.2) := by
  by_cases hb : ∃ c : LBond (TT), key S n b = c.1
  · obtain ⟨c, hc⟩ := hb
    simp only [fun x => A.fld_of_eq (Sb := Sb) (Z := Z) x hc]
    by_cases hc' : c ∈ A.u₀ Sb Z
    · have e : ∀ x : Cix hG (A.u₀ Sb Z) → ℝ, cvec hG (A.u₀ Sb Z) (cV x) c = lieOf hG fun a => x (⟨c, hc'⟩, a) := fun x =>
        dite_eq_left hc'
      simp only [e]
      obtain ⟨s, hs1, hs2, hs3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
      have hL : Function.Surjective (LinearMap.funLeft ℝ ℝ fun a : Fin (Module.finrank ℝ (HS hG)) =>
          ((⟨c, hc'⟩, a) : Cix hG (A.u₀ Sb Z))) :=
        LinearMap.funLeft_surjective_of_injective ℝ ℝ _ fun a a' h => congrArg Prod.snd h
      have h1 := (ae_comp_linearMap_mem_iff _ volume volume hL hs2.compl).2 (compl_mem_ae_iff.2 hs3)
      filter_upwards [h1] with x hx
      exact Classical.byContradiction fun hcon => hx (hs1 hcon)
    · refine Eventually.of_forall fun x => ?_
      have e : cvec hG (A.u₀ Sb Z) (cV x) c = 0 := dite_eq_right hc'
      rw [e]; exact h0
  · refine Eventually.of_forall fun x => ?_
    rw [A.fld_of_ne (Sb := Sb) (Z := Z) x fun c hc => hb ⟨c, hc⟩]; exact h0

omit [NeZero N] in
lemma IsFactor.mono {d : FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV t} {𝔊' : Finset Gm} {D : Finset (Finset (scaleGrid S n).Idx)}
    {g₂ K K' : ℝ} {𝔠 : Fd N S n → ℂ} (h : IsFactor d 𝔊' D g₂ 𝔠 K) (hK : K ≤ K') : IsFactor d 𝔊' D g₂ 𝔠 K' :=
  ⟨h.meas, h.nonneg.trans hK, h.zero, fun A hA => (h.bd A hA).trans (mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le)⟩

variable [NormOneClass 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℂ Pr] {cA CA Cr : ℝ}
  (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr)
  {U : Config N (SequenceAverages.N0 (TT))} (hU : ∀ μ x, U μ x ∈ G.carrier) (hSb : Sb ⊆ bStarO S n)
  (h𝓛 : IsOpen 𝓛) {Z : Finset (scaleGrid S (n + 1)).Idx}

include hc hU hSb h𝓛 in
/-- **`lem:activity-parameters`(ii)**: the activities at a quadruple are continuous in a parameter `h` of the data. -/
theorem actH_tendsto {H : Type*} [TopologicalSpace H] [FirstCountableTopology H] {th : H → ℝ}
    (hcond : ∀ h, ActCond F S cA CA κ εV (th h)) (dh : ∀ h, FluctData G S n Λ Sb 𝓛 𝔸 Gm κ E₀ εV (th h)) {h₀ : H}
    (hDg : ∀ h, (dh h).D = (dh h₀).D) (hXs : ∀ h g, (dh h).Xs g = (dh h₀).Xs g)
    {w : QuadCoord hG (S := TT)} (hadm : A.AdmT Z CA U w) {l : Pr} (hl : l ∈ 𝓛)
    (hχc : ∀ b, ∀ᵐ z ∂(volume : Measure (Fin (Module.finrank ℝ (HS hG)) → ℝ)),
      Tendsto (fun h => (dh h).χ b (lieOf hG z)) (𝓝 h₀) (𝓝 ((dh h₀).χ b (lieOf hG z))))
    (hVc : ∀ Y, Meets Λ Y → ∀ B : Fd N S n, (∀ᶠ h in 𝓝 h₀, B ∈ SmallFd G (S₀ S n Sb Y) (th h)) →
      Tendsto (fun h => (dh h).V Y l B) (𝓝 h₀) (𝓝 ((dh h₀).V Y l B)))
    (hXc : ∀ g, ∀ B : Fd N S n, (∀ᶠ h in 𝓝 h₀, B ∈ SmallFd G (S₀ S n Sb ((dh h₀).D g)) (th h)) →
      Tendsto (fun h => (dh h).X g l B) (𝓝 h₀) (𝓝 ((dh h₀).X g l B))) (𝔊' : Finset Gm) :
    Tendsto (fun h => A.actH (dh h) 𝔊' Z (pt hG U w) l) (𝓝 h₀) (𝓝 (A.actH (dh h₀) 𝔊' Z (pt hG U w) l)) := by
  have hY : ∀ h, (dh h).Y0 𝔊' = (dh h₀).Y0 𝔊' := fun h => by unfold FluctData.Y0; rw [hDg h]
  have hZ : ∀ h, (dh h).Z0 𝔊' = (dh h₀).Z0 𝔊' := fun h => by unfold FluctData.Z0; rw [hY h]
  have hp : ∀ h, (dh h).pairs hj 𝔊' Z = (dh h₀).pairs hj 𝔊' Z := fun h => by unfold FluctData.pairs; rw [hY h, hZ h]
  have hκ1 := kap_ge (hcond h₀).κ10
  have h1κ : 1 ≤ κ := by linarith only [hκ1]
  have hκ : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    linarith only [(hcond h₀).κ10, this]
  have hg₂ : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) := mul_nonneg hc.1.le (by positivity)
  have hR : (2 : ℝ) < Real.exp (4 * κ + 1) := by
    linarith only [Real.add_one_le_exp (4 * κ + 1), h1κ]
  unfold ActStep.actH ActStep.actHc FluctData.actSum
  simp only [hp, hZ]
  refine tendsto_finsetSum _ fun p hpm => Tendsto.const_smul ?_ _
  obtain ⟨-, hD, -, -, hcov⟩ := Finset.mem_filter.1 hpm
  have hfac : ∀ h, IsFactor (dh h) 𝔊' p.1 (gam2 cA ((S.L : ℝ) ^ S.mM)) ((dh h).cutF 𝔊' p.1 p.2) 1 := fun h =>
    ((dh h).cutF_factor (hcond h).t0 hg₂ 𝔊' p.1 p.2).mono (Real.exp_le_one_iff.2 (by
      have : 0 ≤ gam2 cA ((S.L : ℝ) ^ S.mM) * (1 / 2 * th h) ^ (2 : ℕ) * p.2.card := by positivity
      linarith only [this]))
  have ha : ∀ h, ∀ s : (scaleGrid S (n + 1)).Idx → ℂ, (∀ C, ‖s C‖ < Real.exp (4 * κ + 1)) →
      AnalyticAt ℂ (A.fPair (dh h) 𝔊' Z ((dh h).cutF 𝔊') (fun _ _ _ => 0) (pt hG U w) l p.1 p.2) s := fun h s hs => by
    exact fPair_param A hc (hcond h) hU hSb h𝓛 (w := fun _ => w) (fun _ _ => analyticAt_const) (fun _ _ => hadm) (dh h)
      (r := fun _ _ _ => 0) (fun _ _ => ⟨0, fun _ _ => by simp [nsq, reV, imV]⟩) (fun _ _ _ _ _ => analyticAt_const) hD
      (by rw [hZ h]; exact hcov.1) (hfac h) hl s hs
  refine ParamExp.term_tendsto _ (Finset.nodup_toList _) (by simp) hR ha (ha h₀) ?_
  have hcut : ∀ᵐ x ∂(volume : Measure (Cix hG (A.u₀ Sb ((dh h₀).Z0 𝔊' p.1 p.2)) → ℝ)), ∀ b : Bd S n,
      Tendsto (fun h => (dh h).χ b (A.fld Sb _ x b.1 b.2)) (𝓝 h₀) (𝓝 ((dh h₀).χ b (A.fld Sb _ x b.1 b.2))) :=
    ae_all_iff.2 fun b => fld_ae A (p := fun X => Tendsto (fun h => (dh h).χ b X) (𝓝 h₀) (𝓝 ((dh h₀).χ b X))) (hχc b) (by
      have h1 : ∀ h, (dh h).χ b 0 = 1 := fun h => (dh h).χ_one b 0 G.zero_mem_lie (by
        rw [norm_zero]; linarith only [(hcond h).t0])
      simp only [h1]; exact tendsto_const_nhds) b
  have h := activity_term_continuous A hc hcov.1 (by linarith only [hκ1]) (hcond h₀).κM (hcond h₀).exp hU hSb hκ h1κ
    (hcond h₀).εV0 (hcond h₀).εA hD (fun h => (hcond h).t0) dh (h₀ := h₀) (fun h g => by rw [hDg h]) hXs hadm hl
    (𝔠 := fun h => (dh h).cutF 𝔊' p.1 p.2) hfac (by
      filter_upwards [hcut] with x hx
      unfold FluctData.cutF
      simp only [hY]
      refine (Complex.continuous_ofReal.tendsto _).comp (Tendsto.mul (tendsto_finsetProd _ fun b _ => hx b)
        (tendsto_finsetProd _ fun b _ => (hx b).const_sub 1)))
    (fun Y hY => hVc Y (hD Y hY)) (fun g _ => hXc g) (Ks := ParamExp.Poly fun _ => 2) (ParamExp.isCompact_poly _)
    fun s hs C _ _ => (hs C).trans_lt hR
  refine h.congr (Eventually.of_forall fun h s _ => ?_)
  show A.fDP (dh h) ((dh h₀).Z0 𝔊' p.1 p.2) 𝔊' p.1 _ _ _ 0 l = A.fPair (dh h) 𝔊' Z _ _ _ l p.1 p.2 s
  rw [fPair_eq, hZ h]; rfl

end WalkFamilies

end CoreLean

end
