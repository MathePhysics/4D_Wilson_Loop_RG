module

public import CoreLean.WilsonLoop.Core.MeanAtPairs
public import CoreLean.WilsonLoop.Core.StepPartSystems
public import CoreLean.WilsonLoop.Core.ShiftedData

@[expose] public section

/-!
# The arguments of a step lie in the set of the terms of the inner integral

Core, `prop:inner-pairs` and the proof of `thm:step-density`: the terms of the inner integral are defined at the arguments of a representative whose quadruples `q_s`, `|s| ≤ R`,
are admissible near the polymer, if the outer variable, the boundary field, and the rotation satisfy numerical conditions, and the potentials are defined near it.

* `RepArgs.SystemAt`: a representative has a system; `RepArgs.Represents.mem_of_systemAt`: then its arguments lie in the set of the part.
* `RepArgs.systemAt_inner`: the system of the inner integral.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid GridMaps WalkFamilies WalkFamilies.ActStep

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

variable {N j : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {Sb : Set (Bd S n)} {g ϑ : ℝ} {Sc Tc Bo : Set (Bd S n)} {i : Fin j}
  {f : ScaleForms N (SequenceAverages.N0 (TT))} {x : RepArgs N (SequenceAverages.N0 (TT)) j} {P : Type*} {p : P} {Ys W : Finset (Site (SequenceAverages.N0 (TT)))}
  {tt : BdArgs N (SequenceAverages.N0 (TT)) j Ys}

/-- **A representative has a system** of the kind `𝒮`: an open set of parameters which contains its own. -/
def RepArgs.SystemAt {n j : ℕ} [NeZero n] {P : Type*} (𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop) (f : ScaleForms N n) (p : P) (x : RepArgs N n j) : Prop :=
  ∃ O, IsOpen O ∧ x.coords hG ∈ O ∧ 𝒮 f p x O

omit [NeZero N] in
/-- The conditions which hold near the parameters give a system. -/
theorem RepArgs.systemAt_of_eventually {n j : ℕ} [NeZero n] {P : Type*} {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop} {f : ScaleForms N n} {p : P}
    {x : RepArgs N n j} {Q : RepCoords hG n j → Prop} (hQ : ∀ᶠ z in 𝓝 (x.coords hG), Q z) (hS : ∀ O : Set (RepCoords hG n j), IsOpen O → (∀ z ∈ O, Q z) → 𝒮 f p x O) :
    x.SystemAt 𝒮 f p := by
  obtain ⟨O, hO, hOo, hz⟩ := eventually_nhds_iff.1 hQ
  exact ⟨O, hOo, hz, hS O hOo hO⟩

/-- The arguments of a representative with a system lie in the set of the part. -/
theorem RepArgs.Represents.mem_of_systemAt {n j : ℕ} [NeZero n] {P : Type*} {Y W : Finset (Site n)} {𝒮 : ScaleForms N n → P → RepArgs N n j → Set (RepCoords hG n j) → Prop}
    {f : ScaleForms N n} {p : P} {a : ℂ} {x : RepArgs N n j} {t : BdArgs N n j Y} (h : x.Represents G a W t) (hr : ∀ y, x.r y ∈ G.complexified) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hS : x.SystemAt 𝒮 f p) : t ∈ sysDat G Y W 𝒮 a f p := by
  obtain ⟨O, hOo, hz, hS⟩ := hS
  refine ⟨x, h, x, O, x.coords hG, hOo, h.isBase hr, hS, hz, fun y => ?_, RepArgs.ofCoords_coords h.A_mem h.p_mem hh⟩
  change ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ < 1 / 1024
  rw [norm_zero]
  norm_num

/-- **A representative has a system of the terms of the inner integral.** The outer variable is at most `φ₂` at the outer bonds and at most `φ₁` within the
weighted distance `D` of the inner bonds in `X`, the boundary field at most `δ`, and `‖Ad_r^{±1}‖ ≤ 1 + θ`; the three numerical conditions are those of `prop:inner-pairs` on
the size of the outer field, on the mean, and on its part in `i𝔤`. The potentials have, besides the constants `(E₀, ε₀)`, constants `(E₁, ε₁)` with the smaller bound `ε₁` of the
form; these enter the condition on the shifted data. -/
theorem RepArgs.systemAt_inner (hb : x.IsBase G) (hl : x.LieForms G) (hh : ∀ i μ y, x.h i μ y ∈ G.lieC)
    (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {X : Finset (scaleGrid S (n + 1)).Idx} {Λ : Finset (scaleGrid S (n + 1)).Idx} {rr CA t T₂ η κ E₀ ε₀ εV' R : ℝ} (ht : 0 < t)
    -- the quadruples
    (hCA : 1 ≤ CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ)) (hCR : CA * ((S.L : ℝ) ^ S.mM) ^ (4 : ℕ) ≤ R) (hR : 1 < R)
    (hadm : ∀ᶠ z in 𝓝 (x.coords hG), ∀ s : ℂ, ‖s‖ ≤ R → WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.nearX Sb rr X)
      (WalkFamilies.pt hG x.U (mixW hG s ((x.ofCoords z).quadCoord hG))))
    -- the outer field
    (hg : 0 < g) {φ₁ φ₂ δ θ D : ℝ} (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hδ : 0 ≤ δ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hsm : ∀ b ∈ Bo, x.SmallAt hG g i f (fineRec hmw hC b))
    (hrot : ∀ b ∈ Bo, AdBound (x.r (fineRec hmw hC b).2) (1 + θ)) (hfar : ∀ b ∈ Bo, ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₂)
    (hfld : ∀ b ∈ Bo, ‖x.field i (fineRec hmw hC b)‖ ≤ δ)
    (hnear : ∀ b₀ ∈ bdsIn Sb X, ∀ c : LBond (TT), key S n b₀ = c.1 → ∀ b ∈ Bo, ∀ c' : LBond (TT), key S n b = c'.1 →
      (TT).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → ‖f (i + 1) (fineRec hmw hC b).1 (fineRec hmw hC b).2‖ ≤ φ₁)
    (hT₂ : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)) < T₂)
    (hmean : F.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)))) < 1 / 3 * t)
    (him : F.meanBd (TT) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ)))) / R +
      F.meanBd (TT) CD * ((6 * θ * φ₂ + 10 * (g⁻¹ * δ)) + Real.exp (-(F.δI / 8 * D)) * (6 * θ * φ₂ + 10 * (g⁻¹ * δ))) < η)
    -- the potentials
    {V₀ : ScaleForms N (SequenceAverages.N0 (TT)) → P → RepArgs N (SequenceAverages.N0 (TT)) j → Finset (scaleGrid S n).Idx → Fd N S n → ℂ}
    {𝒟 : ScaleForms N (SequenceAverages.N0 (TT)) → P → Set (RepArgs N (SequenceAverages.N0 (TT)) j)} (h𝒟 : ∀ᶠ z in 𝓝 (x.coords hG), x.ofCoords z ∈ 𝒟 f p)
    (hV₀ : ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 f p) →
      IsPot G Λ Sb O κ E₀ ε₀ (5 / 3 * t) fun Y z B => V₀ f p (x.ofCoords z) Y B)
    {E₁ ε₁ : ℝ} (hE₁ : 1 ≤ E₁) (hε₁0 : 0 ≤ ε₁) (hV₁ : ∀ O : Set (RepCoords hG (SequenceAverages.N0 (TT)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 f p) →
      IsPot G Λ Sb O κ E₁ ε₁ (5 / 3 * t) fun Y z B => V₀ f p (x.ofCoords z) Y B)
    (hM : 6 ≤ (S.L : ℝ) ^ S.mM) (hκ : 1 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * (S.L : ℝ) ^ S.mM) (hE₀ : 1 ≤ E₀) (hε₀ : 0 ≤ ε₀)
    (hε₁ : ε₁ + F.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr t T₂ ≤ εV')
    (hε₂ : (E₁ + 32 * ((S.L : ℝ) ^ S.mM) ^ (8 : ℕ) * t ^ 2) * (ε₁ + F.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr t T₂) ≤ E₀ * εV') :
    x.SystemAt (InnerSys A Sb g ϑ Sc Tc Bo i X rr CA t T₂ η κ E₀ (ε₀ + F.tailEps (TT) CD ((S.L : ℝ) ^ S.mM) κ rr t T₂) εV' Λ V₀ 𝒟 ht) f p := by
  have hx₀ : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hl.1 hl.2 hh
  have hT0 : 0 ≤ T₂ := le_trans (mul_nonneg (by linarith only [hθ]) (by have := mul_nonneg (inv_nonneg.2 hg.le) hδ; linarith only [this, hφ₂])) hT₂.le
  have hsub : ∀ b ∈ A.actIn Sb rr X, ∀ c : LBond (TT), key S n b = c.1 → nearSet rr F.RW (WalkFamilies.cm c) ⊆ A.nearX Sb rr X := fun b hbX c hc y hy => Or.inr ⟨b, hbX, c, hc, hy⟩
  have hfull : ∀ c, x.OuterBounds hmw hC hG g Bo i f φ₂ φ₂ δ θ D c := fun c => ⟨hφ₂, hφ₂, hδ, hθ, hθ1, hsm, hrot, fun b hbo _ _ _ => hfar b hbo, hfar, hfld⟩
  -- the mean at the representative
  have hm : ∀ b ∈ A.actIn Sb rr X, ∀ c : LBond (TT), key S n b = c.1 → _ := fun b hbX c hc =>
    RepArgs.OuterBounds.mean_le (Sb := Sb) (rr := rr) (Sc := Sc) (Tc := Tc) (ϑ := ϑ) (R := R) A hg (φ₁ := φ₁) (φ₂ := φ₂) (δ := δ) (θ := θ) (D := D) (c := c)
      ⟨hφ₁, hφ₂, hδ, hθ, hθ1, hsm, hrot, fun b' hb' c' hc' => hnear b hbX.1 c hc b' hb' c' hc', hfar, hfld⟩ hγr hSb hb hh hR fun s hs => by
        have k := (hadm.self_of_nhds s hs.le).mono (hsub b hbX c hc)
        rwa [hx₀] at k
  obtain ⟨O, hO, hzO, hOs, hin⟩ := RepArgs.exists_innerSystem (A := A) (Sb := Sb) (r := rr) (CA := CA) (t := t) (T₂ := T₂) (η := η) (X := X) (Sc := Sc) (Tc := Tc) (ϑ := ϑ)
    hγr hSb hg hb hl hh hsm (hadm.mono fun z hz s hs => (hz s (hs.trans hCR)).mono subset_union_left)
    (hadm.mono fun z hz b hbX c hc => by
      have k := (hz 1 (by rw [norm_one]; exact hR.le)).mono (hsub b hbX c hc)
      rwa [mixW_one] at k)
    (fun c => (((hfull c).outer_le (Sc := Sc) (Tc := Tc) (ϑ := ϑ) A hg).2.1 c).trans_lt hT₂)
    (fun b hbX c hc => (hm b hbX c hc).1.trans_lt hmean) (fun b hbX c hc => (hm b hbX c hc).2.trans_lt (by linarith only [him]))
  -- the potentials on a smaller open set
  obtain ⟨O₁, hO₁, hO₁o, hzO₁⟩ := eventually_nhds_iff.1 (h𝒟.and (hO.mem_nhds hzO))
  have hin₁ := IsInnerSystem.mono hin hO₁o fun z hz => (hO₁ z hz).2
  have hpot := hin₁.isPot hγr hSb hCA (hV₀ O₁ hO₁o fun z hz => (hO₁ z hz).1) (zero_le_one.trans hκ) hκM hE₀ ht.le hT0
  have hpot₁ := hin₁.isPot hγr hSb hCA (hV₁ O₁ hO₁o fun z hz => (hO₁ z hz).1) (zero_le_one.trans hκ) hκM hE₁ ht.le hT0
  exact ⟨O₁, hO₁o, hzO₁, fun z hz => (hO₁ z hz).1, fun z hz => hOs z (hO₁ z hz).2, hin₁, hpot, fun μ h1 h2 =>
    FluctData.shiftBd_of_isPot hG _ hpot₁ (Nat.le_of_succ_le hj) hM hκ (add_nonneg hε₁0 (A.tailEps_nonneg hγr hSb (by positivity) ht.le hT0)) hε₁ hε₂ h1 h2⟩

end CoreLean.WilsonLoop

end
