module

public import CoreLean.WilsonLoop.Core.StepFamilySplit
public import CoreLean.WilsonLoop.Core.WeightRemainderLink

@[expose] public section

/-!
# The terms of the inner integral for a family of steps

Core, the proof of `thm:step-density` (`eq:new-boundary-term`): the terms `𝖤^ã(X)` of the inner integral have parts on the set of the arguments of a step, with the values
which occur in the formula of the inner integral (`BoundaryChangeStep.innerIntegral_eq_exp`).

* `HasPart.innerPolymer`: the part and its bound.
* `HasPart.familyPolymer`: the seven terms together, the numbers `P(X)` of the steps of the family.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete GridMaps
open WalkFamilies.ActStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {ℓ : Label C n} {σ : ℓ.StepChoice hk}
  {Ωs : Type*} (S : Ωs → H.BoundaryChangeStep eM₁ R₂ σ) (ω₀ : Ωs)
  {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (S ω₀).seqDom.k} {mw : ℕ} {hmw : mw ≤ (oldSeq (S ω₀).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (S ω₀).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} [Fact ((S ω₀).seqDom.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)
  {Λ : Finset (C.r (n + 1) hk).Idx} {j : ℕ} {P : Type*} {βd t n' γ₀ θ g φ₁ φ₂ : ℝ} {δ : Fin j → ℝ} {i : Fin j} {free : Prop} {pa : Ωs → P}
  {Y W : Finset (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Yt Ys : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))}
  {Bo Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))}
  {Nb : Set (Fin 4 × Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {𝒬 : Set (PairOn N Y)}
  {𝒟 : ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → P → Set (RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j)}
  {An : Finset (Site (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)))} {Fl : Ωs → ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))}
  {U : Ωs → Config N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))} {h : Ωs → Fin j → Form1 N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC))}
  {A' : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG}

/-- **The terms `𝖤^ã(X)` of the numbers `P(X)`** are a part on the set of the arguments: the exponent of the inner integral in the systems of the steps of the family, whose
outer fields are those of the steps and whose potentials are the values of the potentials `V₀` of the arguments. -/
theorem HasPart.innerPolymer (hb : StepBg hG (S ω₀).seqDom Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒟 Fl pa U h) (hGc : IsClosed G.mats) (hle : G.carrier ≤ G.complexified)
    (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hgS : ∀ ω, (S ω).g = g) (hOa : ∀ ω, (S ω).OuterArgs Λ hmw hC i (Fl ω) (h ω) (A' ω))
    (hBw : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), fineRec hmw hC b ∈ Bo i)
    {Ysh : Set (Tor (ellT (S ω₀).seqDom.L (S ω₀).seqDom.mT))} {R : ℝ}
    (hA : StepAdm Yt Ys βd t n' γ₀ A Ysh R j) (hRX : 32 * (S ω₀).seqDom.L ≤ F.RX + 9) (hγr : 0 ≤ F.γr) (hSb : (S ω₀).innerSet Λ ⊆ bStarO (S ω₀).seqDom n)
    {X Λ₀ : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} {rr CA tI T₂ η κ E₀ ε₀ εV' D : ℝ} (ht : 0 < tI) (hX : IsReadable (S ω₀).seqDom Ysh (A.nearX ((S ω₀).innerSet Λ) rr X))
    (hCA : 1 ≤ CA * (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) ^ (4 : ℕ)) (hCR : CA * (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) ^ (4 : ℕ) ≤ R) (hR : 1 < R) (hg : 0 < g) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hNb : ∀ b₀ ∈ bdsIn ((S ω₀).innerSet Λ) X, ∀ c : LBond (walkSeq (S ω₀).seqDom n mw hmw hC), key (S ω₀).seqDom n b₀ = c.1 → ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), ∀ c' : LBond (walkSeq (S ω₀).seqDom n mw hmw hC), key (S ω₀).seqDom n b = c'.1 →
      (walkSeq (S ω₀).seqDom n mw hmw hC).dF (WalkFamilies.cm c) (WalkFamilies.cm c') < D → fineRec hmw hC b ∈ Nb)
    (hT₂ : (1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)) < T₂)
    (hmean : F.meanBd (walkSeq (S ω₀).seqDom n mw hmw hC) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) < 1 / 3 * tI)
    (him : F.meanBd (walkSeq (S ω₀).seqDom n mw hmw hC) CD * ((1 + θ) * (φ₁ + 5 * (g⁻¹ * δ i)) + Real.exp (-(F.δI / 8 * D)) * ((1 + θ) * (φ₂ + 5 * (g⁻¹ * δ i)))) / R +
      F.meanBd (walkSeq (S ω₀).seqDom n mw hmw hC) CD * ((6 * θ * φ₂ + 10 * (g⁻¹ * δ i)) + Real.exp (-(F.δI / 8 * D)) * (6 * θ * φ₂ + 10 * (g⁻¹ * δ i))) < η)
    {V₀ : ScaleForms N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) → P → RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j → Finset (scaleGrid (S ω₀).seqDom n).Idx → Fd N (S ω₀).seqDom n → ℂ}
    (hV₀ : ∀ Fv p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 Fv p) →
      IsPot G Λ₀ ((S ω₀).innerSet Λ) O κ E₀ ε₀ (5 / 3 * tI) fun Y z B => V₀ Fv p (x.ofCoords z) Y B)
    {E₁ ε₁ : ℝ} (hE₁ : 1 ≤ E₁) (hε₁0 : 0 ≤ ε₁)
    (hV₁ : ∀ Fv p, ∀ x : RepArgs N (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j, x.IsBase G → ∀ O : Set (RepCoords hG (SequenceAverages.N0 (walkSeq (S ω₀).seqDom n mw hmw hC)) j), IsOpen O → (∀ z ∈ O, x.ofCoords z ∈ 𝒟 Fv p) →
      IsPot G Λ₀ ((S ω₀).innerSet Λ) O κ E₁ ε₁ (5 / 3 * tI) fun Y z B => V₀ Fv p (x.ofCoords z) Y B)
    (hM : 6 ≤ ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) (hκ : 1 ≤ κ) (hκM : 2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ F.δI * ((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) (hE₀ : 1 ≤ E₀) (hε₀ : 0 ≤ ε₀)
    (hε₁ : ε₁ + F.tailEps (walkSeq (S ω₀).seqDom n mw hmw hC) CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr tI T₂ ≤ εV')
    (hε₂ : (E₁ + 32 * (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) ^ (8 : ℕ) * tI ^ 2) * (ε₁ + F.tailEps (walkSeq (S ω₀).seqDom n mw hmw hC) CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr tI T₂) ≤ E₀ * εV')
    -- the bound
    {cA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hη : 0 ≤ η) (hcond : ActCond F (S ω₀).seqDom cA CA κ εV' (4 / 3 * tI))
    (hθM : thM F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η ≤ 1) (hκ₂ : 10 * PolymerGrid.kappa2 ≤ κ)
    (hε : 2 ^ 11 * epsHm cA E₀ εV' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) tI (thM F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * κ)))
    (hD : ∀ y ∈ A.nearX ((S ω₀).innerSet Λ) rr X ∩ walkZone A.hD F.RW, y ∈ Y ∩ W) (hRb : ∀ b ∈ bondsOf (S := (S ω₀).seqDom) (S ω₀).size_eq (σ.outerBonds Λ), b ∈ (S ω₀).castBonds (S ω₀).boundaryBonds → (fineRec hmw hC b).2 ∈ A.nearX ((S ω₀).innerSet Λ) rr X ∩ walkZone A.hD F.RW → fineRec hmw hC b ∈ Rb i)
    (hV : PotInvariant G hj hmw hC Y (Y ∩ W) Rb An ((S ω₀).innerSet Λ) X tI V₀ 𝒟) (hfree : free → ∀ F p p', 𝒟 F p = 𝒟 F p' ∧ V₀ F p = V₀ F p')
    -- the systems of the backgrounds
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Ωs → Set Pr} {T₂' η' : ℝ} {w₂ : Ωs → Pr → QuadCoord hG (S := (walkSeq (S ω₀).seqDom n mw hmw hC))}
    {f₂ : Ωs → Pr → LBond (walkSeq (S ω₀).seqDom n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (h₂ : ∀ ω, A.IsInnerSystem ((S ω₀).innerSet Λ) rr Finset.univ (𝓛 ω) CA tI T₂' η' (U ω) (w₂ ω) (f₂ ω))
    {V₂ : Ωs → Finset (scaleGrid (S ω₀).seqDom n).Idx → Pr → Fd N (S ω₀).seqDom n → ℂ}
    (hP₂ : ∀ ω, IsPot G Λ₀ ((S ω₀).innerSet Λ) (𝓛 ω) κ E₀ (ε₀ + F.tailEps (walkSeq (S ω₀).seqDom n mw hmw hC) CD (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) κ rr tI T₂) (5 / 3 * tI) (A.innerV ((S ω₀).innerSet Λ) rr Finset.univ (U ω) (w₂ ω) (f₂ ω) (V₂ ω)))
    {l : Ωs → Pr} (hl : ∀ ω, l ω ∈ 𝓛 ω)
    (hq : ∀ ω, WalkFamilies.pt hG (U ω) (w₂ ω (l ω)) = ⟨U ω, 0, 0, _root_.CoreLean.current (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) hG (U ω)⟩)
    (hf : ∀ ω, f₂ ω (l ω) = A.dataOf (S ω₀).size_eq (S ω₀).unitBonds (extendFluct hG (σ.outerBonds_subset_stepUnitBonds Λ) ((S ω).outerField Λ (A' ω))))
    (hVe : ∀ ω Y, WalkFamilies.Meets Λ₀ Y → coarseSet (S ω₀).seqDom hj Y ⊆ X → ∀ B ∈ SmallFd G (S₀ (S ω₀).seqDom n ((S ω₀).innerSet Λ) Y) (5 / 3 * tI),
      V₂ ω Y (l ω) B = V₀ (Fl ω) (pa ω) (RepArgs.ofBackground hG (aC (walkSeq (S ω₀).seqDom n mw hmw hC)) (U ω) (h ω)) Y B) :
    HasPart G W Rb An (stepSet hG (S ω₀).seqDom (Y := Y) W Yt Ys βd t n' γ₀ θ Bo δ g φ₁ φ₂ i Nb 𝒬 𝒟) Fl pa
      (fun ω => (PairOn.ofCurrent (aC (S ω₀).seqDom) hG Y (U ω), 1, h ω)) free
      (fun ω => A.innerE ((S ω).innerSet Λ) rr Finset.univ (U ω) (w₂ ω) (f₂ ω) ht (hP₂ ω) (l ω) X)
      (2 ^ 11 * PolymerGrid.C7 * epsHm cA E₀ εV' κ (S ω₀).seqDom.L (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) tI (thM F N Cr (((S ω₀).seqDom.L : ℝ) ^ (S ω₀).seqDom.mM) η) *
        Real.exp (-(23 / 20 * κ * (scaleGrid (S ω₀).seqDom (n + 1)).d X ∅))) := by
  refine StepBg.inner (ϑ := (H.ϑ n).toReal) (Tc := (S ω₀).castBonds ↑(C.fluctTestBonds hk σ.region)) hb hGc hle hδ hδ0 hA hBw hRX hγr hSb ht hX hCA hCR hR hg hφ₁ hφ₂ hθ hθ1 hNb
    hT₂ hmean him hV₀ hE₁ hε₁0 hV₁ hM hκ hκM hE₀ hε₀ hε₁ hε₂ hc hη hcond hθM hκ₂ hε hD hRb hV hfree h₂ hP₂ hl hq (fun ω c => ?_) hVe
  have k := HistoryTests.BoundaryChangeStep.outerFd_ofBackground (S := S ω) (a := aC (walkSeq (S ω₀).seqDom n mw hmw hC)) (U := U ω) (hOa ω)
  rw [hgS ω] at k
  rw [hf ω, A.dataOf_extendFluct]
  exact congrFun (congrArg A.lif k).symm c

/-- **The numbers `P(X)` of a family of steps** (Core, `eq:new-boundary-term`) are a part on the set of the arguments, if the seven terms are; the operators, the domains, and the
set `Λ` are the same for all the steps of the family. -/
theorem HasPart.familyPolymer {𝒜 : ScaleForms N (SequenceAverages.N0 (S ω₀).seqDom) → P → Set (BdArgs N (SequenceAverages.N0 (S ω₀).seqDom) j Y)}
    {tb : Ωs → BdArgs N (SequenceAverages.N0 (S ω₀).seqDom) j Y} {Ea Ed : Ωs → Finset (C.pi (n + 1) hk).Idx → ℂ}
    {Λ₀ Λ' : Finset (scaleGrid (S ω₀).seqDom (n + 1)).Idx} {bv V T : Ωs → Finset (scaleGrid (S ω₀).seqDom n).Idx → ℂ} {vR vW : Ωs → Finset A.cubes.Idx → ℂ}
    {Aout : ∀ ω, σ.outerBonds Λ → LieSpace (S ω).P.hG} {X : Finset (C.pi (n + 1) hk).Idx} {b₁ b₂ b₃ b₄ b₅ b₆ b₇ : ℝ}
    (h₁ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => Ea ω X) b₁) (h₂ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => Ed ω X) b₂)
    (h₃ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => ((S ω).jacobianFactorPolymer X : ℂ)) b₃)
    (h₄ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (A.outerPotential Λ₀ Λ' (bv ω) (V ω) (T ω)) X) b₄)
    (h₅ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vR ω) X) b₅)
    (h₆ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => A.remainderTerm (stepGrid (S ω₀).seqDom hj) (vW ω) X) b₆)
    (h₇ : HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => ((S ω).jacobianPolymer Λ (Aout ω) X : ℂ)) b₇) :
    HasPart G W Rb An 𝒜 Fl pa tb free (fun ω => (S ω).stepPolymer Λ A (Ea ω) (Ed ω) Λ₀ Λ' (bv ω) (V ω) (T ω) (vR ω) (vW ω) (Aout ω) X) (b₁ + b₂ + b₃ + b₄ + b₅ + b₆ + b₇) :=
  HasPart.stepPolymer (ΩD := fun _ => ΩD) S Λ (fun _ => A) h₁ h₂ h₃ h₄ h₅ h₆ h₇

end CoreLean.WilsonLoop

end
