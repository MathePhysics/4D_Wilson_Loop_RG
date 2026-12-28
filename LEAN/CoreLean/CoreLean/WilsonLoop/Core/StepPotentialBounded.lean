module

public import CoreLean.WilsonLoop.Core.StepPotentialParts
public import CoreLean.WilsonLoop.Core.ArgRangedStep

@[expose] public section

/-!
# The parts of the potentials at the arguments with the bounds of a step

Core, the proof of `prop:inner-pairs`. At the arguments with the bounds of a step (`boundedArgs`) the field `a_Y` is the part of the outer field `σ(r, h)` on the bonds of `Y`. It is a field of the
localised action below its threshold, and it satisfies the hypotheses of the ranged potentials.

* `StepParts.of_boundedArgs`: the parts of the potentials at these arguments, from the ranged potentials under the hypotheses `RangedArgs`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal MultiscaleAverages RetainedUnit
  RetainedGauge RetainedSmallField RetainedVariational WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {j : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
  {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
  {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {P ι : Type*}

variable {𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀}
  {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {O : StepObjs hG rM F (S := 𝒢.S) hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {Λ₀ : Finset (scaleGrid 𝒢.S (n + 1)).Idx} {Q : Finset (scaleGrid 𝒢.S n).Idx → Prop}
  {T : Finset (FinerIdx hj.le)} {f : FinerIdx hj.le → Config N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S) → ℂ}
  {hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)} {w : Site (SequenceAverages.N0 𝒢.S) → ℝ} {Tb : Finset ι}
  {τ : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → RepArgs N (SequenceAverages.N0 𝒢.S) j → ι → BoundaryTerm N 𝒢.S n hj.le}
  {Sb Sc Tc Bw : Set (Bd 𝒢.S n)} {Y₀ D₀ : Finset (Site (SequenceAverages.N0 𝒢.S))} {Rb Bo : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))}
  {An : Finset (Site (SequenceAverages.N0 𝒢.S))} {Nb : Set (Fin 4 × Site (SequenceAverages.N0 𝒢.S))} {Yt Ys : Set 𝒢.Tr} {δ : Fin j → ℝ} {i : Fin j}
  {𝒟 : ScaleForms N (SequenceAverages.N0 𝒢.S) → P → Set (RepArgs N (SequenceAverages.N0 𝒢.S) j)} {t n' γ₀ θ φ₁ φ₂ ϑ t₁ ε₂ : ℝ}

/-- **The parts of the potentials of a step at the arguments with its bounds.** The sets: the zones of the bounds contain `Y^∼ ∩ W_p`, its sites and those of `Y` in the zone of the walks lie in
`D₀`, and the bonds which start in `Y` are bonds at which the term reads. The numbers: the sum of the inner and the outer field is below the threshold `ε^f` and in the range of the rows. -/
theorem StepParts.of_boundedArgs (hδ : δ i ≤ 1 / 32) (hδ0 : 0 ≤ δ i) (hφ : 0 ≤ φ₂) (hθ : 0 ≤ θ) (hβ : 0 ≤ 𝒢.Q.βd) (ht₁ : 0 < t₁) (hbs : 𝒢.bs = bStarO 𝒢.S n) (hSb : Sb ⊆ 𝒢.bs)
    (hBw : ∀ b ∈ Bw, fineRec hmw' hC b ∈ Bo i)
    -- the classes of the old terms
    (hreads : ∀ Fl p Y, Meets Λ₀ Y → Q Y → ReadsClass 𝒢 𝒞.T (gset 𝒢.S n Y) (𝒟 Fl p))
    -- the sets
    (hzt : ∀ Y, Cubes.IsConn Y → Q Y → tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Yt)
    (hzs : ∀ Y, Cubes.IsConn Y → Q Y → tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) ∩ latSupport 𝒢.S 𝒢.Wp ⊆ Ys)
    (hsites : ∀ Y, Cubes.IsConn Y → Q Y → ∀ y, 𝒢.S.ef y ∈ tilde 𝒢.S 𝒢.side (gset 𝒢.S n Y) → y ∈ 𝒢.Wp → y ∈ D₀)
    (hwalk : ∀ Y, Cubes.IsConn Y → Q Y → ∀ z, 𝒢.S.ef z ∈ gset 𝒢.S n Y → z ∈ walkZone O.hD F.RW → z ∈ D₀)
    (hstart : ∀ Y, Cubes.IsConn Y → Q Y → ∀ b : Bd 𝒢.S n, levelPoint 𝒢.S n b.2 ∈ gset 𝒢.S n Y → (fineRec hmw' hC b).2 ∈ Y₀)
    (hbonds : ∀ Y, Cubes.IsConn Y → Q Y → ∀ b : Bd 𝒢.S n, levelPoint 𝒢.S n b.2 ∈ gset 𝒢.S n Y → b ∈ Sc → fineRec hmw' hC b ∈ Rb i)
    -- the numbers
    (hεf : 𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))) ≤ 𝔫.εf)
    (hadm : ∀ Y, Cubes.IsConn Y → Q Y → ∀ {x : RepArgs N (SequenceAverages.N0 𝒢.S) j}, x.IsBase G → x.LieForms G → IsStepArg hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ x.U x.A x.K x.ψ x.p →
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) (𝒢.S.ef ⁻¹' gset 𝒢.S n Y)
        (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x))
    {Cb rs : ℝ} (hCb : 0 ≤ Cb)
    (hnums : ∀ (U₁ : Config N (SequenceAverages.N0 𝒢.S))
      (v : Form1 N (SequenceAverages.N0 𝒢.S) × Form2 N (SequenceAverages.N0 𝒢.S) × Form0 N (SequenceAverages.N0 𝒢.S) × Form1 N (SequenceAverages.N0 𝒢.S))
      (A : Fd N 𝒢.S n), ‖(𝒞.g : ℂ) • A‖ ≤ rs → FieldNums O (Quad.move U₁ v) 𝒞.g A (Cb * ‖(𝒞.g : ℂ) • A‖))
    (hrs : 𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))) ≤ rs)
    (hrows : 16 * Real.exp (112 * κp) * (Cb * (𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))))) ≤ c₁₂)
    -- the ranged potentials
    (hrest : ∀ Fl p Y, Cubes.IsConn Y → Q Y →
      RangedArgs hG O Y₀ D₀ Rb An Fl (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ i Nb 𝒟 Fl p)
        (fun x => x.cutOuterFd hG hmw' hC 𝒞.g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) (S₀ 𝒢.S n Sb Y) t₁ (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))) 𝒞.g
        (Cb * (𝒞.g * (t₁ + (1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))))) Yt Ys 𝒢.Q.βd t n' γ₀ Y →
      ∃ b₃ b₄ b₅ : ℝ,
        IsArgPotential hG Y₀ D₀ Rb An Fl (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ i Nb 𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => layerPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.cutOuterFd hG hmw' hC 𝒞.g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) T
            (fun i => pairFn hG (quadPair (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x)) (f i))
            (fun i hi => ⟨(hT i hi).1, (hT i hi).2.formReads_pairFn hG _⟩) Y) b₃ ∧
        IsArgPotential hG Y₀ D₀ Rb An Fl (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ i Nb 𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => weightedPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.cutOuterFd hG hmw' hC 𝒞.g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) w Y) b₄ ∧
        IsArgPotential hG Y₀ D₀ Rb An Fl (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ i Nb 𝒟 Fl p) (S₀ 𝒢.S n Sb Y) t₁
          (fun x B => boundaryPot O (RepArgs.quad (T := WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) x) 𝒞.g (B + x.cutOuterFd hG hmw' hC 𝒞.g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) Tb
            (τ Fl p x) Y) b₅ ∧
        b₃ + b₄ + b₅ ≤ ε₂ * Real.exp (-(4 / 5) * κ * dn Y)) :
    StepParts 𝔫 𝒞 O Λ₀ Q (fun Fl Y x => x.cutOuterFd hG hmw' hC 𝒞.g ϑ Sc Tc Bw (S₀ 𝒢.S n 𝒢.bs Y) i Fl) T f hT w Tb τ Sb Y₀ D₀ Rb An
      (boundedArgs hG 𝒢.S Yt Ys 𝒢.Q.βd t n' γ₀ θ Bo δ 𝒞.g φ₁ φ₂ i Nb 𝒟) t n' γ₀ t₁ ((1 + θ) * (φ₂ + 5 * (𝒞.g⁻¹ * δ i))) ε₂ where
  layer Fl p Y hm hQ := isLayerArg_cutOuterFd 𝒞.g_pos hδ hδ0 hφ hθ hβ ht₁ hBw (fun _ hb => hSb hb.1) (fun _ hb => hb.1) (hzt Y hm.1 hQ) (hzs Y hm.1 hQ) (hsites Y hm.1 hQ)
    (fun b hb _ => hstart Y hm.1 hQ b hb.2.1) (fun b hb _ h => hbonds Y hm.1 hQ b hb.2.1 h) hεf
  reads Fl p Y hm hQ := (hreads Fl p Y hm hQ).mono fun _ hx => hx.2.1
  zero Fl p Y x _ μ y h := cutOuterFd_eq_zero h
  le Fl p Y x hx _ _ μ y := norm_cutOuterFd_le 𝒞.g_pos hδ hδ0 hφ hθ hBw hx μ y
  rest Fl p Y hY hQ := hrest Fl p Y hY hQ (rangedArgs_cutOuterFd (Rc := S₀ 𝒢.S n 𝒢.bs Y) hY 𝒞.g_pos hδ hδ0 hφ hθ ht₁ hBw (fun b hb _ => hstart Y hY hQ b hb.2.1)
    (fun b hb _ h => hbonds Y hY hQ b hb.2.1 h) (hwalk Y hY hQ) (hadm Y hY hQ) hCb hnums hrs hrows)

end CoreLean.WilsonLoop

end
