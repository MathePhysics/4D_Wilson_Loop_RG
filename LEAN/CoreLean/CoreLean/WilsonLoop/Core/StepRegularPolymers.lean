module

public import CoreLean.WilsonLoop.Core.CentralPolymerLink
public import CoreLean.WilsonLoop.Core.CreatedTerms
public import CoreLean.WilsonLoop.Core.InnerVanishing

@[expose] public section

/-!
# The polymers away from the large fields are the new regular terms and the new terms `𝐑^{(n+1)}`

Core, the proof of `thm:step-density`, "The boundary terms vanish away from `Z_{n+1}`": for a polymer `X` in `Λ^{∼-1}` the function `𝖤^ã(X)` is the function
`𝖤(X)` of the step with the potentials `𝐕` and the new term `𝐑^{(n+1)}(X)`; with `𝖤^d(X)` and `𝖹(X)` this is the sum of the new regular terms over the points of
`X` and `𝐑^{(n+1)}(X)`.

* `ActStep.Em_zero_congr`: the function `𝖤(X')` with the mean `0` depends on the potentials at the domains in `X'` only.
* `FluctStep.innerE_eq_E_add_createdTerm`: the function `𝖤^ã(X)`.
* `exists_innerE_add_eq_stepSum_add`: the three terms.
-/

open Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField Contracted Contracted.Grid
open CoreLean.WilsonLoop (cubeSet createdTerm centralPolymer upperSide CubeGrid CoordinateSets blockPair avgHoloRadius)

variable {N : ℕ} [NeZero N]

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD)

/-- **The function `𝖤(X')` with the mean `0`** is the same for two data with the same cut-offs on `𝔤` and the same potentials at the domains `Y` with `Y'_0 ⊂ X'`. -/
theorem Em_zero_congr {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛 : Set Pr} {𝓛' : Set Pr'}
    {Gm Gm' : Type*} {κ E₁ ε₁ t₁ E₂ ε₂ t₂ : ℝ} (hle : G.carrier ≤ G.complexified) (hSb : Sb ⊆ bStarO S n) (ht₂ : 0 < t₂)
    (d₁ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₁ ε₁ t₁) (d₂ : FluctData G S n Λ Sb 𝓛' ℂ Gm' κ E₂ ε₂ t₂) (hχ : ∀ b, ∀ X ∈ G.lie, d₁.χ b X = d₂.χ b X)
    {l₁ : Pr} {l₂ : Pr'} {X' : Finset (scaleGrid S (n + 1)).Idx}
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t₂, d₁.V Y l₁ B = d₂.V Y l₂ B) {q : Quad (TT) N}
    (hq : Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.Zm X') q)
    (hχ₂ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d₂.χ b (Ad v X) = d₂.χ b X) :
    A.Em d₁ (fun _ => 0) q l₁ X' = A.Em d₂ (fun _ => 0) q l₂ X' := by
  refine A.Em_gauge (u := fun _ => 1) (fun _ => G.carrier.one_mem) hle hSb ht₂ d₁ d₂ (fun b Y hY v hv => ?_) (fun Y hY hYX B hB => ?_) hq
    (sameOps_of_eqOn (by rw [Quad.gauge_one]; exact Quad.EqOn.refl _ _)) fun b _ _ _ => ⟨G.lie_subset_lieC G.zero_mem_lie, (Ad_one _).symm⟩
  · exact (hχ b _ (GaugeGroup.Ad_mem_lie hv hY)).trans (hχ₂ b Y hY v hv)
  · have h1 : RelativeAverage.AdF ((fun _ => 1) ∘ SFCov.ups (hS S) S.mT S.k n) B = B := funext fun μ => funext fun x => Ad_one (B μ x)
    exact (congrArg (d₁.V Y l₁) h1).trans (hV Y hY.1 hYX B hB)

end ActStep

namespace FluctStep

variable {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
  {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
  (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀)

/-- **`𝖤^ã(X') = 𝖤(X') + 𝐑^{(n+1)}(X')` away from the outer field** (Core, the proof of `thm:step-density`), with the function `𝖤(X')` of the step at its
background: the cut-offs of the step are those of the sets `{‖X‖ < t}`, and the potentials of the two data of `𝐑^{(n+1)}` are, at the domains in `X'`, those of the
inner integral and those of the step. -/
theorem innerE_eq_E_add_createdTerm {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Λ : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    (hΛ : Λ = X.ΛF) {Sb : Set (Bd 𝒢.S n)} (hbs : Sb = 𝒢.bs) {r CA t T₂ η : ℝ} {X₀ X' : Finset (scaleGrid 𝒢.S (n + 1)).Idx}
    {U : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))} {w : Pr → QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)}
    {f : Pr → LBond (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) → Matrix (Fin N) (Fin N) ℂ} (h : X.A.IsInnerSystem Sb r X₀ 𝓛 CA t T₂ η U w f) (hX : X' ⊆ X₀)
    (hX' : X' ⊆ X.ΛF) (hCA : 1 ≤ CA * ((𝒢.S.L : ℝ) ^ 𝒢.S.mM) ^ (4 : ℕ)) {E₁ ε : ℝ} (ht : 0 < t)
    {V : Finset (scaleGrid 𝒢.S n).Idx → Pr → Fd N 𝒢.S n → ℂ} (hP : IsPot G Λ Sb 𝓛 κ E₁ ε (5 / 3 * t) (X.A.innerV Sb r X₀ U w f V))
    (hcut : ∀ b, ∀ s, 0 ≤ s → X.cut.χ b (𝒞.g * s) = if s < t then 1 else 0)
    {Pr' : Type*} [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛' : Set Pr'} {Gm : Type*} {E₂ ε₂ ε₃ t₂ : ℝ} (ht₂ : 0 < t₂)
    (dR : FluctData G 𝒢.S n Λ Sb 𝓛' ℂ Gm κ E₂ ε₂ t₂) (d : FluctData G 𝒢.S n Λ Sb 𝓛' ℂ Gm κ E₂ ε₃ t₂)
    (hχR : ∀ b, ∀ Y ∈ G.lie, dR.χ b Y = if ‖Y‖ < t then 1 else 0) (hχ : ∀ b, ∀ Y ∈ G.lie, d.χ b Y = if ‖Y‖ < t then 1 else 0)
    {U₁ : Config N (SequenceAverages.N0 (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC))} {w₁ : Pr' → QuadCoord hG (S := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)}
    {l : Pr} (hl : l ∈ 𝓛) {l' : Pr'} (hq : WalkFamilies.pt hG U (w l) = X.qBg) (hq₁ : WalkFamilies.pt hG U₁ (w₁ l') = X.qBg)
    (hf : ∀ c, cm c ∈ X.A.nearX Sb r X' → f l c = 0)
    (hVR : ∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ 𝒢.S n Sb Y) t₂, V Y l B = dR.V Y l' B)
    (hV : ∀ Y, (scaleGrid 𝒢.S n).Conn Y → coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ 𝒢.S n Sb Y) (𝔫.εf / 𝒞.g),
      d.V Y l' B = (𝒱.Vb 𝒢 𝒞 (gset 𝒢.S n Y)).V B) :
    X.A.innerE Sb r X₀ U w f ht hP l X' = X.E 𝒱 X' + createdTerm X.A dR d U₁ w₁ X' l' := by
  subst hΛ hbs
  have hadm := (h.adm_one hCA hl).mono (ActStep.Zm_mono X.A hX)
  rw [hq] at hadm
  have h1 := ActStep.innerE_eq_Em_zero (A := X.A) X.walks.2.2.2.2.le X.bs_sub X.lieC hCA h hX ht hP ht₂ dR (fun b Y hY => (hχR b Y hY).symm) hl (l' := l') hf hVR
  have h2 : X.A.Em d (fun _ => 0) X.qBg l' X' = X.A.Em (X.dBg 𝒱) (fun _ => 0) X.qBg 0 X' := by
    refine X.A.Em_zero_congr X.lieC X.bs_sub (div_pos X.εf_pos 𝒞.g_pos) d (X.dBg 𝒱) (fun b Y hY => (hχ b Y hY).trans (hcut b _ (norm_nonneg Y)).symm) hV hadm
      fun b Y hY v hv => ?_
    change X.cut.χ b (𝒞.g * ‖Ad v Y‖) = X.cut.χ b (𝒞.g * ‖Y‖)
    rw [GaugeGroup.opNorm_Ad hv]
  unfold createdTerm
  rw [h1, hq, hq₁, h2, X.E_eq_Em 𝒱 hX', add_sub_cancel]

end FluctStep

/-- **The polymers away from the large fields** (Core, the proof of `thm:step-density`): `𝖤(W) + 𝖤^d(W) + 𝖹(W)` is the sum of the new regular terms of the step over
the points of `W`, at the restriction of the background. -/
theorem exists_sum_newE_bg {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    {rG : ℝ} (hrG : G.IsLogRadius rG) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
      {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞)
      (𝒱 : LAPots 𝔫 hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀),
      𝔫.F.cGam ≤ c₀ → 𝔫.γ ≤ γ₀ → 𝔫.rM = avgHoloRadius rG 𝒢.S.L → ∀ {Br : ℝ} (hBr : 1 ≤ Br), Br ≤ 𝒢.Q.Br → ∀ {a₀ a₁ : ℝ}, X.SpaceRadii Br a₀ a₁ → mm / 2 ≤ a₀ →
      ∀ {W : Finset (scaleGrid 𝒢.S (n + 1)).Idx}, (scaleGrid 𝒢.S (n + 1)).Conn W → X.gs W ⊆ 𝒢.Λ →
      ∀ {m : ℕ} [NeZero m] [NeZero (𝒢.S.L * m)] (e : m = nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k (n + 1)) (h : nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n = 𝒢.S.L * m) {g : CubeGrid (𝒢.S.L * m)},
      g.side = upperSide 𝒢.S → g.num = scaleCells 𝒢.S (n + 1) → ∀ {W' : Finset g.Idx},
      (∀ (c : (scaleGrid 𝒢.S (n + 1)).Idx) (c' : g.Idx), (∀ ν, (c ν).val = (c' ν).val) → (c ∈ W ↔ c' ∈ W')) →
      ∀ {T : CoordinateSets 𝒢.S.L m} {V : Config N (𝒢.S.L * m)},
      (∀ c : Bd 𝒢.S (n + 1), levelPoint 𝒢.S (n + 1) c.2 ∈ 𝒢.S.Ω (n + 1) → (c.1, c.2.cast e.symm) ∈ T.coarse) →
      (∀ c ∈ T.coarse, ∀ τ w, blockPair 𝒢.S.L c.1 c.2 w → blockPair 𝒢.S.L c.1 c.2 (w + unit _ τ) → X.avg.cast h τ w = V τ w) →
        X.E 𝒱 W + X.detPolymer hBr W + ((centralPolymer hG rG 𝒢.S.L g (𝒢.S.L ^ 𝒢.S.mM) V T.coarse W' : ℝ) : ℂ) =
          ∑ᶠ (z : 𝒢.Tr) (_ : z ∈ 𝒢.S.TL (n + 1) ∩ X.gs W), X.newE 𝒱 Br hBr (X.gs W) (𝒢.bg (X.gs W)) z := by
  obtain ⟨c₀, hc₀, γ₀, hγ₀, H⟩ := exists_stepSum_bg hG G.isClosed_mats hconn (Nat.one_le_iff_ne_zero.2 (NeZero.ne N)) R₀ hR₀
  refine ⟨c₀, hc₀, γ₀, hγ₀, ?_⟩
  intro P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀ 𝔫 𝒢 𝒞 X 𝒱 hc hγ hrr Br hBr hQ a₀ a₁ hR hmm W hWc hW m _ _ e h g hside hnum W' hWW T V hT hV
  rw [X.sum_newE_points 𝒱 hBr hWc.nonempty, H X 𝒱 hc hγ hBr hQ hR hmm hWc hW, X.Zd_eq_centralPolymer hconn hrG hrr hBr hW e h hside hnum hWW hT hV]

end WalkFamilies
end CoreLean

end
