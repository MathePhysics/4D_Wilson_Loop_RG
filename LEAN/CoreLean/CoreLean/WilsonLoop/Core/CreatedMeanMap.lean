module

public import CoreLean.WilsonLoop.Core.CreatedGrid
public import CoreLean.WilsonLoop.Core.CreatedInvariance
public import CoreLean.WilsonLoop.Core.StepRegularPolymers

@[expose] public section

/-!
# The functions `𝖤(X')` at corresponding pairs with arbitrary representatives

Core (`BALABAN_CORE.tex`), `cor:step-r-invariance`(ii): the transport of a representative of a pair is a representative of the transported pair, but the new term is
formed at any representative of it. The functions `𝖤(X')` agree also in this case: they depend on the pair only, and at the transported representative they are the
functions of the first setting.

* `FluctData.exists_atPoint`: the data at one point of the parameters.
* `ActGrid.Em_zero_rep`: the functions `𝖤(X')` at a quadruple `q'` which represents the same pair as the transport of `q`.
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkFamilies WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps BlockFormDirichlet.LayerBump RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The data at one point `l₀` of the parameters**, without marked factors. -/
theorem _root_.CoreLean.WalkFamilies.FluctData.exists_atPoint {S : SeqDom} {n : ℕ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}
    {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Gm : Type*} {κ E₀ ε t : ℝ} (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε t)
    {l₀ : Pr} (hl : l₀ ∈ 𝓛) : ∃ e : FluctData G S n Λ Sb (Set.univ : Set (Fin 0 → ℂ)) ℂ PEmpty.{1} κ E₀ ε t,
      e.χ = d.χ ∧ ∀ Y l A, e.V Y l A = d.V Y l₀ A :=
  ⟨{ χ := d.χ
     χ_meas := d.χ_meas
     χ_nonneg := d.χ_nonneg
     χ_le := d.χ_le
     χ_one := d.χ_one
     χ_zero := d.χ_zero
     V := fun Y _ A => d.V Y l₀ A
     V_meas := fun Y hY _ _ => d.V_meas Y hY l₀ hl
     V_holo := fun _ _ _ _ => analyticOnNhd_const
     V_bd := fun Y hY _ _ A hA => d.V_bd Y hY l₀ hl A hA
     D := fun g => g.elim
     D_ne := fun g => g.elim
     D_sub := fun g => g.elim
     X := fun g => g.elim
     X_meas := fun g => g.elim
     X_holo := fun g => g.elim
     Xs := fun g => g.elim
     X_bd := fun g => g.elim }, rfl, fun _ _ _ => rfl⟩

variable {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S S' : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {hj' : n + 1 ≤ S'.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hmw' : mw ≤ (oldSeq S' n).mM} {hC' : RetainedBaseCells (oldSeq S' n) mw} {γ CD CD' : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {A : ActStep hG rM F hj hmw hC ΩD γ CD} {ΩD' : Set (Tor (ellT S'.L S'.mT))} [Fact (S'.IsWide ΩD')]
  {A' : ActStep hG rM F hj' hmw' hC' ΩD' γ CD'} {P : Finset (scaleGrid S (n + 1)).Idx} (D : ActGrid A A' P)
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Λ' : Finset (scaleGrid S' (n + 1)).Idx} {Λs : Set (Tor (ellT S.L S.mT))}
  {Λs' : Set (Tor (ellT S'.L S'.mT))} {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [FiniteDimensional ℂ Pr]
  [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] [FiniteDimensional ℂ Pr'] {𝓛 : Set Pr} {𝓛' : Set Pr'} {Gm Gm' : Type*} {κ E₀ ε ε' t t' : ℝ}

/-- **The functions `𝖤(X')` with the mean `0` at corresponding pairs**: `q''` is the transport of `q`, and `q'` represents on `τ(X')` the same pair as `q''`. The
cut-offs correspond and are invariant, and the potentials correspond at the domains in `X'`. -/
theorem _root_.CoreLean.WalkFamilies.ActGrid.Em_zero_rep {Sb : Set (Bd S n)} {Sb' : Set (Bd S' n)} (hS₁ : Sb = bStarΛ S n Λs) (hS₂ : Sb' = bStarΛ S' n Λs') (hRX : 32 * S'.L ≤ F.RX + 9) (hle : G.carrier ≤ G.complexified) (hΛ : Λs ⊆ stepO S n)
    (hΛ' : Λs' ⊆ stepO S' n) (hP : gset S (n + 1) P ⊆ Λs) (hP' : gset S' (n + 1) (P.image (D.φ (n + 1))) ⊆ Λs') (hPΛ : P ⊆ Λ)
    (hPΛ' : P.image (D.φ (n + 1)) ⊆ Λ') (d : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε t)
    (d' : FluctData G S' n Λ' Sb' 𝓛' ℂ Gm' κ E₀ ε' t') (hε : ε' = ε) (htt : t' = t) (ht : 0 < t)
    (hχ : ∀ b b', D.BRel b b' → b ∈ Sb → d'.χ b' = d.χ b) (hχ₁ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d.χ b (Ad v X) = d.χ b X)
    (hχ₂ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d'.χ b (Ad v X) = d'.χ b X) {l : Pr} (hl : l ∈ 𝓛) {l' : Pr'} (hl' : l' ∈ 𝓛')
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ P → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t,
      ∀ B' ∈ SmallFd G (S₀ S' n Sb' (Y.image (D.φ n))) t, (∀ b b', D.BRel b b' → B' b'.1 b'.2 = B b.1 b.2) →
        d'.V (Y.image (D.φ n)) l' B' = d.V Y l B)
    {cA CA Cr : ℝ} (hc : ActConst F N (Module.finrank ℝ (HS hG)) cA CA Cr) (hcond : ActCond F S cA CA κ ε t)
    {U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))} (hU : ∀ μ x, U μ x ∈ G.carrier)
    {U' : Config N (SequenceAverages.N0 (walkSeq S' n mw hmw' hC'))} (hU' : ∀ μ x, U' μ x ∈ G.carrier)
    {w : QuadCoord hG (S := walkSeq S n mw hmw hC)} (hadm : A.AdmT P CA U w) {w' : QuadCoord hG (S := walkSeq S' n mw hmw' hC')}
    (hadm' : A'.AdmT (P.image (D.φ (n + 1))) CA U' w')
    (heq : (WalkFamilies.pt hG U' w').EqOn (D.W.τ.transportQuad (gfine S (n + 1) P) (WalkFamilies.pt hG U w)) (D.W.τ.map '' gfine S (n + 1) P))
    (hgood : D.W.τ.σ = 1 ∨ ∀ (Z : Finset (scaleGrid S (n + 1)).Idx) (hZ : Z ⊆ P), ∀ x ∈ (D.restr hZ).W.inn.X,
      SGoodCOn (S := walkSeq S n mw hmw hC) (D.restr hZ).W.inn.X (WalkFamilies.pt hG U w).U x ((walkSeq S n mw hmw hC).toDomSeq.sc x + 1))
    (hq : WalkFamilies.Admissible A.hD F.RW (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.Zm P) (WalkFamilies.pt hG U w))
    {q' : Quad (walkSeq S' n mw hmw' hC') N} (hs : A'.SamePair (P.image (D.φ (n + 1))) (WalkFamilies.pt hG U' w') q') :
    A'.Em d' (fun _ => 0) q' l' (P.image (D.φ (n + 1))) = A.Em d (fun _ => 0) (WalkFamilies.pt hG U w) l P := by
  subst hS₁ hS₂ hε htt
  obtain ⟨e, he, heV⟩ := d.exists_atPoint hl
  obtain ⟨e', he', heV'⟩ := d'.exists_atPoint hl'
  have hone : ∀ (S : SeqDom) (B : Fd N S n), AdF ((fun _ => 1) ∘ SFCov.ups (hS S) S.mT S.k n) B = B := fun S B => funext fun μ => funext fun x => Ad_one (B μ x)
  have hSb : bStarΛ S n Λs ⊆ bStarO S n := fun b hb => hb.1
  have hSb' : bStarΛ S' n Λs' ⊆ bStarO S' n := fun b hb => hb.1
  have h1 := Em_zero_gauge A' hRX hle hSb' ht d' e' (u := fun _ => 1) (fun _ => G.carrier.one_mem)
    (fun b X hX v hv => by rw [he']; exact hχ₂ b X hX v hv) (l₁ := l') (l₂ := 0) (X' := P.image (D.φ (n + 1)))
    (fun Y _ _ B _ => by rw [heV']; exact congrArg (d'.V Y l') (hone S' B)) hs.adm
    ((congrArg (fun q => A'.SamePair (P.image (D.φ (n + 1))) q q') (Quad.gauge_one (WalkFamilies.pt hG U' w'))).mpr hs)
  have h2 := D.Em_zero_map hΛ hΛ' hP hP' hPΛ hPΛ' e e' (fun b b' hb hbS => by rw [he, he']; exact hχ b b' hb hbS) (l := 0) (mem_univ _)
    (fun Y hY hYP l _ B hB B' hB' h => by rw [heV, heV']; exact hV Y hY hYP B hB B' hB' h) hc hcond isOpen_univ hU hU' (w := fun _ => w)
    analyticOnNhd_const (fun _ _ => hadm) (w' := fun _ => w') analyticOnNhd_const (fun _ _ => hadm') heq hgood
  have h3 := A.Em_zero_congr hle hSb ht e d (fun b X _ => by rw [he]) (l₁ := 0) (l₂ := l) (X' := P) (fun Y _ _ B _ => heV Y 0 B) hq hχ₁
  exact h1.trans (h2.trans h3)

end CoreLean.WilsonLoop

end
