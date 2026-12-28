module

public import CoreLean.RemBracket

@[expose] public section

/-! # `T₂E_g = −½⟨A, C^*Δ^{(n)}CA⟩` and `E_g − T₂E_g = g⁻²·gBracket(gCA)`

The proof of `lem:remainder-local`(i): "By `eq:fluctuation-weight`, `E_g + E_J = −½⟨A, C^*Δ^{(n)}CA⟩ + 𝐏^{(n)}(g; A)`.
In `eq:fluctuation-remainder` the terms with the factor `g⁻²` vanish to the third order in `A` … Hence
`T₂𝐏^{(n)} = T₂E_J`, so `T₂E_g = −½⟨A, C^*Δ^{(n)}CA⟩`." With `𝐏^{(n)} = E_J + g⁻²·gBracket(gCA)`
(`fluctRemainder_eq_bracket`) the Jacobian terms cancel, and `E_g = −½g⁻²q(A) + g⁻²·gBracket(gCA)` with the quadratic
form `q(A) = ⟨B, Δ^{(n)}B⟩` at `B = gCA`, which at the background is
`⟨H₁ΛB, ΓH₁ΛB⟩ − 2⟨H₁ΛhC̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)` (`unitForm_eq_gamma`), a quadratic form `Q(B, B)` (`uQuad_eq_bil`:
`C̃^{(2)}` is the part of the second order of `D̃`, `𝐆^{(2)}` a sum of `tr(B̃B)²`). `T₂` fixes a quadratic form and
annihilates a function vanishing to the third order (`T2_quad_add_cubic`).
* `T2_quad_add_cubic`, `prBil`, `prCur`, `uQuad`, `uQuad_eq_bil`, `Eg_T2`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean

namespace RemainderLocal

open WalkLocal

/-- **`T₂(aQ(A, A) + b·r(A)) = aQ(A, A)`** for a bilinear form `Q` and `r` vanishing to the third order. -/
theorem T2_quad_add_cubic {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Q : (ι → F) →L[ℂ] (ι → F) →L[ℂ] ℂ) {r : (ι → F) → ℂ} (hr : ContDiffAt ℂ 2 r 0)
    (hc : RetainedPotentialCubic r) (a b : ℂ) (A : ι → F) :
    T2 (fun x => a * Q x x + b * r x) A = a * Q A A := by
  set q : (ι → F) → ℂ := fun x => a * Q x x
  set s : (ι → F) → ℂ := fun x => b * r x
  have hs := cubic_const_mul hr hc b
  have hsd : ContDiffAt ℂ 2 s 0 := contDiffAt_const.mul hr
  have hq : ∀ y, HasFDerivAt q (a • (Q + Q.flip) y) y := fun y => (hasFDerivAt_quad Q y).const_mul a
  have hq' : fderiv ℂ q = fun y => a • (Q + Q.flip) y := funext fun y => (hq y).fderiv
  have hd : ∀ᶠ x in 𝓝 (0 : ι → F), DifferentiableAt ℂ s x :=
    (hsd.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num)
  have hEq : fderiv ℂ (fun x => q x + s x) =ᶠ[𝓝 0] fun x => a • (Q + Q.flip) x + fderiv ℂ s x := by
    filter_upwards [hd] with x hx
    rw [fderiv_fun_add (hq x).differentiableAt hx, hq']
  have hD : DifferentiableAt ℂ (fderiv ℂ s) 0 :=
    (hsd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : HasFDerivAt (fun x => a • (Q + Q.flip) x) (a • (Q + Q.flip)) (0 : ι → F) :=
    (Q + Q.flip).hasFDerivAt.const_smul a
  have h0 : q 0 + s 0 = 0 := by simp [q, s, hc.1]
  have h1 : fderiv ℂ (fun x => q x + s x) 0 = 0 := by
    rw [hEq.eq_of_nhds, hs.2.1, map_zero, smul_zero, zero_add]
  have h2 : fderiv ℂ (fderiv ℂ (fun x => q x + s x)) 0 = a • (Q + Q.flip) := by
    rw [hEq.fderiv_eq, fderiv_fun_add hL.differentiableAt hD, hL.fderiv, hs.2.2, add_zero]
  show T2 (fun x => q x + s x) A = a * Q A A
  unfold T2
  rw [show (fun x => q x + s x) 0 = q 0 + s 0 from rfl, h0, h1, h2]
  simp only [ContinuousLinearMap.zero_apply, zero_add, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  ring

end RemainderLocal

namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The bilinear form `(B, B') ↦ ⟨H₁ΛB, ΓH₁ΛB'⟩` at the pair `(U, J(U))` of the old sequence. -/
def prBil (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
    (Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      (((ConcretePairing.pairForm1 (N := N) (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n))).compl₂
        (GammaOp (S := oldSeq S n) hG Ω U ∘ₗ retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U ∘ₗ
          (constraintRowL (N := N) S n).toLinearMap)) ∘ₗ
        (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U ∘ₗ (constraintRowL (N := N) S n).toLinearMap)))

lemma prBil_apply (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (X Y : Form1 N (nn (hS S) S.mT S.k n)) :
    prBil hG S n Ω U X Y = ConcretePairing.pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n X))
      (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n Y))) := by
  simp only [prBil, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe]

/-- The functional `B ↦ ⟨H₁ΛB, 𝐉⟩` at the pair `(U, J(U))` of the old sequence. -/
def prCur (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n))) :
    Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    (((ConcretePairing.pairForm1 (N := N) (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n))).flip
      (current (aC (oldSeq S n)) hG U)) ∘ₗ
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U ∘ₗ (constraintRowL (N := N) S n).toLinearMap))

lemma prCur_apply (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Ω : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (X : Form1 N (nn (hS S) S.mT S.k n)) :
    prCur hG S n Ω U X = ConcretePairing.pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n X)) (current (aC (oldSeq S n)) hG U) := rfl

/-- **The unit form at the background** (the right side of `unitForm_eq_gamma`):
`⟨H₁ΛB, ΓH₁ΛB⟩ − 2⟨H₁ΛhC̃^{(2)}(B), 𝐉⟩ + 𝐆^{(2)}(B)`. -/
def uQuad (hG : G.LieInput) (S : SeqDom) (n : ℕ) (Ω : Set (Tor (ellT S.L S.mT))) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) (B : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  ConcretePairing.pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n B))
      (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n B))) -
    2 * ConcretePairing.pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n (σ.hmap fun c => σ.Ct2 B c)))
      (current (aC (oldSeq S n)) hG U) +
    G2 S n σ.Vref B

open Classical in
/-- **The unit form at the background is a quadratic form**: `uQuad(B) = Q(B, B)`. -/
theorem uQuad_eq_bil (hG : G.LieInput) (S : SeqDom) {Ω : Set (Tor (ellT S.L S.mT))} (n : ℕ) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (U : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM) :
    ∃ Q : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ,
      ∀ B, uQuad hG S n Ω σ U B = Q B B := by
  set D2 := fderiv ℂ (fderiv ℂ (fun B => prCur hG S n Ω U (σ.hmap (Dset σ (a7 (hS S) rM) B)))) 0
  set F := Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1))
  set Fx := Finset.univ.filter (fun x : Pts (hS S) => offP (hS S) x ≠ 0)
  refine ⟨prBil hG S n Ω U - (2 : ℂ) • ((2 : ℂ)⁻¹ • D2) +
    ∑ y ∈ F, ∑ x ∈ Fx, (trBil (N := N)).bilinearComp (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)
      (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x), fun B => ?_⟩
  have hC := secondPart_comp_hD σ hh hmT hj hrM (prCur hG S n Ω U) B
  rw [prCur_apply] at hC
  unfold uQuad
  rw [← hC, ← prBil_apply]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.bilinearComp_apply, trBil_apply, G2,
    secondPart, smul_eq_mul, D2, F, Fx]

/-- **`T₂E_g = −½g⁻²q` and `E_g − T₂E_g = g⁻²·gBracket(gCA)`**: for a function `E_g` of `A` which is
`−½g⁻²uQuad(gCA) + g⁻²·gBracket(gCA)`, under the hypotheses of `gBracket_cubic`. -/
theorem Eg_T2 (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    (g : ℝ) (Eg : Form1 N (nn (hS S) S.mT S.k n) → ℂ)
    (hEg : ∀ A, Eg A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A))) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    T2 Eg A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) ∧
      Eg A - T2 Eg A = ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  obtain ⟨Q, hQ⟩ := uQuad_eq_bil (Ω := Ω) hG S n σ U hh hmT hj hrM
  set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  obtain ⟨hc, hcd⟩ := gBracket_cubic hG S n m₁ hm σ U d hh hmT hj hrM hW hgood
  have hcL : RetainedPotentialCubic (fun A => gBracket hG S n m₁ hm σ U d (L A)) :=
    cubic_comp (h := L) (map_zero L) hcd L.contDiff.contDiffAt hc.1 hc.2.1 fun u v => by rw [hc.2.2]; rfl
  have hcLd : ContDiffAt ℂ 2 (fun A => gBracket hG S n m₁ hm σ U d (L A)) 0 := by
    have : ContDiffAt ℂ 2 (gBracket hG S n m₁ hm σ U d) (L 0) := by rw [map_zero]; exact hcd
    exact this.comp 0 L.contDiff.contDiffAt
  have hE : Eg = fun x => (-(1 / 2) * ((g : ℂ) ^ 2)⁻¹) * (Q.bilinearComp L L) x x +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (L x) := by
    funext x
    rw [hEg x, ContinuousLinearMap.bilinearComp_apply, ← hQ, hL]
  have hT : T2 Eg A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) := by
    rw [hE, T2_quad_add_cubic _ hcLd hcL, ContinuousLinearMap.bilinearComp_apply, ← hQ, hL]
  refine ⟨hT, ?_⟩
  rw [hT, hEg A]
  ring

end RetainedUnit
end CoreLean
