module

public import CoreLean.RemDMap
public import CoreLean.RemP
public import CoreLean.RemGaugeCubic
public import CoreLean.RemWeightAlg

@[expose] public section

/-! # The terms of `𝐏^{(n)}` with the factor `g⁻²` vanish to the third order

The proof of `lem:remainder-local`(i): "In `eq:fluctuation-remainder` the terms with the factor `g⁻²` vanish to the
third order in `A`: `D̃₃`, `𝖶`, and `𝐆₃` vanish to the third order, and `D̃(B)` to the second (Propositions
`prop:unit-linearising` and `prop:action-fluctuation`)." As functions of `B`:
* `⟨H₁ΛhD̃₃(B), 𝐉⟩ = ℓ(hD̃(B)) − secondPart(ℓ ∘ hD̃)(B)` (`secondPart_comp_hD`), and `ℓ ∘ hD̃` vanishes with its first
  derivative at `0` (`hD_order_two`): `cubic_sub_secondPart`;
* `⟨H₁ΛB, Δ₁H₁ΛhD̃(B)⟩` and `½⟨H₁ΛhD̃(B), Δ₁H₁ΛhD̃(B)⟩` are bilinear in `(B, hD̃(B))` and `(hD̃(B), hD̃(B))`, and
  `hD̃'(0) = 0`: `bilin_derivs`;
* `𝖶(ΛB')`, `B' = B − hD̃(B)`: `𝖶` vanishes to the third order (`prop:action-fluctuation`(c)), `cubic_comp`;
* `𝐆(B') − ½𝐆^{(2)}(B)`: per block and point `gauge_pair_cubic` at `Φ(B) = B − hD̃(B)`, `Φ'(0) = id`.
* `gBracket` (the bracket of `g⁻²` in `fluctRemainder`), `fluctRemainder_eq_bracket`, `gBracket_cubic`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section General

variable {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)

omit [NeZero N] in
lemma hmap_sub (D D' : Fin 4 × CoarseL h m k j → Mat) :
    σ.hmap (fun c => D c - D' c) = σ.hmap D - σ.hmap D' := by
  simp only [CoordSetting.hmap, map_sub, Finset.sum_sub_distrib]

/-- **`ℓ(hD̃₃(B))` vanishes to the third order** for a continuous linear functional `ℓ`. -/
theorem cubic_hD3 (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) (ℓ : Form1 N (nn h m k j) →L[ℂ] ℂ) :
    RetainedPotentialCubic (fun B => ℓ (σ.hmap fun c => Dset σ (a7 h rM) B c - σ.Ct2 B c)) ∧
      ContDiffAt ℂ 2 (fun B => ℓ (σ.hmap fun c => Dset σ (a7 h rM) B c - σ.Ct2 B c)) 0 := by
  have hDa := hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))
  obtain ⟨hD0, hD1⟩ := hD_order_two σ hh hm hj hrM
  set f : Form1 N (nn h m k j) → ℂ := fun B => ℓ (σ.hmap (Dset σ (a7 h rM) B))
  have hfa : AnalyticAt ℂ f 0 := ℓ.analyticAt _ |>.comp hDa
  have he : (fun B => ℓ (σ.hmap fun c => Dset σ (a7 h rM) B c - σ.Ct2 B c)) =
      fun B => f B - secondPart f B := by
    funext B
    rw [hmap_sub, map_sub, secondPart_comp_hD σ hh hm hj hrM ℓ B]
  have hf0 : f 0 = 0 := by simp only [f, hD0, map_zero]
  have hf1 : fderiv ℂ f 0 = 0 := by
    have := (ℓ.hasFDerivAt.comp (0 : Form1 N (nn h m k j)) hDa.differentiableAt.hasFDerivAt).fderiv
    rw [hD1, ContinuousLinearMap.comp_zero] at this
    exact this
  rw [he]
  refine ⟨cubic_sub_secondPart hfa hf0 hf1, ?_⟩
  have hq : (fun B => secondPart f B) = fun B => ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ f) 0) B B := by
    funext B; simp [secondPart]
  have hqa : ContDiffAt ℂ 2 (fun B => secondPart f B) 0 := by
    rw [hq]; exact (analyticAt_quad _ 0).contDiffAt
  exact hfa.contDiffAt.sub hqa

/-- **`β(P(B), Q(B))` with `P, Q ∈ {id, hD̃}`, not both `id`, vanishes to the third order.** -/
theorem cubic_bil_hD (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM)
    (β : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) →L[ℂ] ℂ) :
    (RetainedPotentialCubic (fun B => β B (σ.hmap (Dset σ (a7 h rM) B))) ∧
      ContDiffAt ℂ 2 (fun B => β B (σ.hmap (Dset σ (a7 h rM) B))) 0) ∧
    (RetainedPotentialCubic (fun B => β (σ.hmap (Dset σ (a7 h rM) B)) (σ.hmap (Dset σ (a7 h rM) B))) ∧
      ContDiffAt ℂ 2 (fun B => β (σ.hmap (Dset σ (a7 h rM) B)) (σ.hmap (Dset σ (a7 h rM) B))) 0) := by
  have hDa := hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))
  obtain ⟨hD0, hD1⟩ := hD_order_two σ hh hm hj hrM
  have hDc : ContDiffAt ℂ 2 (fun B => σ.hmap (Dset σ (a7 h rM) B)) 0 := hDa.contDiffAt
  have hβ : ContDiff ℂ 2 β := β.contDiff
  refine ⟨⟨?_, (hβ.contDiffAt.comp 0 contDiffAt_id).clm_apply hDc⟩,
    ⟨?_, (hβ.contDiffAt.comp 0 hDc).clm_apply hDc⟩⟩
  · obtain ⟨h0, h1, h2⟩ := bilin_derivs β (P := fun B => B) contDiffAt_id hDc rfl hD0
    refine ⟨h0, h1, ?_⟩
    ext v u
    rw [h2 v u, hD1]
    simp
  · obtain ⟨h0, h1, h2⟩ := bilin_derivs β hDc hDc hD0 hD0
    refine ⟨h0, h1, ?_⟩
    ext v u
    rw [h2 v u, hD1]
    simp

/-- **`f(Λ(B − hD̃(B)))` vanishes to the third order** for `f` holomorphic at `0` and vanishing to the third order
there, and a continuous linear map `Λ`. -/
theorem cubic_comp_hD (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] (Λ : Form1 N (nn h m k j) →L[ℂ] F) {f : F → ℂ} (hfa : AnalyticAt ℂ f 0)
    (hf : RetainedPotentialCubic f) :
    RetainedPotentialCubic (fun B => f (Λ (B - σ.hmap (Dset σ (a7 h rM) B)))) ∧
      ContDiffAt ℂ 2 (fun B => f (Λ (B - σ.hmap (Dset σ (a7 h rM) B)))) 0 := by
  have hDa := hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))
  obtain ⟨hD0, -⟩ := hD_order_two σ hh hm hj hrM
  set H : Form1 N (nn h m k j) → F := fun B => Λ (B - σ.hmap (Dset σ (a7 h rM) B))
  have hH0 : H 0 = 0 := by simp only [H, hD0, sub_zero, map_zero]
  have hH : ContDiffAt ℂ 2 H 0 := Λ.contDiff.contDiffAt.comp 0 (contDiffAt_id.sub hDa.contDiffAt)
  have hf' : ContDiffAt ℂ 2 f (H 0) := by rw [hH0]; exact hfa.contDiffAt
  refine ⟨cubic_comp hH0 hfa.contDiffAt hH hf.1 hf.2.1 fun u v => by rw [hf.2.2]; rfl, hf'.comp 0 hH⟩

end General

open Classical in
/-- **`𝐆(B − hD̃(B)) − ½𝐆^{(2)}(B)` vanishes to the third order**, where the transports of `V^{ref}` from the blocks
of `Γ_{n+1}` are good. -/
theorem cubic_gauge_hD (S : SeqDom) (n : ℕ) {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) :
    RetainedPotentialCubic (fun B => gaugeFix S n σ.Vref (B - σ.hmap (Dset σ (a7 (hS S) rM) B)) -
        1 / 2 * G2 S n σ.Vref B) ∧
      ContDiffAt ℂ 2 (fun B => gaugeFix S n σ.Vref (B - σ.hmap (Dset σ (a7 (hS S) rM) B)) -
        1 / 2 * G2 S n σ.Vref B) 0 := by
  have hDa := hD_analyticOn σ hh hm hj hrM 0 (mem_ball_self (a7_pos hrM))
  obtain ⟨hD0, hD1⟩ := hD_order_two σ hh hm hj hrM
  set Φ : Form1 N (nn (hS S) S.mT S.k n) → Form1 N (nn (hS S) S.mT S.k n) :=
    fun B => B - σ.hmap (Dset σ (a7 (hS S) rM) B)
  have hΦ : ContDiffAt ℂ 2 Φ 0 := contDiffAt_id.sub hDa.contDiffAt
  have hΦ0 : Φ 0 = 0 := by simp only [Φ, hD0, sub_zero]
  have hΦ' : fderiv ℂ Φ 0 = ContinuousLinearMap.id ℂ _ := by
    have := ((hasFDerivAt_id (0 : Form1 N (nn (hS S) S.mT S.k n))).sub hDa.differentiableAt.hasFDerivAt).fderiv
    rw [hD1, sub_zero] at this
    exact this
  set F := Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1))
  set τ : Site (nn (hS S) S.mT S.k (n + 1)) → Pts (hS S) → Form1 N (nn (hS S) S.mT S.k n) → ℂ := fun y x B =>
    if offP (hS S) x ≠ 0 then
      aTerm (trans (moveC σ.Vref (Φ B)) (up (hS S) S.mT S.k n y) (hS S) x *
        (trans σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)⁻¹) -
      1 / 2 * ntr (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B *
        Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x B)
    else 0
  have he : (fun B => gaugeFix S n σ.Vref (Φ B) - 1 / 2 * G2 S n σ.Vref B) =
      fun B => ∑ y ∈ F, ∑ x : Pts (hS S), τ y x B := by
    funext B
    simp only [gaugeFix, gaugeTerm, G2]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [τ]
    split_ifs <;> ring
  have hτ : ∀ y ∈ F, ∀ x : Pts (hS S), RetainedPotentialCubic (τ y x) ∧ ContDiffAt ℂ 2 (τ y x) 0 := by
    intro y hy x
    by_cases hx : offP (hS S) x ≠ 0
    · have e : τ y x = fun B => aTerm (trans (moveC σ.Vref (Φ B)) (up (hS S) S.mT S.k n y) (hS S) x *
          (trans σ.Vref (up (hS S) S.mT S.k n y) (hS S) x)⁻¹) -
          1 / 2 * ntr (Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x (fderiv ℂ Φ 0 B) *
            Btil σ.Vref (up (hS S) S.mT S.k n y) (hS S) x (fderiv ℂ Φ 0 B)) := by
        funext B
        simp only [τ, if_pos hx, hΦ', ContinuousLinearMap.id_apply]
      rw [e]
      exact gauge_pair_cubic (hgood y (Finset.mem_filter.1 hy).2) x hΦ hΦ0
    · have e : τ y x = fun _ => 0 := funext fun B => if_neg hx
      rw [e]
      exact ⟨⟨rfl, by simp, by simp⟩, contDiffAt_const⟩
  rw [show (fun B => gaugeFix S n σ.Vref (B - σ.hmap (Dset σ (a7 (hS S) rM) B)) - 1 / 2 * G2 S n σ.Vref B) =
    fun B => gaugeFix S n σ.Vref (Φ B) - 1 / 2 * G2 S n σ.Vref B from rfl, he]
  have hin : ∀ y ∈ F, RetainedPotentialCubic (fun B => ∑ x : Pts (hS S), τ y x B) ∧
      ContDiffAt ℂ 2 (fun B => ∑ x : Pts (hS S), τ y x B) 0 := fun y hy =>
    ⟨cubic_sum _ (fun x _ => (hτ y hy x).2) (fun x _ => (hτ y hy x).1),
      ContDiffAt.sum fun x _ => (hτ y hy x).2⟩
  exact ⟨cubic_sum F (fun y hy => (hin y hy).2) (fun y hy => (hin y hy).1), ContDiffAt.sum fun y hy => (hin y hy).2⟩


/-- **The bracket of `g⁻²` in `𝐏^{(n)}`** as a function of `B`: `⟨H₁ΛhD̃₃(B), 𝐉⟩ + ⟨H₁ΛB, Δ₁H₁ΛhD̃(B)⟩
− ½⟨H₁ΛhD̃(B), Δ₁H₁ΛhD̃(B)⟩ − 𝖶(ΛB') − (𝐆(B') − ½𝐆^{(2)}(B))`, `B' = B − hD̃(B)`. -/
def gBracket (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (B : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  let hD := σ.hmap (Dset σ (a7 (hS S) rM) B)
  let hD3 := σ.hmap (fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c)
  let B' := B - hD
  let Λ := constraintRowL S n
  let H₁ := retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U
  let J := current (aC (oldSeq S n)) hG U
  let pr := ConcretePairing.pairForm1 (aC (oldSeq S n))
  let Γ := GammaOp (S := oldSeq S n) hG Ω U
  (pr (H₁ (Λ hD3)) J + pr (H₁ (Λ B)) (Γ (H₁ (Λ hD))) - 1 / 2 * pr (H₁ (Λ hD)) (Γ (H₁ (Λ hD)))) -
    (Wfun hG d (constraintRowL S n B') + (gaugeFix S n σ.Vref B' - 1 / 2 * G2 S n σ.Vref B))

/-- `𝐏^{(n)}(g; A) = 𝒥(B) + g⁻²·gBracket(B)` at `B = gCA`, `𝒥` the terms of the Jacobian. -/
theorem fluctRemainder_eq_bracket (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) :
    fluctRemainder hG S n m₁ hm σ U d g A =
      (∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • A)) c) +
        (∑ b ∈ σ.bset, Complex.log (detC hG ((σ.Cmap ((g : ℂ) • A) -
          σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A)))) b.1 b.2))) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  unfold fluctRemainder gBracket
  dsimp only
  ring

/-- **The bracket of `g⁻²` vanishes to the third order in `B`** (`lem:remainder-local`(i), proof), where `𝖶` is
holomorphic at `0` and vanishes to the third order there (`prop:action-fluctuation`(c)) and the transports of `V^{ref}`
from the blocks of `Γ_{n+1}` are good. -/
theorem gBracket_cubic (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    (hW : AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d))
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S)) :
    RetainedPotentialCubic (gBracket hG S n m₁ hm σ U d) ∧ ContDiffAt ℂ 2 (gBracket hG S n m₁ hm σ U d) 0 := by
  set Λ := constraintRowL (N := N) S n (ΩD := Ω)
  set H₁ := retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U
  set J := current (aC (oldSeq S n)) hG U
  set pr := ConcretePairing.pairForm1 (N := N) (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n))
  set Γ := GammaOp (S := oldSeq S n) hG Ω U
  set ℓ : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((pr.flip J) ∘ₗ (H₁ ∘ₗ Λ.toLinearMap))
  set β : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
      (Form1 N (nn (hS S) S.mT S.k n) →ₗ[ℂ] ℂ) ≃ₗ[ℂ] _).toLinearMap ∘ₗ
        ((pr.compl₂ (Γ ∘ₗ H₁ ∘ₗ Λ.toLinearMap)) ∘ₗ (H₁ ∘ₗ Λ.toLinearMap)))
  obtain ⟨c1, d1⟩ := cubic_hD3 σ hh hmT hj hrM ℓ
  obtain ⟨⟨c2, d2⟩, ⟨c3, d3⟩⟩ := cubic_bil_hD σ hh hmT hj hrM β
  set Λ' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ]
      (retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω → Matrix (Fin N) (Fin N) ℂ) := constraintRowL S n (ΩD := Ω)
  obtain ⟨c4, d4⟩ := cubic_comp_hD σ hh hmT hj hrM Λ' (f := Wfun hG d) hW.1 hW.2
  obtain ⟨c5, d5⟩ := cubic_gauge_hD S n σ hh hmT hj hrM hgood
  have pA : ∀ X, ℓ X = pr (H₁ (Λ X)) J := fun X => rfl
  have pB : ∀ X Y, β X Y = pr (H₁ (Λ X)) (Γ (H₁ (Λ Y))) := fun X Y => by
    simp only [β, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.compl₂_apply, ContinuousLinearMap.coe_coe]
  have pC : ∀ X, Wfun hG d (Λ' X) = Wfun hG d (constraintRowL S n (ΩD := Ω) X) := fun X => rfl
  have e : gBracket hG S n m₁ hm σ U d = fun B =>
      (ℓ (σ.hmap fun c => Dset σ (a7 (hS S) rM) B c - σ.Ct2 B c) + β B (σ.hmap (Dset σ (a7 (hS S) rM) B)) -
        1 / 2 * β (σ.hmap (Dset σ (a7 (hS S) rM) B)) (σ.hmap (Dset σ (a7 (hS S) rM) B))) -
      (Wfun hG d (Λ' (B - σ.hmap (Dset σ (a7 (hS S) rM) B))) +
        (gaugeFix S n σ.Vref (B - σ.hmap (Dset σ (a7 (hS S) rM) B)) - 1 / 2 * G2 S n σ.Vref B)) := by
    funext B
    rw [pA, pB, pB, pC]
    unfold gBracket
    dsimp only
  rw [e]
  have d3' := contDiffAt_const (c := (1 / 2 : ℂ)) |>.mul d3
  refine ⟨cubic_sub ((d1.add d2).sub d3') (d4.add d5) (cubic_sub (d1.add d2) d3' (cubic_add d1 d2 c1 c2)
    (cubic_const_mul d3 c3 _)) (cubic_add d4 d5 c4 c5), ((d1.add d2).sub d3').sub (d4.add d5)⟩

end RetainedUnit
end CoreLean
