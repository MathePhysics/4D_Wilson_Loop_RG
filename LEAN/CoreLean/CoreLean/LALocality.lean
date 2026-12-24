module

public import CoreLean.GridFam
public import CoreLean.LACubeScale2

@[expose] public section

/-! # The constituent of a cube reads the field on its cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": "The field is read on a subset
of the centre". For the constituent of a cube `□` of `𝒢_{m+1}`: every term of `eq:cube-constituent` has its box in
`□^{∼4}` (`InKCube.level`), and `𝖼^{Z}_τ` reads `𝐀' = Ad_Θ(𝓗)` and `δ𝐀 = Ad_Θ(ζ_□𝓗)` at the bonds of `Z` only
(`boxInt_congr_field`, `boxInt_congr_delta`). So `𝖪_□` reads `𝓗` at the bonds which start in `□^{∼4}` only
(`KCube_congr`), and `𝖪_□(𝓗) = 𝖪_□(𝓗|_C)` for every `C ⊃ □^{∼4}` (`KCube_formP`).
* `boxInt_congr_delta`, `KCube_congr`, `KCube_formP`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The derivative of a function along a direction in which it is constant vanishes. -/
theorem fderiv_apply_eq_zero_of_const {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {x D : E} (hD : ∀ s : ℂ, f (x + s • D) = f x) :
    fderiv ℂ f x D = 0 := by
  by_cases hd : DifferentiableAt ℂ f x
  · have h1 : HasDerivAt (fun s : ℂ => f (x + s • D)) (fderiv ℂ f x D) 0 := by
      have hl : HasDerivAt (fun s : ℂ => x + s • D) D 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).smul_const D).const_add x
      have hf : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • D) := by simpa using hd.hasFDerivAt
      exact hf.comp_hasDerivAt (0 : ℂ) hl
    have h2 : HasDerivAt (fun s : ℂ => f (x + s • D)) 0 0 := by
      have : (fun s : ℂ => f (x + s • D)) = fun _ => f x := funext hD
      rw [this]; exact hasDerivAt_const _ _
    exact h1.unique h2
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

/-- **`boxInt` depends on `δ𝐀` at the bonds of `Z` only.** -/
theorem boxInt_congr_delta {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    (h Ap δA δA' : Form1 N (SequenceAverages.N0 S))
    (hAA : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ → δA μ x = δA' μ x) :
    boxInt Q Z hj F h Ap δA = boxInt Q Z hj F h Ap δA' := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hz : fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) (δA - δA') = 0 := by
    refine fderiv_apply_eq_zero_of_const fun s => boxB_congr_bonds Q Z hj h _ _ fun μ x hx => ?_
    show ((t : ℂ) • Ap) μ x + (s • (δA - δA')) μ x = ((t : ℂ) • Ap) μ x
    simp only [Pi.smul_apply, Pi.sub_apply, hAA μ x hx, sub_self, smul_zero, add_zero]
  have e : fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA = fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA' := by
    have := (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap)).map_sub δA δA'
    rw [hz] at this
    exact (sub_eq_zero.1 this.symm)
  rw [e]

/-- **`𝖪_□` reads `𝓗` at the bonds which start in `□^{∼4}` only.** -/
theorem KCube_congr {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S)
    (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {H H' : Form1 N (SequenceAverages.N0 S)} (hHH : ∀ μ x, S.ef x ∈ cube4 S m k.1 → H μ x = H' μ x) :
    KCube Q D E β m k cZ h Θ H = KCube Q D E β m k cZ h Θ H' := by
  unfold KCube
  refine finsum_congr fun τ => ?_
  split_ifs with hτ
  · have h4 : box S n τ ⊆ cube4 S m k.1 := (InKCube.level hn hR hΩ hL hτ).2.2.2
    have hb : ∀ μ x, x ∈ bondsOf (fineSet S (box S n τ)) μ → H μ x = H' μ x := fun μ x hx =>
      hHH μ x (h4 hx.1)
    have e1 := boxInt_congr_field Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
      (cubeAp S m k.1 Θ H) (cubeAp S m k.1 Θ H') (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H) fun μ x hx => by
        unfold cubeAp; rw [hb μ x hx]
    have e2 := boxInt_congr_delta Q (box S n τ) hτ.2.2.1 (boxFn E τ hτ.2.2.1 (cZ τ hτ.2.2.1)) h
      (cubeAp S m k.1 Θ H') (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H)
      (cubeFieldA S Θ (zetaSite (some ⟨m, k⟩)) H') fun μ x hx => by
        unfold cubeFieldA zetaField; rw [hb μ x hx]
    rw [e1, e2]
  · rfl

/-- **`𝖪_□(𝓗) = 𝖪_□(𝓗|_C)`** for `C ⊃ □^{∼4}`. -/
theorem KCube_formP {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) {hG : G.LieInput} (Q : PairSetting hG S) (D : OldTermData S n) (E : ℕ → TermFamily (N := N) S)
    (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (h : Form1 N (SequenceAverages.N0 S)) (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (H : Form1 N (SequenceAverages.N0 S)) {C : Set (Tor (ellT S.L S.mT))} (hC : cube4 S m k.1 ⊆ C) :
    KCube Q D E β m k cZ h Θ (WalkFamilies.formP C H) = KCube Q D E β m k cZ h Θ H :=
  KCube_congr hn hR hΩ hL Q D E β m k cZ h Θ fun μ x hx => by
    classical
    show (if S.ef x ∈ C then H μ x else 0) = H μ x
    rw [if_pos (hC hx)]

/-- **`𝖪_𝔠` of the first kind reads `𝓗` at the bonds of `X` only** (it is formed with the restriction of `𝓗`). -/
theorem KDirect_congr {S : SeqDom} {n : ℕ} (hG : G.LieInput) (E : TermFamily (N := N) S)
    {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT)) (i : GIdx S n) (q : PairOn (N := N) S X)
    {H H' : Form1 N (SequenceAverages.N0 S)} (hHH : ∀ μ x, x ∈ bondsOf (fineSet S X) μ → H μ x = H' μ x) :
    KDirect (n := n) hG E z i q H = KDirect (n := n) hG E z i q H' := by
  have e : restrictH X H = restrictH X H' := by
    funext μ x
    unfold restrictH formValue
    split_ifs with hx
    · exact hHH μ x hx
    · rfl
  unfold KDirect
  rw [e]

/-- **`𝖪_𝔠(𝓗|_C) = 𝖪_𝔠(𝓗)`** for the first kind and `C ⊃ X`. -/
theorem KDirect_formP {S : SeqDom} {n : ℕ} (hG : G.LieInput) (E : TermFamily (N := N) S)
    {X : Set (Tor (ellT S.L S.mT))} (z : Tor (ellT S.L S.mT)) (i : GIdx S n) (q : PairOn (N := N) S X)
    (H : Form1 N (SequenceAverages.N0 S)) {C : Set (Tor (ellT S.L S.mT))} (hC : X ⊆ C) :
    KDirect (n := n) hG E z i q (WalkFamilies.formP C H) = KDirect (n := n) hG E z i q H :=
  KDirect_congr hG E z i q fun μ x hx => by
    classical
    show (if S.ef x ∈ C then H μ x else 0) = H μ x
    rw [if_pos (hC hx.1)]

omit [NeZero N] in
/-- The corners of the plaquettes at the sites where `h^{(j)}_z ≠ 0` lie in the cube `X'` of the radius `a_j + a₀`. -/
theorem corner_mem_cubeX {L : ℕ} (hL : 0 < L) {n' : ℕ} [NeZero n'] {j : ℕ} {z x : Site n'} (hx : hBase L j z x ≠ 0)
    {d : Site n'} (hd : ∀ κ, Blocks.cd (d κ) ≤ 1) : x + d ∈ DirectAction.cubeX L j z := by
  intro κ
  have h0 := hBase_ne_zero hL hx κ
  have h1 := Blocks.cd_add_le (x κ - z κ) (d κ)
  have e : (x + d) κ - z κ = (x κ - z κ) + d κ := by simp only [Pi.add_apply]; ring
  rw [e]
  have := hd κ
  omega

/-- **`𝖪_𝔠` of the second kind reads `𝓗` at the bonds which start in `X'` only.** -/
theorem KAction_congr {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S))
    {H H' : Form1 N (SequenceAverages.N0 S)} (hHH : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → H μ y = H' μ y) :
    KAction β φ j z i U H = KAction β φ j z i U H' := by
  unfold KAction DirectAction.Da
  refine congrArg (fun r : ℂ => -(β : ℂ) * r) (intervalIntegral.integral_congr fun t _ => ?_)
  have hV : ∀ τ : ℂ, ∀ ρ y, y ∈ DirectAction.cubeX S.L j z →
      expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U ρ y =
        expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H') U ρ y := fun τ ρ y hy => by
    simp only [expMul, DirectAction.zform, hHH ρ y hy]
  have hf : (fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
      (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U)) =
      fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
        (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H') U) := by
    funext τ
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hx : hBase S.L j z x = 0
    · simp [hx]
    · have h0 := corner_mem_cubeX S.Lpos hx (d := 0) fun κ => by rw [Pi.zero_apply, Blocks.cd_zero]; omega
      rw [add_zero] at h0
      have hμ := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' μ)
      have hν := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' ν)
      simp only [actionTerm, plaq_eq, hV τ μ x h0, hV τ ν x h0, hV τ ν _ hμ, hV τ μ _ hν]
  rw [hf]

/-- **`𝖪_𝔠(𝓗|_C) = 𝖪_𝔠(𝓗)`** for the second kind and `C ⊃ X'`. -/
theorem KAction_formP {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) {C : Set (Tor (ellT S.L S.mT))} (hC : actCube S j z ⊆ C) :
    KAction β φ j z i U (WalkFamilies.formP C H) = KAction β φ j z i U H :=
  KAction_congr β φ j z i U fun μ y hy => by
    classical
    show (if S.ef y ∈ C then H μ y else 0) = H μ y
    rw [if_pos (hC ⟨y, hy, rfl⟩)]

end RetainedSmallField
end CoreLean
