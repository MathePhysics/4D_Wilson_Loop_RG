module

public import CoreLean.GD14
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic
public import CoreLean.OldTerms
public import CoreLean.DetBound
public import CoreLean.ParamTermCongr
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-!
# `lem:determinant-polymers`(ii): `E^d(X)` is gauge invariant

Let `u` be a gauge transformation with values in `G^c` (in particular one with values in `G`) such that `Φ` and
`Φ^u` are admissible on `Y⁻`, and let `g = u(b₋)` at the first end of `b`. The data `Z1_b` becomes `(Ad_g Z)1_b`
(`act_single`), so that, by the covariance of the series (`cparam_covariant`), the diagonal entry of `𝓛_b(s)` at `Φ^u`
is `Ad_g ∘ T ∘ Ad_g⁻¹`, `T` that at `Φ`; its trace on `𝔤^c` is that of `T` (`fbS_gauge`). Hence the functions
`t ↦ l_b(t1_σ)` agree at the two quadruples on the open polydisc, their terms agree (`term_congr_on`), and so does
`E^d(X)` (`Ed_gauge`).
-/

open Finset
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks JacReal JacZ ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "E" => (SequenceIndex.LBond S → Mat)

variable {m n : ℕ} (hmn : m + n ≤ S.mT + S.k)

omit [NeZero N] in
/-- The action of a gauge transformation on the data `Z1_b`. -/
lemma act_single_b (u : Fine → GLN) (b : SequenceIndex.LBond S) (Z : Mat) :
    (dataKind (N := N) S).act u (Pi.single (M := fun _ => Mat) b Z) =
      Pi.single (M := fun _ => Mat) b (Ad (u (BlockFormDirichlet.LayerBump.initialFine S b)) Z) := by
  funext c
  show Ad (u (BlockFormDirichlet.LayerBump.initialFine S c)) (Pi.single (M := fun _ => Mat) b Z c) = _
  by_cases h : c = b
  · subst h; simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]
    simp [Ad]

/-- The adjoint action of an element of `G^c` as a linear automorphism of `𝔤^c`. -/
def adC {g : GLN} (hg : g ∈ G.complexified) : VC hG ≃ₗ[ℂ] VC hG where
  toFun X := ⟨Ad g X, (GaugeGroup.mem_lieCSubmodule hG).2
    (GaugeGroup.Ad_mem_lieC hG hg ((GaugeGroup.mem_lieCSubmodule hG).1 X.2))⟩
  invFun X := ⟨Ad g⁻¹ X, (GaugeGroup.mem_lieCSubmodule hG).2
    (GaugeGroup.Ad_mem_lieC hG (G.complexified.inv_mem hg) ((GaugeGroup.mem_lieCSubmodule hG).1 X.2))⟩
  map_add' X Y := Subtype.ext (by simp [Ad, mul_add, add_mul])
  map_smul' c X := Subtype.ext (by simp [Ad])
  left_inv X := Subtype.ext (Ad_inv_Ad g X)
  right_inv X := Subtype.ext (CoreLean.RetainedUnit.Ad_Ad_inv' g X)

include hG in
/-- **`l_b(t1_σ)` takes the same value at a quadruple and at its gauge transform.** -/
theorem fbS_gaugeW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {W : Set Fine} (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ Y → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 W (Φ.gauge u)) :
    fbS hG hmn ω K b σ (Φ.gauge u) t = fbS hG hmn ω K b σ Φ t := by
  have dk := dataKind_isBlockNorm (N := N) S hRM
  have dks := dataKind_isSeminormKind (N := N) (S := S)
  obtain ⟨T, hT, hTl, -⟩ := entry_clmW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY hW hΦ
  obtain ⟨T', hT', hT'l, -⟩ := entry_clmW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY hW hΦu
  set g := u (BlockFormDirichlet.LayerBump.initialFine S b)
  have hg : g ∈ G.complexified := hu _
  -- the entry at the transform is the conjugate of the entry
  have hconj : ∀ Z, T' Z = Ad g (T (Ad g⁻¹ Z)) := fun Z => by
    rw [← hT', ← hT]
    have hcov := cparam_covariant (cf := fun ι =>
        cellParam (cellsP hmn (cell (piSide (S := S) m n) (kb m n b))) (extP hmn b (restrP σ t)) (ω ι))
      hsep hK dk dk dks dks hδ (fun ι y y' => coef_bound hmn h4L hMw hn b σ t hκ hδ hδM ht (ω ι) y y')
      (fun ι h => X_sub_Ysig_W hmn b σ t (ω ι) h hY hW) hΦ u hu hΦu
      (Pi.single (M := fun _ => Mat) b (Ad g⁻¹ Z))
    rw [act_single_b, CoreLean.RetainedUnit.Ad_Ad_inv'] at hcov
    unfold Lfun
    rw [hcov]
    rfl
  -- the traces agree
  have h1 := lb_eq_trace hG hmn ω K b (extP hmn b (restrP σ t)) (Φ.gauge u) T' hT' hT'l
  have h2 := lb_eq_trace hG hmn ω K b (extP hmn b (restrP σ t)) Φ T hT hTl
  unfold fbS
  rw [h1, h2]
  have he : (restrC hG T' hT'l : VC hG →ₗ[ℂ] VC hG) = (adC hG hg).conj (restrC hG T hTl : VC hG →ₗ[ℂ] VC hG) := by
    refine LinearMap.ext fun X => Subtype.ext ?_
    rw [LinearEquiv.conj_apply_apply]
    show T' X = Ad g (T (Ad g⁻¹ X))
    exact hconj X
  rw [he, LinearMap.trace_conj']

include hG in
/-- **`l_b(t1_σ)` takes the same value at a quadruple and at its gauge transform**, both admissible on `Y⁻`
(`fbS_gaugeW`). -/
theorem fbS_gauge (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC)
    (b : SequenceIndex.LBond S) (σ : Finset (Pb hmn b)) (t : Pb hmn b → ℂ) {κp : ℝ} (hκ : 0 ≤ κp)
    (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) (ht : ∀ i, ‖t i‖ ≤ Real.exp κp) {Y : Set Torus}
    (hY : Ysig hmn b σ ⊆ Y) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) Φ)
    (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' Y)) (Φ.gauge u)) :
    fbS hG hmn ω K b σ (Φ.gauge u) t = fbS hG hmn ω K b σ Φ t :=
  fbS_gaugeW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b σ t hκ hδM ht hY (fun _ h => X_sub_Yminus h) hΦ u hu hΦu

include hG in
/-- **`lem:determinant-polymers`(ii), invariance: `E^d(X)` takes the same value at two quadruples admissible on `X⁻`
one of which is the transform of the other by a gauge transformation.** -/
theorem Ed_gaugeW (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    (X : Finset Torus) {W : Set Fine}
    (hW : ∀ ω₁ : RWalk hD RW, Xplus n ω₁ ⊆ ⋃ c ∈ X, cell (piSide (S := S) m n) c → ω₁.X ⊆ W) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 W Φ) (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 W (Φ.gauge u)) :
    Ed hG hmn ω K Sset X (Φ.gauge u) = Ed hG hmn ω K Sset X Φ := by
  have hκp : 0 ≤ κ₁ + 1 := by linarith
  have hlt : Real.exp κ₁ < Real.exp (κ₁ + 1) := Real.exp_lt_exp.2 (by linarith)
  have h1R : 1 < Real.exp κ₁ := by have := Real.add_one_le_exp κ₁; linarith
  unfold Ed
  congr 1
  refine Finset.sum_congr rfl fun b hb => ?_
  have hY := Ysig_sub hmn b (Finset.mem_filter.1 hb).2 (X := X)
  refine term_congr_on _ _ h1R
    (fun p hp => fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b _ hκp hδM hY hW hΦu fun i => (hp i).trans hlt)
    (fun p hp => fbS_analyticAtW hG hmn h4L hMw hn hRM hK hδ b _ hκp hδM hY hW hΦ fun i => (hp i).trans hlt)
    (fun p hp _ => fbS_gaugeW hG hmn h4L hMw hn hsep hRM hK hδ hKlie b _ p hκp hδM
      (fun i => ((hp i).trans hlt).le) hY hW hΦ u hu hΦu)

include hG in
/-- **`lem:determinant-polymers`(ii), invariance**, at quadruples admissible on `X⁻` (`Ed_gaugeW`). -/
theorem Ed_gauge (h4L : 4 < S.L) (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM : S.L ≤ S.R * S.L ^ S.mM)
    {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)} {C δ : ℝ} {I : Type} {ω : I → RWalk hD RW}
    {bn : I → ℝ} {K : I → Quad S N → E →L[ℂ] E} (hK : IsWalkFamily G (dataKind S) (dataKind S) 𝔔 C 0 δ ω bn K)
    (hδ : 0 < δ) (hKlie : ∀ ι Φ (f : E), (∀ c, f c ∈ G.lieC) → ∀ c, K ι Φ f c ∈ G.lieC) {κ₁ : ℝ}
    (hκ : 1 ≤ κ₁) (hδM : 2 ^ 14 * (κ₁ + 1) ≤ δ * (S.L : ℝ) ^ m) (Sset : Finset (SequenceIndex.LBond S))
    (X : Finset Torus) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) Φ)
    (u : Fine → GLN) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 (Yminus (S := S) (S.ef ⁻¹' ⋃ c ∈ X, cell (piSide (S := S) m n) c)) (Φ.gauge u)) :
    Ed hG hmn ω K Sset X (Φ.gauge u) = Ed hG hmn ω K Sset X Φ :=
  Ed_gaugeW hG hmn h4L hMw hn hsep hRM hK hδ hKlie hκ hδM Sset X (fun _ h => X_sub_Yminus h) hΦ u hu hΦu

end WalkFamilies

end CoreLean
