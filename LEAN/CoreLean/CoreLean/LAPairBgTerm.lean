module

public import CoreLean.CoverPolarisation
public import CoreLean.RemRowsLocal
public import CoreLean.LAFourthTermLoc
public import CoreLean.LACritQuad
public import CoreLean.SecondEntry12
public import CoreLean.LAConsTQRep

@[expose] public section

/-! # The term of a constituent of the third kind at the critical pair and at the background

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), the background: "by Lemma `lem:layer-pair`(iii), `𝐔^Y = U_{n+1}`
on the bonds of `Y^{∼−2}` and `T(x) = id` at its sites, so that `A^T = A` at the bonds whose first ends lie in `Y^{∼−2}`.
The quadruple of `q^Y` and `q_b` therefore have the same configuration on every `Y₀ ⊂ Y^{∼−2}` and the same second entry
at its interior bonds, [...] and the fourth terms agree."

`consTQ_bg_term`: let `W` be a set of points containing the cells of `Y₀`, on whose bonds the configuration `𝐔^Y` of the
critical quadruple `Φ = (𝐔^Y, 0, 0, p)` agrees with the configuration `U` of a quadruple `q_b`, at whose points `A^T = A`,
and on which `Φ` is admissible; let `q_b` be admissible on the cells of `Y₀` with second entry `p` at their interior
bonds. Then the term of a constituent with the centre `C ⊂ Y₀`, the cubes `σ ⊂ Y₀`, and a function `K` which reads the
field on a subset of `W`, is the same at `(Φ, A^T)` and at `(q_b, A)`. The proof passes through `Φ* = (U, 0, 0, p)`:
`Φ*` agrees with `Φ` on `W` (`critQuad_eqOn`, so it is admissible there), the rows at `(Φ, A^T)`, `(Φ*, A^T)` and
`(Φ*, A)` agree on `Y(σ)` (`rowsQ_local`), and `consTQ_gauge_loc` at the transformation `1` gives the terms at `(Φ, A^T)`
and `(Φ*, A)`; `Φ*` and `q_b` have one configuration and one second entry at the interior bonds of the cells of `Y₀`, so
`consTQ_congr_rep` gives the terms at `(Φ*, A)` and `(q_b, A)`.
* `consTQ_bg_term`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The term of a constituent at the critical pair and at the background** (see the module documentation). -/
theorem consTQ_bg_term {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
    (hSEH : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωH KH) (hSE0 : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (C Y₀ σ : Finset (Tor (ellT (TT).L (TT).mT))) (hCY : C ⊆ Y₀) (hσY : σ ⊆ Y₀)
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (UY : Config N (SequenceAverages.N0 (TT))) (pY : Form1 N (SequenceAverages.N0 (TT)))
    (hpY : ∀ μ x, pY μ x ∈ G.lieC) (qb : Quad (TT) N) (hOkb : VOk G qb)
    (W : Set (Tor (ellT (TT).L (TT).mT))) (hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y₀ → enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' W)
    (hUW : ∀ μ x, x ∈ (TT).ef ⁻¹' W → x + unit _ μ ∈ (TT).ef ⁻¹' W → UY μ x = qb.U μ x)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' W) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)))
    (hadmb : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y₀) qb)
    (hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' W) μ x →
      pY μ x = qb.J μ x)
    (A AT : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ z, levelPoint S n z ∈ W → AT μ z = A μ z)
    (hsm : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) ≤ c₁₂)
    {CS : Set (Tor (ellT (TT).L (TT).mT))} (hCS : CS ⊆ W) (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hK : ∀ X, K (formP CS X) = K X) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) K σ AT = consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g qb K σ A := by
  -- the quadruple `Φ* = (U, 0, 0, p)`
  have hvq : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, hpY⟩
  have hsk : ∀ μ ν x, (0 : Form2 N (SequenceAverages.N0 (TT))) μ ν x = -(0 : Form2 N (SequenceAverages.N0 (TT))) ν μ x :=
    fun _ _ _ => by simp
  have hSU : (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)).U = qb.U := by rw [critQuad_move]
  have hEq : (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)).EqOn (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) ((TT).ef ⁻¹' W) :=
    critQuad_eqOn (fun μ x hx hx' => (hUW μ x hx hx').symm) (fun _ _ _ _ => rfl)
  have hadmS : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' W) (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) :=
    admissible_QXT_eqOn G ccube cE RX γ β hadmY hEq
  -- the sets `Y(σ)` lie in `Y₀^♯`, and their walk cubes in `W`
  have hYc : centreYc S n mw hmw' hC C ⊆ centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hCY hc, hxc⟩
  have hYσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C →
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)) ⊆
        (TT).ef ⁻¹' centreYc S n mw hmw' hC Y₀ := fun hσ x hx => by
    rcases hx with hx | hx
    · exact hYc hx
    · obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      have hc' : c ∈ σ := by
        have e : finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) = σ := by unfold finT; exact map_liftF hσ
        rw [e] at hc
        exact hc
      exact Set.mem_iUnion₂.2 ⟨c, hσY hc', hxc⟩
  have hYσW : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C)
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)) → enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' W :=
    fun hσ q r hq hr h => hYW q r hq hr (h.trans (hYσ hσ))
  -- the rows at `(Φ*, A)`, `(Φ*, A^T)` and `(Φ, A^T)` agree on `Y(σ)`
  have hrA : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) A)) = (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) := fun hσ =>
    rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g _ _ (fun _ _ _ _ _ _ _ => rfl) A AT
      (fun q hq h9 μ z ⟨_, hx, hxe⟩ _ => (hA μ z (hxe ▸ hYσW hσ q 0 hq (Nat.zero_le _) h9 hx)).symm) _ _ rfl rfl
  have hrU : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C, (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) = (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) := fun hσ =>
    rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g _ _ (fun q hq h9 κ x hx hx' => by
      rw [critQuad_move, critQuad_move]
      exact (hUW κ x (hYσW hσ q 0 hq (Nat.zero_le _) h9 hx) (hYσW hσ q 0 hq (Nat.zero_le _) h9 hx')).symm) AT AT
      (fun _ _ _ _ _ _ _ => rfl) _ _ rfl rfl
  have hsm1 : ∀ hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C,
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) ≤ c₁₂ := fun hσ => by
    have h0 := retainedTripleSetLayerNorm_nonneg (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1) (fun _ => zero_le_one) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT))
    have he := Real.exp_pos (112 * κ₁)
    have h1 := mul_nonneg he.le h0
    have h2 := hsm hσ
    linarith only [h1, h2]
  -- the terms at `(Φ, A^T)` and at `(Φ*, A)`
  have hA1 : consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) K σ AT = consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) K σ A := by
    refine consTQ_gauge_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF hc₁₂ hκ σ cset bset rM g
      qb.U qb.U UY _ _ _ hvq hsk hvq hsk hvq hsk (fun _ => 1) (fun _ => (G.complexified).one_mem)
      (fun x Y => by rw [Ad_one]; linarith only [norm_nonneg Y]) ?_ W (hEq.mono Set.inter_subset_left) A AT
      (fun hσ q r hq hr h => hadmS q r hq hr (hYσW hσ q r hq hr h)) (fun hσ q r hq hr h => hadmS q r hq hr (hYσW hσ q r hq hr h)) (fun hσ q r hq hr h => hadmY q r hq hr (hYσW hσ q r hq hr h))
      (fun hσ q hq r hr h => Or.inl (hYσW hσ q r hq hr h)) (fun hσ => ?_) (fun hσ => congrArg (rowP _ W) (hrU hσ).symm) (fun _ c => rowsProj_mem hG _ _)
      (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _) (fun hσ => by rw [hrA hσ, hrU hσ]; exact hsm hσ)
      (fun hσ => by rw [hrU hσ]; exact hsm1 hσ) hsm1 hCS hK (P := fun _ => True)
      (fun H _ => by congr 1; funext μ x; simp [AdF1]) (fun _ _ _ => trivial)
    · rw [critQuad_gauge, gauge_one_cfg]
      congr 4
      funext μ x
      simp [RelativeAverage.AdF]
    · rw [hrA hσ]
      funext c
      simp [rowAd]
  -- the terms at `(Φ*, A)` and at `(q_b, A)`
  rw [hA1]
  have hSJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' W) μ x →
      (Quad.move qb.U ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)).J μ x = qb.J μ x := fun μ x hx => by
    rw [critQuad_move, ← hJ μ x hx]
    simp [Quad.J, WalkFamilies.Ds2_zero, WalkFamilies.D0_zero]
  exact consTQ_congr_rep S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g hOkb
    ⟨fun μ x => by rw [hSU]; exact hOkb.1 μ x, fun μ ν x => by rw [critQuad_move]; simp⟩ hSU hadmb
    (fun q r hq hr h => hadmS q r hq hr (hYW q r hq hr h)) hSJ Y₀ C σ hCY hσY hYW (fun _ hx => hx) K A

end RetainedUnit
end CoreLean
