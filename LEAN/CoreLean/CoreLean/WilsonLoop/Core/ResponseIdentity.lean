module

public import CoreLean.VW4c
public import CoreLean.WilsonLoop.Core.ResponseOperator

/-!
# The response to a form as a sum of sources of the third order

Core, `eq:affine-terms`, writes the change `𝓡f - f` of a form as `𝒞` of five sources. In this file the curl
and the divergence enter with one more difference: the curl as `𝒞(𝟏₁D^*Df)`, and the divergence by
`R(𝟏₁q) = RG'D^*(𝟏₁Dq)` for `q = D^*f`. For the affine field of `lem:collar-response` both sources are then
bounded by its second differences.

## Main statements

* `CoreLean.WilsonLoop.RsD_innerCut0`: `R(𝟏₁q) = RG'D^*(𝟏₁Dq)`.
* `CoreLean.WilsonLoop.responseOperator_sub_eq`: the five terms.

## References

* Core, `lem:collar-response`, `eq:affine-terms`; `lem:collar-kernels`, `eq:response-cut`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete WalkLocal
  SFBounds CompressedInverse BlockFormDirichlet SmallFieldBlocks ConcretePairing RetainedVariational
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
  {J : Form1 N (SequenceAverages.N0 S)}

local notation "logM" => (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ))
local notation "Rr" => RsD S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "G'" => Gp S hG (fun _ ↦ True) logM V 1 (S.ef ⁻¹' ΩD)
local notation "𝒞" => responseRemainder hG ΩD V J

/-- **`R(𝟏₁q) = RG'D^*(𝟏₁Dq)`** for a function `q` with values in `𝔤^c`: `RG'Δ_V = R` on the functions of the
Dirichlet domain, since `RG'Q'^* = 0`, and `R` and `RG'` read a function next to `Ω₁` only. -/
theorem RsD_innerCut0 (h : HasResponseOperators hG ΩD V J) (hwide : S.IsWide ΩD)
    (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hQ : ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG (S.ef ⁻¹' ΩD) f = f →
      piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ ↦ True) logM V f) = Qpseq S (fun _ ↦ True) logM V f)
    {q : Form0 N (SequenceAverages.N0 S)} (hq : ∀ x, q x ∈ G.lieC) :
    Rr (innerCut0 S q) = Rr (G' (Ds1 (aC S) V (innerCut1 S (D0 (aC S) V q)))) := by
  haveI : Fact (S.IsWide ΩD) := ⟨hwide⟩
  have hnear : ∀ {x z : Site (SequenceAverages.N0 S)}, S.ef z ∈ S.Ω 1 → Blocks.dinf x z ≤ 1 →
      piF0 hG (S.ef ⁻¹' ΩD) q x = q x := fun {x z} hz hxz ↦ by
    have hx : x ∈ S.ef ⁻¹' ΩD := hW x z hz (hxz.trans (by have := S.Lpos; omega))
    rw [piF0_eq_piFunOn, piFunOn_apply_of_mem _ hx]
    exact RelativeAverage.piProj_self hG (hq x)
  have hw : piF0 hG (S.ef ⁻¹' ΩD) (piF0 hG (S.ef ⁻¹' ΩD) q) = piF0 hG (S.ef ⁻¹' ΩD) q :=
    piF0_idem hG _ q
  have h₁ : Rr (innerCut0 S q) = Rr (piF0 hG (S.ef ⁻¹' ΩD) q) := by
    rw [← sub_eq_zero, ← map_sub]
    refine RsD_eq_zero h fun x hx ↦ sub_eq_zero.mpr ?_
    rw [innerCut0_apply_of_mem _ hx]
    rcases hx with hx | ⟨μ, hx | hx⟩
    · exact (hnear hx (by rw [dinf_self'']; omega)).symm
    · exact (hnear hx (by rw [Blocks.dinf_comm]; exact dinf_add_unit _ _)).symm
    · exact (hnear hx (by rw [Blocks.dinf_comm]; exact dinf_sub_unit _ _)).symm
  have h₂ : Rr (G' (Lap (aC S) V (piF0 hG (S.ef ⁻¹' ΩD) q))) = Rr (piF0 hG (S.ef ⁻¹' ΩD) q) :=
    WalkFamilies.Rop_Gp_lap (ΩD := ΩD) hG V h.invertible.1 h.invertible.2.1 hw (hQ _ hw)
  rw [h₁, ← h₂, RsD_Gp_cut h, ← sub_eq_zero, ← map_sub, ← map_sub]
  refine RsD_Gp_eq_zero h fun x hx ↦ sub_eq_zero.mpr ?_
  rw [Set.indicator_of_mem (show x ∈ S.ef ⁻¹' S.Ω 1 from hx)]
  have hx₀ : piF0 hG (S.ef ⁻¹' ΩD) q x = q x := hnear hx (by rw [dinf_self'']; omega)
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hx₁ : piF0 hG (S.ef ⁻¹' ΩD) q (x + unit _ μ) = q (x + unit _ μ) := hnear hx (dinf_add_unit _ _)
  have hx₂ : piF0 hG (S.ef ⁻¹' ΩD) q (x - unit _ μ) = q (x - unit _ μ) := hnear hx (dinf_sub_unit _ _)
  simp only [Dbw, Dfw, D0, sub_add_cancel, hx₀, hx₁, hx₂]

/-- **The terms of the response to a form** (Core, `eq:affine-terms`): for a form `f` with values in `𝔤^c`,
with the curl and the divergence written by one more difference. -/
theorem responseOperator_sub_eq (h : HasResponseOperators hG ΩD V J) (hwide : S.IsWide ΩD)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hW : WideDom S (S.ef ⁻¹' ΩD))
    (hQ : ∀ f : Form0 N (SequenceAverages.N0 S), piF0 hG (S.ef ⁻¹' ΩD) f = f →
      piB S hG (S.ef ⁻¹' ΩD) (Qpseq S (fun _ ↦ True) logM V f) = Qpseq S (fun _ ↦ True) logM V f)
    {f : Form1 N (SequenceAverages.N0 S)} (hf : ∀ μ x, f μ x ∈ G.lieC)
    (hdiv : ∀ x, Ds1 (aC S) V f x ∈ G.lieC) :
    responseOperator hG ΩD V J (piF1 hG (S.ef ⁻¹' ΩD) f) - piF1 hG (S.ef ⁻¹' ΩD) f =
      -𝒞 (innerCut1 S (Ds2 (aC S) V (D1 (aC S) V f))) -
        𝒞 (D0 (aC S) V (Rr (G' (Ds1 (aC S) V (innerCut1 S (D0 (aC S) V (Ds1 (aC S) V f))))))) -
        𝒞 (innerCut1 S (hessOp' (aC S) hG V f)) +
        𝒞 (dirichletDeltaPi S hG (retainedFunctionalData ΩD V J) (piF1 hG (S.ef ⁻¹' ΩD) f)) +
        𝒞 (dirichletDelta2pi hG ΩD V J (piF1 hG (S.ef ⁻¹' ΩD) f)) := by
  rw [responseOperator_eq h hRM hW (piF1_idem hG _ f), responseRemainder_curl_cut h hRM hW hf,
    responseRemainder_two_cut h hRM hW, RsD_divergence_cut h hW hf, RsD_innerCut0 h hwide hW hQ hdiv, map_sub,
    map_sub, responseRemainder_hessian_cut h hRM hW hf]
  abel

end CoreLean.WilsonLoop
