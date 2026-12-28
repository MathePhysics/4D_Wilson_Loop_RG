module

public import CoreLean.WilsonLoop.Core.ComponentRemainder
public import CoreLean.WilsonLoop.Core.WeightChangePotentials

@[expose] public section

/-!
# The reality of the potentials of the outer weight

Core, `lem:component-weight`(iv), `lem:change-terms`(iv), `def:other-terms`(ii): the potentials of the cut walks, of the uncut walks, and of the change of the
weights are real at real pairs and Hermitean fields.

* `ActStep.outerK_herm`, `ActStep.cutK_herm`, `ActStep.stayK_herm`: the terms of the outer form have Hermitean values.
* `ActStep.cutPot_real`, `ActStep.uncutPot_real`, `ActStep.changePot_real`, `ActStep.remainderTerm_real`.
-/

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop CoreLean.WilsonLoop.Cubes CoreLean.WilsonLoop.CubeGrid

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => walkSeq S n mw hmw hC

namespace ActStep

variable {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)}
  {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))} {Φ : Quad (TT) N} {f : LBond (TT) → Matrix (Fin N) (Fin N) ℂ}

/-- The terms of the outer form have Hermitean values at a real pair and a Hermitean field. -/
theorem outerK_herm (hΦ : Φ.conj = Φ) (ι : A.outerI Sb) (hf : ∀ c, (f c)ᴴ = f c) (c : LBond (TT)) : (A.outerK Sb ι Φ f c)ᴴ = A.outerK Sb ι Φ f c := by
  rcases ι with ι | x
  · exact restr_herm (realD_herm _ hG _ hΦ (restr_herm hf)) c
  · have h : (restrBonds (A.outerSet Sb) (A.KΓ (bStarO S n) x.1.1 Φ (A.meanK Sb x.1.2 Φ f)) c)ᴴ =
        restrBonds (A.outerSet Sb) (A.KΓ (bStarO S n) x.1.1 Φ (A.meanK Sb x.1.2 Φ f)) c := restr_herm (realD_herm _ hG _ hΦ (A.meanK_herm hΦ _ hf)) c
    show ((-1 : ℂ) • restrBonds (A.outerSet Sb) (A.KΓ (bStarO S n) x.1.1 Φ (A.meanK Sb x.1.2 Φ f)) c)ᴴ = (-1 : ℂ) • _
    rw [Matrix.conjTranspose_smul, h]
    simp

theorem cutK_herm (hΦ : Φ.conj = Φ) (X : κc) (ι : A.outerI Sb) (hf : ∀ c, (f c)ᴴ = f c) (c : LBond (TT)) :
    (A.cutK Sb comp Yc X ι Φ f c)ᴴ = A.cutK Sb comp Yc X ι Φ f c :=
  restr_herm (A.outerK_herm hΦ ι (restr_herm hf)) c

theorem stayK_herm (hΦ : Φ.conj = Φ) (X : κc) (ι : A.outerI Sb) (hf : ∀ c, (f c)ᴴ = f c) (c : LBond (TT)) :
    (A.stayK Sb comp Yc X ι Φ f c)ᴴ = A.stayK Sb comp Yc X ι Φ f c :=
  restr_herm (A.outerK_herm hΦ ι (restr_herm hf)) c

variable {Y : Finset A.cubes.Idx} {Ψ : A.outerI Sb → Quad (TT) N} {u : A.outerI Sb → Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The reality of the potentials of the cut walks. -/
theorem cutPot_real (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hΦ : A.AdmOn Y Φ) (hr : Φ.conj = Φ) (hf : ∀ c, (f c)ᴴ = f c) :
    starRingEnd ℂ (A.cutPot Sb comp Yc Y Φ f) = A.cutPot Sb comp Yc Y Φ f := by
  refine linPair_real hf fun c => ?_
  obtain ⟨b, hb⟩ := A.cut_family (comp := comp) (Yc := Yc) hγr hSb (comp c)
  unfold cutData
  rw [Matrix.conjTranspose_smul, walkPot_herm hb A.hRM A.hsep (by linarith only [F.δI_pos]) hΦ fun x => A.cutK_herm hr _ x hf c]
  exact congrArg (· • _) (by norm_num : star (1 / 2 : ℂ) = 1 / 2)

/-- The reality of the potentials of the uncut walks, for matrices `u_ι` in `G`. -/
theorem uncutPot_real (hr : Φ.conj = Φ) (hrΨ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → (Ψ ι).conj = Ψ ι)
    (hu : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ x, u ι x ∈ G.carrier) (hf : ∀ c, (f c)ᴴ = f c) :
    starRingEnd ℂ (A.uncutPot Sb comp Yc Y Φ Ψ u f) = A.uncutPot Sb comp Yc Y Φ Ψ u f := by
  refine linPair_real hf fun c => ?_
  have h : ∀ ι : {ι // (A.outerω Sb ι).dom A.cubes (S.L ^ n) = Y}, (A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f c)ᴴ =
      A.uncutTerm Sb comp Yc (comp c) ι.1 Φ (Ψ ι.1) (u ι.1) f c := fun ι => by
    by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
    · unfold uncutTerm
      rw [Matrix.conjTranspose_sub, A.stayK_herm hr _ _ hf, SFBounds.Ad_herm (G.unitary _ (hu _ _ hX _)) (A.stayK_herm (hrΨ _ _ hX) _ _
        (fun c' => SFBounds.Ad_herm (G.unitary _ (G.carrier.inv_mem (hu _ _ hX _))) (hf c')) c)]
    · rw [A.uncutTerm_of_not hX, Matrix.conjTranspose_zero]
  unfold uncutData
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_tsum, tsum_congr h]
  exact congrArg (· • _) (by norm_num : star (-(1 / 2) : ℂ) = -(1 / 2))

/-- The reality of the potentials of the change of the weights, for matrices `u_ι` in `G`. -/
theorem changePot_real (hrΨ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → (Ψ ι).conj = Ψ ι)
    (hu : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ x, u ι x ∈ G.carrier) (hf : ∀ c, (f c)ᴴ = f c) {δ : LBond (TT) → Mat} (hδ : ∀ c, (δ c)ᴴ = δ c) :
    starRingEnd ℂ (A.changePot Sb comp Yc Y Ψ u f δ) = A.changePot Sb comp Yc Y Ψ u f δ := by
  have h : ∀ {g : LBond (TT) → Mat}, (∀ c, (g c)ᴴ = g c) → ∀ c, (A.weightData Sb comp Yc Ψ u g Y c)ᴴ = A.weightData Sb comp Yc Ψ u g Y c := fun {g} hg c => by
    unfold weightData
    rw [Matrix.conjTranspose_tsum]
    refine tsum_congr fun ι => ?_
    by_cases hX : (A.outerω Sb ι.1).X ⊆ Yc (comp c)
    · exact SFBounds.Ad_herm (G.unitary _ (hu _ _ hX _)) (A.stayK_herm (hrΨ _ _ hX) _ _
        (fun c' => SFBounds.Ad_herm (G.unitary _ (G.carrier.inv_mem (hu _ _ hX _))) (hg c')) c)
    · rw [A.stayK_of_not hX]
      show (Ad _ (0 : Mat))ᴴ = Ad _ (0 : Mat)
      simp only [Ad, mul_zero, zero_mul, Matrix.conjTranspose_zero]
  have hfδ : ∀ c, ((f + δ) c)ᴴ = (f + δ) c := fun c => by rw [Pi.add_apply, Matrix.conjTranspose_add, hf, hδ]
  unfold changePot
  rw [map_add, map_mul, map_mul, linPair_real hδ (h hfδ), linPair_real hf (h hδ),
    ((starRingEnd_apply _).trans (by norm_num) : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2)]

/-- The collected terms are real if the potentials are. -/
theorem remainderTerm_real {H : CubeGrid (SequenceAverages.N0 (TT))} {v : Finset A.cubes.Idx → ℂ} (h : ∀ Y, starRingEnd ℂ (v Y) = v Y) (X : Finset H.Idx) :
    starRingEnd ℂ (A.remainderTerm H v X) = A.remainderTerm H v X :=
  (map_sum _ _ _).trans (sum_congr rfl fun Y _ => h Y)

end ActStep

end CoreLean.WalkFamilies

end
