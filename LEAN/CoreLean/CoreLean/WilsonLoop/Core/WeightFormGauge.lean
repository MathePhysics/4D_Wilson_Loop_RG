module

public import CoreLean.WilsonLoop.Core.WeightFormOnCube

/-!
# The gauge invariance of the weight of a component

The form `Σ_𝒳 ⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` (Core, `BALABAN_CORE.tex`, `def:component-weight`(iv), (v)) does not change if the quadruples of the walks and the function are transformed by one gauge transformation with values in `G`. The local bounds of the kernels (K5) in the proof of `prop:lumped-real` use this in the gauge of each
cube.

* `ActStep.weightForm_gauge`: the invariance.
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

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
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (TT) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (TT)))}

/-- **The terms which stay are covariant** (Core, `def:walk-families`(W2)): at the quadruple `Ψ^u` and the function `Ad_u f` the term is `Ad_u` of the term at `Ψ` and `f`. -/
theorem stayK_gauge (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) {X : κc} {ι : A.outerI Sb} {Φ : Quad (TT) N}
    (hΦ : (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X Φ ∧ Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Φ.gauge u))
    (f : LBond (TT) → Mat) : A.stayK Sb comp Yc X ι (Φ.gauge u) ((dataKind (TT)).act u f) = (dataKind (TT)).act u (A.stayK Sb comp Yc X ι Φ f) := by
  by_cases hX : (A.outerω Sb ι).X ⊆ Yc X
  · obtain ⟨b, hb⟩ := A.stay_family (comp := comp) (Yc := Yc) hγr hSb X
    exact hb.covariant ι Φ u (fun x => hcx (hu x)) (hΦ hX).1 (hΦ hX).2 f
  · have h1 : ∀ (Φ' : Quad (TT) N) (g : LBond (TT) → Mat), A.stayK Sb comp Yc X ι Φ' g = 0 := fun Φ' g => by
      show restrBonds {c | comp c = X} (A.outerK Sb ι Φ' (restrBonds (if (A.outerω Sb ι).X ⊆ Yc X then {c | comp c = X} else ∅) g)) = 0
      have h2 : restrBonds (∅ : Set (LBond (TT))) g = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
      rw [ite_eq_right hX, h2, map_zero, map_zero]
    rw [h1, h1]
    funext c
    show (0 : Mat) = Ad _ (0 : Mat)
    simp [Ad]

/-- **The gauge invariance of the form of a component** (Core, `def:component-weight`(v), `lem:component-weight`(v)), at a function `f` on the bonds of the component `𝒳`. -/
theorem weightForm_gauge (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) (hcx : G.carrier ≤ G.complexified) {u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier) {Ψ : A.outerI Sb → Quad (TT) N}
    {X : κc} (hΨ : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι) ∧ Admissible A.hD F.RW (F.dom G γ (T := TT) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X ((Ψ ι).gauge u))
    {f : LBond (TT) → Mat} (hf : ∀ c, comp c ≠ X → f c = 0) : A.weightForm Sb comp Yc (fun ι => (Ψ ι).gauge u) ((dataKind (TT)).act u f) = A.weightForm Sb comp Yc Ψ f := by
  have hI := F.δI_pos
  unfold weightForm
  refine sum_congr rfl fun c _ => ?_
  have h5 : (dataKind (N := N) (TT)).act u f c = Ad (u (cm c)) (f c) := rfl
  by_cases hcX : comp c = X
  swap
  · rw [h5, hf c hcX]
    simp only [Ad, mul_zero, zero_mul]
  obtain ⟨b, hb⟩ := A.stay_family (comp := comp) (Yc := Yc) hγr hSb (comp c)
  have hsum : Summable fun ι => A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c := by
    refine Summable.of_norm_bounded (hb.summable_termSize A.hsep (show 0 ≤ F.δI / 2 / 2 by linarith only [hI]) f c) fun ι => ?_
    by_cases hX : (A.outerω Sb ι).X ⊆ Yc (comp c)
    · exact hb.norm_apply_le A.hRM ι (hΨ ι (hcX ▸ hX)).1 f c
    · have h2 : restrBonds (∅ : Set (LBond (TT))) f = 0 := funext fun c' => by rw [restr_apply]; exact ite_eq_right (Set.notMem_empty _)
      have h1 : A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c = 0 := by
        show restrBonds {c' | comp c' = comp c} (A.outerK Sb ι (Ψ ι) (restrBonds (if (A.outerω Sb ι).X ⊆ Yc (comp c) then {c' | comp c' = comp c} else ∅) f)) c = 0
        rw [ite_eq_right hX, h2, map_zero, map_zero]; rfl
      rw [h1, norm_zero]
      exact termSize_nonneg hb.b_nonneg ι c
  have hAd (X Y : Mat) : ntr (Ad (u (cm c)) X * Ad (u (cm c)) Y) = ntr (X * Y) := by
    rw [ntr_Ad_mul, Ad_inv_Ad]
  have h4 : ∀ ι, A.stayK Sb comp Yc (comp c) ι ((Ψ ι).gauge u) ((dataKind (TT)).act u f) c = RelativeAverage.AdL (u (cm c)) (A.stayK Sb comp Yc (comp c) ι (Ψ ι) f c) := fun ι =>
    congrFun (A.stayK_gauge hγr hSb hcx hu (hcX ▸ hΨ ι) f) c
  have h3 := (tsum_congr h4).trans ((RelativeAverage.AdL (u (cm c))).map_tsum hsum).symm
  rw [h3, h5, RelativeAverage.AdL_apply, hAd]

end ActStep

end CoreLean.WalkFamilies

end
