/-
The projection of the concrete layer and the block inverse on the corner (BALABAN_CORE.tex, the operator
`P = G'Q'^*(Q'G'^2Q'^*)^{-1}Q'G'` of `thm:walks` and `lem:projection-difference`, with
`C = (Q'G'^2Q'^*)^{-1}` the inverse on the data): the concrete layer forms `P` with the compressed inverse
`cinv π(Q'G'^2Q'^*)` on the functions on `𝐁` (`Ps`), the walk expansion with the inverse `C = EA'^{-1}E` of
`A' = XE + 1 - E` on the site functions (`CB`). When `A'` is invertible the two agree:
`cinv π M ν = R(C(Eν))` with the restriction `R` to `𝐁` and the extension `E` by zero.

* `X_CB`: `XC = E` on the site functions; `Acorner_extB`: `A'(extB x) = extB(ΠMΠx + x - Πx)`;
* `ckern_unit_of_Acorner`: the compressed kernel `ΠMΠ + 1 - Π` is invertible when `A'` is;
* `cinv_eq_CB`, `Ps_eq_CB`.
-/
module

public import CoreLean.WalkProjDiffAlg

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom}

/-- `M = Q'G'^2Q'^*` on the functions on `𝐁`. -/
abbrev MopS [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) :
    Module.End ℂ (SequenceIndex.BPt S → Mat) :=
  Mop (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ)
    (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U) (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U)

/-- **`XC = E`** on the site functions, when `A'` is invertible. -/
lemma X_CB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    XgD S hG U (CB hG U μ) = EB hG μ := by
  set A := Acorner (S := S) hG U
  set z := Ring.inverse A (EB hG μ) with hz
  have h1 : A z = EB hG μ := by
    rw [hz, ← ContinuousLinearMap.mul_apply, Ring.mul_inverse_cancel _ hA, ContinuousLinearMap.one_apply]
  have h2 : XgD S hG U (EB hG z) + (z - EB hG z) = EB hG μ := h1
  have h3 := congrArg (EB hG) h2
  rw [map_add, map_sub, EB_XgD, EB_idem, sub_self, add_zero, EB_idem] at h3
  exact h3

/-- **`A'(extB x) = extB(ΠMΠx + x - Πx)`**. -/
lemma Acorner_extB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (x : SequenceIndex.BPt S → Mat) :
    Acorner (S := S) hG U (extBL S x) = extBL S (ckern (piFun hG (SequenceIndex.BPt S)) (MopS hG U) x) := by
  have hE : EB (S := S) hG (extBL S x) = extBL S (piFun hG (SequenceIndex.BPt S) x) := by
    show extBL S (piFun hG _ (RpL S (extBL S x))) = _
    rw [RpL_extBL]
  have hX : XgD S hG U (extBL S (piFun hG (SequenceIndex.BPt S) x)) =
      extBL S (piFun hG _ (MopS hG U (piFun hG (SequenceIndex.BPt S) x))) := by
    show extBL S (piFun hG _ (MopS hG U (RpL S (extBL S (piFun hG _ x))))) = _
    rw [RpL_extBL]
  have hA : Acorner (S := S) hG U (extBL S x) =
      XgD S hG U (EB hG (extBL S x)) + (extBL S x - EB hG (extBL S x)) := rfl
  rw [hA, hE, hX, ckern_apply, map_add, map_sub]

/-- **The compressed kernel is invertible when `A'` is**: an injective endomorphism of a space of finite dimension. -/
lemma ckern_unit_of_Acorner [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) :
    IsUnit (ckern (piFun hG (SequenceIndex.BPt S)) (MopS hG U)) := by
  rw [Module.End.isUnit_iff]
  have hinj : Function.Injective (ckern (piFun hG (SequenceIndex.BPt S)) (MopS hG U)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : Acorner (S := S) hG U (extBL S x) = 0 := by rw [Acorner_extB, hx, map_zero]
    have h2 : extBL S x = 0 := by
      obtain ⟨u, hu⟩ := hA
      have e : ((u⁻¹ : _) : (Site (SequenceAverages.N0 S) → Mat) →L[ℂ] (Site (SequenceAverages.N0 S) → Mat))
          (Acorner (S := S) hG U (extBL S x)) = extBL S x := by
        rw [← hu, ← ContinuousLinearMap.mul_apply, Units.inv_mul, ContinuousLinearMap.one_apply]
      rw [← e, h1, map_zero]
    have := congrArg (RpL S) h2
    rwa [RpL_extBL, map_zero] at this
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- **`cinv πM ν = R(C(extB ν))`** when `A'` is invertible. -/
theorem cinv_eq_CB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) (ν : SequenceIndex.BPt S → Mat) :
    cinv (piFun hG (SequenceIndex.BPt S)) (MopS hG U) ν = RpL S (CB hG U (extBL S ν)) := by
  have hP : ∀ x, piFun hG (SequenceIndex.BPt S) (piFun hG (SequenceIndex.BPt S) x) =
      piFun hG (SequenceIndex.BPt S) x := fun x => piFun_idem _ _ x
  have hK := ckern_unit_of_Acorner hG U hA
  set u := RpL S (CB hG U (extBL S ν)) with hu
  -- `Πu = u`
  have hPu : piFun hG (SequenceIndex.BPt S) u = u := by
    show piFun hG _ (RpL S (extBL S (piFun hG _ (RpL S (Ring.inverse (Acorner (S := S) hG U)
      (EB hG (extBL S ν))))))) = RpL S (extBL S (piFun hG _ (RpL S (Ring.inverse (Acorner (S := S) hG U)
        (EB hG (extBL S ν))))))
    rw [RpL_extBL, hP]
  -- `ΠMu = Πν`
  have hPM : piFun hG (SequenceIndex.BPt S) (MopS hG U u) = piFun hG (SequenceIndex.BPt S) ν := by
    have h := X_CB hG U hA (extBL S ν)
    have h' := congrArg (RpL S) h
    have e1 : RpL S (XgD S hG U (CB hG U (extBL S ν))) = piFun hG _ (MopS hG U u) := by
      show RpL S (extBL S (piFun hG _ (MopS hG U (RpL S (CB hG U (extBL S ν)))))) = _
      rw [RpL_extBL]
    have e2 : RpL S (EB hG (extBL S ν)) = piFun hG (SequenceIndex.BPt S) ν := by
      show RpL S (extBL S (piFun hG _ (RpL S (extBL S ν)))) = _
      rw [RpL_extBL, RpL_extBL]
    rw [e1, e2] at h'
    exact h'
  calc cinv (piFun hG (SequenceIndex.BPt S)) (MopS hG U) ν
      = cinv (piFun hG (SequenceIndex.BPt S)) (MopS hG U) (piFun hG (SequenceIndex.BPt S) ν) := (cinv_P hP ν).symm
    _ = cinv (piFun hG (SequenceIndex.BPt S)) (MopS hG U) (piFun hG (SequenceIndex.BPt S) (MopS hG U u)) := by
        rw [hPM]
    _ = cinv (piFun hG (SequenceIndex.BPt S)) (MopS hG U) (MopS hG U (piFun hG (SequenceIndex.BPt S) u)) := by
        rw [cinv_P hP, hPu]
    _ = u := by rw [cinv_T_P hP hK, hPu]

/-- **`P = G'Q'^*R(C(extB(Q'G'v)))`**: the projection of the concrete layer through the block inverse on the corner. -/
theorem Ps_eq_CB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U)) (v : Site (SequenceAverages.N0 S) → Mat) :
    Ps S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
        (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S (CB hG U (extBL S
          (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U
            (Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v)))))) := by
  rw [Ps, Xop_apply]
  exact congrArg (fun z => Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ
    (QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U z)) (cinv_eq_CB hG U hA _)

end WalkLocal
end CoreLean

end
