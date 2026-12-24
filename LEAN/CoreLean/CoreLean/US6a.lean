module

public import CoreLean.PB2

@[expose] public section

/-! # `lem:unit-second-entry`, US6a: the layer inverse of a compressed inverse on the torus

`layerInverse_eq_shifted` (UF1) for the compressed inverse `F = cinv π X` of any operator `X` in place of `G`: the
retained layer solve of `QFQ^*` is `Inv∘π` for a left inverse `Inv` of the shifted operator `QFQ^* + Σ𝒵`, if `Q` maps the
compressed forms to `𝔤^c`. Used with `F = G_π`, `G₁` (`(QG_πQ^*)^{-1}`, `(QG₁Q^*)^{-1}` of `firstOp` and of `H`, `H₁`).
* `layerInverse_eq_shifted_cinv`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
  {G : GaugeGroup N} (hG : G.LieInput)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

variable (S) in
/-- **The compressed layer solve of `F = cinv π X` is the shifted inverse after `π`** on the torus, if `Q` maps the
compressed forms to `𝔤^c` and `Inv` is a left inverse of `QFQ^* + Σ𝒵`. -/
theorem layerInverse_eq_shifted_cinv (X : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) (m : ℝ) (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))
    (U : Config N (SequenceAverages.N0 S))
    (hQ : ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) logM U (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) x) c ∈ G.lieC)
    (Inv : (LBond S → Mat) →L[ℂ] (LBond S → Mat))
    (hInv : Inv.comp (LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ cinv (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) X ∘ₗ QseqStar S (fun _ => True) logM U) + zsum hG m hD) =
      ContinuousLinearMap.id ℂ _) (ν : LBond S → Mat) :
    retainedLayerInverseL hG (Set.univ : Set (Tor (ellT S.L S.mT))) U
      (cinv (piF1 hG (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT))))) X) ν =
      Inv (projD hG S ν) := by
  set D := S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))
  set F := cinv (piF1 hG D) X
  set yF := LinearMap.toContinuousLinearMap (Qseq S (fun _ => True) logM U ∘ₗ F ∘ₗ QseqStar S (fun _ => True) logM U) with hyF
  -- `Y` has values in `𝔤^c`
  have hYmem : ∀ (v : LBond S → Mat) (c : LBond S), yF v c ∈ G.lieC := fun v c => by
    show Qseq S (fun _ => True) logM U (cinv (piF1 hG D) _ _) c ∈ G.lieC
    rw [CompressedInverse.cinv_apply]
    exact hQ _ c
  -- `𝔤^c`-valued data annihilated by `Y` vanish
  have hinj : ∀ x : LBond S → Mat, (∀ c, x c ∈ G.lieC) → yF x = 0 → x = 0 := fun x hx hY => by
    have h := congrArg (fun T => T x) hInv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hY,
      zsum_of_lieC hG m hD hx, add_zero, map_zero, ContinuousLinearMap.id_apply] at h
    exact h.symm
  set ν' := fun p : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) => ν p.val
  set x := retainedLayerInverseL hG (Set.univ : Set (Tor (ellT S.L S.mT))) U F ν with hxdef
  have hxeq : x = extendLayerData S (retainedLayerGreenSolve hG U F ν') :=
    funext fun c => retainedLayerInverseL_apply hG _ U F ν c
  have hxmem : ∀ c, x c ∈ G.lieC := fun c => by
    rw [hxeq, extendLayerData_univ]
    exact retainedLayerUnscale_mem hG _ _
  -- the layer equation `πYx = πν`
  have hproj : ∀ c : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))),
      piProj hG (Qseq S (fun _ => True) logM U (F (QseqStar S (fun _ => True) logM U
        (extendLayerData S (retainedLayerGreenSolve hG U F ν')))) c.val) = piProj hG (ν' c) := by
    intro c
    refine retainedLayerGreenSolve_projected hG U F ν' ?_ c
    -- the scaled layer kernel is invertible
    rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    set x' := extendLayerData S (retainedLayerUnscale hG u) with hx'def
    have hx'mem : ∀ c, x' c ∈ G.lieC := fun c => by
      rw [hx'def, extendLayerData_univ]
      exact retainedLayerUnscale_mem hG u _
    have hY0 : yF x' = 0 := by
      funext b
      have h := retainedLayerGreenKernel_solve hG U F (fun _ => 0) (fun _ => GaugeGroup.lie_subset_lieC G.zero_mem_lie) u
        (by
          have h0 : retainedLayerScale hG (fun _ : retainedLayerBonds S (Set.univ : Set (Tor (ellT S.L S.mT))) =>
              (0 : Mat)) = 0 := by
            ext p; simp [retainedLayerScale, map_zero]
          rw [h0]; exact hu)
        (fun p => hYmem _ p.val) ⟨b, mem_retained_univ b⟩
      exact h
    have hx0 := hinj x' hx'mem hY0
    ext p : 2
    have hc := congrFun hx0 p.val
    rw [hx'def, extendLayerData_univ] at hc
    change ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ) • flat.symm ((u.ofLp p : lieCE hG) : EuclideanSpace ℂ (Fin N × Fin N))) = 0 at hc
    have hne : ((((p.val.ac ^ 3)⁻¹ : ℝ) : ℂ)) ≠ 0 := by
      have := p.val.ac_pos
      exact_mod_cast (inv_ne_zero (pow_ne_zero 3 this.ne'))
    have h2 := (smul_eq_zero.mp hc).resolve_left hne
    have h3 : ((u.ofLp p : lieCE hG) : _) = 0 := by
      simpa using congrArg flat h2
    simpa using h3
  -- `Yx = πν`
  have hYx : yF x = projD hG S ν := by
    funext c
    have h := hproj ⟨c, mem_retained_univ c⟩
    rw [← hxeq] at h
    rw [projD_apply, ← RelativeAverage.piProj_self hG (hYmem x c)]
    exact h
  have h := congrArg (fun T => T x) hInv
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, hYx,
    zsum_of_lieC hG m hD hxmem, add_zero, ContinuousLinearMap.id_apply] at h
  exact h.symm

end WalkFamilies
end CoreLean

end
