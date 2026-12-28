module

public import CoreLean.BlockFormDirichletTest
public import CoreLean.CriticalSequence
public import CoreLean.BlockFormLayerBump
public import CoreLean.LayerBonds2

@[expose] public section

/-! **The projection of the layer data of a Dirichlet domain**: `π` pointwise on the layer bonds with both ends in
`Ω_D`, zero on the others. The block forms of `Ω_D` and their inverses live on its range (core l. 9775). On the torus it
is `piFun`. -/

open Matrix

noncomputable section

namespace CoreLean
namespace BlockFormDirichlet

open Lattices SequenceIndex SequenceAverages SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (ΩD : Set (Tor (ellT S.L S.mT)))

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`π` on the layer bonds with both ends in `Ω_D`.** -/
def piRet : Module.End ℂ (LBond S → Mat) where
  toFun f c := if c ∈ retainedLayerBonds S ΩD then piProj hG (f c) else 0
  map_add' f g := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD <;> simp [hc, proj_add]
  map_smul' r f := by
    funext c
    by_cases hc : c ∈ retainedLayerBonds S ΩD <;> simp [hc, proj_smul]

variable {S ΩD}

lemma piRet_of_mem {c : LBond S} (hc : c ∈ retainedLayerBonds S ΩD) (f : LBond S → Mat) :
    piRet hG S ΩD f c = piProj hG (f c) := by
  classical
  exact ite_eq_left hc

lemma piRet_of_notMem {c : LBond S} (hc : c ∉ retainedLayerBonds S ΩD) (f : LBond S → Mat) :
    piRet hG S ΩD f c = 0 := by
  classical
  exact ite_eq_right hc

lemma piRet_idem (f : LBond S → Mat) : piRet hG S ΩD (piRet hG S ΩD f) = piRet hG S ΩD f := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · rw [piRet_of_mem hG hc, piRet_of_mem hG hc, piProj_idem]
  · rw [piRet_of_notMem hG hc, piRet_of_notMem hG hc]

/-- The projection is symmetric for the weighted pairings. -/
lemma piRet_symm (w : LBond S → ℂ) (f g : LBond S → Mat) :
    ConcretePairing.wpair w (piRet hG S ΩD f) g = ConcretePairing.wpair w f (piRet hG S ΩD g) := by
  rw [ConcretePairing.wpair_apply, ConcretePairing.wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · rw [piRet_of_mem hG hc, piRet_of_mem hG hc, CriticalSequence.ntr_proj_symm hG]
  · rw [piRet_of_notMem hG hc, piRet_of_notMem hG hc, zero_mul, mul_zero]

/-- The weights preserve the range of the projection. -/
lemma mulW_piRet (w : LBond S → ℂ) (f : LBond S → Mat) :
    piRet hG S ΩD (ConcretePairing.mulW w (piRet hG S ΩD f)) = ConcretePairing.mulW w (piRet hG S ΩD f) := by
  funext c
  change piRet hG S ΩD (fun c => w c • piRet hG S ΩD f c) c = w c • piRet hG S ΩD f c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · rw [piRet_of_mem hG hc, piRet_of_mem hG hc, proj_smul, piProj_idem]
  · rw [piRet_of_notMem hG hc, piRet_of_notMem hG hc, smul_zero]

/-- **On the torus the projection is `π` at every layer bond.** -/
lemma piRet_univ : piRet hG S Set.univ = piFun hG (LBond S) :=
  LinearMap.ext fun f => funext fun _ => piRet_of_mem hG ⟨Set.mem_univ _, Set.mem_univ _⟩ f

variable (S ΩD) in
/-- The end points of the layer bonds are fine sites, so that the bonds with both ends in `Ω_D` are those with both ends
in the set of the fine sites of `Ω_D`. -/
lemma retained_image : retainedLayerBonds S (S.ef '' (S.ef ⁻¹' ΩD)) = retainedLayerBonds S ΩD := by
  have h : ∀ {j : ℕ} {y : Tor (ellT S.L S.mT)}, y ∈ S.TL j → (y ∈ S.ef '' (S.ef ⁻¹' ΩD) ↔ y ∈ ΩD) := fun {j y} hy => by
    refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hyD => ?_⟩
    have e := LayerBump.ef_crd0 S (SFBounds.T_zero_of_mem S hy)
    exact ⟨_, by rw [Set.mem_preimage, e]; exact hyD, e⟩
  ext c
  exact and_congr (h c.property.2.1) (h (S.bend_mem c.property.2.1 _))

variable (S ΩD) in
lemma piRet_image : piRet hG S (S.ef '' (S.ef ⁻¹' ΩD)) = piRet hG S ΩD :=
  LinearMap.ext fun f => funext fun c => by
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · rw [piRet_of_mem hG hc, piRet_of_mem hG (by rw [retained_image S ΩD]; exact hc)]
    · rw [piRet_of_notMem hG hc, piRet_of_notMem hG (by rw [retained_image S ΩD]; exact hc)]

end BlockFormDirichlet
end CoreLean

end
